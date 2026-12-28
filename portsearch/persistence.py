"""Transactional search state, a proof library, and fair size scheduling.

The database contains a coverage frontier, not just a random seed or last graph.
Only the independent coverage checker can close a search dimension.
"""

from collections import OrderedDict
from contextlib import contextmanager
import fcntl
import hashlib
import json
from pathlib import Path
import sqlite3
import time

from .bounds import excluded_range, minimum_vertices, verify_range
from .constraints import check_full
from .engine import SearchEngine, validate_search_policy
from .model import Graph
from .rules import seed_rules
from .verify import verify_coverage, verify_graph, verify_rejection, verify_rule
from .words import canonical_json, fingerprint

_SCHEMA = "portsearch-database-v1"
_CLOSED = ("CHECKED_EXCLUDED_IN_SCOPE", "CHECKED_EXHAUSTED_WITH_UNRESOLVED")
_SCOPE = "connected uniform odd B(k), with each stated minimum girth"
_SESSION_V1_FIELDS = {
    "schema", "max_k", "girths", "quantum", "mode", "oracle", "seeds",
}
_LEGACY_POLICY = {
    "lookahead": "off",
    "lookahead_limit": 64,
    "oracle_strategy": "pairwise",
    "oracle_schedule": "leaf",
    "core_fallback": False,
    "core_product_limit": 200000,
}
_SESSION_V2_FIELDS = _SESSION_V1_FIELDS | _LEGACY_POLICY.keys()
_SEARCH_POLICY_FIELDS = ("mode", "oracle", *_LEGACY_POLICY)
_OPTIONS_DIFFER = "session options differ; resume without changed options or use a new database"


def implementation_fingerprint() -> str:
    digest = hashlib.sha256()
    for path in sorted(Path(__file__).parent.glob("*.py")):
        digest.update(path.name.encode())
        digest.update(b"\0")
        digest.update(path.read_bytes())
        digest.update(b"\0")
    # Preserve the old byte stream when no native source exists. Once native
    # workers are shipped, bind them too; a Python-only hash is insufficient.
    native = Path(__file__).parent / "native"
    for path in sorted((*native.glob("*.cpp"), *native.glob("*.hpp"))):
        digest.update(("native/" + path.name).encode())
        digest.update(b"\0")
        digest.update(path.read_bytes())
        digest.update(b"\0")
    return digest.hexdigest()


def configuration(
    *, max_k: int | None = 9, girths=(6,), quantum=128,
    mode="incremental", oracle=True, seeds=True,
    lookahead="off", lookahead_limit=64, oracle_strategy="closure",
    oracle_schedule="leaf", core_fallback=False, core_product_limit=200000,
) -> dict:
    if max_k is not None and (type(max_k) is not int or max_k < 1):
        raise ValueError("max_k must be positive, or None for dovetailing without an upper bound")
    if type(quantum) is not int or quantum < 1:
        raise ValueError("quantum must be a positive integer")
    if type(seeds) is not bool:
        raise ValueError("seeds must be a boolean")
    validate_search_policy(
        mode=mode, oracle=oracle, lookahead=lookahead, lookahead_limit=lookahead_limit,
        oracle_strategy=oracle_strategy, oracle_schedule=oracle_schedule,
        core_fallback=core_fallback, core_product_limit=core_product_limit,
    )
    try:
        girths = list(girths)
    except TypeError as exc:
        raise ValueError("girths must be an iterable of positive integers") from exc
    if not girths:
        raise ValueError("at least one girth constraint is required")
    for girth in girths:
        minimum_vertices(girth)
    return {
        "schema": "portsearch-session-v2",
        "max_k": max_k,
        "girths": sorted(set(girths)),
        "quantum": quantum,
        "mode": mode,
        "oracle": oracle,
        "seeds": seeds,
        "lookahead": lookahead,
        "lookahead_limit": lookahead_limit,
        "oracle_strategy": oracle_strategy,
        "oracle_schedule": oracle_schedule,
        "core_fallback": core_fallback,
        "core_product_limit": core_product_limit,
    }


def _validated_options(config: dict) -> dict:
    if not isinstance(config, dict):
        raise ValueError("session configuration must be an object")
    schema = config.get("schema")
    if schema == "portsearch-session-v1":
        fields = _SESSION_V1_FIELDS
    elif schema == "portsearch-session-v2":
        fields = _SESSION_V2_FIELDS
    else:
        raise ValueError("unsupported session configuration schema")
    if config.keys() != fields:
        raise ValueError("invalid session configuration fields")
    options = {key: value for key, value in config.items() if key != "schema"}
    if schema == "portsearch-session-v1":
        options.update(_LEGACY_POLICY)
    expected = configuration(**options)
    if schema == "portsearch-session-v1":
        expected = {key: expected[key] for key in fields}
        expected["schema"] = schema
    if expected != config:
        raise ValueError("invalid saved session configuration")
    return options


def _graph_from_dump(data: dict) -> Graph:
    verify_graph(data, complete=True)
    graph = Graph(data["k"], types=data["types"])
    for label, source, target in data["edges"]:
        graph.add_edge(label, source, target)
    return graph


class Store:
    def __init__(self, path, config: dict | None = None, *, readonly=False):
        self.path = Path(path)
        if readonly and config is not None:
            raise ValueError("read-only access cannot create a session")
        if config is None and not self.path.is_file():
            raise ValueError(f"search database does not exist: {self.path}")
        if config is not None:
            _validated_options(config)
            self.path.parent.mkdir(parents=True, exist_ok=True)
        if readonly:
            self.db = sqlite3.connect(self.path.resolve().as_uri() + "?mode=ro", uri=True)
            self.db.execute("BEGIN")
        else:
            self.db = sqlite3.connect(self.path, timeout=5)
        self.db.row_factory = sqlite3.Row
        self._readonly = readonly
        tables = {r[0] for r in self.db.execute("SELECT name FROM sqlite_master WHERE type='table'")}
        if not tables and config is not None:
            self._create(config)
        elif "meta" not in tables:
            self.db.close()
            raise ValueError("not a Portsearch database")
        try:
            if self._get("schema") != _SCHEMA:
                raise ValueError("unsupported Portsearch database schema")
            self.config = self._get("config")
            self._validate_metadata()
            if config is not None and config != self.config:
                raise ValueError(_OPTIONS_DIFFER)
        except (ValueError, sqlite3.Error):
            self.db.close()
            raise
        if not readonly:
            self.db.execute("PRAGMA journal_mode=WAL")
            self.db.execute("PRAGMA foreign_keys=ON")
        self._engines: OrderedDict[tuple[int, int], tuple[int, SearchEngine]] = OrderedDict()
        self._verified_revisions: dict[tuple[int, int], int] = {}

    def _create(self, config: dict) -> None:
        self.db.executescript("""
            CREATE TABLE meta (key TEXT PRIMARY KEY, value TEXT NOT NULL);
            CREATE TABLE rules (
                id TEXT PRIMARY KEY, proof TEXT NOT NULL,
                active INTEGER NOT NULL, origin TEXT NOT NULL
            );
            CREATE TABLE dimensions (
                k INTEGER NOT NULL, girth INTEGER NOT NULL,
                status TEXT NOT NULL, snapshot TEXT, frontier TEXT NOT NULL,
                counters TEXT NOT NULL, revision INTEGER NOT NULL DEFAULT 0,
                PRIMARY KEY (k, girth)
            );
            CREATE TABLE terminals (
                k INTEGER NOT NULL, girth INTEGER NOT NULL,
                address TEXT NOT NULL, certificate TEXT NOT NULL,
                PRIMARY KEY (k, girth, address)
            );
            CREATE TABLE candidates (
                k INTEGER NOT NULL, girth INTEGER NOT NULL,
                address TEXT NOT NULL, graph_hash TEXT NOT NULL,
                graph TEXT NOT NULL, status TEXT NOT NULL,
                rejection TEXT, checked_library INTEGER NOT NULL,
                PRIMARY KEY (k, girth, address)
            );
            CREATE INDEX candidate_rechecks ON candidates(status,checked_library);
        """)
        with self.db:
            for key, value in {
                "schema": _SCHEMA,
                "config": config,
                "implementation": implementation_fingerprint(),
                "admitted_max_k": 0,
                "cursor": None,
                "library_version": 0,
                "quanta": 0,
                "work": 0,
                "ranges": [excluded_range(g, config["max_k"]) for g in config["girths"]],
            }.items():
                self._set(key, value)
            if config["seeds"]:
                self._learn(seed_rules(), "reconstructed-phase43-algebra")

    def close(self) -> None:
        self.db.close()

    def __enter__(self):
        return self

    def __exit__(self, *exc):
        self.close()

    def _get(self, key: str):
        row = self.db.execute("SELECT value FROM meta WHERE key=?", (key,)).fetchone()
        if row is None:
            raise ValueError(f"database metadata is missing: {key}")
        return json.loads(row[0])

    def _set(self, key: str, value) -> None:
        self.db.execute(
            "INSERT INTO meta VALUES (?,?) ON CONFLICT(key) DO UPDATE SET value=excluded.value",
            (key, canonical_json(value)),
        )

    def _validate_metadata(self) -> None:
        if self._get("config") != self.config:
            raise ValueError("the immutable session configuration changed")
        self._options = _validated_options(self.config)
        stored_ranges = self._get("ranges")
        if not isinstance(stored_ranges, list) or len(stored_ranges) != len(self.config["girths"]):
            raise ValueError("size-exclusion ranges do not cover the declared girths")
        excluded_through = {}
        maximum = self.config["max_k"]
        for certificate in stored_ranges:
            verify_range(certificate)
            g, upper = certificate["girth"], certificate["odd_k_through"]
            if g not in self.config["girths"] or g in excluded_through:
                raise ValueError("duplicate or undeclared girth in stored ranges")
            if maximum is not None and upper > maximum:
                raise ValueError("stored size exclusion exceeds the configured window")
            excluded_through[g] = upper
        # These are historical proof inputs, not a request to apply whichever
        # stronger bound the current executable happens to implement.
        first_eligible = min(upper + 2 for upper in excluded_through.values())
        admitted = self._get("admitted_max_k")
        if type(admitted) is not int or admitted < 0:
            raise ValueError("invalid size admission frontier")
        if admitted and (
            admitted % 2 == 0 or admitted < first_eligible
            or (maximum is not None and admitted > maximum)
        ):
            raise ValueError("size admission frontier is outside the search window")
        expected_count = 0
        for g in self.config["girths"]:
            first = excluded_through[g] + 2
            if first <= admitted:
                expected_count += (admitted - first) // 2 + 1
        rows = list(self.db.execute("SELECT k,girth,status FROM dimensions"))
        if len(rows) != expected_count:
            raise ValueError("dimension ledger has a gap below the admission frontier")
        for row in rows:
            k, g = row["k"], row["girth"]
            if (
                k < 1 or k % 2 == 0 or k > admitted
                or g not in excluded_through or k <= excluded_through[g]
                or row["status"] not in ("OPEN", *_CLOSED)
            ):
                raise ValueError("invalid dimension in the admission ledger")
        cursor = self._get("cursor")
        if cursor is not None and (
            not isinstance(cursor, list) or len(cursor) != 2
            or any(type(value) is not int for value in cursor)
            or not any((row["k"], row["girth"]) == tuple(cursor) for row in rows)
        ):
            raise ValueError("invalid scheduler cursor")
        self._excluded_through = excluded_through

    def validate_resume_options(self, options: dict) -> None:
        """Check explicit overrides without rewriting a historical configuration."""
        if not isinstance(options, dict) or options.keys() - (_SESSION_V2_FIELDS - {"schema"}):
            raise ValueError("invalid resume option fields")
        requested = configuration(**{**self._options, **options})
        if requested != {"schema": "portsearch-session-v2", **self._options}:
            raise ValueError(_OPTIONS_DIFFER)

    @contextmanager
    def _search_lock(self):
        if self._readonly:
            raise ValueError("read-only database")
        with self.path.open("rb") as handle:
            try:
                fcntl.flock(handle, fcntl.LOCK_EX | fcntl.LOCK_NB)
            except BlockingIOError as exc:
                raise ValueError("another search process owns this database") from exc
            try:
                yield
            finally:
                fcntl.flock(handle, fcntl.LOCK_UN)

    def rules(self, *, active=False) -> list[dict]:
        condition = " WHERE active=1" if active else ""
        return [
            json.loads(row["proof"])
            for row in self.db.execute("SELECT proof FROM rules" + condition + " ORDER BY id")
        ]

    def _learn(self, rules, origin: str) -> int:
        if not rules:
            return 0
        added = 0
        existing = {
            row["id"]: (
                frozenset(tuple(word) for word in json.loads(row["proof"])["premises"]),
                bool(row["active"]),
            )
            for row in self.db.execute("SELECT id,proof,active FROM rules")
        }
        for rule in rules:
            rule_id = verify_rule(rule)
            if rule_id in existing:
                continue
            premises = frozenset(tuple(word) for word in rule["premises"])
            active = not any(flag and old <= premises for old, flag in existing.values())
            if active:
                for old_id, (old, flag) in list(existing.items()):
                    if flag and premises < old:
                        self.db.execute("UPDATE rules SET active=0 WHERE id=?", (old_id,))
                        existing[old_id] = old, False
            self.db.execute(
                "INSERT INTO rules VALUES (?,?,?,?)",
                (rule_id, canonical_json(rule), int(active), origin),
            )
            existing[rule_id] = premises, active
            added += 1
        if added:
            self._set("library_version", self._get("library_version") + 1)
        return added

    def import_rules(self, rules: list[dict]) -> dict:
        """Admit algebra proofs, then revisit saved unresolved complete graphs."""
        for rule in rules:
            verify_rule(rule)
        with self._search_lock(), self.db:
            added = self._learn(rules, "explicit-import")
            rejected, affected = self._recheck_candidates() if added else (0, set())
            self._refresh_closed_statuses(affected)
        return {"admitted_rules": added, "newly_rejected_saved_candidates": rejected}

    def _first_eligible_k(self) -> int:
        return min(upper + 2 for upper in self._excluded_through.values())

    def _next_k(self) -> int | None:
        last = self._get("admitted_max_k")
        k = last + 2 if last else self._first_eligible_k()
        maximum = self.config["max_k"]
        return None if maximum is not None and k > maximum else k

    def _admit(self) -> bool:
        k = self._next_k()
        if k is None:
            return False
        if k > 2**63 - 1:
            raise ValueError("next size exceeds this SQLite scheduler's integer range")
        for girth in self.config["girths"]:
            if k <= self._excluded_through[girth]:
                continue
            self.db.execute(
                "INSERT INTO dimensions(k,girth,status,frontier,counters) VALUES (?,?,?,?,?)",
                (k, girth, "OPEN", "[[]]", "{}"),
            )
        self._set("admitted_max_k", k)
        return True

    def _choose_dimension(self):
        rows = list(self.db.execute("SELECT * FROM dimensions WHERE status='OPEN' ORDER BY k,girth"))
        cursor = self._get("cursor")
        if cursor is not None:
            after = [row for row in rows if (row["k"], row["girth"]) > tuple(cursor)]
            if after:
                return after[0]
        elif rows:
            return rows[0]
        # A round ends here. Admit one more odd size before revisiting old ones.
        with self.db:
            self._admit()
            self._set("cursor", None)
        return self.db.execute(
            "SELECT * FROM dimensions WHERE status='OPEN' ORDER BY k,girth LIMIT 1"
        ).fetchone()

    def _terminals(self, k: int, girth: int) -> list[dict]:
        return [
            {"address": json.loads(row["address"]), "certificate": json.loads(row["certificate"])}
            for row in self.db.execute(
                "SELECT address,certificate FROM terminals WHERE k=? AND girth=?",
                (k, girth),
            )
        ]

    def _engine(self, row) -> SearchEngine:
        key = row["k"], row["girth"]
        cached = self._engines.get(key)
        if cached is not None and cached[0] == row["revision"]:
            self._engines.move_to_end(key)
            return cached[1]
        options = {
            "k": row["k"], "girth": row["girth"],
            **{field: self._options[field] for field in _SEARCH_POLICY_FIELDS},
        }
        if row["snapshot"] is None:
            engine = SearchEngine(**options, rules=self.rules(active=True))
            if json.loads(row["frontier"]) != [[]] or self._terminals(*key):
                raise ValueError("unstarted dimension has a nonempty search history")
        else:
            engine = SearchEngine(**options, snapshot=json.loads(row["snapshot"]))
        saved_frontier = json.loads(row["frontier"])
        if row["snapshot"] is not None and engine.frontier() != saved_frontier:
            raise ValueError("snapshot and saved coverage frontier disagree")
        if self._verified_revisions.get(key) != row["revision"]:
            verify_coverage(
                *key, self._terminals(*key), saved_frontier, rules=self.rules(),
            )
            self._verified_revisions[key] = row["revision"]
        self._engines[key] = row["revision"], engine
        while len(self._engines) > 8:
            self._engines.popitem(last=False)
        return engine

    def _replace_terminal(self, k: int, girth: int, terminal: dict) -> None:
        address = canonical_json(terminal["address"])
        certificate = terminal["certificate"]
        # An independently checked ancestor cut supersedes all visited children.
        if terminal["address"]:
            clause = "address LIKE ?"
            args = (address[:-1] + ",%",)
        else:
            clause = "1"
            args = ()
        descendant_candidates = list(self.db.execute(
            f"SELECT address,graph FROM candidates WHERE k=? AND girth=? AND status='UNRESOLVED' AND {clause}",
            (k, girth, *args),
        ))
        for candidate in descendant_candidates:
            verify_rejection(json.loads(candidate["graph"]), certificate, girth=girth, rules=self.rules())
            self.db.execute(
                "UPDATE candidates SET status='REJECTED',rejection=? WHERE k=? AND girth=? AND address=?",
                (canonical_json(certificate), k, girth, candidate["address"]),
            )
        self.db.execute(
            f"DELETE FROM terminals WHERE k=? AND girth=? AND {clause}",
            (k, girth, *args),
        )
        self.db.execute(
            "INSERT INTO terminals VALUES (?,?,?,?) ON CONFLICT(k,girth,address) "
            "DO UPDATE SET certificate=excluded.certificate",
            (k, girth, address, canonical_json(certificate)),
        )

    def _events(self, k: int, girth: int, event: dict, checked_library: int) -> None:
        self._learn(event.get("learned_rules", ()), f"search-k{k}-g{girth}")
        for terminal in event.get("terminals", ()):
            self._replace_terminal(k, girth, terminal)
        for candidate in event.get("candidates", ()):
            data = candidate["graph"]
            verify_graph(data, complete=True)
            self.db.execute(
                "INSERT INTO candidates VALUES (?,?,?,?,?,'UNRESOLVED',NULL,?)",
                (
                    k, girth, canonical_json(candidate["address"]),
                    fingerprint(data), canonical_json(data), checked_library,
                ),
            )

    def _recheck_candidates(self) -> tuple[int, set[tuple[int, int]]]:
        version = self._get("library_version")
        changed = 0
        affected = set()
        rows = list(self.db.execute(
            "SELECT * FROM candidates WHERE status='UNRESOLVED' AND checked_library<?",
            (version,),
        ))
        if not rows:
            return 0, affected
        rules = self.rules(active=True)
        for row in rows:
            data = json.loads(row["graph"])
            if fingerprint(data) != row["graph_hash"]:
                raise ValueError("saved candidate fingerprint mismatch")
            graph = _graph_from_dump(data)
            certificate = check_full(graph, girth=row["girth"], rules=rules)
            if certificate is not None:
                verify_rejection(data, certificate, girth=row["girth"], rules=rules)
                self.db.execute(
                    "UPDATE terminals SET certificate=? WHERE k=? AND girth=? AND address=?",
                    (canonical_json(certificate), row["k"], row["girth"], row["address"]),
                )
                self.db.execute(
                    "UPDATE candidates SET status='REJECTED',rejection=? "
                    "WHERE k=? AND girth=? AND address=?",
                    (canonical_json(certificate), row["k"], row["girth"], row["address"]),
                )
                changed += 1
                affected.add((row["k"], row["girth"]))
            self.db.execute(
                "UPDATE candidates SET checked_library=? WHERE k=? AND girth=? AND address=?",
                (version, row["k"], row["girth"], row["address"]),
            )
        return changed, affected

    def _refresh_closed_statuses(self, affected=()) -> None:
        pending = {
            (row["k"], row["girth"]): row
            for row in self.db.execute(
                "SELECT * FROM dimensions WHERE frontier='[]' AND status='OPEN'"
            )
        }
        for key in affected:
            row = self.db.execute(
                "SELECT * FROM dimensions WHERE k=? AND girth=? AND frontier='[]'", key,
            ).fetchone()
            if row is not None:
                pending[key] = row
        if not pending:
            return
        rules = self.rules()
        for row in pending.values():
            result = verify_coverage(
                row["k"], row["girth"], self._terminals(row["k"], row["girth"]), [], rules=rules,
            )
            self.db.execute(
                "UPDATE dimensions SET status=? WHERE k=? AND girth=?",
                (result["status"], row["k"], row["girth"]),
            )

    def run(self, steps: int, *, seconds: float | None = None) -> dict:
        if type(steps) is not int or steps < 0:
            raise ValueError("steps must be a nonnegative integer")
        if seconds is not None and (not isinstance(seconds, (int, float)) or not 0 < seconds < float("inf")):
            raise ValueError("seconds must be finite and positive")
        self._validate_metadata()
        if self._get("implementation") != implementation_fingerprint():
            raise ValueError("implementation changed since this checkpoint; audit it or start a new database")
        started = time.perf_counter()
        spent = 0
        with self._search_lock():
            while spent < steps:
                if seconds is not None and time.perf_counter() - started >= seconds:
                    break
                row = self._choose_dimension()
                if row is None:
                    break
                key = row["k"], row["girth"]
                engine = self._engine(row)
                committed = False
                try:
                    before = json.loads(row["counters"]).get("work", 0)
                    checked_library = self._get("library_version")
                    refresh = engine.add_rules(self.rules(active=True))
                    event = engine.advance(min(self.config["quantum"], steps - spent))
                    used = event["counters"]["work"] - before
                    if used < 0:
                        raise ValueError("engine work counter moved backwards")
                    snapshot, frontier = engine.snapshot(), engine.frontier()
                    with self.db:
                        self._events(*key, refresh, checked_library)
                        self._events(*key, event, checked_library)
                        cursor = self.db.execute(
                            "UPDATE dimensions SET snapshot=?,frontier=?,counters=?,revision=revision+1 "
                            "WHERE k=? AND girth=? AND revision=?",
                            (
                                canonical_json(snapshot), canonical_json(frontier),
                                canonical_json(event["counters"]), *key, row["revision"],
                            ),
                        )
                        if cursor.rowcount != 1:
                            raise ValueError("checkpoint was modified by another writer")
                        self._set("cursor", list(key))
                        self._set("quanta", self._get("quanta") + 1)
                        self._set("work", self._get("work") + used)
                        _, affected = self._recheck_candidates()
                        self._refresh_closed_statuses(affected)
                    committed = True
                finally:
                    # SQLite rollback must also discard the advanced in-memory DFS.
                    if not committed:
                        self._engines.pop(key, None)
                        self._verified_revisions.pop(key, None)
                self._engines[key] = row["revision"] + 1, engine
                self._verified_revisions[key] = row["revision"] + 1
                spent += used
                if used == 0 and engine.frontier():
                    raise ValueError("engine made no progress with an open frontier")
        return {
            "work_this_run": spent,
            "seconds_this_run": time.perf_counter() - started,
            "budget_exhausted": spent >= steps,
            **self.status(),
        }

    def status(self) -> dict:
        self._validate_metadata()
        closed = self.db.execute(
            "SELECT k,girth,status,frontier FROM dimensions WHERE status!='OPEN'"
        ).fetchall()
        if closed:
            rules = self.rules()
            for row in closed:
                result = verify_coverage(
                    row["k"], row["girth"], self._terminals(row["k"], row["girth"]),
                    json.loads(row["frontier"]), rules=rules,
                )
                if result["status"] != row["status"]:
                    raise ValueError("cached closed status has no matching coverage proof")
        dimensions = [
            {
                "k": row["k"], "vertices": 7 * row["k"], "formal_U_terms": 3 * row["k"],
                "minimum_girth": row["girth"], "status": row["status"],
                "counters": json.loads(row["counters"]),
            }
            for row in self.db.execute("SELECT * FROM dimensions ORDER BY k,girth")
        ]
        unresolved = self.db.execute(
            "SELECT count(*) FROM candidates WHERE status='UNRESOLVED'"
        ).fetchone()[0]
        open_count = sum(row["status"] == "OPEN" for row in dimensions)
        window_complete = (
            self._next_k() is None and open_count == 0
            and all(row["status"] in _CLOSED for row in dimensions)
        )
        return {
            "schema": _SCHEMA,
            "scope": _SCOPE,
            "config": self.config,
            "implementation_sha256": self._get("implementation"),
            "admitted_max_k": self._get("admitted_max_k"),
            "next_unadmitted_k": self._next_k(),
            "checked_girth_exclusion_ranges": self._get("ranges"),
            "work_total": self._get("work"),
            "quanta": self._get("quanta"),
            "rules_total": self.db.execute("SELECT count(*) FROM rules").fetchone()[0],
            "active_rule_antichain": self.db.execute("SELECT count(*) FROM rules WHERE active=1").fetchone()[0],
            "unresolved_complete_graphs": unresolved,
            "window_complete": window_complete,
            "window_excluded_in_scope": (
                window_complete and unresolved == 0
                and all(row["status"] == "CHECKED_EXCLUDED_IN_SCOPE" for row in dimensions)
            ),
            "torsion_free_counterexample_certified": False,
            "dimensions": dimensions,
        }

    def audit(self) -> dict:
        """Read-only algebra and exact search-tree coverage replay."""
        self._validate_metadata()
        rules = self.rules()
        for rule in rules:
            verify_rule(rule)
        ranges = [verify_range(certificate) for certificate in self._get("ranges")]
        results = []
        unresolved_leaves = set()
        for row in self.db.execute("SELECT * FROM dimensions ORDER BY k,girth").fetchall():
            terminals = self._terminals(row["k"], row["girth"])
            for terminal in terminals:
                if terminal["certificate"]["kind"] == "unresolved":
                    unresolved_leaves.add((
                        row["k"], row["girth"], canonical_json(terminal["address"]),
                        terminal["certificate"]["graph_sha256"],
                    ))
            result = verify_coverage(
                row["k"], row["girth"], terminals,
                json.loads(row["frontier"]), rules=rules,
            )
            if row["status"] in _CLOSED and row["status"] != result["status"]:
                raise ValueError("saved closed status disagrees with the independent coverage proof")
            results.append({"k": row["k"], "minimum_girth": row["girth"], **result})
        unresolved_candidates = set()
        for row in self.db.execute("SELECT * FROM candidates"):
            data = json.loads(row["graph"])
            verify_graph(data, complete=True)
            if fingerprint(data) != row["graph_hash"]:
                raise ValueError("saved candidate fingerprint mismatch")
            if row["status"] == "REJECTED":
                verify_rejection(data, json.loads(row["rejection"]), girth=row["girth"], rules=rules)
            elif row["status"] == "UNRESOLVED":
                unresolved_candidates.add((row["k"], row["girth"], row["address"], row["graph_hash"]))
                terminal = self.db.execute(
                    "SELECT certificate FROM terminals WHERE k=? AND girth=? AND address=?",
                    (row["k"], row["girth"], row["address"]),
                ).fetchone()
                if terminal is None or json.loads(terminal[0]) != {
                    "kind": "unresolved", "graph_sha256": row["graph_hash"],
                }:
                    raise ValueError("unresolved candidate is not bound to its coverage leaf")
            else:
                raise ValueError("invalid saved candidate status")
        if unresolved_candidates != unresolved_leaves:
            raise ValueError("unresolved coverage leaves and saved candidates disagree")
        complete = self._next_k() is None and all(
            item["status"] != "CHECKED_PARTIAL" for item in results
        )
        unknown = any(item["status"] == "CHECKED_EXHAUSTED_WITH_UNRESOLVED" for item in results)
        status = (
            "CHECKED_PARTIAL" if not complete else
            "CHECKED_EXHAUSTED_WITH_UNRESOLVED" if unknown else
            "CHECKED_EXCLUDED_IN_SCOPE"
        )
        return {
            "status": status, "scope": _SCOPE,
            "rules_replayed": len(rules), "ranges": ranges, "dimensions": results,
            "torsion_free_counterexample_certified": False,
        }

    def export_rules(self) -> dict:
        return {
            "schema": "portsearch-rule-library-v1",
            "rules": self.rules(active=True),
            "scope": "necessary conditions for successful uniform odd B graphs, independent of k and girth",
        }

    def export_candidates(self) -> dict:
        return {
            "schema": "portsearch-candidates-v1",
            "status": "UNRESOLVED_NOT_TORSION_FREE_CERTIFICATES",
            "candidates": [
                {
                    "k": row["k"], "minimum_girth": row["girth"],
                    "address": json.loads(row["address"]),
                    "graph_sha256": row["graph_hash"], "graph": json.loads(row["graph"]),
                }
                for row in self.db.execute(
                    "SELECT * FROM candidates WHERE status='UNRESOLVED' ORDER BY k,girth,address"
                )
            ],
        }
