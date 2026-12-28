"""Bounded two-sided support discovery. Only independent replay admits a cut."""
from .rectangle_verify import verify_rectangle
from .support import _NativeWorker, _build_native
from .verify import _fields, _integer, _sequence, verify_graph

# Includes the ten D-tree sites. The native worker uses a short-cycle window
# on larger graphs; omission is never a mathematical size restriction.
ACTIVE_SITES = 128
MAX_WORK = 8_000_000


class RectangleWorker(_NativeWorker):
    def __init__(self):
        super().__init__(_build_native('rectangle_support', 'rectangle'))
        self.stats = dict(rectangle_work_used=0, rectangle_limits=0, rectangle_windowed=0)

    def propose(self, graph, *, max_work=1_000_000, anchor=0, timeout=30):
        """Return a checked TF-conditional proof or None; no search result proves failure."""
        proof, _ = self._propose_on_verified(verify_graph(graph.dump()), max_work, anchor, timeout)
        return proof

    def _propose_on_verified(self, graph, max_work, anchor=0, timeout=30):
        size = len(graph.types)
        _integer(max_work, 'Rectangle work', maximum=MAX_WORK)
        _integer(anchor, 'D anchor', maximum=size-1)
        _integer(size, 'Native rectangle host size', maximum=1_000_000)
        selected = [i for i, t in enumerate(graph.types) if t in (1, 3, 5)]
        if size != sum(graph.inventory) or len(selected) % 2 != 1:
            raise ValueError('Rectangle discovery requires the full odd named inventory')
        edges = sorted(graph.edges)
        wire = f'{size} {len(edges)} {len(selected)} {ACTIVE_SITES} {anchor} {max_work}\n'
        wire += ''.join(f'{q} {u} {v}\n' for q, u, v in edges)
        wire += ' '.join(map(str, selected))+'\n'
        proposal = self._query(wire, timeout)
        _fields(proposal, ('status', 'work', 'active', 'bounds', 'epochs'), 'Native rectangle result')
        spent = _integer(proposal['work'], 'Rectangle discovery work', maximum=max_work)
        _integer(proposal['active'], 'Active host size', maximum=min(size, ACTIVE_SITES-10))
        self.stats['rectangle_work_used'] += spent
        self.stats['rectangle_windowed'] += size+10 > ACTIVE_SITES
        self.stats['rectangle_limits'] += proposal['status'] == 'limit'
        epochs = _sequence(proposal['epochs'], 'Native rectangle epochs')
        if proposal['status'] != 'proposal':
            if proposal['status'] not in ('open', 'limit') or epochs:
                raise ValueError('Invalid native rectangle response; no exclusion admitted')
            return None, None
        # Convert host-local slots to a portable sorted guard. The worker's
        # parity counters, active set and work report are never proof inputs.
        used = set()
        for epoch in epochs:
            if len(_sequence(epoch, 'Native rectangle epoch')) != 3:
                raise ValueError('Malformed native rectangle epoch')
            for slot in _sequence(epoch[0], 'Native rectangle seeds'):
                used.add(_integer(slot, 'Native rectangle edge', maximum=len(edges)-1))
        slots = sorted(used)
        index = {slot: i for i, slot in enumerate(slots)}
        for epoch in epochs:
            epoch[0] = [index[slot] for slot in epoch[0]]
        certificate = {'kind': 'rectangle_support_v1', 'anchor': anchor,
                       'edges': [list(edges[slot]) for slot in slots], 'epochs': epochs}
        return certificate, verify_rectangle(graph, certificate)
