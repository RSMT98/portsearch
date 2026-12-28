"""Persistent untrusted native discovery with independent proof admission."""

import hashlib
import os
from pathlib import Path
import select
import shutil
import subprocess
import tempfile

from .support_verify import verify_support
from .verify import verify_graph

D = ((), (1,), (2,), (6,), (0, 6), (1, 6), (0, 2),
     (6, 2), (0, 6, 2), (1, 6, 2))


def build_worker():
    """Compile an immutable source-addressed binary into the user's cache."""
    return _build_native('potential_support', 'support')


def _build_native(stem, prefix, *, flags=()):
    source = Path(__file__).with_name('native') / (stem + '.cpp')
    compiler = shutil.which(os.environ.get('CXX', 'c++'))
    if compiler is None:
        raise ValueError('Install a C++17 compiler to use native search')
    version = subprocess.run([compiler, '--version'], check=True, capture_output=True).stdout
    fingerprint = hashlib.sha256(source.read_bytes()+version+b'-O3 -std=c++17')
    for flag in flags:
        fingerprint.update(b'\0'+flag.encode())
    for header in sorted(source.parent.glob('*.hpp')):
        fingerprint.update(header.name.encode() + b'\\0' + header.read_bytes() + b'\\0')
    digest = fingerprint.hexdigest()
    cache = Path(os.environ.get('XDG_CACHE_HOME', Path.home()/'.cache')) / 'portsearch'
    cache.mkdir(parents=True, exist_ok=True)
    target = cache / (prefix + '-' + digest)
    if not target.exists():
        fd, temporary = tempfile.mkstemp(prefix='build-', dir=cache)
        os.close(fd)
        try:
            built = subprocess.run([compiler, '-O3', '-std=c++17', *flags, str(source), '-o', temporary],
                                   capture_output=True, text=True, timeout=120)
            if built.returncode:
                raise ValueError('Native worker build failed: '+built.stderr[-2000:])
            os.replace(temporary, target)
        finally:
            if os.path.exists(temporary):
                os.unlink(temporary)
    return target


class _NativeWorker:
    """One persistent support-proposal subprocess, never a proof checker."""

    def __init__(self, binary):
        self.binary = binary
        self.process = subprocess.Popen([str(self.binary)], stdin=subprocess.PIPE,
                                        stdout=subprocess.PIPE, text=True, bufsize=1)

    def close(self):
        if self.process.poll() is None:
            self.process.stdin.close()
            try:
                self.process.wait(timeout=2)
            except subprocess.TimeoutExpired:
                self.process.kill()
                self.process.wait()
        self.process.stdout.close()

    def __enter__(self):
        return self

    def __exit__(self, *_):
        self.close()

    def _query(self, data, timeout):
        import json
        if self.process.poll() is not None:
            raise ValueError('The native support worker stopped; no exclusion admitted')
        self.process.stdin.write(data)
        self.process.stdin.flush()
        if not select.select([self.process.stdout], [], [], timeout)[0]:
            self.process.kill()
            self.process.wait()
            raise ValueError('Native support timeout; no exclusion admitted')
        line = self.process.stdout.readline()
        if not line:
            raise ValueError('The native support worker returned no proof')
        return json.loads(line)


class SupportWorker(_NativeWorker):
    """One reusable process; a budget failure returns no exclusion certificate."""

    def __init__(self):
        super().__init__(build_worker())

    def propose(self, graph, *, max_work=1000000, anchor=0, timeout=30):
        """Return a checked partial-edge support proof, or None on UNKNOWN."""
        proof, _ = self._propose_on_verified(verify_graph(graph.dump()), max_work, anchor, timeout)
        return proof

    def _propose_on_verified(self, graph, max_work, anchor=0, timeout=30):
        """Use a checker-owned graph and return the admitted proof and its guard."""
        if type(max_work) is not int or max_work < 0:
            raise ValueError('Support work must be a nonnegative integer')
        if len(graph.types) != sum(graph.inventory) or sum(graph.inventory[t] for t in (1,3,5))%2 != 1:
            raise ValueError('Support discovery requires the full odd host inventory')
        if type(anchor) is not int or not 0 <= anchor < len(graph.types):
            raise ValueError('Invalid D anchor')
        edges = sorted(graph.edges)
        present = len(edges)
        # Numbered original edge slots are fixed by the full host inventory.
        from .model import TYPES
        capacity = sum(len(TYPES[t]) for t in graph.types)//2
        prefixes, size = {(): anchor}, len(graph.types)
        for word in D:
            for length in range(1,len(word)+1):
                prefix = word[:length]
                if prefix not in prefixes:
                    prefixes[prefix] = size
                    edges.append((prefix[-1],prefixes[prefix[:-1]],size))
                    size += 1
        ends = [prefixes[w] for w in D]
        selected = [v for v,t in enumerate(graph.types) if t in (1,3,5)]
        data = f'{size} {len(edges)} {len(ends)} {len(selected)} {max_work}\n'
        data += ''.join(' '.join(map(str,e))+'\n' for e in edges)
        data += ' '.join(map(str,ends))+'\n'+' '.join(map(str,selected))+'\n'
        proposal = self._query(data, timeout)
        if proposal['status'] != 'EXCLUDED':
            return None, None
        # Discovery packs the present edges. The evidence contract reserves
        # the full host capacity before the synthetic D tree. A partial input
        # therefore leaves a gap in its proof IDs, with no guessed edges.
        used = set()

        def reindex(path):
            if present == capacity:
                used.update(path)
                return
            for pos, index in enumerate(path):
                if type(index) is not int or not 0 <= index < len(edges):
                    raise ValueError('Invalid native path edge ID')
                if index < present:
                    used.add(index)
                else:
                    path[pos] += capacity - present

        for step in proposal['steps']:
            if step['kind'] == 'fold':
                reindex(step['edge_ids'])
            elif step['kind'] == 'path':
                for path in step['edge_ids']:
                    reindex(path)
            elif step['kind'] == 'TF_root':
                for pair in step['paths']:
                    for path in pair:
                        reindex(path)
            else:
                raise ValueError('Unsupported native step')
        certificate = {'kind':'potential_support_v1','anchor':anchor,
                       'edges':[{'id':i,'edge':list(edges[i])} for i in sorted(used) if i<capacity],
                       'steps':proposal['steps']}
        return certificate, verify_support(graph, certificate)
