#!/usr/bin/env python3
"""Build Lean tiling certificates (GoldbergRevisited.Cert) from the study data and simulate `Cert.check` exactly.

Usage: python3 gen_certs.py <pentahedra.json> <entry> [<entry> ...]

For each entry: the representative corners (Goldberg's letters, as in the study README), the pieces of one period and the
lattice from `certificate_data`; for each piece a vertex bijection whose affine map is orthogonal (rational) gives the
motion `v -> A v + t`; candidate normals are chosen greedily from the face normals and edge cross products of the copies;
the piece is triangulated by a fan from its first corner. The script runs the same Boolean checks as `Cert.check`
(same loop order and the same normal order) in exact rational arithmetic and prints the Lean definition, plus the
number of dot products the separation check evaluates (a proxy for the kernel cost).
"""
import itertools
import json
import sys
from fractions import Fraction as Fr


def sub(a, b): return tuple(x - y for x, y in zip(a, b))
def add(a, b): return tuple(x + y for x, y in zip(a, b))
def dot(a, b): return sum(x * y for x, y in zip(a, b))
def cross(a, b): return (a[1]*b[2]-a[2]*b[1], a[2]*b[0]-a[0]*b[2], a[0]*b[1]-a[1]*b[0])
def det3(a, b, c): return dot(a, cross(b, c))
def mv(M, v): return tuple(sum(M[i][j]*v[j] for j in range(3)) for i in range(3))


def prim(n):
    """primitive integer vector on the line of n, first non-zero coordinate positive"""
    import math
    den = 1
    for x in n:
        den = den * Fr(x).denominator // math.gcd(den, Fr(x).denominator)
    v = [int(Fr(x) * den) for x in n]
    g = 0
    for x in v:
        g = math.gcd(g, abs(x))
    v = [x // g for x in v]
    for x in v:
        if x != 0:
            if x < 0:
                v = [-y for y in v]
            break
    return tuple(v)


def facets(pts):
    """facets of the convex hull: list of (normal, vertex indices in cyclic order)"""
    out = {}
    n = len(pts)
    for i, j, k in itertools.combinations(range(n), 3):
        nm = cross(sub(pts[j], pts[i]), sub(pts[k], pts[i]))
        if nm == (0, 0, 0):
            continue
        s = [dot(nm, sub(p, pts[i])) for p in pts]
        if all(x <= 0 for x in s) or all(x >= 0 for x in s):
            key = frozenset(q for q in range(n) if s[q] == 0)
            if key not in out:
                if all(x >= 0 for x in s):
                    nm = tuple(-x for x in nm)
                out[key] = nm
    res = []
    for key, nm in out.items():
        idx = sorted(key)
        c = tuple(sum(pts[q][r] for q in idx) / Fr(len(idx)) for r in range(3))
        # cyclic order around the outward normal
        base = sub(pts[idx[0]], c)
        def ang_key(q):
            v = sub(pts[q], c)
            x = dot(v, base)
            y = dot(cross(base, v), nm)
            # quadrant + slope ordering, exact
            if y == 0 and x > 0:
                return (0, 0)
            if y > 0:
                return (1, -x / (abs(x) + abs(y)))
            if y == 0:
                return (2, 0)
            return (3, x / (abs(x) + abs(y)))
        res.append((nm, sorted(idx, key=ang_key)))
    return res


def edges_of(pts):
    E = set()
    for nm, cyc in facets(pts):
        for a, b in zip(cyc, cyc[1:] + cyc[:1]):
            E.add((min(a, b), max(a, b)))
    return sorted(E)


def motion_to(src, dst):
    """an orthogonal affine map sending the list src onto the set dst (some bijection), or None"""
    m = len(src)
    # four affinely independent source points
    for quad in itertools.combinations(range(m), 4):
        a = src[quad[0]]
        if det3(sub(src[quad[1]], a), sub(src[quad[2]], a), sub(src[quad[3]], a)) != 0:
            break
    S = [sub(src[q], src[quad[0]]) for q in quad[1:]]
    Sinv_det = det3(*S)
    dset = set(dst)
    for img in itertools.permutations(range(len(dst)), 4):
        b = dst[img[0]]
        T = [sub(dst[q], b) for q in img[1:]]
        # A S_k = T_k  (columns); solve A = T S^-1
        # S as columns matrix Sm[i][k] = S[k][i]
        Sm = [[S[k][i] for k in range(3)] for i in range(3)]
        Tm = [[T[k][i] for k in range(3)] for i in range(3)]
        # inverse of Sm
        c = [cross(S[1], S[2]), cross(S[2], S[0]), cross(S[0], S[1])]
        Sinv = [[c[i][j] / Fr(Sinv_det) for j in range(3)] for i in range(3)]
        A = [[sum(Tm[i][k] * Sinv[k][j] for k in range(3)) for j in range(3)] for i in range(3)]
        ok = all(sum(A[r][i] * A[r][j] for r in range(3)) == (1 if i == j else 0) for i in range(3) for j in range(3))
        if not ok:
            continue
        t = sub(b, mv(A, a))
        imgs = [add(mv(A, p), t) for p in src]
        if set(imgs) == dset and len(set(imgs)) == len(src):
            return A, t
    return None


def rng(K): return list(range(-K, K + 1))


class Cert:
    def __init__(self, corners, mots, basis, reach, normals, tets):
        self.corners, self.mots, self.basis, self.reach, self.normals, self.tets = corners, mots, basis, reach, normals, tets
        self.m = len(mots)
        self.copies = [[add(mv(A, v), t) for v in corners] for (A, t) in mots]
        self.delta = det3(*basis)
        self.ops = 0

    def lat(self, x): return tuple(sum(x[q] * self.basis[q][i] for q in range(3)) for i in range(3))

    def sepN(self, n, U, W):
        self.ops += len(U) + len(W)
        hu = max(dot(n, u) for u in U); lu = min(dot(n, u) for u in U)
        hw = max(dot(n, w) for w in W); lw = min(dot(n, w) for w in W)
        return hu <= lw or hw <= lu

    def sepAny(self, U, W, ns=None):
        for n in (self.normals if ns is None else ns):
            if self.sepN(n, U, W):
                return n
        return None

    def pairs(self):
        for i in range(self.m):
            for j in range(self.m):
                for a in rng(self.reach):
                    for b in rng(self.reach):
                        for d in rng(self.reach):
                            if i == j and a == b == d == 0:
                                continue
                            sh = self.lat((a, b, d))
                            yield self.copies[i], [add(w, sh) for w in self.copies[j]]

    def tetpts(self, k, t): return [self.copies[k][q] for q in t]

    def check(self):
        r = {}
        r['ortho'] = all(all(sum(A[q][i] * A[q][j] for q in range(3)) == (1 if i == j else 0)
                             for i in range(3) for j in range(3)) for A, t in self.mots)
        r['normals'] = all(n != (0, 0, 0) for n in self.normals)
        r['det'] = self.delta > 0
        allc = [p for cp in self.copies for p in cp]
        ok = True
        for q in range(3):
            du = cross(self.basis[(q + 1) % 3], self.basis[(q + 2) % 3])
            vals = [dot(du, p) for p in allc]
            ok = ok and (max(vals) - min(vals) < (self.reach + 1) * self.delta)
        r['reach'] = ok
        self.ops = 0
        r['sep'] = all(self.sepAny(U, W) is not None for U, W in self.pairs())
        r['sep_ops'] = self.ops
        r['tetsIdx'] = all(all(q < len(self.corners) for q in t) for t in self.tets)
        r['tetSep'] = all(self.sepAny(self.tetpts(k, self.tets[p]), self.tetpts(k, self.tets[q])) is not None
                          for k in range(self.m) for p in range(len(self.tets)) for q in range(len(self.tets)) if p != q)
        vol = sum(abs(det3(sub(T[1], T[0]), sub(T[2], T[1]), sub(T[3], T[2]))) / Fr(6)
                  for k in range(self.m) for t in self.tets for T in [self.tetpts(k, t)])
        r['volQ'] = vol
        r['delta'] = self.delta
        r['vol'] = vol == self.delta
        r['all'] = all(r[x] for x in ['ortho', 'normals', 'det', 'reach', 'sep', 'tetsIdx', 'tetSep', 'vol'])
        return r


def fan_tets(pts):
    tets = []
    for nm, cyc in facets(pts):
        if 0 in cyc:
            continue
        for a, b in zip(cyc[1:-1], cyc[2:]):
            tets.append((0, cyc[0], a, b))
    return tets


def choose_normals(c, pool, tetpairs):
    """greedy: for every pair needing separation take a working normal (from the current list, else the pool)"""
    chosen = []
    count = {}
    work = list(c.pairs()) + tetpairs
    for U, W in work:
        n = c.sepAny(U, W, chosen)
        if n is None:
            n = c.sepAny(U, W, pool)
            if n is None:
                raise SystemExit('no separating normal in the pool')
            chosen.append(n)
    # reorder by how often each normal is the first one found, most used first; repeat
    for _ in range(3):
        count = {n: 0 for n in chosen}
        for U, W in work:
            count[c.sepAny(U, W, chosen)] += 1
        chosen = sorted(chosen, key=lambda n: -count[n])
        chosen = [n for n in chosen if count[n] > 0] or chosen
    return chosen


def build(corners, mots, basis, reach=1, tets=None):
    tets = tets or fan_tets(corners)
    c = Cert(corners, mots, basis, reach, [], tets)
    pool = []
    for cp in c.copies:
        for nm, cyc in facets(cp):
            p = prim(nm)
            if p not in pool:
                pool.append(p)
    for ax in [(1, 0, 0), (0, 1, 0), (0, 0, 1)]:
        if ax not in pool:
            pool.insert(0, ax)
    # tetrahedron faces (inner diagonal planes)
    for cp in c.copies:
        for t in tets:
            T = [cp[q] for q in t]
            for tri in itertools.combinations(T, 3):
                nm = cross(sub(tri[1], tri[0]), sub(tri[2], tri[0]))
                if nm != (0, 0, 0):
                    p = prim(nm)
                    if p not in pool:
                        pool.append(p)
    E = edges_of(corners)
    for cp in c.copies[:1]:
        pass
    edirs = []
    for cp in c.copies:
        for a, b in E:
            p = prim(sub(cp[b], cp[a]))
            if p not in edirs:
                edirs.append(p)
    for u, v in itertools.combinations(edirs, 2):
        nm = cross(u, v)
        if nm != (0, 0, 0):
            p = prim(nm)
            if p not in pool:
                pool.append(p)
    tetpairs = [(c.tetpts(k, tets[p]), c.tetpts(k, tets[q])) for k in range(c.m)
                for p in range(len(tets)) for q in range(len(tets)) if p != q]
    c.normals = choose_normals(c, pool, tetpairs)
    return c


def q(x):
    x = Fr(x)
    if x.denominator == 1:
        return str(x.numerator)
    return f"{x.numerator} / {x.denominator}"


def vec(v): return "![" + ", ".join(q(x) for x in v) + "]"


def lean(name, c):
    L = []
    L.append(f"/-- the corners -/\ndef {name}Corners : List Q3 := [" + ", ".join(vec(v) for v in c.corners) + "]\n")
    L.append(f"/-- the {c.m} placed copies -/\ndef {name}Mots : Fin {c.m} → Mot := ![")
    ms = []
    for A, t in c.mots:
        ms.append("  ⟨![" + ", ".join(vec(r) for r in A) + "], " + vec(t) + "⟩")
    L.append(",\n".join(ms) + "]\n")
    L.append(f"/-- the candidate normals -/\ndef {name}Normals : List Q3 :=\n  [" + ", ".join(vec(n) for n in c.normals) + "]\n")
    L.append(f"/-- the period basis -/\ndef {name}Basis : Fin 3 → Q3 := ![" + ", ".join(vec(b) for b in c.basis) + "]\n")
    L.append(f"def {name}Cert : Cert where\n  corners := {name}Corners\n  m := {c.m}\n  mot := {name}Mots\n"
             f"  basis := {name}Basis\n  reach := {c.reach}\n  normals := {name}Normals\n  tets := {c.tets}\n")
    return "\n".join(L).replace("), (", "), (")


def F3(v): return tuple(Fr(x) for x in v)


REPS = {
    '5-V': [(-1, 0, 0), ('-1/2', '1/2', '1/2'), ('-1/2', '-1/2', '1/2'), (1, 0, 0), ('1/2', '1/2', '1/2'), ('1/2', '-1/2', '1/2')],
    '5-VI-0': [(-1, 0, 0), ('-1/2', '1/2', '1/2'), ('-1/2', '-1/2', '1/2'), (0, 0, 0), ('1/2', '1/2', '1/2')],
    '5-VII': [(-1, 0, 0), ('-1/2', 0, '1/2'), ('-1/2', '1/2', '1/2'), (1, 0, 0), ('1/2', 0, '1/2'), ('1/2', '1/2', '1/2')],
}


def from_json(data, entry):
    e = data[entry]
    cd = e['certificate_data']
    corners = [F3(v) for v in REPS[entry]]
    pieces = [[F3(v) for v in p] for p in cd['pieces']]
    basis = [F3(v) for v in cd['lattice']]
    if det3(*basis) < 0:
        basis = [basis[1], basis[0], basis[2]]
    # choose a lattice basis (unimodular change, entries -1..1) and lattice shifts of the pieces (centroid lattice
    # coordinates in [0, 1)) so that the reach bound holds with reach 1
    import math
    def reduce(basis):
        # the shift along basis r changes only the dual-r coordinate, so each coordinate is reduced on its own:
        # put every copy's lowest value in [t, t + 1) for the best cut t
        c_ = [cross(basis[1], basis[2]), cross(basis[2], basis[0]), cross(basis[0], basis[1])]
        dl = det3(*basis)
        co = [[0, 0, 0] for _ in pieces]
        spread = 0
        for r in range(3):
            lo = [min(dot(c_[r], v) for v in p) / dl for p in pieces]
            hi = [max(dot(c_[r], v) for v in p) / dl for p in pieces]
            bestr = None
            for t in lo:
                sh = [math.floor(l - t) for l in lo]
                span = max(h - s_ for h, s_ in zip(hi, sh)) - min(l - s_ for l, s_ in zip(lo, sh))
                if bestr is None or span < bestr[0]:
                    bestr = (span, sh)
            spread = max(spread, bestr[0])
            for k in range(len(pieces)):
                co[k][r] = bestr[1][k]
        red = []
        for p, cc in zip(pieces, co):
            sh = tuple(sum(cc[r] * basis[r][i] for r in range(3)) for i in range(3))
            red.append([sub(v, sh) for v in p])
        return spread, red
    best = None
    for U in itertools.product((-1, 0, 1), repeat=9):
        Um = [U[0:3], U[3:6], U[6:9]]
        if det3(*Um) != 1:
            continue
        B2 = [tuple(sum(Um[i][k] * basis[k][j] for k in range(3)) for j in range(3)) for i in range(3)]
        sp, red = reduce(B2)
        if best is None or sp < best[0]:
            best = (sp, B2, red)
    sp, basis, pieces = best
    print(f"-- {entry}: basis {basis}, spread {sp} (reach 1 needs < 2)")
    mots = []
    for p in pieces:
        mt = motion_to(corners, p)
        if mt is None:
            raise SystemExit(f'{entry}: no orthogonal map onto a piece')
        mots.append(mt)
    return corners, mots, basis


def calib():
    cen = (Fr(1, 2),) * 3
    def ab(A): return (A, sub(cen, mv(A, cen)))
    Ms = [[[1,0,0],[0,1,0],[0,0,1]], [[1,0,0],[0,-1,0],[0,0,-1]], [[0,0,1],[0,1,0],[-1,0,0]], [[0,0,-1],[0,1,0],[1,0,0]],
          [[1,0,0],[0,0,1],[0,-1,0]], [[1,0,0],[0,0,-1],[0,1,0]]]
    corners = [F3(v) for v in [(0,0,0),(1,0,0),(1,1,0),(0,1,0),cen]]
    normals = [(1,0,0),(0,1,0),(0,0,1),(1,-1,0),(1,1,0),(1,0,-1),(1,0,1),(0,1,-1),(0,1,1)]
    c = Cert(corners, [ab(M) for M in Ms], [(1,0,0),(0,1,0),(0,0,1)], 1, normals, [(0,1,2,4),(0,2,3,4)])
    print('-- calibration pyrCert', c.check())


if __name__ == '__main__':
    data = json.load(open(sys.argv[1]))
    if sys.argv[2] == 'calib':
        calib(); sys.exit()
    for entry in sys.argv[2:]:
        corners, mots, basis = from_json(data, entry)
        c = build(corners, mots, basis)
        r = c.check()
        print(f"-- {entry}: m = {c.m}, normals = {len(c.normals)}, tets = {c.tets}, check = {r}")
        print(lean(entry.replace('-', '_').lower().replace('5_', 'g5'), c))
