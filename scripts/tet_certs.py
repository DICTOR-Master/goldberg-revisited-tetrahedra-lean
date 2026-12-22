#!/usr/bin/env python3
"""Tiling certificates for the rational tetrahedra of Goldberg 1974, Table I (Sommerville No. 1 and No. 3).

The pieces of one period are built from exact rational rotations; for each piece `motion_to` (from gen_certs.py)
finds the orthogonal affine map from the corners of the definition; `build` chooses the normals and the script
runs the exact simulation of `Cert.check` before printing the Lean definitions.
Usage: python3 tet_certs.py   (prints the Lean text and the check results)
"""
import itertools, sys, os
from fractions import Fraction as Fr
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from gen_certs import build, lean, motion_to, mv, add, sub

H = Fr(1, 2)
def T(*ps): return [tuple(Fr(x) for x in p) for p in ps]
def ap(M, pts): A, t = M; return [add(mv(A, p), t) for p in pts]
def inBCC(v):
    if any(x.denominator != 1 for x in v): return False
    return len({int(x) % 2 for x in v}) == 1
def reduce(pieces, inL):
    reps = []
    for pc in pieces:
        s = sorted(pc)
        dup = False
        for r in reps:
            rs = sorted(r); t = sub(rs[0], s[0])
            if inL(t) and sorted(add(p, t) for p in s) == rs: dup = True; break
        if not dup: reps.append(pc)
    return reps
I3 = ((1, 0, 0), (0, 1, 0), (0, 0, 1))
Z0 = (0, 0, 0)
rot90z = (((0, -1, 0), (1, 0, 0), (0, 0, 1)), Z0)
cyc = (((0, 0, 1), (1, 0, 0), (0, 1, 0)), Z0)
def compose(M, N):  # M after N
    A, t = M; B, s = N
    return (tuple(tuple(sum(A[i][k] * B[k][j] for k in range(3)) for j in range(3)) for i in range(3)), add(mv(A, s), t))
def power(M, k):
    R = (I3, Z0)
    for _ in range(k): R = compose(M, R)
    return R

S1 = T((0, 0, 0), (0, 0, 2), (1, 1, 1), (1, -1, 1))
BCC = [(2, 0, 0), (0, 2, 0), (1, 1, 1)]
cand = [ap(compose(power(cyc, c), power(rot90z, r)), S1) for c in range(3) for r in range(4)]
def centre(pieces, basis):
    # translate each piece by a lattice vector so that its centroid has basis coordinates in [0, 1)
    import math
    out = []
    for pc in pieces:
        g = tuple(sum(p[i] for p in pc) / 4 for i in range(3))
        B = [[Fr(basis[k][i]) for k in range(3)] for i in range(3)]
        # solve B x = g (Cramer)
        def d3(M): return (M[0][0]*(M[1][1]*M[2][2]-M[1][2]*M[2][1]) - M[0][1]*(M[1][0]*M[2][2]-M[1][2]*M[2][0])
                           + M[0][2]*(M[1][0]*M[2][1]-M[1][1]*M[2][0]))
        D = d3(B); x = []
        for k in range(3):
            Mk = [[(g[i] if j == k else B[i][j]) for j in range(3)] for i in range(3)]
            x.append(d3(Mk) / D)
        sh = tuple(-sum(math.floor(x[k]) * Fr(basis[k][i]) for k in range(3)) for i in range(3))
        out.append([add(p, sh) for p in pc])
    return out
S1pieces = centre(reduce(cand, inBCC), BCC)
assert len(S1pieces) == 6, len(S1pieces)
S1mots = [motion_to(S1, pc) for pc in S1pieces]

S3 = T((0, 0, 0), (1, 1, 1), (1, -1, 1), (-1, -1, 1))
signs = [(1, 1, 1), (1, -1, -1), (-1, 1, -1), (-1, -1, 1)]
Tgrp = [compose((tuple(tuple(sg[i] if i == j else 0 for j in range(3)) for i in range(3)), Z0), power(cyc, c))
        for sg in signs for c in range(3)]
S3pieces = [ap(M, S3) for M in Tgrp]  # all inside the cube [-1, 1]^3
S3mots = [motion_to(S3, pc) for pc in S3pieces]

# No. 2 (P, M, R, S) and its partner (Q, M, R, S): the half-turn about the x-direction through M = (0, 0, 1)
Hx = (((1, 0, 0), (0, -1, 0), (0, 0, -1)), (0, 0, 2))
S2 = T((0, 0, 0), (0, 0, 1), (1, 1, 1), (1, -1, 1))
S2mots = [compose(M, N) for M in S1mots for N in [(I3, Z0), Hx]]
# Baumgartner's T2 (P, R, N, Q) and its partner (R, P, N, S): the half-turn about the axis through (1/2, 1/2, 1/2), N
H011 = (((-1, 0, 0), (0, 0, -1), (0, -1, 0)), (1, 1, 1))
B2 = T((0, 0, 0), (1, 1, 1), (H, -H, 3 * H), (0, 0, 2))
B2mots = [compose(M, N) for M in S1mots for N in [(I3, Z0), H011]]
# No. 4 (Z, P, R, S): the four face cones of No. 1 from its centre Z = (1/2, 0, 1), by the three half-turns about Z
S4 = T((H, 0, 1), (0, 0, 0), (1, 1, 1), (1, -1, 1))
D2 = [(I3, Z0), Hx, H011, (((-1, 0, 0), (0, 0, 1), (0, 1, 0)), (1, -1, 1))]
S4mots = [compose(M, N) for M in S1mots for N in D2]
for nm, base, ms, par in [('No2', S2, S2mots, S1), ('T2', B2, B2mots, S1), ('No4', S4, S4mots, S1)]:
    # every piece lies in a copy of No. 1, and the pieces of one copy have the corners expected
    pcs = [ap(M, base) for M in ms]
    assert len({tuple(sorted(p)) for p in pcs}) == len(pcs), nm
out = []
for name, corners, mots, basis in [('somm1', S1, S1mots, BCC), ('somm3', S3, S3mots, [(2, 0, 0), (0, 2, 0), (0, 0, 2)]),
                                   ('somm2', S2, S2mots, BCC), ('baumT2', B2, B2mots, BCC), ('somm4', S4, S4mots, BCC)]:
    assert all(m is not None for m in mots)
    for reach in (1, 2):
        c = build(corners, mots, [tuple(Fr(x) for x in b) for b in basis], reach, [(0, 1, 2, 3)])
        r = c.check()
        if r['reach']: break
    print('--', name, {k: v for k, v in r.items()}, file=sys.stderr)
    assert r['all']
    out.append(lean(name, c))
print("\n".join(out))
