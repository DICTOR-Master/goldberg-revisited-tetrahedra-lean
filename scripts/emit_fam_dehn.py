#!/usr/bin/env python3
"""Write the body of GoldbergRevisited/TetraFamDehn.lean: the Dehn invariant of every member of Goldberg's three
families is zero. For each family (corners in Goldberg's frame, e = 1, with s standing for √3 and ai for 1/a): outward
face normals scaled by 1/√3, offsets, barycentric weights; every polynomial identity is closed by `linear_combination`
with cofactors of s^2 - 3 and a*ai - 1 computed here (exact reduction modulo these two polynomials, a Groebner
basis); for each edge the Gram numbers of the two face normals and the cosine of the dihedral angle."""
import itertools, os, re
import sympy as sp
here = os.path.dirname(os.path.abspath(__file__))
a, ai, s, x0, x1, x2 = sp.symbols('a ai s x0 x1 x2')
X = [x0, x1, x2]
G = [s**2 - 3, a*ai - 1]
GENS = (s, ai, a, x0, x1, x2)
R = sp.Rational
def red(f):
    q, r = sp.reduced(sp.expand(f), G, *GENS, order='lex')
    return q, sp.expand(r)
def red0(f): return red(f)[1]
def L(e, expand=True):
    t = sp.sstr(sp.expand(e) if expand else e)
    t = t.replace('**', '^')
    t = re.sub(r'\bai\b', 'ai', t); t = re.sub(r'\bs\b', 's', t)
    for i in range(3): t = re.sub(rf'\bx{i}\b', f'x {i}', t)
    return '(' + t + ')'
def lc(f):
    q, r = red(f)
    assert r == 0, r
    parts = []
    q = list(q) + [0, 0]
    if q[0] != 0: parts.append(f"{L(q[0])} * hs")
    if q[1] != 0: parts.append(f"{L(q[1])} * hai")
    return "linear_combination " + (" + ".join(parts) if parts else "0")
V = lambda *c: [sp.sympify(x) for x in c]
FAM = {
 1: ('goldbergTetra1', [V(0, 0, 0), V(1, 0, a), V(R(1, 2), s/2, 2*a), V(0, 0, 3*a)],
     "convexHull ℝ {!₂[0, 0, 0], !₂[1, 0, a], !₂[1 / 2, √3 / 2, 2 * a], !₂[0, 0, 3 * a]}"),
 2: ('goldbergTetra2', [V(0, 0, 0), V(1, 0, a), V(R(1, 2), s/2, 2*a), V(0, 0, 3*a/2)], None),
 3: ('goldbergTetra3', [V(0, 0, 0), V(1, 0, a), V(0, 0, 3*a), V(R(3, 4), s/4, 3*a/2)], None),
}
E1 = '3 * a ^ 2 / (4 * a ^ 2 + 1)'
# the cosine of each edge (k, l): (Lean text of t, kind) ; kinds: 'rat q', 'sq E' (t = √E), 'negsq E', 'dbl E' (t = 1 - 2E)
TT = {
 1: {(0, 1): ('sq', E1), (0, 2): ('rat', '0', R(1, 2)), (0, 3): ('rat', '1 / 2', R(1, 3)), (1, 2): ('dbl', E1),
     (1, 3): ('rat', '0', R(1, 2)), (2, 3): ('sq', E1)},
 2: {(0, 1): ('sq', E1), (0, 2): ('rat', '0', R(1, 2)), (0, 3): ('rat', '1 / 2', R(1, 3)),
     (1, 2): ('sq', '(a ^ 2 + 1) / (4 * a ^ 2 + 1)'), (1, 3): ('negsq', '3 * a ^ 2 / (4 * (a ^ 2 + 1))'),
     (2, 3): ('sq', '3 * a ^ 2 / (4 * (a ^ 2 + 1))')},
 3: {(0, 1): ('sq', E1), (0, 2): ('rat', '√3 / 2', R(1, 6)), (0, 3): ('negsq', 'a ^ 2 / (4 * a ^ 2 + 1)'),
     (1, 2): ('rat', '0', R(1, 2)), (1, 3): ('dbl', E1), (2, 3): ('sq', 'a ^ 2 / (4 * a ^ 2 + 1)')},
}
def leanE(t): return sp.sympify(t.replace('^', '**').replace('√3', 'sqrt(3)'), locals={'a': a})
out = []
for f, (dname, P, _) in FAM.items():
    pre = f"g{f}"
    N, B, W = [], [], []
    for m in range(4):
        o = [P[k] for k in range(4) if k != m]
        u = [o[1][i] - o[0][i] for i in range(3)]; v = [o[2][i] - o[0][i] for i in range(3)]
        n = [u[1]*v[2]-u[2]*v[1], u[2]*v[0]-u[0]*v[2], u[0]*v[1]-u[1]*v[0]]
        n = [red0(sp.expand(c * s / 3)) for c in n]
        dot = lambda p, q: red0(sum(p[i]*q[i] for i in range(3)))
        num = (dot(n, P[m]) - dot(n, o[0])).subs({s: sp.sqrt(3), a: R(7, 10)})
        if num > 0: n = [-c for c in n]
        b = dot(n, o[0])
        gap = sp.factor(red0(b - dot(n, P[m])).subs(s, sp.sqrt(3)))   # c * a with c > 0
        c = sp.simplify(gap / a); assert c.is_Rational and c > 0, gap
        w = ai / c
        N.append(n); B.append(b); W.append(w)
    sub = lambda e: e
    T = []
    T.append(f"/-! ## {dname} -/\n")
    T.append(f"noncomputable def {pre}P (a s : ℝ) : Fin 4 → Space := ![" + ", ".join("!₂[" + ", ".join(L(c) for c in p) + "]" for p in P) + "]")
    T.append(f"noncomputable def {pre}N (a s : ℝ) : Fin 4 → Space := ![" + ", ".join("!₂[" + ", ".join(L(c) for c in n) + "]" for n in N) + "]")
    T.append(f"noncomputable def {pre}B (a s : ℝ) : Fin 4 → ℝ := ![" + ", ".join(L(b) for b in B) + "]")
    T.append(f"noncomputable def {pre}W (ai : ℝ) : Fin 4 → ℝ := ![" + ", ".join(L(w) for w in W) + "]\n")
    SIMP = f"simp only [{pre}N, {pre}P, {pre}B, {pre}W, inner3, Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.toLp_apply, Fin.isValue]"
    T.append(f"theorem {pre}_tetra (a ai s : ℝ) (hs : s ^ 2 = 3) (hai : a * ai = 1) (hpos : 0 < ai) :\n    IsTetraData ({pre}N a s) ({pre}P a s) ({pre}B a s) ({pre}W ai) where")
    T.append(f"  w_pos m := by fin_cases m <;> simp [{pre}W] <;> positivity")
    T.append(f"  delta m k := by\n    fin_cases m <;> fin_cases k")
    for m in range(4):
        for k in range(4):
            dotv = sp.expand(sum(N[m][i]*P[k][i] for i in range(3)))
            lhs = W[m] * (B[m] - dotv)
            rhs = 1 if m == k else 0
            ifr = "rw [ite_eq_left_iff.mpr (fun h => absurd rfl h)]" if m == k else "rw [ite_eq_right_iff.mpr (fun h => absurd h (by decide))]"
            T.append(f"    · {ifr}\n      {SIMP}\n      {lc(lhs - rhs)}")
    lhs = sum(W[m] * (B[m] - sum(N[m][i]*X[i] for i in range(3))) for m in range(4))
    T.append(f"  sum_one x := by\n    {SIMP}\n    {lc(lhs - 1)}")
    T.append(f"  rebuild x := by\n    ext i\n    fin_cases i")
    for i in range(3):
        lhs = sum(W[m] * (B[m] - sum(N[m][j]*X[j] for j in range(3))) * P[m][i] for m in range(4))
        T.append(f"    · simp only [Fin.sum_univ_four, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]\n      {SIMP}\n      {lc(lhs - X[i])}")
    T.append("")
    # the Dehn invariant of the solid, for every s with s^2 = 3, s > 0
    T.append(f"theorem {pre}_dehn (a ai s : ℝ) (ha : 0 < a) (hs : s ^ 2 = 3) (hai : a * ai = 1) (hpos : 0 < ai) :\n"
             f"    dehnSet (sol ({pre}N a s) ({pre}B a s)) = 0 := by")
    T.append(f"  have hT := {pre}_tetra a ai s hs hai hpos")
    T.append("  have q1 : (4 * a ^ 2 + 1) ≠ 0 := by positivity\n  have q2 : (a ^ 2 + 1) ≠ 0 := by positivity\n  have q3 : 4 * (a ^ 2 + 1) ≠ 0 := by positivity")
    T.append(f"  rw [hT.dehnSet_eq, sum_tetPairs]\n  dsimp only")
    zero_edges, irr = [], []
    for (k, l) in itertools.combinations(range(4), 2):
        i, j = [m for m in range(4) if m not in (k, l)]
        Xg = red0(sum(N[i][q]**2 for q in range(3))); Yg = red0(sum(N[j][q]**2 for q in range(3)))
        d = red0(-sum(N[i][q]*N[j][q] for q in range(3)))
        kind = TT[f][(k, l)]
        num = lambda e: e.subs({a: R(7, 10), s: sp.sqrt(3)})
        tval = sp.N(num(d) / sp.sqrt(num(Xg) * num(Yg)), 30)
        if kind[0] == 'rat':
            ttxt = kind[1]; texpr = leanE(ttxt)
            Ttxt = {'0': '0', '1 / 2': '1 / 4', '√3 / 2': '3 / 4'}[ttxt]
            ht = "by norm_num" if '√' not in ttxt else "by rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num"
        elif kind[0] == 'sq':
            ttxt = f"√({kind[1]})"; texpr = sp.sqrt(leanE(kind[1])); Ttxt = kind[1]; ht = "Real.sq_sqrt (by positivity)"
        elif kind[0] == 'negsq':
            ttxt = f"-√({kind[1]})"; texpr = -sp.sqrt(leanE(kind[1])); Ttxt = kind[1]; ht = "by rw [neg_sq, Real.sq_sqrt (by positivity)]"
        else:
            ttxt = f"1 - 2 * ({kind[1]})"; texpr = 1 - 2 * leanE(kind[1]); Ttxt = f"({ttxt}) ^ 2"; ht = "by ring"
        assert abs(sp.N(texpr.subs(a, R(7, 10)), 30) - tval) < 1e-25, (f, k, l, tval)
        # the identity d^2 = T X Y as rational functions of a
        Tex = sp.sympify(Ttxt.replace('^', '**').replace('√3', 'sqrt(3)'), locals={'a': a})
        assert sp.simplify(d**2 - Tex * Xg * Yg) == 0, (f, k, l)
        dsg = sp.sign(num(d))
        if kind[0] in ('rat', 'sq'):
            hsg = "by positivity"
        elif kind[0] == 'negsq':
            hsg = f"by have hu := Real.sqrt_nonneg ({kind[1]}); nlinarith [mul_nonneg (sq_nonneg a) hu, sq_nonneg a]"
        else:
            cc = sp.factor(sp.simplify(d * texpr))
            hsg = f"by rw [show {L(d)} * ({ttxt}) = {L(cc, False)} by field_simp; ring]; positivity"
        hne_poly = sp.expand(Xg * Yg - d**2)
        T.append(f"  have t{k}{l} : theta (cone ({pre}N a s) ({{{k}, {l}}}ᶜ : Set (Fin 4))) = "
                 f"(Submodule.Quotient.mk (Real.arccos ({ttxt})) : Angle) := by")
        T.append(f"    rw [theta_pair_of_gram ({pre}N a s) (compl_pair_eq (i := {i}) (j := {j}) (by decide)) (X := {L(Xg)}) (Y := {L(Yg)}) (d := {L(d)})")
        T.append(f"      (by positivity) (by rw [inner3]; {SIMP} <;> {lc(sum(N[i][q]**2 for q in range(3)) - Xg)})")
        T.append(f"      (by rw [inner3]; {SIMP} <;> {lc(sum(N[j][q]**2 for q in range(3)) - Yg)})")
        T.append(f"      (by rw [inner3]; {SIMP} <;> {lc(sum(N[i][q]*N[j][q] for q in range(3)) + d)})")
        T.append(f"      (ne_of_gt (by nlinarith [pow_pos ha 2, pow_pos ha 4, pow_pos ha 6]))]")
        T.append(f"    rw [div_sqrt_of (t := {ttxt}) (T := {Ttxt}) (by positivity) (by positivity) ({ht}) (by field_simp <;> ring) ({hsg})]")
        if kind[0] == 'rat':
            T.append(f"  rw [arccos_ratPi ({ttxt}) ({sp.sstr(kind[2]).replace('/', ' / ')}) (by norm_num) (by norm_num) cos_rat_{kind[2].p}_{kind[2].q}, mk_ratPi] at t{k}{l}")
        else:
            D2 = sp.expand(sum((P[k][q] - P[l][q])**2 for q in range(3)))
            D2 = red0(D2)
            irr.append((k, l, D2))
    T.append("  rw [" + ", ".join(f"t{k}{l}" for k, l in itertools.combinations(range(4), 2)) + "]")
    T.append("  simp only [TensorProduct.tmul_zero, add_zero, zero_add]")
    DT = {sp.expand(a**2 + 1): ('√(a ^ 2 + 1)', 'a ^ 2 + 1'), sp.expand(a**2/4 + 1): ('√(a ^ 2 / 4 + 1)', 'a ^ 2 / 4 + 1'),
          sp.expand(a**2/4 + R(1, 4)): ('√(a ^ 2 + 1) / 2', None), sp.expand(9*a**2/4 + R(3, 4)): ('√(9 * a ^ 2 / 4 + 3 / 4)', '9 * a ^ 2 / 4 + 3 / 4')}
    for k, l, D2 in irr:
        dtxt, inner = DT[D2]
        if inner is not None:
            sqp = f"rw [show ({dtxt}) ^ 2 = {inner} from Real.sq_sqrt (by positivity)]"
        else:
            sqp = f"rw [show ({dtxt}) ^ 2 = (a ^ 2 + 1) / 4 by rw [div_pow, Real.sq_sqrt (by positivity)]; norm_num]"
        T.append(f"  rw [dist3 ({pre}P a s {k}) ({pre}P a s {l}) (d := {dtxt}) (by positivity)\n"
                 f"    (by {sqp}; {SIMP} <;> {lc(sum((P[k][q]-P[l][q])**2 for q in range(3)) - D2)})]")
    T.append(f"  exact fam{f}_close a ha")
    T.append("")
    out.append("\n".join(T))
    print('family', f, 'irrational edges', [(k, l) for k, l, _ in irr])
open(os.path.join(here, 'famdehn_body.lean'), 'w').write("\n".join(out))
print('ok')
