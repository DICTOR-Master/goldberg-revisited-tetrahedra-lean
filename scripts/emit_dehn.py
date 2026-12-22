#!/usr/bin/env python3
"""Write GoldbergRevisited/TetraDehn.lean: the Dehn invariant of the five rational tetrahedra of Goldberg's
Table I is zero. For each tetrahedron: outward face normals n (face m opposite corner m), offsets b and weights w
(barycentric coordinates w m (b m - <n m, x>)), and for each edge the Gram numbers of the two face normals, the
cosine t of the dihedral angle (t^2 = T exactly) and its angle class."""
import os, itertools
from fractions import Fraction as F
here = os.path.dirname(os.path.abspath(__file__))
H = F(1, 2)
def sub(a, b): return tuple(x - y for x, y in zip(a, b))
def dot(a, b): return sum(x * y for x, y in zip(a, b))
def cross(a, b): return (a[1]*b[2]-a[2]*b[1], a[2]*b[0]-a[0]*b[2], a[0]*b[1]-a[1]*b[0])
def q(x):
    x = F(x)
    s = str(abs(x.numerator)) if x.denominator == 1 else f"{abs(x.numerator)} / {x.denominator}"
    return s if x >= 0 else f"-{s}" if x.denominator == 1 else f"-({s})"
def vec(v): return "!₂[" + ", ".join(q(x) for x in v) + "]"
SHAPES = [
 ('sommerville1', [(0, 0, 0), (0, 0, 2), (1, 1, 1), (1, -1, 1)]),
 ('sommerville2', [(0, 0, 0), (0, 0, 1), (1, 1, 1), (1, -1, 1)]),
 ('sommerville3', [(0, 0, 0), (1, 1, 1), (1, -1, 1), (-1, -1, 1)]),
 ('sommerville4', [(H, 0, 1), (0, 0, 0), (1, 1, 1), (1, -1, 1)]),
 ('baumgartnerT2', [(0, 0, 0), (1, 1, 1), (H, -H, 3 * H), (0, 0, 2)]),
]
# cosine table: T = t^2, sign -> (Lean text of t, rational q with angle q*pi, or None)
RAT = {(F(0), 0): ('0', F(1, 2)), (F(1, 4), 1): ('1 / 2', F(1, 3)), (F(1, 4), -1): ('-(1 / 2)', F(2, 3)),
       (F(1, 2), 1): ('√2 / 2', F(1, 4)), (F(1, 2), -1): ('-(√2 / 2)', F(3, 4)),
       (F(3, 4), 1): ('√3 / 2', F(1, 6)), (F(3, 4), -1): ('-(√3 / 2)', F(5, 6))}
IRR = {(F(4, 9), -1): '-(2 / 3)', (F(1, 6), -1): '-(√6 / 6)', (F(1, 12), 1): '√3 / 6', (F(1, 12), -1): '-(√3 / 6)'}
def sqsimp(T):  # proof of t ^ 2 = T for the Lean text
    return "by rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num"
out = []
for name, P in SHAPES:
    P = [tuple(F(x) for x in p) for p in P]
    N, B, W = [], [], []
    for m in range(4):
        o = [P[k] for k in range(4) if k != m]
        nm = cross(sub(o[1], o[0]), sub(o[2], o[0]))
        if dot(nm, P[m]) > dot(nm, o[0]): nm = tuple(-x for x in nm)
        b = dot(nm, o[0]); w = 1 / (b - dot(nm, P[m]))
        N.append(nm); B.append(b); W.append(w)
    pre = name[:5] + name[-2:] if name.startswith('baum') else 'so' + name[-1]
    L = []
    L.append(f"/-! ## {name} -/\n")
    L.append(f"noncomputable def {pre}P : Fin 4 → Space := ![" + ", ".join(vec(p) for p in P) + "]")
    L.append(f"noncomputable def {pre}N : Fin 4 → Space := ![" + ", ".join(vec(n) for n in N) + "]")
    L.append(f"noncomputable def {pre}B : Fin 4 → ℝ := ![" + ", ".join(q(b) for b in B) + "]")
    L.append(f"noncomputable def {pre}W : Fin 4 → ℝ := ![" + ", ".join(q(w) for w in W) + "]\n")
    L.append(f"theorem {pre}_tetra : IsTetraData {pre}N {pre}P {pre}B {pre}W where")
    L.append(f"  w_pos m := by fin_cases m <;> simp [{pre}W]")
    L.append(f"  delta m k := by fin_cases m <;> fin_cases k <;> simp [{pre}N, {pre}P, {pre}B, {pre}W, inner3] <;> norm_num")
    L.append(f"  sum_one x := by simp [Fin.sum_univ_four, {pre}N, {pre}B, {pre}W, inner3]; ring")
    L.append(f"  rebuild x := by\n    ext i; fin_cases i <;> simp [Fin.sum_univ_four, {pre}N, {pre}P, {pre}B, {pre}W, inner3] <;> ring\n")
    L.append(f"theorem {pre}_eq : {name} = sol {pre}N {pre}B := by\n  rw [{pre}_tetra.eq_convexHull, {name}]\n  congr 1\n"
             f"  ext z\n  simp [{pre}P, Fin.exists_fin_succ] <;> norm_num <;> tauto\n")
    irr = []
    irr0 = name == 'baumgartnerT2'
    L.append(f"/-- **the Dehn invariant of {name} is zero** -/\ntheorem {name}_dehnSet : dehnSet {name} = 0 := by")
    L.append(f"  rw [{pre}_eq, {pre}_tetra.dehnSet_eq, sum_tetPairs]\n  dsimp only")
    for k, l in itertools.combinations(range(4), 2):
        i, j = [m for m in range(4) if m not in (k, l)]
        X, Y, d = dot(N[i], N[i]), dot(N[j], N[j]), -dot(N[i], N[j])
        T = d * d / (X * Y); sg = (d > 0) - (d < 0)
        key = (T, sg if T != 0 else 0)
        if key in RAT:
            tt, qq = RAT[key]
        else:
            tt, qq = IRR[key], None
        tsq = "by norm_num" if tt in ('0', '1 / 2', '-(1 / 2)') else ("by rw [neg_sq, div_pow, Real.sq_sqrt (by norm_num)]; norm_num" if tt.startswith('-(√') else ("by norm_num" if '√' not in tt else "by rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num"))
        if tt == '-(2 / 3)': tsq = "by norm_num"
        sgn = "by norm_num" if '√' not in tt else ("by nlinarith [Real.sqrt_nonneg 2, Real.sqrt_nonneg 3, Real.sqrt_nonneg 6]")
        L.append(f"  have t{k}{l} : theta (cone {pre}N ({{{k}, {l}}}ᶜ : Set (Fin 4))) = "
                 f"(Submodule.Quotient.mk (Real.arccos ({tt})) : Angle) := by")
        L.append(f"    rw [theta_pair_of_gram {pre}N (compl_pair_eq (i := {i}) (j := {j}) (by decide)) (X := {q(X)}) (Y := {q(Y)}) (d := {q(d)})")
        L.append(f"      (by norm_num) (by rw [inner3]; norm_num [{pre}N]) (by rw [inner3]; norm_num [{pre}N])")
        L.append(f"      (by rw [inner3]; norm_num [{pre}N]) (by norm_num)]")
        L.append(f"    rw [div_sqrt_of (t := {tt}) (T := {q(T)}) (by norm_num) (by norm_num) ({tsq}) (by norm_num) ({sgn})]")
        if qq is not None:
            L.append(f"  rw [arccos_ratPi ({tt}) ({q(qq)}) (by norm_num) (by norm_num) cos_rat_{str(qq.numerator)}_{str(qq.denominator)}, mk_ratPi] at t{k}{l}")
        else:
            irr.append((k, l, tt))
    L.append("  rw [" + ", ".join(f"t{k}{l}" for k, l in itertools.combinations(range(4), 2)) + "]")
    L.append("  simp only [TensorProduct.tmul_zero, add_zero, zero_add]" if irr0 else "  simp only [TensorProduct.tmul_zero, add_zero]")
    if irr:
        # the edges with irrational angles have equal lengths
        lens = set()
        for k, l, tt in irr:
            lens.add(dot(sub(P[k], P[l]), sub(P[k], P[l])))
        assert len(lens) == 1, lens
        Lsq = lens.pop()
        out_len = {F(5, 4): '√5 / 2', F(11, 4): '√11 / 2'}[Lsq]
        for k, l, tt in irr:
            L.append(f"  rw [dist3 ({pre}P {k}) ({pre}P {l}) (d := {out_len}) (by positivity) (by rw [show ({out_len}) ^ 2 = {q(Lsq)} by rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num]; norm_num [{pre}P])]")
        L.append("  rw [← TensorProduct.tmul_add" + (", ← TensorProduct.tmul_add" if len(irr) == 3 else "") + ", ← Submodule.Quotient.mk_add"
                 + (", ← Submodule.Quotient.mk_add" if len(irr) == 3 else "") + f", {name}_angles, mk_ratPi, TensorProduct.tmul_zero]")
        print(name, 'irrational edges', irr)
    out.append("\n".join(L) + "\n")
open(os.path.join(here, 'dehn_body.lean'), 'w').write("\n".join(out))
print('ok')
