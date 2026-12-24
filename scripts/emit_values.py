#!/usr/bin/env python3
"""Generate GoldbergRevisited/TetraParts.lean and the matching Challenge/Solution statements: the printed values of
Hill (1895), Sommerville (1923) and Goldberg (1974) that are lengths, congruences of parts, special members and
volumes. Each length is `k * dist P Q = l`, proved from the exact squared distance (√n as symbols reduced modulo
n; Hill's relation 4r²a² = 3 - r² as a hypothesis) by `linear_combination` with the cofactors computed here; each
volume is |det| / 6 with the determinant computed here. Every value is checked here before it is written.
Writes values_body.lean, values_challenge.lean, values_solution.lean beside this script. With Claude (Anthropic)."""
import os, re, sympy as sp
HERE = os.path.dirname(os.path.abspath(__file__))
a, r, R = sp.symbols('a r R', positive=True)
sr = sp.Symbol('sr', positive=True)          # √(3 - r²)
SQ = {n: sp.Symbol(f's{n}', positive=True) for n in (2, 3, 5, 6, 10, 11)}
NUMSUB = {SQ[n]: sp.sqrt(n) for n in SQ}
Q = sp.Rational
h = Q(1, 2)
SIMP = ("simp only [PiLp.sub_apply, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, "
        "Matrix.head_cons, Matrix.tail_cons, Fin.isValue]")
def L(e):
    t = sp.sstr(e).replace('**', '^')
    for n in sorted(SQ, key=lambda n: -len(str(n))):
        t = re.sub(rf'\bs{n}\b', f'√{n}', t)
    t = re.sub(r'\bsr\b', '√(3 - r ^ 2)', t)
    return '(' + t + ')'
def ltxt(P): return "(!₂[" + ", ".join(L(c)[1:-1] for c in P) + "] : Space)"
def tx(Pl): return [ltxt(p) for p in Pl]
def ip(u, v): return sum(x * y for x, y in zip(u, v))
def sub(p, q): return [x - y for x, y in zip(p, q)]
def P(*c): return [sp.sympify(x) for x in c]
class Ctx:
    """relations available in a theorem: (polynomial that vanishes, name of its proof in Lean)"""
    def __init__(self, extra=()):
        self.rels = [(SQ[n] ** 2 - n, f"tsq{n}") for n in SQ] + list(extra)
        self.gens = tuple(SQ.values()) + (sr, a, r, R)
    def red(self, e):
        q, rem = sp.reduced(sp.expand(e), [p for p, _ in self.rels], *self.gens, order='lex')
        return q, sp.expand(rem)
    def lc(self, diff):
        q, rem = self.red(diff)
        assert rem == 0, ('lc', diff, rem)
        parts = [f"{L(c)} * {nm}" for c, (_, nm) in zip(q, self.rels) if c != 0]
        return "linear_combination " + (" + ".join(parts) if parts else "0")
    def close(self, diff):
        """a tactic closing `lhs = rhs` where lhs - rhs = diff"""
        if sp.expand(diff) == 0:
            return "ring"
        return self.lc(diff)
HREL = (4 * r ** 2 * a ** 2 - 3 + r ** 2, "hrel")
HRA = (16 * R ** 2 * a ** 2 - 3 + R ** 2, "hRa")
HSR = (sr ** 2 - 3 + r ** 2, "hsr")
C0 = Ctx(); CH = Ctx([HREL]); CR = Ctx([HRA]); CS = Ctx([HSR])
# printed lengths: Lean text -> (value, value squared as Lean text, value squared, proof of text ^ 2 = squared text)
def sqn(n): return (SQ[n], str(n), sp.Integer(n), f"tsq{n}")
LEN = {
 "√3": sqn(3), "√2": sqn(2), "√6": sqn(6),
 "2": (sp.Integer(2), "4", 4, "by norm_num"), "1": (sp.Integer(1), "1", 1, "by norm_num"),
 "1 / 2": (h, "1 / 4", Q(1, 4), "by norm_num"),
 "√5 / 2": (SQ[5] / 2, "5 / 4", Q(5, 4), "by rw [div_pow, tsq5]; norm_num"),
 "√11 / 2": (SQ[11] / 2, "11 / 4", Q(11, 4), "by rw [div_pow, tsq11]; norm_num"),
 "√3 / 2": (SQ[3] / 2, "3 / 4", Q(3, 4), "by rw [div_pow, tsq3]; norm_num"),
 "√10 / 2": (SQ[10] / 2, "5 / 2", Q(5, 2), "by rw [div_pow, tsq10]; norm_num"),
 "√2 / 2": (SQ[2] / 2, "1 / 2", Q(1, 2), "by rw [div_pow, tsq2]; norm_num"),
 "2 * √2": (2 * SQ[2], "8", 8, "by rw [mul_pow, tsq2]; norm_num"),
 "3 * √2 / 4": (3 * SQ[2] / 4, "9 / 8", Q(9, 8), "by rw [div_pow, mul_pow, tsq2]; norm_num"),
 "√(1 + a ^ 2)": (sp.sqrt(1 + a ** 2), "1 + a ^ 2", 1 + a ** 2, "Real.sq_sqrt (by positivity)"),
 "√(1 + 4 * a ^ 2)": (sp.sqrt(1 + 4 * a ** 2), "1 + 4 * a ^ 2", 1 + 4 * a ** 2, "Real.sq_sqrt (by positivity)"),
 "3 * a": (3 * a, "9 * a ^ 2", 9 * a ** 2, "by ring"),
 "r": (r, "r ^ 2", r ** 2, "rfl"),
 "√(r ^ 2 + 1)": (sp.sqrt(r ** 2 + 1), "r ^ 2 + 1", r ** 2 + 1, "Real.sq_sqrt (by positivity)"),
 "√(9 - 3 * r ^ 2)": (sp.sqrt(9 - 3 * r ** 2), "9 - 3 * r ^ 2", 9 - 3 * r ** 2, "Real.sq_sqrt (NN)"),
 "√(4 - r ^ 2)": (sp.sqrt(4 - r ** 2), "4 - r ^ 2", 4 - r ** 2, "Real.sq_sqrt (NN)"),
 "2 * √(4 - r ^ 2)": (2 * sp.sqrt(4 - r ** 2), "4 * (4 - r ^ 2)", 4 * (4 - r ** 2), "by rw [mul_pow, Real.sq_sqrt (NN)]; norm_num"),
 "√(R ^ 2 + 1)": (sp.sqrt(R ** 2 + 1), "R ^ 2 + 1", R ** 2 + 1, "Real.sq_sqrt (by positivity)"),
 "√(5 * R ^ 2 + 1) / 2": (sp.sqrt(5 * R ** 2 + 1) / 2, "(5 * R ^ 2 + 1) / 4", (5 * R ** 2 + 1) / 4, "by rw [div_pow, Real.sq_sqrt (by positivity)]; norm_num"),
 "√(9 - 3 * R ^ 2) / 2": (sp.sqrt(9 - 3 * R ** 2) / 2, "(9 - 3 * R ^ 2) / 4", (9 - 3 * R ** 2) / 4, "by rw [div_pow, Real.sq_sqrt (NN)]; norm_num"),
}
# scale factors: Lean text -> (value squared, squared as Lean text, proof)
SCALE = {
 "1": (sp.Integer(1), "1", "by norm_num"),
 "√2": (sp.Integer(2), "2", "tsq2"),
 "2 * √6 / 3": (Q(8, 3), "8 / 3", "by rw [div_pow, mul_pow, tsq6]; norm_num"),
 "2 * r / √3": (4 * r ** 2 / 3, "4 * r ^ 2 / 3", "by rw [div_pow, mul_pow, tsq3]; norm_num"),
 "2 * R / √3": (4 * R ** 2 / 3, "4 * R ^ 2 / 3", "by rw [div_pow, mul_pow, tsq3]; norm_num"),
}
out, chal, sol = [], [], []
def sdist(lib, binder, hyps, ctx, nn, Pa, Pb, k, ltx):
    """theorem lib : k * dist Pa Pb = ltx"""
    lsym, l2t, l2, lpf = LEN[ltx]
    k2, k2t, kpf = SCALE[k]
    raw = ip(sub(Pa, Pb), sub(Pa, Pb)); D = ctx.red(raw)[1]
    av = sp.sqrt((3 - Q(6, 5) ** 2) / (4 * Q(6, 5) ** 2))
    numv = {sr: sp.sqrt(3 - Q(6, 5) ** 2), a: av, r: Q(6, 5), R: sp.sqrt(3 / (1 + 16 * av ** 2))}
    assert abs(sp.N((sp.sqrt(k2 * D) - lsym).subs(NUMSUB).subs(numv), 30)) < 1e-20, (lib, ltx, D)
    hcoord = f"(by {SIMP} <;> {ctx.close(raw - D)})"
    second = "" if k == ltx else f", show (({ltx} : ℝ)) ^ 2 = {l2t} from {lpf.replace('NN', nn)}"
    hD = f"by rw [show (({k} : ℝ)) ^ 2 = {k2t} from {kpf}{second}]; {ctx.close(k2 * D - l2)}"
    out.append(f"theorem {lib} {binder}{hyps} : {k} * dist {ltxt(Pa)} {ltxt(Pb)} = {ltx} :=\n"
               f"  smul_dist_eq_of (D := {L(D)}) (by positivity) {hcoord} (by positivity)\n    ({hD})")
EDG = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
def scaled(lib, binder, hyps, ctx, nn, Pl, k, lens, callargs):
    """library theorem lib : ScaledLengths k Pl lens ; returns the statement text"""
    names = []
    for (i, j), ltx in zip(EDG, lens):
        nm = f"{lib}_S{i}{j}"; names.append(nm)
        sdist(nm, binder, hyps, ctx, nn, Pl[i], Pl[j], k, ltx)
    stmt = f"ScaledLengths ({k}) {' '.join(tx(Pl))} " + " ".join(f"({lt})" for lt in lens)
    out.append(f"theorem {lib} {binder}{hyps} :\n    {stmt} :=\n  ⟨" + ", ".join(f"{n} {callargs}".strip() for n in names) + "⟩")
    return stmt
def compared(name, doc, binder, hyps, stmts, proof):
    """a compared theorem: the conjunction of stmts"""
    st = " ∧\n      ".join(stmts)
    chal.append(f"/-- {doc} -/\ntheorem {name} {binder}{hyps} :\n    {st} := by\n  sorry")
    sol.append(f"theorem {name} {binder}{hyps} :\n    {st} :=\n  {proof}")
def tup(xs): return xs[0] if len(xs) == 1 else "⟨" + ", ".join(xs) + "⟩"
s2, s3, s5, s6 = SQ[2], SQ[3], SQ[5], SQ[6]
# ---------------------------------------------------------------- Goldberg's prism and the special members
gA, gB, gC, gD = P(0, 0, 0), P(1, 0, a), P(h, s3 / 2, 2 * a), P(0, 0, 3 * a)
gE, gF = P(1, 0, 4 * a), P(h, s3 / 2, 5 * a)
gG, gH = P(0, 0, 3 * a / 2), P(Q(3, 4), s3 / 4, 3 * a / 2)
FB, FH = "(a : ℝ)", " (ha : 0 < a)"
b_, c_ = "√(1 + a ^ 2)", "√(1 + 4 * a ^ 2)"
row1 = [b_, c_, "3 * a", b_, c_, b_]
st1 = scaled("prism_BCDE", FB, FH, C0, "", [gB, gC, gD, gE], "1", row1, "a ha")
st2 = scaled("prism_CDEF", FB, FH, C0, "", [gC, gD, gE, gF], "1", row1, "a ha")
compared("goldberg_prism_tetrahedra", "**Goldberg's prism (1974, Section 3): the three tetrahedra `ABCD`, `BCDE`, `CDEF` are congruent.** With `E (1, 0, 4a)` and `F (1/2, √3/2, 5a)` the next two points of the prism, `BCDE` and `CDEF` have the six lengths of `ABCD` (`goldbergTetra1_table`: `b, c, 3a, b, c, b`) in the same vertex order; this gives the printed lengths `DE = EF = b`, `CE = DF = c`",
         FB, FH, [st1, st2], "⟨prism_BCDE a ha, prism_CDEF a ha⟩")
def at(Pl, val): return [[sp.sympify(c).subs(a, val) for c in p] for p in Pl]
ROW_S1 = ["√3", "√3", "2", "2", "√3", "√3"]
ROW_S3 = ["√3", "2 * √2", "2", "√3", "√3", "2"]
ROW_T2 = ["√3", "√3", "√11 / 2", "2", "√11 / 2", "√3 / 2"]
KM = "2 * √6 / 3"
m1 = scaled("member_g1_s1", "", "", C0, "", at([gA, gB, gD, gC], s2 / 4), KM, ROW_S1, "")
m2 = scaled("member_g2_s3", "", "", C0, "", at([gA, gG, gC, gB], s2 / 2), KM, ROW_S3, "")
m3 = scaled("member_g2_t2", "", "", C0, "", at([gB, gC, gA, gG], s2 / 4), KM, ROW_T2, "")
m4 = scaled("member_g3_t2", "", "", C0, "", at([gA, gD, gB, gH], s2 / 4), KM, ROW_T2, "")
compared("goldbergTetra1_member_sommerville1", "**Goldberg's Table II, header: the first family at `α = π/3` is Sommerville's No. 1.** The member `a = √2/4` (`a² = 1/8`), scaled by `2√6/3`, with its corners in the order `A, B, D, C`, has the six lengths of the row of No. 1 in Table I (`sommerville1_table`)", "", "", [m1], "member_g1_s1")
compared("goldbergTetra2_member_sommerville3", "**Goldberg's Table II, header: the second family at `α = π/4` is Sommerville's No. 3.** The member `a = √2/2` (`a² = 1/2`), scaled by `2√6/3`, with its corners in the order `A, G, C, B`, has the six lengths of the row of No. 3 in Table I (`sommerville3_table`)", "", "", [m2], "member_g2_s3")
compared("goldbergTetra2_member_baumgartnerT2", "**Goldberg's Table II, header: the second family at `α = π/3` is Baumgartner's `T₂`.** The member `a = √2/4`, scaled by `2√6/3`, with its corners in the order `B, C, A, G`, has the six lengths of the row of `T₂` in Table I (`baumgartnerT2_table`)", "", "", [m3], "member_g2_t2")
compared("goldbergTetra3_member_baumgartnerT2", "**Goldberg's Table II, header: the third family at `α = π/3` is Baumgartner's `T₂`.** The member `a = √2/4`, scaled by `2√6/3`, with its corners in the order `A, D, B, H`, has the six lengths of the row of `T₂` in Table I (`baumgartnerT2_table`)", "", "", [m4], "member_g3_t2")
# ---------------------------------------------------------------- Table I: the parts (Goldberg p. 349)
P0, Q0, R0, S0 = P(0, 0, 0), P(0, 0, 2), P(1, 1, 1), P(1, -1, 1)
M0, T0, Z0, N0 = P(0, 0, 1), P(-1, -1, 1), P(h, 0, 1), P(h, -h, Q(3, 2))
ROW_H2 = ["1", "√3", "√3", "√2", "√2", "2"]
p1 = scaled("part_s2_a", "", "", C0, "", [P0, M0, R0, S0], "1", ROW_H2, "")
p2 = scaled("part_s2_b", "", "", C0, "", [Q0, M0, R0, S0], "1", ROW_H2, "")
p3 = scaled("part_s2_c", "", "", C0, "", [P0, M0, T0, S0], "1", ROW_H2, "")
compared("sommerville2_halves", "**No. 2 is half of No. 1 and half of No. 3** (Goldberg 1974, Table I and p. 349). `M (0, 0, 1)` is the midpoint of the edge `PQ` of No. 1 (`P (0, 0, 0)`, `Q (0, 0, 2)`, `R (1, 1, 1)`, `S (1, -1, 1)`) and of the edge `RT` of No. 3 (`P, R, S, T (-1, -1, 1)`). The halves `PMRS` and `QMRS` of No. 1 and the halves `PMRS` and `PMTS` of No. 3 have the same six lengths in the same vertex order; `PMRS` is `sommerville2`",
         "", "", [p1, p2, p3], "⟨part_s2_a, part_s2_b, part_s2_c⟩")
ROW_H4 = ["√5 / 2", "√5 / 2", "√5 / 2", "√3", "√3", "2"]
q = [scaled(f"part_s4_{t}", "", "", C0, "", pts, "1", ROW_H4, "") for t, pts in
     (("a", [Z0, P0, R0, S0]), ("b", [Z0, Q0, R0, S0]), ("c", [Z0, R0, P0, Q0]), ("d", [Z0, S0, P0, Q0]))]
compared("sommerville4_quarters", "**No. 4 is a quarter of No. 1: the four parts about the centre are congruent** (Goldberg 1974, p. 349). `Z (1/2, 0, 1)` is at the distance `√5/2` from the four corners of No. 1; the four tetrahedra on `Z` and the faces `PRS`, `QRS`, `RPQ`, `SPQ` have the same six lengths in the same vertex order; `ZPRS` is `sommerville4`",
         "", "", q, "⟨part_s4_a, part_s4_b, part_s4_c, part_s4_d⟩")
t1 = scaled("part_t2_a", "", "", C0, "", [P0, R0, N0, Q0], "1", ["√3", "√11 / 2", "2", "√11 / 2", "√3", "√3 / 2"], "")
t2 = scaled("part_t2_b", "", "", C0, "", [R0, P0, N0, S0], "1", ["√3", "√11 / 2", "2", "√11 / 2", "√3", "√3 / 2"], "")
compared("baumgartnerT2_halves", "**`T₂` is half of No. 1** (Goldberg 1974, Table I and p. 349). `N (1/2, -1/2, 3/2)` is the midpoint of the edge `QS` of No. 1; the halves `PRNQ` (`baumgartnerT2`) and `RPNS` have the same six lengths in the same vertex order (the half-turn about the line through `N` and the midpoint of `PR` exchanges them)",
         "", "", [t1, t2], "⟨part_t2_a, part_t2_b⟩")
# ---------------------------------------------------------------- Hill 1895: p. 50 (BCDH), Art. 9, p. 53
HB, HH = "(a r : ℝ)", " (ha : 0 < a) (hr : 0 < r) (hrel : 4 * r ^ 2 * a ^ 2 = 3 - r ^ 2)"
NNH = "by nlinarith [hrel, sq_nonneg (r * a)]"
KH = "2 * r / √3"
hH = P(h, s3 / 2, -a)      # Hill's H = A + D - C (his letters) = Goldberg's A + C - D
b1 = scaled("hill_bcdh", HB, HH, CH, NNH, [gB, hH, gD, gC], KH, ["2", "2", "√(r ^ 2 + 1)", "2 * √(4 - r ^ 2)", "√(9 - 3 * r ^ 2)", "√(r ^ 2 + 1)"], "a r ha hr hrel")
RB, RH = "(a R : ℝ)", " (ha : 0 < a) (hR : 0 < R) (hRa : 16 * R ^ 2 * a ^ 2 = 3 - R ^ 2)"
NNR = "by nlinarith [hRa, sq_nonneg (R * a)]"
b2 = scaled("hill_bcdh2", RB, RH, CR, NNR, [gB, hH, gD, gC], "2 * R / √3", ["√(R ^ 2 + 1)", "√(R ^ 2 + 1)", "√(5 * R ^ 2 + 1) / 2", "2", "√(9 - 3 * R ^ 2) / 2", "√(5 * R ^ 2 + 1) / 2"], "a R ha hR hRa")
out.append("""theorem hill_bcdh_rel {a r R : ℝ} (hr : 0 < r) (hrel : 4 * r ^ 2 * a ^ 2 = 3 - r ^ 2)
    (hRr : R ^ 2 * (4 - r ^ 2) = r ^ 2) : 16 * R ^ 2 * a ^ 2 = 3 - R ^ 2 := by
  have h : r ^ 2 * (16 * R ^ 2 * a ^ 2 - (3 - R ^ 2)) = 0 := by linear_combination (4 * R ^ 2) * hrel + 3 * hRr
  have h2 := (mul_eq_zero.1 h).resolve_left (by positivity)
  linarith""")
compared("hill_BCDH", "**Hill's `BCDH` (1895, p. 50) and its type.** `O` is the midpoint of Hill's `AD` and `H` the reflection of Hill's `C` in `O` (in Goldberg's coordinates `H (1/2, √3/2, -a)`). Hill's printed lengths `BH = BC = 2`, `BD = DC = √(r² + 1)`, `HC = 2√(4 - r²)`, `HD = √(9 - 3r²)` hold (first part, in the order `BH, BC, BD, HC, HD, CD`, scale `2r/√3` as in `hill_first_type`); and `BCDH` is a tetrahedron of the second type with the parameter `R`, `R²(4 - r²) = r²`: with the scale `2R/√3` its corners `B, H, C, D` have the lengths of `B, A, D, J` of `hill_second_type` at `R` (second part)",
         "(a r R : ℝ)", " (ha : 0 < a) (hr : 0 < r) (hR : 0 < R) (hrel : 4 * r ^ 2 * a ^ 2 = 3 - r ^ 2) (hRr : R ^ 2 * (4 - r ^ 2) = r ^ 2)",
         [b1, b2], "⟨hill_bcdh a r ha hr hrel, hill_bcdh2 a R ha hR (hill_bcdh_rel hr hrel hRr)⟩")
hP, hO = P(h, 0, 2 * a), P(Q(1, 4), s3 / 4, a)   # Hill's P = midpoint of his BC, O = midpoint of his AD
ap = scaled("hill_apoc", HB, HH, CH, NNH, [gA, hP, hO, gD], KH, ["√(4 - r ^ 2)", "1", "√(9 - 3 * r ^ 2)", "1", "1", "√(4 - r ^ 2)"], "a r ha hr hrel")
sdist("hill_apoc_PD", HB, HH, CH, NNH, hP, gC, KH, "r")
sdist("hill_apoc_OB", HB, HH, CH, NNH, hO, gB, KH, "r")
compared("hill_APOC", "**Hill's `APOC` (1895, p. 53).** `P` is the midpoint of Hill's `BC` and `O` the midpoint of his `AD` (in Goldberg's coordinates `P (1/2, 0, 2a)`, `O (1/4, √3/4, a)`; Hill's `C` is Goldberg's `D`). Hill's printed lengths `PA = OC = √(4 - r²)`, `PO = AO = PC = 1`, `AC = √(9 - 3r²)` (in the order `AP, AO, AC, PO, PC, OC`) and `PD = OB = r`, scale `2r/√3`",
         HB, HH, [ap, f"{KH} * dist {ltxt(hP)} {ltxt(gC)} = r", f"{KH} * dist {ltxt(hO)} {ltxt(gB)} = r"],
         "⟨hill_apoc a r ha hr hrel, hill_apoc_PD a r ha hr hrel, hill_apoc_OB a r ha hr hrel⟩")
# Art. 9: Hill's r² = 2 tetrahedron at P, R, S, Q (hill_sommerville1): A (0,0,0), B (1,1,1), C (1,-1,1), D (0,0,2)
hA, hB, hC, hD = P0, R0, S0, Q0
hOm, hE, hM = P(1, 0, 1), P(0, 0, 1), P(h, 0, 1)
ROW_E = ["√3", "1", "√2", "√2", "1", "1"]
e1 = scaled("hill_abeo_a", "", "", C0, "", [hA, hB, hE, hOm], "1", ROW_E, "")
e2 = scaled("hill_abeo_b", "", "", C0, "", [hD, hB, hE, hOm], "1", ROW_E, "")
e3 = scaled("hill_abeo_c", "", "", C0, "", [hA, hE, hB, hOm], "√2", ["√2", "√6", "2", "2", "√2", "√2"], "")
compared("hill_ABEO", "**Hill's Art. 9 (A): the halves `ABEO` and `DBEO` of `ABOD`, and `ABEO` is of the first type with `r² = 1`.** Hill's tetrahedron at `r² = 2` is placed as in `hill_sommerville1` (`A (0, 0, 0)`, `B (1, 1, 1)`, `C (1, -1, 1)`, `D (0, 0, 2)`); `O (1, 0, 1)` is the midpoint of `BC` and `E (0, 0, 1)` the midpoint of `AD`. Hill's printed lengths `AB = √3`, `AE = OE = BO = 1`, `AO = BE = √2` (first part); `DBEO` has the same six lengths with `B, E, O` fixed, so the two halves are mirror images in the plane `BEO` (second part); scaled by `√2`, `A, E, B, O` have the lengths `√2, √6, 2, 2, √2, √2` of `A, B, C, D` of the first type at `r = 1` (third part)",
         "", "", [e1, e2, e3], "⟨hill_abeo_a, hill_abeo_b, hill_abeo_c⟩")
ROW_M = ["1 / 2", "√5 / 2", "√5 / 2", "1", "√2", "√3"]
f1 = scaled("hill_mpdb_a", "", "", C0, "", [hM, hE, hD, hB], "1", ROW_M, "")
f2 = scaled("hill_mpdb_b", "", "", C0, "", [hM, hE, hA, hB], "1", ROW_M, "")
f3 = scaled("hill_mpdb_c", "", "", C0, "", [hD, hB, hM, hE], "√2", ["√6", "√10 / 2", "√2", "√10 / 2", "2", "√2 / 2"], "")
for nm, pt in (("A", hA), ("B", hB), ("C", hC), ("D", hD)):
    sdist(f"hill_M_{nm}", "", "", C0, "", hM, pt, "1", "√5 / 2")
compared("hill_MPDB", "**Hill's Art. 9 (B): `M` is equidistant from `A, B, C, D`; the halves `MPDB` and `MPAB` of `MABD`; `MPDB` is of the third type with `r² = 1`.** Placement as in `hill_ABEO`; `M (1/2, 0, 1)`, and `P (0, 0, 1)` is the midpoint of `AD`. `MA = MB = MC = MD = √5/2` (first four parts); Hill's printed lengths `MP = 1/2`, `MD = MB = √5/2`, `PD = 1`, `PB = √2`, `DB = √3` (fifth part); `MPAB` has the same six lengths with `M, P, B` fixed, so the two halves are mirror images in the plane `MPB` (sixth part); scaled by `√2`, `D, B, M, P` have the lengths `√6, √10/2, √2, √10/2, 2, √2/2` of `A, C, K, B` of the third type at `r = 1` (last part)",
         "", "", [f"1 * dist {ltxt(hM)} {ltxt(p)} = √5 / 2" for p in (hA, hB, hC, hD)] + [f1, f2, f3],
         "⟨hill_M_A, hill_M_B, hill_M_C, hill_M_D, hill_mpdb_a, hill_mpdb_b, hill_mpdb_c⟩")
hX = P(Q(1, 4), Q(1, 4), 1)
for nm, pt in (("A", hA), ("B", hB), ("D", hD)):
    sdist(f"hill_X_{nm}", "", "", C0, "", hX, pt, "1", "3 * √2 / 4")
xs = f"{ltxt(hX)} = (1 / 4 : ℝ) • {ltxt(hB)} + (3 / 8 : ℝ) • {ltxt(hD)}"
out.append(f"theorem hill_X_plane : {xs} := by\n  ext i; fin_cases i <;> simp <;> norm_num")
compared("hill_circle_ABD", "**Hill's Art. 9 (B), p. 52: the radius of the circle through `A, B, D` is `3√2/4`.** The point `X (1/4, 1/4, 1)` is at the distance `3√2/4` from `A (0, 0, 0)`, `B (1, 1, 1)` and `D (0, 0, 2)` and lies in their plane (`X = B/4 + 3D/8`, `A` the origin)",
         "", "", [f"1 * dist {ltxt(hX)} {ltxt(p)} = 3 * √2 / 4" for p in (hA, hB, hD)] + [xs],
         "⟨hill_X_A, hill_X_B, hill_X_D, hill_X_plane⟩")
# ---------------------------------------------------------------- volumes
def rdet(u, v, w):
    return u[0] * (v[1] * w[2] - v[2] * w[1]) - u[1] * (v[0] * w[2] - v[2] * w[0]) + u[2] * (v[0] * w[1] - v[1] * w[0])
def volume(lib, binder, hyps, ctx, pre, Pl, settxt, valtxt, val, absrw):
    A_, B_, C_, D_ = Pl
    raw = rdet(sub(B_, A_), sub(C_, B_), sub(D_, C_)); Dv = ctx.red(raw)[1]
    sign = sp.sign(sp.N(Dv.subs({sr: sp.sqrt(3 - r ** 2)}).subs(NUMSUB).subs({a: Q(7, 10), r: Q(6, 5)})))
    assert sp.simplify((sign * Dv / 6 - val).subs({sr: sp.sqrt(3 - r ** 2)}).subs(NUMSUB)) == 0, (lib, Dv, val)
    T = tx(Pl)
    dtxt = L(Dv) if sign > 0 else f"(-{L(-Dv)})"
    ab = (f"abs_of_{absrw} (by positivity)" if sign > 0 else f"abs_neg, abs_of_{absrw} (by positivity)")
    stmt = f"MeasureTheory.volume {settxt} = ENNReal.ofReal ({valtxt})"
    hull = "convexHull ℝ {" + ", ".join(T) + "}"
    out.append(f"theorem {lib} {binder}{hyps} : {stmt} := by\n{pre}"
               f"  have e : rdet ({T[1]} - {T[0]}) ({T[2]} - {T[1]}) ({T[3]} - {T[2]}) = {dtxt} := by\n"
               f"    simp only [rdet, PiLp.sub_apply, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.isValue]\n"
               f"    {ctx.close(raw - Dv)}\n"
               f"  show MeasureTheory.volume ({hull}) = _\n"
               f"  rw [volume_tet, e, {ab}]\n  all_goals (congr 1; ring)")
    return stmt
v1 = volume("vol_g1", FB, FH, C0, "", [gA, gB, gC, gD], "(goldbergTetra1 a)", "√3 * a / 4", s3 * a / 4, "pos")
v2 = volume("vol_g2", FB, FH, C0, "", [gA, gB, gC, gG], "(goldbergTetra2 a)", "√3 * a / 8", s3 * a / 8, "pos")
v3 = volume("vol_g3", FB, FH, C0, "", [gA, gB, gD, gH], "(goldbergTetra3 a)", "√3 * a / 8", s3 * a / 8, "pos")
compared("goldbergFamilies_volume", "**Goldberg's Table II: the first family is 1/3 of the triangular prism, the second and the third are 1/2 of the first.** The prism over the triangle of edge `1` (area `√3/4`) cut off at the heights of `A, B, C` and `D, E, F` has the volume `(√3/4) · 3a`; the volumes are `√3 a/4`, `√3 a/8`, `√3 a/8` (Lebesgue measure)",
         FB, FH, [v1, v2, v3], "⟨vol_g1 a ha, vol_g2 a ha, vol_g3 a ha⟩")
w = [volume(f"vol_{nm}", "", "", C0, "", pts, nm, vt, vv, "pos") for nm, pts, vt, vv in
     (("sommerville1", [P0, Q0, R0, S0], "2 / 3", Q(2, 3)), ("sommerville2", [P0, M0, R0, S0], "1 / 3", Q(1, 3)),
      ("sommerville3", [P0, R0, S0, T0], "2 / 3", Q(2, 3)), ("sommerville4", [Z0, P0, R0, S0], "1 / 6", Q(1, 6)),
      ("baumgartnerT2", [P0, R0, N0, Q0], "1 / 3", Q(1, 3)))]
compared("tableI_volume", "**Goldberg's Table I, the fractions** (No. 2 = 1/2 of No. 1 = 1/2 of No. 3, No. 3 = 1/12 of the cube, No. 4 = 1/4 of No. 1, `T₂` = 1/2 of No. 1): the volumes of No. 1 to No. 4 and `T₂` are `2/3`, `1/3`, `2/3`, `1/6`, `1/3` (Lebesgue measure; the cube `[-1, 1]³` of No. 3 has the volume `8`)",
         "", "", w, "⟨" + ", ".join(f"vol_{nm}" for nm in ("sommerville1", "sommerville2", "sommerville3", "sommerville4", "baumgartnerT2")) + "⟩")
# Hill's first type in his own unit: A (0,0,0), B (2r/√3, 0, s/√3), C (0, 0, √3 s), D (r/√3, r, 2s/√3), s = √(3 - r²)
jA, jB, jC, jD = P(0, 0, 0), P(2 * s3 * r / 3, 0, s3 * sr / 3), P(0, 0, s3 * sr), P(s3 * r / 3, r, 2 * s3 * sr / 3)
JB, JH = "(r : ℝ)", " (hr : 0 < r) (hr3 : r ^ 2 < 3)"
PRE = "  have hsr : √(3 - r ^ 2) ^ 2 = 3 - r ^ 2 := Real.sq_sqrt (by linarith)\n"
names = []
for (i, j), ltx in zip(EDG, ["√(r ^ 2 + 1)", "√(9 - 3 * r ^ 2)", "2", "2", "√(r ^ 2 + 1)", "√(r ^ 2 + 1)"]):
    Pl = [jA, jB, jC, jD]
    lsym, l2t, l2, lpf = LEN[ltx]
    raw = ip(sub(Pl[i], Pl[j]), sub(Pl[i], Pl[j])); D = CS.red(raw)[1]
    nm = f"hill_unit_S{i}{j}"; names.append(nm)
    out.append(f"theorem {nm} {JB}{JH} : 1 * dist {ltxt(Pl[i])} {ltxt(Pl[j])} = {ltx} := by\n{PRE}"
               f"  exact smul_dist_eq_of (D := {L(D)}) (by positivity) (by {SIMP} <;> {CS.close(raw - D)}) (by positivity)\n"
               f"    (by rw [show (1 : ℝ) ^ 2 = 1 from by norm_num, show (({ltx} : ℝ)) ^ 2 = {l2t} from {lpf.replace('NN', 'by linarith')}]; {CS.close(D - l2)})")
hs = f"ScaledLengths (1) {' '.join(tx([jA, jB, jC, jD]))} " + " ".join(f"({lt})" for lt in ["√(r ^ 2 + 1)", "√(9 - 3 * r ^ 2)", "2", "2", "√(r ^ 2 + 1)", "√(r ^ 2 + 1)"])
out.append(f"theorem hill_unit {JB}{JH} :\n    {hs} :=\n  ⟨" + ", ".join(f"{n} r hr hr3" for n in names) + "⟩")
hull = "(convexHull ℝ {" + ", ".join(tx([jA, jB, jC, jD])) + "})"
hv = volume("hill_unit_vol", JB, JH, CS, PRE, [jA, jB, jC, jD], hull, "r ^ 2 * √(3 - r ^ 2) / 3", r ** 2 * sr / 3, "nonneg")
compared("hill_first_type_volume", "**Hill's volume of the first type, `(1/3) r² √(3 - r²)`** (1895, p. 47; Hill's unit `a = 1`). For `0 < r² < 3` the tetrahedron with the corners `A (0, 0, 0)`, `B (2r/√3, 0, s/√3)`, `C (0, 0, √3 s)`, `D (r/√3, r, 2s/√3)`, `s = √(3 - r²)` (Goldberg's member `a = s/2r` of the first family, scaled by `2r/√3`), has Hill's six lengths `AB = BD = DC = √(r² + 1)`, `AC = √(9 - 3r²)`, `AD = BC = 2` (first part), and its volume (Lebesgue measure) is `r² √(3 - r²)/3` (second part)",
         JB, JH, [hs, hv], "⟨hill_unit r hr hr3, hill_unit_vol r hr hr3⟩")
open(os.path.join(HERE, 'values_body.lean'), 'w').write("\n\n".join(out) + "\n")
open(os.path.join(HERE, 'values_challenge.lean'), 'w').write("\n\n".join(chal) + "\n")
open(os.path.join(HERE, 'values_solution.lean'), 'w').write("\n\n".join(sol) + "\n")
print('library theorems', len(out), 'compared', len(chal), 'FINAL ok')
