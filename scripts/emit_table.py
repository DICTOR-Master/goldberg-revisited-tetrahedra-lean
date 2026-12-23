#!/usr/bin/env python3
"""Generate the cell theorems of GoldbergRevisited/TetraTable.lean and the matching Challenge/Solution statements:
every length and dihedral angle of Goldberg's Table I (five tetrahedra) and Table II (three families, every
a > 0), the angle sums, Hill's three types and his special figures of Art. 9 as length-congruences, and Edmonds's two
sums. For each angle: the six inner products of the edge vectors at one corner (exact; √n as symbols reduced modulo
n), the cosine data d, X, Y, the printed angle's cosine t and t² = T; each identity is closed in Lean by
`linear_combination` with the cofactors computed here, or by `field_simp; ring`. Every value is first checked here
(exact identities, and the cosine against the computed one at a = 7/10 to 40 digits). Writes table_body.lean,
table_challenge.lean, table_solution.lean beside this script. With Claude (Anthropic)."""
import itertools, os, re, sympy as sp
HERE = os.path.dirname(os.path.abspath(__file__))
a, r = sp.symbols('a r', positive=True)
SQ = {n: sp.Symbol(f's{n}', positive=True) for n in (2, 3, 5, 6, 10, 11)}
REL = [SQ[n] ** 2 - n for n in SQ]
GENS = tuple(SQ.values()) + (a, r)
NUMSUB = {SQ[n]: sp.sqrt(n) for n in SQ}
R_ = sp.Rational
def red(e):
    q, rem = sp.reduced(sp.expand(e), REL, *GENS, order='lex')
    return q, sp.expand(rem)
def L(e):
    t = sp.sstr(e).replace('**', '^')
    for n in sorted(SQ, key=lambda n: -len(str(n))):
        t = re.sub(rf'\bs{n}\b', f'√{n}', t)
    return '(' + t + ')'
def lc(diff, extra=()):
    q, rem = red(diff)
    assert rem == 0, ('lc', diff, rem)
    parts = [f"{L(c)} * tsq{n}" for c, n in zip(q, SQ) if c != 0]
    for c, h in extra: parts.append(f"{L(c)} * {h}")
    return "linear_combination " + (" + ".join(parts) if parts else "0")
SIMP = ("simp only [PiLp.sub_apply, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, "
        "Matrix.head_cons, Matrix.tail_cons, Fin.isValue]")
def ltxt(P): return "(!₂[" + ", ".join(L(c)[1:-1] for c in P) + "] : Space)"
def ip(u, v): return sum(x * y for x, y in zip(u, v))
def sub(p, q): return [x - y for x, y in zip(p, q)]
def num(e, aval=R_(7, 10), rval=None):
    e = sp.sympify(e).subs(NUMSUB).subs(a, aval)
    if rval is not None: e = e.subs(r, rval)
    return sp.N(e, 40)
# printed angle kinds: theta text, t (sympy, in symbols), Lean t text, T text, ht, hc, h0, hpi, sign
A_ = "√(1 + a ^ 2) / √(1 + 4 * a ^ 2)"; B_ = "√3 * a / (2 * √(1 + a ^ 2))"; C_ = "a / √(1 + 4 * a ^ 2)"
K = {
 'pi/3': ("π / 3", R_(1, 2), "1 / 2", "1 / 4", "by norm_num", "Real.cos_pi_div_three", "by positivity", "by linarith [Real.pi_pos]"),
 'pi/2': ("π / 2", 0, "0", "0", "by norm_num", "Real.cos_pi_div_two", "by positivity", "by linarith [Real.pi_pos]"),
 'pi/6': ("π / 6", SQ[3] / 2, "√3 / 2", "3 / 4", "by rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num", "Real.cos_pi_div_six", "by positivity", "by linarith [Real.pi_pos]"),
 'pi/4': ("π / 4", SQ[2] / 2, "√2 / 2", "1 / 2", "by rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num", "Real.cos_pi_div_four", "by positivity", "by linarith [Real.pi_pos]"),
 '2pi/3': ("2 * π / 3", R_(-1, 2), "-(1 / 2)", "1 / 4", "by norm_num", "cos_two_pi_div_three", "by positivity", "by linarith [Real.pi_pos]"),
 'pi-th': ("π - Real.arccos (2 / 3)", R_(-2, 3), "-(2 / 3)", "4 / 9", "by norm_num",
           "by rw [Real.cos_pi_sub, Real.cos_arccos (by norm_num) (by norm_num)]", "by linarith [Real.arccos_le_pi (2 / 3)]",
           "by linarith [Real.arccos_nonneg (2 / 3)]"),
 'pi2+th2': ("π / 2 + Real.arccos (2 / 3) / 2", -SQ[6] / 6, "-(√6 / 6)", "1 / 6",
             "by rw [neg_sq, div_pow, Real.sq_sqrt (by norm_num)]; norm_num", "no4_ZR_cos",
             "by linarith [Real.arccos_nonneg (2 / 3), Real.pi_pos]", "by linarith [Real.arccos_le_pi (2 / 3)]"),
 't2obt': ("π / 2 + Real.arcsin (√3 / 6)", -SQ[3] / 6, "-(√3 / 6)", "1 / 12",
           "by rw [neg_sq, div_pow, Real.sq_sqrt (by norm_num)]; norm_num", "cos_half_add_arcsin (by positivity) sqrt3_div6_le",
           "by linarith [(arcsin_mem (x := √3 / 6) (by positivity)).1, Real.pi_pos]",
           "by linarith [(arcsin_mem (x := √3 / 6) (by positivity)).2]"),
 't2acu': ("π / 2 - Real.arcsin (√3 / 6)", SQ[3] / 6, "√3 / 6", "1 / 12",
           "by rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num", "cos_half_sub_arcsin (by positivity) sqrt3_div6_le",
           "by linarith [(arcsin_mem (x := √3 / 6) (by positivity)).2]",
           "by linarith [(arcsin_mem (x := √3 / 6) (by positivity)).1, Real.pi_pos]"),
 'al': (f"Real.arcsin ({A_})", sp.sqrt(3 * a ** 2 / (1 + 4 * a ** 2)), "√(3 * a ^ 2 / (1 + 4 * a ^ 2))", "3 * a ^ 2 / (1 + 4 * a ^ 2)",
        "Real.sq_sqrt (by positivity)", "galpha_cos a", "(galpha_mem a).1", "by linarith [(galpha_mem a).2, Real.pi_pos]"),
 'pi-2al': (f"π - 2 * Real.arcsin ({A_})", (1 - 2 * a ** 2) / (1 + 4 * a ** 2), "(1 - 2 * a ^ 2) / (1 + 4 * a ^ 2)",
            "((1 - 2 * a ^ 2) / (1 + 4 * a ^ 2)) ^ 2", "rfl", "gpi2alpha_cos a", "by linarith [(galpha_mem a).2]",
            "by linarith [(galpha_mem a).1]"),
 'pi2-al': (f"π / 2 - Real.arcsin ({A_})", sp.sqrt((1 + a ** 2) / (1 + 4 * a ** 2)), A_, "(1 + a ^ 2) / (1 + 4 * a ^ 2)",
            "sq_div_sqrt _ _ (by positivity) (by positivity)", "ghalf_sub_alpha_cos a", "by linarith [(galpha_mem a).2]",
            "by linarith [(galpha_mem a).1, Real.pi_pos]"),
 'pi2+be': (f"π / 2 + Real.arcsin ({B_})", -sp.sqrt(3 * a ** 2 / (4 * (1 + a ** 2))), f"-({B_})", "3 * a ^ 2 / (4 * (1 + a ^ 2))",
            "by rw [neg_sq, div_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by positivity)]; ring",
            "cos_half_add_arcsin (by positivity) (gbeta_le a)", f"by linarith [(arcsin_mem (x := {B_}) (by positivity)).1, Real.pi_pos]",
            f"by linarith [(arcsin_mem (x := {B_}) (by positivity)).2]"),
 'pi2-be': (f"π / 2 - Real.arcsin ({B_})", sp.sqrt(3 * a ** 2 / (4 * (1 + a ** 2))), B_, "3 * a ^ 2 / (4 * (1 + a ^ 2))",
            "by rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by positivity)]; ring",
            "cos_half_sub_arcsin (by positivity) (gbeta_le a)", f"by linarith [(arcsin_mem (x := {B_}) (by positivity)).2]",
            f"by linarith [(arcsin_mem (x := {B_}) (by positivity)).1, Real.pi_pos]"),
 'pi2+ga': (f"π / 2 + Real.arcsin ({C_})", -sp.sqrt(a ** 2 / (1 + 4 * a ** 2)), f"-({C_})", "a ^ 2 / (1 + 4 * a ^ 2)",
            "by rw [neg_sq, div_pow, Real.sq_sqrt (by positivity)]", "cos_half_add_arcsin (by positivity) (ggamma_le a)",
            f"by linarith [(arcsin_mem (x := {C_}) (by positivity)).1, Real.pi_pos]", f"by linarith [(arcsin_mem (x := {C_}) (by positivity)).2]"),
 'pi2-ga': (f"π / 2 - Real.arcsin ({C_})", sp.sqrt(a ** 2 / (1 + 4 * a ** 2)), C_, "a ^ 2 / (1 + 4 * a ^ 2)",
            "by rw [div_pow, Real.sq_sqrt (by positivity)]", "cos_half_sub_arcsin (by positivity) (ggamma_le a)",
            f"by linarith [(arcsin_mem (x := {C_}) (by positivity)).2]", f"by linarith [(arcsin_mem (x := {C_}) (by positivity)).1, Real.pi_pos]"),
}
# cosine-only cells (Edmonds): t sympy, t text, T text, ht
KC = {'c0': (0, "0", "0", "by norm_num"), 'c1/2': (R_(1, 2), "1 / 2", "1 / 4", "by norm_num"),
      'c1/3': (R_(1, 3), "1 / 3", "1 / 9", "by norm_num"),
      'cs3/3': (SQ[3] / 3, "√3 / 3", "1 / 3", "by rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num")}
def tval(kind):
    return K[kind][1] if kind in K else KC[kind][0]
def angle_proof(Pl, i, j, k, l, kind, fam):
    p, q, rr, s = Pl[i], Pl[j], Pl[k], Pl[l]
    u, v, w = sub(q, p), sub(rr, p), sub(s, p)
    vals = {}
    for nm, (x, y) in {'uu': (u, u), 'vv': (v, v), 'ww': (w, w), 'uv': (u, v), 'uw': (u, w), 'vw': (v, w)}.items():
        vals[nm] = (red(ip(x, y))[1], ip(x, y))
    for nm in vals: assert not (vals[nm][0].free_symbols & set(SQ.values())), (nm, vals[nm][0])
    uu, vv, ww, uv, uw, vw = [vals[n][0] for n in ('uu', 'vv', 'ww', 'uv', 'uw', 'vw')]
    d = sp.factor(sp.cancel(vw - uv * uw / uu)); X = sp.factor(sp.cancel(vv - uv ** 2 / uu)); Y = sp.factor(sp.cancel(ww - uw ** 2 / uu))
    t = tval(kind)
    # check: d / sqrt(XY) = t at a = 7/10 and d^2 = T X Y exactly
    tn = num(t); cn = num(d / sp.sqrt(X * Y))
    assert abs(tn - cn) < 1e-30, (kind, i, j, tn, cn)
    t = sp.sympify(t)
    assert sp.simplify(d ** 2 - sp.expand(t.subs(NUMSUB) ** 2) * X * Y) == 0
    if kind in K: ttxt, Ttxt, ht = K[kind][2], K[kind][3], K[kind][4]
    else: ttxt, Ttxt, ht = KC[kind][1], KC[kind][2], KC[kind][3]
    sgn = sp.sign(sp.N(num(d)))
    if t == 0:
        assert d == 0; hs = "by simp"; dtxt = "0"
    elif kind == 'pi-2al':
        Kf = sp.factor(sp.cancel(d / t)); dtxt = L(d)
        hs = f"by rw [show {dtxt} * ({ttxt}) = {L(Kf)} * ({ttxt}) ^ 2 by field_simp; ring]; positivity"
    elif sgn > 0:
        dtxt = L(d); hs = "by positivity"
    else:
        dn = sp.factor(-d); dtxt = f"(-{L(dn)})"
        tp = ttxt[2:-1] if ttxt.startswith('-(') else None
        assert tp is not None, (kind, d)
        hs = "mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.2 (by positivity)) (neg_nonpos.2 (by positivity))"
    dens = set()
    for e in (d, X, Y, uu):
        for fct in sp.factor_list(sp.denom(sp.cancel(e)))[1]:
            if fct[0].free_symbols: dens.add(fct[0])
    dens.add(uu)
    pre = "".join(f"  have : {L(D)} ≠ 0 := by positivity\n" for D in dens if D.free_symbols)
    rat = not any((vals[n][1].free_symbols & set(SQ.values())) for n in vals) and not d.free_symbols and not X.free_symbols
    def inner_pf(nm):
        e_raw = vals[nm][1]; e = vals[nm][0]
        return f"  · rw [inner3]; {SIMP} <;> " + ("norm_num" if not (e_raw.free_symbols) else lc(e_raw - e))
    fs = "by norm_num" if not (d.free_symbols or X.free_symbols or Y.free_symbols or uu.free_symbols) else "by field_simp <;> ring"
    body = (f"  refine cos_dihedral_of (uu := {L(uu)}) (vv := {L(vv)}) (ww := {L(ww)}) (uv := {L(uv)}) (uw := {L(uw)}) "
            f"(vw := {L(vw)}) (d := {dtxt}) (X := {L(X)}) (Y := {L(Y)}) (t := {ttxt}) (T := {Ttxt}) ?_ ?_ ?_ ?_ ?_ ?_\n"
            f"    (by positivity) ({fs}) ({fs}) ({fs}) (by positivity) (by positivity) ({ht}) ({fs}) ({hs})\n"
            + "\n".join(inner_pf(n) for n in ('uu', 'vv', 'ww', 'uv', 'uw', 'vw')))
    return pre + body
EDG = [(0, 1, 2, 3), (0, 2, 1, 3), (0, 3, 1, 2), (1, 2, 0, 3), (1, 3, 0, 2), (2, 3, 0, 1)]
def length_proof(Pl, i, j, ltx, lsym, k=None, ksym=None, extra=()):
    D = red(ip(sub(Pl[i], Pl[j]), sub(Pl[i], Pl[j])))[1]
    raw = ip(sub(Pl[i], Pl[j]), sub(Pl[i], Pl[j]))
    hcoord = f"(by {SIMP} <;> " + ("norm_num)" if not raw.free_symbols else lc(raw - D) + ")")
    lsq = sp.expand(lsym ** 2)
    if k is None:
        assert sp.simplify((sp.sqrt(D.subs(NUMSUB)) - lsym.subs(NUMSUB)).subs(a, R_(7, 10))) == 0 or abs(num(sp.sqrt(D) - lsym)) < 1e-30, (ltx, D)
        assert sp.simplify(D.subs(NUMSUB) - lsq.subs(NUMSUB)) == 0, (ltx, D, lsq)
        return f"dist_eq_of {hcoord} (by positivity) ({LEN[ltx]})"
    return f"smul_dist_eq_of (by positivity) {hcoord} (by positivity) ({k}" + ")"
# printed lengths: Lean text -> proof of t^2 = D (D = the reduced squared distance, as computed)
def len_hD(ltx, D, lsym):
    D = D
    if not D.free_symbols - set(SQ.values()):
        return "by " + ("norm_num" if '√' not in ltx else ("rw [" + ("div_pow, " if '/' in ltx else "") + ("mul_pow, " if re.match(r'^\d+ \* √', ltx) else "") + "Real.sq_sqrt (by norm_num)] <;> norm_num"))
    m = {"√(1 + a ^ 2)": "by rw [Real.sq_sqrt (by positivity)]; ring",
         "√(1 + 4 * a ^ 2)": "by rw [Real.sq_sqrt (by positivity)]; ring",
         "3 * a": "by ring", "3 * a / 2": "by ring",
         "√(1 + a ^ 2) / 2": "by rw [div_pow, Real.sq_sqrt (by positivity)]; ring",
         "√(4 * √(1 + a ^ 2) ^ 2 - 3 * a ^ 2) / 2": "by rw [div_pow, Real.sq_sqrt (x := 4 * √(1 + a ^ 2) ^ 2 - 3 * a ^ 2) (by rw [Real.sq_sqrt (by positivity)]; nlinarith [sq_nonneg a]), Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 1 + a ^ 2)]; ring",
         "√(√(1 + a ^ 2) ^ 2 + 2 * √(1 + 4 * a ^ 2) ^ 2) / 2": "by rw [div_pow, Real.sq_sqrt (x := √(1 + a ^ 2) ^ 2 + 2 * √(1 + 4 * a ^ 2) ^ 2) (by positivity), Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 1 + a ^ 2), Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 1 + 4 * a ^ 2)]; ring"}
    return m[ltx]
def P(*c): return [sp.sympify(x) for x in c]
out, chal, sol = [], [], []
def row(name, doc, binder, hyps, Pl, Ptxt, lens, angs, lib):
    """lens: list of (Lean text, sympy) ; angs: list of kinds, in the order AB, AC, AD, BC, BD, CD"""
    cells = []
    for (i, j, k, l), (ltx, lsym) in zip(EDG, lens):
        D = red(ip(sub(Pl[i], Pl[j]), sub(Pl[i], Pl[j])))[1]
        assert sp.simplify(D.subs(NUMSUB) - sp.expand(lsym ** 2).subs(NUMSUB)) == 0, (name, ltx, D)
        raw = ip(sub(Pl[i], Pl[j]), sub(Pl[i], Pl[j]))
        hcoord = f"(by {SIMP} <;> " + ("norm_num)" if not (raw.free_symbols & set(SQ.values())) and not raw.free_symbols else (lc(raw - D) + ")"))
        cells.append(f"theorem {lib}_L{i}{j} {binder}{hyps} : dist {Ptxt[i]} {Ptxt[j]} = {ltx} :=\n  dist_eq_of (D := {L(D)}) {hcoord} (by positivity)\n    ({len_hD(ltx, D, lsym)})")
    for (i, j, k, l), kind in zip(EDG, angs):
        th, _, _, _, _, hc, h0, hpi = K[kind]
        cells.append(f"theorem {lib}_A{i}{j} {binder}{hyps} : dihedral {Ptxt[i]} {Ptxt[j]} {Ptxt[k]} {Ptxt[l]} = {th} := by\n"
                     f"  refine dihedral_eq_of ?_ ({hc}) ({h0}) ({hpi})\n" + angle_proof(Pl, i, j, k, l, kind, None))
    out.extend(cells)
    args = " ".join(f"({x})" for x in [lt for lt, _ in lens] + [K[kd][0] for kd in angs])
    stmt = f"TetraRow {' '.join(Ptxt)}\n      {args}"
    callargs = " ".join(v for v in ['a', 'ha'] if v in binder + hyps)
    names = [f"{lib}_L{i}{j}" for i, j, _, _ in EDG] + [f"{lib}_A{i}{j}" for i, j, _, _ in EDG]
    out.append(f"theorem {lib} {binder}{hyps} :\n    {stmt} :=\n  ⟨" + ", ".join(f"{n} {callargs}".strip() for n in names) + "⟩")
    chal.append(f"/-- {doc} -/\ntheorem {name} {binder}{hyps} :\n    {stmt} := by\n  sorry")
    sol.append(f"theorem {name} {binder}{hyps} :\n    {stmt} :=\n  {lib} {callargs}".rstrip())
s3 = SQ[3]; h = R_(1, 2)
FA = [P(0, 0, 0), P(1, 0, a), P(h, s3 / 2, 2 * a), P(0, 0, 3 * a)]
F2 = FA[:3] + [P(0, 0, 3 * a / 2)]
F3 = [FA[0], FA[1], FA[3], P(R_(3, 4), s3 / 4, 3 * a / 2)]
def tx(Pl): return [ltxt(p) for p in Pl]
b = sp.sqrt(1 + a ** 2); c = sp.sqrt(1 + 4 * a ** 2)
LB, LC = ("√(1 + a ^ 2)", b), ("√(1 + 4 * a ^ 2)", c)
FB = "(a : ℝ)"; FH = " (ha : 0 < a)"
row("goldbergTetra1_table", "**Goldberg's Table II, first family `ABCD`, every cell** (lengths `AB` to `CD`, then the dihedral angles; `e = 1`, `b = √(1 + a²)`, `c = √(1 + 4a²)`, `sin α = b/c`)",
    FB, FH, FA, tx(FA), [LB, LC, ("3 * a", 3 * a), LB, LC, LB], ['al', 'pi/2', 'pi/3', 'pi-2al', 'pi/2', 'al'], "tab_g1")
row("goldbergTetra2_table", "**Goldberg's Table II, second family `ABCG`, every cell** (`sin β = √3 a/2b`; the lengths `BG`, `CG` as printed, `√(4b² - 3a²)/2`)",
    FB, FH, F2, tx(F2), [LB, LC, ("3 * a / 2", 3 * a / 2), LB, ("√(4 * √(1 + a ^ 2) ^ 2 - 3 * a ^ 2) / 2", sp.sqrt(4 * b ** 2 - 3 * a ** 2) / 2),
    ("√(4 * √(1 + a ^ 2) ^ 2 - 3 * a ^ 2) / 2", sp.sqrt(4 * b ** 2 - 3 * a ** 2) / 2)], ['al', 'pi/2', 'pi/3', 'pi2-al', 'pi2+be', 'pi2-be'], "tab_g2")
row("goldbergTetra3_table", "**Goldberg's Table II, third family `ABDH`, every cell** (in the order `AB, AD, AH, BD, BH, DH`; `sin γ = a/c`; `AH = DH = √(b² + 2c²)/2` as printed)",
    FB, FH, F3, tx(F3), [LB, ("3 * a", 3 * a), ("√(√(1 + a ^ 2) ^ 2 + 2 * √(1 + 4 * a ^ 2) ^ 2) / 2", sp.sqrt(b ** 2 + 2 * c ** 2) / 2), LC, ("√(1 + a ^ 2) / 2", b / 2),
    ("√(√(1 + a ^ 2) ^ 2 + 2 * √(1 + 4 * a ^ 2) ^ 2) / 2", sp.sqrt(b ** 2 + 2 * c ** 2) / 2)], ['al', 'pi/6', 'pi2+ga', 'pi/2', 'pi-2al', 'pi2-ga'], "tab_g3")
# Table I, Goldberg's lettering (a labelling that matches every printed length)
P0, Q0, R0, S0 = P(0, 0, 0), P(0, 0, 2), P(1, 1, 1), P(1, -1, 1)
M0, T0, Z0, N0 = P(0, 0, 1), P(-1, -1, 1), P(h, 0, 1), P(h, -h, R_(3, 2))
s2, s5, s11 = SQ[2], SQ[5], SQ[11]
def lens_of(spec): return [(t, e) for t, e in spec]
TAB = [
 ("sommerville1", "Sommerville No. 1", [P0, Q0, R0, S0], [("√3", s3), ("√3", s3), ("2", 2), ("2", 2), ("√3", s3), ("√3", s3)], ['pi/3', 'pi/3', 'pi/2', 'pi/2', 'pi/3', 'pi/3']),
 ("sommerville2", "Sommerville No. 2", [P0, M0, R0, S0], [("√3", s3), ("√2", s2), ("2", 2), ("1", 1), ("√3", s3), ("√2", s2)], ['pi/3', 'pi/2', 'pi/4', 'pi/2', 'pi/3', 'pi/2']),
 ("sommerville3", "Sommerville No. 3", [P0, R0, S0, T0], [("√3", s3), ("2 * √2", 2 * s2), ("2", 2), ("√3", s3), ("√3", s3), ("2", 2)], ['pi/3', 'pi/2', 'pi/4', 'pi/3', '2pi/3', 'pi/4']),
 ("sommerville4", "Sommerville No. 4", [Z0, P0, R0, S0], [("√3", s3), ("√3", s3), ("√5 / 2", s5 / 2), ("2", 2), ("√5 / 2", s5 / 2), ("√5 / 2", s5 / 2)], ['pi/6', 'pi/6', 'pi-th', 'pi/4', 'pi2+th2', 'pi2+th2']),
 ("baumgartnerT2", "Baumgartner's T₂", [P0, R0, N0, Q0], [("√3", s3), ("√3", s3), ("√11 / 2", s11 / 2), ("2", 2), ("√11 / 2", s11 / 2), ("√3 / 2", s3 / 2)], ['pi/6', 'pi/3', 't2obt', 'pi/2', 't2acu', 'pi/3']),
]
TABLAB = {}
def d2(p, q): return red(ip(sub(p, q), sub(p, q)))[1]
for key, nm, pts, lens, angs in TAB:
    lab = None
    for perm in itertools.permutations(range(4)):
        Q = [pts[x] for x in perm]
        if all(sp.simplify(d2(Q[i], Q[j]).subs(NUMSUB) - sp.sympify(lens[e][1]).subs(NUMSUB) ** 2) == 0 for e, (i, j, _, _) in enumerate(EDG)):
            ok = True
            for (i, j, k, l), kd in zip(EDG, angs):
                u, v, w = sub(Q[j], Q[i]), sub(Q[k], Q[i]), sub(Q[l], Q[i])
                dd = red(ip(v, w) - ip(u, v) * ip(u, w) / ip(u, u))[1]
                X = red(ip(v, v) - ip(u, v) ** 2 / ip(u, u))[1]; Y = red(ip(w, w) - ip(u, w) ** 2 / ip(u, u))[1]
                if abs(num(dd / sp.sqrt(X * Y)) - num(tval(kd))) > 1e-30: ok = False; break
            if ok: lab = Q; break
    assert lab is not None, nm
    if key == 'baumgartnerT2': assert lab == [R0, P0, Q0, N0], lab
    print(nm, 'labelling', [pts.index(x) for x in lab], flush=True)
    TABLAB[key] = lab
    row(f"{key}_table", f"**Goldberg's Table I, {nm}, every cell** in Goldberg's lettering" + (" (the angles at `AD` and `BD` as computed: Table I prints them exchanged)" if key == 'baumgartnerT2' else "") + (" (the angles `180° - θ`, `90° + θ/2` with `cos θ = 2/3`)" if key == 'sommerville4' else ""),
        "", "", lab, tx(lab), lens, angs, f"tab_{key}")

# ---------------------------------------------------------------- sums and the printed values that fail
FAM_ALPHA = f"Real.arcsin ({A_})"
def sumthm(name, doc, binder, hyps, Ptxt, lib, val, callargs):
    stmt = f"dihedralSum {' '.join(Ptxt)} = {val}"
    out.append(f"theorem {lib}_sum {binder}{hyps} : {stmt} := by\n  obtain ⟨-, -, -, -, -, -, h1, h2, h3, h4, h5, h6⟩ := {lib} {callargs}\n"
               f"  rw [dihedralSum, h1, h2, h3, h4, h5, h6]; ring")
    chal.append(f"/-- {doc} -/\ntheorem {name} {binder}{hyps} :\n    {stmt} := by\n  sorry")
    sol.append(f"theorem {name} {binder}{hyps} :\n    {stmt} :=\n  {lib}_sum {callargs}".rstrip())
sumthm("goldbergTetra1_dihedralSum", "the angle sum of the first family, as printed: `7π/3`", FB, FH, tx(FA), "tab_g1", "7 * π / 3", "a ha")
sumthm("goldbergTetra2_dihedralSum", "the angle sum of the second family, as printed: `7π/3`", FB, FH, tx(F2), "tab_g2", "7 * π / 3", "a ha")
sumthm("goldbergTetra3_dihedralSum", "**the angle sum of the third family is `8π/3 - α`** (Goldberg's Table II prints `7π/3 - α`)", FB, FH, tx(F3), "tab_g3", f"8 * π / 3 - {FAM_ALPHA}", "a ha")
st = f"dihedralSum {' '.join(tx(F3))} ≠ 7 * π / 3 - {FAM_ALPHA}"
out.append(f"theorem tab_g3_sum_ne {FB}{FH} : {st} := by\n  rw [tab_g3_sum a ha]; intro h; linarith [Real.pi_pos]")
chal.append(f"/-- the printed sum `7π/3 - α` of the third family fails for every member -/\ntheorem goldbergTetra3_dihedralSum_ne_printed {FB}{FH} :\n    {st} := by\n  sorry")
sol.append(f"theorem goldbergTetra3_dihedralSum_ne_printed {FB}{FH} :\n    {st} :=\n  tab_g3_sum_ne a ha")
sumthm("sommerville1_dihedralSum", "the angle sum of Sommerville's No. 1, as printed: 420° = `7π/3`", "", "", tx(TABLAB['sommerville1']), "tab_sommerville1", "7 * π / 3", "")
sumthm("sommerville2_dihedralSum", "the angle sum of Sommerville's No. 2, as printed: 435° = `29π/12`", "", "", tx(TABLAB['sommerville2']), "tab_sommerville2", "29 * π / 12", "")
sumthm("sommerville3_dihedralSum", "the angle sum of Sommerville's No. 3, as printed: 420° = `7π/3`", "", "", tx(TABLAB['sommerville3']), "tab_sommerville3", "7 * π / 3", "")
T2L = tx(TABLAB['baumgartnerT2'])
st = f"dihedral {T2L[0]} {T2L[3]} {T2L[1]} {T2L[2]} ≠ π / 2 - Real.arcsin (√3 / 6)"
out.append(f"theorem tab_t2_AD_ne : {st} := by\n  obtain ⟨-, -, -, -, -, -, -, -, h3, -, -, -⟩ := tab_baumgartnerT2\n"
           f"  rw [h3]; intro h; linarith [Real.arcsin_pos.2 (by positivity : (0 : ℝ) < √3 / 6)]")
chal.append(f"/-- the printed value `90° - φ` at `AD` of `T₂` fails (`sin φ = √3/6`, the value of Table II at `α = π/3`; the angle there is `90° + φ`) -/\ntheorem baumgartnerT2_AD_ne_printed :\n    {st} := by\n  sorry")
sol.append(f"theorem baumgartnerT2_AD_ne_printed :\n    {st} :=\n  tab_t2_AD_ne")

# ---------------------------------------------------------------- Hill's types and Art. 9, Edmonds's two values
def lsq_rw(ltx):
    m = {"√(r ^ 2 + 1)": ["Real.sq_sqrt (by positivity : (0 : ℝ) ≤ r ^ 2 + 1)"],
         "√(9 - 3 * r ^ 2)": ["Real.sq_sqrt (by nlinarith [hrel, sq_nonneg (r * a)] : (0 : ℝ) ≤ 9 - 3 * r ^ 2)"],
         "√(9 - 3 * r ^ 2) / 2": ["div_pow", "Real.sq_sqrt (by nlinarith [hrel, sq_nonneg (r * a)] : (0 : ℝ) ≤ 9 - 3 * r ^ 2)"],
         "√(5 * r ^ 2 + 1) / 2": ["div_pow", "Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 5 * r ^ 2 + 1)"],
         "√(r ^ 2 + 9) / 2": ["div_pow", "Real.sq_sqrt (by positivity : (0 : ℝ) ≤ r ^ 2 + 9)"],
         "√(r ^ 2 + 1) / 2": ["div_pow", "Real.sq_sqrt (by positivity : (0 : ℝ) ≤ r ^ 2 + 1)"],
         "√3": ["tsq3"], "√2": ["tsq2"], "√5 / 2": ["div_pow", "tsq5"], "2": [], "1": [],
         "√(3 / 2)": ["Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3 / 2)"], "√(2 / 3)": ["Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2 / 3)"]}
    return m[ltx]
def scaled(name, doc, binder, hyps, Pl, lens, ktxt, ksq, ksym, lib, callargs, rel=None):
    names = []
    for e, ((i, j, _, _), (ltx, lsym)) in enumerate(zip(EDG, lens)):
        raw = ip(sub(Pl[i], Pl[j]), sub(Pl[i], Pl[j])); D = red(raw)[1]
        lhs = ksym ** 2 * D; lsq = sp.expand(lsym ** 2)
        hcoord = f"(by {SIMP} <;> " + ("norm_num)" if not raw.free_symbols else lc(raw - D) + ")")
        rws = ([ksq] if ksq else []) + lsq_rw(ltx)
        if rel is None:
            assert sp.simplify((lhs - lsq).subs(NUMSUB)) == 0, (name, ltx, D)
            hD = f"by rw [{', '.join(rws)}] <;> norm_num" if rws else "by norm_num"
        else:
            cof = sp.cancel((lhs - lsq) / rel)
            assert cof.is_polynomial(a, r) and not (cof.free_symbols & {a}), (name, ltx, cof)
            hD = f"by rw [{', '.join(rws)}]; linear_combination {L(cof)} * hrel"
        nm_ = f"{lib}_S{i}{j}"; names.append(nm_)
        out.append(f"theorem {nm_} {binder}{hyps} : {ktxt} * dist {tx(Pl)[i]} {tx(Pl)[j]} = {ltx} :=\n"
                   f"  smul_dist_eq_of (D := {L(D)}) (by positivity) {hcoord} (by positivity)\n    ({hD})")
    stmt = f"ScaledLengths ({ktxt}) {' '.join(tx(Pl))}\n      " + " ".join(f"({lt})" for lt, _ in lens)
    out.append(f"theorem {lib} {binder}{hyps} :\n    {stmt} :=\n  ⟨" + ", ".join(f"{n} {callargs}".strip() for n in names) + "⟩")
    chal.append(f"/-- {doc} -/\ntheorem {name} {binder}{hyps} :\n    {stmt} := by\n  sorry")
    sol.append(f"theorem {name} {binder}{hyps} :\n    {stmt} :=\n  {lib} {callargs}".rstrip())
HB = "(a r : ℝ)"; HH = " (ha : 0 < a) (hr : 0 < r) (hrel : 4 * r ^ 2 * a ^ 2 = 3 - r ^ 2)"
REL_ = 4 * r ** 2 * a ** 2 - 3 + r ** 2
KH, KHSQ, KHS = "2 * r / √3", "show (2 * r / √3) ^ 2 = 4 * r ^ 2 / 3 by rw [div_pow, mul_pow, tsq3]; norm_num", 4 * r ** 2 / 3
ra = sp.sqrt(1 + r ** 2); r9 = sp.sqrt(9 - 3 * r ** 2)
scaled("hill_first_type", "**Hill's first type is Goldberg's first family.** Hill (1895, Art. 4) gives `ABCD` by `AB = BD = DC = √(1 + r²)`, `AD = BC = 2`, `AC = √(9 - 3r²)` (his unit), `0 < r² < 3`. Read Hill's `A, B, D, C` as Goldberg's `A, B, C, D`: the member `a` with `4r²a² = 3 - r²`, scaled by `2r/√3` (Goldberg's `e` in Hill's unit), has Hill's six lengths",
       HB, HH, [FA[0], FA[1], FA[3], FA[2]], [("√(r ^ 2 + 1)", ra), ("√(9 - 3 * r ^ 2)", r9), ("2", 2), ("2", 2), ("√(r ^ 2 + 1)", ra), ("√(r ^ 2 + 1)", ra)],
       KH, KHSQ, sp.sqrt(KHS), "hill_t1", "a r ha hr hrel", REL_)
scaled("hill_second_type", "**Hill's second type is Goldberg's second family.** Hill's `BDJA` (Art. 6, `J` the midpoint of `AC`) with his printed lengths `BD = BA = √(r² + 1)`, `BJ = DJ = √(5r² + 1)/2`, `DA = 2`, `JA = √(9 - 3r²)/2` is Goldberg's `B, C, G, A` of the same member, scaled as in `hill_first_type`",
       HB, HH, [F2[1], F2[2], F2[3], F2[0]], [("√(r ^ 2 + 1)", ra), ("√(5 * r ^ 2 + 1) / 2", sp.sqrt(5 * r ** 2 + 1) / 2), ("√(r ^ 2 + 1)", ra), ("√(5 * r ^ 2 + 1) / 2", sp.sqrt(5 * r ** 2 + 1) / 2), ("2", 2), ("√(9 - 3 * r ^ 2) / 2", r9 / 2)],
       KH, KHSQ, sp.sqrt(KHS), "hill_t2", "a r ha hr hrel", REL_)
scaled("hill_third_type", "**Hill's third type is Goldberg's third family.** Hill's `ACKB` (Art. 7, `K` the midpoint of `BD`) with his printed lengths `AC = √(9 - 3r²)`, `AK = CK = √(r² + 9)/2`, `AB = √(r² + 1)`, `CB = 2`, `KB = √(r² + 1)/2` is Goldberg's `A, D, H, B` of the same member, scaled as in `hill_first_type`",
       HB, HH, [F3[0], F3[2], F3[3], F3[1]], [("√(9 - 3 * r ^ 2)", r9), ("√(r ^ 2 + 9) / 2", sp.sqrt(r ** 2 + 9) / 2), ("√(r ^ 2 + 1)", ra), ("√(r ^ 2 + 9) / 2", sp.sqrt(r ** 2 + 9) / 2), ("2", 2), ("√(r ^ 2 + 1) / 2", ra / 2)],
       KH, KHSQ, sp.sqrt(KHS), "hill_t3", "a r ha hr hrel", REL_)
scaled("hill_sommerville1", "Hill's first type at `r² = 2` (Art. 9 (A): `AB = BD = DC = CA = √3`, `AD = BC = 2`) is Sommerville's No. 1, with Hill's `A, B, C, D` at `P, R, S, Q`",
       "", "", [P0, R0, S0, Q0], [("√3", s3), ("√3", s3), ("2", 2), ("2", 2), ("√3", s3), ("√3", s3)], "1", "one_pow, one_mul", 1, "hill_s1", "")
scaled("hill_ABOD_sommerville2", "Hill's `ABOD` (Art. 9 (A), `O` the midpoint of `BC`: `AB = BD = √3`, `AO = OD = √2`, `AD = 2`, `BO = 1`) is Sommerville's No. 2",
       "", "", [R0, P0, M0, S0], [("√3", s3), ("√2", s2), ("2", 2), ("1", 1), ("√3", s3), ("√2", s2)], "1", "one_pow, one_mul", 1, "hill_s2", "")
scaled("hill_MABD_sommerville4", "**Hill's `MABD` is Sommerville's No. 4** (Art. 9 (B), `M` the centre of the sphere through the corners of the `r² = 2` tetrahedron: `MA = MB = MD = √5/2`, `AB = BD = √3`, `AD = 2`); Goldberg's Table I marks No. 4 \"(Not in HILL)\"",
       "", "", [Z0, R0, P0, S0], [("√5 / 2", s5 / 2), ("√5 / 2", s5 / 2), ("√5 / 2", s5 / 2), ("√3", s3), ("2", 2), ("√3", s3)], "1", "one_pow, one_mul", 1, "hill_s4", "")
# Edmonds 2007: AB = BC = CD = p, CA = AD = DB = 1
s10 = SQ[10]
EA = [P(h, 0, s10 / 8), P(-R_(1, 4), s5 / 4, -s10 / 8), P(R_(1, 4), -s5 / 4, -s10 / 8), P(-h, 0, s10 / 8)]
p32 = sp.sqrt(R_(3, 2)); p23 = sp.sqrt(R_(2, 3))
scaled("edmonds_three_halves_lengths", "", "", "", EA, [("√(3 / 2)", p32), ("1", 1), ("1", 1), ("√(3 / 2)", p32), ("1", 1), ("√(3 / 2)", p32)], "1", "one_pow, one_mul", 1, "edm_e32", "")
chal.pop(); sol.pop()
EB = [P(0, 0, 0), P(1, 0, s5 / 5), P(h, s3 / 2, 2 * s5 / 5), P(0, 0, 3 * s5 / 5)]
scaled("edmonds_two_thirds_lengths", "", "", "", EB, [("√(2 / 3)", p23), ("1", 1), ("1", 1), ("√(2 / 3)", p23), ("1", 1), ("√(2 / 3)", p23)], "√5 / 3", "show (√5 / 3) ^ 2 = 5 / 9 by rw [div_pow, tsq5]; norm_num", s5 / 3, "edm_e23", "")
chal.pop(); sol.pop()
def ang_cell(nm, Pl, e, kind):
    i, j, k, l = EDG[e]; T_ = tx(Pl)
    if kind in K:
        th, _, _, _, _, hc, h0, hpi = K[kind]
        out.append(f"theorem {nm} : dihedral {T_[i]} {T_[j]} {T_[k]} {T_[l]} = {th} := by\n  refine dihedral_eq_of ?_ ({hc}) ({h0}) ({hpi})\n" + angle_proof(Pl, i, j, k, l, kind, None))
    else:
        out.append(f"theorem {nm} : Real.cos (dihedral {T_[i]} {T_[j]} {T_[k]} {T_[l]}) = {KC[kind][1]} := by\n" + angle_proof(Pl, i, j, k, l, kind, None))
def dh(Pl, e):
    i, j, k, l = EDG[e]; T_ = tx(Pl); return f"dihedral {T_[i]} {T_[j]} {T_[k]} {T_[l]}"
ang_cell("edm_e32_AB", EA, 0, 'pi/2'); ang_cell("edm_e32_BC", EA, 3, 'pi/3')
ang_cell("edm_e32_AC", EA, 1, 'cs3/3'); ang_cell("edm_e32_AD", EA, 2, 'c1/3')
ang_cell("edm_e23_AB", EB, 0, 'cs3/3'); ang_cell("edm_e23_BC", EB, 3, 'c1/3')
ang_cell("edm_e23_AC", EB, 1, 'pi/2'); ang_cell("edm_e23_AD", EB, 2, 'pi/3')
for nm, Pl, kt, lens, eqp, ltp, lib, doc in [
    ("edmonds_three_halves", EA, "1", "(√(3 / 2)) 1 1 (√(3 / 2)) 1 (√(3 / 2))", (0, 3), (1, 2), "edm_e32",
     "**Edmonds 2007, case (xi), `p = √(3/2)`**: the tetrahedron with `AB = BC = CD = √(3/2)`, `CA = AD = DB = 1` satisfies `2∠AB + 3∠BC = 2π` and not `2∠CA + 3∠AD = 2π` (Edmonds pp. 294–295 assign the first equation to `p = √(2/3)` and the second to `√(3/2)`: exchanged)"),
    ("edmonds_two_thirds", EB, "√5 / 3", "(√(2 / 3)) 1 1 (√(2 / 3)) 1 (√(2 / 3))", (1, 2), (0, 3), "edm_e23",
     "**Edmonds 2007, case (xi), `p = √(2/3)`** (Goldberg's first family at `a = √5/5`, scaled by `√5/3`): `2∠CA + 3∠AD = 2π` holds and `2∠AB + 3∠BC = 2π` fails")]:
    e1, e2 = eqp; f1, f2 = ltp
    stmt = (f"ScaledLengths ({kt}) {' '.join(tx(Pl))} {lens} ∧\n      2 * {dh(Pl, e1)} + 3 * {dh(Pl, e2)} = 2 * π ∧\n"
            f"      2 * {dh(Pl, f1)} + 3 * {dh(Pl, f2)} < 2 * π")
    names = {0: 'AB', 1: 'AC', 2: 'AD', 3: 'BC'}
    out.append(f"theorem {lib}_all :\n    {stmt} :=\n  ⟨{lib}, by rw [{lib}_{names[e1]}, {lib}_{names[e2]}]; ring,\n"
               f"    edmonds_lt {lib}_{names[f1]} {lib}_{names[f2]} (angle_nonneg _ _) (angle_le_pi _ _) (angle_nonneg _ _) (angle_le_pi _ _)⟩")
    chal.append(f"/-- {doc} -/\ntheorem {nm} :\n    {stmt} := by\n  sorry")
    sol.append(f"theorem {nm} :\n    {stmt} :=\n  {lib}_all")
open(os.path.join(HERE, 'table_body.lean'), 'w').write("\n\n".join(out) + "\n")
open(os.path.join(HERE, 'table_challenge.lean'), 'w').write("\n\n".join(chal) + "\n")
open(os.path.join(HERE, 'table_solution.lean'), 'w').write("\n\n".join(sol) + "\n")
print('cells', len(out), 'FINAL ok')
