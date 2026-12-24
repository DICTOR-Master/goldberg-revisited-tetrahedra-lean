#!/usr/bin/env python3
"""Generate GoldbergRevisited/TetraSame.lean and the matching Challenge/Solution statements (same_challenge.lean,
same_solution.lean, written in the current directory): congruences of sets from six lengths, direct and mirror
congruences, Goldberg's screw and half-turn. For each pair of tetrahedra with rational corners the script computes
the integers 4 * length^2, lists the maps of corners to corners that keep the six lengths, and the quotient of the
determinants of the edge vectors for each; Lean checks the list by kernel evaluation and each determinant by
norm_num. With Claude (Anthropic)."""
import json, re
from fractions import Fraction as F
from itertools import product
def fr(x):
    x=F(x); return str(x.numerator) if x.denominator==1 else f"{x.numerator}/{x.denominator}"
def pt(p): return "(!₂[" + ", ".join(fr(c) for c in p) + "] : Space)"
def vec(l): return "![" + ", ".join(l) + "]"
def sq(P): return [[int(4*sum((F(x)-F(y))**2 for x,y in zip(p,q))) for q in P] for p in P]
def det(P):
    u,v,w=[[F(P[i][c])-F(P[0][c]) for c in range(3)] for i in (1,2,3)]
    return u[0]*(v[1]*w[2]-v[2]*w[1])-u[1]*(v[0]*w[2]-v[2]*w[0])+u[2]*(v[0]*w[1]-v[1]*w[0])
h=F(1,2)
o=['''module

public import GoldbergRevisited.TetraCongr

@[expose] public section

/-!
# The identifications as congruences; direct and mirror congruences; the screw

Generated statements over `TetraCongr.lean`: Hill's types and the special members as congruent sets; No. 2 and
No. 4 congruent to no similar copy of a member; `T₂` with no symmetry but the identity; for each pair of parts,
whether the congruences between them are direct or mirror images (the determinant of the edge vectors, over every
order of the corners that keeps the lengths: kernel evaluation); Goldberg's screw and the half-turn of `ABCD`.
-/

namespace GoldbergRevisited

open Set MeasureTheory Real
''']
chal=[]; sol=[]
def compared(name, doc, binders, stmt, proof):
    b=(" "+binders) if binders else ""
    chal.append(f"/-- {doc} -/\ntheorem {name}{b} :\n    {stmt} := by\n  sorry")
    sol.append(f"theorem {name}{b} :\n    {stmt} :=\n  {proof}")
tabs={}
def table(key, P):
    if key in tabs: return
    tabs[key]=P; M=sq(P)
    m="![" + ", ".join("![" + ", ".join(str(x) for x in row) + "]" for row in M) + "]"
    v=vec([pt(p) for p in P])
    o.append(f"def sqc_{key} : Fin 4 → Fin 4 → ℤ := fun i j => {m} i j")
    o.append(f"theorem sqc_{key}_eq (u v : Fin 4) : 4 * dist ({v} u) ({v} v) ^ 2 = (sqc_{key} u v : ℝ) := by\n  rw [dist_sq3]; fin_cases u <;> fin_cases v <;> simp [sqc_{key}] <;> norm_num")
def hullS(P): return "convexHull ℝ {" + ", ".join(pt(p) for p in P) + "}"
def volne(name, P):
    r=[F(P[1][c])-F(P[0][c]) for c in range(3)],[F(P[2][c])-F(P[1][c]) for c in range(3)],[F(P[3][c])-F(P[2][c]) for c in range(3)]
    u,v,w=r; d=u[0]*(v[1]*w[2]-v[2]*w[1])-u[1]*(v[0]*w[2]-v[2]*w[0])+u[2]*(v[0]*w[1]-v[1]*w[0])
    assert d!=0
    o.append(f"theorem {name} : volume ({hullS(P)}) ≠ 0 := by\n  have e : rdet ({pt(P[1])} - {pt(P[0])}) ({pt(P[2])} - {pt(P[1])}) ({pt(P[3])} - {pt(P[2])}) = {fr(d)} := by\n    norm_num [rdet]\n  rw [volume_tet, e]; norm_num")
def fl(f): return "(![" + ", ".join(str(x) for x in f) + "] : Fin 4 → Fin 4)"
# ---------- pairs of parts
def pair(key, P, Q):
    table(key+"P", P); table(key+"Q", Q)
    MP, MQ = sq(P), sq(Q)
    fs=[f for f in product(range(4),repeat=4) if all(MQ[f[i]][f[j]]==MP[i][j] for i in range(4) for j in range(4))]
    assert fs and all(len(set(f))==4 for f in fs)
    signs={f: det([Q[i] for i in f])/det(P) for f in fs}
    assert all(abs(s)==1 for s in signs.values())
    o.append(f"theorem dec_{key} : ∀ f : Fin 4 → Fin 4, (∀ i j : Fin 4, sqc_{key}Q (f i) (f j) = sqc_{key}P i j) →\n    " + " ∨ ".join(f"f = {fl(f)}" for f in fs) + " := by decide +kernel")
    volne(f"vol_{key}", Q)
    HP, HQ = hullS(P), hullS(Q)
    # existence for a given f
    def exists(f, nm):
        s=signs[f]
        dists=[]
        for (i,j) in [(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]:
            dists.append(f"(dist_of_sq (by first | rfl | (simp only [dist_sq3]; norm_num)))")
        Qf=[Q[i] for i in f]
        o.append(f"theorem {nm} : ∃ g : Space ≃ᵃⁱ[ℝ] Space, isoDet g = {fr(s)} ∧ g '' {HP} = {HQ} := by\n"
                 f"  obtain ⟨g, h0, h1, h2, h3, hg⟩ := congr_of_lengths {' '.join(pt(p) for p in P)} {' '.join(pt(p) for p in Qf)}\n    " + "\n    ".join(dists) + "\n"
                 f"  refine ⟨g, ?_, ?_⟩\n"
                 f"  · rw [isoDet_of_corners g {' '.join(pt(p) for p in P)} (by norm_num [edgeDet]), h0, h1, h2, h3]; norm_num [edgeDet]\n"
                 f"  · exact hg.trans (by first | rfl | (refine congrArg (convexHull ℝ) ?_; ext y; simp only [mem_insert_iff, mem_singleton_iff]; tauto))")
    vals=set(signs.values())
    if len(vals)==1:
        s=vals.pop()
        f0=fs[0]
        exists(f0, f"ex_{key}")
        cases=[]
        for f in fs:
            cases.append(f"  · have h0 : g {pt(P[0])} = {pt(Q[f[0]])} := hf 0\n    have h1 : g {pt(P[1])} = {pt(Q[f[1]])} := hf 1\n    have h2 : g {pt(P[2])} = {pt(Q[f[2]])} := hf 2\n    have h3 : g {pt(P[3])} = {pt(Q[f[3]])} := hf 3\n"
                         f"    rw [isoDet_of_corners g {' '.join(pt(p) for p in P)} (by norm_num [edgeDet]), h0, h1, h2, h3]; norm_num [edgeDet]")
        rc=" | ".join(["rfl"]*len(fs))
        o.append(f"theorem all_{key} (g : Space ≃ᵃⁱ[ℝ] Space) (h : g '' {HP} = {HQ}) : isoDet g = {fr(s)} := by\n"
                 f"  obtain ⟨f, hf⟩ := index_of_congr g {vec([pt(p) for p in P])} {vec([pt(p) for p in Q])} h vol_{key}\n"
                 f"  have hl : ∀ i j : Fin 4, sqc_{key}Q (f i) (f j) = sqc_{key}P i j := fun i j => by\n"
                 f"    exact_mod_cast (by rw [← sqc_{key}Q_eq, ← sqc_{key}P_eq, ← hf i, ← hf j, g.dist_map] :\n      (sqc_{key}Q (f i) (f j) : ℝ) = sqc_{key}P i j)\n"
                 f"  rcases dec_{key} f hl with {rc}\n" + "\n".join(cases))
        stmt=f"(∃ g : Space ≃ᵃⁱ[ℝ] Space, isoDet g = {fr(s)} ∧ g '' {HP} = {HQ}) ∧\n      ∀ g : Space ≃ᵃⁱ[ℝ] Space, g '' {HP} = {HQ} → isoDet g = {fr(s)}"
        return stmt, f"⟨ex_{key}, all_{key}⟩", ("mirror" if s==-1 else "direct")
    else:
        fp=[f for f in fs if signs[f]==1][0]; fm=[f for f in fs if signs[f]==-1][0]
        exists(fp, f"exp_{key}"); exists(fm, f"exm_{key}")
        stmt=f"(∃ g : Space ≃ᵃⁱ[ℝ] Space, isoDet g = 1 ∧ g '' {HP} = {HQ}) ∧\n      ∃ g : Space ≃ᵃⁱ[ℝ] Space, isoDet g = -1 ∧ g '' {HP} = {HQ}"
        return stmt, f"⟨exp_{key}, exm_{key}⟩", "both"
A,B,Dd,O,E,M,Pm=(0,0,0),(1,1,1),(0,0,2),(1,0,1),(0,0,1),(h,0,1),(0,0,1)
res={}
res['hA']=pair('hA',[A,B,E,O],[Dd,B,E,O])
res['hB']=pair('hB',[M,Pm,Dd,B],[M,Pm,A,B])
Pp,Qq,Rr,Ss,Tt,Mm,Zz,Nn=(0,0,0),(0,0,2),(1,1,1),(1,-1,1),(-1,-1,1),(0,0,1),(h,0,1),(h,-h,F(3,2))
res['n2a']=pair('n2a',[Pp,Mm,Rr,Ss],[Qq,Mm,Rr,Ss])
res['n2b']=pair('n2b',[Pp,Mm,Rr,Ss],[Pp,Mm,Tt,Ss])
res['n4a']=pair('n4a',[Zz,Pp,Rr,Ss],[Zz,Qq,Rr,Ss])
res['n4b']=pair('n4b',[Zz,Pp,Rr,Ss],[Zz,Rr,Pp,Qq])
res['n4c']=pair('n4c',[Zz,Pp,Rr,Ss],[Zz,Ss,Pp,Qq])
res['t2h']=pair('t2h',[Pp,Rr,Nn,Qq],[Rr,Pp,Nn,Ss])
print({k:v[2] for k,v in res.items()})
json.dump({k:v[2] for k,v in res.items()},open('pair_kinds.json','w'))
compared("hill_halves_orientation", "**Hill's Art. 9: the halves are mirror images** (1895, pp. 41, 51, 52). The halves `ABEO` and `DBEO` of `ABOD` (first part) and the halves `MPDB` and `MPAB` of `MABD` (second part), placed as in `hill_ABEO` and `hill_MPDB`: an isometry with determinant `-1` carries one half onto the other, and every isometry that carries one half onto the other has determinant `-1` (`isoDet`), so the halves are mirror images and are not directly congruent",
         "", f"({res['hA'][0]}) ∧\n      ({res['hB'][0]})", f"⟨{res['hA'][1]}, {res['hB'][1]}⟩")
kindtxt={'mirror':"every congruence is a mirror image (determinant `-1`)",'direct':"every congruence is direct (determinant `1`)",'both':"there are a direct congruence and a mirror image (the part has a mirror symmetry)"}
assert [res[k][2] for k in ('n2a','n2b','n4a','n4b','n4c','t2h')]==['both']*5+['direct']
compared("tableI_parts_orientation", "**The parts of Goldberg's Table I: direct or mirror congruence** (`isoDet g` is the determinant of the isometry `g`; points as in `sommerville2_halves`, `sommerville4_quarters`, `baumgartnerT2_halves`). Five pairs of parts, each with both a direct congruence and a mirror image between the two parts (the part has a mirror symmetry): the halves `PMRS`, `QMRS` of No. 1; the halves `PMRS`, `PMTS` of No. 3; the quarter `ZPRS` of No. 1 with each of the quarters `ZQRS`, `ZRPQ`, `ZSPQ`. Then the halves `PRNQ`, `RPNS` of No. 1 (`T₂`): a direct congruence exists and every congruence is direct (determinant `1`)",
         "", " ∧\n      ".join(f"({res[k][0]})" for k in ('n2a','n2b','n4a','n4b','n4c','t2h')), "⟨" + ", ".join(res[k][1] for k in ('n2a','n2b','n4a','n4b','n4c','t2h')) + "⟩")
# ---------- T2: no symmetry
T2=[(0,0,0),(1,1,1),(h,-h,F(3,2)),(0,0,2)]
table('t2d',T2); M2=sq(T2)
assert [f for f in product(range(4),repeat=4) if all(M2[f[i]][f[j]]==M2[i][j] for i in range(4) for j in range(4))]==[(0,1,2,3)]
o.append("theorem dec_t2d : ∀ f : Fin 4 → Fin 4, (∀ i j : Fin 4, sqc_t2d (f i) (f j) = sqc_t2d i j) → f = (![0, 1, 2, 3] : Fin 4 → Fin 4) := by decide +kernel")
volne("vol_t2d", T2)
o.append(f"""theorem t2_sym_refl (g : Space ≃ᵃⁱ[ℝ] Space) (h : g '' baumgartnerT2 = baumgartnerT2) :
    g = AffineIsometryEquiv.refl ℝ Space := by
  obtain ⟨f, hf⟩ := index_of_congr g {vec([pt(p) for p in T2])} {vec([pt(p) for p in T2])} h vol_t2d
  have hl : ∀ i j : Fin 4, sqc_t2d (f i) (f j) = sqc_t2d i j := fun i j => by
    exact_mod_cast (by rw [← sqc_t2d_eq, ← sqc_t2d_eq, ← hf i, ← hf j, g.dist_map] :
      (sqc_t2d (f i) (f j) : ℝ) = sqc_t2d i j)
  have e := dec_t2d f hl
  subst e
  exact iso_eq_refl g {' '.join(pt(p) for p in T2)} (by norm_num [edgeDet]) (hf 0) (hf 1) (hf 2) (hf 3)""")
compared("baumgartnerT2_symmetry_trivial", "**`T₂` is unsymmetric** (Goldberg 1974, Table I and p. 349): the only isometry of space that carries `T₂` onto itself is the identity. In particular no isometry that reverses orientation does, so `T₂` is not directly congruent to its mirror image",
         "(g : Space ≃ᵃⁱ[ℝ] Space) (h : g '' baumgartnerT2 = baumgartnerT2)", "g = AffineIsometryEquiv.refl ℝ Space", "t2_sym_refl g h")
# ---------- no family
Af="(!₂[0, 0, 0] : Space)"; Bf="(!₂[1, 0, a] : Space)"; Cf="(!₂[1/2, √3/2, 2*a] : Space)"; Df="(!₂[0, 0, 3*a] : Space)"; Gf="(!₂[0, 0, 3*a/2] : Space)"; Hf="(!₂[3/4, √3/4, 3*a/2] : Space)"
PF={1:[Af,Bf,Cf,Df],2:[Af,Bf,Cf,Gf],3:[Af,Bf,Df,Hf]}
L={1:{(0,1):("1 + a ^ 2","0"),(0,2):("1 + 4 * a ^ 2","1/4"),(0,3):("9 * a ^ 2","0"),(1,2):("1 + a ^ 2","1/4"),(1,3):("1 + 4 * a ^ 2","0"),(2,3):("1 + a ^ 2","1/4")},
   2:{(0,1):("1 + a ^ 2","0"),(0,2):("1 + 4 * a ^ 2","1/4"),(0,3):("9 * a ^ 2 / 4","0"),(1,2):("1 + a ^ 2","1/4"),(1,3):("1 + a ^ 2 / 4","0"),(2,3):("1 + a ^ 2 / 4","1/4")},
   3:{(0,1):("1 + a ^ 2","0"),(0,2):("9 * a ^ 2","0"),(0,3):("3 / 4 + 9 * a ^ 2 / 4","1/16"),(1,2):("1 + 4 * a ^ 2","0"),(1,3):("1 / 4 + a ^ 2 / 4","1/16"),(2,3):("3 / 4 + 9 * a ^ 2 / 4","1/16")}}
REL={1:["0 < D (f 0) (f 1)","D (f 0) (f 1) = D (f 1) (f 2)","D (f 1) (f 2) = D (f 2) (f 3)","D (f 0) (f 2) = D (f 1) (f 3)","3 * (D (f 0) (f 2) - D (f 0) (f 1)) = D (f 0) (f 3)","D (f 0) (f 3) ≤ 9 * D (f 0) (f 1)"],
     2:["0 < D (f 0) (f 1)","D (f 0) (f 1) = D (f 1) (f 2)","D (f 1) (f 3) = D (f 2) (f 3)","3 * (D (f 0) (f 2) - D (f 0) (f 1)) = 4 * D (f 0) (f 3)","3 * (D (f 0) (f 1) - D (f 1) (f 3)) = D (f 0) (f 3)","D (f 0) (f 3) ≤ 9 * D (f 1) (f 3)"],
     3:["0 < D (f 0) (f 1)","D (f 0) (f 3) = D (f 2) (f 3)","D (f 0) (f 1) = 4 * D (f 1) (f 3)","3 * (D (f 1) (f 2) - D (f 0) (f 1)) = D (f 0) (f 2)","12 * D (f 0) (f 3) = 9 * D (f 0) (f 1) + 2 * D (f 0) (f 2)","D (f 0) (f 2) ≤ 9 * D (f 0) (f 1)"]}
for fm in (1,2,3):
    o.append(f"abbrev relF{fm} (D : Fin 4 → Fin 4 → ℤ) (f : Fin 4 → Fin 4) : Prop :=\n  " + " ∧\n    ".join(REL[fm]))
    pv=vec(PF[fm])
    lines=[f"theorem fam{fm}_relF (a k : ℝ) (hk : 0 < k) (Q : Fin 4 → Space) (D : Fin 4 → Fin 4 → ℤ)\n    (hQ : ∀ u v, 4 * dist (Q u) (Q v) ^ 2 = (D u v : ℝ)) (f : Fin 4 → Fin 4)\n    (h : ∀ i j : Fin 4, k * dist ({pv} i) ({pv} j) = dist (Q (f i)) (Q (f j))) : relF{fm} D f := by",
           f"  have E : ∀ i j : Fin 4, 4 * k ^ 2 * dist ({pv} i) ({pv} j) ^ 2 = (D (f i) (f j) : ℝ) := fun i j => by\n    rw [← hQ, ← h i j]; ring",
           "  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)", "  have hk2 : 0 < k ^ 2 := by positivity", "  have hka := mul_nonneg hk2.le (sq_nonneg a)"]
    for (i,j),(val,c) in L[fm].items():
        tail="" if (i,j)==(0,1) else f"; linear_combination ({c}) * h3"
        lines.append(f"  have d{i}{j} : dist ({pv} {i}) ({pv} {j}) ^ 2 = {val} := by\n    rw [dist_sq3]; simp{tail}")
        lines.append(f"  have e{i}{j} : 4 * k ^ 2 * ({val}) = (D (f {i}) (f {j}) : ℝ) := by rw [← d{i}{j}]; exact E {i} {j}")
    parts=[]
    for rl in REL[fm]:
        rr=re.sub(r"D \(f (\d)\) \(f (\d)\)", r"(D (f \1) (f \2) : ℝ)", rl)
        parts.append(f"by exact_mod_cast (by nlinarith : {rr})")
    lines.append("  exact ⟨" + ",\n    ".join(parts) + "⟩")
    o.append("\n".join(lines))
SOL={'s2':('sommerville2',[(0,0,0),(0,0,1),(1,1,1),(1,-1,1)],"No. 2"),'s4':('sommerville4',[(h,0,1),(0,0,0),(1,1,1),(1,-1,1)],"No. 4")}
for s,(nm,Q,lab) in SOL.items():
    table(s+'d',Q); MQ=sq(Q)
    qv=vec([pt(p) for p in Q])
    o.append(f"theorem vol_{s}d : volume {nm} ≠ 0 := by rw [vol_{nm}]; norm_num")
    for fm in (1,2,3):
        o.append(f"theorem dec_{s}_fam{fm} : ∀ f : Fin 4 → Fin 4, ¬ relF{fm} sqc_{s}d f := by decide +kernel")
        pv=PF[fm]
        o.append(f"""theorem {s}_fam{fm}_ncongr (a k : ℝ) (hk : 0 < k) : ¬ CongruentSets (scaleSet k (goldbergTetra{fm} a)) {nm} := by
  rintro ⟨g, hg⟩
  have hg' : g '' convexHull ℝ {{k • {pv[0]}, k • {pv[1]}, k • {pv[2]}, k • {pv[3]}}} = {nm} := by
    rw [← scaleSet_hull]; exact hg
  obtain ⟨f, hf⟩ := index_of_congr g (fun i => k • {vec(pv)} i) {qv} hg' vol_{s}d
  refine dec_{s}_fam{fm} f (fam{fm}_relF a k hk _ _ sqc_{s}d_eq f fun i j => ?_)
  rw [← hf i, ← hf j, g.dist_map, dist_smul₀, Real.norm_of_nonneg hk.le]""")
    compared(f"{nm}_congruent_to_no_member", f"**{lab} is a member of none of the three families** (Goldberg 1974, p. 354): for every `a` and every factor `k > 0`, no isometry of space carries `k` times the member `a` of the first, the second or the third family onto {lab} (`CongruentSets`, `scaleSet`)",
             "(a k : ℝ) (hk : 0 < k)", " ∧\n      ".join(f"¬ CongruentSets (scaleSet k (goldbergTetra{fm} a)) {nm}" for fm in (1,2,3)), "⟨" + ", ".join(f"{s}_fam{fm}_ncongr a k hk" for fm in (1,2,3)) + "⟩")
# ---------- screw and half-turn
Ef="(!₂[1, 0, 4*a] : Space)"; Ff="(!₂[1/2, √3/2, 5*a] : Space)"
def dq(c): 
    t=f"; linear_combination ({c}) * h3"
    return f"(dist_of_sq (by first | rfl | (simp only [dist_sq3]; simp; done) | (simp only [dist_sq3]; simp{t})))"
DETV="3 * √3 * a / 2"
o.append(f"""theorem edgeDet_ABCD (a : ℝ) : edgeDet {Af} {Bf} {Cf} {Df} = {DETV} := by
  simp [edgeDet]; ring

theorem edgeDet_BCDE (a : ℝ) : edgeDet {Bf} {Cf} {Df} {Ef} = {DETV} := by
  simp [edgeDet]; ring

theorem edgeDet_DCBA (a : ℝ) : edgeDet {Df} {Cf} {Bf} {Af} = {DETV} := by
  simp [edgeDet]; ring""")
screw_stmt=(f"∃ g : Space ≃ᵃⁱ[ℝ] Space, isoDet g = 1 ∧ g {Af} = {Bf} ∧ g {Bf} = {Cf} ∧\n      g {Cf} = {Df} ∧ g {Df} = {Ef} ∧ g {Ef} = {Ff} ∧\n      ∀ z : ℝ, g (!₂[1/2, √3/6, z] : Space) = (!₂[1/2, √3/6, z + a] : Space)")
o.append(f"""theorem screw_exists (a : ℝ) (ha : 0 < a) :
    {screw_stmt} := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hd : edgeDet {Af} {Bf} {Cf} {Df} ≠ 0 := by rw [edgeDet_ABCD]; positivity
  obtain ⟨g, h0, h1, h2, h4, -⟩ := congr_of_lengths {Af} {Bf} {Cf} {Df} {Bf} {Cf} {Df} {Ef}
    {dq("-1/4")}
    {dq("1/4")}
    {dq("0")}
    {dq("0")}
    {dq("-1/4")}
    {dq("1/4")}
  refine ⟨g, ?_, h0, h1, h2, h4, ?_, fun z => ?_⟩
  · rw [isoDet_of_corners g _ _ _ _ hd, h0, h1, h2, h4, edgeDet_BCDE, edgeDet_ABCD]; exact div_self (by positivity)
  · rw [iso_affine3 g {Af} {Bf} {Cf} {Df} {Ef} 1 0 1
      (by ext i; fin_cases i <;> simp <;> ring), h0, h1, h2, h4]
    ext i; fin_cases i <;> simp <;> ring
  · rw [iso_affine3 g {Af} {Bf} {Cf} {Df} (!₂[1/2, √3/6, z] : Space) (1/3) (1/3) ((z - a) / (3 * a))
      (by ext i; fin_cases i <;> simp <;> field_simp <;> ring), h0, h1, h2, h4]
    ext i; fin_cases i <;> simp <;> field_simp <;> ring""")
compared("goldberg_screw", "**Goldberg's screw** (1974, Section 3): for every `a > 0` a direct isometry of space (`isoDet g = 1`) carries `A` to `B`, `B` to `C`, `C` to `D`, `D` to `E` and `E` to `F`, hence `ABCD` onto `BCDE` and `BCDE` onto `CDEF`, and moves every point `(1/2, √3/6, z)` of the axis of the prism to `(1/2, √3/6, z + a)`: a rotation about the axis (by 120°, the lateral edge of `A` going to that of `B`) with the rise `a`",
         "(a : ℝ) (ha : 0 < a)", screw_stmt, "screw_exists a ha")
half_stmt=(f"∃ g : Space ≃ᵃⁱ[ℝ] Space, isoDet g = 1 ∧ g {Af} = {Df} ∧ g {Bf} = {Cf} ∧\n      g {Cf} = {Bf} ∧ g {Df} = {Af} ∧ g {Gf} = {Gf} ∧\n      g {Hf} = {Hf}")
o.append(f"""theorem halfturn_exists (a : ℝ) (ha : 0 < a) :
    {half_stmt} := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hd : edgeDet {Af} {Bf} {Cf} {Df} ≠ 0 := by rw [edgeDet_ABCD]; positivity
  obtain ⟨g, h0, h1, h2, h4, -⟩ := congr_of_lengths {Af} {Bf} {Cf} {Df} {Df} {Cf} {Bf} {Af}
    {dq("-1/4")}
    {dq("1/4")}
    {dq("0")}
    {dq("0")}
    {dq("-1/4")}
    {dq("1/4")}
  refine ⟨g, ?_, h0, h1, h2, h4, ?_, ?_⟩
  · rw [isoDet_of_corners g _ _ _ _ hd, h0, h1, h2, h4, edgeDet_DCBA, edgeDet_ABCD]; exact div_self (by positivity)
  · rw [iso_affine3 g {Af} {Bf} {Cf} {Df} {Gf} 0 0 (1/2)
      (by ext i; fin_cases i <;> simp <;> ring), h0, h1, h2, h4]
    ext i; fin_cases i <;> simp <;> ring
  · rw [iso_affine3 g {Af} {Bf} {Cf} {Df} {Hf} (1/2) (1/2) 0
      (by ext i; fin_cases i <;> simp <;> ring), h0, h1, h2, h4]
    ext i; fin_cases i <;> simp <;> ring""")
compared("goldberg_halfTurn", "**The half-turn of `ABCD`** (Goldberg 1974, Section 3): for every `a > 0` a direct isometry (`isoDet g = 1`) exchanges `A` with `D` and `B` with `C` and fixes the midpoints `G` of `AD` and `H` of `BC`; it carries the half `ABCG` onto `DCBG` (the two halves of the second family) and `ABDH` onto `DCAH` (the two halves of the third family), which are therefore directly congruent",
         "(a : ℝ) (ha : 0 < a)", half_stmt, "halfturn_exists a ha")
# ---------- Hill's types as congruent sets
HT={1:("first","hill_t1",[Af,Bf,Df,Cf],["√(r ^ 2 + 1)","√(9 - 3 * r ^ 2)","2","2","√(r ^ 2 + 1)","√(r ^ 2 + 1)"],"`A B C D` with Hill's lengths `AB = BD = DC = √(r² + 1)`, `AC = √(9 - 3r²)`, `AD = BC = 2`"),
    2:("second","hill_t2",[Bf,Cf,Gf,Af],["√(r ^ 2 + 1)","√(5 * r ^ 2 + 1) / 2","√(r ^ 2 + 1)","√(5 * r ^ 2 + 1) / 2","2","√(9 - 3 * r ^ 2) / 2"],"`B D J A` with Hill's lengths `BD = BA = √(r² + 1)`, `BJ = DJ = √(5r² + 1)/2`, `DA = 2`, `JA = √(9 - 3r²)/2`"),
    3:("third","hill_t3",[Af,Df,Hf,Bf],["√(9 - 3 * r ^ 2)","√(r ^ 2 + 9) / 2","√(r ^ 2 + 1)","√(r ^ 2 + 9) / 2","2","√(r ^ 2 + 1) / 2"],"`A C K B` with Hill's lengths `AC = √(9 - 3r²)`, `AK = CK = √(r² + 9)/2`, `AB = √(r² + 1)`, `CB = 2`, `KB = √(r² + 1)/2`")}
HB="(a r : ℝ) (ha : 0 < a) (hr : 0 < r) (hrel : 4 * r ^ 2 * a ^ 2 = 3 - r ^ 2) (A B C D : Space)"
for n,(w,lib,cs,ls,desc) in HT.items():
    hy=" ".join(f"(h{x}{y} : dist {x} {y} = {l})" for (x,y),l in zip([('A','B'),('A','C'),('A','D'),('B','C'),('B','D'),('C','D')],ls))
    st=f"CongruentSets (scaleSet (2 * r / √3) (goldbergTetra{n} a)) (convexHull ℝ {{A, B, C, D}})"
    o.append(f"""theorem hill_congr{n} {HB}
    {hy} :
    {st} := by
  obtain ⟨g, -, -, -, -, hg⟩ := similar_of_lengths (2 * r / √3) (by positivity) _ _ _ _ _ _ _ _ _ _
    ({lib} a r ha hr hrel) A B C D hAB hAC hAD hBC hBD hCD
  have e : goldbergTetra{n} a = convexHull ℝ {{{cs[0]}, {cs[1]}, {cs[2]}, {cs[3]}}} := by
    unfold goldbergTetra{n}; congr 1; ext y; simp only [mem_insert_iff, mem_singleton_iff]; tauto
  exact ⟨g, by rw [e]; exact hg⟩""")
    compared(f"hill_{w}_type_congruent", f"**Hill's {w} type is Goldberg's {w} family, as a congruence.** For `r, a > 0` with `4r²a² = 3 - r²`: every tetrahedron of space whose corners (here named `A, B, C, D` in the order of the six lengths `AB, AC, AD, BC, BD, CD`) are Hill's {desc} (his unit) is congruent to the member `a` of the {w} family scaled by `2r/√3`",
             HB+"\n    "+hy, st, f"hill_congr{n} a r ha hr hrel A B C D hAB hAC hAD hBC hBD hCD")
# ---------- special members as congruent sets
MB=[("member_g1_s1",1,"√2/4",["(!₂[0, 0, 0] : Space)","(!₂[1, 0, √2/4] : Space)","(!₂[0, 0, 3*√2/4] : Space)","(!₂[1/2, √3/2, √2/2] : Space)"],["show (2:ℝ) * (√2/4) = √2/2 from by ring","show (3:ℝ) * (√2/4) = 3*√2/4 from by ring"],"tab_sommerville1","sommerville1"),
    ("member_g2_s3",2,"√2/2",["(!₂[0, 0, 0] : Space)","(!₂[0, 0, 3*√2/4] : Space)","(!₂[1/2, √3/2, √2] : Space)","(!₂[1, 0, √2/2] : Space)"],["show (2:ℝ) * (√2/2) = √2 from by ring","show (3:ℝ) * (√2/2) / 2 = 3*√2/4 from by ring"],"tab_sommerville3","sommerville3"),
    ("member_g2_t2",2,"√2/4",["(!₂[1, 0, √2/4] : Space)","(!₂[1/2, √3/2, √2/2] : Space)","(!₂[0, 0, 0] : Space)","(!₂[0, 0, 3*√2/8] : Space)"],["show (2:ℝ) * (√2/4) = √2/2 from by ring","show (3:ℝ) * (√2/4) / 2 = 3*√2/8 from by ring"],"tab_baumgartnerT2","baumgartnerT2"),
    ("member_g3_t2",3,"√2/4",["(!₂[0, 0, 0] : Space)","(!₂[0, 0, 3*√2/4] : Space)","(!₂[1, 0, √2/4] : Space)","(!₂[3/4, √3/4, 3*√2/8] : Space)"],["show (3:ℝ) * (√2/4) / 2 = 3*√2/8 from by ring","show (3:ℝ) * (√2/4) = 3*√2/4 from by ring"],"tab_baumgartnerT2","baumgartnerT2")]
sts=[]
for lib,n,av,cs,rws,tab,sol_ in MB:
    st=f"CongruentSets (scaleSet (2 * √6 / 3) (goldbergTetra{n} ({av}))) {sol_}"
    sts.append(st)
    o.append(f"""theorem {lib}_congr : {st} := by
  have T := {tab}
  unfold TetraRow at T
  obtain ⟨t1, t2, t3, t4, t5, t6, -⟩ := T
  obtain ⟨g, -, -, -, -, hg⟩ := similar_of_lengths (2 * √6 / 3) (by positivity) _ _ _ _ _ _ _ _ _ _
    {lib} _ _ _ _ t1 t2 t3 t4 t5 t6
  have e : goldbergTetra{n} ({av}) = convexHull ℝ {{{cs[0]}, {cs[1]}, {cs[2]}, {cs[3]}}} := by
    unfold goldbergTetra{n}
    rw [{", ".join(rws)}]
    congr 1; ext y; simp only [mem_insert_iff, mem_singleton_iff]; tauto
  refine ⟨g, ?_⟩
  rw [e, hg]; unfold {sol_}; refine congrArg (convexHull ℝ) ?_; ext y; simp only [mem_insert_iff, mem_singleton_iff]; tauto""")
compared("specialMembers_congruent", "**The special members of Goldberg's Table II, as congruences**: scaled by `2√6/3`, the member `a = √2/4` (`α = π/3`) of the first family is congruent to No. 1, the member `a = √2/2` (`α = π/4`) of the second family to No. 3, and the members `a = √2/4` of the second and of the third family to `T₂`",
         "", " ∧\n      ".join(sts), "⟨" + ", ".join(m[0]+"_congr" for m in MB) + "⟩")
# ---------- parameters
par_stmt="(∀ r : ℝ, 0 < r → r ^ 2 < 3 → ∃ a : ℝ, 0 < a ∧ 4 * r ^ 2 * a ^ 2 = 3 - r ^ 2) ∧\n      ∀ a : ℝ, 0 < a → ∃ r : ℝ, 0 < r ∧ r ^ 2 < 3 ∧ 4 * r ^ 2 * a ^ 2 = 3 - r ^ 2"
o.append(f"""theorem hill_params :
    {par_stmt} := by
  refine ⟨fun r hr h3 => ⟨√(3 - r ^ 2) / (2 * r), by have : 0 < 3 - r ^ 2 := by linarith
                                                     positivity, ?_⟩, fun a ha => ?_⟩
  · rw [div_pow, Real.sq_sqrt (by linarith)]; field_simp; ring
  · have hp : (0 : ℝ) < 3 / (1 + 4 * a ^ 2) := by positivity
    have hs : √(3 / (1 + 4 * a ^ 2)) ^ 2 = 3 / (1 + 4 * a ^ 2) := Real.sq_sqrt hp.le
    refine ⟨√(3 / (1 + 4 * a ^ 2)), Real.sqrt_pos.2 hp, ?_, ?_⟩
    · rw [hs, div_lt_iff₀ (by positivity)]; nlinarith [sq_pos_of_pos ha]
    · rw [hs]; field_simp; ring""")
compared("hill_goldberg_parameters", "**Hill's `r` and Goldberg's `a`**: the relation `4r²a² = 3 - r²` matches every `r` with `0 < r² < 3` with some `a > 0`, and every `a > 0` with some such `r`; so Hill's three types (all `0 < r² < 3`) and Goldberg's three families (all `a > 0`) are the same families of shapes",
         "", par_stmt, "hill_params")
o.append("end GoldbergRevisited")
open('TetraSame.lean','w').write("\n\n".join(o)+"\n")
open('same_challenge.lean','w').write("\n\n".join(chal)+"\n"); open('same_solution.lean','w').write("\n\n".join(sol)+"\n")
print(len(chal),'compared', sum(len(c) for c in chal),'bytes')
