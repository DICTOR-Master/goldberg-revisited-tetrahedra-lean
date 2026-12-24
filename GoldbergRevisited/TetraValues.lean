module

public import GoldbergRevisited.TetVolume

@[expose] public section

/-!
# Hill's angles, his footnote formula, Edmonds's Proposition 5.1, Sommerville's solid angles

* `dihedral_swap`, `dihedral_rev`: the dihedral angle at an edge does not depend on the order of the other two
  corners or on the direction of the edge.
* Hill's printed dihedral angles of his three types (1895, Arts. 4, 6, 7) are Goldberg's angles of Table II in
  Hill's parameter `r` (`4r²a² = 3 - r²`): `hill_t1_angles`, `hill_t2_angles`, `hill_t3_angles`.
* `cos_dihedral_gram`: the cosine of a dihedral angle from the six inner products at one corner;
  `hill_dihedral_formula`: Hill's footnote formula (p. 46) for the cosine from the six lengths and two face areas.
* `edmonds_formulas`: Edmonds's Proposition 5.1 (2007) for every tetrahedron with `AB = BC = CD = p`,
  `CA = AD = DB = q`.
* `cornerExcess_of_row`: the spherical excess at the four corners from a row of angles; Sommerville's solid angles
  of No. 1 and No. 2 (1923, p. 56).
-/

namespace GoldbergRevisited

open Set InnerProductGeometry Real

theorem dihedral_swap (p q r s : Space) : dihedral p q r s = dihedral p q s r := angle_comm _ _

theorem edgePerp_neg_sub (u w : Space) (hu : inner ℝ u u ≠ 0) : edgePerp (-u) (w - u) = edgePerp u w := by
  unfold edgePerp
  simp only [inner_neg_left, inner_neg_right, neg_neg, inner_sub_right]
  rw [show (-inner ℝ u w - -inner ℝ u u) / inner ℝ u u = 1 - inner ℝ u w / inner ℝ u u by field_simp; ring]
  module

theorem edgePerp_rev (p q v : Space) : edgePerp (p - q) (v - q) = edgePerp (q - p) (v - p) := by
  by_cases h : q = p
  · subst h; simp [edgePerp]
  · have hu : inner ℝ (q - p) (q - p) ≠ 0 := by
      rw [real_inner_self_eq_norm_sq]; exact pow_ne_zero 2 (norm_ne_zero_iff.2 (sub_ne_zero.2 h))
    rw [show p - q = -(q - p) by abel, show v - q = (v - p) - (q - p) by abel]
    exact edgePerp_neg_sub _ _ hu

theorem dihedral_rev (p q r s : Space) : dihedral q p r s = dihedral p q r s := by
  unfold dihedral; rw [edgePerp_rev p q r, edgePerp_rev p q s]

/-! ## Hill's angles in his parameter `r` -/

section Hill

variable {a r : ℝ}

theorem hill_s (ha : 0 < a) (hr : 0 < r) (hrel : 4 * r ^ 2 * a ^ 2 = 3 - r ^ 2) : √(3 - r ^ 2) = 2 * r * a := by
  rw [← hrel, show 4 * r ^ 2 * a ^ 2 = (2 * r * a) ^ 2 by ring, Real.sqrt_sq (by positivity)]

theorem hill_rc (hr : 0 < r) (hrel : 4 * r ^ 2 * a ^ 2 = 3 - r ^ 2) : r * √(1 + 4 * a ^ 2) = √3 := by
  have h : (3 : ℝ) = r ^ 2 * (1 + 4 * a ^ 2) := by linarith
  rw [h, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr.le]

theorem hill_q (hrel : 4 * r ^ 2 * a ^ 2 = 3 - r ^ 2) : √(1 + r ^ 2) * √(1 + 4 * a ^ 2) = 2 * √(1 + a ^ 2) := by
  rw [← Real.sqrt_mul (by positivity), show (1 + r ^ 2) * (1 + 4 * a ^ 2) = 2 ^ 2 * (1 + a ^ 2) by linarith,
    Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]

theorem hill_al (ha : 0 < a) (hr : 0 < r) (hrel : 4 * r ^ 2 * a ^ 2 = 3 - r ^ 2) :
    Real.arccos (√(3 - r ^ 2) / 2) = Real.arcsin (√(1 + a ^ 2) / √(1 + 4 * a ^ 2)) := by
  have hc := hill_rc hr hrel
  have h1 : 0 < √(1 + 4 * a ^ 2) := by positivity
  have e : √(3 - r ^ 2) / 2 = Real.cos (Real.arcsin (√(1 + a ^ 2) / √(1 + 4 * a ^ 2))) := by
    rw [galpha_cos, hill_s ha hr hrel, Real.sqrt_div (by positivity),
      show (3 : ℝ) * a ^ 2 = (√3 * a) ^ 2 by rw [mul_pow, Real.sq_sqrt (by norm_num)],
      Real.sqrt_sq (by positivity), ← hc]
    field_simp
  rw [e, Real.arccos_cos (galpha_mem a).1 (by linarith [(galpha_mem a).2, Real.pi_pos])]

theorem hill_pi2al (ha : 0 < a) (hr : 0 < r) (hrel : 4 * r ^ 2 * a ^ 2 = 3 - r ^ 2) :
    Real.arccos ((r ^ 2 - 1) / 2) = π - 2 * Real.arcsin (√(1 + a ^ 2) / √(1 + 4 * a ^ 2)) := by
  have hr2 : r ^ 2 = 3 / (1 + 4 * a ^ 2) := by field_simp; linarith
  have e : (r ^ 2 - 1) / 2 = Real.cos (π - 2 * Real.arcsin (√(1 + a ^ 2) / √(1 + 4 * a ^ 2))) := by
    rw [gpi2alpha_cos, hr2]; field_simp; ring
  rw [e, Real.arccos_cos (by linarith [(galpha_mem a).2]) (by linarith [(galpha_mem a).1])]

theorem hill_half_al (hrel : 4 * r ^ 2 * a ^ 2 = 3 - r ^ 2) :
    Real.arccos (√(1 + r ^ 2) / 2) = π / 2 - Real.arcsin (√(1 + a ^ 2) / √(1 + 4 * a ^ 2)) := by
  have h1 : 0 < √(1 + 4 * a ^ 2) := by positivity
  have e : √(1 + r ^ 2) / 2 = Real.cos (π / 2 - Real.arcsin (√(1 + a ^ 2) / √(1 + 4 * a ^ 2))) := by
    rw [ghalf_sub_alpha_cos, eq_div_iff h1.ne']; linear_combination (1 / 2) * hill_q hrel
  rw [e, Real.arccos_cos (by linarith [(galpha_mem a).2]) (by linarith [(galpha_mem a).1, Real.pi_pos])]

theorem hill_be (ha : 0 < a) (hr : 0 < r) (hrel : 4 * r ^ 2 * a ^ 2 = 3 - r ^ 2) :
    √(3 - r ^ 2) / (2 * √(1 + r ^ 2)) = √3 * a / (2 * √(1 + a ^ 2)) := by
  have hq := hill_q hrel
  have hc := hill_rc hr hrel
  rw [hill_s ha hr hrel, div_eq_div_iff (by positivity) (by positivity), ← hq, ← hc]; ring

theorem hill_ga (ha : 0 < a) (hr : 0 < r) (hrel : 4 * r ^ 2 * a ^ 2 = 3 - r ^ 2) :
    √(3 - r ^ 2) / (2 * √3) = a / √(1 + 4 * a ^ 2) := by
  have hc := hill_rc hr hrel
  rw [hill_s ha hr hrel, div_eq_div_iff (by positivity) (by positivity), ← hc]; ring

theorem hill_half_add_be (ha : 0 < a) (hr : 0 < r) (hrel : 4 * r ^ 2 * a ^ 2 = 3 - r ^ 2) :
    Real.arccos (-(√(3 - r ^ 2) / (2 * √(1 + r ^ 2)))) = π / 2 + Real.arcsin (√3 * a / (2 * √(1 + a ^ 2))) := by
  have m := arcsin_mem (x := √3 * a / (2 * √(1 + a ^ 2))) (by positivity)
  have e : -(√(3 - r ^ 2) / (2 * √(1 + r ^ 2))) = Real.cos (π / 2 + Real.arcsin (√3 * a / (2 * √(1 + a ^ 2)))) := by
    rw [cos_half_add_arcsin (by positivity) (gbeta_le a), hill_be ha hr hrel]
  rw [e, Real.arccos_cos (by linarith [m.1, Real.pi_pos]) (by linarith [m.2])]

theorem hill_half_sub_be (ha : 0 < a) (hr : 0 < r) (hrel : 4 * r ^ 2 * a ^ 2 = 3 - r ^ 2) :
    Real.arccos (√(3 - r ^ 2) / (2 * √(1 + r ^ 2))) = π / 2 - Real.arcsin (√3 * a / (2 * √(1 + a ^ 2))) := by
  have m := arcsin_mem (x := √3 * a / (2 * √(1 + a ^ 2))) (by positivity)
  have e : √(3 - r ^ 2) / (2 * √(1 + r ^ 2)) = Real.cos (π / 2 - Real.arcsin (√3 * a / (2 * √(1 + a ^ 2)))) := by
    rw [cos_half_sub_arcsin (by positivity) (gbeta_le a), hill_be ha hr hrel]
  rw [e, Real.arccos_cos (by linarith [m.2]) (by linarith [m.1, Real.pi_pos])]

theorem hill_half_add_ga (ha : 0 < a) (hr : 0 < r) (hrel : 4 * r ^ 2 * a ^ 2 = 3 - r ^ 2) :
    Real.arccos (-(√(3 - r ^ 2) / (2 * √3))) = π / 2 + Real.arcsin (a / √(1 + 4 * a ^ 2)) := by
  have m := arcsin_mem (x := a / √(1 + 4 * a ^ 2)) (by positivity)
  have e : -(√(3 - r ^ 2) / (2 * √3)) = Real.cos (π / 2 + Real.arcsin (a / √(1 + 4 * a ^ 2))) := by
    rw [cos_half_add_arcsin (by positivity) (ggamma_le a), hill_ga ha hr hrel]
  rw [e, Real.arccos_cos (by linarith [m.1, Real.pi_pos]) (by linarith [m.2])]

theorem hill_half_sub_ga (ha : 0 < a) (hr : 0 < r) (hrel : 4 * r ^ 2 * a ^ 2 = 3 - r ^ 2) :
    Real.arccos (√(3 - r ^ 2) / (2 * √3)) = π / 2 - Real.arcsin (a / √(1 + 4 * a ^ 2)) := by
  have m := arcsin_mem (x := a / √(1 + 4 * a ^ 2)) (by positivity)
  have e : √(3 - r ^ 2) / (2 * √3) = Real.cos (π / 2 - Real.arcsin (a / √(1 + 4 * a ^ 2))) := by
    rw [cos_half_sub_arcsin (by positivity) (ggamma_le a), hill_ga ha hr hrel]
  rw [e, Real.arccos_cos (by linarith [m.2]) (by linarith [m.1, Real.pi_pos])]

/-- **Hill's first type, the six dihedral angles as printed** (Art. 4; Hill's `A, B, C, D` are Goldberg's
`A, B, D, C`) -/
theorem hill_t1_angles (a r : ℝ) (ha : 0 < a) (hr : 0 < r) (hrel : 4 * r ^ 2 * a ^ 2 = 3 - r ^ 2) :
    DihedralRow (!₂[0, 0, 0] : Space) (!₂[1, 0, a] : Space) (!₂[0, 0, 3*a] : Space) (!₂[1/2, √3/2, 2*a] : Space)
      (Real.arccos (√(3 - r ^ 2) / 2)) (π / 3) (π / 2) (π / 2) (Real.arccos ((r ^ 2 - 1) / 2)) (Real.arccos (√(3 - r ^ 2) / 2)) :=
  ⟨(dihedral_swap _ _ _ _).trans ((tab_g1_A01 a ha).trans (hill_al ha hr hrel).symm), tab_g1_A03 a ha,
    tab_g1_A02 a ha, tab_g1_A13 a ha, (tab_g1_A12 a ha).trans (hill_pi2al ha hr hrel).symm,
    (dihedral_rev _ _ _ _).trans ((tab_g1_A23 a ha).trans (hill_al ha hr hrel).symm)⟩

/-- **Hill's second type `BDJA`, the six dihedral angles as printed** (Art. 6; Goldberg's `B, C, G, A`) -/
theorem hill_t2_angles (a r : ℝ) (ha : 0 < a) (hr : 0 < r) (hrel : 4 * r ^ 2 * a ^ 2 = 3 - r ^ 2) :
    DihedralRow (!₂[1, 0, a] : Space) (!₂[1/2, √3/2, 2*a] : Space) (!₂[0, 0, 3*a/2] : Space) (!₂[0, 0, 0] : Space)
      (Real.arccos (√(1 + r ^ 2) / 2)) (Real.arccos (-(√(3 - r ^ 2) / (2 * √(1 + r ^ 2))))) (Real.arccos (√(3 - r ^ 2) / 2)) (Real.arccos (√(3 - r ^ 2) / (2 * √(1 + r ^ 2)))) (π / 2) (π / 3) :=
  ⟨(dihedral_swap _ _ _ _).trans ((tab_g2_A12 a ha).trans (hill_half_al hrel).symm),
    (dihedral_swap _ _ _ _).trans ((tab_g2_A13 a ha).trans (hill_half_add_be ha hr hrel).symm),
    (dihedral_rev _ _ _ _).trans ((tab_g2_A01 a ha).trans (hill_al ha hr hrel).symm),
    (dihedral_swap _ _ _ _).trans ((tab_g2_A23 a ha).trans (hill_half_sub_be ha hr hrel).symm),
    (dihedral_rev _ _ _ _).trans (tab_g2_A02 a ha), (dihedral_rev _ _ _ _).trans (tab_g2_A03 a ha)⟩

/-- **Hill's third type `ACKB`, the six dihedral angles as printed** (Art. 7; Goldberg's `A, D, H, B`) -/
theorem hill_t3_angles (a r : ℝ) (ha : 0 < a) (hr : 0 < r) (hrel : 4 * r ^ 2 * a ^ 2 = 3 - r ^ 2) :
    DihedralRow (!₂[0, 0, 0] : Space) (!₂[0, 0, 3*a] : Space) (!₂[3/4, √3/4, 3*a/2] : Space) (!₂[1, 0, a] : Space)
      (π / 6) (Real.arccos (-(√(3 - r ^ 2) / (2 * √3)))) (Real.arccos (√(3 - r ^ 2) / 2)) (Real.arccos (√(3 - r ^ 2) / (2 * √3))) (π / 2) (Real.arccos ((r ^ 2 - 1) / 2)) :=
  ⟨(dihedral_swap _ _ _ _).trans (tab_g3_A02 a ha),
    (dihedral_swap _ _ _ _).trans ((tab_g3_A03 a ha).trans (hill_half_add_ga ha hr hrel).symm),
    (tab_g3_A01 a ha).trans (hill_al ha hr hrel).symm,
    (tab_g3_A23 a ha).trans (hill_half_sub_ga ha hr hrel).symm,
    (dihedral_rev _ _ _ _).trans (tab_g3_A12 a ha),
    (dihedral_rev _ _ _ _).trans ((tab_g3_A13 a ha).trans (hill_pi2al ha hr hrel).symm)⟩

/-- **Hill's `cos CAD = √(3 - r²)/√3`** (p. 46): the face angle at `A` between Hill's `AC` and `AD` (Goldberg's
`AD` and `AC`) -/
theorem hill_cosCAD' (a r : ℝ) (ha : 0 < a) (hr : 0 < r) (hrel : 4 * r ^ 2 * a ^ 2 = 3 - r ^ 2) :
    Real.cos (angle ((!₂[0, 0, 3*a] : Space) - !₂[0, 0, 0]) ((!₂[1/2, √3/2, 2*a] : Space) - !₂[0, 0, 0])) =
      √(3 - r ^ 2) / √3 := by
  have h3 : (0 : ℝ) < √3 := by positivity
  refine cos_angle_of (d := 6 * a ^ 2) (X := 9 * a ^ 2) (Y := 1 + 4 * a ^ 2) (T := 4 * r ^ 2 * a ^ 2 / 3) ?_ ?_ ?_
    (by positivity) (by positivity) ?_ ?_ (by positivity)
  · rw [inner3]; simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.isValue]; ring
  · rw [inner3]; simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.isValue]; ring
  · rw [inner3]; simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.isValue]; linear_combination (1 / 4) * tsq3
  · rw [hill_s ha hr hrel, div_pow, tsq3]; ring
  · linear_combination (-12 * a ^ 4) * hrel

end Hill

/-! ## The cosine of a dihedral angle from the inner products, and from the lengths -/

theorem cos_dihedral_gram {p q r s : Space} {uu vv ww uv uw vw : ℝ}
    (huu : inner ℝ (q - p) (q - p) = uu) (hvv : inner ℝ (r - p) (r - p) = vv)
    (hww : inner ℝ (s - p) (s - p) = ww) (huv : inner ℝ (q - p) (r - p) = uv)
    (huw : inner ℝ (q - p) (s - p) = uw) (hvw : inner ℝ (r - p) (s - p) = vw)
    (hG1 : 0 < uu * vv - uv ^ 2) (hG2 : 0 < uu * ww - uw ^ 2) :
    Real.cos (dihedral p q r s) = (vw * uu - uv * uw) / (√(uu * vv - uv ^ 2) * √(uu * ww - uw ^ 2)) := by
  have hu0 : 0 < uu := by
    have h0 : 0 ≤ uu := by rw [← huu]; exact real_inner_self_nonneg
    rcases h0.lt_or_eq with h | h
    · exact h
    · rw [← h] at hG1; nlinarith [sq_nonneg uv]
  have s1 : 0 < √(uu * vv - uv ^ 2) := Real.sqrt_pos.2 hG1
  have s2 : 0 < √(uu * ww - uw ^ 2) := Real.sqrt_pos.2 hG2
  refine cos_dihedral_of huu hvv hww huv huw hvw hu0 (d := (vw * uu - uv * uw) / uu)
    (X := (uu * vv - uv ^ 2) / uu) (Y := (uu * ww - uw ^ 2) / uu)
    (T := (vw * uu - uv * uw) ^ 2 / ((uu * vv - uv ^ 2) * (uu * ww - uw ^ 2))) (by field_simp) (by field_simp)
    (by field_simp) (div_pos hG1 hu0) (div_pos hG2 hu0) ?_ ?_ ?_
  · rw [div_pow, mul_pow, Real.sq_sqrt hG1.le, Real.sq_sqrt hG2.le]
  · field_simp
  · rw [show (vw * uu - uv * uw) / uu * ((vw * uu - uv * uw) / (√(uu * vv - uv ^ 2) * √(uu * ww - uw ^ 2))) =
      (vw * uu - uv * uw) ^ 2 / (uu * (√(uu * vv - uv ^ 2) * √(uu * ww - uw ^ 2))) by field_simp]
    positivity

theorem inner_of_dist (p x y : Space) :
    inner ℝ (x - p) (y - p) = (dist p x ^ 2 + dist p y ^ 2 - dist x y ^ 2) / 2 := by
  have h := norm_sub_sq_real (x - p) (y - p)
  rw [show x - p - (y - p) = x - y by abel] at h
  rw [dist_comm p x, dist_comm p y, dist_eq_norm, dist_eq_norm, dist_eq_norm]
  linarith

/-- **Hill's footnote formula** (1895, p. 46) -/
theorem hill_dihedral_formula' (A B C D : Space) (h1 : 0 < triArea B C A) (h2 : 0 < triArea B C D) :
    Real.cos (dihedral B C A D) =
      ((dist A C ^ 2 - dist A B ^ 2) * (dist B D ^ 2 - dist D C ^ 2) +
        dist B C ^ 2 * (dist A C ^ 2 + dist A B ^ 2 + dist B D ^ 2 + dist D C ^ 2 - dist B C ^ 2 - 2 * dist A D ^ 2)) /
        (16 * triArea B C A * triArea B C D) := by
  have pos : ∀ x : ℝ, 0 < √x / 2 → 0 < x := by
    intro x hx
    by_contra hn
    rw [Real.sqrt_eq_zero_of_nonpos (not_lt.1 hn)] at hx
    simp at hx
  have G1 := pos _ h1
  have G2 := pos _ h2
  rw [cos_dihedral_gram rfl rfl rfl rfl rfl rfl G1 G2]
  unfold triArea
  have s1 : 0 < √(inner ℝ (C - B) (C - B) * inner ℝ (A - B) (A - B) - inner ℝ (C - B) (A - B) ^ 2) :=
    Real.sqrt_pos.2 G1
  have s2 : 0 < √(inner ℝ (C - B) (C - B) * inner ℝ (D - B) (D - B) - inner ℝ (C - B) (D - B) ^ 2) :=
    Real.sqrt_pos.2 G2
  rw [div_eq_div_iff (by positivity) (by positivity)]
  rw [dist_comm A C, dist_comm A B, dist_comm D C]
  have e1 := inner_of_dist B C C
  have e2 := inner_of_dist B A A
  have e3 := inner_of_dist B D D
  have e4 := inner_of_dist B C A
  have e5 := inner_of_dist B C D
  have e6 := inner_of_dist B A D
  simp only [dist_self] at e1 e2 e3
  have d1 : dist B C ^ 2 = inner ℝ (C - B) (C - B) := by linarith
  have d2 : dist B A ^ 2 = inner ℝ (A - B) (A - B) := by linarith
  have d3 : dist B D ^ 2 = inner ℝ (D - B) (D - B) := by linarith
  have d4 : dist C A ^ 2 = inner ℝ (C - B) (C - B) + inner ℝ (A - B) (A - B) - 2 * inner ℝ (C - B) (A - B) := by
    linarith
  have d5 : dist C D ^ 2 = inner ℝ (C - B) (C - B) + inner ℝ (D - B) (D - B) - 2 * inner ℝ (C - B) (D - B) := by
    linarith
  have d6 : dist A D ^ 2 = inner ℝ (A - B) (A - B) + inner ℝ (D - B) (D - B) - 2 * inner ℝ (A - B) (D - B) := by
    linarith
  rw [d1, d2, d3, d4, d5, d6]
  ring

/-! ## Edmonds's Proposition 5.1 -/

theorem edm_CA {A B C D : Space} {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (h1 : q < 2 * p) (h2 : p < 2 * q)
    (hAB : dist A B = p) (hBC : dist B C = p) (hCD : dist C D = p) (hCA : dist C A = q) (hAD : dist A D = q)
    (hDB : dist D B = q) :
    Real.cos (dihedral C A B D) =
      q * (3 * p ^ 2 - 2 * q ^ 2) / (p * √((4 * p ^ 2 - q ^ 2) * (4 * q ^ 2 - p ^ 2))) := by
  have k1 : 0 < 4 * p ^ 2 - q ^ 2 := by nlinarith
  have k2 : 0 < 4 * q ^ 2 - p ^ 2 := by nlinarith
  have hrt : 0 < √((4 * p ^ 2 - q ^ 2) * (4 * q ^ 2 - p ^ 2)) := Real.sqrt_pos.2 (mul_pos k1 k2)
  have G1 : 0 < q ^ 2 * p ^ 2 - (q ^ 2 / 2) ^ 2 := by nlinarith [mul_pos (pow_pos hq 2) k1]
  have G2 : 0 < q ^ 2 * p ^ 2 - (p ^ 2 / 2) ^ 2 := by nlinarith [mul_pos (pow_pos hp 2) k2]
  rw [cos_dihedral_gram (uu := q ^ 2) (vv := p ^ 2) (ww := p ^ 2) (uv := q ^ 2 / 2) (uw := p ^ 2 / 2)
    (vw := (2 * p ^ 2 - q ^ 2) / 2)
    (by rw [inner_of_dist, hCA, dist_self]; ring) (by rw [inner_of_dist, dist_comm C B, hBC, dist_self]; ring)
    (by rw [inner_of_dist, hCD, dist_self]; ring) (by rw [inner_of_dist, hCA, dist_comm C B, hBC, hAB]; ring)
    (by rw [inner_of_dist, hCA, hCD, hAD]; ring)
    (by rw [inner_of_dist, dist_comm C B, hBC, hCD, dist_comm B D, hDB]; ring) G1 G2]
  rw [← Real.sqrt_mul G1.le,
    show (q ^ 2 * p ^ 2 - (q ^ 2 / 2) ^ 2) * (q ^ 2 * p ^ 2 - (p ^ 2 / 2) ^ 2) =
      (p * q / 4) ^ 2 * ((4 * p ^ 2 - q ^ 2) * (4 * q ^ 2 - p ^ 2)) by ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  field_simp
  ring

theorem edm_AB {A B C D : Space} {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (h1 : q < 2 * p) (h2 : p < 2 * q)
    (hAB : dist A B = p) (hBC : dist B C = p) (hCD : dist C D = p) (hCA : dist C A = q) (hAD : dist A D = q)
    (hDB : dist D B = q) :
    Real.cos (dihedral A B C D) =
      p * (3 * q ^ 2 - 2 * p ^ 2) / (q * √((4 * p ^ 2 - q ^ 2) * (4 * q ^ 2 - p ^ 2))) := by
  have k1 : 0 < 4 * p ^ 2 - q ^ 2 := by nlinarith
  have k2 : 0 < 4 * q ^ 2 - p ^ 2 := by nlinarith
  have hrt : 0 < √((4 * p ^ 2 - q ^ 2) * (4 * q ^ 2 - p ^ 2)) := Real.sqrt_pos.2 (mul_pos k1 k2)
  have G1 : 0 < p ^ 2 * q ^ 2 - (q ^ 2 / 2) ^ 2 := by nlinarith [mul_pos (pow_pos hq 2) k1]
  have G2 : 0 < p ^ 2 * q ^ 2 - (p ^ 2 / 2) ^ 2 := by nlinarith [mul_pos (pow_pos hp 2) k2]
  rw [cos_dihedral_gram (uu := p ^ 2) (vv := q ^ 2) (ww := q ^ 2) (uv := q ^ 2 / 2) (uw := p ^ 2 / 2)
    (vw := (2 * q ^ 2 - p ^ 2) / 2)
    (by rw [inner_of_dist, hAB, dist_self]; ring) (by rw [inner_of_dist, dist_comm A C, hCA, dist_self]; ring)
    (by rw [inner_of_dist, hAD, dist_self]; ring) (by rw [inner_of_dist, hAB, dist_comm A C, hCA, hBC]; ring)
    (by rw [inner_of_dist, hAB, hAD, dist_comm B D, hDB]; ring)
    (by rw [inner_of_dist, dist_comm A C, hCA, hAD, hCD]; ring) G1 G2]
  rw [← Real.sqrt_mul G1.le,
    show (p ^ 2 * q ^ 2 - (q ^ 2 / 2) ^ 2) * (p ^ 2 * q ^ 2 - (p ^ 2 / 2) ^ 2) =
      (p * q / 4) ^ 2 * ((4 * p ^ 2 - q ^ 2) * (4 * q ^ 2 - p ^ 2)) by ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  field_simp
  ring

theorem edm_BC {A B C D : Space} {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (h1 : q < 2 * p)
    (hAB : dist A B = p) (hBC : dist B C = p) (hCD : dist C D = p) (hCA : dist C A = q) (hAD : dist A D = q)
    (hDB : dist D B = q) :
    Real.cos (dihedral B C A D) = ((p ^ 2 - q ^ 2) ^ 2 + p ^ 4) / (q ^ 2 * (4 * p ^ 2 - q ^ 2)) := by
  have k1 : 0 < 4 * p ^ 2 - q ^ 2 := by nlinarith
  have G1 : 0 < p ^ 2 * p ^ 2 - ((2 * p ^ 2 - q ^ 2) / 2) ^ 2 := by nlinarith [mul_pos (pow_pos hq 2) k1]
  have G2 : 0 < p ^ 2 * q ^ 2 - (q ^ 2 / 2) ^ 2 := by nlinarith [mul_pos (pow_pos hq 2) k1]
  rw [cos_dihedral_gram (uu := p ^ 2) (vv := p ^ 2) (ww := q ^ 2) (uv := (2 * p ^ 2 - q ^ 2) / 2) (uw := q ^ 2 / 2)
    (vw := p ^ 2 / 2)
    (by rw [inner_of_dist, hBC, dist_self]; ring) (by rw [inner_of_dist, dist_comm B A, hAB, dist_self]; ring)
    (by rw [inner_of_dist, dist_comm B D, hDB, dist_self]; ring)
    (by rw [inner_of_dist, hBC, dist_comm B A, hAB, hCA]; ring)
    (by rw [inner_of_dist, hBC, dist_comm B D, hDB, hCD]; ring)
    (by rw [inner_of_dist, dist_comm B A, hAB, dist_comm B D, hDB, hAD]; ring) G1 G2]
  rw [show p ^ 2 * p ^ 2 - ((2 * p ^ 2 - q ^ 2) / 2) ^ 2 = p ^ 2 * q ^ 2 - (q ^ 2 / 2) ^ 2 by ring,
    Real.mul_self_sqrt G2.le]
  field_simp
  ring

/-- **Edmonds's Proposition 5.1** (2007, p. 291) -/
theorem edmonds_formulas (A B C D : Space) (p q : ℝ) (hp : 0 < p) (hq : 0 < q) (h1 : q < 2 * p) (h2 : p < 2 * q)
    (hAB : dist A B = p) (hBC : dist B C = p) (hCD : dist C D = p) (hCA : dist C A = q) (hAD : dist A D = q)
    (hDB : dist D B = q) :
    Real.cos (dihedral C A B D) = q * (3 * p ^ 2 - 2 * q ^ 2) / (p * √((4 * p ^ 2 - q ^ 2) * (4 * q ^ 2 - p ^ 2))) ∧
      Real.cos (dihedral B D C A) = q * (3 * p ^ 2 - 2 * q ^ 2) / (p * √((4 * p ^ 2 - q ^ 2) * (4 * q ^ 2 - p ^ 2))) ∧
      Real.cos (dihedral A B C D) = p * (3 * q ^ 2 - 2 * p ^ 2) / (q * √((4 * p ^ 2 - q ^ 2) * (4 * q ^ 2 - p ^ 2))) ∧
      Real.cos (dihedral D C B A) = p * (3 * q ^ 2 - 2 * p ^ 2) / (q * √((4 * p ^ 2 - q ^ 2) * (4 * q ^ 2 - p ^ 2))) ∧
      Real.cos (dihedral B C A D) = ((p ^ 2 - q ^ 2) ^ 2 + p ^ 4) / (q ^ 2 * (4 * p ^ 2 - q ^ 2)) ∧
      Real.cos (dihedral A D B C) = ((p ^ 2 - q ^ 2) ^ 2 + q ^ 4) / (p ^ 2 * (4 * q ^ 2 - p ^ 2)) := by
  have hDC : dist D C = p := by rw [dist_comm]; exact hCD
  have hCB : dist C B = p := by rw [dist_comm]; exact hBC
  have hBA : dist B A = p := by rw [dist_comm]; exact hAB
  have hBD : dist B D = q := by rw [dist_comm]; exact hDB
  have hDA : dist D A = q := by rw [dist_comm]; exact hAD
  have hAC : dist A C = q := by rw [dist_comm]; exact hCA
  refine ⟨edm_CA hp hq h1 h2 hAB hBC hCD hCA hAD hDB, edm_CA hp hq h1 h2 hDC hCB hBA hBD hDA hAC,
    edm_AB hp hq h1 h2 hAB hBC hCD hCA hAD hDB, edm_AB hp hq h1 h2 hDC hCB hBA hBD hDA hAC,
    edm_BC hp hq h1 hAB hBC hCD hCA hAD hDB, ?_⟩
  have h := edm_BC (A := C) (B := A) (C := D) (D := B) (p := q) (q := p) hq hp h2 hCA hAD hDB hDC hCB hBA
  rw [dihedral_swap A D B C, h]; congr 1; ring

/-! ## Solid angles as spherical excess -/

theorem cornerExcess_of_row {A B C D : Space} {l1 l2 l3 l4 l5 l6 t1 t2 t3 t4 t5 t6 : ℝ}
    (h : TetraRow A B C D l1 l2 l3 l4 l5 l6 t1 t2 t3 t4 t5 t6) :
    cornerExcess A B C D = t1 + t2 + t3 - π ∧ cornerExcess B A C D = t1 + t4 + t5 - π ∧
      cornerExcess C A B D = t2 + t4 + t6 - π ∧ cornerExcess D A B C = t3 + t5 + t6 - π := by
  obtain ⟨-, -, -, -, -, -, a1, a2, a3, a4, a5, a6⟩ := h
  refine ⟨?_, ?_, ?_, ?_⟩ <;> unfold cornerExcess
  · rw [a1, a2, a3]
  · rw [dihedral_rev A B, a1, a4, a5]
  · rw [dihedral_rev A C, dihedral_rev B C, a2, a4, a6]
  · rw [dihedral_rev A D, dihedral_rev B D, dihedral_rev C D, a3, a5, a6]

/-- Sommerville's solid angles of No. 1 (1923, p. 56): `1/24` of the whole at each corner -/
theorem so1_excess :
    cornerExcess (!₂[0, 0, 0] : Space) (!₂[1, 1, 1] : Space) (!₂[1, -1, 1] : Space) (!₂[0, 0, 2] : Space) = 4 * π / 24 ∧
      cornerExcess (!₂[1, 1, 1] : Space) (!₂[0, 0, 0] : Space) (!₂[1, -1, 1] : Space) (!₂[0, 0, 2] : Space) = 4 * π / 24 ∧
      cornerExcess (!₂[1, -1, 1] : Space) (!₂[0, 0, 0] : Space) (!₂[1, 1, 1] : Space) (!₂[0, 0, 2] : Space) = 4 * π / 24 ∧
      cornerExcess (!₂[0, 0, 2] : Space) (!₂[0, 0, 0] : Space) (!₂[1, 1, 1] : Space) (!₂[1, -1, 1] : Space) = 4 * π / 24 := by
  obtain ⟨h1, h2, h3, h4⟩ := cornerExcess_of_row tab_sommerville1
  exact ⟨by rw [h1]; ring, by rw [h2]; ring, by rw [h3]; ring, by rw [h4]; ring⟩

/-- Sommerville's solid angles of No. 2 (1923, p. 56): `1/48, 1/24, 1/8, 1/48` of the whole -/
theorem so2_excess :
    cornerExcess (!₂[1, 1, 1] : Space) (!₂[0, 0, 0] : Space) (!₂[0, 0, 1] : Space) (!₂[1, -1, 1] : Space) = 4 * π / 48 ∧
      cornerExcess (!₂[0, 0, 0] : Space) (!₂[1, 1, 1] : Space) (!₂[0, 0, 1] : Space) (!₂[1, -1, 1] : Space) = 4 * π / 24 ∧
      cornerExcess (!₂[0, 0, 1] : Space) (!₂[1, 1, 1] : Space) (!₂[0, 0, 0] : Space) (!₂[1, -1, 1] : Space) = 4 * π / 8 ∧
      cornerExcess (!₂[1, -1, 1] : Space) (!₂[1, 1, 1] : Space) (!₂[0, 0, 0] : Space) (!₂[0, 0, 1] : Space) = 4 * π / 48 := by
  obtain ⟨h1, h2, h3, h4⟩ := cornerExcess_of_row tab_sommerville2
  exact ⟨by rw [h1]; ring, by rw [h2]; ring, by rw [h3]; ring, by rw [h4]; ring⟩

/-- the three face angles of No. 2 at `C` are right angles (Goldberg 1974, Table I) -/
theorem so2_right :
    InnerProductGeometry.angle ((!₂[1, 1, 1] : Space) - (!₂[0, 0, 1] : Space)) ((!₂[0, 0, 0] : Space) - (!₂[0, 0, 1] : Space)) = π / 2 ∧
      InnerProductGeometry.angle ((!₂[1, 1, 1] : Space) - (!₂[0, 0, 1] : Space)) ((!₂[1, -1, 1] : Space) - (!₂[0, 0, 1] : Space)) = π / 2 ∧
      InnerProductGeometry.angle ((!₂[0, 0, 0] : Space) - (!₂[0, 0, 1] : Space)) ((!₂[1, -1, 1] : Space) - (!₂[0, 0, 1] : Space)) = π / 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [← inner_eq_zero_iff_angle_eq_pi_div_two, inner3] <;>
    simp only [PiLp.sub_apply, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.isValue] <;> norm_num

/-- the relations of Sommerville's prism case (1923, pp. 54–55) -/
theorem so_prism (p q : ℝ) :
    3 * ((p ^ 2 + 4 * q ^ 2) - (p ^ 2 + q ^ 2)) = (3 * q) ^ 2 ∧ (2 * √2 * q) ^ 2 + q ^ 2 = (3 * q) ^ 2 ∧
      3 * (2 : ℝ) ^ 2 = 4 * √3 ^ 2 :=
  ⟨by ring, by rw [mul_pow, mul_pow, tsq2]; ring, by rw [tsq3]; norm_num⟩

end GoldbergRevisited
