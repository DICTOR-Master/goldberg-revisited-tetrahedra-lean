module

public import GoldbergRevisited.TruncPrism

@[expose] public section

/-!
# Dihedral angles of Sommerville's No. 4 and Baumgartner's `T₂`: two of Goldberg's printed values corrected

The dihedral angle at an edge (`dihedral`, `Statement.lean`) is the angle between the components of the other two
edge vectors perpendicular to the edge. For each edge we compute these components exactly (rational vectors), their
inner products, and the cosine of the angle; the angle then follows from the injectivity of the cosine on `[0, π]`.

* **Sommerville's No. 4** `Z P R S` (`Z = (1/2, 0, 1)` the centre of No. 1): the angles are `π - arccos (2/3)` at
  `ZP`, `π/2 + arccos (2/3) / 2` at `ZR` and `ZS`, `π/6` at `PR` and `PS`, `π/4` at `RS` (Sommerville 1923: `180° -
  cos⁻¹ ⅔`, `90° + ½ cos⁻¹ ⅔`). Their sum is `31π/12` (465°); Goldberg's Table I prints 420°.
* **Baumgartner's `T₂`** `P R N Q`: the angles are `π/6` at `PR`, `arccos (√3/6)` at `PN`, `π/2` at `PQ`,
  `π - arccos (√3/6)` at `RN`, `π/3` at `RQ` and `NQ`; the sum is `7π/3` (420°). In Goldberg's lettering of Table I
  (`A = R`, `B = P`, `C = Q`, `D = N`) the edge `AD = RN` carries the obtuse angle and `BD = PN` the acute one;
  the table prints `AD = 90° - φ`, `BD = 90° + φ`: exchanged for `φ > 0` (the cell that defines `φ` is cut off in the copy read).
-/

namespace GoldbergRevisited

open Set InnerProductGeometry Real

/-- the cosine of an angle from the inner products: `d = ⟪x, y⟫`, `X = ⟪x, x⟫`, `Y = ⟪y, y⟫`, and a number `t`
with `t² = T`, `d² = T X Y` and `d t ≥ 0` -/
theorem cos_angle_of {x y : Space} {d X Y t T : ℝ} (hd : inner ℝ x y = d) (hX : inner ℝ x x = X)
    (hY : inner ℝ y y = Y) (hX0 : 0 < X) (hY0 : 0 < Y) (ht : t ^ 2 = T) (hdT : d ^ 2 = T * (X * Y))
    (hs : 0 ≤ d * t) : Real.cos (angle x y) = t := by
  rw [cos_angle, hd]
  have nx : ‖x‖ = √X := by rw [← hX, real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
  have ny : ‖y‖ = √Y := by rw [← hY, real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
  have hXY : 0 < X * Y := mul_pos hX0 hY0
  rw [nx, ny, ← Real.sqrt_mul hX0.le]
  have hs0 : 0 < √(X * Y) := Real.sqrt_pos.2 hXY
  have hss : √(X * Y) ^ 2 = X * Y := Real.sq_sqrt hXY.le
  rw [div_eq_iff hs0.ne']
  have h1 : (d - t * √(X * Y)) * (d + t * √(X * Y)) = 0 := by
    have : d ^ 2 = t ^ 2 * √(X * Y) ^ 2 := by rw [hss, ht, hdT]
    linear_combination this
  rcases mul_eq_zero.1 h1 with h | h
  · linarith
  · have h2 : t ^ 2 * √(X * Y) = 0 := by nlinarith [sq_nonneg t]
    rcases mul_eq_zero.1 h2 with h3 | h3
    · have : t = 0 := pow_eq_zero_iff (two_ne_zero) |>.1 h3
      subst this; linarith
    · linarith

/-- an angle is determined by its cosine -/
theorem angle_eq_of_cos {x y : Space} {θ : ℝ} (h : Real.cos (angle x y) = Real.cos θ) (h0 : 0 ≤ θ)
    (hπ : θ ≤ π) : angle x y = θ :=
  Real.injOn_cos ⟨angle_nonneg x y, angle_le_pi x y⟩ ⟨h0, hπ⟩ h

theorem edgePerp_coord (u v : Space) (i : Fin 3) :
    edgePerp u v i = v i - (u 0 * v 0 + u 1 * v 1 + u 2 * v 2) / (u 0 * u 0 + u 1 * u 1 + u 2 * u 2) * u i := by
  rw [edgePerp, inner3, inner3]
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]

theorem eq_of_sq_eq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ^ 2 = b ^ 2) : a = b := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (a + b)]

/-! ## Sommerville's No. 4 -/

section No4

noncomputable def Z4 : Space := !₂[1 / 2, 0, 1]
noncomputable def P4 : Space := !₂[0, 0, 0]
noncomputable def R4 : Space := !₂[1, 1, 1]
noncomputable def S4 : Space := !₂[1, -1, 1]

/-- `sin (arccos (2/3) / 2) = √6/6` -/
theorem sin_half_arccos : Real.sin (Real.arccos (2 / 3) / 2) = √6 / 6 := by
  have h0 := Real.arccos_nonneg (2 / 3)
  have h1 := Real.arccos_le_pi (2 / 3)
  have hs : 0 ≤ Real.sin (Real.arccos (2 / 3) / 2) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  refine eq_of_sq_eq hs (by positivity) ?_
  have e := Real.cos_two_mul (Real.arccos (2 / 3) / 2)
  rw [show 2 * (Real.arccos (2 / 3) / 2) = Real.arccos (2 / 3) by ring,
    Real.cos_arccos (by norm_num) (by norm_num)] at e
  have e2 := Real.sin_sq_add_cos_sq (Real.arccos (2 / 3) / 2)
  rw [div_pow, Real.sq_sqrt (by norm_num)]
  linarith

theorem no4_ZP : dihedral Z4 P4 R4 S4 = π - Real.arccos (2 / 3) := by
  have e1 : edgePerp (P4 - Z4) (R4 - Z4) = !₂[2 / 5, 1, -1 / 5] := by
    ext i; fin_cases i <;> simp [edgePerp_coord, Z4, P4, R4] <;> norm_num
  have e2 : edgePerp (P4 - Z4) (S4 - Z4) = !₂[2 / 5, -1, -1 / 5] := by
    ext i; fin_cases i <;> simp [edgePerp_coord, Z4, P4, S4] <;> norm_num
  have h0 := Real.arccos_nonneg (2 / 3)
  have h1 := Real.arccos_le_pi (2 / 3)
  unfold dihedral; rw [e1, e2]
  refine angle_eq_of_cos ?_ (by linarith) (by linarith)
  rw [Real.cos_pi_sub, Real.cos_arccos (by norm_num) (by norm_num)]
  exact cos_angle_of (d := -4 / 5) (X := 6 / 5) (Y := 6 / 5) (T := 4 / 9) (by rw [inner3]; norm_num)
    (by rw [inner3]; norm_num) (by rw [inner3]; norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)

theorem no4_ZR_cos : Real.cos (π / 2 + Real.arccos (2 / 3) / 2) = -(√6 / 6) := by
  rw [add_comm, Real.cos_add_pi_div_two, sin_half_arccos]

theorem no4_ZR : dihedral Z4 R4 P4 S4 = π / 2 + Real.arccos (2 / 3) / 2 := by
  have e1 : edgePerp (R4 - Z4) (P4 - Z4) = !₂[-2 / 5, 1 / 5, -1] := by
    ext i; fin_cases i <;> simp [edgePerp_coord, Z4, P4, R4] <;> norm_num
  have e2 : edgePerp (R4 - Z4) (S4 - Z4) = !₂[4 / 5, -2 / 5, 0] := by
    ext i; fin_cases i <;> simp [edgePerp_coord, Z4, R4, S4] <;> norm_num
  have h0 := Real.arccos_nonneg (2 / 3)
  have h1 := Real.arccos_le_pi (2 / 3)
  have h6 : (0 : ℝ) ≤ √6 := Real.sqrt_nonneg 6
  unfold dihedral; rw [e1, e2]
  refine angle_eq_of_cos ?_ (by linarith) (by linarith)
  rw [no4_ZR_cos]
  exact cos_angle_of (d := -2 / 5) (X := 6 / 5) (Y := 4 / 5) (T := 1 / 6) (by rw [inner3]; norm_num)
    (by rw [inner3]; norm_num) (by rw [inner3]; norm_num) (by norm_num) (by norm_num)
    (by rw [neg_sq, div_pow, Real.sq_sqrt (by norm_num)]; norm_num) (by norm_num) (by nlinarith)

theorem no4_ZS : dihedral Z4 S4 P4 R4 = π / 2 + Real.arccos (2 / 3) / 2 := by
  have e1 : edgePerp (S4 - Z4) (P4 - Z4) = !₂[-2 / 5, -1 / 5, -1] := by
    ext i; fin_cases i <;> simp [edgePerp_coord, Z4, P4, S4] <;> norm_num
  have e2 : edgePerp (S4 - Z4) (R4 - Z4) = !₂[4 / 5, 2 / 5, 0] := by
    ext i; fin_cases i <;> simp [edgePerp_coord, Z4, R4, S4] <;> norm_num
  have h0 := Real.arccos_nonneg (2 / 3)
  have h1 := Real.arccos_le_pi (2 / 3)
  have h6 : (0 : ℝ) ≤ √6 := Real.sqrt_nonneg 6
  unfold dihedral; rw [e1, e2]
  refine angle_eq_of_cos ?_ (by linarith) (by linarith)
  rw [no4_ZR_cos]
  exact cos_angle_of (d := -2 / 5) (X := 6 / 5) (Y := 4 / 5) (T := 1 / 6) (by rw [inner3]; norm_num)
    (by rw [inner3]; norm_num) (by rw [inner3]; norm_num) (by norm_num) (by norm_num)
    (by rw [neg_sq, div_pow, Real.sq_sqrt (by norm_num)]; norm_num) (by norm_num) (by nlinarith)

theorem no4_PR : dihedral P4 R4 Z4 S4 = π / 6 := by
  have e1 : edgePerp (R4 - P4) (Z4 - P4) = !₂[0, -1 / 2, 1 / 2] := by
    ext i; fin_cases i <;> simp [edgePerp_coord, Z4, P4, R4] <;> norm_num
  have e2 : edgePerp (R4 - P4) (S4 - P4) = !₂[2 / 3, -4 / 3, 2 / 3] := by
    ext i; fin_cases i <;> simp [edgePerp_coord, P4, R4, S4] <;> norm_num
  have h3 : (0 : ℝ) ≤ √3 := Real.sqrt_nonneg 3
  unfold dihedral; rw [e1, e2]
  refine angle_eq_of_cos ?_ (by positivity) (by linarith [Real.pi_pos])
  rw [Real.cos_pi_div_six]
  exact cos_angle_of (d := 1) (X := 1 / 2) (Y := 8 / 3) (T := 3 / 4) (by rw [inner3]; norm_num)
    (by rw [inner3]; norm_num) (by rw [inner3]; norm_num) (by norm_num) (by norm_num)
    (by rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num) (by norm_num) (by positivity)

theorem no4_PS : dihedral P4 S4 Z4 R4 = π / 6 := by
  have e1 : edgePerp (S4 - P4) (Z4 - P4) = !₂[0, 1 / 2, 1 / 2] := by
    ext i; fin_cases i <;> simp [edgePerp_coord, Z4, P4, S4] <;> norm_num
  have e2 : edgePerp (S4 - P4) (R4 - P4) = !₂[2 / 3, 4 / 3, 2 / 3] := by
    ext i; fin_cases i <;> simp [edgePerp_coord, P4, R4, S4] <;> norm_num
  have h3 : (0 : ℝ) ≤ √3 := Real.sqrt_nonneg 3
  unfold dihedral; rw [e1, e2]
  refine angle_eq_of_cos ?_ (by positivity) (by linarith [Real.pi_pos])
  rw [Real.cos_pi_div_six]
  exact cos_angle_of (d := 1) (X := 1 / 2) (Y := 8 / 3) (T := 3 / 4) (by rw [inner3]; norm_num)
    (by rw [inner3]; norm_num) (by rw [inner3]; norm_num) (by norm_num) (by norm_num)
    (by rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num) (by norm_num) (by positivity)

theorem no4_RS : dihedral R4 S4 Z4 P4 = π / 4 := by
  have e1 : edgePerp (S4 - R4) (Z4 - R4) = !₂[-1 / 2, 0, 0] := by
    ext i; fin_cases i <;> simp [edgePerp_coord, Z4, R4, S4] <;> norm_num
  have e2 : edgePerp (S4 - R4) (P4 - R4) = !₂[-1, 0, -1] := by
    ext i; fin_cases i <;> simp [edgePerp_coord, P4, R4, S4] <;> norm_num
  have h2 : (0 : ℝ) ≤ √2 := Real.sqrt_nonneg 2
  unfold dihedral; rw [e1, e2]
  refine angle_eq_of_cos ?_ (by positivity) (by linarith [Real.pi_pos])
  rw [Real.cos_pi_div_four]
  exact cos_angle_of (d := 1 / 2) (X := 1 / 4) (Y := 2) (T := 1 / 2) (by rw [inner3]; norm_num)
    (by rw [inner3]; norm_num) (by rw [inner3]; norm_num) (by norm_num) (by norm_num)
    (by rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num) (by norm_num) (by positivity)

/-- **Sommerville's No. 4: the six dihedral angles sum to `31π/12` (465°)** -/
theorem somm4_sum :
    dihedralSum !₂[1 / 2, 0, 1] !₂[0, 0, 0] !₂[1, 1, 1] !₂[1, -1, 1] = 31 * π / 12 := by
  show dihedralSum Z4 P4 R4 S4 = _
  unfold dihedralSum
  rw [no4_ZP, no4_ZR, no4_ZS, no4_PR, no4_PS, no4_RS]
  ring

end No4

/-! ## Baumgartner's `T₂` -/

section T2

noncomputable def PT : Space := !₂[0, 0, 0]
noncomputable def RT : Space := !₂[1, 1, 1]
noncomputable def NT : Space := !₂[1 / 2, -1 / 2, 3 / 2]
noncomputable def QT : Space := !₂[0, 0, 2]

theorem sqrt3_div6_le : √3 / 6 ≤ 1 := by
  have := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  nlinarith [Real.sqrt_nonneg 3]

theorem t2_PR : dihedral PT RT NT QT = π / 6 := by
  have e1 : edgePerp (RT - PT) (NT - PT) = !₂[0, -1, 1] := by
    ext i; fin_cases i <;> simp [edgePerp_coord, PT, RT, NT] <;> norm_num
  have e2 : edgePerp (RT - PT) (QT - PT) = !₂[-2 / 3, -2 / 3, 4 / 3] := by
    ext i; fin_cases i <;> simp [edgePerp_coord, PT, RT, QT] <;> norm_num
  have h3 : (0 : ℝ) ≤ √3 := Real.sqrt_nonneg 3
  unfold dihedral; rw [e1, e2]
  refine angle_eq_of_cos ?_ (by positivity) (by linarith [Real.pi_pos])
  rw [Real.cos_pi_div_six]
  exact cos_angle_of (d := 2) (X := 2) (Y := 8 / 3) (T := 3 / 4) (by rw [inner3]; norm_num)
    (by rw [inner3]; norm_num) (by rw [inner3]; norm_num) (by norm_num) (by norm_num)
    (by rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num) (by norm_num) (by positivity)

/-- the cosine of the angle at `PN` (Goldberg's `BD`) is `√3/6` -/
theorem t2_PN_cos : Real.cos (dihedral PT NT RT QT) = √3 / 6 := by
  have e1 : edgePerp (NT - PT) (RT - PT) = !₂[8 / 11, 14 / 11, 2 / 11] := by
    ext i; fin_cases i <;> simp [edgePerp_coord, PT, RT, NT] <;> norm_num
  have e2 : edgePerp (NT - PT) (QT - PT) = !₂[-6 / 11, 6 / 11, 4 / 11] := by
    ext i; fin_cases i <;> simp [edgePerp_coord, PT, NT, QT] <;> norm_num
  have h3 : (0 : ℝ) ≤ √3 := Real.sqrt_nonneg 3
  unfold dihedral; rw [e1, e2]
  exact cos_angle_of (d := 4 / 11) (X := 24 / 11) (Y := 8 / 11) (T := 1 / 12) (by rw [inner3]; norm_num)
    (by rw [inner3]; norm_num) (by rw [inner3]; norm_num) (by norm_num) (by norm_num)
    (by rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num) (by norm_num) (by positivity)

theorem t2_PN : dihedral PT NT RT QT = Real.arccos (√3 / 6) := by
  rw [← t2_PN_cos]
  exact (Real.arccos_cos (angle_nonneg _ _) (angle_le_pi _ _)).symm

theorem t2_PQ : dihedral PT QT RT NT = π / 2 := by
  have e1 : edgePerp (QT - PT) (RT - PT) = !₂[1, 1, 0] := by
    ext i; fin_cases i <;> simp [edgePerp_coord, PT, RT, QT] <;> norm_num
  have e2 : edgePerp (QT - PT) (NT - PT) = !₂[1 / 2, -1 / 2, 0] := by
    ext i; fin_cases i <;> simp [edgePerp_coord, PT, NT, QT] <;> norm_num
  unfold dihedral; rw [e1, e2]
  refine angle_eq_of_cos ?_ (by positivity) (by linarith [Real.pi_pos])
  rw [Real.cos_pi_div_two]
  exact cos_angle_of (d := 0) (X := 2) (Y := 1 / 2) (T := 0) (by rw [inner3]; norm_num)
    (by rw [inner3]; norm_num) (by rw [inner3]; norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)

/-- the cosine of the angle at `RN` (Goldberg's `AD`) is `-√3/6` -/
theorem t2_RN_cos : Real.cos (dihedral RT NT PT QT) = -(√3 / 6) := by
  have e1 : edgePerp (NT - RT) (PT - RT) = !₂[-8 / 11, -2 / 11, -14 / 11] := by
    ext i; fin_cases i <;> simp [edgePerp_coord, PT, RT, NT] <;> norm_num
  have e2 : edgePerp (NT - RT) (QT - RT) = !₂[-6 / 11, 4 / 11, 6 / 11] := by
    ext i; fin_cases i <;> simp [edgePerp_coord, RT, NT, QT] <;> norm_num
  have h3 : (0 : ℝ) ≤ √3 := Real.sqrt_nonneg 3
  unfold dihedral; rw [e1, e2]
  exact cos_angle_of (d := -4 / 11) (X := 24 / 11) (Y := 8 / 11) (T := 1 / 12) (by rw [inner3]; norm_num)
    (by rw [inner3]; norm_num) (by rw [inner3]; norm_num) (by norm_num) (by norm_num)
    (by rw [neg_sq, div_pow, Real.sq_sqrt (by norm_num)]; norm_num) (by norm_num) (by nlinarith)

theorem t2_RN : dihedral RT NT PT QT = π - Real.arccos (√3 / 6) := by
  have h3 : (0 : ℝ) ≤ √3 := Real.sqrt_nonneg 3
  have h0 := Real.arccos_nonneg (√3 / 6)
  have h1 := Real.arccos_le_pi (√3 / 6)
  refine angle_eq_of_cos ?_ (by linarith) (by linarith)
  rw [Real.cos_pi_sub, Real.cos_arccos (by linarith) sqrt3_div6_le]
  exact t2_RN_cos

theorem t2_RQ : dihedral RT QT PT NT = π / 3 := by
  have e1 : edgePerp (QT - RT) (PT - RT) = !₂[-2 / 3, -2 / 3, -4 / 3] := by
    ext i; fin_cases i <;> simp [edgePerp_coord, PT, RT, QT] <;> norm_num
  have e2 : edgePerp (QT - RT) (NT - RT) = !₂[1 / 3, -2 / 3, -1 / 3] := by
    ext i; fin_cases i <;> simp [edgePerp_coord, RT, NT, QT] <;> norm_num
  unfold dihedral; rw [e1, e2]
  refine angle_eq_of_cos ?_ (by positivity) (by linarith [Real.pi_pos])
  rw [Real.cos_pi_div_three]
  exact cos_angle_of (d := 2 / 3) (X := 8 / 3) (Y := 2 / 3) (T := 1 / 4) (by rw [inner3]; norm_num)
    (by rw [inner3]; norm_num) (by rw [inner3]; norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)

theorem t2_NQ : dihedral NT QT PT RT = π / 3 := by
  have e1 : edgePerp (QT - NT) (PT - NT) = !₂[-2 / 3, 2 / 3, -4 / 3] := by
    ext i; fin_cases i <;> simp [edgePerp_coord, PT, NT, QT] <;> norm_num
  have e2 : edgePerp (QT - NT) (RT - NT) = !₂[2 / 3, 4 / 3, -2 / 3] := by
    ext i; fin_cases i <;> simp [edgePerp_coord, RT, NT, QT] <;> norm_num
  unfold dihedral; rw [e1, e2]
  refine angle_eq_of_cos ?_ (by positivity) (by linarith [Real.pi_pos])
  rw [Real.cos_pi_div_three]
  exact cos_angle_of (d := 4 / 3) (X := 8 / 3) (Y := 8 / 3) (T := 1 / 4) (by rw [inner3]; norm_num)
    (by rw [inner3]; norm_num) (by rw [inner3]; norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)

/-- **Baumgartner's `T₂`: the six dihedral angles sum to `7π/3` (420°)** -/
theorem t2_sum :
    dihedralSum !₂[0, 0, 0] !₂[1, 1, 1] !₂[1 / 2, -1 / 2, 3 / 2] !₂[0, 0, 2] = 7 * π / 3 := by
  show dihedralSum PT RT NT QT = _
  unfold dihedralSum
  rw [t2_PR, t2_PN, t2_PQ, t2_RN, t2_RQ, t2_NQ]
  ring

/-- **Baumgartner's `T₂`: the angle at Goldberg's `AD` (our `RN`) is obtuse, with cosine `-√3/6`** -/
theorem t2_AD :
    Real.cos (dihedral !₂[1, 1, 1] !₂[1 / 2, -1 / 2, 3 / 2] !₂[0, 0, 0] !₂[0, 0, 2]) = -(√3 / 6) ∧
      π / 2 < dihedral !₂[1, 1, 1] !₂[1 / 2, -1 / 2, 3 / 2] !₂[0, 0, 0] !₂[0, 0, 2] := by
  refine ⟨t2_RN_cos, ?_⟩
  show π / 2 < dihedral RT NT PT QT
  rw [t2_RN]
  have h3 : 0 < √3 / 6 := by positivity
  have := Real.arccos_lt_pi_div_two.2 h3
  linarith

/-- **Baumgartner's `T₂`: the angle at Goldberg's `BD` (our `PN`) is acute, with cosine `√3/6`** -/
theorem t2_BD :
    Real.cos (dihedral !₂[0, 0, 0] !₂[1 / 2, -1 / 2, 3 / 2] !₂[1, 1, 1] !₂[0, 0, 2]) = √3 / 6 ∧
      dihedral !₂[0, 0, 0] !₂[1 / 2, -1 / 2, 3 / 2] !₂[1, 1, 1] !₂[0, 0, 2] < π / 2 := by
  refine ⟨t2_PN_cos, ?_⟩
  show dihedral PT NT RT QT < π / 2
  rw [t2_PN]
  exact Real.arccos_lt_pi_div_two.2 (by positivity)

end T2

end GoldbergRevisited
