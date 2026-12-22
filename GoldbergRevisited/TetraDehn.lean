module

public import GoldbergRevisited.TetraAngles
public import DehnCanon.Dehn4Simplex

@[expose] public section

/-!
# The Dehn invariant of the five tetrahedra of Goldberg's Table I is zero

The Dehn invariant (`DehnCanon.Library.dehnSet`, the library of `dehn-canon-lean`, copied here word for word):
the sum over the edges of (length) ⊗ (dihedral angle class in `ℝ / ℚπ`), in `ℝ ⊗[ℚ] (ℝ / ℚπ)`. For a tetrahedron
given by its corners, outward face normals and barycentric weights (`IsTetraData`) the library gives the invariant
as the sum over the six edges (`IsTetraData.dehnSet_eq`) and each angle class from the Gram numbers of the two face
normals (`theta_pair_of_gram`).

* Sommerville's No. 1, No. 2, No. 3: every dihedral angle is a rational multiple of `π` (`π/2`, `π/3`, `π/4`, `π/6`,
  `2π/3`), so every term vanishes.
* Sommerville's No. 4: the three edges through the centre have the same length `√5/2` and angles
  `π - arccos (2/3)`, `π/2 + arccos (2/3) / 2` (twice), with sum `2π`; the other three angles are rational multiples
  of `π`.
* Baumgartner's `T₂`: the two edges `PN`, `RN` have the same length `√11/2` and angles `arccos (√3/6)` and
  `π - arccos (√3/6)`, with sum `π`; the other four angles are rational multiples of `π`.

These statements are kernel-checked in the library; they are not among the compared statements of `Challenge.lean`
(the Dehn invariant is defined in the `DehnCanon` library, not in the definitions block).
-/

namespace GoldbergRevisited

open scoped Real
open DehnCanon.Library (dehnSet sol theta cone IsTetraData Angle ratPi compl_pair_eq theta_pair_of_gram
  sum_tetPairs dist3)

/-- `d / √(X Y) = t` from `t² = T`, `d² = T X Y` and `d t ≥ 0` -/
theorem div_sqrt_of {d X Y t T : ℝ} (hX0 : 0 < X) (hY0 : 0 < Y) (ht : t ^ 2 = T) (hdT : d ^ 2 = T * (X * Y))
    (hs : 0 ≤ d * t) : d / √(X * Y) = t := by
  have hXY : 0 < X * Y := mul_pos hX0 hY0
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

/-- a rational multiple of `π` has angle class zero -/
theorem mk_ratPi (q : ℚ) : (Submodule.Quotient.mk ((q : ℝ) * π) : Angle) = 0 := by
  rw [Submodule.Quotient.mk_eq_zero]
  have : ((q : ℝ) * π) = q • π := by rw [Rat.smul_def]
  rw [this]
  exact Submodule.smul_mem _ q (Submodule.mem_span_singleton_self π)

theorem arccos_ratPi (t : ℝ) (q : ℚ) (h0 : 0 ≤ q) (h1 : q ≤ 1) (hc : Real.cos ((q : ℝ) * π) = t) :
    Real.arccos t = (q : ℝ) * π := by
  have h0' : (0 : ℝ) ≤ q := by exact_mod_cast h0
  have h1' : (q : ℝ) ≤ 1 := by exact_mod_cast h1
  rw [← hc, Real.arccos_cos (by positivity) (by nlinarith [Real.pi_pos])]

theorem cos_rat_1_2 : Real.cos (((1 / 2 : ℚ) : ℝ) * π) = 0 := by
  push_cast; rw [show (1 / 2 : ℝ) * π = π / 2 by ring, Real.cos_pi_div_two]

theorem cos_rat_1_3 : Real.cos (((1 / 3 : ℚ) : ℝ) * π) = 1 / 2 := by
  push_cast; rw [show (1 / 3 : ℝ) * π = π / 3 by ring, Real.cos_pi_div_three]

theorem cos_rat_2_3 : Real.cos (((2 / 3 : ℚ) : ℝ) * π) = -(1 / 2) := by
  push_cast; rw [show (2 / 3 : ℝ) * π = π - π / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]

theorem cos_rat_1_4 : Real.cos (((1 / 4 : ℚ) : ℝ) * π) = √2 / 2 := by
  push_cast; rw [show (1 / 4 : ℝ) * π = π / 4 by ring, Real.cos_pi_div_four]

theorem cos_rat_1_6 : Real.cos (((1 / 6 : ℚ) : ℝ) * π) = √3 / 2 := by
  push_cast; rw [show (1 / 6 : ℝ) * π = π / 6 by ring, Real.cos_pi_div_six]

/-- the three angles at the edges of No. 4 through its centre sum to `2π` -/
theorem sommerville4_angles :
    Real.arccos (-(2 / 3)) + Real.arccos (-(√6 / 6)) + Real.arccos (-(√6 / 6)) = ((2 : ℚ) : ℝ) * π := by
  have h0 := Real.arccos_nonneg (2 / 3)
  have h1 := Real.arccos_le_pi (2 / 3)
  have e : Real.arccos (-(√6 / 6)) = π / 2 + Real.arccos (2 / 3) / 2 := by
    rw [← no4_ZR_cos, Real.arccos_cos (by linarith [Real.pi_pos]) (by linarith)]
  rw [Real.arccos_neg, e]
  push_cast; ring

/-- the two angles at the edges `PN`, `RN` of `T₂` sum to `π` -/
theorem baumgartnerT2_angles : Real.arccos (√3 / 6) + Real.arccos (-(√3 / 6)) = ((1 : ℚ) : ℝ) * π := by
  rw [Real.arccos_neg]; push_cast; ring

/-! ## sommerville1 -/

noncomputable def so1P : Fin 4 → Space := ![!₂[0, 0, 0], !₂[0, 0, 2], !₂[1, 1, 1], !₂[1, -1, 1]]
noncomputable def so1N : Fin 4 → Space := ![!₂[2, 0, 2], !₂[2, 0, -2], !₂[-2, -2, 0], !₂[-2, 2, 0]]
noncomputable def so1B : Fin 4 → ℝ := ![4, 0, 0, 0]
noncomputable def so1W : Fin 4 → ℝ := ![1 / 4, 1 / 4, 1 / 4, 1 / 4]

theorem so1_tetra : IsTetraData so1N so1P so1B so1W where
  w_pos m := by fin_cases m <;> simp [so1W]
  delta m k := by fin_cases m <;> fin_cases k <;> simp [so1N, so1P, so1B, so1W, inner3] <;> norm_num
  sum_one x := by simp [Fin.sum_univ_four, so1N, so1B, so1W, inner3]; ring
  rebuild x := by
    ext i; fin_cases i <;> simp [Fin.sum_univ_four, so1N, so1P, so1B, so1W, inner3] <;> ring

theorem so1_eq : sommerville1 = sol so1N so1B := by
  rw [so1_tetra.eq_convexHull, sommerville1]
  congr 1
  ext z
  simp [so1P, Fin.exists_fin_succ] <;> norm_num <;> tauto

/-- **the Dehn invariant of sommerville1 is zero** -/
theorem sommerville1_dehnSet : dehnSet sommerville1 = 0 := by
  rw [so1_eq, so1_tetra.dehnSet_eq, sum_tetPairs]
  dsimp only
  have t01 : theta (cone so1N ({0, 1}ᶜ : Set (Fin 4))) = (Submodule.Quotient.mk (Real.arccos (0)) : Angle) := by
    rw [theta_pair_of_gram so1N (compl_pair_eq (i := 2) (j := 3) (by decide)) (X := 8) (Y := 8) (d := 0)
      (by norm_num) (by rw [inner3]; norm_num [so1N]) (by rw [inner3]; norm_num [so1N])
      (by rw [inner3]; norm_num [so1N]) (by norm_num)]
    rw [div_sqrt_of (t := 0) (T := 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  rw [arccos_ratPi (0) (1 / 2) (by norm_num) (by norm_num) cos_rat_1_2, mk_ratPi] at t01
  have t02 : theta (cone so1N ({0, 2}ᶜ : Set (Fin 4))) = (Submodule.Quotient.mk (Real.arccos (1 / 2)) : Angle) := by
    rw [theta_pair_of_gram so1N (compl_pair_eq (i := 1) (j := 3) (by decide)) (X := 8) (Y := 8) (d := 4)
      (by norm_num) (by rw [inner3]; norm_num [so1N]) (by rw [inner3]; norm_num [so1N])
      (by rw [inner3]; norm_num [so1N]) (by norm_num)]
    rw [div_sqrt_of (t := 1 / 2) (T := 1 / 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  rw [arccos_ratPi (1 / 2) (1 / 3) (by norm_num) (by norm_num) cos_rat_1_3, mk_ratPi] at t02
  have t03 : theta (cone so1N ({0, 3}ᶜ : Set (Fin 4))) = (Submodule.Quotient.mk (Real.arccos (1 / 2)) : Angle) := by
    rw [theta_pair_of_gram so1N (compl_pair_eq (i := 1) (j := 2) (by decide)) (X := 8) (Y := 8) (d := 4)
      (by norm_num) (by rw [inner3]; norm_num [so1N]) (by rw [inner3]; norm_num [so1N])
      (by rw [inner3]; norm_num [so1N]) (by norm_num)]
    rw [div_sqrt_of (t := 1 / 2) (T := 1 / 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  rw [arccos_ratPi (1 / 2) (1 / 3) (by norm_num) (by norm_num) cos_rat_1_3, mk_ratPi] at t03
  have t12 : theta (cone so1N ({1, 2}ᶜ : Set (Fin 4))) = (Submodule.Quotient.mk (Real.arccos (1 / 2)) : Angle) := by
    rw [theta_pair_of_gram so1N (compl_pair_eq (i := 0) (j := 3) (by decide)) (X := 8) (Y := 8) (d := 4)
      (by norm_num) (by rw [inner3]; norm_num [so1N]) (by rw [inner3]; norm_num [so1N])
      (by rw [inner3]; norm_num [so1N]) (by norm_num)]
    rw [div_sqrt_of (t := 1 / 2) (T := 1 / 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  rw [arccos_ratPi (1 / 2) (1 / 3) (by norm_num) (by norm_num) cos_rat_1_3, mk_ratPi] at t12
  have t13 : theta (cone so1N ({1, 3}ᶜ : Set (Fin 4))) = (Submodule.Quotient.mk (Real.arccos (1 / 2)) : Angle) := by
    rw [theta_pair_of_gram so1N (compl_pair_eq (i := 0) (j := 2) (by decide)) (X := 8) (Y := 8) (d := 4)
      (by norm_num) (by rw [inner3]; norm_num [so1N]) (by rw [inner3]; norm_num [so1N])
      (by rw [inner3]; norm_num [so1N]) (by norm_num)]
    rw [div_sqrt_of (t := 1 / 2) (T := 1 / 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  rw [arccos_ratPi (1 / 2) (1 / 3) (by norm_num) (by norm_num) cos_rat_1_3, mk_ratPi] at t13
  have t23 : theta (cone so1N ({2, 3}ᶜ : Set (Fin 4))) = (Submodule.Quotient.mk (Real.arccos (0)) : Angle) := by
    rw [theta_pair_of_gram so1N (compl_pair_eq (i := 0) (j := 1) (by decide)) (X := 8) (Y := 8) (d := 0)
      (by norm_num) (by rw [inner3]; norm_num [so1N]) (by rw [inner3]; norm_num [so1N])
      (by rw [inner3]; norm_num [so1N]) (by norm_num)]
    rw [div_sqrt_of (t := 0) (T := 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  rw [arccos_ratPi (0) (1 / 2) (by norm_num) (by norm_num) cos_rat_1_2, mk_ratPi] at t23
  rw [t01, t02, t03, t12, t13, t23]
  simp only [TensorProduct.tmul_zero, add_zero]

/-! ## sommerville2 -/

noncomputable def so2P : Fin 4 → Space := ![!₂[0, 0, 0], !₂[0, 0, 1], !₂[1, 1, 1], !₂[1, -1, 1]]
noncomputable def so2N : Fin 4 → Space := ![!₂[0, 0, 2], !₂[2, 0, -2], !₂[-1, -1, 0], !₂[-1, 1, 0]]
noncomputable def so2B : Fin 4 → ℝ := ![2, 0, 0, 0]
noncomputable def so2W : Fin 4 → ℝ := ![1 / 2, 1 / 2, 1 / 2, 1 / 2]

theorem so2_tetra : IsTetraData so2N so2P so2B so2W where
  w_pos m := by fin_cases m <;> simp [so2W]
  delta m k := by fin_cases m <;> fin_cases k <;> simp [so2N, so2P, so2B, so2W, inner3] <;> norm_num
  sum_one x := by simp [Fin.sum_univ_four, so2N, so2B, so2W, inner3]; ring
  rebuild x := by
    ext i; fin_cases i <;> simp [Fin.sum_univ_four, so2N, so2P, so2B, so2W, inner3] <;> ring

theorem so2_eq : sommerville2 = sol so2N so2B := by
  rw [so2_tetra.eq_convexHull, sommerville2]
  congr 1
  ext z
  simp [so2P, Fin.exists_fin_succ] <;> norm_num <;> tauto

/-- **the Dehn invariant of sommerville2 is zero** -/
theorem sommerville2_dehnSet : dehnSet sommerville2 = 0 := by
  rw [so2_eq, so2_tetra.dehnSet_eq, sum_tetPairs]
  dsimp only
  have t01 : theta (cone so2N ({0, 1}ᶜ : Set (Fin 4))) = (Submodule.Quotient.mk (Real.arccos (0)) : Angle) := by
    rw [theta_pair_of_gram so2N (compl_pair_eq (i := 2) (j := 3) (by decide)) (X := 2) (Y := 2) (d := 0)
      (by norm_num) (by rw [inner3]; norm_num [so2N]) (by rw [inner3]; norm_num [so2N])
      (by rw [inner3]; norm_num [so2N]) (by norm_num)]
    rw [div_sqrt_of (t := 0) (T := 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  rw [arccos_ratPi (0) (1 / 2) (by norm_num) (by norm_num) cos_rat_1_2, mk_ratPi] at t01
  have t02 : theta (cone so2N ({0, 2}ᶜ : Set (Fin 4))) = (Submodule.Quotient.mk (Real.arccos (1 / 2)) : Angle) := by
    rw [theta_pair_of_gram so2N (compl_pair_eq (i := 1) (j := 3) (by decide)) (X := 8) (Y := 2) (d := 2)
      (by norm_num) (by rw [inner3]; norm_num [so2N]) (by rw [inner3]; norm_num [so2N])
      (by rw [inner3]; norm_num [so2N]) (by norm_num)]
    rw [div_sqrt_of (t := 1 / 2) (T := 1 / 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  rw [arccos_ratPi (1 / 2) (1 / 3) (by norm_num) (by norm_num) cos_rat_1_3, mk_ratPi] at t02
  have t03 : theta (cone so2N ({0, 3}ᶜ : Set (Fin 4))) = (Submodule.Quotient.mk (Real.arccos (1 / 2)) : Angle) := by
    rw [theta_pair_of_gram so2N (compl_pair_eq (i := 1) (j := 2) (by decide)) (X := 8) (Y := 2) (d := 2)
      (by norm_num) (by rw [inner3]; norm_num [so2N]) (by rw [inner3]; norm_num [so2N])
      (by rw [inner3]; norm_num [so2N]) (by norm_num)]
    rw [div_sqrt_of (t := 1 / 2) (T := 1 / 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  rw [arccos_ratPi (1 / 2) (1 / 3) (by norm_num) (by norm_num) cos_rat_1_3, mk_ratPi] at t03
  have t12 : theta (cone so2N ({1, 2}ᶜ : Set (Fin 4))) = (Submodule.Quotient.mk (Real.arccos (0)) : Angle) := by
    rw [theta_pair_of_gram so2N (compl_pair_eq (i := 0) (j := 3) (by decide)) (X := 4) (Y := 2) (d := 0)
      (by norm_num) (by rw [inner3]; norm_num [so2N]) (by rw [inner3]; norm_num [so2N])
      (by rw [inner3]; norm_num [so2N]) (by norm_num)]
    rw [div_sqrt_of (t := 0) (T := 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  rw [arccos_ratPi (0) (1 / 2) (by norm_num) (by norm_num) cos_rat_1_2, mk_ratPi] at t12
  have t13 : theta (cone so2N ({1, 3}ᶜ : Set (Fin 4))) = (Submodule.Quotient.mk (Real.arccos (0)) : Angle) := by
    rw [theta_pair_of_gram so2N (compl_pair_eq (i := 0) (j := 2) (by decide)) (X := 4) (Y := 2) (d := 0)
      (by norm_num) (by rw [inner3]; norm_num [so2N]) (by rw [inner3]; norm_num [so2N])
      (by rw [inner3]; norm_num [so2N]) (by norm_num)]
    rw [div_sqrt_of (t := 0) (T := 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  rw [arccos_ratPi (0) (1 / 2) (by norm_num) (by norm_num) cos_rat_1_2, mk_ratPi] at t13
  have t23 : theta (cone so2N ({2, 3}ᶜ : Set (Fin 4))) = (Submodule.Quotient.mk (Real.arccos (√2 / 2)) : Angle) := by
    rw [theta_pair_of_gram so2N (compl_pair_eq (i := 0) (j := 1) (by decide)) (X := 4) (Y := 8) (d := 4)
      (by norm_num) (by rw [inner3]; norm_num [so2N]) (by rw [inner3]; norm_num [so2N])
      (by rw [inner3]; norm_num [so2N]) (by norm_num)]
    rw [div_sqrt_of (t := √2 / 2) (T := 1 / 2) (by norm_num) (by norm_num) (by rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num) (by norm_num) (by nlinarith [Real.sqrt_nonneg 2, Real.sqrt_nonneg 3, Real.sqrt_nonneg 6])]
  rw [arccos_ratPi (√2 / 2) (1 / 4) (by norm_num) (by norm_num) cos_rat_1_4, mk_ratPi] at t23
  rw [t01, t02, t03, t12, t13, t23]
  simp only [TensorProduct.tmul_zero, add_zero]

/-! ## sommerville3 -/

noncomputable def so3P : Fin 4 → Space := ![!₂[0, 0, 0], !₂[1, 1, 1], !₂[1, -1, 1], !₂[-1, -1, 1]]
noncomputable def so3N : Fin 4 → Space := ![!₂[0, 0, 4], !₂[0, -2, -2], !₂[-2, 2, 0], !₂[2, 0, -2]]
noncomputable def so3B : Fin 4 → ℝ := ![4, 0, 0, 0]
noncomputable def so3W : Fin 4 → ℝ := ![1 / 4, 1 / 4, 1 / 4, 1 / 4]

theorem so3_tetra : IsTetraData so3N so3P so3B so3W where
  w_pos m := by fin_cases m <;> simp [so3W]
  delta m k := by fin_cases m <;> fin_cases k <;> simp [so3N, so3P, so3B, so3W, inner3] <;> norm_num
  sum_one x := by simp [Fin.sum_univ_four, so3N, so3B, so3W, inner3]; ring
  rebuild x := by
    ext i; fin_cases i <;> simp [Fin.sum_univ_four, so3N, so3P, so3B, so3W, inner3] <;> ring

theorem so3_eq : sommerville3 = sol so3N so3B := by
  rw [so3_tetra.eq_convexHull, sommerville3]
  congr 1
  ext z
  simp [so3P, Fin.exists_fin_succ] <;> norm_num <;> tauto

/-- **the Dehn invariant of sommerville3 is zero** -/
theorem sommerville3_dehnSet : dehnSet sommerville3 = 0 := by
  rw [so3_eq, so3_tetra.dehnSet_eq, sum_tetPairs]
  dsimp only
  have t01 : theta (cone so3N ({0, 1}ᶜ : Set (Fin 4))) = (Submodule.Quotient.mk (Real.arccos (1 / 2)) : Angle) := by
    rw [theta_pair_of_gram so3N (compl_pair_eq (i := 2) (j := 3) (by decide)) (X := 8) (Y := 8) (d := 4)
      (by norm_num) (by rw [inner3]; norm_num [so3N]) (by rw [inner3]; norm_num [so3N])
      (by rw [inner3]; norm_num [so3N]) (by norm_num)]
    rw [div_sqrt_of (t := 1 / 2) (T := 1 / 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  rw [arccos_ratPi (1 / 2) (1 / 3) (by norm_num) (by norm_num) cos_rat_1_3, mk_ratPi] at t01
  have t02 : theta (cone so3N ({0, 2}ᶜ : Set (Fin 4))) = (Submodule.Quotient.mk (Real.arccos (-(1 / 2))) : Angle) := by
    rw [theta_pair_of_gram so3N (compl_pair_eq (i := 1) (j := 3) (by decide)) (X := 8) (Y := 8) (d := -4)
      (by norm_num) (by rw [inner3]; norm_num [so3N]) (by rw [inner3]; norm_num [so3N])
      (by rw [inner3]; norm_num [so3N]) (by norm_num)]
    rw [div_sqrt_of (t := -(1 / 2)) (T := 1 / 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  rw [arccos_ratPi (-(1 / 2)) (2 / 3) (by norm_num) (by norm_num) cos_rat_2_3, mk_ratPi] at t02
  have t03 : theta (cone so3N ({0, 3}ᶜ : Set (Fin 4))) = (Submodule.Quotient.mk (Real.arccos (1 / 2)) : Angle) := by
    rw [theta_pair_of_gram so3N (compl_pair_eq (i := 1) (j := 2) (by decide)) (X := 8) (Y := 8) (d := 4)
      (by norm_num) (by rw [inner3]; norm_num [so3N]) (by rw [inner3]; norm_num [so3N])
      (by rw [inner3]; norm_num [so3N]) (by norm_num)]
    rw [div_sqrt_of (t := 1 / 2) (T := 1 / 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  rw [arccos_ratPi (1 / 2) (1 / 3) (by norm_num) (by norm_num) cos_rat_1_3, mk_ratPi] at t03
  have t12 : theta (cone so3N ({1, 2}ᶜ : Set (Fin 4))) = (Submodule.Quotient.mk (Real.arccos (√2 / 2)) : Angle) := by
    rw [theta_pair_of_gram so3N (compl_pair_eq (i := 0) (j := 3) (by decide)) (X := 16) (Y := 8) (d := 8)
      (by norm_num) (by rw [inner3]; norm_num [so3N]) (by rw [inner3]; norm_num [so3N])
      (by rw [inner3]; norm_num [so3N]) (by norm_num)]
    rw [div_sqrt_of (t := √2 / 2) (T := 1 / 2) (by norm_num) (by norm_num) (by rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num) (by norm_num) (by nlinarith [Real.sqrt_nonneg 2, Real.sqrt_nonneg 3, Real.sqrt_nonneg 6])]
  rw [arccos_ratPi (√2 / 2) (1 / 4) (by norm_num) (by norm_num) cos_rat_1_4, mk_ratPi] at t12
  have t13 : theta (cone so3N ({1, 3}ᶜ : Set (Fin 4))) = (Submodule.Quotient.mk (Real.arccos (0)) : Angle) := by
    rw [theta_pair_of_gram so3N (compl_pair_eq (i := 0) (j := 2) (by decide)) (X := 16) (Y := 8) (d := 0)
      (by norm_num) (by rw [inner3]; norm_num [so3N]) (by rw [inner3]; norm_num [so3N])
      (by rw [inner3]; norm_num [so3N]) (by norm_num)]
    rw [div_sqrt_of (t := 0) (T := 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  rw [arccos_ratPi (0) (1 / 2) (by norm_num) (by norm_num) cos_rat_1_2, mk_ratPi] at t13
  have t23 : theta (cone so3N ({2, 3}ᶜ : Set (Fin 4))) = (Submodule.Quotient.mk (Real.arccos (√2 / 2)) : Angle) := by
    rw [theta_pair_of_gram so3N (compl_pair_eq (i := 0) (j := 1) (by decide)) (X := 16) (Y := 8) (d := 8)
      (by norm_num) (by rw [inner3]; norm_num [so3N]) (by rw [inner3]; norm_num [so3N])
      (by rw [inner3]; norm_num [so3N]) (by norm_num)]
    rw [div_sqrt_of (t := √2 / 2) (T := 1 / 2) (by norm_num) (by norm_num) (by rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num) (by norm_num) (by nlinarith [Real.sqrt_nonneg 2, Real.sqrt_nonneg 3, Real.sqrt_nonneg 6])]
  rw [arccos_ratPi (√2 / 2) (1 / 4) (by norm_num) (by norm_num) cos_rat_1_4, mk_ratPi] at t23
  rw [t01, t02, t03, t12, t13, t23]
  simp only [TensorProduct.tmul_zero, add_zero]

/-! ## sommerville4 -/

noncomputable def so4P : Fin 4 → Space := ![!₂[1 / 2, 0, 1], !₂[0, 0, 0], !₂[1, 1, 1], !₂[1, -1, 1]]
noncomputable def so4N : Fin 4 → Space := ![!₂[2, 0, -2], !₂[0, 0, 1], !₂[-1, -(1 / 2), 1 / 2], !₂[-1, 1 / 2, 1 / 2]]
noncomputable def so4B : Fin 4 → ℝ := ![0, 1, 0, 0]
noncomputable def so4W : Fin 4 → ℝ := ![1, 1, 1, 1]

theorem so4_tetra : IsTetraData so4N so4P so4B so4W where
  w_pos m := by fin_cases m <;> simp [so4W]
  delta m k := by fin_cases m <;> fin_cases k <;> simp [so4N, so4P, so4B, so4W, inner3] <;> norm_num
  sum_one x := by simp [Fin.sum_univ_four, so4N, so4B, so4W, inner3]; ring
  rebuild x := by
    ext i; fin_cases i <;> simp [Fin.sum_univ_four, so4N, so4P, so4B, so4W, inner3] <;> ring

theorem so4_eq : sommerville4 = sol so4N so4B := by
  rw [so4_tetra.eq_convexHull, sommerville4]
  congr 1
  ext z
  simp [so4P, Fin.exists_fin_succ] <;> norm_num <;> tauto

/-- **the Dehn invariant of sommerville4 is zero** -/
theorem sommerville4_dehnSet : dehnSet sommerville4 = 0 := by
  rw [so4_eq, so4_tetra.dehnSet_eq, sum_tetPairs]
  dsimp only
  have t01 : theta (cone so4N ({0, 1}ᶜ : Set (Fin 4))) = (Submodule.Quotient.mk (Real.arccos (-(2 / 3))) : Angle) := by
    rw [theta_pair_of_gram so4N (compl_pair_eq (i := 2) (j := 3) (by decide)) (X := 3 / 2) (Y := 3 / 2) (d := -1)
      (by norm_num) (by rw [inner3]; norm_num [so4N]) (by rw [inner3]; norm_num [so4N])
      (by rw [inner3]; norm_num [so4N]) (by norm_num)]
    rw [div_sqrt_of (t := -(2 / 3)) (T := 4 / 9) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  have t02 : theta (cone so4N ({0, 2}ᶜ : Set (Fin 4))) = (Submodule.Quotient.mk (Real.arccos (-(√6 / 6))) : Angle) := by
    rw [theta_pair_of_gram so4N (compl_pair_eq (i := 1) (j := 3) (by decide)) (X := 1) (Y := 3 / 2) (d := -(1 / 2))
      (by norm_num) (by rw [inner3]; norm_num [so4N]) (by rw [inner3]; norm_num [so4N])
      (by rw [inner3]; norm_num [so4N]) (by norm_num)]
    rw [div_sqrt_of (t := -(√6 / 6)) (T := 1 / 6) (by norm_num) (by norm_num) (by rw [neg_sq, div_pow, Real.sq_sqrt (by norm_num)]; norm_num) (by norm_num) (by nlinarith [Real.sqrt_nonneg 2, Real.sqrt_nonneg 3, Real.sqrt_nonneg 6])]
  have t03 : theta (cone so4N ({0, 3}ᶜ : Set (Fin 4))) = (Submodule.Quotient.mk (Real.arccos (-(√6 / 6))) : Angle) := by
    rw [theta_pair_of_gram so4N (compl_pair_eq (i := 1) (j := 2) (by decide)) (X := 1) (Y := 3 / 2) (d := -(1 / 2))
      (by norm_num) (by rw [inner3]; norm_num [so4N]) (by rw [inner3]; norm_num [so4N])
      (by rw [inner3]; norm_num [so4N]) (by norm_num)]
    rw [div_sqrt_of (t := -(√6 / 6)) (T := 1 / 6) (by norm_num) (by norm_num) (by rw [neg_sq, div_pow, Real.sq_sqrt (by norm_num)]; norm_num) (by norm_num) (by nlinarith [Real.sqrt_nonneg 2, Real.sqrt_nonneg 3, Real.sqrt_nonneg 6])]
  have t12 : theta (cone so4N ({1, 2}ᶜ : Set (Fin 4))) = (Submodule.Quotient.mk (Real.arccos (√3 / 2)) : Angle) := by
    rw [theta_pair_of_gram so4N (compl_pair_eq (i := 0) (j := 3) (by decide)) (X := 8) (Y := 3 / 2) (d := 3)
      (by norm_num) (by rw [inner3]; norm_num [so4N]) (by rw [inner3]; norm_num [so4N])
      (by rw [inner3]; norm_num [so4N]) (by norm_num)]
    rw [div_sqrt_of (t := √3 / 2) (T := 3 / 4) (by norm_num) (by norm_num) (by rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num) (by norm_num) (by nlinarith [Real.sqrt_nonneg 2, Real.sqrt_nonneg 3, Real.sqrt_nonneg 6])]
  rw [arccos_ratPi (√3 / 2) (1 / 6) (by norm_num) (by norm_num) cos_rat_1_6, mk_ratPi] at t12
  have t13 : theta (cone so4N ({1, 3}ᶜ : Set (Fin 4))) = (Submodule.Quotient.mk (Real.arccos (√3 / 2)) : Angle) := by
    rw [theta_pair_of_gram so4N (compl_pair_eq (i := 0) (j := 2) (by decide)) (X := 8) (Y := 3 / 2) (d := 3)
      (by norm_num) (by rw [inner3]; norm_num [so4N]) (by rw [inner3]; norm_num [so4N])
      (by rw [inner3]; norm_num [so4N]) (by norm_num)]
    rw [div_sqrt_of (t := √3 / 2) (T := 3 / 4) (by norm_num) (by norm_num) (by rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num) (by norm_num) (by nlinarith [Real.sqrt_nonneg 2, Real.sqrt_nonneg 3, Real.sqrt_nonneg 6])]
  rw [arccos_ratPi (√3 / 2) (1 / 6) (by norm_num) (by norm_num) cos_rat_1_6, mk_ratPi] at t13
  have t23 : theta (cone so4N ({2, 3}ᶜ : Set (Fin 4))) = (Submodule.Quotient.mk (Real.arccos (√2 / 2)) : Angle) := by
    rw [theta_pair_of_gram so4N (compl_pair_eq (i := 0) (j := 1) (by decide)) (X := 8) (Y := 1) (d := 2)
      (by norm_num) (by rw [inner3]; norm_num [so4N]) (by rw [inner3]; norm_num [so4N])
      (by rw [inner3]; norm_num [so4N]) (by norm_num)]
    rw [div_sqrt_of (t := √2 / 2) (T := 1 / 2) (by norm_num) (by norm_num) (by rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num) (by norm_num) (by nlinarith [Real.sqrt_nonneg 2, Real.sqrt_nonneg 3, Real.sqrt_nonneg 6])]
  rw [arccos_ratPi (√2 / 2) (1 / 4) (by norm_num) (by norm_num) cos_rat_1_4, mk_ratPi] at t23
  rw [t01, t02, t03, t12, t13, t23]
  simp only [TensorProduct.tmul_zero, add_zero]
  rw [dist3 (so4P 0) (so4P 1) (d := √5 / 2) (by positivity) (by rw [show (√5 / 2) ^ 2 = 5 / 4 by rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num]; norm_num [so4P])]
  rw [dist3 (so4P 0) (so4P 2) (d := √5 / 2) (by positivity) (by rw [show (√5 / 2) ^ 2 = 5 / 4 by rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num]; norm_num [so4P])]
  rw [dist3 (so4P 0) (so4P 3) (d := √5 / 2) (by positivity) (by rw [show (√5 / 2) ^ 2 = 5 / 4 by rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num]; norm_num [so4P])]
  rw [← TensorProduct.tmul_add, ← TensorProduct.tmul_add, ← Submodule.Quotient.mk_add, ← Submodule.Quotient.mk_add, sommerville4_angles, mk_ratPi, TensorProduct.tmul_zero]

/-! ## baumgartnerT2 -/

noncomputable def baumgT2P : Fin 4 → Space := ![!₂[0, 0, 0], !₂[1, 1, 1], !₂[1 / 2, -(1 / 2), 3 / 2], !₂[0, 0, 2]]
noncomputable def baumgT2N : Fin 4 → Space := ![!₂[1, 0, 1], !₂[-1, -1, 0], !₂[-2, 2, 0], !₂[2, -1, -1]]
noncomputable def baumgT2B : Fin 4 → ℝ := ![2, 0, 0, 0]
noncomputable def baumgT2W : Fin 4 → ℝ := ![1 / 2, 1 / 2, 1 / 2, 1 / 2]

theorem baumgT2_tetra : IsTetraData baumgT2N baumgT2P baumgT2B baumgT2W where
  w_pos m := by fin_cases m <;> simp [baumgT2W]
  delta m k := by fin_cases m <;> fin_cases k <;> simp [baumgT2N, baumgT2P, baumgT2B, baumgT2W, inner3] <;> norm_num
  sum_one x := by simp [Fin.sum_univ_four, baumgT2N, baumgT2B, baumgT2W, inner3]; ring
  rebuild x := by
    ext i; fin_cases i <;> simp [Fin.sum_univ_four, baumgT2N, baumgT2P, baumgT2B, baumgT2W, inner3] <;> ring

theorem baumgT2_eq : baumgartnerT2 = sol baumgT2N baumgT2B := by
  rw [baumgT2_tetra.eq_convexHull, baumgartnerT2]
  congr 1
  ext z
  simp [baumgT2P, Fin.exists_fin_succ] <;> norm_num <;> tauto

/-- **the Dehn invariant of baumgartnerT2 is zero** -/
theorem baumgartnerT2_dehnSet : dehnSet baumgartnerT2 = 0 := by
  rw [baumgT2_eq, baumgT2_tetra.dehnSet_eq, sum_tetPairs]
  dsimp only
  have t01 : theta (cone baumgT2N ({0, 1}ᶜ : Set (Fin 4))) = (Submodule.Quotient.mk (Real.arccos (√3 / 2)) : Angle) := by
    rw [theta_pair_of_gram baumgT2N (compl_pair_eq (i := 2) (j := 3) (by decide)) (X := 8) (Y := 6) (d := 6)
      (by norm_num) (by rw [inner3]; norm_num [baumgT2N]) (by rw [inner3]; norm_num [baumgT2N])
      (by rw [inner3]; norm_num [baumgT2N]) (by norm_num)]
    rw [div_sqrt_of (t := √3 / 2) (T := 3 / 4) (by norm_num) (by norm_num) (by rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num) (by norm_num) (by nlinarith [Real.sqrt_nonneg 2, Real.sqrt_nonneg 3, Real.sqrt_nonneg 6])]
  rw [arccos_ratPi (√3 / 2) (1 / 6) (by norm_num) (by norm_num) cos_rat_1_6, mk_ratPi] at t01
  have t02 : theta (cone baumgT2N ({0, 2}ᶜ : Set (Fin 4))) = (Submodule.Quotient.mk (Real.arccos (√3 / 6)) : Angle) := by
    rw [theta_pair_of_gram baumgT2N (compl_pair_eq (i := 1) (j := 3) (by decide)) (X := 2) (Y := 6) (d := 1)
      (by norm_num) (by rw [inner3]; norm_num [baumgT2N]) (by rw [inner3]; norm_num [baumgT2N])
      (by rw [inner3]; norm_num [baumgT2N]) (by norm_num)]
    rw [div_sqrt_of (t := √3 / 6) (T := 1 / 12) (by norm_num) (by norm_num) (by rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num) (by norm_num) (by nlinarith [Real.sqrt_nonneg 2, Real.sqrt_nonneg 3, Real.sqrt_nonneg 6])]
  have t03 : theta (cone baumgT2N ({0, 3}ᶜ : Set (Fin 4))) = (Submodule.Quotient.mk (Real.arccos (0)) : Angle) := by
    rw [theta_pair_of_gram baumgT2N (compl_pair_eq (i := 1) (j := 2) (by decide)) (X := 2) (Y := 8) (d := 0)
      (by norm_num) (by rw [inner3]; norm_num [baumgT2N]) (by rw [inner3]; norm_num [baumgT2N])
      (by rw [inner3]; norm_num [baumgT2N]) (by norm_num)]
    rw [div_sqrt_of (t := 0) (T := 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  rw [arccos_ratPi (0) (1 / 2) (by norm_num) (by norm_num) cos_rat_1_2, mk_ratPi] at t03
  have t12 : theta (cone baumgT2N ({1, 2}ᶜ : Set (Fin 4))) = (Submodule.Quotient.mk (Real.arccos (-(√3 / 6))) : Angle) := by
    rw [theta_pair_of_gram baumgT2N (compl_pair_eq (i := 0) (j := 3) (by decide)) (X := 2) (Y := 6) (d := -1)
      (by norm_num) (by rw [inner3]; norm_num [baumgT2N]) (by rw [inner3]; norm_num [baumgT2N])
      (by rw [inner3]; norm_num [baumgT2N]) (by norm_num)]
    rw [div_sqrt_of (t := -(√3 / 6)) (T := 1 / 12) (by norm_num) (by norm_num) (by rw [neg_sq, div_pow, Real.sq_sqrt (by norm_num)]; norm_num) (by norm_num) (by nlinarith [Real.sqrt_nonneg 2, Real.sqrt_nonneg 3, Real.sqrt_nonneg 6])]
  have t13 : theta (cone baumgT2N ({1, 3}ᶜ : Set (Fin 4))) = (Submodule.Quotient.mk (Real.arccos (1 / 2)) : Angle) := by
    rw [theta_pair_of_gram baumgT2N (compl_pair_eq (i := 0) (j := 2) (by decide)) (X := 2) (Y := 8) (d := 2)
      (by norm_num) (by rw [inner3]; norm_num [baumgT2N]) (by rw [inner3]; norm_num [baumgT2N])
      (by rw [inner3]; norm_num [baumgT2N]) (by norm_num)]
    rw [div_sqrt_of (t := 1 / 2) (T := 1 / 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  rw [arccos_ratPi (1 / 2) (1 / 3) (by norm_num) (by norm_num) cos_rat_1_3, mk_ratPi] at t13
  have t23 : theta (cone baumgT2N ({2, 3}ᶜ : Set (Fin 4))) = (Submodule.Quotient.mk (Real.arccos (1 / 2)) : Angle) := by
    rw [theta_pair_of_gram baumgT2N (compl_pair_eq (i := 0) (j := 1) (by decide)) (X := 2) (Y := 2) (d := 1)
      (by norm_num) (by rw [inner3]; norm_num [baumgT2N]) (by rw [inner3]; norm_num [baumgT2N])
      (by rw [inner3]; norm_num [baumgT2N]) (by norm_num)]
    rw [div_sqrt_of (t := 1 / 2) (T := 1 / 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  rw [arccos_ratPi (1 / 2) (1 / 3) (by norm_num) (by norm_num) cos_rat_1_3, mk_ratPi] at t23
  rw [t01, t02, t03, t12, t13, t23]
  simp only [TensorProduct.tmul_zero, add_zero, zero_add]
  rw [dist3 (baumgT2P 0) (baumgT2P 2) (d := √11 / 2) (by positivity) (by rw [show (√11 / 2) ^ 2 = 11 / 4 by rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num]; norm_num [baumgT2P])]
  rw [dist3 (baumgT2P 1) (baumgT2P 2) (d := √11 / 2) (by positivity) (by rw [show (√11 / 2) ^ 2 = 11 / 4 by rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num]; norm_num [baumgT2P])]
  rw [← TensorProduct.tmul_add, ← Submodule.Quotient.mk_add, baumgartnerT2_angles, mk_ratPi, TensorProduct.tmul_zero]
end GoldbergRevisited
