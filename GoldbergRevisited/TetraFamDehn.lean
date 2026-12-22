module

public import GoldbergRevisited.TetraDehn

@[expose] public section

/-!
# The Dehn invariant of every member of Goldberg's three families is zero

For each family the tetrahedron is given by its corners, its outward face normals (scaled by `1/√3`) and its
barycentric weights (`IsTetraData`), for every `s` with `s² = 3` (then `s = √3`) and `ai = 1/a`; every polynomial
identity is closed by `linear_combination` with cofactors of `s² - 3` and `a · ai - 1` (computed by
`scripts/emit_fam_dehn.py`). The Dehn invariant is the sum over the six edges (`IsTetraData.dehnSet_eq`); the angle
class of each edge comes from the Gram numbers of its two face normals (`theta_pair_of_gram`). With
`E = 3a²/(4a² + 1)` (`= cos² α`, Goldberg's `sin α = b/c`):

* first family: `π/2` at `AC`, `BD`; `π/3` at `AD`; `arccos √E` at `AB`, `CD` and `arccos (1 - 2E) = π - 2α` at
  `BC`, three edges of length `b = √(a² + 1)` with angles adding to `π`;
* second family: `π/2` at `AC`, `π/3` at `AG`; at `AB`, `BC` (length `b`) the angles `arccos √E` and
  `arccos √(1 - E)` add to `π/2`; at `BG`, `CG` (length `√(a²/4 + 1)`) the angles add to `π`;
* third family: `π/6` at `AD`, `π/2` at `BD`; `arccos √E` at `AB` (length `b`) and `π - 2α` at `BH` (length `b/2`),
  so that `b ⊗ α + (b/2) ⊗ (π - 2α) = b ⊗ π/2`; at `AH`, `DH` (equal lengths) the angles add to `π`.

Every term of the invariant therefore vanishes in `ℝ ⊗[ℚ] (ℝ / ℚπ)`. (By Debrunner's theorem this also follows
from the space-filling of Theorem 1; here it is proved directly.)
-/

namespace GoldbergRevisited

open scoped Real
open DehnCanon.Library (dehnSet sol theta cone IsTetraData Angle ratPi compl_pair_eq theta_pair_of_gram
  sum_tetPairs dist3 DehnSpace)

theorem arccos_dbl (E : ℝ) (h0 : 0 ≤ E) (h1 : E ≤ 1) :
    Real.arccos (√E) + Real.arccos (1 - 2 * E) + Real.arccos (√E) = ((1 : ℚ) : ℝ) * π := by
  have hs0 := Real.sqrt_nonneg E
  have hs1 : √E ≤ 1 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt h1
  have hθ0 := Real.arccos_nonneg (√E)
  have hθ1 : Real.arccos (√E) ≤ π / 2 := Real.arccos_le_pi_div_two.2 hs0
  have h2 : Real.cos (2 * Real.arccos (√E)) = 2 * E - 1 := by
    rw [Real.cos_two_mul, Real.cos_arccos (by linarith) hs1, Real.sq_sqrt h0]
  have e : Real.arccos (1 - 2 * E) = π - 2 * Real.arccos (√E) := by
    rw [show 1 - 2 * E = -(2 * E - 1) by ring, Real.arccos_neg, ← h2,
      Real.arccos_cos (by linarith) (by linarith)]
  rw [e]; push_cast; ring

theorem arccos_compl (E F : ℝ) (hE : 0 ≤ E) (hF : 0 ≤ F) (h : E + F = 1) :
    Real.arccos (√E) + Real.arccos (√F) = ((1 / 2 : ℚ) : ℝ) * π := by
  have hs0 := Real.sqrt_nonneg E
  have hθ0 := Real.arccos_nonneg (√E)
  have hθ1 : Real.arccos (√E) ≤ π / 2 := Real.arccos_le_pi_div_two.2 hs0
  have hc : Real.cos (π / 2 - Real.arccos (√E)) = √F := by
    rw [Real.cos_pi_div_two_sub, Real.sin_arccos, Real.sq_sqrt hE, show 1 - E = F by linarith]
  have e : Real.arccos (√F) = π / 2 - Real.arccos (√E) := by
    rw [← hc, Real.arccos_cos (by linarith) (by linarith [Real.pi_pos])]
  rw [e]; push_cast; ring

theorem arccos_negpair (u : ℝ) : Real.arccos (-u) + Real.arccos u = ((1 : ℚ) : ℝ) * π := by
  rw [Real.arccos_neg]; push_cast; ring

theorem half_tmul (x y : ℝ) :
    (x / 2) ⊗ₜ[ℚ] (Submodule.Quotient.mk y : Angle) = x ⊗ₜ[ℚ] (Submodule.Quotient.mk (y / 2) : Angle) := by
  have e1 : x / 2 = (1 / 2 : ℚ) • x := by rw [Rat.smul_def]; push_cast; ring
  have e2 : y / 2 = (1 / 2 : ℚ) • y := by rw [Rat.smul_def]; push_cast; ring
  rw [e1, e2, TensorProduct.smul_tmul, Submodule.Quotient.mk_smul]

theorem E_le_one (a : ℝ) : 3 * a ^ 2 / (4 * a ^ 2 + 1) ≤ 1 := by
  rw [div_le_one (by positivity)]; nlinarith [sq_nonneg a]

theorem fam1_close (a : ℝ) (_ha : 0 < a) :
    √(a ^ 2 + 1) ⊗ₜ[ℚ] (Submodule.Quotient.mk (Real.arccos (√(3 * a ^ 2 / (4 * a ^ 2 + 1)))) : Angle) +
      √(a ^ 2 + 1) ⊗ₜ[ℚ] (Submodule.Quotient.mk (Real.arccos (1 - 2 * (3 * a ^ 2 / (4 * a ^ 2 + 1)))) : Angle) +
      √(a ^ 2 + 1) ⊗ₜ[ℚ] (Submodule.Quotient.mk (Real.arccos (√(3 * a ^ 2 / (4 * a ^ 2 + 1)))) : Angle) = 0 := by
  rw [← TensorProduct.tmul_add, ← TensorProduct.tmul_add, ← Submodule.Quotient.mk_add,
    ← Submodule.Quotient.mk_add, arccos_dbl _ (by positivity) (E_le_one a), mk_ratPi, TensorProduct.tmul_zero]

theorem fam2_close (a : ℝ) (_ha : 0 < a) :
    √(a ^ 2 + 1) ⊗ₜ[ℚ] (Submodule.Quotient.mk (Real.arccos (√(3 * a ^ 2 / (4 * a ^ 2 + 1)))) : Angle) +
      √(a ^ 2 + 1) ⊗ₜ[ℚ] (Submodule.Quotient.mk (Real.arccos (√((a ^ 2 + 1) / (4 * a ^ 2 + 1)))) : Angle) +
      √(a ^ 2 / 4 + 1) ⊗ₜ[ℚ]
        (Submodule.Quotient.mk (Real.arccos (-√(3 * a ^ 2 / (4 * (a ^ 2 + 1))))) : Angle) +
      √(a ^ 2 / 4 + 1) ⊗ₜ[ℚ]
        (Submodule.Quotient.mk (Real.arccos (√(3 * a ^ 2 / (4 * (a ^ 2 + 1))))) : Angle) = 0 := by
  have q1 : (4 * a ^ 2 + 1) ≠ 0 := by positivity
  rw [add_assoc, ← TensorProduct.tmul_add, ← TensorProduct.tmul_add, ← Submodule.Quotient.mk_add,
    ← Submodule.Quotient.mk_add, arccos_compl _ _ (by positivity) (by positivity) (by field_simp; ring),
    arccos_negpair, mk_ratPi, mk_ratPi, TensorProduct.tmul_zero, TensorProduct.tmul_zero, add_zero]

theorem fam3_close (a : ℝ) (_ha : 0 < a) :
    √(a ^ 2 + 1) ⊗ₜ[ℚ] (Submodule.Quotient.mk (Real.arccos (√(3 * a ^ 2 / (4 * a ^ 2 + 1)))) : Angle) +
      √(9 * a ^ 2 / 4 + 3 / 4) ⊗ₜ[ℚ]
        (Submodule.Quotient.mk (Real.arccos (-√(a ^ 2 / (4 * a ^ 2 + 1)))) : Angle) +
      (√(a ^ 2 + 1) / 2) ⊗ₜ[ℚ]
        (Submodule.Quotient.mk (Real.arccos (1 - 2 * (3 * a ^ 2 / (4 * a ^ 2 + 1)))) : Angle) +
      √(9 * a ^ 2 / 4 + 3 / 4) ⊗ₜ[ℚ]
        (Submodule.Quotient.mk (Real.arccos (√(a ^ 2 / (4 * a ^ 2 + 1)))) : Angle) = 0 := by
  rw [half_tmul, show ∀ p q r t : DehnSpace, p + q + r + t = (p + r) + (q + t) from fun p q r t => by abel,
    ← TensorProduct.tmul_add, ← TensorProduct.tmul_add, ← Submodule.Quotient.mk_add,
    ← Submodule.Quotient.mk_add, arccos_negpair]
  have h := arccos_dbl (3 * a ^ 2 / (4 * a ^ 2 + 1)) (by positivity) (E_le_one a)
  have e : Real.arccos (√(3 * a ^ 2 / (4 * a ^ 2 + 1))) +
      Real.arccos (1 - 2 * (3 * a ^ 2 / (4 * a ^ 2 + 1))) / 2 = ((1 / 2 : ℚ) : ℝ) * π := by
    push_cast at h ⊢; linarith
  rw [e, mk_ratPi, mk_ratPi, TensorProduct.tmul_zero, TensorProduct.tmul_zero, add_zero]

/-! ## goldbergTetra1 -/

noncomputable def g1P (a s : ℝ) : Fin 4 → Space := ![!₂[(0), (0), (0)], !₂[(1), (0), (a)], !₂[(1/2), (s/2), (2*a)], !₂[(0), (0), (3*a)]]
noncomputable def g1N (a s : ℝ) : Fin 4 → Space := ![!₂[(a), (0), (1/2)], !₂[(-3*a/2), (a*s/2), (0)], !₂[(0), (-a*s), (0)], !₂[(a/2), (a*s/2), (-1/2)]]
noncomputable def g1B (a s : ℝ) : Fin 4 → ℝ := ![(3*a/2), (0), (0), (0)]
noncomputable def g1W (ai : ℝ) : Fin 4 → ℝ := ![(2*ai/3), (2*ai/3), (2*ai/3), (2*ai/3)]

theorem g1_tetra (a ai s : ℝ) (hs : s ^ 2 = 3) (hai : a * ai = 1) (hpos : 0 < ai) :
    IsTetraData (g1N a s) (g1P a s) (g1B a s) (g1W ai) where
  w_pos m := by fin_cases m <;> simp [g1W] <;> positivity
  delta m k := by
    fin_cases m <;> fin_cases k
    · rw [ite_eq_left_iff.mpr (fun h => absurd rfl h)]
      simp only [g1N, g1P, g1B, g1W, inner3, Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.toLp_apply, Fin.isValue]
      linear_combination (1) * hai
    · rw [ite_eq_right_iff.mpr (fun h => absurd h (by decide))]
      simp only [g1N, g1P, g1B, g1W, inner3, Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.toLp_apply, Fin.isValue]
      linear_combination 0
    · rw [ite_eq_right_iff.mpr (fun h => absurd h (by decide))]
      simp only [g1N, g1P, g1B, g1W, inner3, Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.toLp_apply, Fin.isValue]
      linear_combination 0
    · rw [ite_eq_right_iff.mpr (fun h => absurd h (by decide))]
      simp only [g1N, g1P, g1B, g1W, inner3, Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.toLp_apply, Fin.isValue]
      linear_combination 0
    · rw [ite_eq_right_iff.mpr (fun h => absurd h (by decide))]
      simp only [g1N, g1P, g1B, g1W, inner3, Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.toLp_apply, Fin.isValue]
      linear_combination 0
    · rw [ite_eq_left_iff.mpr (fun h => absurd rfl h)]
      simp only [g1N, g1P, g1B, g1W, inner3, Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.toLp_apply, Fin.isValue]
      linear_combination (1) * hai
    · rw [ite_eq_right_iff.mpr (fun h => absurd h (by decide))]
      simp only [g1N, g1P, g1B, g1W, inner3, Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.toLp_apply, Fin.isValue]
      linear_combination (-a*ai/6) * hs
    · rw [ite_eq_right_iff.mpr (fun h => absurd h (by decide))]
      simp only [g1N, g1P, g1B, g1W, inner3, Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.toLp_apply, Fin.isValue]
      linear_combination 0
    · rw [ite_eq_right_iff.mpr (fun h => absurd h (by decide))]
      simp only [g1N, g1P, g1B, g1W, inner3, Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.toLp_apply, Fin.isValue]
      linear_combination 0
    · rw [ite_eq_right_iff.mpr (fun h => absurd h (by decide))]
      simp only [g1N, g1P, g1B, g1W, inner3, Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.toLp_apply, Fin.isValue]
      linear_combination 0
    · rw [ite_eq_left_iff.mpr (fun h => absurd rfl h)]
      simp only [g1N, g1P, g1B, g1W, inner3, Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.toLp_apply, Fin.isValue]
      linear_combination (a*ai/3) * hs + (1) * hai
    · rw [ite_eq_right_iff.mpr (fun h => absurd h (by decide))]
      simp only [g1N, g1P, g1B, g1W, inner3, Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.toLp_apply, Fin.isValue]
      linear_combination 0
    · rw [ite_eq_right_iff.mpr (fun h => absurd h (by decide))]
      simp only [g1N, g1P, g1B, g1W, inner3, Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.toLp_apply, Fin.isValue]
      linear_combination 0
    · rw [ite_eq_right_iff.mpr (fun h => absurd h (by decide))]
      simp only [g1N, g1P, g1B, g1W, inner3, Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.toLp_apply, Fin.isValue]
      linear_combination 0
    · rw [ite_eq_right_iff.mpr (fun h => absurd h (by decide))]
      simp only [g1N, g1P, g1B, g1W, inner3, Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.toLp_apply, Fin.isValue]
      linear_combination (-a*ai/6) * hs
    · rw [ite_eq_left_iff.mpr (fun h => absurd rfl h)]
      simp only [g1N, g1P, g1B, g1W, inner3, Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.toLp_apply, Fin.isValue]
      linear_combination (1) * hai
  sum_one x := by
    simp only [g1N, g1P, g1B, g1W, inner3, Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.toLp_apply, Fin.isValue]
    linear_combination (1) * hai
  rebuild x := by
    ext i
    fin_cases i
    · simp only [Fin.sum_univ_four, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      simp only [g1N, g1P, g1B, g1W, inner3, Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.toLp_apply, Fin.isValue]
      linear_combination (x 0) * hai
    · simp only [Fin.sum_univ_four, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      simp only [g1N, g1P, g1B, g1W, inner3, Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.toLp_apply, Fin.isValue]
      linear_combination (a*ai*x 1/3) * hs + (x 1) * hai
    · simp only [Fin.sum_univ_four, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      simp only [g1N, g1P, g1B, g1W, inner3, Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.toLp_apply, Fin.isValue]
      linear_combination (x 2) * hai

theorem g1_dehn (a ai s : ℝ) (ha : 0 < a) (hs : s ^ 2 = 3) (hai : a * ai = 1) (hpos : 0 < ai) :
    dehnSet (sol (g1N a s) (g1B a s)) = 0 := by
  have hT := g1_tetra a ai s hs hai hpos
  have q1 : (4 * a ^ 2 + 1) ≠ 0 := by positivity
  have q2 : (a ^ 2 + 1) ≠ 0 := by positivity
  have q3 : 4 * (a ^ 2 + 1) ≠ 0 := by positivity
  rw [hT.dehnSet_eq, sum_tetPairs]
  dsimp only
  have t01 : theta (cone (g1N a s) ({0, 1}ᶜ : Set (Fin 4))) = (Submodule.Quotient.mk (Real.arccos (√(3 * a ^ 2 / (4 * a ^ 2 + 1)))) : Angle) := by
    rw [theta_pair_of_gram (g1N a s) (compl_pair_eq (i := 2) (j := 3) (by decide)) (X := (3*a^2)) (Y := (a^2 + 1/4)) (d := (3*a^2/2))
      (by positivity) (by rw [inner3]; simp only [g1N, g1P, g1B, g1W, inner3, Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.toLp_apply, Fin.isValue] <;> linear_combination (a^2) * hs)
      (by rw [inner3]; simp only [g1N, g1P, g1B, g1W, inner3, Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.toLp_apply, Fin.isValue] <;> linear_combination (a^2/4) * hs)
      (by rw [inner3]; simp only [g1N, g1P, g1B, g1W, inner3, Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.toLp_apply, Fin.isValue] <;> linear_combination (-a^2/2) * hs)
      (ne_of_gt (by nlinarith [pow_pos ha 2, pow_pos ha 4, pow_pos ha 6]))]
    rw [div_sqrt_of (t := √(3 * a ^ 2 / (4 * a ^ 2 + 1))) (T := 3 * a ^ 2 / (4 * a ^ 2 + 1)) (by positivity) (by positivity) (Real.sq_sqrt (by positivity)) (by field_simp <;> ring) (by positivity)]
  have t02 : theta (cone (g1N a s) ({0, 2}ᶜ : Set (Fin 4))) = (Submodule.Quotient.mk (Real.arccos (0)) : Angle) := by
    rw [theta_pair_of_gram (g1N a s) (compl_pair_eq (i := 1) (j := 3) (by decide)) (X := (3*a^2)) (Y := (a^2 + 1/4)) (d := (0))
      (by positivity) (by rw [inner3]; simp only [g1N, g1P, g1B, g1W, inner3, Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.toLp_apply, Fin.isValue] <;> linear_combination (a^2/4) * hs)
      (by rw [inner3]; simp only [g1N, g1P, g1B, g1W, inner3, Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.toLp_apply, Fin.isValue] <;> linear_combination (a^2/4) * hs)
      (by rw [inner3]; simp only [g1N, g1P, g1B, g1W, inner3, Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.toLp_apply, Fin.isValue] <;> linear_combination (a^2/4) * hs)
      (ne_of_gt (by nlinarith [pow_pos ha 2, pow_pos ha 4, pow_pos ha 6]))]
    rw [div_sqrt_of (t := 0) (T := 0) (by positivity) (by positivity) (by norm_num) (by field_simp <;> ring) (by positivity)]
  rw [arccos_ratPi (0) (1 / 2) (by norm_num) (by norm_num) cos_rat_1_2, mk_ratPi] at t02
  have t03 : theta (cone (g1N a s) ({0, 3}ᶜ : Set (Fin 4))) = (Submodule.Quotient.mk (Real.arccos (1 / 2)) : Angle) := by
    rw [theta_pair_of_gram (g1N a s) (compl_pair_eq (i := 1) (j := 2) (by decide)) (X := (3*a^2)) (Y := (3*a^2)) (d := (3*a^2/2))
      (by positivity) (by rw [inner3]; simp only [g1N, g1P, g1B, g1W, inner3, Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.toLp_apply, Fin.isValue] <;> linear_combination (a^2/4) * hs)
      (by rw [inner3]; simp only [g1N, g1P, g1B, g1W, inner3, Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.toLp_apply, Fin.isValue] <;> linear_combination (a^2) * hs)
      (by rw [inner3]; simp only [g1N, g1P, g1B, g1W, inner3, Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.toLp_apply, Fin.isValue] <;> linear_combination (-a^2/2) * hs)
      (ne_of_gt (by nlinarith [pow_pos ha 2, pow_pos ha 4, pow_pos ha 6]))]
    rw [div_sqrt_of (t := 1 / 2) (T := 1 / 4) (by positivity) (by positivity) (by norm_num) (by field_simp <;> ring) (by positivity)]
  rw [arccos_ratPi (1 / 2) (1 / 3) (by norm_num) (by norm_num) cos_rat_1_3, mk_ratPi] at t03
  have t12 : theta (cone (g1N a s) ({1, 2}ᶜ : Set (Fin 4))) = (Submodule.Quotient.mk (Real.arccos (1 - 2 * (3 * a ^ 2 / (4 * a ^ 2 + 1)))) : Angle) := by
    rw [theta_pair_of_gram (g1N a s) (compl_pair_eq (i := 0) (j := 3) (by decide)) (X := (a^2 + 1/4)) (Y := (a^2 + 1/4)) (d := (1/4 - a^2/2))
      (by positivity) (by rw [inner3]; simp only [g1N, g1P, g1B, g1W, inner3, Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.toLp_apply, Fin.isValue] <;> linear_combination 0)
      (by rw [inner3]; simp only [g1N, g1P, g1B, g1W, inner3, Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.toLp_apply, Fin.isValue] <;> linear_combination (a^2/4) * hs)
      (by rw [inner3]; simp only [g1N, g1P, g1B, g1W, inner3, Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.toLp_apply, Fin.isValue] <;> linear_combination 0)
      (ne_of_gt (by nlinarith [pow_pos ha 2, pow_pos ha 4, pow_pos ha 6]))]
    rw [div_sqrt_of (t := 1 - 2 * (3 * a ^ 2 / (4 * a ^ 2 + 1))) (T := (1 - 2 * (3 * a ^ 2 / (4 * a ^ 2 + 1))) ^ 2) (by positivity) (by positivity) (by ring) (by field_simp <;> ring) (by rw [show (1/4 - a^2/2) * (1 - 2 * (3 * a ^ 2 / (4 * a ^ 2 + 1))) = ((2*a^2 - 1)^2/(4*(4*a^2 + 1))) by field_simp; ring]; positivity)]
  have t13 : theta (cone (g1N a s) ({1, 3}ᶜ : Set (Fin 4))) = (Submodule.Quotient.mk (Real.arccos (0)) : Angle) := by
    rw [theta_pair_of_gram (g1N a s) (compl_pair_eq (i := 0) (j := 2) (by decide)) (X := (a^2 + 1/4)) (Y := (3*a^2)) (d := (0))
      (by positivity) (by rw [inner3]; simp only [g1N, g1P, g1B, g1W, inner3, Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.toLp_apply, Fin.isValue] <;> linear_combination 0)
      (by rw [inner3]; simp only [g1N, g1P, g1B, g1W, inner3, Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.toLp_apply, Fin.isValue] <;> linear_combination (a^2) * hs)
      (by rw [inner3]; simp only [g1N, g1P, g1B, g1W, inner3, Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.toLp_apply, Fin.isValue] <;> linear_combination 0)
      (ne_of_gt (by nlinarith [pow_pos ha 2, pow_pos ha 4, pow_pos ha 6]))]
    rw [div_sqrt_of (t := 0) (T := 0) (by positivity) (by positivity) (by norm_num) (by field_simp <;> ring) (by positivity)]
  rw [arccos_ratPi (0) (1 / 2) (by norm_num) (by norm_num) cos_rat_1_2, mk_ratPi] at t13
  have t23 : theta (cone (g1N a s) ({2, 3}ᶜ : Set (Fin 4))) = (Submodule.Quotient.mk (Real.arccos (√(3 * a ^ 2 / (4 * a ^ 2 + 1)))) : Angle) := by
    rw [theta_pair_of_gram (g1N a s) (compl_pair_eq (i := 0) (j := 1) (by decide)) (X := (a^2 + 1/4)) (Y := (3*a^2)) (d := (3*a^2/2))
      (by positivity) (by rw [inner3]; simp only [g1N, g1P, g1B, g1W, inner3, Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.toLp_apply, Fin.isValue] <;> linear_combination 0)
      (by rw [inner3]; simp only [g1N, g1P, g1B, g1W, inner3, Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.toLp_apply, Fin.isValue] <;> linear_combination (a^2/4) * hs)
      (by rw [inner3]; simp only [g1N, g1P, g1B, g1W, inner3, Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.toLp_apply, Fin.isValue] <;> linear_combination 0)
      (ne_of_gt (by nlinarith [pow_pos ha 2, pow_pos ha 4, pow_pos ha 6]))]
    rw [div_sqrt_of (t := √(3 * a ^ 2 / (4 * a ^ 2 + 1))) (T := 3 * a ^ 2 / (4 * a ^ 2 + 1)) (by positivity) (by positivity) (Real.sq_sqrt (by positivity)) (by field_simp <;> ring) (by positivity)]
  rw [t01, t02, t03, t12, t13, t23]
  simp only [TensorProduct.tmul_zero, add_zero, zero_add]
  rw [dist3 (g1P a s 0) (g1P a s 1) (d := √(a ^ 2 + 1)) (by positivity)
    (by rw [show (√(a ^ 2 + 1)) ^ 2 = a ^ 2 + 1 from Real.sq_sqrt (by positivity)]; simp only [g1N, g1P, g1B, g1W, inner3, Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.toLp_apply, Fin.isValue] <;> linear_combination 0)]
  rw [dist3 (g1P a s 1) (g1P a s 2) (d := √(a ^ 2 + 1)) (by positivity)
    (by rw [show (√(a ^ 2 + 1)) ^ 2 = a ^ 2 + 1 from Real.sq_sqrt (by positivity)]; simp only [g1N, g1P, g1B, g1W, inner3, Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.toLp_apply, Fin.isValue] <;> linear_combination (1/4) * hs)]
  rw [dist3 (g1P a s 2) (g1P a s 3) (d := √(a ^ 2 + 1)) (by positivity)
    (by rw [show (√(a ^ 2 + 1)) ^ 2 = a ^ 2 + 1 from Real.sq_sqrt (by positivity)]; simp only [g1N, g1P, g1B, g1W, inner3, Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.toLp_apply, Fin.isValue] <;> linear_combination (1/4) * hs)]
  exact fam1_close a ha

/-! ## goldbergTetra2 -/

noncomputable def g2P (a s : ℝ) : Fin 4 → Space := ![!₂[(0), (0), (0)], !₂[(1), (0), (a)], !₂[(1/2), (s/2), (2*a)], !₂[(0), (0), (3*a/2)]]
noncomputable def g2N (a s : ℝ) : Fin 4 → Space := ![!₂[(a/4), (-a*s/4), (1/2)], !₂[(-3*a/4), (a*s/4), (0)], !₂[(0), (-a*s/2), (0)], !₂[(a/2), (a*s/2), (-1/2)]]
noncomputable def g2B (a s : ℝ) : Fin 4 → ℝ := ![(3*a/4), (0), (0), (0)]
noncomputable def g2W (ai : ℝ) : Fin 4 → ℝ := ![(4*ai/3), (4*ai/3), (4*ai/3), (4*ai/3)]

theorem g2_tetra (a ai s : ℝ) (hs : s ^ 2 = 3) (hai : a * ai = 1) (hpos : 0 < ai) :
    IsTetraData (g2N a s) (g2P a s) (g2B a s) (g2W ai) where
  w_pos m := by fin_cases m <;> simp [g2W] <;> positivity
  delta m k := by
    fin_cases m <;> fin_cases k
    · rw [ite_eq_left_iff.mpr (fun h => absurd rfl h)]
      simp only [g2N, g2P, g2B, g2W, inner3, Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.toLp_apply, Fin.isValue]
      linear_combination (1) * hai
    · rw [ite_eq_right_iff.mpr (fun h => absurd h (by decide))]
      simp only [g2N, g2P, g2B, g2W, inner3, Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.toLp_apply, Fin.isValue]
      linear_combination 0
    · rw [ite_eq_right_iff.mpr (fun h => absurd h (by decide))]
      simp only [g2N, g2P, g2B, g2W, inner3, Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.toLp_apply, Fin.isValue]
      linear_combination (a*ai/6) * hs
    · rw [ite_eq_right_iff.mpr (fun h => absurd h (by decide))]
      simp only [g2N, g2P, g2B, g2W, inner3, Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.toLp_apply, Fin.isValue]
      linear_combination 0
    · rw [ite_eq_right_iff.mpr (fun h => absurd h (by decide))]
      simp only [g2N, g2P, g2B, g2W, inner3, Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.toLp_apply, Fin.isValue]
      linear_combination 0
    · rw [ite_eq_left_iff.mpr (fun h => absurd rfl h)]
      simp only [g2N, g2P, g2B, g2W, inner3, Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.toLp_apply, Fin.isValue]
      linear_combination (1) * hai
    · rw [ite_eq_right_iff.mpr (fun h => absurd h (by decide))]
      simp only [g2N, g2P, g2B, g2W, inner3, Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.toLp_apply, Fin.isValue]
      linear_combination (-a*ai/6) * hs
    · rw [ite_eq_right_iff.mpr (fun h => absurd h (by decide))]
      simp only [g2N, g2P, g2B, g2W, inner3, Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.toLp_apply, Fin.isValue]
      linear_combination 0
    · rw [ite_eq_right_iff.mpr (fun h => absurd h (by decide))]
      simp only [g2N, g2P, g2B, g2W, inner3, Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.toLp_apply, Fin.isValue]
      linear_combination 0
    · rw [ite_eq_right_iff.mpr (fun h => absurd h (by decide))]
      simp only [g2N, g2P, g2B, g2W, inner3, Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.toLp_apply, Fin.isValue]
      linear_combination 0
    · rw [ite_eq_left_iff.mpr (fun h => absurd rfl h)]
      simp only [g2N, g2P, g2B, g2W, inner3, Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.toLp_apply, Fin.isValue]
      linear_combination (a*ai/3) * hs + (1) * hai
    · rw [ite_eq_right_iff.mpr (fun h => absurd h (by decide))]
      simp only [g2N, g2P, g2B, g2W, inner3, Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.toLp_apply, Fin.isValue]
      linear_combination 0
    · rw [ite_eq_right_iff.mpr (fun h => absurd h (by decide))]
      simp only [g2N, g2P, g2B, g2W, inner3, Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.toLp_apply, Fin.isValue]
      linear_combination 0
    · rw [ite_eq_right_iff.mpr (fun h => absurd h (by decide))]
      simp only [g2N, g2P, g2B, g2W, inner3, Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.toLp_apply, Fin.isValue]
      linear_combination 0
    · rw [ite_eq_right_iff.mpr (fun h => absurd h (by decide))]
      simp only [g2N, g2P, g2B, g2W, inner3, Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.toLp_apply, Fin.isValue]
      linear_combination (-a*ai/3) * hs
    · rw [ite_eq_left_iff.mpr (fun h => absurd rfl h)]
      simp only [g2N, g2P, g2B, g2W, inner3, Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.toLp_apply, Fin.isValue]
      linear_combination (1) * hai
  sum_one x := by
    simp only [g2N, g2P, g2B, g2W, inner3, Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.toLp_apply, Fin.isValue]
    linear_combination (1) * hai
  rebuild x := by
    ext i
    fin_cases i
    · simp only [Fin.sum_univ_four, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      simp only [g2N, g2P, g2B, g2W, inner3, Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.toLp_apply, Fin.isValue]
      linear_combination (x 0) * hai
    · simp only [Fin.sum_univ_four, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      simp only [g2N, g2P, g2B, g2W, inner3, Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.toLp_apply, Fin.isValue]
      linear_combination (a*ai*x 1/3) * hs + (x 1) * hai
    · simp only [Fin.sum_univ_four, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      simp only [g2N, g2P, g2B, g2W, inner3, Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.toLp_apply, Fin.isValue]
      linear_combination (x 2) * hai

theorem g2_dehn (a ai s : ℝ) (ha : 0 < a) (hs : s ^ 2 = 3) (hai : a * ai = 1) (hpos : 0 < ai) :
    dehnSet (sol (g2N a s) (g2B a s)) = 0 := by
  have hT := g2_tetra a ai s hs hai hpos
  have q1 : (4 * a ^ 2 + 1) ≠ 0 := by positivity
  have q2 : (a ^ 2 + 1) ≠ 0 := by positivity
  have q3 : 4 * (a ^ 2 + 1) ≠ 0 := by positivity
  rw [hT.dehnSet_eq, sum_tetPairs]
  dsimp only
  have t01 : theta (cone (g2N a s) ({0, 1}ᶜ : Set (Fin 4))) = (Submodule.Quotient.mk (Real.arccos (√(3 * a ^ 2 / (4 * a ^ 2 + 1)))) : Angle) := by
    rw [theta_pair_of_gram (g2N a s) (compl_pair_eq (i := 2) (j := 3) (by decide)) (X := (3*a^2/4)) (Y := (a^2 + 1/4)) (d := (3*a^2/4))
      (by positivity) (by rw [inner3]; simp only [g2N, g2P, g2B, g2W, inner3, Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.toLp_apply, Fin.isValue] <;> linear_combination (a^2/4) * hs)
      (by rw [inner3]; simp only [g2N, g2P, g2B, g2W, inner3, Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.toLp_apply, Fin.isValue] <;> linear_combination (a^2/4) * hs)
      (by rw [inner3]; simp only [g2N, g2P, g2B, g2W, inner3, Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.toLp_apply, Fin.isValue] <;> linear_combination (-a^2/4) * hs)
      (ne_of_gt (by nlinarith [pow_pos ha 2, pow_pos ha 4, pow_pos ha 6]))]
    rw [div_sqrt_of (t := √(3 * a ^ 2 / (4 * a ^ 2 + 1))) (T := 3 * a ^ 2 / (4 * a ^ 2 + 1)) (by positivity) (by positivity) (Real.sq_sqrt (by positivity)) (by field_simp <;> ring) (by positivity)]
  have t02 : theta (cone (g2N a s) ({0, 2}ᶜ : Set (Fin 4))) = (Submodule.Quotient.mk (Real.arccos (0)) : Angle) := by
    rw [theta_pair_of_gram (g2N a s) (compl_pair_eq (i := 1) (j := 3) (by decide)) (X := (3*a^2/4)) (Y := (a^2 + 1/4)) (d := (0))
      (by positivity) (by rw [inner3]; simp only [g2N, g2P, g2B, g2W, inner3, Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.toLp_apply, Fin.isValue] <;> linear_combination (a^2/16) * hs)
      (by rw [inner3]; simp only [g2N, g2P, g2B, g2W, inner3, Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.toLp_apply, Fin.isValue] <;> linear_combination (a^2/4) * hs)
      (by rw [inner3]; simp only [g2N, g2P, g2B, g2W, inner3, Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.toLp_apply, Fin.isValue] <;> linear_combination (a^2/8) * hs)
      (ne_of_gt (by nlinarith [pow_pos ha 2, pow_pos ha 4, pow_pos ha 6]))]
    rw [div_sqrt_of (t := 0) (T := 0) (by positivity) (by positivity) (by norm_num) (by field_simp <;> ring) (by positivity)]
  rw [arccos_ratPi (0) (1 / 2) (by norm_num) (by norm_num) cos_rat_1_2, mk_ratPi] at t02
  have t03 : theta (cone (g2N a s) ({0, 3}ᶜ : Set (Fin 4))) = (Submodule.Quotient.mk (Real.arccos (1 / 2)) : Angle) := by
    rw [theta_pair_of_gram (g2N a s) (compl_pair_eq (i := 1) (j := 2) (by decide)) (X := (3*a^2/4)) (Y := (3*a^2/4)) (d := (3*a^2/8))
      (by positivity) (by rw [inner3]; simp only [g2N, g2P, g2B, g2W, inner3, Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.toLp_apply, Fin.isValue] <;> linear_combination (a^2/16) * hs)
      (by rw [inner3]; simp only [g2N, g2P, g2B, g2W, inner3, Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.toLp_apply, Fin.isValue] <;> linear_combination (a^2/4) * hs)
      (by rw [inner3]; simp only [g2N, g2P, g2B, g2W, inner3, Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.toLp_apply, Fin.isValue] <;> linear_combination (-a^2/8) * hs)
      (ne_of_gt (by nlinarith [pow_pos ha 2, pow_pos ha 4, pow_pos ha 6]))]
    rw [div_sqrt_of (t := 1 / 2) (T := 1 / 4) (by positivity) (by positivity) (by norm_num) (by field_simp <;> ring) (by positivity)]
  rw [arccos_ratPi (1 / 2) (1 / 3) (by norm_num) (by norm_num) cos_rat_1_3, mk_ratPi] at t03
  have t12 : theta (cone (g2N a s) ({1, 2}ᶜ : Set (Fin 4))) = (Submodule.Quotient.mk (Real.arccos (√((a ^ 2 + 1) / (4 * a ^ 2 + 1)))) : Angle) := by
    rw [theta_pair_of_gram (g2N a s) (compl_pair_eq (i := 0) (j := 3) (by decide)) (X := (a^2/4 + 1/4)) (Y := (a^2 + 1/4)) (d := (a^2/4 + 1/4))
      (by positivity) (by rw [inner3]; simp only [g2N, g2P, g2B, g2W, inner3, Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.toLp_apply, Fin.isValue] <;> linear_combination (a^2/16) * hs)
      (by rw [inner3]; simp only [g2N, g2P, g2B, g2W, inner3, Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.toLp_apply, Fin.isValue] <;> linear_combination (a^2/4) * hs)
      (by rw [inner3]; simp only [g2N, g2P, g2B, g2W, inner3, Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.toLp_apply, Fin.isValue] <;> linear_combination (-a^2/8) * hs)
      (ne_of_gt (by nlinarith [pow_pos ha 2, pow_pos ha 4, pow_pos ha 6]))]
    rw [div_sqrt_of (t := √((a ^ 2 + 1) / (4 * a ^ 2 + 1))) (T := (a ^ 2 + 1) / (4 * a ^ 2 + 1)) (by positivity) (by positivity) (Real.sq_sqrt (by positivity)) (by field_simp <;> ring) (by positivity)]
  have t13 : theta (cone (g2N a s) ({1, 3}ᶜ : Set (Fin 4))) = (Submodule.Quotient.mk (Real.arccos (-√(3 * a ^ 2 / (4 * (a ^ 2 + 1))))) : Angle) := by
    rw [theta_pair_of_gram (g2N a s) (compl_pair_eq (i := 0) (j := 2) (by decide)) (X := (a^2/4 + 1/4)) (Y := (3*a^2/4)) (d := (-3*a^2/8))
      (by positivity) (by rw [inner3]; simp only [g2N, g2P, g2B, g2W, inner3, Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.toLp_apply, Fin.isValue] <;> linear_combination (a^2/16) * hs)
      (by rw [inner3]; simp only [g2N, g2P, g2B, g2W, inner3, Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.toLp_apply, Fin.isValue] <;> linear_combination (a^2/4) * hs)
      (by rw [inner3]; simp only [g2N, g2P, g2B, g2W, inner3, Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.toLp_apply, Fin.isValue] <;> linear_combination (a^2/8) * hs)
      (ne_of_gt (by nlinarith [pow_pos ha 2, pow_pos ha 4, pow_pos ha 6]))]
    rw [div_sqrt_of (t := -√(3 * a ^ 2 / (4 * (a ^ 2 + 1)))) (T := 3 * a ^ 2 / (4 * (a ^ 2 + 1))) (by positivity) (by positivity) (by rw [neg_sq, Real.sq_sqrt (by positivity)]) (by field_simp <;> ring) (by have hu := Real.sqrt_nonneg (3 * a ^ 2 / (4 * (a ^ 2 + 1))); nlinarith [mul_nonneg (sq_nonneg a) hu, sq_nonneg a])]
  have t23 : theta (cone (g2N a s) ({2, 3}ᶜ : Set (Fin 4))) = (Submodule.Quotient.mk (Real.arccos (√(3 * a ^ 2 / (4 * (a ^ 2 + 1))))) : Angle) := by
    rw [theta_pair_of_gram (g2N a s) (compl_pair_eq (i := 0) (j := 1) (by decide)) (X := (a^2/4 + 1/4)) (Y := (3*a^2/4)) (d := (3*a^2/8))
      (by positivity) (by rw [inner3]; simp only [g2N, g2P, g2B, g2W, inner3, Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.toLp_apply, Fin.isValue] <;> linear_combination (a^2/16) * hs)
      (by rw [inner3]; simp only [g2N, g2P, g2B, g2W, inner3, Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.toLp_apply, Fin.isValue] <;> linear_combination (a^2/16) * hs)
      (by rw [inner3]; simp only [g2N, g2P, g2B, g2W, inner3, Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.toLp_apply, Fin.isValue] <;> linear_combination (-a^2/16) * hs)
      (ne_of_gt (by nlinarith [pow_pos ha 2, pow_pos ha 4, pow_pos ha 6]))]
    rw [div_sqrt_of (t := √(3 * a ^ 2 / (4 * (a ^ 2 + 1)))) (T := 3 * a ^ 2 / (4 * (a ^ 2 + 1))) (by positivity) (by positivity) (Real.sq_sqrt (by positivity)) (by field_simp <;> ring) (by positivity)]
  rw [t01, t02, t03, t12, t13, t23]
  simp only [TensorProduct.tmul_zero, add_zero, zero_add]
  rw [dist3 (g2P a s 0) (g2P a s 1) (d := √(a ^ 2 + 1)) (by positivity)
    (by rw [show (√(a ^ 2 + 1)) ^ 2 = a ^ 2 + 1 from Real.sq_sqrt (by positivity)]; simp only [g2N, g2P, g2B, g2W, inner3, Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.toLp_apply, Fin.isValue] <;> linear_combination 0)]
  rw [dist3 (g2P a s 1) (g2P a s 2) (d := √(a ^ 2 + 1)) (by positivity)
    (by rw [show (√(a ^ 2 + 1)) ^ 2 = a ^ 2 + 1 from Real.sq_sqrt (by positivity)]; simp only [g2N, g2P, g2B, g2W, inner3, Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.toLp_apply, Fin.isValue] <;> linear_combination (1/4) * hs)]
  rw [dist3 (g2P a s 1) (g2P a s 3) (d := √(a ^ 2 / 4 + 1)) (by positivity)
    (by rw [show (√(a ^ 2 / 4 + 1)) ^ 2 = a ^ 2 / 4 + 1 from Real.sq_sqrt (by positivity)]; simp only [g2N, g2P, g2B, g2W, inner3, Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.toLp_apply, Fin.isValue] <;> linear_combination 0)]
  rw [dist3 (g2P a s 2) (g2P a s 3) (d := √(a ^ 2 / 4 + 1)) (by positivity)
    (by rw [show (√(a ^ 2 / 4 + 1)) ^ 2 = a ^ 2 / 4 + 1 from Real.sq_sqrt (by positivity)]; simp only [g2N, g2P, g2B, g2W, inner3, Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.toLp_apply, Fin.isValue] <;> linear_combination (1/4) * hs)]
  exact fam2_close a ha

/-! ## goldbergTetra3 -/

noncomputable def g3P (a s : ℝ) : Fin 4 → Space := ![!₂[(0), (0), (0)], !₂[(1), (0), (a)], !₂[(0), (0), (3*a)], !₂[(3/4), (s/4), (3*a/2)]]
noncomputable def g3N (a s : ℝ) : Fin 4 → Space := ![!₂[(a/2), (0), (1/4)], !₂[(-3*a/4), (3*a*s/4), (0)], !₂[(a/4), (a*s/4), (-1/4)], !₂[(0), (-a*s), (0)]]
noncomputable def g3B (a s : ℝ) : Fin 4 → ℝ := ![(3*a/4), (0), (0), (0)]
noncomputable def g3W (ai : ℝ) : Fin 4 → ℝ := ![(4*ai/3), (4*ai/3), (4*ai/3), (4*ai/3)]

theorem g3_tetra (a ai s : ℝ) (hs : s ^ 2 = 3) (hai : a * ai = 1) (hpos : 0 < ai) :
    IsTetraData (g3N a s) (g3P a s) (g3B a s) (g3W ai) where
  w_pos m := by fin_cases m <;> simp [g3W] <;> positivity
  delta m k := by
    fin_cases m <;> fin_cases k
    · rw [ite_eq_left_iff.mpr (fun h => absurd rfl h)]
      simp only [g3N, g3P, g3B, g3W, inner3, Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.toLp_apply, Fin.isValue]
      linear_combination (1) * hai
    · rw [ite_eq_right_iff.mpr (fun h => absurd h (by decide))]
      simp only [g3N, g3P, g3B, g3W, inner3, Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.toLp_apply, Fin.isValue]
      linear_combination 0
    · rw [ite_eq_right_iff.mpr (fun h => absurd h (by decide))]
      simp only [g3N, g3P, g3B, g3W, inner3, Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.toLp_apply, Fin.isValue]
      linear_combination 0
    · rw [ite_eq_right_iff.mpr (fun h => absurd h (by decide))]
      simp only [g3N, g3P, g3B, g3W, inner3, Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.toLp_apply, Fin.isValue]
      linear_combination 0
    · rw [ite_eq_right_iff.mpr (fun h => absurd h (by decide))]
      simp only [g3N, g3P, g3B, g3W, inner3, Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.toLp_apply, Fin.isValue]
      linear_combination 0
    · rw [ite_eq_left_iff.mpr (fun h => absurd rfl h)]
      simp only [g3N, g3P, g3B, g3W, inner3, Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.toLp_apply, Fin.isValue]
      linear_combination (1) * hai
    · rw [ite_eq_right_iff.mpr (fun h => absurd h (by decide))]
      simp only [g3N, g3P, g3B, g3W, inner3, Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.toLp_apply, Fin.isValue]
      linear_combination 0
    · rw [ite_eq_right_iff.mpr (fun h => absurd h (by decide))]
      simp only [g3N, g3P, g3B, g3W, inner3, Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.toLp_apply, Fin.isValue]
      linear_combination (-a*ai/4) * hs
    · rw [ite_eq_right_iff.mpr (fun h => absurd h (by decide))]
      simp only [g3N, g3P, g3B, g3W, inner3, Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.toLp_apply, Fin.isValue]
      linear_combination 0
    · rw [ite_eq_right_iff.mpr (fun h => absurd h (by decide))]
      simp only [g3N, g3P, g3B, g3W, inner3, Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.toLp_apply, Fin.isValue]
      linear_combination 0
    · rw [ite_eq_left_iff.mpr (fun h => absurd rfl h)]
      simp only [g3N, g3P, g3B, g3W, inner3, Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.toLp_apply, Fin.isValue]
      linear_combination (1) * hai
    · rw [ite_eq_right_iff.mpr (fun h => absurd h (by decide))]
      simp only [g3N, g3P, g3B, g3W, inner3, Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.toLp_apply, Fin.isValue]
      linear_combination (-a*ai/12) * hs
    · rw [ite_eq_right_iff.mpr (fun h => absurd h (by decide))]
      simp only [g3N, g3P, g3B, g3W, inner3, Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.toLp_apply, Fin.isValue]
      linear_combination 0
    · rw [ite_eq_right_iff.mpr (fun h => absurd h (by decide))]
      simp only [g3N, g3P, g3B, g3W, inner3, Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.toLp_apply, Fin.isValue]
      linear_combination 0
    · rw [ite_eq_right_iff.mpr (fun h => absurd h (by decide))]
      simp only [g3N, g3P, g3B, g3W, inner3, Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.toLp_apply, Fin.isValue]
      linear_combination 0
    · rw [ite_eq_left_iff.mpr (fun h => absurd rfl h)]
      simp only [g3N, g3P, g3B, g3W, inner3, Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.toLp_apply, Fin.isValue]
      linear_combination (a*ai/3) * hs + (1) * hai
  sum_one x := by
    simp only [g3N, g3P, g3B, g3W, inner3, Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.toLp_apply, Fin.isValue]
    linear_combination (1) * hai
  rebuild x := by
    ext i
    fin_cases i
    · simp only [Fin.sum_univ_four, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      simp only [g3N, g3P, g3B, g3W, inner3, Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.toLp_apply, Fin.isValue]
      linear_combination (x 0) * hai
    · simp only [Fin.sum_univ_four, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      simp only [g3N, g3P, g3B, g3W, inner3, Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.toLp_apply, Fin.isValue]
      linear_combination (a*ai*x 1/3) * hs + (x 1) * hai
    · simp only [Fin.sum_univ_four, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      simp only [g3N, g3P, g3B, g3W, inner3, Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.toLp_apply, Fin.isValue]
      linear_combination (x 2) * hai

theorem g3_dehn (a ai s : ℝ) (ha : 0 < a) (hs : s ^ 2 = 3) (hai : a * ai = 1) (hpos : 0 < ai) :
    dehnSet (sol (g3N a s) (g3B a s)) = 0 := by
  have hT := g3_tetra a ai s hs hai hpos
  have q1 : (4 * a ^ 2 + 1) ≠ 0 := by positivity
  have q2 : (a ^ 2 + 1) ≠ 0 := by positivity
  have q3 : 4 * (a ^ 2 + 1) ≠ 0 := by positivity
  rw [hT.dehnSet_eq, sum_tetPairs]
  dsimp only
  have t01 : theta (cone (g3N a s) ({0, 1}ᶜ : Set (Fin 4))) = (Submodule.Quotient.mk (Real.arccos (√(3 * a ^ 2 / (4 * a ^ 2 + 1)))) : Angle) := by
    rw [theta_pair_of_gram (g3N a s) (compl_pair_eq (i := 2) (j := 3) (by decide)) (X := (a^2/4 + 1/16)) (Y := (3*a^2)) (d := (3*a^2/4))
      (by positivity) (by rw [inner3]; simp only [g3N, g3P, g3B, g3W, inner3, Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.toLp_apply, Fin.isValue] <;> linear_combination (a^2/16) * hs)
      (by rw [inner3]; simp only [g3N, g3P, g3B, g3W, inner3, Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.toLp_apply, Fin.isValue] <;> linear_combination (a^2) * hs)
      (by rw [inner3]; simp only [g3N, g3P, g3B, g3W, inner3, Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.toLp_apply, Fin.isValue] <;> linear_combination (-a^2/4) * hs)
      (ne_of_gt (by nlinarith [pow_pos ha 2, pow_pos ha 4, pow_pos ha 6]))]
    rw [div_sqrt_of (t := √(3 * a ^ 2 / (4 * a ^ 2 + 1))) (T := 3 * a ^ 2 / (4 * a ^ 2 + 1)) (by positivity) (by positivity) (Real.sq_sqrt (by positivity)) (by field_simp <;> ring) (by positivity)]
  have t02 : theta (cone (g3N a s) ({0, 2}ᶜ : Set (Fin 4))) = (Submodule.Quotient.mk (Real.arccos (√3 / 2)) : Angle) := by
    rw [theta_pair_of_gram (g3N a s) (compl_pair_eq (i := 1) (j := 3) (by decide)) (X := (9*a^2/4)) (Y := (3*a^2)) (d := (9*a^2/4))
      (by positivity) (by rw [inner3]; simp only [g3N, g3P, g3B, g3W, inner3, Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.toLp_apply, Fin.isValue] <;> linear_combination (9*a^2/16) * hs)
      (by rw [inner3]; simp only [g3N, g3P, g3B, g3W, inner3, Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.toLp_apply, Fin.isValue] <;> linear_combination (a^2) * hs)
      (by rw [inner3]; simp only [g3N, g3P, g3B, g3W, inner3, Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.toLp_apply, Fin.isValue] <;> linear_combination (-3*a^2/4) * hs)
      (ne_of_gt (by nlinarith [pow_pos ha 2, pow_pos ha 4, pow_pos ha 6]))]
    rw [div_sqrt_of (t := √3 / 2) (T := 3 / 4) (by positivity) (by positivity) (by rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num) (by field_simp <;> ring) (by positivity)]
  rw [arccos_ratPi (√3 / 2) (1 / 6) (by norm_num) (by norm_num) cos_rat_1_6, mk_ratPi] at t02
  have t03 : theta (cone (g3N a s) ({0, 3}ᶜ : Set (Fin 4))) = (Submodule.Quotient.mk (Real.arccos (-√(a ^ 2 / (4 * a ^ 2 + 1)))) : Angle) := by
    rw [theta_pair_of_gram (g3N a s) (compl_pair_eq (i := 1) (j := 2) (by decide)) (X := (9*a^2/4)) (Y := (a^2/4 + 1/16)) (d := (-3*a^2/8))
      (by positivity) (by rw [inner3]; simp only [g3N, g3P, g3B, g3W, inner3, Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.toLp_apply, Fin.isValue] <;> linear_combination (9*a^2/16) * hs)
      (by rw [inner3]; simp only [g3N, g3P, g3B, g3W, inner3, Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.toLp_apply, Fin.isValue] <;> linear_combination (a^2/16) * hs)
      (by rw [inner3]; simp only [g3N, g3P, g3B, g3W, inner3, Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.toLp_apply, Fin.isValue] <;> linear_combination (3*a^2/16) * hs)
      (ne_of_gt (by nlinarith [pow_pos ha 2, pow_pos ha 4, pow_pos ha 6]))]
    rw [div_sqrt_of (t := -√(a ^ 2 / (4 * a ^ 2 + 1))) (T := a ^ 2 / (4 * a ^ 2 + 1)) (by positivity) (by positivity) (by rw [neg_sq, Real.sq_sqrt (by positivity)]) (by field_simp <;> ring) (by have hu := Real.sqrt_nonneg (a ^ 2 / (4 * a ^ 2 + 1)); nlinarith [mul_nonneg (sq_nonneg a) hu, sq_nonneg a])]
  have t12 : theta (cone (g3N a s) ({1, 2}ᶜ : Set (Fin 4))) = (Submodule.Quotient.mk (Real.arccos (0)) : Angle) := by
    rw [theta_pair_of_gram (g3N a s) (compl_pair_eq (i := 0) (j := 3) (by decide)) (X := (a^2/4 + 1/16)) (Y := (3*a^2)) (d := (0))
      (by positivity) (by rw [inner3]; simp only [g3N, g3P, g3B, g3W, inner3, Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.toLp_apply, Fin.isValue] <;> linear_combination 0)
      (by rw [inner3]; simp only [g3N, g3P, g3B, g3W, inner3, Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.toLp_apply, Fin.isValue] <;> linear_combination (a^2) * hs)
      (by rw [inner3]; simp only [g3N, g3P, g3B, g3W, inner3, Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.toLp_apply, Fin.isValue] <;> linear_combination 0)
      (ne_of_gt (by nlinarith [pow_pos ha 2, pow_pos ha 4, pow_pos ha 6]))]
    rw [div_sqrt_of (t := 0) (T := 0) (by positivity) (by positivity) (by norm_num) (by field_simp <;> ring) (by positivity)]
  rw [arccos_ratPi (0) (1 / 2) (by norm_num) (by norm_num) cos_rat_1_2, mk_ratPi] at t12
  have t13 : theta (cone (g3N a s) ({1, 3}ᶜ : Set (Fin 4))) = (Submodule.Quotient.mk (Real.arccos (1 - 2 * (3 * a ^ 2 / (4 * a ^ 2 + 1)))) : Angle) := by
    rw [theta_pair_of_gram (g3N a s) (compl_pair_eq (i := 0) (j := 2) (by decide)) (X := (a^2/4 + 1/16)) (Y := (a^2/4 + 1/16)) (d := (1/16 - a^2/8))
      (by positivity) (by rw [inner3]; simp only [g3N, g3P, g3B, g3W, inner3, Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.toLp_apply, Fin.isValue] <;> linear_combination 0)
      (by rw [inner3]; simp only [g3N, g3P, g3B, g3W, inner3, Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.toLp_apply, Fin.isValue] <;> linear_combination (a^2/16) * hs)
      (by rw [inner3]; simp only [g3N, g3P, g3B, g3W, inner3, Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.toLp_apply, Fin.isValue] <;> linear_combination 0)
      (ne_of_gt (by nlinarith [pow_pos ha 2, pow_pos ha 4, pow_pos ha 6]))]
    rw [div_sqrt_of (t := 1 - 2 * (3 * a ^ 2 / (4 * a ^ 2 + 1))) (T := (1 - 2 * (3 * a ^ 2 / (4 * a ^ 2 + 1))) ^ 2) (by positivity) (by positivity) (by ring) (by field_simp <;> ring) (by rw [show (1/16 - a^2/8) * (1 - 2 * (3 * a ^ 2 / (4 * a ^ 2 + 1))) = ((2*a^2 - 1)^2/(16*(4*a^2 + 1))) by field_simp; ring]; positivity)]
  have t23 : theta (cone (g3N a s) ({2, 3}ᶜ : Set (Fin 4))) = (Submodule.Quotient.mk (Real.arccos (√(a ^ 2 / (4 * a ^ 2 + 1)))) : Angle) := by
    rw [theta_pair_of_gram (g3N a s) (compl_pair_eq (i := 0) (j := 1) (by decide)) (X := (a^2/4 + 1/16)) (Y := (9*a^2/4)) (d := (3*a^2/8))
      (by positivity) (by rw [inner3]; simp only [g3N, g3P, g3B, g3W, inner3, Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.toLp_apply, Fin.isValue] <;> linear_combination 0)
      (by rw [inner3]; simp only [g3N, g3P, g3B, g3W, inner3, Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.toLp_apply, Fin.isValue] <;> linear_combination (9*a^2/16) * hs)
      (by rw [inner3]; simp only [g3N, g3P, g3B, g3W, inner3, Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.toLp_apply, Fin.isValue] <;> linear_combination 0)
      (ne_of_gt (by nlinarith [pow_pos ha 2, pow_pos ha 4, pow_pos ha 6]))]
    rw [div_sqrt_of (t := √(a ^ 2 / (4 * a ^ 2 + 1))) (T := a ^ 2 / (4 * a ^ 2 + 1)) (by positivity) (by positivity) (Real.sq_sqrt (by positivity)) (by field_simp <;> ring) (by positivity)]
  rw [t01, t02, t03, t12, t13, t23]
  simp only [TensorProduct.tmul_zero, add_zero, zero_add]
  rw [dist3 (g3P a s 0) (g3P a s 1) (d := √(a ^ 2 + 1)) (by positivity)
    (by rw [show (√(a ^ 2 + 1)) ^ 2 = a ^ 2 + 1 from Real.sq_sqrt (by positivity)]; simp only [g3N, g3P, g3B, g3W, inner3, Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.toLp_apply, Fin.isValue] <;> linear_combination 0)]
  rw [dist3 (g3P a s 0) (g3P a s 3) (d := √(9 * a ^ 2 / 4 + 3 / 4)) (by positivity)
    (by rw [show (√(9 * a ^ 2 / 4 + 3 / 4)) ^ 2 = 9 * a ^ 2 / 4 + 3 / 4 from Real.sq_sqrt (by positivity)]; simp only [g3N, g3P, g3B, g3W, inner3, Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.toLp_apply, Fin.isValue] <;> linear_combination (1/16) * hs)]
  rw [dist3 (g3P a s 1) (g3P a s 3) (d := √(a ^ 2 + 1) / 2) (by positivity)
    (by rw [show (√(a ^ 2 + 1) / 2) ^ 2 = (a ^ 2 + 1) / 4 by rw [div_pow, Real.sq_sqrt (by positivity)]; norm_num]; simp only [g3N, g3P, g3B, g3W, inner3, Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.toLp_apply, Fin.isValue] <;> linear_combination (1/16) * hs)]
  rw [dist3 (g3P a s 2) (g3P a s 3) (d := √(9 * a ^ 2 / 4 + 3 / 4)) (by positivity)
    (by rw [show (√(9 * a ^ 2 / 4 + 3 / 4)) ^ 2 = 9 * a ^ 2 / 4 + 3 / 4 from Real.sq_sqrt (by positivity)]; simp only [g3N, g3P, g3B, g3W, inner3, Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.toLp_apply, Fin.isValue] <;> linear_combination (1/16) * hs)]
  exact fam3_close a ha

/-- **Goldberg's first family: the Dehn invariant of every member is zero** -/
theorem goldbergTetra1_dehnSet (a : ℝ) (ha : 0 < a) : dehnSet (goldbergTetra1 a) = 0 := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hai : a * a⁻¹ = 1 := mul_inv_cancel₀ ha.ne'
  have hT := g1_tetra a a⁻¹ √3 h3 hai (inv_pos.2 ha)
  have e : goldbergTetra1 a = sol (g1N a √3) (g1B a √3) := by
    rw [hT.eq_convexHull, goldbergTetra1]
    congr 1
    ext z
    simp [g1P, Fin.exists_fin_succ] <;> norm_num <;> tauto
  rw [e]
  exact g1_dehn a a⁻¹ √3 ha h3 hai (inv_pos.2 ha)

/-- **Goldberg's second family: the Dehn invariant of every member is zero** -/
theorem goldbergTetra2_dehnSet (a : ℝ) (ha : 0 < a) : dehnSet (goldbergTetra2 a) = 0 := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hai : a * a⁻¹ = 1 := mul_inv_cancel₀ ha.ne'
  have hT := g2_tetra a a⁻¹ √3 h3 hai (inv_pos.2 ha)
  have e : goldbergTetra2 a = sol (g2N a √3) (g2B a √3) := by
    rw [hT.eq_convexHull, goldbergTetra2]
    congr 1
    ext z
    simp [g2P, Fin.exists_fin_succ] <;> norm_num <;> tauto
  rw [e]
  exact g2_dehn a a⁻¹ √3 ha h3 hai (inv_pos.2 ha)

/-- **Goldberg's third family: the Dehn invariant of every member is zero** -/
theorem goldbergTetra3_dehnSet (a : ℝ) (ha : 0 < a) : dehnSet (goldbergTetra3 a) = 0 := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hai : a * a⁻¹ = 1 := mul_inv_cancel₀ ha.ne'
  have hT := g3_tetra a a⁻¹ √3 h3 hai (inv_pos.2 ha)
  have e : goldbergTetra3 a = sol (g3N a √3) (g3B a √3) := by
    rw [hT.eq_convexHull, goldbergTetra3]
    congr 1
    ext z
    simp [g3P, Fin.exists_fin_succ] <;> norm_num <;> tauto
  rw [e]
  exact g3_dehn a a⁻¹ √3 ha h3 hai (inv_pos.2 ha)

end GoldbergRevisited
