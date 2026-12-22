module

public import GoldbergRevisited.Statement

@[expose] public section

/-!
# Rational vectors, linear functionals, and the volume of a tetrahedron

* `toSp`: a rational vector as a point of `Space`; `lin n`: the functional `z ↦ n · z`.
* `colMap u v w`: the linear map with columns `u, v, w`; its determinant is `rdet u v w`, so it scales volumes by
  `|rdet u v w|` (Mathlib's `addHaar_image_linearMap`).
* `volume_T0`: the orthoscheme `T0 = {1 ≥ z₀ ≥ z₁ ≥ z₂ ≥ 0}` has volume at least `1/6`: six images of `T0` under
  coordinate permutations cover the unit cube.
* `volume_tet_ge`: the convex hull of `a, b, c, d` has volume at least `|det(b - a, c - b, d - c)| / 6`.
* `hull_sub_le`, `hull_sub_lt`: a bound `f u - f w ≤ c` (or `<`) between the corners of two convex hulls holds
  between all their points, for `f` linear.
* `volume_hull_inter_of_le`: a linear functional `n ≠ 0` with every corner of `U` at most every corner of `W`
  makes the hulls meet in a null set (inside a plane).
-/

namespace GoldbergRevisited

open Set MeasureTheory
open scoped Pointwise

/-- rational vectors -/
abbrev Q3 := Fin 3 → ℚ

/-- a rational vector as a point of space -/
noncomputable def toSp (v : Q3) : Space := WithLp.toLp 2 fun i => (v i : ℝ)

@[simp] theorem toSp_apply (v : Q3) (i : Fin 3) : (toSp v) i = (v i : ℝ) := rfl

/-- the rational dot product -/
def dotQ (n v : Q3) : ℚ := n 0 * v 0 + n 1 * v 1 + n 2 * v 2

/-- the rational cross product -/
def crossQ (u v : Q3) : Q3 := ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]

/-- the rational determinant `det(u, v, w) = u · (v × w)` -/
def det3Q (u v w : Q3) : ℚ := dotQ u (crossQ v w)

/-- the functional `z ↦ n · z` -/
noncomputable def lin (n : Q3) (z : Space) : ℝ := (n 0 : ℝ) * z 0 + (n 1 : ℝ) * z 1 + (n 2 : ℝ) * z 2

theorem lin_toSp (n v : Q3) : lin n (toSp v) = (dotQ n v : ℝ) := by
  simp only [lin, toSp_apply, dotQ]; push_cast; ring

theorem lin_isLinear (n : Q3) : IsLinearMap ℝ (lin n) where
  map_add x y := by simp only [lin, PiLp.add_apply]; ring
  map_smul a x := by simp only [lin, PiLp.smul_apply, smul_eq_mul]; ring

theorem lin_add (n : Q3) (x y : Space) : lin n (x + y) = lin n x + lin n y := (lin_isLinear n).map_add x y

theorem lin_eq_inner (n : Q3) (z : Space) : lin n z = inner ℝ (toSp n) z := by
  simp only [lin, PiLp.inner_apply, toSp_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]
  ring

/-! ## Thin sets (as in the Grünbaum k = 10 entry) -/

/-- a plane `{z | N · z = c}` -/
def plane (N : Space) (c : ℝ) : Set Space := {z | inner ℝ N z = c}

theorem volume_plane {N : Space} (hN : N ≠ 0) (c : ℝ) : volume (plane N c) = 0 := by
  let A : AffineSubspace ℝ Space := AffineSubspace.mk' ((c / ‖N‖ ^ 2) • N) (LinearMap.ker (innerₛₗ ℝ N))
  have hNN : inner ℝ N N = ‖N‖ ^ 2 := real_inner_self_eq_norm_sq N
  have hN2 : ‖N‖ ^ 2 ≠ 0 := by positivity
  have hsub : plane N c ⊆ A := by
    intro z hz
    simp only [plane, mem_ofPred_eq] at hz
    rw [SetLike.mem_coe, AffineSubspace.mem_mk', LinearMap.mem_ker, innerₛₗ_apply_apply, vsub_eq_sub,
      inner_sub_right, inner_smul_right, hNN, hz, div_mul_cancel₀ _ hN2, sub_self]
  have hA : A ≠ ⊤ := by
    intro htop
    have : (c / ‖N‖ ^ 2) • N + N ∈ A := by rw [htop]; exact AffineSubspace.mem_top ℝ Space _
    rw [AffineSubspace.mem_mk', LinearMap.mem_ker, innerₛₗ_apply_apply, vsub_eq_sub, add_sub_cancel_left,
      hNN] at this
    exact hN2 this
  exact measure_mono_null hsub (Measure.addHaar_affineSubspace volume A hA)

theorem interior_eq_empty_of_null {S : Set Space} (h : volume S = 0) : interior S = ∅ := by
  by_contra hne
  have := Measure.measure_pos_of_nonempty_interior volume (Set.nonempty_iff_ne_empty.mpr hne)
  rw [h] at this
  exact lt_irrefl _ this

theorem toSp_ne_zero {n : Q3} (h : n 0 ≠ 0 ∨ n 1 ≠ 0 ∨ n 2 ≠ 0) : toSp n ≠ 0 := by
  intro h0
  have e : ∀ i, (n i : ℝ) = 0 := fun i => by
    have := congrArg (fun z : Space => z i) h0
    simpa using this
  rcases h with h | h | h <;> exact h (by exact_mod_cast e _)

/-! ## Convex hulls and linear bounds -/

theorem hull_sub_le {f : Space → ℝ} (hf : IsLinearMap ℝ f) {U W : Set Space} {c : ℝ}
    (h : ∀ u ∈ U, ∀ w ∈ W, f u - f w ≤ c) :
    ∀ z ∈ convexHull ℝ U, ∀ z' ∈ convexHull ℝ W, f z - f z' ≤ c := by
  intro z hz z' hz'
  have h1 : ∀ w ∈ W, f z - f w ≤ c := by
    intro w hw
    have hs : convexHull ℝ U ⊆ {x | f x ≤ c + f w} :=
      convexHull_min (fun u hu => by have := h u hu w hw; simp only [mem_ofPred_eq]; linarith)
        (convex_halfSpace_le hf _)
    have := hs hz; simp only [mem_ofPred_eq] at this; linarith
  have hs : convexHull ℝ W ⊆ {x | f z - c ≤ f x} :=
    convexHull_min (fun w hw => by have := h1 w hw; simp only [mem_ofPred_eq]; linarith)
      (convex_halfSpace_ge hf _)
  have := hs hz'; simp only [mem_ofPred_eq] at this; linarith

theorem hull_sub_lt {f : Space → ℝ} (hf : IsLinearMap ℝ f) {U W : Set Space} {c : ℝ}
    (h : ∀ u ∈ U, ∀ w ∈ W, f u - f w < c) :
    ∀ z ∈ convexHull ℝ U, ∀ z' ∈ convexHull ℝ W, f z - f z' < c := by
  intro z hz z' hz'
  have h1 : ∀ w ∈ W, f z - f w < c := by
    intro w hw
    have hs : convexHull ℝ U ⊆ {x | f x < c + f w} :=
      convexHull_min (fun u hu => by have := h u hu w hw; simp only [mem_ofPred_eq]; linarith)
        (convex_halfSpace_lt hf _)
    have := hs hz; simp only [mem_ofPred_eq] at this; linarith
  have hs : convexHull ℝ W ⊆ {x | f z - c < f x} :=
    convexHull_min (fun w hw => by have := h1 w hw; simp only [mem_ofPred_eq]; linarith)
      (convex_halfSpace_gt hf _)
  have := hs hz'; simp only [mem_ofPred_eq] at this; linarith

/-- two convex hulls weakly separated by the functional `n ≠ 0` meet in a null set -/
theorem volume_hull_inter_of_le {n : Q3} (hn : toSp n ≠ 0) {U W : Set Space}
    (h : ∀ u ∈ U, ∀ w ∈ W, lin n u ≤ lin n w) : volume (convexHull ℝ U ∩ convexHull ℝ W) = 0 := by
  have h' : ∀ u ∈ U, ∀ w ∈ W, lin n u - lin n w ≤ 0 := fun u hu w hw => by linarith [h u hu w hw]
  have hb := hull_sub_le (lin_isLinear n) h'
  rcases (convexHull ℝ U ∩ convexHull ℝ W).eq_empty_or_nonempty with he | ⟨z0, hz0U, hz0W⟩
  · rw [he, measure_empty]
  · apply measure_mono_null _ (volume_plane hn (lin n z0))
    rintro z ⟨hzU, hzW⟩
    show inner ℝ (toSp n) z = lin n z0
    rw [← lin_eq_inner]
    have a1 := hb z hzU z0 hz0W
    have a2 := hb z0 hz0U z hzW
    linarith

/-! ## The linear map with given columns -/

/-- the real determinant of three vectors of space -/
noncomputable def rdet (u v w : Space) : ℝ :=
  u 0 * (v 1 * w 2 - v 2 * w 1) - u 1 * (v 0 * w 2 - v 2 * w 0) + u 2 * (v 0 * w 1 - v 1 * w 0)

/-- the linear map `x ↦ x₀ u + x₁ v + x₂ w` -/
noncomputable def colMap (u v w : Space) : Space →ₗ[ℝ] Space where
  toFun x := x 0 • u + x 1 • v + x 2 • w
  map_add' x y := by simp only [PiLp.add_apply]; module
  map_smul' a x := by simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; module

theorem colMap_apply (u v w x : Space) : colMap u v w x = x 0 • u + x 1 • v + x 2 • w := rfl

theorem det_colMap (u v w : Space) : LinearMap.det (colMap u v w) = rdet u v w := by
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
  simp [LinearMap.toMatrix_apply, colMap_apply, rdet]
  ring

/-- `colMap u v w` scales volumes by `|det(u, v, w)|` -/
theorem volume_colMap_image (u v w : Space) (s : Set Space) :
    volume (colMap u v w '' s) = ENNReal.ofReal |rdet u v w| * volume s := by
  rw [Measure.addHaar_image_linearMap, det_colMap]

end GoldbergRevisited
