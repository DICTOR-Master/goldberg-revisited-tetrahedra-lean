module

public import GoldbergRevisited.Volume

@[expose] public section

/-!
# Tiling certificates

A certificate (`Cert`) for a convex piece `P = hull (corners)` with rational corners:

* `mot k` (`k < m`): rational rigid motions `v ↦ A v + t` placing `m` copies of `P`; `A` must be orthogonal;
* `basis`: three rational period vectors (positive determinant `delta`);
* `reach`: the copies of one period cell meet translates `x` of the copies only for `|xᵣ| ≤ reach`;
* `normals`: candidate normals for separating planes;
* `tets`: a triangulation-like list of tetrahedra on the corners (indices), used for exact volumes from below.

`check` is a Boolean function, evaluated in the kernel by `decide +kernel`; it checks that the motions are orthogonal,
the normals non-zero, the determinant positive, the reach bound (along the dual vectors `basis (r+1) × basis (r+2)`),
that one of the normals weakly separates every two placed copies (all lattice shifts within reach, except a copy
and itself), that the tetrahedra of each copy are pairwise separated, and that the tetrahedra of all copies have
total volume `delta`, the covolume of the period lattice.

This module gives the motions as isometries of space and the soundness of the separation and volume checks.
-/

namespace GoldbergRevisited

open Set MeasureTheory
open scoped Pointwise

/-! ## Rigid motions -/

/-- a rational affine map `v ↦ A v + t` -/
structure Mot where
  A : Fin 3 → Fin 3 → ℚ
  t : Q3

namespace Mot

/-- the motion on rational vectors -/
def apQ (M : Mot) (v : Q3) : Q3 := fun i => M.A i 0 * v 0 + M.A i 1 * v 1 + M.A i 2 * v 2 + M.t i

/-- the inner product of columns `j` and `k` of `A` -/
def col (M : Mot) (j k : Fin 3) : ℚ := M.A 0 j * M.A 0 k + M.A 1 j * M.A 1 k + M.A 2 j * M.A 2 k

/-- `A` is orthogonal: its columns are orthonormal -/
def ortho (M : Mot) : Bool :=
  M.col 0 0 == 1 && M.col 1 1 == 1 && M.col 2 2 == 1 && M.col 0 1 == 0 && M.col 0 2 == 0 && M.col 1 2 == 0

/-- the linear part over `ℝ` -/
noncomputable def linR (M : Mot) : Space →ₗ[ℝ] Space where
  toFun z := WithLp.toLp 2 fun i => (M.A i 0 : ℝ) * z 0 + (M.A i 1 : ℝ) * z 1 + (M.A i 2 : ℝ) * z 2
  map_add' x y := by ext i; simp only [PiLp.add_apply]; ring
  map_smul' a x := by ext i; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

theorem linR_apply (M : Mot) (z : Space) (i : Fin 3) :
    M.linR z i = (M.A i 0 : ℝ) * z 0 + (M.A i 1 : ℝ) * z 1 + (M.A i 2 : ℝ) * z 2 := rfl

theorem norm_linR (M : Mot) (h : M.ortho = true) (z : Space) : ‖M.linR z‖ = ‖z‖ := by
  simp only [ortho, col, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨h00, h11⟩, h22⟩, h01⟩, h02⟩, h12⟩ := h
  have e00 : ((M.A 0 0 : ℝ) * M.A 0 0 + M.A 1 0 * M.A 1 0 + M.A 2 0 * M.A 2 0) = 1 := by exact_mod_cast h00
  have e11 : ((M.A 0 1 : ℝ) * M.A 0 1 + M.A 1 1 * M.A 1 1 + M.A 2 1 * M.A 2 1) = 1 := by exact_mod_cast h11
  have e22 : ((M.A 0 2 : ℝ) * M.A 0 2 + M.A 1 2 * M.A 1 2 + M.A 2 2 * M.A 2 2) = 1 := by exact_mod_cast h22
  have e01 : ((M.A 0 0 : ℝ) * M.A 0 1 + M.A 1 0 * M.A 1 1 + M.A 2 0 * M.A 2 1) = 0 := by exact_mod_cast h01
  have e02 : ((M.A 0 0 : ℝ) * M.A 0 2 + M.A 1 0 * M.A 1 2 + M.A 2 0 * M.A 2 2) = 0 := by exact_mod_cast h02
  have e12 : ((M.A 0 1 : ℝ) * M.A 0 2 + M.A 1 1 * M.A 1 2 + M.A 2 1 * M.A 2 2) = 0 := by exact_mod_cast h12
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, linR_apply]
  linear_combination (z 0) ^ 2 * e00 + (z 1) ^ 2 * e11 + (z 2) ^ 2 * e22 + 2 * z 0 * z 1 * e01 +
    2 * z 0 * z 2 * e02 + 2 * z 1 * z 2 * e12

/-- the linear part as a linear isometry equivalence -/
noncomputable def liso (M : Mot) (h : M.ortho = true) : Space ≃ₗᵢ[ℝ] Space :=
  LinearIsometry.toLinearIsometryEquiv ⟨M.linR, fun z => M.norm_linR h z⟩ rfl

/-- the motion followed by the translation by `s`, as an isometry of space -/
noncomputable def motion (M : Mot) (h : M.ortho = true) (s : Space) : Space ≃ᵃⁱ[ℝ] Space :=
  (M.liso h).toAffineIsometryEquiv.trans (AffineIsometryEquiv.constVAdd ℝ Space (toSp M.t + s))

theorem motion_apply (M : Mot) (h : M.ortho = true) (s z : Space) :
    M.motion h s z = (toSp M.t + s) + M.linR z := rfl

theorem motion_toSp (M : Mot) (h : M.ortho = true) (w v : Q3) :
    M.motion h (toSp w) (toSp v) = toSp (M.apQ v + w) := by
  ext i
  simp only [motion_apply, PiLp.add_apply, toSp_apply, linR_apply, apQ, Pi.add_apply]
  push_cast; ring

end Mot

/-! ## Hulls of rational point lists -/

/-- the points of a list of rational vectors -/
def cornerSet (L : List Q3) : Set Space := {z | ∃ v ∈ L, z = toSp v}

/-- the convex hull of a list of rational vectors -/
def hullL (L : List Q3) : Set Space := convexHull ℝ (cornerSet L)

theorem cornerSet_finite (L : List Q3) : (cornerSet L).Finite := by
  apply ((List.finite_toSet L).image toSp).subset
  rintro z ⟨v, hv, rfl⟩
  exact ⟨v, hv, rfl⟩

theorem isCompact_hullL (L : List Q3) : IsCompact (hullL L) :=
  (cornerSet_finite L).isCompact_convexHull ℝ

theorem measurableSet_hullL (L : List Q3) : MeasurableSet (hullL L) :=
  (isCompact_hullL L).isClosed.measurableSet

theorem image_hull (g : Space ≃ᵃⁱ[ℝ] Space) (S : Set Space) : g '' convexHull ℝ S = convexHull ℝ (g '' S) :=
  g.toAffineEquiv.toAffineMap.image_convexHull S

theorem image_cornerSet {g : Space → Space} {f : Q3 → Q3} (hg : ∀ v, g (toSp v) = toSp (f v)) (L : List Q3) :
    g '' cornerSet L = cornerSet (L.map f) := by
  ext z
  simp only [cornerSet, mem_image, mem_ofPred_eq, List.mem_map]
  constructor
  · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩; exact ⟨f v, ⟨v, hv, rfl⟩, hg v⟩
  · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩; exact ⟨toSp v, ⟨v, hv, rfl⟩, hg v⟩

/-- the shift of a list -/
def shiftL (w : Q3) (L : List Q3) : List Q3 := L.map (· + w)

theorem toSp_add (v w : Q3) : toSp (v + w) = toSp v + toSp w := by
  ext i; simp

theorem toSp_sub (v w : Q3) : toSp (v - w) = toSp v - toSp w := by
  ext i; simp

theorem vadd_hullL (w : Q3) (L : List Q3) : toSp w +ᵥ hullL L = hullL (shiftL w L) := by
  rw [← Set.image_vadd, hullL, hullL, shiftL, ← image_cornerSet (g := fun z => toSp w +ᵥ z) (f := (· + w))
    (fun v => by rw [vadd_eq_add, toSp_add, add_comm])]
  exact (AffineEquiv.constVAdd ℝ Space (toSp w)).toAffineMap.image_convexHull _

/-! ## Highest and lowest values on a list -/

/-- the largest value of `f` on a list (`0` on the empty list) -/
def hiL (f : Q3 → ℚ) : List Q3 → ℚ
  | [] => 0
  | u :: l => if l.isEmpty then f u else max (f u) (hiL f l)

/-- the smallest value of `f` on a list (`0` on the empty list) -/
def loL (f : Q3 → ℚ) : List Q3 → ℚ
  | [] => 0
  | u :: l => if l.isEmpty then f u else min (f u) (loL f l)

theorem le_hiL (f : Q3 → ℚ) : ∀ (l : List Q3), ∀ u ∈ l, f u ≤ hiL f l
  | [], _, h => absurd h List.not_mem_nil
  | u0 :: l, u, hu => by
    unfold hiL
    split_ifs with he
    · rw [List.isEmpty_iff] at he
      subst he
      rw [List.mem_singleton] at hu
      rw [hu]
    · rcases List.mem_cons.mp hu with rfl | hu
      · exact le_max_left _ _
      · exact (le_hiL f l u hu).trans (le_max_right _ _)

theorem loL_le (f : Q3 → ℚ) : ∀ (l : List Q3), ∀ u ∈ l, loL f l ≤ f u
  | [], _, h => absurd h List.not_mem_nil
  | u0 :: l, u, hu => by
    unfold loL
    split_ifs with he
    · rw [List.isEmpty_iff] at he
      subst he
      rw [List.mem_singleton] at hu
      rw [hu]
    · rcases List.mem_cons.mp hu with rfl | hu
      · exact min_le_left _ _
      · exact (min_le_right _ _).trans (loL_le f l u hu)

/-! ## Separation -/

/-- the normal `n` weakly separates the hulls of `U` and `W` -/
def sepN (n : Q3) (U W : List Q3) : Bool :=
  decide (hiL (dotQ n) U ≤ loL (dotQ n) W) || decide (hiL (dotQ n) W ≤ loL (dotQ n) U)

/-- one of the normals separates -/
def sepAny (ns : List Q3) (U W : List Q3) : Bool := ns.any fun n => sepN n U W

/-- a non-zero rational vector (Boolean) -/
def nz (n : Q3) : Bool := n 0 != 0 || n 1 != 0 || n 2 != 0

theorem toSp_ne_zero_of_nz {n : Q3} (h : nz n = true) : toSp n ≠ 0 := by
  apply toSp_ne_zero
  simpa [nz, Bool.or_eq_true, bne_iff_ne, or_assoc] using h

theorem le_of_lists {n : Q3} {U W : List Q3} (h : hiL (dotQ n) U ≤ loL (dotQ n) W) :
    ∀ u ∈ cornerSet U, ∀ w ∈ cornerSet W, lin n u ≤ lin n w := by
  rintro _ ⟨u, hu, rfl⟩ _ ⟨w, hw, rfl⟩
  rw [lin_toSp, lin_toSp]
  exact_mod_cast ((le_hiL _ U u hu).trans h).trans (loL_le _ W w hw)

theorem sepN_sound {n : Q3} (hn : nz n = true) {U W : List Q3} (h : sepN n U W = true) :
    volume (hullL U ∩ hullL W) = 0 := by
  simp only [sepN, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with h | h
  · exact volume_hull_inter_of_le (toSp_ne_zero_of_nz hn) (le_of_lists h)
  · rw [inter_comm]; exact volume_hull_inter_of_le (toSp_ne_zero_of_nz hn) (le_of_lists h)

theorem sepAny_sound {ns : List Q3} (hns : ns.all nz = true) {U W : List Q3} (h : sepAny ns U W = true) :
    volume (hullL U ∩ hullL W) = 0 := by
  simp only [sepAny, List.any_eq_true] at h
  obtain ⟨n, hn, h⟩ := h
  rw [List.all_eq_true] at hns
  exact sepN_sound (hns n hn) h

/-! ## Tetrahedra -/

/-- `|det(b - a, d - b, e - d)| / 6`, the volume of the tetrahedron `a b d e` -/
def tetVolQ (a b d e : Q3) : ℚ := |det3Q (b - a) (d - b) (e - d)| / 6

theorem rdet_toSp (u v w : Q3) : rdet (toSp u) (toSp v) (toSp w) = (det3Q u v w : ℝ) := by
  simp only [rdet, toSp_apply, det3Q, dotQ, crossQ]
  simp
  ring

theorem hullL_four (a b d e : Q3) : hullL [a, b, d, e] = convexHull ℝ {toSp a, toSp b, toSp d, toSp e} := by
  rw [hullL]
  congr 1
  ext z
  simp only [cornerSet, List.mem_cons, List.not_mem_nil, or_false, mem_ofPred_eq, mem_insert_iff,
    mem_singleton_iff]
  constructor
  · rintro ⟨v, hv, rfl⟩; rcases hv with rfl | rfl | rfl | rfl <;> simp
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨a, by simp, rfl⟩
    · exact ⟨b, by simp, rfl⟩
    · exact ⟨d, by simp, rfl⟩
    · exact ⟨e, by simp, rfl⟩

theorem volume_tetL_ge (a b d e : Q3) :
    ENNReal.ofReal (tetVolQ a b d e : ℝ) ≤ volume (hullL [a, b, d, e]) := by
  rw [hullL_four]
  convert volume_tet_ge (toSp a) (toSp b) (toSp d) (toSp e) using 2
  rw [← toSp_sub, ← toSp_sub, ← toSp_sub, rdet_toSp, tetVolQ]
  push_cast
  rfl

end GoldbergRevisited
