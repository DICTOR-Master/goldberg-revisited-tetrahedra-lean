module

public import GoldbergRevisited.Tiling

@[expose] public section

/-!
# Families: a tiling carried by a linear map that commutes with the motions

A checked certificate (`Cert.tiles`) proves one rational piece. A whole family of pieces follows when every member
is the image `L '' P` of one certified piece `P` under an invertible linear map `L` that commutes with the linear
parts of all the placed motions: then `L ∘ g ∘ L⁻¹` is again an isometry for every motion `g` of the tiling (its
linear part is unchanged, its translation is mapped by `L`), so the images of the copies are isometric copies of
`L '' P`, and they cover space and have pairwise disjoint interiors because `L` is a homeomorphism.

* `tiles_map`: the transfer for any tiling by isometries.
* `Cert.tiles_conj`: the transfer for a checked certificate; the new motions are `Cert.conjMotion`.
* `diagL d`: the diagonal map `z ↦ (d₀ z₀, d₁ z₁, d₂ z₂)`; it commutes with every motion whose matrix is diagonal
  (Boolean check `Mot.diagOK`).
* `circL r s`: the circulant map `z ↦ (r - s) z + s (z₀ + z₁ + z₂)(1, 1, 1)`, with columns `(r, s, s)`, `(s, r, s)`,
  `(s, s, r)`; it commutes with every motion whose matrix has all row sums and column sums equal (Boolean check
  `Mot.circOK`; for example permutation matrices and their negatives).
* `diagE`, `circE`: the same maps as linear equivalences, when invertible.
-/

namespace GoldbergRevisited

open Set

/-- the image of a bounded set under a continuous map is bounded (closures are compact in `Space`) -/
theorem isBounded_image_of_continuous {f : Space → Space} (hf : Continuous f) {B : Set Space}
    (hB : Bornology.IsBounded B) : Bornology.IsBounded (f '' B) :=
  (hB.isCompact_closure.image hf).isBounded.subset (image_mono subset_closure)

/-- a convex body is carried to a convex body by a linear equivalence -/
theorem IsConvexBody.linear_image (L : Space ≃L[ℝ] Space) {P : Set Space} (hP : IsConvexBody P) :
    IsConvexBody (L '' P) := by
  refine ⟨hP.1.image L.continuous, hP.2.1.linear_image (L : Space →ₗ[ℝ] Space), ?_⟩
  rw [← L.coe_toHomeomorph, ← Homeomorph.image_interior]
  exact hP.2.2.image _

/-- a convex body is carried to a convex body by an isometry -/
theorem IsConvexBody.isometry_image (g : Space ≃ᵃⁱ[ℝ] Space) {P : Set Space} (hP : IsConvexBody P) :
    IsConvexBody (g '' P) := by
  refine ⟨hP.1.image g.continuous, hP.2.1.affine_image g.toAffineEquiv.toAffineMap, ?_⟩
  rw [← AffineIsometryEquiv.coe_toHomeomorph, ← Homeomorph.image_interior]
  exact hP.2.2.image _

/-- **a tiling carried by a linear equivalence**: if `h i ∘ L = L ∘ g i` for every `i` and the copies `g i '' P`
tile space, so do the copies `h i '' (L '' P)` -/
theorem tiles_map {ι : Type} (L : Space ≃L[ℝ] Space) {P : Set Space} {g h : ι → Space ≃ᵃⁱ[ℝ] Space}
    (hc : ∀ i z, h i (L z) = L (g i z)) (ht : IsTiling P g) : IsTiling (L '' P) h := by
  obtain ⟨hP, hι, hcov, hdis, hfin⟩ := ht
  have himg : ∀ i, h i '' (L '' P) = L '' (g i '' P) := by
    intro i
    rw [image_image, image_image]
    exact image_congr fun z _ => hc i z
  have hint : ∀ S : Set Space, interior (L '' S) = L '' interior S :=
    fun S => (L.toHomeomorph.image_interior S).symm
  refine ⟨hP.linear_image L, hι, ?_, ?_, ?_⟩
  · simp only [himg, ← image_iUnion, hcov, image_univ_of_surjective L.surjective]
  · intro i j hij
    rw [himg, himg, hint, hint, Set.disjoint_image_iff L.injective]
    exact hdis hij
  · intro B hB
    apply (hfin (L.symm '' B) (isBounded_image_of_continuous L.symm.continuous hB)).subset
    rintro i ⟨z, hz, hzB⟩
    rw [himg] at hz
    obtain ⟨w, hw, rfl⟩ := hz
    exact ⟨w, hw, L w, hzB, L.symm_apply_apply w⟩

/-- the isometric copies of a tiling are moved by an isometry: `FillsSpace P` gives `FillsSpace (g '' P)` -/
theorem fillsSpace_image (g : Space ≃ᵃⁱ[ℝ] Space) {P : Set Space} (hP : FillsSpace P) :
    FillsSpace (g '' P) := by
  obtain ⟨ι, f, hb, hι, hcov, hdis, hfin⟩ := hP
  refine ⟨ι, fun i => g.symm.trans (f i), ?_⟩
  have himg : ∀ i, (g.symm.trans (f i)) '' (g '' P) = f i '' P := by
    intro i
    rw [image_image]
    exact image_congr fun z _ => by simp
  simp only [IsTiling, himg]
  exact ⟨hb.isometry_image g, hι, hcov, hdis, hfin⟩

namespace Cert

variable (c : Cert)

/-- the motion `L ∘ (c.motion h k x) ∘ L⁻¹` when `L` commutes with the linear part: the same linear part, the
translation mapped by `L` -/
noncomputable def conjMotion (h : c.check = true) (L : Space ≃L[ℝ] Space) (k : Fin c.m) (x : Fin 3 → ℤ) :
    Space ≃ᵃⁱ[ℝ] Space :=
  ((c.mot k).liso (ortho_of h k)).toAffineIsometryEquiv.trans
    (AffineIsometryEquiv.constVAdd ℝ Space (L (toSp (c.mot k).t + c.lat x)))

theorem conjMotion_apply (h : c.check = true) (L : Space ≃L[ℝ] Space) (k : Fin c.m) (x : Fin 3 → ℤ)
    (z : Space) : c.conjMotion h L k x z = L (toSp (c.mot k).t + c.lat x) + (c.mot k).linR z := rfl

variable {c}

/-- **a checked certificate carried by a commuting linear equivalence**: if `L` commutes with the linear parts of
all placed motions, the copies `c.conjMotion h L k x '' (L '' c.piece)` tile space -/
theorem tiles_conj (h : c.check = true) (L : Space ≃L[ℝ] Space)
    (hcomm : ∀ k z, (c.mot k).linR (L z) = L ((c.mot k).linR z)) :
    IsTiling (L '' c.piece) (fun p : Fin c.m × (Fin 3 → ℤ) => c.conjMotion h L p.1 p.2) :=
  tiles_map L (fun p z => by
    simp only [conjMotion_apply, Cert.motion, Mot.motion_apply, hcomm, map_add]) (tiles h)

/-- the same tiling, written as the placed copies `c.conjMotion h L k 0` followed by the translations by the
lattice with basis `L (basis r)` -/
theorem tiles_conj_lattice (h : c.check = true) (L : Space ≃L[ℝ] Space)
    (hcomm : ∀ k z, (c.mot k).linR (L z) = L ((c.mot k).linR z)) :
    IsTiling (L '' c.piece) (fun p : Fin c.m × (Fin 3 → ℤ) =>
      (c.conjMotion h L p.1 0).trans
        (AffineIsometryEquiv.constVAdd ℝ Space (∑ r, (p.2 r : ℝ) • L (toSp (c.basis r))))) := by
  have e : (fun p : Fin c.m × (Fin 3 → ℤ) =>
      (c.conjMotion h L p.1 0).trans
        (AffineIsometryEquiv.constVAdd ℝ Space (∑ r, (p.2 r : ℝ) • L (toSp (c.basis r))))) =
      fun p => c.conjMotion h L p.1 p.2 := by
    funext p
    ext z : 1
    simp only [AffineIsometryEquiv.coe_trans, Function.comp_apply, conjMotion_apply,
      AffineIsometryEquiv.coe_constVAdd, vadd_eq_add, Cert.lat, map_add, map_sum, map_smul, Pi.zero_apply,
      Int.cast_zero, zero_smul, Finset.sum_const_zero, add_zero]
    abel
  rw [e]
  exact tiles_conj h L hcomm

end Cert

/-! ## The diagonal and circulant maps -/

/-- the diagonal linear map `z ↦ (d₀ z₀, d₁ z₁, d₂ z₂)` -/
noncomputable def diagL (d : Fin 3 → ℝ) : Space →ₗ[ℝ] Space where
  toFun z := WithLp.toLp 2 fun i => d i * z i
  map_add' x y := by ext i; simp only [PiLp.add_apply]; ring
  map_smul' a x := by ext i; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

theorem diagL_apply (d : Fin 3 → ℝ) (z : Space) (i : Fin 3) : diagL d z i = d i * z i := rfl

theorem diagL_injective {d : Fin 3 → ℝ} (hd : ∀ i, d i ≠ 0) : Function.Injective (diagL d) := by
  intro x y hxy
  ext i
  have e := congrArg (fun z : Space => z i) hxy
  simp only [diagL_apply] at e
  exact mul_left_cancel₀ (hd i) e

/-- the diagonal map as a linear equivalence (all `d i ≠ 0`) -/
noncomputable def diagE (d : Fin 3 → ℝ) (hd : ∀ i, d i ≠ 0) : Space ≃L[ℝ] Space :=
  (LinearEquiv.ofInjectiveEndo (diagL d) (diagL_injective hd)).toContinuousLinearEquiv

theorem diagE_apply (d : Fin 3 → ℝ) (hd : ∀ i, d i ≠ 0) (z : Space) : diagE d hd z = diagL d z := by
  simp [diagE]

/-- the circulant linear map with columns `(r, s, s)`, `(s, r, s)`, `(s, s, r)` -/
noncomputable def circL (r s : ℝ) : Space →ₗ[ℝ] Space where
  toFun z := WithLp.toLp 2 fun i => (r - s) * z i + s * (z 0 + z 1 + z 2)
  map_add' x y := by ext i; simp only [PiLp.add_apply]; ring
  map_smul' a x := by ext i; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

theorem circL_apply (r s : ℝ) (z : Space) (i : Fin 3) :
    circL r s z i = (r - s) * z i + s * (z 0 + z 1 + z 2) := rfl

/-- the circulant map is injective when `r ≠ s` and `r + 2 s ≠ 0` (its determinant is `(r - s)² (r + 2 s)`) -/
theorem circL_injective {r s : ℝ} (h1 : r ≠ s) (h2 : r + 2 * s ≠ 0) : Function.Injective (circL r s) := by
  intro x y hxy
  have e0 := congrArg (fun z : Space => z 0) hxy
  have e1 := congrArg (fun z : Space => z 1) hxy
  have e2 := congrArg (fun z : Space => z 2) hxy
  simp only [circL_apply] at e0 e1 e2
  have hS : (x 0 + x 1 + x 2) - (y 0 + y 1 + y 2) = 0 := by
    have : (r + 2 * s) * ((x 0 + x 1 + x 2) - (y 0 + y 1 + y 2)) = 0 := by linear_combination e0 + e1 + e2
    exact (mul_eq_zero.mp this).resolve_left h2
  have hrs : r - s ≠ 0 := sub_ne_zero.mpr h1
  have key : ∀ i : Fin 3, x i = y i := by
    intro i
    have ei := congrArg (fun z : Space => z i) hxy
    simp only [circL_apply] at ei
    have : (r - s) * (x i - y i) = 0 := by linear_combination ei - s * hS
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hrs)
  ext i
  exact key i

/-- the circulant map as a linear equivalence (`r ≠ s`, `r + 2 s ≠ 0`) -/
noncomputable def circE (r s : ℝ) (h1 : r ≠ s) (h2 : r + 2 * s ≠ 0) : Space ≃L[ℝ] Space :=
  (LinearEquiv.ofInjectiveEndo (circL r s) (circL_injective h1 h2)).toContinuousLinearEquiv

theorem circE_apply (r s : ℝ) (h1 : r ≠ s) (h2 : r + 2 * s ≠ 0) (z : Space) :
    circE r s h1 h2 z = circL r s z := by
  simp [circE]

/-! ## Commuting with the motions (Boolean checks) -/

namespace Mot

/-- the matrix of the motion is diagonal -/
def diagOK (M : Mot) : Bool :=
  M.A 0 1 == 0 && M.A 0 2 == 0 && M.A 1 0 == 0 && M.A 1 2 == 0 && M.A 2 0 == 0 && M.A 2 1 == 0

theorem linR_diagL (M : Mot) (h : M.diagOK = true) (d : Fin 3 → ℝ) (z : Space) :
    M.linR (diagL d z) = diagL d (M.linR z) := by
  simp only [diagOK, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨h01, h02⟩, h10⟩, h12⟩, h20⟩, h21⟩ := h
  ext i
  fin_cases i <;> simp [linR_apply, diagL_apply, h01, h02, h10, h12, h20, h21] <;> ring

/-- the sum of row `i` of the matrix -/
def rowS (M : Mot) (i : Fin 3) : ℚ := M.A i 0 + M.A i 1 + M.A i 2

/-- the sum of column `j` of the matrix -/
def colS (M : Mot) (j : Fin 3) : ℚ := M.A 0 j + M.A 1 j + M.A 2 j

/-- all row sums and column sums of the matrix are equal -/
def circOK (M : Mot) : Bool :=
  M.rowS 0 == M.colS 0 && M.rowS 1 == M.colS 0 && M.rowS 2 == M.colS 0 && M.colS 1 == M.colS 0 &&
    M.colS 2 == M.colS 0

theorem linR_circL (M : Mot) (h : M.circOK = true) (r s : ℝ) (z : Space) :
    M.linR (circL r s z) = circL r s (M.linR z) := by
  simp only [circOK, rowS, colS, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩ := h
  have hrow : ∀ i : Fin 3, ((M.A i 0 : ℝ) + M.A i 1 + M.A i 2) = M.A 0 0 + M.A 1 0 + M.A 2 0 := by
    intro i
    fin_cases i
    · exact_mod_cast h0
    · exact_mod_cast h1
    · exact_mod_cast h2
  have c1 : ((M.A 0 1 : ℝ) + M.A 1 1 + M.A 2 1) = M.A 0 0 + M.A 1 0 + M.A 2 0 := by exact_mod_cast h3
  have c2 : ((M.A 0 2 : ℝ) + M.A 1 2 + M.A 2 2) = M.A 0 0 + M.A 1 0 + M.A 2 0 := by exact_mod_cast h4
  ext i
  simp only [linR_apply, circL_apply]
  linear_combination s * (z 0 + z 1 + z 2) * hrow i - s * z 1 * c1 - s * z 2 * c2

end Mot

end GoldbergRevisited
