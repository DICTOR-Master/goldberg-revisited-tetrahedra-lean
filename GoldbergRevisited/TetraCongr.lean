module

public import GoldbergRevisited.TetraSym

@[expose] public section

/-!
# Congruence of tetrahedra: from lengths, corners, orientation

* `exists_isometry_of_dist`: two finite families of points with the same mutual distances are carried one to the
  other by an isometry of the space (the linear map on the span of the differences is well defined because Gram
  values are distances; `LinearIsometry.extend` extends it).
* `congr_of_lengths`: six equal lengths in a vertex order give an isometry carrying corner to corner and
  tetrahedron to tetrahedron.
* `corners_of_congr`: an isometry carrying a tetrahedron onto a tetrahedron of non-zero volume carries the set of
  corners onto the set of corners (Krein–Milman: a corner that is not an extreme point would leave a flat hull).
* `edgeDet_iso`: the determinant of the edge vectors is multiplied by the determinant of the isometry.
* `iso_eq_refl`: an isometry that fixes the four corners of a tetrahedron with non-zero determinant is the identity.
-/

namespace GoldbergRevisited

open Set MeasureTheory
open scoped RealInnerProductSpace

section general

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Equal distances, one isometry.** Two finite families of points with the same mutual distances are carried
one to the other by an isometry of the space. -/
theorem exists_isometry_of_dist {κ : Type*} [Fintype κ] (m q : κ → E)
    (h : ∀ i j, dist (q i) (q j) = dist (m i) (m j)) : ∃ g : E ≃ᵃⁱ[ℝ] E, ∀ i, q i = g (m i) := by
  classical
  rcases isEmpty_or_nonempty κ with he | ⟨⟨k0⟩⟩
  · exact ⟨AffineIsometryEquiv.refl ℝ E, fun i => (he.false i).elim⟩
  set a : κ → E := fun i => m i - m k0 with ha
  set b : κ → E := fun i => q i - q k0 with hb
  have hn : ∀ i, ‖a i‖ = ‖b i‖ := fun i => by
    simp only [ha, hb, ← dist_eq_norm]; exact (h i k0).symm
  have hd : ∀ i j, ‖a i - a j‖ = ‖b i - b j‖ := fun i j => by
    simp only [ha, hb, sub_sub_sub_cancel_right, ← dist_eq_norm]; exact (h i j).symm
  have hG : ∀ i j, ⟪a i, a j⟫ = ⟪b i, b j⟫ := fun i j => by
    rw [real_inner_eq_norm_mul_self_add_norm_mul_self_sub_norm_sub_mul_self_div_two,
      real_inner_eq_norm_mul_self_add_norm_mul_self_sub_norm_sub_mul_self_div_two, hn i, hn j, hd i j]
  set fa : (κ → ℝ) →ₗ[ℝ] E := Fintype.linearCombination ℝ a with hfa
  set fb : (κ → ℝ) →ₗ[ℝ] E := Fintype.linearCombination ℝ b with hfb
  have hnorm : ∀ c, ‖fa c‖ = ‖fb c‖ := fun c => by
    have e : ⟪fa c, fa c⟫ = ⟪fb c, fb c⟫ := by
      simp only [hfa, hfb, Fintype.linearCombination_apply, sum_inner, inner_sum, inner_smul_left,
        inner_smul_right, hG]
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq, e]
  have hker : LinearMap.ker fa ≤ LinearMap.ker fb := fun c hc => by
    rw [LinearMap.mem_ker] at hc ⊢
    have := hnorm c
    rw [hc, norm_zero] at this
    exact norm_eq_zero.1 this.symm
  set L0 : LinearMap.range fa →ₗ[ℝ] E :=
    ((LinearMap.ker fa).liftQ fb hker).comp fa.quotKerEquivRange.symm.toLinearMap with hL0
  have hL0a : ∀ c (hc : fa c ∈ LinearMap.range fa), L0 ⟨fa c, hc⟩ = fb c := fun c hc => by
    rw [hL0, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.quotKerEquivRange_symm_apply_image]
    exact Submodule.liftQ_apply _ _ _
  let Li : LinearMap.range fa →ₗᵢ[ℝ] E := ⟨L0, fun y => by
    obtain ⟨_, c, rfl⟩ := y
    rw [hL0a c ⟨c, rfl⟩]; exact (hnorm c).symm⟩
  let Le : E ≃ₗᵢ[ℝ] E := Li.extend.toLinearIsometryEquiv rfl
  have hLe : ∀ i, Le (a i) = b i := fun i => by
    have e1 : fa (Pi.single i 1) = a i := by rw [hfa, Fintype.linearCombination_apply_single, one_smul]
    have e2 : fb (Pi.single i 1) = b i := by rw [hfb, Fintype.linearCombination_apply_single, one_smul]
    have hmem : fa (Pi.single i 1) ∈ LinearMap.range fa := ⟨_, rfl⟩
    have : Li.extend ((⟨fa (Pi.single i 1), hmem⟩ : LinearMap.range fa) : E) = fb (Pi.single i 1) := by
      rw [LinearIsometry.extend_apply]; exact hL0a _ hmem
    rw [← e1, ← e2]; exact this
  refine ⟨((AffineIsometryEquiv.vaddConst ℝ (m k0)).symm.trans Le.toAffineIsometryEquiv).trans
    (AffineIsometryEquiv.vaddConst ℝ (q k0)), fun i => ?_⟩
  have : Le (m i - m k0) + q k0 = q i := by
    have := hLe i; simp only [ha, hb] at this; rw [this]; abel
  simpa using this.symm

end general

theorem congr_of_lengths (A B C D A' B' C' D' : Space) (hAB : dist A B = dist A' B') (hAC : dist A C = dist A' C') (hAD : dist A D = dist A' D') (hBC : dist B C = dist B' C') (hBD : dist B D = dist B' D') (hCD : dist C D = dist C' D') :
    ∃ g : Space ≃ᵃⁱ[ℝ] Space, g A = A' ∧ g B = B' ∧ g C = C' ∧ g D = D' ∧
      g '' convexHull ℝ {A, B, C, D} = convexHull ℝ {A', B', C', D'} := by
  have kAB : dist A' B' = dist A B := hAB.symm
  have kBA : dist B' A' = dist B A := by rw [dist_comm B' A', dist_comm B A]; exact hAB.symm
  have kAC : dist A' C' = dist A C := hAC.symm
  have kCA : dist C' A' = dist C A := by rw [dist_comm C' A', dist_comm C A]; exact hAC.symm
  have kAD : dist A' D' = dist A D := hAD.symm
  have kDA : dist D' A' = dist D A := by rw [dist_comm D' A', dist_comm D A]; exact hAD.symm
  have kBC : dist B' C' = dist B C := hBC.symm
  have kCB : dist C' B' = dist C B := by rw [dist_comm C' B', dist_comm C B]; exact hBC.symm
  have kBD : dist B' D' = dist B D := hBD.symm
  have kDB : dist D' B' = dist D B := by rw [dist_comm D' B', dist_comm D B]; exact hBD.symm
  have kCD : dist C' D' = dist C D := hCD.symm
  have kDC : dist D' C' = dist D C := by rw [dist_comm D' C', dist_comm D C]; exact hCD.symm
  obtain ⟨g, hg⟩ := exists_isometry_of_dist ![A, B, C, D] ![A', B', C', D'] (fun i j => by
    fin_cases i <;> fin_cases j <;> first | exact kAB | exact kBA | exact kAC | exact kCA | exact kAD | exact kDA | exact kBC | exact kCB | exact kBD | exact kDB | exact kCD | exact kDC | simp)
  have h0 : A' = g A := hg 0
  have h1 : B' = g B := hg 1
  have h2 : C' = g C := hg 2
  have h3 : D' = g D := hg 3
  refine ⟨g, h0.symm, h1.symm, h2.symm, h3.symm, ?_⟩
  have e := g.toAffineEquiv.toAffineMap.image_convexHull ({A, B, C, D} : Set Space)
  rw [h0, h1, h2, h3]
  simpa [Set.image_insert_eq] using e

theorem iso_apply (g : Space ≃ᵃⁱ[ℝ] Space) (x : Space) : g x = g.linearIsometryEquiv x + g 0 := by
  have := g.map_vadd 0 x
  simpa using this

theorem volume_iso_image (g : Space ≃ᵃⁱ[ℝ] Space) (S : Set Space) (hS : MeasurableSet S) :
    volume (g '' S) = volume S := by
  have e : g '' S = (fun y => y + g 0) '' (g.linearIsometryEquiv '' S) := by
    rw [Set.image_image]; exact Set.image_congr fun x _ => iso_apply g x
  have e2 : (g.linearIsometryEquiv : Space → Space) '' S = g.linearIsometryEquiv.symm ⁻¹' S := by
    ext y; constructor
    · rintro ⟨x, hx, rfl⟩; simpa using hx
    · intro hy; exact ⟨_, hy, by simp⟩
  rw [e, Set.image_add_right, measure_preimage_add_right, e2]
  exact (g.linearIsometryEquiv.symm.measurePreserving).measure_preimage hS.nullMeasurableSet

theorem hull3_null (x y z : Space) : volume (convexHull ℝ ({x, y, z} : Set Space)) = 0 := by
  have e : ({x, y, z} : Set Space) = {x, y, z, z} := by simp
  rw [e, volume_tet]; simp [rdet]

theorem null_of_not_extreme (a b c d : Space)
    (h : a ∉ (convexHull ℝ ({a, b, c, d} : Set Space)).extremePoints ℝ) :
    volume (convexHull ℝ ({a, b, c, d} : Set Space)) = 0 := by
  have hc : IsCompact (convexHull ℝ ({a, b, c, d} : Set Space)) := (Set.Finite.isCompact_convexHull (𝕜 := ℝ) (Set.toFinite _))
  have hsub : (convexHull ℝ ({a, b, c, d} : Set Space)).extremePoints ℝ ⊆ {b, c, d} := fun x hx => by
    rcases extremePoints_convexHull_subset hx with h' | h'
    · rw [h'] at hx; exact absurd hx h
    · exact h'
  have e := closure_convexHull_extremePoints hc (convex_convexHull ℝ _)
  have h2 : convexHull ℝ ({a, b, c, d} : Set Space) ⊆ convexHull ℝ {b, c, d} := fun x hx => by
    rw [← e] at hx
    exact closure_minimal (convexHull_mono hsub) (Set.Finite.isCompact_convexHull (𝕜 := ℝ) (Set.toFinite _)).isClosed hx
  exact measure_mono_null h2 (hull3_null b c d)

theorem corner_extreme (a b c d : Space) (hv : volume (convexHull ℝ ({a, b, c, d} : Set Space)) ≠ 0) :
    ({a, b, c, d} : Set Space) ⊆ (convexHull ℝ ({a, b, c, d} : Set Space)).extremePoints ℝ := by
  intro x hx
  by_contra hne
  rcases hx with h | h | h | h
  · rw [h] at hne; exact hv (null_of_not_extreme _ _ _ _ hne)
  · have e : ({a, b, c, d} : Set Space) = {b, a, c, d} := Set.insert_comm _ _ _
    rw [e] at hne hv; rw [h] at hne; exact hv (null_of_not_extreme _ _ _ _ hne)
  · have e : ({a, b, c, d} : Set Space) = {c, a, b, d} := by
      ext y; simp only [mem_insert_iff, mem_singleton_iff]; tauto
    rw [e] at hne hv; rw [h] at hne; exact hv (null_of_not_extreme _ _ _ _ hne)
  · have e : ({a, b, c, d} : Set Space) = {d, a, b, c} := by
      ext y; simp only [mem_insert_iff, mem_singleton_iff]; tauto
    rw [mem_singleton_iff] at h
    rw [e] at hne hv; rw [h] at hne; exact hv (null_of_not_extreme _ _ _ _ hne)

theorem iso_extreme (g : Space ≃ᵃⁱ[ℝ] Space) (S : Set Space) (x : Space)
    (hx : g x ∈ (g '' S).extremePoints ℝ) : x ∈ S.extremePoints ℝ := by
  rw [mem_extremePoints] at hx ⊢
  obtain ⟨hxS, hx2⟩ := hx
  refine ⟨?_, fun y hy z hz hseg => ?_⟩
  · obtain ⟨w, hw, e⟩ := hxS; rwa [← g.injective e]
  · have hs : g x ∈ openSegment ℝ (g y) (g z) := by
      have := image_openSegment ℝ g.toAffineEquiv.toAffineMap y z
      have h' : g x ∈ (g.toAffineEquiv.toAffineMap) '' openSegment ℝ y z := ⟨x, hseg, rfl⟩
      rw [this] at h'; exact h'
    obtain ⟨e1, e2⟩ := hx2 (g y) ⟨y, hy, rfl⟩ (g z) ⟨z, hz, rfl⟩ hs
    exact ⟨g.injective e1, g.injective e2⟩

theorem corners_of_congr (A B C D A' B' C' D' : Space) (g : Space ≃ᵃⁱ[ℝ] Space)
    (h : g '' convexHull ℝ {A, B, C, D} = convexHull ℝ {A', B', C', D'})
    (hv : volume (convexHull ℝ ({A', B', C', D'} : Set Space)) ≠ 0) :
    g '' {A, B, C, D} = {A', B', C', D'} := by
  have hm : MeasurableSet (convexHull ℝ ({A, B, C, D} : Set Space)) :=
    (Set.Finite.isCompact_convexHull (𝕜 := ℝ) (Set.toFinite _)).isClosed.measurableSet
  have hv' : volume (convexHull ℝ ({A, B, C, D} : Set Space)) ≠ 0 := by
    rw [← volume_iso_image g _ hm, h]; exact hv
  have e : g.symm '' convexHull ℝ ({A', B', C', D'} : Set Space) = convexHull ℝ {A, B, C, D} := by
    rw [← h, Set.image_image]; simp
  apply Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    have hxe := corner_extreme _ _ _ _ hv' hx
    exact extremePoints_convexHull_subset
      (iso_extreme g.symm _ (g x) (by rw [e, g.symm_apply_apply]; exact hxe))
  · intro y hy
    have hye := corner_extreme _ _ _ _ hv hy
    have hy' : y ∈ g '' convexHull ℝ ({A, B, C, D} : Set Space) := by
      rw [h]; exact subset_convexHull ℝ _ hy
    obtain ⟨x, -, rfl⟩ := hy'
    exact ⟨x, extremePoints_convexHull_subset (iso_extreme g _ x (by rw [h]; exact hye)), rfl⟩

theorem edgeDet_eq (A B C D : Space) : edgeDet A B C D = rdet (B - A) (C - A) (D - A) := by
  simp [edgeDet, rdet]

theorem rdet_map (L : Space →ₗ[ℝ] Space) (u v w : Space) :
    rdet (L u) (L v) (L w) = LinearMap.det L * rdet u v w := by
  rw [← det_colMap, ← det_colMap, ← LinearMap.det_comp]
  congr 1
  refine LinearMap.ext fun x => ?_
  simp [colMap_apply]

theorem iso_vsub (g : Space ≃ᵃⁱ[ℝ] Space) (X Y : Space) :
    g X - g Y = (g.linearIsometryEquiv.toLinearEquiv : Space →ₗ[ℝ] Space) (X - Y) :=
  (g.map_vsub X Y).symm

theorem edgeDet_iso (g : Space ≃ᵃⁱ[ℝ] Space) (A B C D : Space) :
    edgeDet (g A) (g B) (g C) (g D) = isoDet g * edgeDet A B C D := by
  rw [edgeDet_eq, edgeDet_eq, isoDet, ← rdet_map, iso_vsub, iso_vsub, iso_vsub]

theorem iso_eq_refl (g : Space ≃ᵃⁱ[ℝ] Space) (A B C D : Space) (hv : edgeDet A B C D ≠ 0)
    (hA : g A = A) (hB : g B = B) (hC : g C = C) (hD : g D = D) : g = AffineIsometryEquiv.refl ℝ Space := by
  have hu := iso_vsub g B A
  have hv2 := iso_vsub g C A
  have hw := iso_vsub g D A
  rw [hA] at hu hv2 hw
  rw [hB] at hu; rw [hC] at hv2; rw [hD] at hw
  have hcomp : (g.linearIsometryEquiv.toLinearEquiv : Space →ₗ[ℝ] Space) ∘ₗ colMap (B - A) (C - A) (D - A) =
      colMap (B - A) (C - A) (D - A) := LinearMap.ext fun x => by
    simp only [LinearMap.comp_apply, colMap_apply, map_add, map_smul, ← hu, ← hv2, ← hw]
  have hdet : LinearMap.det (colMap (B - A) (C - A) (D - A)) ≠ 0 := by
    rw [det_colMap, ← edgeDet_eq]; exact hv
  have hLid : ∀ y, (g.linearIsometryEquiv.toLinearEquiv : Space →ₗ[ℝ] Space) y = y := fun y => by
    obtain ⟨x, hx⟩ := (LinearMap.equivOfDetNeZero _ hdet).surjective y
    have hx' : colMap (B - A) (C - A) (D - A) x = y := hx
    rw [← hx']; exact LinearMap.congr_fun hcomp x
  ext x : 1
  have h1 := iso_vsub g x A
  rw [hLid, hA] at h1
  have : g x = x := sub_left_injective h1
  simpa using this

theorem index_of_congr (g : Space ≃ᵃⁱ[ℝ] Space) (P Q : Fin 4 → Space)
    (h : g '' convexHull ℝ {P 0, P 1, P 2, P 3} = convexHull ℝ {Q 0, Q 1, Q 2, Q 3})
    (hv : volume (convexHull ℝ ({Q 0, Q 1, Q 2, Q 3} : Set Space)) ≠ 0) :
    ∃ f : Fin 4 → Fin 4, ∀ i, g (P i) = Q (f i) := by
  have hc := corners_of_congr _ _ _ _ _ _ _ _ g h hv
  have hm : ∀ i, ∃ j, g (P i) = Q j := fun i => by
    have hi : g (P i) ∈ ({Q 0, Q 1, Q 2, Q 3} : Set Space) := by
      rw [← hc]; refine ⟨P i, ?_, rfl⟩; fin_cases i <;> simp
    rcases hi with e | e | e | e
    exacts [⟨0, e⟩, ⟨1, e⟩, ⟨2, e⟩, ⟨3, e⟩]
  choose f hf using hm
  exact ⟨f, hf⟩

theorem isoDet_of_corners (g : Space ≃ᵃⁱ[ℝ] Space) (A B C D : Space) (hd : edgeDet A B C D ≠ 0) :
    isoDet g = edgeDet (g A) (g B) (g C) (g D) / edgeDet A B C D :=
  eq_div_of_mul_eq hd (edgeDet_iso g A B C D).symm

theorem scaleSet_hull (k : ℝ) (A B C D : Space) :
    scaleSet k (convexHull ℝ {A, B, C, D}) = convexHull ℝ {k • A, k • B, k • C, k • D} := by
  have e := (k • (LinearMap.id : Space →ₗ[ℝ] Space)).toAffineMap.image_convexHull ({A, B, C, D} : Set Space)
  have e1 : (⇑(k • (LinearMap.id : Space →ₗ[ℝ] Space)).toAffineMap : Space → Space) = fun x => k • x := rfl
  rw [e1] at e
  rw [scaleSet, e]; simp only [Set.image_insert_eq, Set.image_singleton]

theorem dist_of_sq {a b c d : Space} (h : dist a b ^ 2 = dist c d ^ 2) : dist a b = dist c d :=
  (sq_eq_sq₀ dist_nonneg dist_nonneg).1 h

theorem iso_affine3 (g : Space ≃ᵃⁱ[ℝ] Space) (A B C D X : Space) (s t u : ℝ)
    (h : X - A = s • (B - A) + t • (C - A) + u • (D - A)) :
    g X = g A + s • (g B - g A) + t • (g C - g A) + u • (g D - g A) := by
  have e := iso_vsub g X A
  rw [h, map_add, map_add, map_smul, map_smul, map_smul, ← iso_vsub, ← iso_vsub, ← iso_vsub] at e
  rw [eq_add_of_sub_eq' e]; abel

theorem similar_of_lengths (k : ℝ) (hk : 0 ≤ k) (A B C D : Space) (lAB lAC lAD lBC lBD lCD : ℝ)
    (h : ScaledLengths k A B C D lAB lAC lAD lBC lBD lCD) (A' B' C' D' : Space)
    (hAB : dist A' B' = lAB) (hAC : dist A' C' = lAC) (hAD : dist A' D' = lAD) (hBC : dist B' C' = lBC)
    (hBD : dist B' D' = lBD) (hCD : dist C' D' = lCD) :
    ∃ g : Space ≃ᵃⁱ[ℝ] Space, g (k • A) = A' ∧ g (k • B) = B' ∧ g (k • C) = C' ∧ g (k • D) = D' ∧
      g '' scaleSet k (convexHull ℝ {A, B, C, D}) = convexHull ℝ {A', B', C', D'} := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have hs : ∀ X Y : Space, dist (k • X) (k • Y) = k * dist X Y := fun X Y => by
    rw [dist_smul₀, Real.norm_of_nonneg hk]
  rw [scaleSet_hull]
  exact congr_of_lengths _ _ _ _ _ _ _ _ (by rw [hs, h1, hAB]) (by rw [hs, h2, hAC]) (by rw [hs, h3, hAD])
    (by rw [hs, h4, hBC]) (by rw [hs, h5, hBD]) (by rw [hs, h6, hCD])

end GoldbergRevisited
