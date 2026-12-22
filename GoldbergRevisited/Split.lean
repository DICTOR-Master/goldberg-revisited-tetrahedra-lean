module

public import GoldbergRevisited.Transfer

@[expose] public section

/-!
# Pieces of a space-filler: the split lemma and the clipping lemma

* `fillsSpace_of_split` (**split lemma**): if `Q` fills space and `Q` is the union of finitely many isometric copies
  `τ j '' P` of a compact convex set `P`, all inside `Q`, with pairwise disjoint interiors, then `P` fills space.
  The tiling: every copy `g i '' Q` of the tiling of `Q` is cut into the copies `g i '' (τ j '' P)` (index
  `ι × Fin n`); they cover, their interiors are disjoint (inside one copy of `Q` by hypothesis, across copies
  because the copies of `Q` have disjoint interiors), and they are locally finite because the copies of `Q` are.
  `P` has non-empty interior: otherwise every `τ j '' P` would be a closed convex set with empty interior, hence
  null (its frontier is null), and so would `Q`, which has non-empty interior.
* `disjoint_interior_of_sides`: two sets on the two sides of a plane have disjoint interiors.
* `clip_subset` (**clipping lemma**): for a linear functional `f`, the part `f ≤ c` of the convex hull of `S ∪ T`
  (`f ≤ c` on `S`, `f > c` on `T`) lies in a convex set `K` that contains `S` and, for every `s ∈ S`, `t ∈ T`, the
  point where the segment `[s, t]` crosses the plane `f = c`. Proof: the crossing point of `[p, q]` depends on `p`
  and on `q` by central projection, which carries convex combinations to convex combinations, so the crossing
  points of all `p ∈ hull S`, `q ∈ hull T` lie in `K`; a point `x` of `[p, q]` with `f x ≤ c` lies between `p` and
  the crossing point.
* `isoR`: the isometry `z ↦ t + A z` for a real matrix `A` with orthonormal columns (`OrthoR A`).
-/

namespace GoldbergRevisited

open Set MeasureTheory

/-! ## Isometries from real matrices -/

/-- the linear map with real matrix `A` -/
noncomputable def matL (A : Fin 3 → Fin 3 → ℝ) : Space →ₗ[ℝ] Space where
  toFun z := WithLp.toLp 2 fun i => A i 0 * z 0 + A i 1 * z 1 + A i 2 * z 2
  map_add' x y := by ext i; simp only [PiLp.add_apply]; ring
  map_smul' a x := by ext i; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

theorem matL_apply (A : Fin 3 → Fin 3 → ℝ) (z : Space) (i : Fin 3) :
    matL A z i = A i 0 * z 0 + A i 1 * z 1 + A i 2 * z 2 := rfl

/-- the columns of `A` are orthonormal -/
def OrthoR (A : Fin 3 → Fin 3 → ℝ) : Prop :=
  A 0 0 * A 0 0 + A 1 0 * A 1 0 + A 2 0 * A 2 0 = 1 ∧ A 0 1 * A 0 1 + A 1 1 * A 1 1 + A 2 1 * A 2 1 = 1 ∧
  A 0 2 * A 0 2 + A 1 2 * A 1 2 + A 2 2 * A 2 2 = 1 ∧ A 0 0 * A 0 1 + A 1 0 * A 1 1 + A 2 0 * A 2 1 = 0 ∧
  A 0 0 * A 0 2 + A 1 0 * A 1 2 + A 2 0 * A 2 2 = 0 ∧ A 0 1 * A 0 2 + A 1 1 * A 1 2 + A 2 1 * A 2 2 = 0

theorem norm_matL {A : Fin 3 → Fin 3 → ℝ} (h : OrthoR A) (z : Space) : ‖matL A z‖ = ‖z‖ := by
  obtain ⟨e00, e11, e22, e01, e02, e12⟩ := h
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, matL_apply]
  linear_combination (z 0) ^ 2 * e00 + (z 1) ^ 2 * e11 + (z 2) ^ 2 * e22 + 2 * z 0 * z 1 * e01 +
    2 * z 0 * z 2 * e02 + 2 * z 1 * z 2 * e12

/-- the isometry `z ↦ t + A z` -/
noncomputable def isoR (A : Fin 3 → Fin 3 → ℝ) (h : OrthoR A) (t : Space) : Space ≃ᵃⁱ[ℝ] Space :=
  (LinearIsometry.toLinearIsometryEquiv ⟨matL A, fun z => norm_matL h z⟩ rfl).toAffineIsometryEquiv.trans
    (AffineIsometryEquiv.constVAdd ℝ Space t)

theorem isoR_apply (A : Fin 3 → Fin 3 → ℝ) (h : OrthoR A) (t z : Space) : isoR A h t z = t + matL A z := rfl

theorem isoR_coord (A : Fin 3 → Fin 3 → ℝ) (h : OrthoR A) (t z : Space) (i : Fin 3) :
    isoR A h t z i = t i + (A i 0 * z 0 + A i 1 * z 1 + A i 2 * z 2) := rfl

/-! ## The split lemma -/

/-- a closed convex set with empty interior is null -/
theorem volume_eq_zero_of_interior_eq_empty {S : Set Space} (hc : Convex ℝ S) (hcl : IsClosed S)
    (hi : interior S = ∅) : volume S = 0 := by
  have hf := hc.addHaar_frontier volume
  rwa [frontier, hcl.closure_eq, hi, sdiff_empty] at hf

theorem interior_isometry_image (g : Space ≃ᵃⁱ[ℝ] Space) (S : Set Space) :
    interior (g '' S) = g '' interior S := by
  rw [← AffineIsometryEquiv.coe_toHomeomorph, ← Homeomorph.image_interior]

/-- **the split lemma**: if `Q` fills space and is the union of the isometric copies `τ j '' P` (`j < n`) of a
compact convex set `P`, all inside `Q`, with pairwise disjoint interiors, then `P` fills space -/
theorem fillsSpace_of_split {n : ℕ} {Q P : Set Space} (hQ : FillsSpace Q) (τ : Fin n → Space ≃ᵃⁱ[ℝ] Space)
    (hPc : IsCompact P) (hPv : Convex ℝ P) (hsub : ∀ j, τ j '' P ⊆ Q) (hcov : Q ⊆ ⋃ j, τ j '' P)
    (hdis : Pairwise fun j k => Disjoint (interior (τ j '' P)) (interior (τ k '' P))) : FillsSpace P := by
  obtain ⟨ι, g, ⟨_, _, hQi⟩, hι, hcovQ, hdisQ, hfinQ⟩ := hQ
  have hPi : (interior P).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    have hnull : ∀ j, volume (τ j '' P) = 0 := fun j =>
      volume_eq_zero_of_interior_eq_empty (hPv.affine_image (τ j).toAffineEquiv.toAffineMap)
        (hPc.image (τ j).continuous).isClosed (by rw [interior_isometry_image, h, image_empty])
    have hQ0 : volume Q = 0 := measure_mono_null hcov (measure_iUnion_null hnull)
    exact hQi.ne_empty (interior_eq_empty_of_null hQ0)
  have himg : ∀ i j, ((τ j).trans (g i)) '' P = g i '' (τ j '' P) := by
    intro i j
    rw [image_image]
    rfl
  refine ⟨ι × Fin n, fun p => (τ p.2).trans (g p.1), ⟨hPc, hPv, hPi⟩, inferInstance, ?_, ?_, ?_⟩
  · ext z
    simp only [mem_iUnion, mem_univ, iff_true]
    have hz : z ∈ ⋃ i, g i '' Q := hcovQ.symm ▸ mem_univ z
    obtain ⟨i, w, hw, rfl⟩ := mem_iUnion.mp hz
    obtain ⟨j, hj⟩ := mem_iUnion.mp (hcov hw)
    exact ⟨(i, j), by rw [himg]; exact ⟨w, hj, rfl⟩⟩
  · rintro ⟨i, j⟩ ⟨i', j'⟩ hne
    dsimp only
    rw [himg, himg]
    by_cases hii : i = i'
    · subst hii
      have hjj : j ≠ j' := fun h => hne (by rw [h])
      rw [interior_isometry_image (g i), interior_isometry_image (g i), Set.disjoint_image_iff (g i).injective]
      exact hdis hjj
    · exact Disjoint.mono (interior_mono (image_mono (hsub j))) (interior_mono (image_mono (hsub j')))
        (hdisQ hii)
  · intro B hB
    apply ((hfinQ B hB).prod (Set.finite_univ : (univ : Set (Fin n)).Finite)).subset
    rintro ⟨i, j⟩ ⟨z, hz, hzB⟩
    dsimp only at hz
    rw [himg] at hz
    exact ⟨⟨z, image_mono (hsub j) hz, hzB⟩, mem_univ _⟩

/-- the split lemma for two pieces `P` and `σ '' P` -/
theorem fillsSpace_of_split2 {Q P : Set Space} (hQ : FillsSpace Q) (σ : Space ≃ᵃⁱ[ℝ] Space) (hPc : IsCompact P)
    (hPv : Convex ℝ P) (h₁ : P ⊆ Q) (h₂ : σ '' P ⊆ Q) (hcov : Q ⊆ P ∪ σ '' P)
    (hdis : Disjoint (interior P) (interior (σ '' P))) : FillsSpace P := by
  refine fillsSpace_of_split hQ ![AffineIsometryEquiv.refl ℝ Space, σ] hPc hPv ?_ ?_ ?_
  · intro j
    fin_cases j
    · simpa using h₁
    · simpa using h₂
  · intro z hz
    simp only [mem_iUnion]
    rcases hcov hz with hz | hz
    · exact ⟨0, by simpa using hz⟩
    · exact ⟨1, by simpa using hz⟩
  · intro j k hjk
    fin_cases j <;> fin_cases k
    · exact absurd rfl hjk
    · simpa using hdis
    · simpa using hdis.symm
    · exact absurd rfl hjk

/-- two sets on the two sides of the plane `N · z = c` (`N ≠ 0`) have disjoint interiors -/
theorem disjoint_interior_of_sides {N : Space} (hN : N ≠ 0) {c : ℝ} {X Y : Set Space}
    (hX : ∀ z ∈ X, inner ℝ N z ≤ c) (hY : ∀ z ∈ Y, c ≤ inner ℝ N z) :
    Disjoint (interior X) (interior Y) := by
  rw [Set.disjoint_iff_inter_eq_empty, ← interior_inter]
  apply interior_eq_empty_of_null
  apply measure_mono_null _ (volume_plane hN c)
  rintro z ⟨hx, hy⟩
  exact le_antisymm (hX z hx) (hY z hy)

/-! ## The clipping lemma -/

theorem combo_le {x y c a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (hx : x ≤ c) (hy : y ≤ c) :
    a * x + b * y ≤ c :=
  calc a * x + b * y ≤ a * c + b * c := add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
    _ = c := by rw [← add_mul, hab, one_mul]

theorem combo_lt {x y c a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (hx : c < x) (hy : c < y) :
    c < a * x + b * y := by
  have hm : 0 < min (x - c) (y - c) := lt_min (by linarith) (by linarith)
  have h1 : a * min (x - c) (y - c) ≤ a * (x - c) := mul_le_mul_of_nonneg_left (min_le_left _ _) ha
  have h2 : b * min (x - c) (y - c) ≤ b * (y - c) := mul_le_mul_of_nonneg_left (min_le_right _ _) hb
  have h3 : a * min (x - c) (y - c) + b * min (x - c) (y - c) = min (x - c) (y - c) := by
    rw [← add_mul, hab, one_mul]
  have h4 : a * (x - c) + b * (y - c) = a * x + b * y - c := by linear_combination (-c) * hab
  linarith

/-- the point where the segment `[p, q]` crosses the plane `f = c` -/
noncomputable def cross (f : Space → ℝ) (c : ℝ) (p q : Space) : Space :=
  p + ((c - f p) / (f q - f p)) • (q - p)

/-- the crossing point depends on `p` by central projection from `q`: convex combinations go to convex
combinations -/
theorem cross_combo_left {f : Space → ℝ} (hf : IsLinearMap ℝ f) {c : ℝ} {p₁ p₂ q : Space} {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (h₁ : f p₁ ≤ c) (h₂ : f p₂ ≤ c) (hq : c < f q) :
    ∃ w₁ w₂ : ℝ, 0 ≤ w₁ ∧ 0 ≤ w₂ ∧ w₁ + w₂ = 1 ∧
      cross f c (a • p₁ + b • p₂) q = w₁ • cross f c p₁ q + w₂ • cross f c p₂ q := by
  have hfp : f (a • p₁ + b • p₂) = a * f p₁ + b * f p₂ := by
    rw [hf.map_add, hf.map_smul, hf.map_smul, smul_eq_mul, smul_eq_mul]
  have hD₁ : 0 < f q - f p₁ := by linarith
  have hD₂ : 0 < f q - f p₂ := by linarith
  have hD : 0 < f q - (a * f p₁ + b * f p₂) := by linarith [combo_le ha hb hab h₁ h₂]
  refine ⟨a * (f q - f p₁) / (f q - (a * f p₁ + b * f p₂)), b * (f q - f p₂) / (f q - (a * f p₁ + b * f p₂)),
    by positivity, by positivity, ?_, ?_⟩
  · field_simp
    linear_combination (f q) * hab
  · rw [cross, cross, cross, hfp]
    ext i
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    field_simp
    have hb' : b = 1 - a := by linarith
    subst hb'
    ring

/-- the crossing point depends on `q` by central projection from `p` -/
theorem cross_combo_right {f : Space → ℝ} (hf : IsLinearMap ℝ f) {c : ℝ} {p q₁ q₂ : Space} {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (hp : f p ≤ c) (h₁ : c < f q₁) (h₂ : c < f q₂) :
    ∃ w₁ w₂ : ℝ, 0 ≤ w₁ ∧ 0 ≤ w₂ ∧ w₁ + w₂ = 1 ∧
      cross f c p (a • q₁ + b • q₂) = w₁ • cross f c p q₁ + w₂ • cross f c p q₂ := by
  have hfq : f (a • q₁ + b • q₂) = a * f q₁ + b * f q₂ := by
    rw [hf.map_add, hf.map_smul, hf.map_smul, smul_eq_mul, smul_eq_mul]
  have hD₁ : 0 < f q₁ - f p := by linarith
  have hD₂ : 0 < f q₂ - f p := by linarith
  have hD : 0 < a * f q₁ + b * f q₂ - f p := by linarith [combo_lt ha hb hab h₁ h₂]
  refine ⟨a * (f q₁ - f p) / (a * f q₁ + b * f q₂ - f p), b * (f q₂ - f p) / (a * f q₁ + b * f q₂ - f p),
    by positivity, by positivity, ?_, ?_⟩
  · field_simp
    linear_combination (- f p) * hab
  · rw [cross, cross, cross, hfq]
    ext i
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    field_simp
    have hb' : b = 1 - a := by linarith
    subst hb'
    ring

/-- the crossing point is the point of the segment where `f = c` -/
theorem cross_eq_of {f : Space → ℝ} (hf : IsLinearMap ℝ f) {c : ℝ} {s t y : Space} (hst : f s < f t) (θ : ℝ)
    (hy : y = s + θ • (t - s)) (hfy : f y = c) : cross f c s t = y := by
  have e : f y = f s + θ * (f t - f s) := by
    rw [hy, hf.map_add, hf.map_smul, hf.map_sub, smul_eq_mul]
  have hθ : θ = (c - f s) / (f t - f s) := by
    rw [eq_div_iff (by linarith)]; linarith
  rw [cross, hy, hθ]

/-- the functional `z ↦ N · z` is linear -/
theorem isLinearMap_inner (N : Space) : IsLinearMap ℝ (fun z : Space => inner ℝ N z) :=
  ⟨fun x y => inner_add_right N x y, fun r x => by simp [real_inner_smul_right]⟩

/-- **the clipping lemma**: the part `f ≤ c` of `convexHull (S ∪ T)` lies in the convex set `K` if `K` contains
`S` (where `f ≤ c`) and every crossing point of a segment `[s, t]`, `s ∈ S`, `t ∈ T` (where `f > c`) -/
theorem clip_subset {f : Space → ℝ} (hf : IsLinearMap ℝ f) {c : ℝ} {S T K : Set Space} (hK : Convex ℝ K)
    (hS : ∀ s ∈ S, s ∈ K ∧ f s ≤ c) (hT : ∀ t ∈ T, c < f t)
    (hST : ∀ s ∈ S, ∀ t ∈ T, cross f c s t ∈ K) :
    convexHull ℝ (S ∪ T) ∩ {z | f z ≤ c} ⊆ K := by
  -- the hull of `S` lies in `K` and in `f ≤ c`; the hull of `T` in `f > c`
  have hSK : convexHull ℝ S ⊆ K := convexHull_min (fun s hs => (hS s hs).1) hK
  have hSf : convexHull ℝ S ⊆ {z | f z ≤ c} :=
    convexHull_min (fun s hs => (hS s hs).2) (convex_halfSpace_le hf c)
  have hTf : convexHull ℝ T ⊆ {z | c < f z} := convexHull_min (fun t ht => hT t ht) (convex_halfSpace_gt hf c)
  -- step A: crossing points of `p ∈ hull S` and `t ∈ T`
  have hA : ∀ t ∈ T, ∀ p ∈ convexHull ℝ S, cross f c p t ∈ K := by
    intro t ht
    have hM : Convex ℝ {p | f p ≤ c ∧ cross f c p t ∈ K} := by
      intro p₁ hp₁ p₂ hp₂ a b ha hb hab
      obtain ⟨w₁, w₂, hw₁, hw₂, hw, he⟩ := cross_combo_left hf ha hb hab hp₁.1 hp₂.1 (hT t ht)
      refine ⟨?_, ?_⟩
      · show f (a • p₁ + b • p₂) ≤ c
        rw [hf.map_add, hf.map_smul, hf.map_smul, smul_eq_mul, smul_eq_mul]
        exact combo_le ha hb hab hp₁.1 hp₂.1
      · show cross f c (a • p₁ + b • p₂) t ∈ K
        rw [he]
        exact hK hp₁.2 hp₂.2 hw₁ hw₂ hw
    intro p hp
    exact (convexHull_min (fun s hs => (⟨(hS s hs).2, hST s hs t ht⟩ : f s ≤ c ∧ cross f c s t ∈ K)) hM hp).2
  -- step B: crossing points of `p ∈ hull S` and `q ∈ hull T`
  have hB : ∀ p ∈ convexHull ℝ S, ∀ q ∈ convexHull ℝ T, cross f c p q ∈ K := by
    intro p hp
    have hN : Convex ℝ {q | c < f q ∧ cross f c p q ∈ K} := by
      intro q₁ hq₁ q₂ hq₂ a b ha hb hab
      obtain ⟨w₁, w₂, hw₁, hw₂, hw, he⟩ := cross_combo_right hf ha hb hab (hSf hp) hq₁.1 hq₂.1
      refine ⟨?_, ?_⟩
      · show c < f (a • q₁ + b • q₂)
        rw [hf.map_add, hf.map_smul, hf.map_smul, smul_eq_mul, smul_eq_mul]
        exact combo_lt ha hb hab hq₁.1 hq₂.1
      · show cross f c p (a • q₁ + b • q₂) ∈ K
        rw [he]
        exact hK hq₁.2 hq₂.2 hw₁ hw₂ hw
    intro q hq
    exact (convexHull_min (fun t ht => (⟨hT t ht, hA t ht p hp⟩ : c < f t ∧ cross f c p t ∈ K)) hN hq).2
  -- step C: a point of `[p, q]` with `f ≤ c` lies between `p` and the crossing point
  rintro x ⟨hx, hxc⟩
  simp only [mem_ofPred_eq] at hxc
  rcases S.eq_empty_or_nonempty with hS0 | hSne
  · rw [hS0, empty_union] at hx
    exact absurd hxc (not_le.mpr (hTf hx))
  rcases T.eq_empty_or_nonempty with hT0 | hTne
  · rw [hT0, union_empty] at hx
    exact hSK hx
  rw [convexHull_union hSne hTne, mem_convexJoin] at hx
  obtain ⟨p, hp, q, hq, α, β, hα, hβ, hαβ, rfl⟩ := hx
  have hfp : f p ≤ c := hSf hp
  have hfq : c < f q := hTf hq
  have hfx : f (α • p + β • q) = α * f p + β * f q := by
    rw [hf.map_add, hf.map_smul, hf.map_smul, smul_eq_mul, smul_eq_mul]
  rw [hfx] at hxc
  have hD : 0 < f q - f p := by linarith
  set θ := (c - f p) / (f q - f p) with hθ
  have hθ0 : 0 ≤ θ := div_nonneg (by linarith) hD.le
  have hβθ : β ≤ θ := by
    rw [hθ, le_div_iff₀ hD]
    have : α = 1 - β := by linarith
    subst this
    nlinarith
  have hcr : cross f c p q = p + θ • (q - p) := rfl
  rcases hθ0.eq_or_lt with h0 | hpos
  · have hβ0 : β = 0 := le_antisymm (h0 ▸ hβθ) hβ
    have hα1 : α = 1 := by linarith
    rw [hβ0, hα1, one_smul, zero_smul, add_zero]
    exact hSK hp
  · have hmem := hK (hSK hp) (hB p hp q hq) (sub_nonneg.mpr ((div_le_one hpos).mpr hβθ))
      (div_nonneg hβ hpos.le) (sub_add_cancel 1 (β / θ))
    convert hmem using 1
    rw [hcr]
    have hα' : α = 1 - β := by linarith
    subst hα'
    ext i
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    field_simp
    ring

end GoldbergRevisited
