module

public import GoldbergRevisited.Split
public import GoldbergRevisited.CubePyramid

@[expose] public section

/-!
# Truncated triangular prisms

`tp O d u v`: the convex hull of the six points `O i + u i • d` and `O i + v i • d` (`i = 0, 1, 2`): the prism over
the triangle `O 0, O 1, O 2` with lateral direction `d`, cut by the plane through the three points at heights `u`
and by the plane through the three points at heights `v`. Every truncated prism of Goldberg's table is of this form;
so are the trapezoidal pyramids (one lateral edge of length zero, `u i = v i`) and the tetrahedra (two lateral edges
of length zero).

* `fr O d a b t`: the point with coordinates `(a, b, t)` in the frame `O 0; O 1 - O 0, O 2 - O 0, d`; `lo u a b`: the
  height of the plane through the points at heights `u` over the point `(a, b)` of the triangle.
* `fr_mem_tp`, `tp_sub` (**both descriptions of a truncated prism**): `tp O d u v` (for `u ≤ v`) is exactly the set
  of points `fr O d a b t` with `a, b ≥ 0`, `a + b ≤ 1`, `lo u a b ≤ t ≤ lo v a b`.
* `tp_slice`: for `u ≤ v ≤ w`, `tp O d u w = tp O d u v ∪ tp O d v w`.
* `tp_disjoint`: for `u ≤ v ≤ v' ≤ w` and a non-degenerate frame, `tp O d u v` and `tp O d v' w` have disjoint
  interiors (they lie on the two sides of the plane through the points at heights `v`).
* `image_tp`: an isometry that permutes the lateral lines of the frame carries a truncated prism to a truncated
  prism.
* `tp_prism_fillsSpace`: a prism with parallel end faces, `tp O d u (u + T)` with `T ≠ 0` and a non-degenerate
  frame, fills space. It is the image of the standard prism (corners `0, e₁, e₂, e₃, e₁ + e₃, e₂ + e₃`) under an
  invertible affine map; the standard prism and its point reflection in `(1/2, 1/2, 1/2)` fill the unit cube
  (certificate `prismCert`, `decide +kernel`); the point reflection `-I` commutes with every linear map, so
  `Cert.tiles_conj` carries the tiling to every such prism (Goldberg 1972, Table II, 5-I: "n = 2", the prism and
  its point reflection fill a parallelepiped).
-/

namespace GoldbergRevisited

open Set

/-! ## Coordinates -/

theorem inner3 (x y : Space) : inner ℝ x y = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]
  ring

/-- the point with coordinates `(a, b, t)` in the frame `O 0; O 1 - O 0, O 2 - O 0, d` -/
def fr (O : Fin 3 → Space) (d : Space) (a b t : ℝ) : Space :=
  O 0 + a • (O 1 - O 0) + b • (O 2 - O 0) + t • d

/-- the height over `(a, b)` of the plane through the points at heights `u` -/
def lo (u : Fin 3 → ℝ) (a b : ℝ) : ℝ := u 0 + a * (u 1 - u 0) + b * (u 2 - u 0)

/-- the coordinates `(a, b, t)` of a point of the truncated prism between the heights `u` and `v` -/
def InTP (u v : Fin 3 → ℝ) (a b t : ℝ) : Prop :=
  0 ≤ a ∧ 0 ≤ b ∧ a + b ≤ 1 ∧ lo u a b ≤ t ∧ t ≤ lo v a b

/-- **the truncated triangular prism** over `O 0, O 1, O 2` with lateral direction `d`, between the heights `u`
and `v` -/
def tp (O : Fin 3 → Space) (d : Space) (u v : Fin 3 → ℝ) : Set Space :=
  convexHull ℝ (range (fun i => O i + u i • d) ∪ range (fun i => O i + v i • d))

theorem tp_comm (O : Fin 3 → Space) (d : Space) (u v : Fin 3 → ℝ) : tp O d u v = tp O d v u := by
  rw [tp, tp, union_comm]

theorem lo_mono {u v : Fin 3 → ℝ} (h : ∀ i, u i ≤ v i) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b ≤ 1) :
    lo u a b ≤ lo v a b := by
  have e : lo v a b - lo u a b = (1 - a - b) * (v 0 - u 0) + a * (v 1 - u 1) + b * (v 2 - u 2) := by
    simp only [lo]; ring
  have : 0 ≤ (1 - a - b) * (v 0 - u 0) + a * (v 1 - u 1) + b * (v 2 - u 2) :=
    add_nonneg (add_nonneg (mul_nonneg (by linarith) (by linarith [h 0])) (mul_nonneg ha (by linarith [h 1])))
      (mul_nonneg hb (by linarith [h 2]))
  linarith

theorem combo3_mem {K : Set Space} (hK : Convex ℝ K) {p q r : Space} (hp : p ∈ K) (hq : q ∈ K) (hr : r ∈ K)
    {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (h : a + b + c = 1) : a • p + b • q + c • r ∈ K := by
  have := hK.sum_mem (t := Finset.univ) (w := ![a, b, c]) (z := ![p, q, r])
    (by intro i _; fin_cases i <;> simpa) (by simp [Fin.sum_univ_three, h])
    (by intro i _; fin_cases i <;> simpa)
  simpa [Fin.sum_univ_three] using this

theorem lower_mem_tp (O : Fin 3 → Space) (d : Space) (u v : Fin 3 → ℝ) (i : Fin 3) :
    O i + u i • d ∈ tp O d u v := subset_convexHull ℝ _ (Or.inl ⟨i, rfl⟩)

theorem upper_mem_tp (O : Fin 3 → Space) (d : Space) (u v : Fin 3 → ℝ) (i : Fin 3) :
    O i + v i • d ∈ tp O d u v := subset_convexHull ℝ _ (Or.inr ⟨i, rfl⟩)

theorem fr_lo (O : Fin 3 → Space) (d : Space) (u : Fin 3 → ℝ) (a b : ℝ) :
    fr O d a b (lo u a b) = (1 - a - b) • (O 0 + u 0 • d) + a • (O 1 + u 1 • d) + b • (O 2 + u 2 • d) := by
  simp only [fr, lo]
  module

/-- **the points of the coordinate region lie in the truncated prism** -/
theorem fr_mem_tp {O : Fin 3 → Space} {d : Space} {u v : Fin 3 → ℝ} {a b t : ℝ} (h : InTP u v a b t) :
    fr O d a b t ∈ tp O d u v := by
  obtain ⟨ha, hb, hab, h1, h2⟩ := h
  have hK : Convex ℝ (tp O d u v) := convex_convexHull ℝ _
  have hlo : fr O d a b (lo u a b) ∈ tp O d u v := by
    rw [fr_lo]
    exact combo3_mem hK (lower_mem_tp _ _ _ _ 0) (lower_mem_tp _ _ _ _ 1) (lower_mem_tp _ _ _ _ 2)
      (by linarith) ha hb (by ring)
  have hhi : fr O d a b (lo v a b) ∈ tp O d u v := by
    rw [fr_lo]
    exact combo3_mem hK (upper_mem_tp _ _ _ _ 0) (upper_mem_tp _ _ _ _ 1) (upper_mem_tp _ _ _ _ 2)
      (by linarith) ha hb (by ring)
  rcases (h1.trans h2).eq_or_lt with heq | hlt
  · have ht : t = lo u a b := le_antisymm (heq ▸ h2) h1
    rw [ht]; exact hlo
  · have hD : 0 < lo v a b - lo u a b := by linarith
    have hmem := hK hlo hhi (sub_nonneg.mpr ((div_le_one hD).mpr (by linarith)))
      (div_nonneg (by linarith) hD.le) (sub_add_cancel 1 ((t - lo u a b) / (lo v a b - lo u a b)))
    convert hmem using 1
    simp only [fr]
    ext i
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    field_simp
    ring

/-- **every point of the truncated prism has coordinates in the region** (`u ≤ v`) -/
theorem tp_sub {O : Fin 3 → Space} {d : Space} {u v : Fin 3 → ℝ} (huv : ∀ i, u i ≤ v i) {z : Space}
    (hz : z ∈ tp O d u v) : ∃ a b t, InTP u v a b t ∧ z = fr O d a b t := by
  have hH : Convex ℝ {z | ∃ a b t, InTP u v a b t ∧ z = fr O d a b t} := by
    rintro _ ⟨a₁, b₁, t₁, ⟨ha₁, hb₁, hab₁, hl₁, hu₁⟩, rfl⟩ _ ⟨a₂, b₂, t₂, ⟨ha₂, hb₂, hab₂, hl₂, hu₂⟩, rfl⟩ α β hα hβ hαβ
    refine ⟨α * a₁ + β * a₂, α * b₁ + β * b₂, α * t₁ + β * t₂, ⟨by positivity, by positivity, ?_, ?_, ?_⟩, ?_⟩
    · have := combo_le hα hβ hαβ hab₁ hab₂; linarith
    · have e : lo u (α * a₁ + β * a₂) (α * b₁ + β * b₂) = α * lo u a₁ b₁ + β * lo u a₂ b₂ := by
        simp only [lo]; linear_combination (u 0) * hαβ.symm
      rw [e]; exact add_le_add (mul_le_mul_of_nonneg_left hl₁ hα) (mul_le_mul_of_nonneg_left hl₂ hβ)
    · have e : lo v (α * a₁ + β * a₂) (α * b₁ + β * b₂) = α * lo v a₁ b₁ + β * lo v a₂ b₂ := by
        simp only [lo]; linear_combination (v 0) * hαβ.symm
      rw [e]; exact add_le_add (mul_le_mul_of_nonneg_left hu₁ hα) (mul_le_mul_of_nonneg_left hu₂ hβ)
    · have hb' : β = 1 - α := by linarith
      subst hb'
      simp only [fr]
      module
  refine convexHull_min ?_ hH hz
  rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
  · fin_cases i
    · exact ⟨0, 0, u 0, ⟨le_rfl, le_rfl, by norm_num, by simp [lo], by simp [lo, huv 0]⟩, by simp [fr]⟩
    · exact ⟨1, 0, u 1, ⟨by norm_num, le_rfl, by norm_num, by simp [lo], by simp [lo, huv 1]⟩, by simp [fr]⟩
    · exact ⟨0, 1, u 2, ⟨le_rfl, by norm_num, by norm_num, by simp [lo], by simp [lo, huv 2]⟩, by simp [fr]⟩
  · fin_cases i
    · exact ⟨0, 0, v 0, ⟨le_rfl, le_rfl, by norm_num, by simp [lo, huv 0], by simp [lo]⟩, by simp [fr]⟩
    · exact ⟨1, 0, v 1, ⟨by norm_num, le_rfl, by norm_num, by simp [lo, huv 1], by simp [lo]⟩, by simp [fr]⟩
    · exact ⟨0, 1, v 2, ⟨le_rfl, by norm_num, by norm_num, by simp [lo, huv 2], by simp [lo]⟩, by simp [fr]⟩

/-- **slicing**: a truncated prism is cut by the plane at intermediate heights into two truncated prisms -/
theorem tp_slice (O : Fin 3 → Space) (d : Space) {u v w : Fin 3 → ℝ} (huv : ∀ i, u i ≤ v i)
    (hvw : ∀ i, v i ≤ w i) : tp O d u w = tp O d u v ∪ tp O d v w := by
  apply Subset.antisymm
  · intro z hz
    obtain ⟨a, b, t, ⟨ha, hb, hab, h1, h2⟩, rfl⟩ := tp_sub (fun i => (huv i).trans (hvw i)) hz
    rcases le_total t (lo v a b) with ht | ht
    · exact Or.inl (fr_mem_tp ⟨ha, hb, hab, h1, ht⟩)
    · exact Or.inr (fr_mem_tp ⟨ha, hb, hab, ht, h2⟩)
  · apply union_subset
    · intro z hz
      obtain ⟨a, b, t, ⟨ha, hb, hab, h1, h2⟩, rfl⟩ := tp_sub huv hz
      exact fr_mem_tp ⟨ha, hb, hab, h1, h2.trans (lo_mono hvw ha hb hab)⟩
    · intro z hz
      obtain ⟨a, b, t, ⟨ha, hb, hab, h1, h2⟩, rfl⟩ := tp_sub hvw hz
      exact fr_mem_tp ⟨ha, hb, hab, (lo_mono huv ha hb hab).trans h1, h2⟩

/-! ## Disjoint interiors -/

/-- the cross product -/
def crossR (x y : Space) : Space := !₂[x 1 * y 2 - x 2 * y 1, x 2 * y 0 - x 0 * y 2, x 0 * y 1 - x 1 * y 0]

theorem inner_crossR (x y z : Space) : inner ℝ (crossR x y) z = rdet x y z := by
  rw [inner3]; simp [crossR, rdet]; ring

/-- **two truncated prisms on the two sides of the plane at heights `v`** (`u ≤ v ≤ v' ≤ w`) have disjoint
interiors, in a non-degenerate frame -/
theorem tp_disjoint (O : Fin 3 → Space) (d : Space) (hO : rdet (O 1 - O 0) (O 2 - O 0) d ≠ 0)
    {u v v' w : Fin 3 → ℝ} (huv : ∀ i, u i ≤ v i) (hvv' : ∀ i, v i ≤ v' i) (hv'w : ∀ i, v' i ≤ w i) :
    Disjoint (interior (tp O d u v)) (interior (tp O d v' w)) := by
  set e₁ := O 1 - O 0 + (v 1 - v 0) • d
  set e₂ := O 2 - O 0 + (v 2 - v 0) • d
  set Δ := rdet (O 1 - O 0) (O 2 - O 0) d
  set N := Δ • crossR e₁ e₂
  have key : ∀ a b t, inner ℝ N (fr O d a b t) =
      inner ℝ N (O 0 + v 0 • d) + (t - lo v a b) * (Δ * Δ) := by
    intro a b t
    simp only [N, e₁, e₂, Δ, inner_smul_left, inner_crossR, RCLike.conj_to_real, rdet, fr, lo, PiLp.add_apply,
      PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    ring
  have hN : N ≠ 0 := by
    intro h0
    have := key 0 0 (v 0 + 1)
    rw [h0, inner_zero_left, inner_zero_left] at this
    simp only [lo] at this
    have : Δ * Δ = 0 := by linarith
    exact hO (mul_self_eq_zero.mp this)
  apply disjoint_interior_of_sides hN (c := inner ℝ N (O 0 + v 0 • d))
  · intro z hz
    obtain ⟨a, b, t, ⟨_, _, _, _, h2⟩, rfl⟩ := tp_sub huv hz
    rw [key]
    nlinarith [mul_self_nonneg Δ]
  · intro z hz
    obtain ⟨a, b, t, ⟨ha, hb, hab, h1, _⟩, rfl⟩ := tp_sub hv'w hz
    rw [key]
    have := (lo_mono hvv' ha hb hab).trans h1
    nlinarith [mul_self_nonneg Δ]

/-! ## Images under isometries -/

/-- **an isometry permuting the lateral lines carries a truncated prism to a truncated prism** -/
theorem image_tp (σ : Space ≃ᵃⁱ[ℝ] Space) (π : Equiv.Perm (Fin 3)) {O : Fin 3 → Space} {d : Space}
    {u v u' v' : Fin 3 → ℝ} (h₁ : ∀ i, σ (O i + u i • d) = O (π i) + u' (π i) • d)
    (h₂ : ∀ i, σ (O i + v i • d) = O (π i) + v' (π i) • d) : σ '' tp O d u v = tp O d u' v' := by
  rw [tp, tp, image_hull, image_union, ← range_comp, ← range_comp]
  have e₁ : ⇑σ ∘ (fun i => O i + u i • d) = (fun i => O i + u' i • d) ∘ π := funext h₁
  have e₂ : ⇑σ ∘ (fun i => O i + v i • d) = (fun i => O i + v' i • d) ∘ π := funext h₂
  rw [e₁, e₂, π.surjective.range_comp, π.surjective.range_comp]

/-! ## Prisms with parallel ends fill space -/

namespace Mot

/-- the matrix of the motion is a multiple of the identity -/
def scalOK (M : Mot) : Bool :=
  M.A 0 1 == 0 && M.A 0 2 == 0 && M.A 1 0 == 0 && M.A 1 2 == 0 && M.A 2 0 == 0 && M.A 2 1 == 0 &&
    M.A 1 1 == M.A 0 0 && M.A 2 2 == M.A 0 0

theorem linR_scal (M : Mot) (h : M.scalOK = true) (z : Space) : M.linR z = (M.A 0 0 : ℝ) • z := by
  simp only [scalOK, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h01, h02⟩, h10⟩, h12⟩, h20⟩, h21⟩, h11⟩, h22⟩ := h
  ext i
  fin_cases i <;> simp [linR_apply, h01, h02, h10, h12, h20, h21, h11, h22]

end Mot

/-- the corners of the standard prism over the triangle `0, e₁, e₂` with lateral edge `e₃` -/
def prismCorners : List Q3 := [![0, 0, 0], ![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![1, 0, 1], ![0, 1, 1]]

/-- the two motions: the identity and the point reflection in `(1/2, 1/2, 1/2)` -/
def prismMots : Fin 2 → Mot := ![
  ⟨![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]], ![0, 0, 0]⟩,
  ⟨![![-1, 0, 0], ![0, -1, 0], ![0, 0, -1]], ![1, 1, 1]⟩]

/-- **the certificate for the standard prism**: it and its point reflection fill the unit cube; lattice `ℤ³`;
separating planes: the axes, `x + y` (between the two prisms), `x + y + z` and `y + z` (between the three
tetrahedra `0 e₁ e₂ e₃`, `e₁ e₂ e₃ (e₁+e₃)`, `e₂ e₃ (e₁+e₃) (e₂+e₃)` of each prism, volume `1/6` each) -/
def prismCert : Cert where
  corners := prismCorners
  m := 2
  mot := prismMots
  basis := idBasis
  reach := 1
  normals := [![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![1, 1, 0], ![1, 1, 1], ![0, 1, 1]]
  tets := [(0, 1, 2, 3), (1, 2, 3, 4), (2, 3, 4, 5)]

/-- **the certificate checks** -/
theorem prismCert_check : prismCert.check = true := by decide +kernel

theorem prismCert_scal : ∀ k, (prismCert.mot k).scalOK = true := by decide +kernel

/-- the linear map of the frame: columns `O 1 - O 0 + (u 1 - u 0) d`, `O 2 - O 0 + (u 2 - u 0) d`, `T d` -/
noncomputable def prismL (O : Fin 3 → Space) (d : Space) (u : Fin 3 → ℝ) (T : ℝ) : Space →ₗ[ℝ] Space :=
  colMap (O 1 - O 0 + (u 1 - u 0) • d) (O 2 - O 0 + (u 2 - u 0) • d) (T • d)

theorem det_prismL (O : Fin 3 → Space) (d : Space) (u : Fin 3 → ℝ) (T : ℝ) :
    LinearMap.det (prismL O d u T) = T * rdet (O 1 - O 0) (O 2 - O 0) d := by
  rw [prismL, det_colMap]
  simp only [rdet, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
  ring

/-- **a prism with parallel end faces fills space** (`T ≠ 0`, non-degenerate frame) -/
theorem tp_prism_fillsSpace (O : Fin 3 → Space) (d : Space) (hO : rdet (O 1 - O 0) (O 2 - O 0) d ≠ 0)
    (u : Fin 3 → ℝ) {T : ℝ} (hT : T ≠ 0) : FillsSpace (tp O d u (fun i => u i + T)) := by
  have hdet : LinearMap.det (prismL O d u T) ≠ 0 := by rw [det_prismL]; exact mul_ne_zero hT hO
  set L : Space ≃L[ℝ] Space := (LinearMap.equivOfDetNeZero _ hdet).toContinuousLinearEquiv
  have hL : ∀ z, L z = prismL O d u T z := fun z => rfl
  have hcomm : ∀ k z, (prismCert.mot k).linR (L z) = L ((prismCert.mot k).linR z) := by
    intro k z
    rw [Mot.linR_scal _ (prismCert_scal k), Mot.linR_scal _ (prismCert_scal k), map_smul]
  have h1 : FillsSpace (L '' prismCert.piece) := ⟨_, _, Cert.tiles_conj prismCert_check L hcomm⟩
  have h2 := fillsSpace_image (AffineIsometryEquiv.constVAdd ℝ Space (O 0 + u 0 • d)) h1
  convert h2 using 1
  rw [Cert.piece, hullL, ← ContinuousLinearEquiv.coe_toLinearEquiv, ← LinearEquiv.coe_toLinearMap,
    LinearMap.image_convexHull, image_hull, tp]
  congr 1
  ext z
  simp only [mem_union, mem_range, mem_image, cornerSet, mem_ofPred_eq, LinearEquiv.coe_toLinearMap,
    ContinuousLinearEquiv.coe_toLinearEquiv, AffineIsometryEquiv.coe_constVAdd, vadd_eq_add, hL]
  have hc : ∀ x : Q3, prismL O d u T (toSp x) = (x 0 : ℝ) • (O 1 - O 0 + (u 1 - u 0) • d) +
      (x 1 : ℝ) • (O 2 - O 0 + (u 2 - u 0) • d) + (x 2 : ℝ) • (T • d) := fun x => rfl
  constructor
  · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · fin_cases i
      · exact ⟨_, ⟨toSp ![0, 0, 0], ⟨_, by simp [prismCert, prismCorners], rfl⟩, rfl⟩, by rw [hc]; simp⟩
      · exact ⟨_, ⟨toSp ![1, 0, 0], ⟨_, by simp [prismCert, prismCorners], rfl⟩, rfl⟩, by rw [hc]; simp; module⟩
      · exact ⟨_, ⟨toSp ![0, 1, 0], ⟨_, by simp [prismCert, prismCorners], rfl⟩, rfl⟩, by rw [hc]; simp; module⟩
    · fin_cases i
      · exact ⟨_, ⟨toSp ![0, 0, 1], ⟨_, by simp [prismCert, prismCorners], rfl⟩, rfl⟩, by rw [hc]; simp; module⟩
      · exact ⟨_, ⟨toSp ![1, 0, 1], ⟨_, by simp [prismCert, prismCorners], rfl⟩, rfl⟩, by rw [hc]; simp; module⟩
      · exact ⟨_, ⟨toSp ![0, 1, 1], ⟨_, by simp [prismCert, prismCorners], rfl⟩, rfl⟩, by rw [hc]; simp; module⟩
  · rintro ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩
    simp only [prismCert, prismCorners, List.mem_cons, List.not_mem_nil, or_false] at hx
    rw [hc]
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl ⟨0, by simp⟩
    · exact Or.inl ⟨1, by simp; module⟩
    · exact Or.inl ⟨2, by simp; module⟩
    · exact Or.inr ⟨0, by simp; module⟩
    · exact Or.inr ⟨1, by simp; module⟩
    · exact Or.inr ⟨2, by simp; module⟩

/-! ## Splitting a truncated prism that fills space -/

theorem isCompact_tp (O : Fin 3 → Space) (d : Space) (u v : Fin 3 → ℝ) : IsCompact (tp O d u v) :=
  ((Set.finite_range _).union (Set.finite_range _)).isCompact_convexHull (𝕜 := ℝ)

theorem range_fin3 {α : Type*} (f : Fin 3 → α) : range f = {f 0, f 1, f 2} := by
  ext x
  simp only [mem_range, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i <;> simp
  · rintro (rfl | rfl | rfl) <;> exact ⟨_, rfl⟩

/-- the corners of a truncated prism, as a set given by a list of points -/
theorem tp_eq_hull {O : Fin 3 → Space} {d : Space} {u v : Fin 3 → ℝ} {S : Set Space}
    (h : ∀ z, z ∈ S ↔ (z = O 0 + u 0 • d ∨ z = O 1 + u 1 • d ∨ z = O 2 + u 2 • d ∨ z = O 0 + v 0 • d ∨
      z = O 1 + v 1 • d ∨ z = O 2 + v 2 • d)) : tp O d u v = convexHull ℝ S := by
  rw [tp]
  congr 1
  ext z
  rw [h, range_fin3, range_fin3]
  simp only [mem_union, mem_insert_iff, mem_singleton_iff]
  tauto

/-- **a truncated prism cut into two congruent halves**: if `tp O d u w` fills space and an isometry carries the
lower part `tp O d u v` onto the upper part `tp O d v w`, then the lower part fills space -/
theorem tp_split_fillsSpace (O : Fin 3 → Space) (d : Space) (hO : rdet (O 1 - O 0) (O 2 - O 0) d ≠ 0)
    {u v w : Fin 3 → ℝ} (huv : ∀ i, u i ≤ v i) (hvw : ∀ i, v i ≤ w i) (hQ : FillsSpace (tp O d u w))
    (σ : Space ≃ᵃⁱ[ℝ] Space) (hσ : σ '' tp O d u v = tp O d v w) : FillsSpace (tp O d u v) := by
  have hslice := tp_slice O d huv hvw
  refine fillsSpace_of_split hQ ![AffineIsometryEquiv.refl ℝ Space, σ] (isCompact_tp _ _ _ _)
    (convex_convexHull ℝ _) ?_ ?_ ?_
  · intro j
    fin_cases j
    · simp only [Fin.zero_eta, Matrix.cons_val_zero, AffineIsometryEquiv.coe_refl, image_id]
      rw [hslice]; exact subset_union_left
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [hσ, hslice]; exact subset_union_right
  · intro z hz
    rw [hslice] at hz
    simp only [mem_iUnion]
    rcases hz with hz | hz
    · exact ⟨0, by simpa using hz⟩
    · exact ⟨1, by simpa [hσ] using hz⟩
  · have hd : Disjoint (interior (tp O d u v)) (interior (tp O d v w)) :=
      tp_disjoint O d hO huv (fun i => le_rfl) hvw
    intro j k hjk
    fin_cases j <;> fin_cases k
    · exact absurd rfl hjk
    · simpa [hσ] using hd
    · simpa [hσ] using hd.symm
    · exact absurd rfl hjk

/-- **a column of three congruent truncated prisms**: if `tp O d ℓ₀ ℓ₃` fills space and an isometry `S` carries
`tp O d ℓ₀ ℓ₁` onto `tp O d ℓ₁ ℓ₂` and that onto `tp O d ℓ₂ ℓ₃`, then `tp O d ℓ₀ ℓ₁` fills space -/
theorem tp_stack3_fillsSpace (O : Fin 3 → Space) (d : Space) (hO : rdet (O 1 - O 0) (O 2 - O 0) d ≠ 0)
    {ℓ₀ ℓ₁ ℓ₂ ℓ₃ : Fin 3 → ℝ} (h₀ : ∀ i, ℓ₀ i ≤ ℓ₁ i) (h₁ : ∀ i, ℓ₁ i ≤ ℓ₂ i) (h₂ : ∀ i, ℓ₂ i ≤ ℓ₃ i)
    (hQ : FillsSpace (tp O d ℓ₀ ℓ₃)) (S : Space ≃ᵃⁱ[ℝ] Space) (hS₁ : S '' tp O d ℓ₀ ℓ₁ = tp O d ℓ₁ ℓ₂)
    (hS₂ : S '' tp O d ℓ₁ ℓ₂ = tp O d ℓ₂ ℓ₃) : FillsSpace (tp O d ℓ₀ ℓ₁) := by
  have e₁ : tp O d ℓ₁ ℓ₃ = tp O d ℓ₁ ℓ₂ ∪ tp O d ℓ₂ ℓ₃ := tp_slice O d h₁ h₂
  have e₀ : tp O d ℓ₀ ℓ₃ = tp O d ℓ₀ ℓ₁ ∪ (tp O d ℓ₁ ℓ₂ ∪ tp O d ℓ₂ ℓ₃) := by
    rw [← e₁]; exact tp_slice O d h₀ (fun i => (h₁ i).trans (h₂ i))
  have hS2 : (S.trans S) '' tp O d ℓ₀ ℓ₁ = tp O d ℓ₂ ℓ₃ := by
    rw [AffineIsometryEquiv.coe_trans, image_comp, hS₁, hS₂]
  have hS2f : (fun a => S (S a)) '' tp O d ℓ₀ ℓ₁ = tp O d ℓ₂ ℓ₃ := by rw [← hS2]; rfl
  refine fillsSpace_of_split hQ ![AffineIsometryEquiv.refl ℝ Space, S, S.trans S] (isCompact_tp _ _ _ _)
    (convex_convexHull ℝ _) ?_ ?_ ?_
  · intro j
    fin_cases j
    · simp only [Fin.zero_eta, Matrix.cons_val_zero, AffineIsometryEquiv.coe_refl, image_id]
      rw [e₀]; exact subset_union_left
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [hS₁, e₀]; exact subset_union_left.trans subset_union_right
    · simp only [Fin.reduceFinMk, Matrix.cons_val]
      rw [hS2, e₀]; exact subset_union_right.trans subset_union_right
  · intro z hz
    rw [e₀] at hz
    simp only [mem_iUnion]
    rcases hz with hz | hz | hz
    · exact ⟨0, by simpa using hz⟩
    · exact ⟨1, by simpa [hS₁] using hz⟩
    · exact ⟨2, by simpa [hS2f] using hz⟩
  · have d01 := tp_disjoint O d hO h₀ (fun i => le_rfl) h₁
    have d12 := tp_disjoint O d hO h₁ (fun i => le_rfl) h₂
    have d02 := tp_disjoint O d hO h₀ h₁ h₂
    intro j k hjk
    fin_cases j <;> fin_cases k
    · exact absurd rfl hjk
    · simpa [hS₁] using d01
    · simpa [hS2f] using d02
    · simpa [hS₁] using d01.symm
    · exact absurd rfl hjk
    · simpa [hS₁, hS2f] using d12
    · simpa [hS2f] using d02.symm
    · simpa [hS₁, hS2f] using d12.symm
    · exact absurd rfl hjk

end GoldbergRevisited
