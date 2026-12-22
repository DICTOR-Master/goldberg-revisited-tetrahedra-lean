module

public import GoldbergRevisited.Basic

@[expose] public section

/-!
# The volume of a tetrahedron, from below

The orthoscheme `T0 = {z | 0 ≤ z₂ ≤ z₁ ≤ z₀ ≤ 1}` and its five images under coordinate permutations cover the unit
cube, which has volume 1; each image has the volume of `T0` (determinant `±1`), so `volume T0 ≥ 1/6`. The convex
hull of `a, b, c, d` contains `a + colMap (b - a) (c - b) (d - c) '' T0` (each point of it is the convex combination
with weights `1 - z₀, z₀ - z₁, z₁ - z₂, z₂`), so its volume is at least `|det(b - a, c - b, d - c)| / 6`.
Only the lower bound is needed: the covering argument compares volumes from below.
-/

namespace GoldbergRevisited

open Set MeasureTheory
open scoped Pointwise

/-- the unit cube in space -/
def cube : Set Space := {z | ∀ i, 0 ≤ z i ∧ z i ≤ 1}

theorem volume_cube : volume cube = 1 := by
  have e : cube = WithLp.ofLp ⁻¹' Icc (0 : Fin 3 → ℝ) 1 := by
    ext z; simp [cube, Pi.le_def, forall_and]
  rw [e, (PiLp.volume_preserving_ofLp (ι := Fin 3)).measure_preimage measurableSet_Icc.nullMeasurableSet, Real.volume_Icc_pi]
  simp

/-- the orthoscheme `0 ≤ z₂ ≤ z₁ ≤ z₀ ≤ 1` -/
def T0 : Set Space := {z | 0 ≤ z 2 ∧ z 2 ≤ z 1 ∧ z 1 ≤ z 0 ∧ z 0 ≤ 1}

/-- the unit vector `e_i` -/
noncomputable def ex (i : Fin 3) : Space := EuclideanSpace.single i 1

theorem mem_perm_image {z : Space} (i j k : Fin 3) (h1 : 0 ≤ z k) (h2 : z k ≤ z j) (h3 : z j ≤ z i) (h4 : z i ≤ 1)
    (hz : z i • ex i + z j • ex j + z k • ex k = z) : z ∈ colMap (ex i) (ex j) (ex k) '' T0 :=
  ⟨WithLp.toLp 2 ![z i, z j, z k], ⟨by simpa using h1, by simpa using h2, by simpa using h3, by simpa using h4⟩,
    by simpa [colMap_apply] using hz⟩

theorem cube_sub : cube ⊆ colMap (ex 0) (ex 1) (ex 2) '' T0 ∪ colMap (ex 0) (ex 2) (ex 1) '' T0 ∪
    colMap (ex 1) (ex 0) (ex 2) '' T0 ∪ colMap (ex 1) (ex 2) (ex 0) '' T0 ∪
    colMap (ex 2) (ex 0) (ex 1) '' T0 ∪ colMap (ex 2) (ex 1) (ex 0) '' T0 := by
  intro z hz
  have h0 := hz 0
  have h1 := hz 1
  have h2 := hz 2
  have d : ∀ i j k : Fin 3, i ≠ j → j ≠ k → i ≠ k → z i • ex i + z j • ex j + z k • ex k = z := by
    intro i j k hij hjk hik
    ext c
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases c <;> simp_all [ex]
  rcases le_total (z 0) (z 1) with a | a <;> rcases le_total (z 1) (z 2) with b | b <;>
    rcases le_total (z 0) (z 2) with c | c
  all_goals first
    | exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (mem_perm_image 0 1 2 (by linarith) (by linarith)
        (by linarith) (by linarith) (d 0 1 2 (by decide) (by decide) (by decide)))))))
    | exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (mem_perm_image 0 2 1 (by linarith) (by linarith)
        (by linarith) (by linarith) (d 0 2 1 (by decide) (by decide) (by decide)))))))
    | exact Or.inl (Or.inl (Or.inl (Or.inr (mem_perm_image 1 0 2 (by linarith) (by linarith)
        (by linarith) (by linarith) (d 1 0 2 (by decide) (by decide) (by decide))))))
    | exact Or.inl (Or.inl (Or.inr (mem_perm_image 1 2 0 (by linarith) (by linarith)
        (by linarith) (by linarith) (d 1 2 0 (by decide) (by decide) (by decide)))))
    | exact Or.inl (Or.inr (mem_perm_image 2 0 1 (by linarith) (by linarith)
        (by linarith) (by linarith) (d 2 0 1 (by decide) (by decide) (by decide))))
    | exact Or.inr (mem_perm_image 2 1 0 (by linarith) (by linarith)
        (by linarith) (by linarith) (d 2 1 0 (by decide) (by decide) (by decide)))

theorem volume_perm (i j k : Fin 3) (h : |rdet (ex i) (ex j) (ex k)| = 1) :
    volume (colMap (ex i) (ex j) (ex k) '' T0) = volume T0 := by
  rw [volume_colMap_image, h, ENNReal.ofReal_one, one_mul]

theorem union6_le (s1 s2 s3 s4 s5 s6 : Set Space) :
    volume (s1 ∪ s2 ∪ s3 ∪ s4 ∪ s5 ∪ s6) ≤
      volume s1 + volume s2 + volume s3 + volume s4 + volume s5 + volume s6 := by
  calc volume (s1 ∪ s2 ∪ s3 ∪ s4 ∪ s5 ∪ s6) ≤ volume (s1 ∪ s2 ∪ s3 ∪ s4 ∪ s5) + volume s6 :=
        measure_union_le _ _
    _ ≤ volume (s1 ∪ s2 ∪ s3 ∪ s4) + volume s5 + volume s6 := by gcongr; exact measure_union_le _ _
    _ ≤ volume (s1 ∪ s2 ∪ s3) + volume s4 + volume s5 + volume s6 := by gcongr; exact measure_union_le _ _
    _ ≤ volume (s1 ∪ s2) + volume s3 + volume s4 + volume s5 + volume s6 := by
        gcongr; exact measure_union_le _ _
    _ ≤ _ := by gcongr; exact measure_union_le _ _

/-- **the orthoscheme has volume at least `1/6`** -/
theorem volume_T0 : ENNReal.ofReal (1 / 6) ≤ volume T0 := by
  have hd : ∀ i j k : Fin 3, i ≠ j → j ≠ k → i ≠ k → |rdet (ex i) (ex j) (ex k)| = 1 := by
    intro i j k hij hjk hik
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all [rdet, ex]
  have hle : (1 : ENNReal) ≤ 6 * volume T0 := by
    rw [← volume_cube]
    refine (measure_mono (μ := volume) cube_sub).trans ((union6_le _ _ _ _ _ _).trans (le_of_eq ?_))
    rw [volume_perm 2 1 0 (hd _ _ _ (by decide) (by decide) (by decide)),
      volume_perm 2 0 1 (hd _ _ _ (by decide) (by decide) (by decide)),
      volume_perm 1 2 0 (hd _ _ _ (by decide) (by decide) (by decide)),
      volume_perm 1 0 2 (hd _ _ _ (by decide) (by decide) (by decide)),
      volume_perm 0 2 1 (hd _ _ _ (by decide) (by decide) (by decide)),
      volume_perm 0 1 2 (hd _ _ _ (by decide) (by decide) (by decide))]
    ring
  rw [show (1 / 6 : ℝ) = (6 : ℝ)⁻¹ by norm_num, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
  rw [ENNReal.inv_le_iff_le_mul (by simp) (by simp)]
  exact hle

/-- the convex hull of four points contains the image of the orthoscheme -/
theorem T0_image_sub (a b c d : Space) :
    a +ᵥ colMap (b - a) (c - b) (d - c) '' T0 ⊆ convexHull ℝ {a, b, c, d} := by
  rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
  obtain ⟨h1, h2, h3, h4⟩ := hy
  have hs := (convex_convexHull ℝ ({a, b, c, d} : Set Space)).sum_mem (t := Finset.univ)
    (w := ![1 - y 0, y 0 - y 1, y 1 - y 2, y 2]) (z := ![a, b, c, d])
    (by intro i _; fin_cases i <;> simp <;> linarith)
    (by simp [Fin.sum_univ_four])
    (by intro i _; apply subset_convexHull; fin_cases i <;> simp)
  convert hs using 1
  simp only [Fin.sum_univ_four, colMap_apply, vadd_eq_add]
  simp
  module

/-- **the volume of a tetrahedron, from below**: `vol (hull {a, b, c, d}) ≥ |det(b - a, c - b, d - c)| / 6` -/
theorem volume_tet_ge (a b c d : Space) :
    ENNReal.ofReal (|rdet (b - a) (c - b) (d - c)| / 6) ≤ volume (convexHull ℝ {a, b, c, d}) := by
  refine le_trans ?_ (measure_mono (T0_image_sub a b c d))
  rw [measure_vadd, volume_colMap_image, div_eq_mul_one_div, ENNReal.ofReal_mul (abs_nonneg _)]
  gcongr
  exact volume_T0

end GoldbergRevisited
