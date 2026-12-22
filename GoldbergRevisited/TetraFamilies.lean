module

public import GoldbergRevisited.TruncPrism

@[expose] public section

/-!
# Goldberg's three infinite families of tetrahedra: every member fills space

M. Goldberg, "Three infinite families of tetrahedral space-fillers", J. Combin. Theory A 16 (1974) 348–354.
All pieces lie in the column over the equilateral triangle `O₁ = (0, 0)`, `O₂ = (1, 0)`, `O₃ = (1/2, √3/2)`
(Goldberg's normal section, edge `e = 1`) with vertical lateral edges; the points `A, B, C, D` are at heights
`0, a, 2a, 3a` on the lateral edges through `O₁, O₂, O₃, O₁`.

* **First family** `ABCD`: the truncated prism between the heights `ℓ₀ = (0, a, 2a)` and `ℓ₁ = (3a, a, 2a)`. The
  screw `S` (rotation by 120 degrees about the column axis, `O₁ → O₂ → O₃`, with rise `a`) carries it onto the
  truncated prism between `ℓ₁` and `ℓ₂`, and that onto the one between `ℓ₂` and `ℓ₀ + 3a`; the three together form a
  prism with parallel ends, which fills space (`tp_stack3_fillsSpace`). This is Goldberg's screw of `ABCD → BCDE →
  CDEF`. The frame, the screw and the first-family argument are those of Part I (module `PentaColumns`, piece 5-XII
  with `h = 0`), copied here word for word.
* **Second family** `ABCG` (`G` the midpoint of `AD`) and **third family** `ABDH` (`H` the midpoint of `BC`): the
  plane through `BC` and `G`, resp. through `AD` and `H`, contains the 2-fold axis of `ABCD` (the horizontal line
  through `O₁` and the midpoint of `O₂ O₃` at height `3a/2`); the half-turn about this axis exchanges the two halves,
  so each half fills space (`fillsSpace_of_split2`). In Part I's notation these are the end members `l = 0` and
  `l = 1` of the cut of 5-XI, which Part I proves only for `0 < l < 1`.
-/

namespace GoldbergRevisited

open Set

/-- the lateral direction of the column -/
def dz : Space := !₂[0, 0, 1]

theorem sqrt3_mul_self : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)

/-- the equilateral triangle of the column -/
noncomputable def oc : Fin 3 → Space := ![!₂[0, 0, 0], !₂[1, 0, 0], !₂[1 / 2, √3 / 2, 0]]

theorem oc_det : rdet (oc 1 - oc 0) (oc 2 - oc 0) dz ≠ 0 := by
  have : rdet (oc 1 - oc 0) (oc 2 - oc 0) dz = √3 / 2 := by simp [rdet, oc, dz]
  rw [this]; positivity

/-- the rotation by 120 degrees about the vertical axis through `(1/2, √3/6)`, `O₁ → O₂ → O₃` (linear part) -/
noncomputable def rot120 : Fin 3 → Fin 3 → ℝ := ![![-1 / 2, -(√3 / 2), 0], ![√3 / 2, -1 / 2, 0], ![0, 0, 1]]

/-- the half-turn about the horizontal line through `O₁` and the midpoint of `O₂ O₃` (linear part) -/
noncomputable def refl30 : Fin 3 → Fin 3 → ℝ := ![![1 / 2, √3 / 2, 0], ![√3 / 2, -1 / 2, 0], ![0, 0, -1]]

theorem rot120_ortho : OrthoR rot120 := by
  have h3 := sqrt3_mul_self
  have h3' : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [rot120] <;> first | ring1 | linarith [h3'] | nlinarith [h3, h3']

theorem refl30_ortho : OrthoR refl30 := by
  have h3 := sqrt3_mul_self
  have h3' : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [refl30] <;> first | ring1 | linarith [h3'] | nlinarith [h3, h3']

def l0 (a : ℝ) : Fin 3 → ℝ := ![0, a, 2 * a]
def l1 (a h : ℝ) : Fin 3 → ℝ := ![3 * a + h, a + h, 2 * a + h]
def l2 (a h : ℝ) : Fin 3 → ℝ := ![3 * a + 2 * h, 4 * a + 2 * h, 2 * a + 2 * h]

theorem image_tp12a (a h : ℝ) :
    isoR rot120 rot120_ortho !₂[1, 0, a + h] '' tp oc dz (l0 a) (l1 a h) = tp oc dz (l1 a h) (l2 a h) := by
  have h3 := sqrt3_mul_self
  have h3' : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [image_tp _ (Equiv.swap 0 1 * Equiv.swap 1 2) (u' := l1 a h) (v' := l2 a h)]
  · intro i
    fin_cases i <;> (ext j; fin_cases j <;>
      simp [isoR_coord, rot120, oc, l0, l1, dz, Equiv.swap_apply_def] <;> first | ring1 | linarith [h3'] | nlinarith [h3, h3'])
  · intro i
    fin_cases i <;> (ext j; fin_cases j <;>
      simp [isoR_coord, rot120, oc, l1, l2, dz, Equiv.swap_apply_def] <;> first | ring1 | linarith [h3'] | nlinarith [h3, h3'])

theorem image_tp12b (a h : ℝ) :
    isoR rot120 rot120_ortho !₂[1, 0, a + h] '' tp oc dz (l1 a h) (l2 a h) =
      tp oc dz (l2 a h) (fun i => l0 a i + 3 * (a + h)) := by
  have h3 := sqrt3_mul_self
  have h3' : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [image_tp _ (Equiv.swap 0 1 * Equiv.swap 1 2) (u' := l2 a h) (v' := fun i => l0 a i + 3 * (a + h))]
  · intro i
    fin_cases i <;> (ext j; fin_cases j <;>
      simp [isoR_coord, rot120, oc, l1, l2, dz, Equiv.swap_apply_def] <;> first | ring1 | linarith [h3'] | nlinarith [h3, h3'])
  · intro i
    fin_cases i <;> (ext j; fin_cases j <;>
      simp [isoR_coord, rot120, oc, l0, l2, dz, Equiv.swap_apply_def] <;> first | ring1 | linarith [h3'] | nlinarith [h3, h3'])

/-- the truncated prism of 5-XII fills space (`a, h ≥ 0`, `a + h > 0`) -/
theorem tp12_fillsSpace (a h : ℝ) (ha : 0 ≤ a) (hh : 0 ≤ h) (hah : 0 < a + h) :
    FillsSpace (tp oc dz (l0 a) (l1 a h)) := by
  refine tp_stack3_fillsSpace oc dz oc_det (ℓ₂ := l2 a h) (ℓ₃ := fun i => l0 a i + 3 * (a + h)) ?_ ?_ ?_
    (tp_prism_fillsSpace oc dz oc_det (l0 a) (T := 3 * (a + h)) (by positivity)) _ (image_tp12a a h)
    (image_tp12b a h)
  · intro i; fin_cases i <;> simp [l0, l1] <;> linarith
  · intro i; fin_cases i <;> simp [l1, l2] <;> linarith
  · intro i; fin_cases i <;> simp [l0, l2] <;> linarith

/-- the normal of Goldberg's cut through the axis X-X -/
noncomputable def nXI (a l : ℝ) : Space := !₂[a * (1 / 4 - l), -(√3 * (a * (1 / 4 - l))), (1 - l) / 2]

/-- the half-turn about X-X -/
noncomputable def hXI (a : ℝ) : Space ≃ᵃⁱ[ℝ] Space := isoR refl30 refl30_ortho !₂[0, 0, 3 * a]

theorem hXI_coord (a : ℝ) (z : Space) :
    hXI a z = !₂[z 0 / 2 + √3 / 2 * z 1, √3 / 2 * z 0 - z 1 / 2, 3 * a - z 2] := by
  ext j; fin_cases j <;> simp [hXI, isoR_coord, refl30] <;> ring

theorem hXI_hXI (a : ℝ) (z : Space) : hXI a (hXI a z) = z := by
  have h3 := sqrt3_mul_self
  have h3' : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [hXI_coord, hXI_coord]
  ext j; fin_cases j <;> simp
  · linear_combination (z 0 / 4) * h3
  · linear_combination (z 1 / 4) * h3

theorem fXI (a l : ℝ) (z : Space) :
    inner ℝ (nXI a l) z = a * (1 / 4 - l) * z 0 - √3 * (a * (1 / 4 - l)) * z 1 + (1 - l) / 2 * z 2 := by
  rw [inner3]; simp [nXI]; ring

theorem fXI_hXI (a l : ℝ) (z : Space) :
    inner ℝ (nXI a l) (hXI a z) = 2 * (3 * a * (1 - l) / 4) - inner ℝ (nXI a l) z := by
  have h3 := sqrt3_mul_self
  have h3' : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [fXI, fXI, hXI_coord]
  simp
  linear_combination (-(a * (1 / 4 - l) * z 0) / 2) * h3

/-- the family-1 tetrahedron is 5-XII with `h = 0` -/
theorem tetXI_eq (a : ℝ) : tp oc dz (l0 a) (l1 a 0) =
    convexHull ℝ ({!₂[0, 0, 0], !₂[1, 0, a]} ∪ {!₂[1 / 2, √3 / 2, 2 * a], !₂[0, 0, 3 * a]}) := by
  apply tp_eq_hull
  intro z
  have c0 : oc 0 + l0 a 0 • dz = !₂[0, 0, 0] := by ext j; fin_cases j <;> simp [oc, l0, dz]
  have c1 : oc 1 + l0 a 1 • dz = !₂[1, 0, a] := by ext j; fin_cases j <;> simp [oc, l0, dz]
  have c2 : oc 2 + l0 a 2 • dz = !₂[1 / 2, √3 / 2, 2 * a] := by ext j; fin_cases j <;> simp [oc, l0, dz]
  have c3 : oc 0 + l1 a 0 0 • dz = !₂[0, 0, 3 * a] := by ext j; fin_cases j <;> simp [oc, l1, dz]
  have c4 : oc 1 + l1 a 0 1 • dz = !₂[1, 0, a] := by ext j; fin_cases j <;> simp [oc, l1, dz]
  have c5 : oc 2 + l1 a 0 2 • dz = !₂[1 / 2, √3 / 2, 2 * a] := by ext j; fin_cases j <;> simp [oc, l1, dz]
  rw [c0, c1, c2, c3, c4, c5]
  simp only [mem_union, mem_insert_iff, mem_singleton_iff]
  tauto

theorem image_tetXI (a : ℝ) : hXI a '' tp oc dz (l0 a) (l1 a 0) = tp oc dz (l0 a) (l1 a 0) := by
  have h3 := sqrt3_mul_self
  have h3' : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [hXI, image_tp _ (Equiv.swap 1 2) (u' := l1 a 0) (v' := l0 a), tp_comm]
  · intro i
    fin_cases i <;> (ext j; fin_cases j <;>
      simp [isoR_coord, refl30, oc, l0, l1, dz, Equiv.swap_apply_def] <;> first | ring1 | linarith [h3'] | nlinarith [h3, h3'])
  · intro i
    fin_cases i <;> (ext j; fin_cases j <;>
      simp [isoR_coord, refl30, oc, l0, l1, dz, Equiv.swap_apply_def] <;> first | ring1 | linarith [h3'] | nlinarith [h3, h3'])

/-! ## The first family -/

/-- **Goldberg's first family: every member fills space** (`a > 0`) -/
theorem tetra1_fills (a : ℝ) (ha : 0 < a) : FillsSpace (goldbergTetra1 a) := by
  have e : goldbergTetra1 a = tp oc dz (l0 a) (l1 a 0) := by
    rw [tetXI_eq, goldbergTetra1]
    congr 1
    ext z
    simp only [mem_union, mem_insert_iff, mem_singleton_iff]
    tauto
  rw [e]
  exact tp12_fillsSpace a 0 ha.le le_rfl (by linarith)

/-! ## The second family -/

/-- **Goldberg's second family: every member fills space** (`a > 0`): the half `ABCG` of `ABCD` -/
theorem tetra2_fills (a : ℝ) (ha : 0 < a) : FillsSpace (goldbergTetra2 a) := by
  have h3 := sqrt3_mul_self
  set Q := tp oc dz (l0 a) (l1 a 0) with hQdef
  set c := 3 * a * (1 - 0) / 4 with hcdef
  have hf := isLinearMap_inner (nXI a 0)
  set A : Space := !₂[0, 0, 0]
  set B : Space := !₂[1, 0, a]
  set C : Space := !₂[1 / 2, √3 / 2, 2 * a]
  set D : Space := !₂[0, 0, 3 * a]
  set G : Space := !₂[0, 0, 3 * a / 2]
  have hP : goldbergTetra2 a = convexHull ℝ {A, B, C, G} := rfl
  have fA : inner ℝ (nXI a 0) A = 0 := by simp [fXI, A]
  have fB : inner ℝ (nXI a 0) B = c := by simp only [fXI, B, hcdef]; simp; ring
  have fC : inner ℝ (nXI a 0) C = c := by
    simp only [fXI, C, hcdef]; simp; linear_combination (-(a * (1 / 4 - 0)) / 2) * h3
  have fD : inner ℝ (nXI a 0) D = 3 * a / 2 := by simp only [fXI, D]; simp; ring
  have fG : inner ℝ (nXI a 0) G = c := by simp only [fXI, G, hcdef]; simp; ring
  have hQ : FillsSpace Q := tp12_fillsSpace a 0 ha.le le_rfl (by linarith)
  have hQhull : Q = convexHull ℝ ({A, B, C} ∪ {D}) := by
    rw [hQdef, tetXI_eq]
    congr 1
    ext z
    simp only [mem_union, mem_insert_iff, mem_singleton_iff]
    tauto
  have hQv : Convex ℝ Q := convex_convexHull ℝ _
  have mA : A ∈ Q := by rw [hQhull]; exact subset_convexHull ℝ _ (by simp)
  have mB : B ∈ Q := by rw [hQhull]; exact subset_convexHull ℝ _ (by simp)
  have mC : C ∈ Q := by rw [hQhull]; exact subset_convexHull ℝ _ (by simp)
  have mD : D ∈ Q := by rw [hQhull]; exact subset_convexHull ℝ _ (by simp)
  have hPQ : goldbergTetra2 a ⊆ Q := by
    rw [hP]
    refine convexHull_min ?_ hQv
    intro z hz
    simp only [mem_insert_iff, mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · exact mA
    · exact mB
    · exact mC
    · have := hQv mA mD (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      convert this using 1; ext j; fin_cases j <;> simp [A, G, D] <;> ring
  have hPf : ∀ z ∈ goldbergTetra2 a, inner ℝ (nXI a 0) z ≤ c := by
    intro z hz
    rw [hP] at hz
    refine (convexHull_min ?_ (convex_halfSpace_le hf c) hz : z ∈ {z | inner ℝ (nXI a 0) z ≤ c})
    intro w hw
    simp only [mem_insert_iff, mem_singleton_iff] at hw
    simp only [mem_ofPred_eq]
    rcases hw with rfl | rfl | rfl | rfl
    · rw [fA, hcdef]; linarith
    · rw [fB]
    · rw [fC]
    · rw [fG]
  have hclip : Q ∩ {z | inner ℝ (nXI a 0) z ≤ c} ⊆ goldbergTetra2 a := by
    rw [hQhull]
    have hPv : Convex ℝ (goldbergTetra2 a) := convex_convexHull ℝ _
    have pA : A ∈ goldbergTetra2 a := by rw [hP]; exact subset_convexHull ℝ _ (by simp)
    have pB : B ∈ goldbergTetra2 a := by rw [hP]; exact subset_convexHull ℝ _ (by simp)
    have pC : C ∈ goldbergTetra2 a := by rw [hP]; exact subset_convexHull ℝ _ (by simp)
    have pG : G ∈ goldbergTetra2 a := by rw [hP]; exact subset_convexHull ℝ _ (by simp)
    refine clip_subset hf hPv ?_ ?_ ?_
    · intro s hs
      simp only [mem_insert_iff, mem_singleton_iff] at hs
      rcases hs with rfl | rfl | rfl
      · exact ⟨pA, by rw [fA, hcdef]; linarith⟩
      · exact ⟨pB, by rw [fB]⟩
      · exact ⟨pC, by rw [fC]⟩
    · intro t ht
      simp only [mem_singleton_iff] at ht
      rw [ht, fD, hcdef]; linarith
    · intro s hs t ht
      simp only [mem_insert_iff, mem_singleton_iff] at hs ht
      rw [ht]
      rcases hs with rfl | rfl | rfl
      · rw [cross_eq_of hf (by rw [fA, fD]; linarith) (1 / 2)
          (by ext j; fin_cases j <;> simp [A, G, D] <;> ring) fG]; exact pG
      · rw [cross_eq_of (y := B) hf (by rw [fB, fD, hcdef]; linarith) 0 (by simp) fB]; exact pB
      · rw [cross_eq_of (y := C) hf (by rw [fC, fD, hcdef]; linarith) 0 (by simp) fC]; exact pC
  have hQQ : hXI a '' Q = Q := image_tetXI a
  have hfh : ∀ z, inner ℝ (nXI a 0) (hXI a z) = 2 * c - inner ℝ (nXI a 0) z := fun z => fXI_hXI a 0 z
  have hN : nXI a 0 ≠ 0 := by
    intro h0
    have := congrArg (fun z : Space => z 2) h0
    norm_num [nXI] at this
  refine fillsSpace_of_split2 hQ (hXI a) (by rw [hP]; exact (Set.toFinite _).isCompact_convexHull (𝕜 := ℝ))
    (convex_convexHull ℝ _) hPQ ?_ ?_ ?_
  · rw [← hQQ]; exact image_mono hPQ
  · intro z hz
    rcases le_or_gt (inner ℝ (nXI a 0) z) c with hzc | hzc
    · exact Or.inl (hclip ⟨hz, hzc⟩)
    · right
      refine ⟨hXI a z, hclip ⟨?_, ?_⟩, hXI_hXI a z⟩
      · rw [← hQQ]; exact mem_image_of_mem _ hz
      · simp only [mem_ofPred_eq]; rw [hfh]; linarith
  · refine disjoint_interior_of_sides hN (c := c) hPf ?_
    rintro _ ⟨w, hw, rfl⟩
    have := hPf w hw
    show c ≤ inner ℝ (nXI a 0) (hXI a w)
    rw [hfh]; linarith

/-! ## The third family -/

/-- **Goldberg's third family: every member fills space** (`a > 0`): the half `ABDH` of `ABCD` -/
theorem tetra3_fills (a : ℝ) (ha : 0 < a) : FillsSpace (goldbergTetra3 a) := by
  have h3 := sqrt3_mul_self
  set Q := tp oc dz (l0 a) (l1 a 0) with hQdef
  set c := 3 * a * (1 - 1) / 4 with hcdef
  have hc0 : c = 0 := by rw [hcdef]; ring
  have hf := isLinearMap_inner (nXI a 1)
  set A : Space := !₂[0, 0, 0]
  set B : Space := !₂[1, 0, a]
  set C : Space := !₂[1 / 2, √3 / 2, 2 * a]
  set D : Space := !₂[0, 0, 3 * a]
  set H : Space := !₂[3 / 4, √3 / 4, 3 * a / 2]
  have hP : goldbergTetra3 a = convexHull ℝ {A, B, D, H} := rfl
  have fA : inner ℝ (nXI a 1) A = 0 := by simp [fXI, A]
  have fB : inner ℝ (nXI a 1) B = -(3 * a / 4) := by simp only [fXI, B]; simp; ring
  have fC : inner ℝ (nXI a 1) C = 3 * a / 4 := by
    simp only [fXI, C]; simp; linear_combination (-(a * (1 / 4 - 1)) / 2) * h3
  have fD : inner ℝ (nXI a 1) D = 0 := by simp only [fXI, D]; simp
  have fH : inner ℝ (nXI a 1) H = c := by
    simp only [fXI, H, hc0]; simp; linear_combination (-(a * (1 / 4 - 1)) / 4) * h3
  have hQ : FillsSpace Q := tp12_fillsSpace a 0 ha.le le_rfl (by linarith)
  have hQhull : Q = convexHull ℝ ({A, B, D} ∪ {C}) := by
    rw [hQdef, tetXI_eq]
    congr 1
    ext z
    simp only [mem_union, mem_insert_iff, mem_singleton_iff]
    tauto
  have hQv : Convex ℝ Q := convex_convexHull ℝ _
  have mA : A ∈ Q := by rw [hQhull]; exact subset_convexHull ℝ _ (by simp)
  have mB : B ∈ Q := by rw [hQhull]; exact subset_convexHull ℝ _ (by simp)
  have mC : C ∈ Q := by rw [hQhull]; exact subset_convexHull ℝ _ (by simp)
  have mD : D ∈ Q := by rw [hQhull]; exact subset_convexHull ℝ _ (by simp)
  have hPQ : goldbergTetra3 a ⊆ Q := by
    rw [hP]
    refine convexHull_min ?_ hQv
    intro z hz
    simp only [mem_insert_iff, mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · exact mA
    · exact mB
    · exact mD
    · have := hQv mB mC (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      convert this using 1; ext j; fin_cases j <;> simp [B, H, C] <;> ring
  have hPf : ∀ z ∈ goldbergTetra3 a, inner ℝ (nXI a 1) z ≤ c := by
    intro z hz
    rw [hP] at hz
    refine (convexHull_min ?_ (convex_halfSpace_le hf c) hz : z ∈ {z | inner ℝ (nXI a 1) z ≤ c})
    intro w hw
    simp only [mem_insert_iff, mem_singleton_iff] at hw
    simp only [mem_ofPred_eq]
    rcases hw with rfl | rfl | rfl | rfl
    · rw [fA, hc0]
    · rw [fB, hc0]; linarith
    · rw [fD, hc0]
    · rw [fH]
  have hclip : Q ∩ {z | inner ℝ (nXI a 1) z ≤ c} ⊆ goldbergTetra3 a := by
    rw [hQhull]
    have hPv : Convex ℝ (goldbergTetra3 a) := convex_convexHull ℝ _
    have pA : A ∈ goldbergTetra3 a := by rw [hP]; exact subset_convexHull ℝ _ (by simp)
    have pB : B ∈ goldbergTetra3 a := by rw [hP]; exact subset_convexHull ℝ _ (by simp)
    have pD : D ∈ goldbergTetra3 a := by rw [hP]; exact subset_convexHull ℝ _ (by simp)
    have pH : H ∈ goldbergTetra3 a := by rw [hP]; exact subset_convexHull ℝ _ (by simp)
    refine clip_subset hf hPv ?_ ?_ ?_
    · intro s hs
      simp only [mem_insert_iff, mem_singleton_iff] at hs
      rcases hs with rfl | rfl | rfl
      · exact ⟨pA, by rw [fA, hc0]⟩
      · exact ⟨pB, by rw [fB, hc0]; linarith⟩
      · exact ⟨pD, by rw [fD, hc0]⟩
    · intro t ht
      simp only [mem_singleton_iff] at ht
      rw [ht, fC, hc0]; linarith
    · intro s hs t ht
      simp only [mem_insert_iff, mem_singleton_iff] at hs ht
      rw [ht]
      rcases hs with rfl | rfl | rfl
      · rw [cross_eq_of (y := A) hf (by rw [fA, fC]; linarith) 0 (by simp) (by rw [fA, hc0])]; exact pA
      · rw [cross_eq_of hf (by rw [fB, fC]; linarith) (1 / 2)
          (by ext j; fin_cases j <;> simp [B, H, C] <;> ring) fH]; exact pH
      · rw [cross_eq_of (y := D) hf (by rw [fD, fC]; linarith) 0 (by simp) (by rw [fD, hc0])]; exact pD
  have hQQ : hXI a '' Q = Q := image_tetXI a
  have hfh : ∀ z, inner ℝ (nXI a 1) (hXI a z) = 2 * c - inner ℝ (nXI a 1) z := fun z => fXI_hXI a 1 z
  have hN : nXI a 1 ≠ 0 := by
    intro h0
    have := congrArg (fun z : Space => z 0) h0
    simp [nXI] at this
    rcases this with h | h <;> linarith
  refine fillsSpace_of_split2 hQ (hXI a) (by rw [hP]; exact (Set.toFinite _).isCompact_convexHull (𝕜 := ℝ))
    (convex_convexHull ℝ _) hPQ ?_ ?_ ?_
  · rw [← hQQ]; exact image_mono hPQ
  · intro z hz
    rcases le_or_gt (inner ℝ (nXI a 1) z) c with hzc | hzc
    · exact Or.inl (hclip ⟨hz, hzc⟩)
    · right
      refine ⟨hXI a z, hclip ⟨?_, ?_⟩, hXI_hXI a z⟩
      · rw [← hQQ]; exact mem_image_of_mem _ hz
      · simp only [mem_ofPred_eq]; rw [hfh]; linarith
  · refine disjoint_interior_of_sides hN (c := c) hPf ?_
    rintro _ ⟨w, hw, rfl⟩
    have := hPf w hw
    show c ≤ inner ℝ (nXI a 1) (hXI a w)
    rw [hfh]; linarith

end GoldbergRevisited
