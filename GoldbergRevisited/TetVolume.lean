module

public import GoldbergRevisited.TetraTable

@[expose] public section

/-!
# The volume of a tetrahedron, exactly

`Volume.lean` gives the volume of a tetrahedron from below. Here the equality: the six orthoschemes
`{z | 0 ≤ z_k ≤ z_j ≤ z_i ≤ 1}` (one for each order of the coordinates) lie in the unit cube and meet pairwise in
the planes `z_i = z_j`, which have volume zero; each has at least the volume of `T0`; so `6 · volume T0 ≤ 1` and
`volume T0 = 1/6`. The convex hull of `a, b, c, d` is the image `a + colMap (b - a) (c - b) (d - c) '' T0`, so its
volume is `|det(b - a, c - b, d - c)| / 6` (`volume_tet`).
-/

namespace GoldbergRevisited

open Set MeasureTheory
open scoped Pointwise

/-- the orthoscheme `0 ≤ z_k ≤ z_j ≤ z_i ≤ 1` -/
def Tc (p : Fin 3 × Fin 3 × Fin 3) : Set Space := {z | 0 ≤ z p.2.2 ∧ z p.2.2 ≤ z p.2.1 ∧ z p.2.1 ≤ z p.1 ∧ z p.1 ≤ 1}

/-- the six orders of the coordinates -/
def orders : Finset (Fin 3 × Fin 3 × Fin 3) := {(0, 1, 2), (0, 2, 1), (1, 0, 2), (1, 2, 0), (2, 0, 1), (2, 1, 0)}

theorem coord_continuous (m : Fin 3) : Continuous fun z : Space => z m := by fun_prop

theorem Tc_closed (p : Fin 3 × Fin 3 × Fin 3) : IsClosed (Tc p) := by
  show IsClosed ({z : Space | 0 ≤ z p.2.2} ∩ ({z | z p.2.2 ≤ z p.2.1} ∩ ({z | z p.2.1 ≤ z p.1} ∩ {z | z p.1 ≤ 1})))
  exact (isClosed_le continuous_const (coord_continuous _)).inter
    ((isClosed_le (coord_continuous _) (coord_continuous _)).inter
      ((isClosed_le (coord_continuous _) (coord_continuous _)).inter
        (isClosed_le (coord_continuous _) continuous_const)))

/-- the three planes `z_i = z_j` -/
def diag : Set Space := {z | z 0 = z 1} ∪ {z | z 0 = z 2} ∪ {z | z 1 = z 2}

theorem ex_sub_ne (i j : Fin 3) (h : i ≠ j) : ex i - ex j ≠ 0 := by
  intro e
  have := congrArg (fun v : Space => v i) e
  simp [ex, h] at this

theorem eq_plane (i j : Fin 3) : {z : Space | z i = z j} = plane (ex i - ex j) 0 := by
  ext z
  simp only [plane, mem_ofPred_eq, inner_sub_left, ex, EuclideanSpace.inner_single_left, conj_trivial, one_mul,
    sub_eq_zero]

theorem volume_diag : volume diag = 0 := by
  unfold diag
  rw [eq_plane, eq_plane, eq_plane]
  exact measure_union_null (measure_union_null (volume_plane (ex_sub_ne _ _ (by decide)) 0)
    (volume_plane (ex_sub_ne _ _ (by decide)) 0)) (volume_plane (ex_sub_ne _ _ (by decide)) 0)

theorem Tc_inter_sub {p q : Fin 3 × Fin 3 × Fin 3} (hp : p ∈ orders) (hq : q ∈ orders) (h : p ≠ q) :
    Tc p ∩ Tc q ⊆ diag := by
  rintro z ⟨⟨h1, h2, h3, h4⟩, g1, g2, g3, g4⟩
  by_contra hz
  simp only [diag, mem_union, mem_ofPred_eq, not_or] at hz
  obtain ⟨⟨e1, e2⟩, e3⟩ := hz
  simp only [orders, Finset.mem_insert, Finset.mem_singleton] at hp hq
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
    first
    | exact h rfl
    | (rcases lt_or_gt_of_ne e1 with a | a <;> rcases lt_or_gt_of_ne e2 with b | b <;>
        rcases lt_or_gt_of_ne e3 with c | c <;> dsimp only at h1 h2 h3 h4 g1 g2 g3 g4 <;> linarith)

theorem Tc_sub_cube {p : Fin 3 × Fin 3 × Fin 3} (hp : p ∈ orders) : Tc p ⊆ cube := by
  rintro z ⟨h1, h2, h3, h4⟩ i
  simp only [orders, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only at h1 h2 h3 h4 <;>
    fin_cases i <;> constructor <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> linarith

theorem image_sub_Tc (i j k : Fin 3) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    colMap (ex i) (ex j) (ex k) '' T0 ⊆ Tc (i, j, k) := by
  rintro _ ⟨y, ⟨h1, h2, h3, h4⟩, rfl⟩
  have ci : (colMap (ex i) (ex j) (ex k) y) i = y 0 := by simp [colMap_apply, ex, hij, hik]
  have cj : (colMap (ex i) (ex j) (ex k) y) j = y 1 := by simp [colMap_apply, ex, hjk, hij.symm]
  have ck : (colMap (ex i) (ex j) (ex k) y) k = y 2 := by simp [colMap_apply, ex, hik.symm, hjk.symm]
  exact ⟨by rw [ck]; exact h1, by rw [ck, cj]; exact h2, by rw [cj, ci]; exact h3, by rw [ci]; exact h4⟩

theorem volume_T0_le_Tc' (i j k : Fin 3) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    volume T0 ≤ volume (Tc (i, j, k)) := by
  have hd : |rdet (ex i) (ex j) (ex k)| = 1 := by
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all [rdet, ex]
  rw [← volume_perm i j k hd]
  exact measure_mono (image_sub_Tc i j k hij hjk hik)

theorem volume_T0_le_Tc {p : Fin 3 × Fin 3 × Fin 3} (hp : p ∈ orders) : volume T0 ≤ volume (Tc p) := by
  simp only [orders, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact volume_T0_le_Tc' _ _ _ (by decide) (by decide) (by decide)

/-- **the orthoscheme has volume `1/6`** -/
theorem volume_T0_eq : volume T0 = ENNReal.ofReal (1 / 6) := by
  refine le_antisymm ?_ volume_T0
  have hsum : volume (⋃ p ∈ orders, Tc p) = ∑ p ∈ orders, volume (Tc p) :=
    measure_biUnion_finset₀
      (fun p hp q hq hpq => measure_mono_null (Tc_inter_sub hp hq hpq) volume_diag)
      (fun p _ => (Tc_closed p).measurableSet.nullMeasurableSet)
  have hle : volume (⋃ p ∈ orders, Tc p) ≤ 1 := by
    rw [← volume_cube]
    exact measure_mono (iUnion₂_subset fun p hp => Tc_sub_cube hp)
  have h6 : orders.card • volume T0 ≤ ∑ p ∈ orders, volume (Tc p) :=
    Finset.card_nsmul_le_sum _ _ _ fun p hp => volume_T0_le_Tc hp
  have hc : orders.card = 6 := by decide
  rw [hc, ← hsum] at h6
  have h1 : (6 : ENNReal) * volume T0 ≤ 1 := by
    rw [nsmul_eq_mul] at h6; exact h6.trans hle
  rw [show (1 / 6 : ℝ) = (6 : ℝ)⁻¹ by norm_num, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
  rw [ENNReal.le_inv_iff_mul_le, mul_comm]
  exact h1

theorem T0_convex : Convex ℝ T0 := by
  rintro x ⟨h1, h2, h3, h4⟩ y ⟨g1, g2, g3, g4⟩ s t hs ht hst
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  · exact add_nonneg (mul_nonneg hs h1) (mul_nonneg ht g1)
  · exact add_le_add (mul_le_mul_of_nonneg_left h2 hs) (mul_le_mul_of_nonneg_left g2 ht)
  · exact add_le_add (mul_le_mul_of_nonneg_left h3 hs) (mul_le_mul_of_nonneg_left g3 ht)
  · have := mul_le_mul_of_nonneg_left h4 hs
    have := mul_le_mul_of_nonneg_left g4 ht
    linarith

/-- the convex hull of four points is the image of the orthoscheme -/
theorem hull_eq_image (a b c d : Space) :
    convexHull ℝ {a, b, c, d} = a +ᵥ colMap (b - a) (c - b) (d - c) '' T0 := by
  refine Subset.antisymm (convexHull_min ?_ ?_) (T0_image_sub a b c d)
  · have m : ∀ y : Space, y ∈ T0 → a + colMap (b - a) (c - b) (d - c) y ∈ a +ᵥ colMap (b - a) (c - b) (d - c) '' T0 :=
      fun y hy => ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    rintro x (rfl | rfl | rfl | rfl)
    · convert m !₂[0, 0, 0] ⟨by simp, by simp, by simp, by simp⟩ using 1
      simp [colMap_apply]
    · convert m !₂[1, 0, 0] ⟨by simp, by simp, by simp, by simp⟩ using 1
      simp [colMap_apply]
    · convert m !₂[1, 1, 0] ⟨by simp, by simp, by simp, by simp⟩ using 1
      simp [colMap_apply]
    · convert m !₂[1, 1, 1] ⟨by simp, by simp, by simp, by simp⟩ using 1
      simp [colMap_apply]
  · exact (T0_convex.linear_image _).vadd a

/-- **the volume of a tetrahedron**: `vol (hull {a, b, c, d}) = |det(b - a, c - b, d - c)| / 6` -/
theorem volume_tet (a b c d : Space) :
    volume (convexHull ℝ {a, b, c, d}) = ENNReal.ofReal (|rdet (b - a) (c - b) (d - c)| / 6) := by
  rw [hull_eq_image, measure_vadd, volume_colMap_image, volume_T0_eq, ← ENNReal.ofReal_mul (abs_nonneg _)]
  congr 1; ring

end GoldbergRevisited
