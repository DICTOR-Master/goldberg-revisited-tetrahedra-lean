module

public import GoldbergRevisited.TetraCongr

@[expose] public section

/-!
# The identifications as congruences; direct and mirror congruences; the screw

Generated statements over `TetraCongr.lean`: Hill's types and the special members as congruent sets; No. 2 and
No. 4 congruent to no similar copy of a member; `T₂` with no symmetry but the identity; for each pair of parts,
whether the congruences between them are direct or mirror images (the determinant of the edge vectors, over every
order of the corners that keeps the lengths: kernel evaluation); Goldberg's screw and the half-turn of `ABCD`.
-/

namespace GoldbergRevisited

open Set MeasureTheory Real


def sqc_hAP : Fin 4 → Fin 4 → ℤ := fun i j => ![![0, 12, 4, 8], ![12, 0, 8, 4], ![4, 8, 0, 4], ![8, 4, 4, 0]] i j

theorem sqc_hAP_eq (u v : Fin 4) : 4 * dist (![(!₂[0, 0, 0] : Space), (!₂[1, 1, 1] : Space), (!₂[0, 0, 1] : Space), (!₂[1, 0, 1] : Space)] u) (![(!₂[0, 0, 0] : Space), (!₂[1, 1, 1] : Space), (!₂[0, 0, 1] : Space), (!₂[1, 0, 1] : Space)] v) ^ 2 = (sqc_hAP u v : ℝ) := by
  rw [dist_sq3]; fin_cases u <;> fin_cases v <;> simp [sqc_hAP] <;> norm_num

def sqc_hAQ : Fin 4 → Fin 4 → ℤ := fun i j => ![![0, 12, 4, 8], ![12, 0, 8, 4], ![4, 8, 0, 4], ![8, 4, 4, 0]] i j

theorem sqc_hAQ_eq (u v : Fin 4) : 4 * dist (![(!₂[0, 0, 2] : Space), (!₂[1, 1, 1] : Space), (!₂[0, 0, 1] : Space), (!₂[1, 0, 1] : Space)] u) (![(!₂[0, 0, 2] : Space), (!₂[1, 1, 1] : Space), (!₂[0, 0, 1] : Space), (!₂[1, 0, 1] : Space)] v) ^ 2 = (sqc_hAQ u v : ℝ) := by
  rw [dist_sq3]; fin_cases u <;> fin_cases v <;> simp [sqc_hAQ] <;> norm_num

theorem dec_hA : ∀ f : Fin 4 → Fin 4, (∀ i j : Fin 4, sqc_hAQ (f i) (f j) = sqc_hAP i j) →
    f = (![0, 1, 2, 3] : Fin 4 → Fin 4) ∨ f = (![1, 0, 3, 2] : Fin 4 → Fin 4) := by decide +kernel

theorem vol_hA : volume (convexHull ℝ {(!₂[0, 0, 2] : Space), (!₂[1, 1, 1] : Space), (!₂[0, 0, 1] : Space), (!₂[1, 0, 1] : Space)}) ≠ 0 := by
  have e : rdet ((!₂[1, 1, 1] : Space) - (!₂[0, 0, 2] : Space)) ((!₂[0, 0, 1] : Space) - (!₂[1, 1, 1] : Space)) ((!₂[1, 0, 1] : Space) - (!₂[0, 0, 1] : Space)) = -1 := by
    norm_num [rdet]
  rw [volume_tet, e]; norm_num

theorem ex_hA : ∃ g : Space ≃ᵃⁱ[ℝ] Space, isoDet g = -1 ∧ g '' convexHull ℝ {(!₂[0, 0, 0] : Space), (!₂[1, 1, 1] : Space), (!₂[0, 0, 1] : Space), (!₂[1, 0, 1] : Space)} = convexHull ℝ {(!₂[0, 0, 2] : Space), (!₂[1, 1, 1] : Space), (!₂[0, 0, 1] : Space), (!₂[1, 0, 1] : Space)} := by
  obtain ⟨g, h0, h1, h2, h3, hg⟩ := congr_of_lengths (!₂[0, 0, 0] : Space) (!₂[1, 1, 1] : Space) (!₂[0, 0, 1] : Space) (!₂[1, 0, 1] : Space) (!₂[0, 0, 2] : Space) (!₂[1, 1, 1] : Space) (!₂[0, 0, 1] : Space) (!₂[1, 0, 1] : Space)
    (dist_of_sq (by first | rfl | (simp only [dist_sq3]; norm_num)))
    (dist_of_sq (by first | rfl | (simp only [dist_sq3]; norm_num)))
    (dist_of_sq (by first | rfl | (simp only [dist_sq3]; norm_num)))
    (dist_of_sq (by first | rfl | (simp only [dist_sq3]; norm_num)))
    (dist_of_sq (by first | rfl | (simp only [dist_sq3]; norm_num)))
    (dist_of_sq (by first | rfl | (simp only [dist_sq3]; norm_num)))
  refine ⟨g, ?_, ?_⟩
  · rw [isoDet_of_corners g (!₂[0, 0, 0] : Space) (!₂[1, 1, 1] : Space) (!₂[0, 0, 1] : Space) (!₂[1, 0, 1] : Space) (by norm_num [edgeDet]), h0, h1, h2, h3]; norm_num [edgeDet]
  · exact hg.trans (by first | rfl | (refine congrArg (convexHull ℝ) ?_; ext y; simp only [mem_insert_iff, mem_singleton_iff]; tauto))

theorem all_hA (g : Space ≃ᵃⁱ[ℝ] Space) (h : g '' convexHull ℝ {(!₂[0, 0, 0] : Space), (!₂[1, 1, 1] : Space), (!₂[0, 0, 1] : Space), (!₂[1, 0, 1] : Space)} = convexHull ℝ {(!₂[0, 0, 2] : Space), (!₂[1, 1, 1] : Space), (!₂[0, 0, 1] : Space), (!₂[1, 0, 1] : Space)}) : isoDet g = -1 := by
  obtain ⟨f, hf⟩ := index_of_congr g ![(!₂[0, 0, 0] : Space), (!₂[1, 1, 1] : Space), (!₂[0, 0, 1] : Space), (!₂[1, 0, 1] : Space)] ![(!₂[0, 0, 2] : Space), (!₂[1, 1, 1] : Space), (!₂[0, 0, 1] : Space), (!₂[1, 0, 1] : Space)] h vol_hA
  have hl : ∀ i j : Fin 4, sqc_hAQ (f i) (f j) = sqc_hAP i j := fun i j => by
    exact_mod_cast (by rw [← sqc_hAQ_eq, ← sqc_hAP_eq, ← hf i, ← hf j, g.dist_map] :
      (sqc_hAQ (f i) (f j) : ℝ) = sqc_hAP i j)
  rcases dec_hA f hl with rfl | rfl
  · have h0 : g (!₂[0, 0, 0] : Space) = (!₂[0, 0, 2] : Space) := hf 0
    have h1 : g (!₂[1, 1, 1] : Space) = (!₂[1, 1, 1] : Space) := hf 1
    have h2 : g (!₂[0, 0, 1] : Space) = (!₂[0, 0, 1] : Space) := hf 2
    have h3 : g (!₂[1, 0, 1] : Space) = (!₂[1, 0, 1] : Space) := hf 3
    rw [isoDet_of_corners g (!₂[0, 0, 0] : Space) (!₂[1, 1, 1] : Space) (!₂[0, 0, 1] : Space) (!₂[1, 0, 1] : Space) (by norm_num [edgeDet]), h0, h1, h2, h3]; norm_num [edgeDet]
  · have h0 : g (!₂[0, 0, 0] : Space) = (!₂[1, 1, 1] : Space) := hf 0
    have h1 : g (!₂[1, 1, 1] : Space) = (!₂[0, 0, 2] : Space) := hf 1
    have h2 : g (!₂[0, 0, 1] : Space) = (!₂[1, 0, 1] : Space) := hf 2
    have h3 : g (!₂[1, 0, 1] : Space) = (!₂[0, 0, 1] : Space) := hf 3
    rw [isoDet_of_corners g (!₂[0, 0, 0] : Space) (!₂[1, 1, 1] : Space) (!₂[0, 0, 1] : Space) (!₂[1, 0, 1] : Space) (by norm_num [edgeDet]), h0, h1, h2, h3]; norm_num [edgeDet]

def sqc_hBP : Fin 4 → Fin 4 → ℤ := fun i j => ![![0, 1, 5, 5], ![1, 0, 4, 8], ![5, 4, 0, 12], ![5, 8, 12, 0]] i j

theorem sqc_hBP_eq (u v : Fin 4) : 4 * dist (![(!₂[1/2, 0, 1] : Space), (!₂[0, 0, 1] : Space), (!₂[0, 0, 2] : Space), (!₂[1, 1, 1] : Space)] u) (![(!₂[1/2, 0, 1] : Space), (!₂[0, 0, 1] : Space), (!₂[0, 0, 2] : Space), (!₂[1, 1, 1] : Space)] v) ^ 2 = (sqc_hBP u v : ℝ) := by
  rw [dist_sq3]; fin_cases u <;> fin_cases v <;> simp [sqc_hBP] <;> norm_num

def sqc_hBQ : Fin 4 → Fin 4 → ℤ := fun i j => ![![0, 1, 5, 5], ![1, 0, 4, 8], ![5, 4, 0, 12], ![5, 8, 12, 0]] i j

theorem sqc_hBQ_eq (u v : Fin 4) : 4 * dist (![(!₂[1/2, 0, 1] : Space), (!₂[0, 0, 1] : Space), (!₂[0, 0, 0] : Space), (!₂[1, 1, 1] : Space)] u) (![(!₂[1/2, 0, 1] : Space), (!₂[0, 0, 1] : Space), (!₂[0, 0, 0] : Space), (!₂[1, 1, 1] : Space)] v) ^ 2 = (sqc_hBQ u v : ℝ) := by
  rw [dist_sq3]; fin_cases u <;> fin_cases v <;> simp [sqc_hBQ] <;> norm_num

theorem dec_hB : ∀ f : Fin 4 → Fin 4, (∀ i j : Fin 4, sqc_hBQ (f i) (f j) = sqc_hBP i j) →
    f = (![0, 1, 2, 3] : Fin 4 → Fin 4) := by decide +kernel

theorem vol_hB : volume (convexHull ℝ {(!₂[1/2, 0, 1] : Space), (!₂[0, 0, 1] : Space), (!₂[0, 0, 0] : Space), (!₂[1, 1, 1] : Space)}) ≠ 0 := by
  have e : rdet ((!₂[0, 0, 1] : Space) - (!₂[1/2, 0, 1] : Space)) ((!₂[0, 0, 0] : Space) - (!₂[0, 0, 1] : Space)) ((!₂[1, 1, 1] : Space) - (!₂[0, 0, 0] : Space)) = -1/2 := by
    norm_num [rdet]
  rw [volume_tet, e]; norm_num

theorem ex_hB : ∃ g : Space ≃ᵃⁱ[ℝ] Space, isoDet g = -1 ∧ g '' convexHull ℝ {(!₂[1/2, 0, 1] : Space), (!₂[0, 0, 1] : Space), (!₂[0, 0, 2] : Space), (!₂[1, 1, 1] : Space)} = convexHull ℝ {(!₂[1/2, 0, 1] : Space), (!₂[0, 0, 1] : Space), (!₂[0, 0, 0] : Space), (!₂[1, 1, 1] : Space)} := by
  obtain ⟨g, h0, h1, h2, h3, hg⟩ := congr_of_lengths (!₂[1/2, 0, 1] : Space) (!₂[0, 0, 1] : Space) (!₂[0, 0, 2] : Space) (!₂[1, 1, 1] : Space) (!₂[1/2, 0, 1] : Space) (!₂[0, 0, 1] : Space) (!₂[0, 0, 0] : Space) (!₂[1, 1, 1] : Space)
    (dist_of_sq (by first | rfl | (simp only [dist_sq3]; norm_num)))
    (dist_of_sq (by first | rfl | (simp only [dist_sq3]; norm_num)))
    (dist_of_sq (by first | rfl | (simp only [dist_sq3]; norm_num)))
    (dist_of_sq (by first | rfl | (simp only [dist_sq3]; norm_num)))
    (dist_of_sq (by first | rfl | (simp only [dist_sq3]; norm_num)))
    (dist_of_sq (by first | rfl | (simp only [dist_sq3]; norm_num)))
  refine ⟨g, ?_, ?_⟩
  · rw [isoDet_of_corners g (!₂[1/2, 0, 1] : Space) (!₂[0, 0, 1] : Space) (!₂[0, 0, 2] : Space) (!₂[1, 1, 1] : Space) (by norm_num [edgeDet]), h0, h1, h2, h3]; norm_num [edgeDet]
  · exact hg.trans (by first | rfl | (refine congrArg (convexHull ℝ) ?_; ext y; simp only [mem_insert_iff, mem_singleton_iff]; tauto))

theorem all_hB (g : Space ≃ᵃⁱ[ℝ] Space) (h : g '' convexHull ℝ {(!₂[1/2, 0, 1] : Space), (!₂[0, 0, 1] : Space), (!₂[0, 0, 2] : Space), (!₂[1, 1, 1] : Space)} = convexHull ℝ {(!₂[1/2, 0, 1] : Space), (!₂[0, 0, 1] : Space), (!₂[0, 0, 0] : Space), (!₂[1, 1, 1] : Space)}) : isoDet g = -1 := by
  obtain ⟨f, hf⟩ := index_of_congr g ![(!₂[1/2, 0, 1] : Space), (!₂[0, 0, 1] : Space), (!₂[0, 0, 2] : Space), (!₂[1, 1, 1] : Space)] ![(!₂[1/2, 0, 1] : Space), (!₂[0, 0, 1] : Space), (!₂[0, 0, 0] : Space), (!₂[1, 1, 1] : Space)] h vol_hB
  have hl : ∀ i j : Fin 4, sqc_hBQ (f i) (f j) = sqc_hBP i j := fun i j => by
    exact_mod_cast (by rw [← sqc_hBQ_eq, ← sqc_hBP_eq, ← hf i, ← hf j, g.dist_map] :
      (sqc_hBQ (f i) (f j) : ℝ) = sqc_hBP i j)
  rcases dec_hB f hl with rfl
  · have h0 : g (!₂[1/2, 0, 1] : Space) = (!₂[1/2, 0, 1] : Space) := hf 0
    have h1 : g (!₂[0, 0, 1] : Space) = (!₂[0, 0, 1] : Space) := hf 1
    have h2 : g (!₂[0, 0, 2] : Space) = (!₂[0, 0, 0] : Space) := hf 2
    have h3 : g (!₂[1, 1, 1] : Space) = (!₂[1, 1, 1] : Space) := hf 3
    rw [isoDet_of_corners g (!₂[1/2, 0, 1] : Space) (!₂[0, 0, 1] : Space) (!₂[0, 0, 2] : Space) (!₂[1, 1, 1] : Space) (by norm_num [edgeDet]), h0, h1, h2, h3]; norm_num [edgeDet]

def sqc_n2aP : Fin 4 → Fin 4 → ℤ := fun i j => ![![0, 4, 12, 12], ![4, 0, 8, 8], ![12, 8, 0, 16], ![12, 8, 16, 0]] i j

theorem sqc_n2aP_eq (u v : Fin 4) : 4 * dist (![(!₂[0, 0, 0] : Space), (!₂[0, 0, 1] : Space), (!₂[1, 1, 1] : Space), (!₂[1, -1, 1] : Space)] u) (![(!₂[0, 0, 0] : Space), (!₂[0, 0, 1] : Space), (!₂[1, 1, 1] : Space), (!₂[1, -1, 1] : Space)] v) ^ 2 = (sqc_n2aP u v : ℝ) := by
  rw [dist_sq3]; fin_cases u <;> fin_cases v <;> simp [sqc_n2aP] <;> norm_num

def sqc_n2aQ : Fin 4 → Fin 4 → ℤ := fun i j => ![![0, 4, 12, 12], ![4, 0, 8, 8], ![12, 8, 0, 16], ![12, 8, 16, 0]] i j

theorem sqc_n2aQ_eq (u v : Fin 4) : 4 * dist (![(!₂[0, 0, 2] : Space), (!₂[0, 0, 1] : Space), (!₂[1, 1, 1] : Space), (!₂[1, -1, 1] : Space)] u) (![(!₂[0, 0, 2] : Space), (!₂[0, 0, 1] : Space), (!₂[1, 1, 1] : Space), (!₂[1, -1, 1] : Space)] v) ^ 2 = (sqc_n2aQ u v : ℝ) := by
  rw [dist_sq3]; fin_cases u <;> fin_cases v <;> simp [sqc_n2aQ] <;> norm_num

theorem dec_n2a : ∀ f : Fin 4 → Fin 4, (∀ i j : Fin 4, sqc_n2aQ (f i) (f j) = sqc_n2aP i j) →
    f = (![0, 1, 2, 3] : Fin 4 → Fin 4) ∨ f = (![0, 1, 3, 2] : Fin 4 → Fin 4) := by decide +kernel

theorem vol_n2a : volume (convexHull ℝ {(!₂[0, 0, 2] : Space), (!₂[0, 0, 1] : Space), (!₂[1, 1, 1] : Space), (!₂[1, -1, 1] : Space)}) ≠ 0 := by
  have e : rdet ((!₂[0, 0, 1] : Space) - (!₂[0, 0, 2] : Space)) ((!₂[1, 1, 1] : Space) - (!₂[0, 0, 1] : Space)) ((!₂[1, -1, 1] : Space) - (!₂[1, 1, 1] : Space)) = 2 := by
    norm_num [rdet]
  rw [volume_tet, e]; norm_num

theorem exp_n2a : ∃ g : Space ≃ᵃⁱ[ℝ] Space, isoDet g = 1 ∧ g '' convexHull ℝ {(!₂[0, 0, 0] : Space), (!₂[0, 0, 1] : Space), (!₂[1, 1, 1] : Space), (!₂[1, -1, 1] : Space)} = convexHull ℝ {(!₂[0, 0, 2] : Space), (!₂[0, 0, 1] : Space), (!₂[1, 1, 1] : Space), (!₂[1, -1, 1] : Space)} := by
  obtain ⟨g, h0, h1, h2, h3, hg⟩ := congr_of_lengths (!₂[0, 0, 0] : Space) (!₂[0, 0, 1] : Space) (!₂[1, 1, 1] : Space) (!₂[1, -1, 1] : Space) (!₂[0, 0, 2] : Space) (!₂[0, 0, 1] : Space) (!₂[1, -1, 1] : Space) (!₂[1, 1, 1] : Space)
    (dist_of_sq (by first | rfl | (simp only [dist_sq3]; norm_num)))
    (dist_of_sq (by first | rfl | (simp only [dist_sq3]; norm_num)))
    (dist_of_sq (by first | rfl | (simp only [dist_sq3]; norm_num)))
    (dist_of_sq (by first | rfl | (simp only [dist_sq3]; norm_num)))
    (dist_of_sq (by first | rfl | (simp only [dist_sq3]; norm_num)))
    (dist_of_sq (by first | rfl | (simp only [dist_sq3]; norm_num)))
  refine ⟨g, ?_, ?_⟩
  · rw [isoDet_of_corners g (!₂[0, 0, 0] : Space) (!₂[0, 0, 1] : Space) (!₂[1, 1, 1] : Space) (!₂[1, -1, 1] : Space) (by norm_num [edgeDet]), h0, h1, h2, h3]; norm_num [edgeDet]
  · exact hg.trans (by first | rfl | (refine congrArg (convexHull ℝ) ?_; ext y; simp only [mem_insert_iff, mem_singleton_iff]; tauto))

theorem exm_n2a : ∃ g : Space ≃ᵃⁱ[ℝ] Space, isoDet g = -1 ∧ g '' convexHull ℝ {(!₂[0, 0, 0] : Space), (!₂[0, 0, 1] : Space), (!₂[1, 1, 1] : Space), (!₂[1, -1, 1] : Space)} = convexHull ℝ {(!₂[0, 0, 2] : Space), (!₂[0, 0, 1] : Space), (!₂[1, 1, 1] : Space), (!₂[1, -1, 1] : Space)} := by
  obtain ⟨g, h0, h1, h2, h3, hg⟩ := congr_of_lengths (!₂[0, 0, 0] : Space) (!₂[0, 0, 1] : Space) (!₂[1, 1, 1] : Space) (!₂[1, -1, 1] : Space) (!₂[0, 0, 2] : Space) (!₂[0, 0, 1] : Space) (!₂[1, 1, 1] : Space) (!₂[1, -1, 1] : Space)
    (dist_of_sq (by first | rfl | (simp only [dist_sq3]; norm_num)))
    (dist_of_sq (by first | rfl | (simp only [dist_sq3]; norm_num)))
    (dist_of_sq (by first | rfl | (simp only [dist_sq3]; norm_num)))
    (dist_of_sq (by first | rfl | (simp only [dist_sq3]; norm_num)))
    (dist_of_sq (by first | rfl | (simp only [dist_sq3]; norm_num)))
    (dist_of_sq (by first | rfl | (simp only [dist_sq3]; norm_num)))
  refine ⟨g, ?_, ?_⟩
  · rw [isoDet_of_corners g (!₂[0, 0, 0] : Space) (!₂[0, 0, 1] : Space) (!₂[1, 1, 1] : Space) (!₂[1, -1, 1] : Space) (by norm_num [edgeDet]), h0, h1, h2, h3]; norm_num [edgeDet]
  · exact hg.trans (by first | rfl | (refine congrArg (convexHull ℝ) ?_; ext y; simp only [mem_insert_iff, mem_singleton_iff]; tauto))

def sqc_n2bP : Fin 4 → Fin 4 → ℤ := fun i j => ![![0, 4, 12, 12], ![4, 0, 8, 8], ![12, 8, 0, 16], ![12, 8, 16, 0]] i j

theorem sqc_n2bP_eq (u v : Fin 4) : 4 * dist (![(!₂[0, 0, 0] : Space), (!₂[0, 0, 1] : Space), (!₂[1, 1, 1] : Space), (!₂[1, -1, 1] : Space)] u) (![(!₂[0, 0, 0] : Space), (!₂[0, 0, 1] : Space), (!₂[1, 1, 1] : Space), (!₂[1, -1, 1] : Space)] v) ^ 2 = (sqc_n2bP u v : ℝ) := by
  rw [dist_sq3]; fin_cases u <;> fin_cases v <;> simp [sqc_n2bP] <;> norm_num

def sqc_n2bQ : Fin 4 → Fin 4 → ℤ := fun i j => ![![0, 4, 12, 12], ![4, 0, 8, 8], ![12, 8, 0, 16], ![12, 8, 16, 0]] i j

theorem sqc_n2bQ_eq (u v : Fin 4) : 4 * dist (![(!₂[0, 0, 0] : Space), (!₂[0, 0, 1] : Space), (!₂[-1, -1, 1] : Space), (!₂[1, -1, 1] : Space)] u) (![(!₂[0, 0, 0] : Space), (!₂[0, 0, 1] : Space), (!₂[-1, -1, 1] : Space), (!₂[1, -1, 1] : Space)] v) ^ 2 = (sqc_n2bQ u v : ℝ) := by
  rw [dist_sq3]; fin_cases u <;> fin_cases v <;> simp [sqc_n2bQ] <;> norm_num

theorem dec_n2b : ∀ f : Fin 4 → Fin 4, (∀ i j : Fin 4, sqc_n2bQ (f i) (f j) = sqc_n2bP i j) →
    f = (![0, 1, 2, 3] : Fin 4 → Fin 4) ∨ f = (![0, 1, 3, 2] : Fin 4 → Fin 4) := by decide +kernel

theorem vol_n2b : volume (convexHull ℝ {(!₂[0, 0, 0] : Space), (!₂[0, 0, 1] : Space), (!₂[-1, -1, 1] : Space), (!₂[1, -1, 1] : Space)}) ≠ 0 := by
  have e : rdet ((!₂[0, 0, 1] : Space) - (!₂[0, 0, 0] : Space)) ((!₂[-1, -1, 1] : Space) - (!₂[0, 0, 1] : Space)) ((!₂[1, -1, 1] : Space) - (!₂[-1, -1, 1] : Space)) = 2 := by
    norm_num [rdet]
  rw [volume_tet, e]; norm_num

theorem exp_n2b : ∃ g : Space ≃ᵃⁱ[ℝ] Space, isoDet g = 1 ∧ g '' convexHull ℝ {(!₂[0, 0, 0] : Space), (!₂[0, 0, 1] : Space), (!₂[1, 1, 1] : Space), (!₂[1, -1, 1] : Space)} = convexHull ℝ {(!₂[0, 0, 0] : Space), (!₂[0, 0, 1] : Space), (!₂[-1, -1, 1] : Space), (!₂[1, -1, 1] : Space)} := by
  obtain ⟨g, h0, h1, h2, h3, hg⟩ := congr_of_lengths (!₂[0, 0, 0] : Space) (!₂[0, 0, 1] : Space) (!₂[1, 1, 1] : Space) (!₂[1, -1, 1] : Space) (!₂[0, 0, 0] : Space) (!₂[0, 0, 1] : Space) (!₂[1, -1, 1] : Space) (!₂[-1, -1, 1] : Space)
    (dist_of_sq (by first | rfl | (simp only [dist_sq3]; norm_num)))
    (dist_of_sq (by first | rfl | (simp only [dist_sq3]; norm_num)))
    (dist_of_sq (by first | rfl | (simp only [dist_sq3]; norm_num)))
    (dist_of_sq (by first | rfl | (simp only [dist_sq3]; norm_num)))
    (dist_of_sq (by first | rfl | (simp only [dist_sq3]; norm_num)))
    (dist_of_sq (by first | rfl | (simp only [dist_sq3]; norm_num)))
  refine ⟨g, ?_, ?_⟩
  · rw [isoDet_of_corners g (!₂[0, 0, 0] : Space) (!₂[0, 0, 1] : Space) (!₂[1, 1, 1] : Space) (!₂[1, -1, 1] : Space) (by norm_num [edgeDet]), h0, h1, h2, h3]; norm_num [edgeDet]
  · exact hg.trans (by first | rfl | (refine congrArg (convexHull ℝ) ?_; ext y; simp only [mem_insert_iff, mem_singleton_iff]; tauto))

theorem exm_n2b : ∃ g : Space ≃ᵃⁱ[ℝ] Space, isoDet g = -1 ∧ g '' convexHull ℝ {(!₂[0, 0, 0] : Space), (!₂[0, 0, 1] : Space), (!₂[1, 1, 1] : Space), (!₂[1, -1, 1] : Space)} = convexHull ℝ {(!₂[0, 0, 0] : Space), (!₂[0, 0, 1] : Space), (!₂[-1, -1, 1] : Space), (!₂[1, -1, 1] : Space)} := by
  obtain ⟨g, h0, h1, h2, h3, hg⟩ := congr_of_lengths (!₂[0, 0, 0] : Space) (!₂[0, 0, 1] : Space) (!₂[1, 1, 1] : Space) (!₂[1, -1, 1] : Space) (!₂[0, 0, 0] : Space) (!₂[0, 0, 1] : Space) (!₂[-1, -1, 1] : Space) (!₂[1, -1, 1] : Space)
    (dist_of_sq (by first | rfl | (simp only [dist_sq3]; norm_num)))
    (dist_of_sq (by first | rfl | (simp only [dist_sq3]; norm_num)))
    (dist_of_sq (by first | rfl | (simp only [dist_sq3]; norm_num)))
    (dist_of_sq (by first | rfl | (simp only [dist_sq3]; norm_num)))
    (dist_of_sq (by first | rfl | (simp only [dist_sq3]; norm_num)))
    (dist_of_sq (by first | rfl | (simp only [dist_sq3]; norm_num)))
  refine ⟨g, ?_, ?_⟩
  · rw [isoDet_of_corners g (!₂[0, 0, 0] : Space) (!₂[0, 0, 1] : Space) (!₂[1, 1, 1] : Space) (!₂[1, -1, 1] : Space) (by norm_num [edgeDet]), h0, h1, h2, h3]; norm_num [edgeDet]
  · exact hg.trans (by first | rfl | (refine congrArg (convexHull ℝ) ?_; ext y; simp only [mem_insert_iff, mem_singleton_iff]; tauto))

def sqc_n4aP : Fin 4 → Fin 4 → ℤ := fun i j => ![![0, 5, 5, 5], ![5, 0, 12, 12], ![5, 12, 0, 16], ![5, 12, 16, 0]] i j

theorem sqc_n4aP_eq (u v : Fin 4) : 4 * dist (![(!₂[1/2, 0, 1] : Space), (!₂[0, 0, 0] : Space), (!₂[1, 1, 1] : Space), (!₂[1, -1, 1] : Space)] u) (![(!₂[1/2, 0, 1] : Space), (!₂[0, 0, 0] : Space), (!₂[1, 1, 1] : Space), (!₂[1, -1, 1] : Space)] v) ^ 2 = (sqc_n4aP u v : ℝ) := by
  rw [dist_sq3]; fin_cases u <;> fin_cases v <;> simp [sqc_n4aP] <;> norm_num

def sqc_n4aQ : Fin 4 → Fin 4 → ℤ := fun i j => ![![0, 5, 5, 5], ![5, 0, 12, 12], ![5, 12, 0, 16], ![5, 12, 16, 0]] i j

theorem sqc_n4aQ_eq (u v : Fin 4) : 4 * dist (![(!₂[1/2, 0, 1] : Space), (!₂[0, 0, 2] : Space), (!₂[1, 1, 1] : Space), (!₂[1, -1, 1] : Space)] u) (![(!₂[1/2, 0, 1] : Space), (!₂[0, 0, 2] : Space), (!₂[1, 1, 1] : Space), (!₂[1, -1, 1] : Space)] v) ^ 2 = (sqc_n4aQ u v : ℝ) := by
  rw [dist_sq3]; fin_cases u <;> fin_cases v <;> simp [sqc_n4aQ] <;> norm_num

theorem dec_n4a : ∀ f : Fin 4 → Fin 4, (∀ i j : Fin 4, sqc_n4aQ (f i) (f j) = sqc_n4aP i j) →
    f = (![0, 1, 2, 3] : Fin 4 → Fin 4) ∨ f = (![0, 1, 3, 2] : Fin 4 → Fin 4) := by decide +kernel

theorem vol_n4a : volume (convexHull ℝ {(!₂[1/2, 0, 1] : Space), (!₂[0, 0, 2] : Space), (!₂[1, 1, 1] : Space), (!₂[1, -1, 1] : Space)}) ≠ 0 := by
  have e : rdet ((!₂[0, 0, 2] : Space) - (!₂[1/2, 0, 1] : Space)) ((!₂[1, 1, 1] : Space) - (!₂[0, 0, 2] : Space)) ((!₂[1, -1, 1] : Space) - (!₂[1, 1, 1] : Space)) = -1 := by
    norm_num [rdet]
  rw [volume_tet, e]; norm_num

theorem exp_n4a : ∃ g : Space ≃ᵃⁱ[ℝ] Space, isoDet g = 1 ∧ g '' convexHull ℝ {(!₂[1/2, 0, 1] : Space), (!₂[0, 0, 0] : Space), (!₂[1, 1, 1] : Space), (!₂[1, -1, 1] : Space)} = convexHull ℝ {(!₂[1/2, 0, 1] : Space), (!₂[0, 0, 2] : Space), (!₂[1, 1, 1] : Space), (!₂[1, -1, 1] : Space)} := by
  obtain ⟨g, h0, h1, h2, h3, hg⟩ := congr_of_lengths (!₂[1/2, 0, 1] : Space) (!₂[0, 0, 0] : Space) (!₂[1, 1, 1] : Space) (!₂[1, -1, 1] : Space) (!₂[1/2, 0, 1] : Space) (!₂[0, 0, 2] : Space) (!₂[1, -1, 1] : Space) (!₂[1, 1, 1] : Space)
    (dist_of_sq (by first | rfl | (simp only [dist_sq3]; norm_num)))
    (dist_of_sq (by first | rfl | (simp only [dist_sq3]; norm_num)))
    (dist_of_sq (by first | rfl | (simp only [dist_sq3]; norm_num)))
    (dist_of_sq (by first | rfl | (simp only [dist_sq3]; norm_num)))
    (dist_of_sq (by first | rfl | (simp only [dist_sq3]; norm_num)))
    (dist_of_sq (by first | rfl | (simp only [dist_sq3]; norm_num)))
  refine ⟨g, ?_, ?_⟩
  · rw [isoDet_of_corners g (!₂[1/2, 0, 1] : Space) (!₂[0, 0, 0] : Space) (!₂[1, 1, 1] : Space) (!₂[1, -1, 1] : Space) (by norm_num [edgeDet]), h0, h1, h2, h3]; norm_num [edgeDet]
  · exact hg.trans (by first | rfl | (refine congrArg (convexHull ℝ) ?_; ext y; simp only [mem_insert_iff, mem_singleton_iff]; tauto))

theorem exm_n4a : ∃ g : Space ≃ᵃⁱ[ℝ] Space, isoDet g = -1 ∧ g '' convexHull ℝ {(!₂[1/2, 0, 1] : Space), (!₂[0, 0, 0] : Space), (!₂[1, 1, 1] : Space), (!₂[1, -1, 1] : Space)} = convexHull ℝ {(!₂[1/2, 0, 1] : Space), (!₂[0, 0, 2] : Space), (!₂[1, 1, 1] : Space), (!₂[1, -1, 1] : Space)} := by
  obtain ⟨g, h0, h1, h2, h3, hg⟩ := congr_of_lengths (!₂[1/2, 0, 1] : Space) (!₂[0, 0, 0] : Space) (!₂[1, 1, 1] : Space) (!₂[1, -1, 1] : Space) (!₂[1/2, 0, 1] : Space) (!₂[0, 0, 2] : Space) (!₂[1, 1, 1] : Space) (!₂[1, -1, 1] : Space)
    (dist_of_sq (by first | rfl | (simp only [dist_sq3]; norm_num)))
    (dist_of_sq (by first | rfl | (simp only [dist_sq3]; norm_num)))
    (dist_of_sq (by first | rfl | (simp only [dist_sq3]; norm_num)))
    (dist_of_sq (by first | rfl | (simp only [dist_sq3]; norm_num)))
    (dist_of_sq (by first | rfl | (simp only [dist_sq3]; norm_num)))
    (dist_of_sq (by first | rfl | (simp only [dist_sq3]; norm_num)))
  refine ⟨g, ?_, ?_⟩
  · rw [isoDet_of_corners g (!₂[1/2, 0, 1] : Space) (!₂[0, 0, 0] : Space) (!₂[1, 1, 1] : Space) (!₂[1, -1, 1] : Space) (by norm_num [edgeDet]), h0, h1, h2, h3]; norm_num [edgeDet]
  · exact hg.trans (by first | rfl | (refine congrArg (convexHull ℝ) ?_; ext y; simp only [mem_insert_iff, mem_singleton_iff]; tauto))

def sqc_n4bP : Fin 4 → Fin 4 → ℤ := fun i j => ![![0, 5, 5, 5], ![5, 0, 12, 12], ![5, 12, 0, 16], ![5, 12, 16, 0]] i j

theorem sqc_n4bP_eq (u v : Fin 4) : 4 * dist (![(!₂[1/2, 0, 1] : Space), (!₂[0, 0, 0] : Space), (!₂[1, 1, 1] : Space), (!₂[1, -1, 1] : Space)] u) (![(!₂[1/2, 0, 1] : Space), (!₂[0, 0, 0] : Space), (!₂[1, 1, 1] : Space), (!₂[1, -1, 1] : Space)] v) ^ 2 = (sqc_n4bP u v : ℝ) := by
  rw [dist_sq3]; fin_cases u <;> fin_cases v <;> simp [sqc_n4bP] <;> norm_num

def sqc_n4bQ : Fin 4 → Fin 4 → ℤ := fun i j => ![![0, 5, 5, 5], ![5, 0, 12, 12], ![5, 12, 0, 16], ![5, 12, 16, 0]] i j

theorem sqc_n4bQ_eq (u v : Fin 4) : 4 * dist (![(!₂[1/2, 0, 1] : Space), (!₂[1, 1, 1] : Space), (!₂[0, 0, 0] : Space), (!₂[0, 0, 2] : Space)] u) (![(!₂[1/2, 0, 1] : Space), (!₂[1, 1, 1] : Space), (!₂[0, 0, 0] : Space), (!₂[0, 0, 2] : Space)] v) ^ 2 = (sqc_n4bQ u v : ℝ) := by
  rw [dist_sq3]; fin_cases u <;> fin_cases v <;> simp [sqc_n4bQ] <;> norm_num

theorem dec_n4b : ∀ f : Fin 4 → Fin 4, (∀ i j : Fin 4, sqc_n4bQ (f i) (f j) = sqc_n4bP i j) →
    f = (![0, 1, 2, 3] : Fin 4 → Fin 4) ∨ f = (![0, 1, 3, 2] : Fin 4 → Fin 4) := by decide +kernel

theorem vol_n4b : volume (convexHull ℝ {(!₂[1/2, 0, 1] : Space), (!₂[1, 1, 1] : Space), (!₂[0, 0, 0] : Space), (!₂[0, 0, 2] : Space)}) ≠ 0 := by
  have e : rdet ((!₂[1, 1, 1] : Space) - (!₂[1/2, 0, 1] : Space)) ((!₂[0, 0, 0] : Space) - (!₂[1, 1, 1] : Space)) ((!₂[0, 0, 2] : Space) - (!₂[0, 0, 0] : Space)) = 1 := by
    norm_num [rdet]
  rw [volume_tet, e]; norm_num

theorem exp_n4b : ∃ g : Space ≃ᵃⁱ[ℝ] Space, isoDet g = 1 ∧ g '' convexHull ℝ {(!₂[1/2, 0, 1] : Space), (!₂[0, 0, 0] : Space), (!₂[1, 1, 1] : Space), (!₂[1, -1, 1] : Space)} = convexHull ℝ {(!₂[1/2, 0, 1] : Space), (!₂[1, 1, 1] : Space), (!₂[0, 0, 0] : Space), (!₂[0, 0, 2] : Space)} := by
  obtain ⟨g, h0, h1, h2, h3, hg⟩ := congr_of_lengths (!₂[1/2, 0, 1] : Space) (!₂[0, 0, 0] : Space) (!₂[1, 1, 1] : Space) (!₂[1, -1, 1] : Space) (!₂[1/2, 0, 1] : Space) (!₂[1, 1, 1] : Space) (!₂[0, 0, 0] : Space) (!₂[0, 0, 2] : Space)
    (dist_of_sq (by first | rfl | (simp only [dist_sq3]; norm_num)))
    (dist_of_sq (by first | rfl | (simp only [dist_sq3]; norm_num)))
    (dist_of_sq (by first | rfl | (simp only [dist_sq3]; norm_num)))
    (dist_of_sq (by first | rfl | (simp only [dist_sq3]; norm_num)))
    (dist_of_sq (by first | rfl | (simp only [dist_sq3]; norm_num)))
    (dist_of_sq (by first | rfl | (simp only [dist_sq3]; norm_num)))
  refine ⟨g, ?_, ?_⟩
  · rw [isoDet_of_corners g (!₂[1/2, 0, 1] : Space) (!₂[0, 0, 0] : Space) (!₂[1, 1, 1] : Space) (!₂[1, -1, 1] : Space) (by norm_num [edgeDet]), h0, h1, h2, h3]; norm_num [edgeDet]
  · exact hg.trans (by first | rfl | (refine congrArg (convexHull ℝ) ?_; ext y; simp only [mem_insert_iff, mem_singleton_iff]; tauto))

theorem exm_n4b : ∃ g : Space ≃ᵃⁱ[ℝ] Space, isoDet g = -1 ∧ g '' convexHull ℝ {(!₂[1/2, 0, 1] : Space), (!₂[0, 0, 0] : Space), (!₂[1, 1, 1] : Space), (!₂[1, -1, 1] : Space)} = convexHull ℝ {(!₂[1/2, 0, 1] : Space), (!₂[1, 1, 1] : Space), (!₂[0, 0, 0] : Space), (!₂[0, 0, 2] : Space)} := by
  obtain ⟨g, h0, h1, h2, h3, hg⟩ := congr_of_lengths (!₂[1/2, 0, 1] : Space) (!₂[0, 0, 0] : Space) (!₂[1, 1, 1] : Space) (!₂[1, -1, 1] : Space) (!₂[1/2, 0, 1] : Space) (!₂[1, 1, 1] : Space) (!₂[0, 0, 2] : Space) (!₂[0, 0, 0] : Space)
    (dist_of_sq (by first | rfl | (simp only [dist_sq3]; norm_num)))
    (dist_of_sq (by first | rfl | (simp only [dist_sq3]; norm_num)))
    (dist_of_sq (by first | rfl | (simp only [dist_sq3]; norm_num)))
    (dist_of_sq (by first | rfl | (simp only [dist_sq3]; norm_num)))
    (dist_of_sq (by first | rfl | (simp only [dist_sq3]; norm_num)))
    (dist_of_sq (by first | rfl | (simp only [dist_sq3]; norm_num)))
  refine ⟨g, ?_, ?_⟩
  · rw [isoDet_of_corners g (!₂[1/2, 0, 1] : Space) (!₂[0, 0, 0] : Space) (!₂[1, 1, 1] : Space) (!₂[1, -1, 1] : Space) (by norm_num [edgeDet]), h0, h1, h2, h3]; norm_num [edgeDet]
  · exact hg.trans (by first | rfl | (refine congrArg (convexHull ℝ) ?_; ext y; simp only [mem_insert_iff, mem_singleton_iff]; tauto))

def sqc_n4cP : Fin 4 → Fin 4 → ℤ := fun i j => ![![0, 5, 5, 5], ![5, 0, 12, 12], ![5, 12, 0, 16], ![5, 12, 16, 0]] i j

theorem sqc_n4cP_eq (u v : Fin 4) : 4 * dist (![(!₂[1/2, 0, 1] : Space), (!₂[0, 0, 0] : Space), (!₂[1, 1, 1] : Space), (!₂[1, -1, 1] : Space)] u) (![(!₂[1/2, 0, 1] : Space), (!₂[0, 0, 0] : Space), (!₂[1, 1, 1] : Space), (!₂[1, -1, 1] : Space)] v) ^ 2 = (sqc_n4cP u v : ℝ) := by
  rw [dist_sq3]; fin_cases u <;> fin_cases v <;> simp [sqc_n4cP] <;> norm_num

def sqc_n4cQ : Fin 4 → Fin 4 → ℤ := fun i j => ![![0, 5, 5, 5], ![5, 0, 12, 12], ![5, 12, 0, 16], ![5, 12, 16, 0]] i j

theorem sqc_n4cQ_eq (u v : Fin 4) : 4 * dist (![(!₂[1/2, 0, 1] : Space), (!₂[1, -1, 1] : Space), (!₂[0, 0, 0] : Space), (!₂[0, 0, 2] : Space)] u) (![(!₂[1/2, 0, 1] : Space), (!₂[1, -1, 1] : Space), (!₂[0, 0, 0] : Space), (!₂[0, 0, 2] : Space)] v) ^ 2 = (sqc_n4cQ u v : ℝ) := by
  rw [dist_sq3]; fin_cases u <;> fin_cases v <;> simp [sqc_n4cQ] <;> norm_num

theorem dec_n4c : ∀ f : Fin 4 → Fin 4, (∀ i j : Fin 4, sqc_n4cQ (f i) (f j) = sqc_n4cP i j) →
    f = (![0, 1, 2, 3] : Fin 4 → Fin 4) ∨ f = (![0, 1, 3, 2] : Fin 4 → Fin 4) := by decide +kernel

theorem vol_n4c : volume (convexHull ℝ {(!₂[1/2, 0, 1] : Space), (!₂[1, -1, 1] : Space), (!₂[0, 0, 0] : Space), (!₂[0, 0, 2] : Space)}) ≠ 0 := by
  have e : rdet ((!₂[1, -1, 1] : Space) - (!₂[1/2, 0, 1] : Space)) ((!₂[0, 0, 0] : Space) - (!₂[1, -1, 1] : Space)) ((!₂[0, 0, 2] : Space) - (!₂[0, 0, 0] : Space)) = -1 := by
    norm_num [rdet]
  rw [volume_tet, e]; norm_num

theorem exp_n4c : ∃ g : Space ≃ᵃⁱ[ℝ] Space, isoDet g = 1 ∧ g '' convexHull ℝ {(!₂[1/2, 0, 1] : Space), (!₂[0, 0, 0] : Space), (!₂[1, 1, 1] : Space), (!₂[1, -1, 1] : Space)} = convexHull ℝ {(!₂[1/2, 0, 1] : Space), (!₂[1, -1, 1] : Space), (!₂[0, 0, 0] : Space), (!₂[0, 0, 2] : Space)} := by
  obtain ⟨g, h0, h1, h2, h3, hg⟩ := congr_of_lengths (!₂[1/2, 0, 1] : Space) (!₂[0, 0, 0] : Space) (!₂[1, 1, 1] : Space) (!₂[1, -1, 1] : Space) (!₂[1/2, 0, 1] : Space) (!₂[1, -1, 1] : Space) (!₂[0, 0, 2] : Space) (!₂[0, 0, 0] : Space)
    (dist_of_sq (by first | rfl | (simp only [dist_sq3]; norm_num)))
    (dist_of_sq (by first | rfl | (simp only [dist_sq3]; norm_num)))
    (dist_of_sq (by first | rfl | (simp only [dist_sq3]; norm_num)))
    (dist_of_sq (by first | rfl | (simp only [dist_sq3]; norm_num)))
    (dist_of_sq (by first | rfl | (simp only [dist_sq3]; norm_num)))
    (dist_of_sq (by first | rfl | (simp only [dist_sq3]; norm_num)))
  refine ⟨g, ?_, ?_⟩
  · rw [isoDet_of_corners g (!₂[1/2, 0, 1] : Space) (!₂[0, 0, 0] : Space) (!₂[1, 1, 1] : Space) (!₂[1, -1, 1] : Space) (by norm_num [edgeDet]), h0, h1, h2, h3]; norm_num [edgeDet]
  · exact hg.trans (by first | rfl | (refine congrArg (convexHull ℝ) ?_; ext y; simp only [mem_insert_iff, mem_singleton_iff]; tauto))

theorem exm_n4c : ∃ g : Space ≃ᵃⁱ[ℝ] Space, isoDet g = -1 ∧ g '' convexHull ℝ {(!₂[1/2, 0, 1] : Space), (!₂[0, 0, 0] : Space), (!₂[1, 1, 1] : Space), (!₂[1, -1, 1] : Space)} = convexHull ℝ {(!₂[1/2, 0, 1] : Space), (!₂[1, -1, 1] : Space), (!₂[0, 0, 0] : Space), (!₂[0, 0, 2] : Space)} := by
  obtain ⟨g, h0, h1, h2, h3, hg⟩ := congr_of_lengths (!₂[1/2, 0, 1] : Space) (!₂[0, 0, 0] : Space) (!₂[1, 1, 1] : Space) (!₂[1, -1, 1] : Space) (!₂[1/2, 0, 1] : Space) (!₂[1, -1, 1] : Space) (!₂[0, 0, 0] : Space) (!₂[0, 0, 2] : Space)
    (dist_of_sq (by first | rfl | (simp only [dist_sq3]; norm_num)))
    (dist_of_sq (by first | rfl | (simp only [dist_sq3]; norm_num)))
    (dist_of_sq (by first | rfl | (simp only [dist_sq3]; norm_num)))
    (dist_of_sq (by first | rfl | (simp only [dist_sq3]; norm_num)))
    (dist_of_sq (by first | rfl | (simp only [dist_sq3]; norm_num)))
    (dist_of_sq (by first | rfl | (simp only [dist_sq3]; norm_num)))
  refine ⟨g, ?_, ?_⟩
  · rw [isoDet_of_corners g (!₂[1/2, 0, 1] : Space) (!₂[0, 0, 0] : Space) (!₂[1, 1, 1] : Space) (!₂[1, -1, 1] : Space) (by norm_num [edgeDet]), h0, h1, h2, h3]; norm_num [edgeDet]
  · exact hg.trans (by first | rfl | (refine congrArg (convexHull ℝ) ?_; ext y; simp only [mem_insert_iff, mem_singleton_iff]; tauto))

def sqc_t2hP : Fin 4 → Fin 4 → ℤ := fun i j => ![![0, 12, 11, 16], ![12, 0, 11, 12], ![11, 11, 0, 3], ![16, 12, 3, 0]] i j

theorem sqc_t2hP_eq (u v : Fin 4) : 4 * dist (![(!₂[0, 0, 0] : Space), (!₂[1, 1, 1] : Space), (!₂[1/2, -1/2, 3/2] : Space), (!₂[0, 0, 2] : Space)] u) (![(!₂[0, 0, 0] : Space), (!₂[1, 1, 1] : Space), (!₂[1/2, -1/2, 3/2] : Space), (!₂[0, 0, 2] : Space)] v) ^ 2 = (sqc_t2hP u v : ℝ) := by
  rw [dist_sq3]; fin_cases u <;> fin_cases v <;> simp [sqc_t2hP] <;> norm_num

def sqc_t2hQ : Fin 4 → Fin 4 → ℤ := fun i j => ![![0, 12, 11, 16], ![12, 0, 11, 12], ![11, 11, 0, 3], ![16, 12, 3, 0]] i j

theorem sqc_t2hQ_eq (u v : Fin 4) : 4 * dist (![(!₂[1, 1, 1] : Space), (!₂[0, 0, 0] : Space), (!₂[1/2, -1/2, 3/2] : Space), (!₂[1, -1, 1] : Space)] u) (![(!₂[1, 1, 1] : Space), (!₂[0, 0, 0] : Space), (!₂[1/2, -1/2, 3/2] : Space), (!₂[1, -1, 1] : Space)] v) ^ 2 = (sqc_t2hQ u v : ℝ) := by
  rw [dist_sq3]; fin_cases u <;> fin_cases v <;> simp [sqc_t2hQ] <;> norm_num

theorem dec_t2h : ∀ f : Fin 4 → Fin 4, (∀ i j : Fin 4, sqc_t2hQ (f i) (f j) = sqc_t2hP i j) →
    f = (![0, 1, 2, 3] : Fin 4 → Fin 4) := by decide +kernel

theorem vol_t2h : volume (convexHull ℝ {(!₂[1, 1, 1] : Space), (!₂[0, 0, 0] : Space), (!₂[1/2, -1/2, 3/2] : Space), (!₂[1, -1, 1] : Space)}) ≠ 0 := by
  have e : rdet ((!₂[0, 0, 0] : Space) - (!₂[1, 1, 1] : Space)) ((!₂[1/2, -1/2, 3/2] : Space) - (!₂[0, 0, 0] : Space)) ((!₂[1, -1, 1] : Space) - (!₂[1/2, -1/2, 3/2] : Space)) = -2 := by
    norm_num [rdet]
  rw [volume_tet, e]; norm_num

theorem ex_t2h : ∃ g : Space ≃ᵃⁱ[ℝ] Space, isoDet g = 1 ∧ g '' convexHull ℝ {(!₂[0, 0, 0] : Space), (!₂[1, 1, 1] : Space), (!₂[1/2, -1/2, 3/2] : Space), (!₂[0, 0, 2] : Space)} = convexHull ℝ {(!₂[1, 1, 1] : Space), (!₂[0, 0, 0] : Space), (!₂[1/2, -1/2, 3/2] : Space), (!₂[1, -1, 1] : Space)} := by
  obtain ⟨g, h0, h1, h2, h3, hg⟩ := congr_of_lengths (!₂[0, 0, 0] : Space) (!₂[1, 1, 1] : Space) (!₂[1/2, -1/2, 3/2] : Space) (!₂[0, 0, 2] : Space) (!₂[1, 1, 1] : Space) (!₂[0, 0, 0] : Space) (!₂[1/2, -1/2, 3/2] : Space) (!₂[1, -1, 1] : Space)
    (dist_of_sq (by first | rfl | (simp only [dist_sq3]; norm_num)))
    (dist_of_sq (by first | rfl | (simp only [dist_sq3]; norm_num)))
    (dist_of_sq (by first | rfl | (simp only [dist_sq3]; norm_num)))
    (dist_of_sq (by first | rfl | (simp only [dist_sq3]; norm_num)))
    (dist_of_sq (by first | rfl | (simp only [dist_sq3]; norm_num)))
    (dist_of_sq (by first | rfl | (simp only [dist_sq3]; norm_num)))
  refine ⟨g, ?_, ?_⟩
  · rw [isoDet_of_corners g (!₂[0, 0, 0] : Space) (!₂[1, 1, 1] : Space) (!₂[1/2, -1/2, 3/2] : Space) (!₂[0, 0, 2] : Space) (by norm_num [edgeDet]), h0, h1, h2, h3]; norm_num [edgeDet]
  · exact hg.trans (by first | rfl | (refine congrArg (convexHull ℝ) ?_; ext y; simp only [mem_insert_iff, mem_singleton_iff]; tauto))

theorem all_t2h (g : Space ≃ᵃⁱ[ℝ] Space) (h : g '' convexHull ℝ {(!₂[0, 0, 0] : Space), (!₂[1, 1, 1] : Space), (!₂[1/2, -1/2, 3/2] : Space), (!₂[0, 0, 2] : Space)} = convexHull ℝ {(!₂[1, 1, 1] : Space), (!₂[0, 0, 0] : Space), (!₂[1/2, -1/2, 3/2] : Space), (!₂[1, -1, 1] : Space)}) : isoDet g = 1 := by
  obtain ⟨f, hf⟩ := index_of_congr g ![(!₂[0, 0, 0] : Space), (!₂[1, 1, 1] : Space), (!₂[1/2, -1/2, 3/2] : Space), (!₂[0, 0, 2] : Space)] ![(!₂[1, 1, 1] : Space), (!₂[0, 0, 0] : Space), (!₂[1/2, -1/2, 3/2] : Space), (!₂[1, -1, 1] : Space)] h vol_t2h
  have hl : ∀ i j : Fin 4, sqc_t2hQ (f i) (f j) = sqc_t2hP i j := fun i j => by
    exact_mod_cast (by rw [← sqc_t2hQ_eq, ← sqc_t2hP_eq, ← hf i, ← hf j, g.dist_map] :
      (sqc_t2hQ (f i) (f j) : ℝ) = sqc_t2hP i j)
  rcases dec_t2h f hl with rfl
  · have h0 : g (!₂[0, 0, 0] : Space) = (!₂[1, 1, 1] : Space) := hf 0
    have h1 : g (!₂[1, 1, 1] : Space) = (!₂[0, 0, 0] : Space) := hf 1
    have h2 : g (!₂[1/2, -1/2, 3/2] : Space) = (!₂[1/2, -1/2, 3/2] : Space) := hf 2
    have h3 : g (!₂[0, 0, 2] : Space) = (!₂[1, -1, 1] : Space) := hf 3
    rw [isoDet_of_corners g (!₂[0, 0, 0] : Space) (!₂[1, 1, 1] : Space) (!₂[1/2, -1/2, 3/2] : Space) (!₂[0, 0, 2] : Space) (by norm_num [edgeDet]), h0, h1, h2, h3]; norm_num [edgeDet]

def sqc_t2d : Fin 4 → Fin 4 → ℤ := fun i j => ![![0, 12, 11, 16], ![12, 0, 11, 12], ![11, 11, 0, 3], ![16, 12, 3, 0]] i j

theorem sqc_t2d_eq (u v : Fin 4) : 4 * dist (![(!₂[0, 0, 0] : Space), (!₂[1, 1, 1] : Space), (!₂[1/2, -1/2, 3/2] : Space), (!₂[0, 0, 2] : Space)] u) (![(!₂[0, 0, 0] : Space), (!₂[1, 1, 1] : Space), (!₂[1/2, -1/2, 3/2] : Space), (!₂[0, 0, 2] : Space)] v) ^ 2 = (sqc_t2d u v : ℝ) := by
  rw [dist_sq3]; fin_cases u <;> fin_cases v <;> simp [sqc_t2d] <;> norm_num

theorem dec_t2d : ∀ f : Fin 4 → Fin 4, (∀ i j : Fin 4, sqc_t2d (f i) (f j) = sqc_t2d i j) → f = (![0, 1, 2, 3] : Fin 4 → Fin 4) := by decide +kernel

theorem vol_t2d : volume (convexHull ℝ {(!₂[0, 0, 0] : Space), (!₂[1, 1, 1] : Space), (!₂[1/2, -1/2, 3/2] : Space), (!₂[0, 0, 2] : Space)}) ≠ 0 := by
  have e : rdet ((!₂[1, 1, 1] : Space) - (!₂[0, 0, 0] : Space)) ((!₂[1/2, -1/2, 3/2] : Space) - (!₂[1, 1, 1] : Space)) ((!₂[0, 0, 2] : Space) - (!₂[1/2, -1/2, 3/2] : Space)) = -2 := by
    norm_num [rdet]
  rw [volume_tet, e]; norm_num

theorem t2_sym_refl (g : Space ≃ᵃⁱ[ℝ] Space) (h : g '' baumgartnerT2 = baumgartnerT2) :
    g = AffineIsometryEquiv.refl ℝ Space := by
  obtain ⟨f, hf⟩ := index_of_congr g ![(!₂[0, 0, 0] : Space), (!₂[1, 1, 1] : Space), (!₂[1/2, -1/2, 3/2] : Space), (!₂[0, 0, 2] : Space)] ![(!₂[0, 0, 0] : Space), (!₂[1, 1, 1] : Space), (!₂[1/2, -1/2, 3/2] : Space), (!₂[0, 0, 2] : Space)] h vol_t2d
  have hl : ∀ i j : Fin 4, sqc_t2d (f i) (f j) = sqc_t2d i j := fun i j => by
    exact_mod_cast (by rw [← sqc_t2d_eq, ← sqc_t2d_eq, ← hf i, ← hf j, g.dist_map] :
      (sqc_t2d (f i) (f j) : ℝ) = sqc_t2d i j)
  have e := dec_t2d f hl
  subst e
  exact iso_eq_refl g (!₂[0, 0, 0] : Space) (!₂[1, 1, 1] : Space) (!₂[1/2, -1/2, 3/2] : Space) (!₂[0, 0, 2] : Space) (by norm_num [edgeDet]) (hf 0) (hf 1) (hf 2) (hf 3)

abbrev relF1 (D : Fin 4 → Fin 4 → ℤ) (f : Fin 4 → Fin 4) : Prop :=
  0 < D (f 0) (f 1) ∧
    D (f 0) (f 1) = D (f 1) (f 2) ∧
    D (f 1) (f 2) = D (f 2) (f 3) ∧
    D (f 0) (f 2) = D (f 1) (f 3) ∧
    3 * (D (f 0) (f 2) - D (f 0) (f 1)) = D (f 0) (f 3) ∧
    D (f 0) (f 3) ≤ 9 * D (f 0) (f 1)

theorem fam1_relF (a k : ℝ) (hk : 0 < k) (Q : Fin 4 → Space) (D : Fin 4 → Fin 4 → ℤ)
    (hQ : ∀ u v, 4 * dist (Q u) (Q v) ^ 2 = (D u v : ℝ)) (f : Fin 4 → Fin 4)
    (h : ∀ i j : Fin 4, k * dist (![(!₂[0, 0, 0] : Space), (!₂[1, 0, a] : Space), (!₂[1/2, √3/2, 2*a] : Space), (!₂[0, 0, 3*a] : Space)] i) (![(!₂[0, 0, 0] : Space), (!₂[1, 0, a] : Space), (!₂[1/2, √3/2, 2*a] : Space), (!₂[0, 0, 3*a] : Space)] j) = dist (Q (f i)) (Q (f j))) : relF1 D f := by
  have E : ∀ i j : Fin 4, 4 * k ^ 2 * dist (![(!₂[0, 0, 0] : Space), (!₂[1, 0, a] : Space), (!₂[1/2, √3/2, 2*a] : Space), (!₂[0, 0, 3*a] : Space)] i) (![(!₂[0, 0, 0] : Space), (!₂[1, 0, a] : Space), (!₂[1/2, √3/2, 2*a] : Space), (!₂[0, 0, 3*a] : Space)] j) ^ 2 = (D (f i) (f j) : ℝ) := fun i j => by
    rw [← hQ, ← h i j]; ring
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hk2 : 0 < k ^ 2 := by positivity
  have hka := mul_nonneg hk2.le (sq_nonneg a)
  have d01 : dist (![(!₂[0, 0, 0] : Space), (!₂[1, 0, a] : Space), (!₂[1/2, √3/2, 2*a] : Space), (!₂[0, 0, 3*a] : Space)] 0) (![(!₂[0, 0, 0] : Space), (!₂[1, 0, a] : Space), (!₂[1/2, √3/2, 2*a] : Space), (!₂[0, 0, 3*a] : Space)] 1) ^ 2 = 1 + a ^ 2 := by
    rw [dist_sq3]; simp
  have e01 : 4 * k ^ 2 * (1 + a ^ 2) = (D (f 0) (f 1) : ℝ) := by rw [← d01]; exact E 0 1
  have d02 : dist (![(!₂[0, 0, 0] : Space), (!₂[1, 0, a] : Space), (!₂[1/2, √3/2, 2*a] : Space), (!₂[0, 0, 3*a] : Space)] 0) (![(!₂[0, 0, 0] : Space), (!₂[1, 0, a] : Space), (!₂[1/2, √3/2, 2*a] : Space), (!₂[0, 0, 3*a] : Space)] 2) ^ 2 = 1 + 4 * a ^ 2 := by
    rw [dist_sq3]; simp; linear_combination (1/4) * h3
  have e02 : 4 * k ^ 2 * (1 + 4 * a ^ 2) = (D (f 0) (f 2) : ℝ) := by rw [← d02]; exact E 0 2
  have d03 : dist (![(!₂[0, 0, 0] : Space), (!₂[1, 0, a] : Space), (!₂[1/2, √3/2, 2*a] : Space), (!₂[0, 0, 3*a] : Space)] 0) (![(!₂[0, 0, 0] : Space), (!₂[1, 0, a] : Space), (!₂[1/2, √3/2, 2*a] : Space), (!₂[0, 0, 3*a] : Space)] 3) ^ 2 = 9 * a ^ 2 := by
    rw [dist_sq3]; simp; linear_combination (0) * h3
  have e03 : 4 * k ^ 2 * (9 * a ^ 2) = (D (f 0) (f 3) : ℝ) := by rw [← d03]; exact E 0 3
  have d12 : dist (![(!₂[0, 0, 0] : Space), (!₂[1, 0, a] : Space), (!₂[1/2, √3/2, 2*a] : Space), (!₂[0, 0, 3*a] : Space)] 1) (![(!₂[0, 0, 0] : Space), (!₂[1, 0, a] : Space), (!₂[1/2, √3/2, 2*a] : Space), (!₂[0, 0, 3*a] : Space)] 2) ^ 2 = 1 + a ^ 2 := by
    rw [dist_sq3]; simp; linear_combination (1/4) * h3
  have e12 : 4 * k ^ 2 * (1 + a ^ 2) = (D (f 1) (f 2) : ℝ) := by rw [← d12]; exact E 1 2
  have d13 : dist (![(!₂[0, 0, 0] : Space), (!₂[1, 0, a] : Space), (!₂[1/2, √3/2, 2*a] : Space), (!₂[0, 0, 3*a] : Space)] 1) (![(!₂[0, 0, 0] : Space), (!₂[1, 0, a] : Space), (!₂[1/2, √3/2, 2*a] : Space), (!₂[0, 0, 3*a] : Space)] 3) ^ 2 = 1 + 4 * a ^ 2 := by
    rw [dist_sq3]; simp; linear_combination (0) * h3
  have e13 : 4 * k ^ 2 * (1 + 4 * a ^ 2) = (D (f 1) (f 3) : ℝ) := by rw [← d13]; exact E 1 3
  have d23 : dist (![(!₂[0, 0, 0] : Space), (!₂[1, 0, a] : Space), (!₂[1/2, √3/2, 2*a] : Space), (!₂[0, 0, 3*a] : Space)] 2) (![(!₂[0, 0, 0] : Space), (!₂[1, 0, a] : Space), (!₂[1/2, √3/2, 2*a] : Space), (!₂[0, 0, 3*a] : Space)] 3) ^ 2 = 1 + a ^ 2 := by
    rw [dist_sq3]; simp; linear_combination (1/4) * h3
  have e23 : 4 * k ^ 2 * (1 + a ^ 2) = (D (f 2) (f 3) : ℝ) := by rw [← d23]; exact E 2 3
  exact ⟨by exact_mod_cast (by nlinarith : 0 < (D (f 0) (f 1) : ℝ)),
    by exact_mod_cast (by nlinarith : (D (f 0) (f 1) : ℝ) = (D (f 1) (f 2) : ℝ)),
    by exact_mod_cast (by nlinarith : (D (f 1) (f 2) : ℝ) = (D (f 2) (f 3) : ℝ)),
    by exact_mod_cast (by nlinarith : (D (f 0) (f 2) : ℝ) = (D (f 1) (f 3) : ℝ)),
    by exact_mod_cast (by nlinarith : 3 * ((D (f 0) (f 2) : ℝ) - (D (f 0) (f 1) : ℝ)) = (D (f 0) (f 3) : ℝ)),
    by exact_mod_cast (by nlinarith : (D (f 0) (f 3) : ℝ) ≤ 9 * (D (f 0) (f 1) : ℝ))⟩

abbrev relF2 (D : Fin 4 → Fin 4 → ℤ) (f : Fin 4 → Fin 4) : Prop :=
  0 < D (f 0) (f 1) ∧
    D (f 0) (f 1) = D (f 1) (f 2) ∧
    D (f 1) (f 3) = D (f 2) (f 3) ∧
    3 * (D (f 0) (f 2) - D (f 0) (f 1)) = 4 * D (f 0) (f 3) ∧
    3 * (D (f 0) (f 1) - D (f 1) (f 3)) = D (f 0) (f 3) ∧
    D (f 0) (f 3) ≤ 9 * D (f 1) (f 3)

theorem fam2_relF (a k : ℝ) (hk : 0 < k) (Q : Fin 4 → Space) (D : Fin 4 → Fin 4 → ℤ)
    (hQ : ∀ u v, 4 * dist (Q u) (Q v) ^ 2 = (D u v : ℝ)) (f : Fin 4 → Fin 4)
    (h : ∀ i j : Fin 4, k * dist (![(!₂[0, 0, 0] : Space), (!₂[1, 0, a] : Space), (!₂[1/2, √3/2, 2*a] : Space), (!₂[0, 0, 3*a/2] : Space)] i) (![(!₂[0, 0, 0] : Space), (!₂[1, 0, a] : Space), (!₂[1/2, √3/2, 2*a] : Space), (!₂[0, 0, 3*a/2] : Space)] j) = dist (Q (f i)) (Q (f j))) : relF2 D f := by
  have E : ∀ i j : Fin 4, 4 * k ^ 2 * dist (![(!₂[0, 0, 0] : Space), (!₂[1, 0, a] : Space), (!₂[1/2, √3/2, 2*a] : Space), (!₂[0, 0, 3*a/2] : Space)] i) (![(!₂[0, 0, 0] : Space), (!₂[1, 0, a] : Space), (!₂[1/2, √3/2, 2*a] : Space), (!₂[0, 0, 3*a/2] : Space)] j) ^ 2 = (D (f i) (f j) : ℝ) := fun i j => by
    rw [← hQ, ← h i j]; ring
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hk2 : 0 < k ^ 2 := by positivity
  have hka := mul_nonneg hk2.le (sq_nonneg a)
  have d01 : dist (![(!₂[0, 0, 0] : Space), (!₂[1, 0, a] : Space), (!₂[1/2, √3/2, 2*a] : Space), (!₂[0, 0, 3*a/2] : Space)] 0) (![(!₂[0, 0, 0] : Space), (!₂[1, 0, a] : Space), (!₂[1/2, √3/2, 2*a] : Space), (!₂[0, 0, 3*a/2] : Space)] 1) ^ 2 = 1 + a ^ 2 := by
    rw [dist_sq3]; simp
  have e01 : 4 * k ^ 2 * (1 + a ^ 2) = (D (f 0) (f 1) : ℝ) := by rw [← d01]; exact E 0 1
  have d02 : dist (![(!₂[0, 0, 0] : Space), (!₂[1, 0, a] : Space), (!₂[1/2, √3/2, 2*a] : Space), (!₂[0, 0, 3*a/2] : Space)] 0) (![(!₂[0, 0, 0] : Space), (!₂[1, 0, a] : Space), (!₂[1/2, √3/2, 2*a] : Space), (!₂[0, 0, 3*a/2] : Space)] 2) ^ 2 = 1 + 4 * a ^ 2 := by
    rw [dist_sq3]; simp; linear_combination (1/4) * h3
  have e02 : 4 * k ^ 2 * (1 + 4 * a ^ 2) = (D (f 0) (f 2) : ℝ) := by rw [← d02]; exact E 0 2
  have d03 : dist (![(!₂[0, 0, 0] : Space), (!₂[1, 0, a] : Space), (!₂[1/2, √3/2, 2*a] : Space), (!₂[0, 0, 3*a/2] : Space)] 0) (![(!₂[0, 0, 0] : Space), (!₂[1, 0, a] : Space), (!₂[1/2, √3/2, 2*a] : Space), (!₂[0, 0, 3*a/2] : Space)] 3) ^ 2 = 9 * a ^ 2 / 4 := by
    rw [dist_sq3]; simp; linear_combination (0) * h3
  have e03 : 4 * k ^ 2 * (9 * a ^ 2 / 4) = (D (f 0) (f 3) : ℝ) := by rw [← d03]; exact E 0 3
  have d12 : dist (![(!₂[0, 0, 0] : Space), (!₂[1, 0, a] : Space), (!₂[1/2, √3/2, 2*a] : Space), (!₂[0, 0, 3*a/2] : Space)] 1) (![(!₂[0, 0, 0] : Space), (!₂[1, 0, a] : Space), (!₂[1/2, √3/2, 2*a] : Space), (!₂[0, 0, 3*a/2] : Space)] 2) ^ 2 = 1 + a ^ 2 := by
    rw [dist_sq3]; simp; linear_combination (1/4) * h3
  have e12 : 4 * k ^ 2 * (1 + a ^ 2) = (D (f 1) (f 2) : ℝ) := by rw [← d12]; exact E 1 2
  have d13 : dist (![(!₂[0, 0, 0] : Space), (!₂[1, 0, a] : Space), (!₂[1/2, √3/2, 2*a] : Space), (!₂[0, 0, 3*a/2] : Space)] 1) (![(!₂[0, 0, 0] : Space), (!₂[1, 0, a] : Space), (!₂[1/2, √3/2, 2*a] : Space), (!₂[0, 0, 3*a/2] : Space)] 3) ^ 2 = 1 + a ^ 2 / 4 := by
    rw [dist_sq3]; simp; linear_combination (0) * h3
  have e13 : 4 * k ^ 2 * (1 + a ^ 2 / 4) = (D (f 1) (f 3) : ℝ) := by rw [← d13]; exact E 1 3
  have d23 : dist (![(!₂[0, 0, 0] : Space), (!₂[1, 0, a] : Space), (!₂[1/2, √3/2, 2*a] : Space), (!₂[0, 0, 3*a/2] : Space)] 2) (![(!₂[0, 0, 0] : Space), (!₂[1, 0, a] : Space), (!₂[1/2, √3/2, 2*a] : Space), (!₂[0, 0, 3*a/2] : Space)] 3) ^ 2 = 1 + a ^ 2 / 4 := by
    rw [dist_sq3]; simp; linear_combination (1/4) * h3
  have e23 : 4 * k ^ 2 * (1 + a ^ 2 / 4) = (D (f 2) (f 3) : ℝ) := by rw [← d23]; exact E 2 3
  exact ⟨by exact_mod_cast (by nlinarith : 0 < (D (f 0) (f 1) : ℝ)),
    by exact_mod_cast (by nlinarith : (D (f 0) (f 1) : ℝ) = (D (f 1) (f 2) : ℝ)),
    by exact_mod_cast (by nlinarith : (D (f 1) (f 3) : ℝ) = (D (f 2) (f 3) : ℝ)),
    by exact_mod_cast (by nlinarith : 3 * ((D (f 0) (f 2) : ℝ) - (D (f 0) (f 1) : ℝ)) = 4 * (D (f 0) (f 3) : ℝ)),
    by exact_mod_cast (by nlinarith : 3 * ((D (f 0) (f 1) : ℝ) - (D (f 1) (f 3) : ℝ)) = (D (f 0) (f 3) : ℝ)),
    by exact_mod_cast (by nlinarith : (D (f 0) (f 3) : ℝ) ≤ 9 * (D (f 1) (f 3) : ℝ))⟩

abbrev relF3 (D : Fin 4 → Fin 4 → ℤ) (f : Fin 4 → Fin 4) : Prop :=
  0 < D (f 0) (f 1) ∧
    D (f 0) (f 3) = D (f 2) (f 3) ∧
    D (f 0) (f 1) = 4 * D (f 1) (f 3) ∧
    3 * (D (f 1) (f 2) - D (f 0) (f 1)) = D (f 0) (f 2) ∧
    12 * D (f 0) (f 3) = 9 * D (f 0) (f 1) + 2 * D (f 0) (f 2) ∧
    D (f 0) (f 2) ≤ 9 * D (f 0) (f 1)

theorem fam3_relF (a k : ℝ) (hk : 0 < k) (Q : Fin 4 → Space) (D : Fin 4 → Fin 4 → ℤ)
    (hQ : ∀ u v, 4 * dist (Q u) (Q v) ^ 2 = (D u v : ℝ)) (f : Fin 4 → Fin 4)
    (h : ∀ i j : Fin 4, k * dist (![(!₂[0, 0, 0] : Space), (!₂[1, 0, a] : Space), (!₂[0, 0, 3*a] : Space), (!₂[3/4, √3/4, 3*a/2] : Space)] i) (![(!₂[0, 0, 0] : Space), (!₂[1, 0, a] : Space), (!₂[0, 0, 3*a] : Space), (!₂[3/4, √3/4, 3*a/2] : Space)] j) = dist (Q (f i)) (Q (f j))) : relF3 D f := by
  have E : ∀ i j : Fin 4, 4 * k ^ 2 * dist (![(!₂[0, 0, 0] : Space), (!₂[1, 0, a] : Space), (!₂[0, 0, 3*a] : Space), (!₂[3/4, √3/4, 3*a/2] : Space)] i) (![(!₂[0, 0, 0] : Space), (!₂[1, 0, a] : Space), (!₂[0, 0, 3*a] : Space), (!₂[3/4, √3/4, 3*a/2] : Space)] j) ^ 2 = (D (f i) (f j) : ℝ) := fun i j => by
    rw [← hQ, ← h i j]; ring
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hk2 : 0 < k ^ 2 := by positivity
  have hka := mul_nonneg hk2.le (sq_nonneg a)
  have d01 : dist (![(!₂[0, 0, 0] : Space), (!₂[1, 0, a] : Space), (!₂[0, 0, 3*a] : Space), (!₂[3/4, √3/4, 3*a/2] : Space)] 0) (![(!₂[0, 0, 0] : Space), (!₂[1, 0, a] : Space), (!₂[0, 0, 3*a] : Space), (!₂[3/4, √3/4, 3*a/2] : Space)] 1) ^ 2 = 1 + a ^ 2 := by
    rw [dist_sq3]; simp
  have e01 : 4 * k ^ 2 * (1 + a ^ 2) = (D (f 0) (f 1) : ℝ) := by rw [← d01]; exact E 0 1
  have d02 : dist (![(!₂[0, 0, 0] : Space), (!₂[1, 0, a] : Space), (!₂[0, 0, 3*a] : Space), (!₂[3/4, √3/4, 3*a/2] : Space)] 0) (![(!₂[0, 0, 0] : Space), (!₂[1, 0, a] : Space), (!₂[0, 0, 3*a] : Space), (!₂[3/4, √3/4, 3*a/2] : Space)] 2) ^ 2 = 9 * a ^ 2 := by
    rw [dist_sq3]; simp; linear_combination (0) * h3
  have e02 : 4 * k ^ 2 * (9 * a ^ 2) = (D (f 0) (f 2) : ℝ) := by rw [← d02]; exact E 0 2
  have d03 : dist (![(!₂[0, 0, 0] : Space), (!₂[1, 0, a] : Space), (!₂[0, 0, 3*a] : Space), (!₂[3/4, √3/4, 3*a/2] : Space)] 0) (![(!₂[0, 0, 0] : Space), (!₂[1, 0, a] : Space), (!₂[0, 0, 3*a] : Space), (!₂[3/4, √3/4, 3*a/2] : Space)] 3) ^ 2 = 3 / 4 + 9 * a ^ 2 / 4 := by
    rw [dist_sq3]; simp; linear_combination (1/16) * h3
  have e03 : 4 * k ^ 2 * (3 / 4 + 9 * a ^ 2 / 4) = (D (f 0) (f 3) : ℝ) := by rw [← d03]; exact E 0 3
  have d12 : dist (![(!₂[0, 0, 0] : Space), (!₂[1, 0, a] : Space), (!₂[0, 0, 3*a] : Space), (!₂[3/4, √3/4, 3*a/2] : Space)] 1) (![(!₂[0, 0, 0] : Space), (!₂[1, 0, a] : Space), (!₂[0, 0, 3*a] : Space), (!₂[3/4, √3/4, 3*a/2] : Space)] 2) ^ 2 = 1 + 4 * a ^ 2 := by
    rw [dist_sq3]; simp; linear_combination (0) * h3
  have e12 : 4 * k ^ 2 * (1 + 4 * a ^ 2) = (D (f 1) (f 2) : ℝ) := by rw [← d12]; exact E 1 2
  have d13 : dist (![(!₂[0, 0, 0] : Space), (!₂[1, 0, a] : Space), (!₂[0, 0, 3*a] : Space), (!₂[3/4, √3/4, 3*a/2] : Space)] 1) (![(!₂[0, 0, 0] : Space), (!₂[1, 0, a] : Space), (!₂[0, 0, 3*a] : Space), (!₂[3/4, √3/4, 3*a/2] : Space)] 3) ^ 2 = 1 / 4 + a ^ 2 / 4 := by
    rw [dist_sq3]; simp; linear_combination (1/16) * h3
  have e13 : 4 * k ^ 2 * (1 / 4 + a ^ 2 / 4) = (D (f 1) (f 3) : ℝ) := by rw [← d13]; exact E 1 3
  have d23 : dist (![(!₂[0, 0, 0] : Space), (!₂[1, 0, a] : Space), (!₂[0, 0, 3*a] : Space), (!₂[3/4, √3/4, 3*a/2] : Space)] 2) (![(!₂[0, 0, 0] : Space), (!₂[1, 0, a] : Space), (!₂[0, 0, 3*a] : Space), (!₂[3/4, √3/4, 3*a/2] : Space)] 3) ^ 2 = 3 / 4 + 9 * a ^ 2 / 4 := by
    rw [dist_sq3]; simp; linear_combination (1/16) * h3
  have e23 : 4 * k ^ 2 * (3 / 4 + 9 * a ^ 2 / 4) = (D (f 2) (f 3) : ℝ) := by rw [← d23]; exact E 2 3
  exact ⟨by exact_mod_cast (by nlinarith : 0 < (D (f 0) (f 1) : ℝ)),
    by exact_mod_cast (by nlinarith : (D (f 0) (f 3) : ℝ) = (D (f 2) (f 3) : ℝ)),
    by exact_mod_cast (by nlinarith : (D (f 0) (f 1) : ℝ) = 4 * (D (f 1) (f 3) : ℝ)),
    by exact_mod_cast (by nlinarith : 3 * ((D (f 1) (f 2) : ℝ) - (D (f 0) (f 1) : ℝ)) = (D (f 0) (f 2) : ℝ)),
    by exact_mod_cast (by nlinarith : 12 * (D (f 0) (f 3) : ℝ) = 9 * (D (f 0) (f 1) : ℝ) + 2 * (D (f 0) (f 2) : ℝ)),
    by exact_mod_cast (by nlinarith : (D (f 0) (f 2) : ℝ) ≤ 9 * (D (f 0) (f 1) : ℝ))⟩

def sqc_s2d : Fin 4 → Fin 4 → ℤ := fun i j => ![![0, 4, 12, 12], ![4, 0, 8, 8], ![12, 8, 0, 16], ![12, 8, 16, 0]] i j

theorem sqc_s2d_eq (u v : Fin 4) : 4 * dist (![(!₂[0, 0, 0] : Space), (!₂[0, 0, 1] : Space), (!₂[1, 1, 1] : Space), (!₂[1, -1, 1] : Space)] u) (![(!₂[0, 0, 0] : Space), (!₂[0, 0, 1] : Space), (!₂[1, 1, 1] : Space), (!₂[1, -1, 1] : Space)] v) ^ 2 = (sqc_s2d u v : ℝ) := by
  rw [dist_sq3]; fin_cases u <;> fin_cases v <;> simp [sqc_s2d] <;> norm_num

theorem vol_s2d : volume sommerville2 ≠ 0 := by rw [vol_sommerville2]; norm_num

theorem dec_s2_fam1 : ∀ f : Fin 4 → Fin 4, ¬ relF1 sqc_s2d f := by decide +kernel

theorem s2_fam1_ncongr (a k : ℝ) (hk : 0 < k) : ¬ CongruentSets (scaleSet k (goldbergTetra1 a)) sommerville2 := by
  rintro ⟨g, hg⟩
  have hg' : g '' convexHull ℝ {k • (!₂[0, 0, 0] : Space), k • (!₂[1, 0, a] : Space), k • (!₂[1/2, √3/2, 2*a] : Space), k • (!₂[0, 0, 3*a] : Space)} = sommerville2 := by
    rw [← scaleSet_hull]; exact hg
  obtain ⟨f, hf⟩ := index_of_congr g (fun i => k • ![(!₂[0, 0, 0] : Space), (!₂[1, 0, a] : Space), (!₂[1/2, √3/2, 2*a] : Space), (!₂[0, 0, 3*a] : Space)] i) ![(!₂[0, 0, 0] : Space), (!₂[0, 0, 1] : Space), (!₂[1, 1, 1] : Space), (!₂[1, -1, 1] : Space)] hg' vol_s2d
  refine dec_s2_fam1 f (fam1_relF a k hk _ _ sqc_s2d_eq f fun i j => ?_)
  rw [← hf i, ← hf j, g.dist_map, dist_smul₀, Real.norm_of_nonneg hk.le]

theorem dec_s2_fam2 : ∀ f : Fin 4 → Fin 4, ¬ relF2 sqc_s2d f := by decide +kernel

theorem s2_fam2_ncongr (a k : ℝ) (hk : 0 < k) : ¬ CongruentSets (scaleSet k (goldbergTetra2 a)) sommerville2 := by
  rintro ⟨g, hg⟩
  have hg' : g '' convexHull ℝ {k • (!₂[0, 0, 0] : Space), k • (!₂[1, 0, a] : Space), k • (!₂[1/2, √3/2, 2*a] : Space), k • (!₂[0, 0, 3*a/2] : Space)} = sommerville2 := by
    rw [← scaleSet_hull]; exact hg
  obtain ⟨f, hf⟩ := index_of_congr g (fun i => k • ![(!₂[0, 0, 0] : Space), (!₂[1, 0, a] : Space), (!₂[1/2, √3/2, 2*a] : Space), (!₂[0, 0, 3*a/2] : Space)] i) ![(!₂[0, 0, 0] : Space), (!₂[0, 0, 1] : Space), (!₂[1, 1, 1] : Space), (!₂[1, -1, 1] : Space)] hg' vol_s2d
  refine dec_s2_fam2 f (fam2_relF a k hk _ _ sqc_s2d_eq f fun i j => ?_)
  rw [← hf i, ← hf j, g.dist_map, dist_smul₀, Real.norm_of_nonneg hk.le]

theorem dec_s2_fam3 : ∀ f : Fin 4 → Fin 4, ¬ relF3 sqc_s2d f := by decide +kernel

theorem s2_fam3_ncongr (a k : ℝ) (hk : 0 < k) : ¬ CongruentSets (scaleSet k (goldbergTetra3 a)) sommerville2 := by
  rintro ⟨g, hg⟩
  have hg' : g '' convexHull ℝ {k • (!₂[0, 0, 0] : Space), k • (!₂[1, 0, a] : Space), k • (!₂[0, 0, 3*a] : Space), k • (!₂[3/4, √3/4, 3*a/2] : Space)} = sommerville2 := by
    rw [← scaleSet_hull]; exact hg
  obtain ⟨f, hf⟩ := index_of_congr g (fun i => k • ![(!₂[0, 0, 0] : Space), (!₂[1, 0, a] : Space), (!₂[0, 0, 3*a] : Space), (!₂[3/4, √3/4, 3*a/2] : Space)] i) ![(!₂[0, 0, 0] : Space), (!₂[0, 0, 1] : Space), (!₂[1, 1, 1] : Space), (!₂[1, -1, 1] : Space)] hg' vol_s2d
  refine dec_s2_fam3 f (fam3_relF a k hk _ _ sqc_s2d_eq f fun i j => ?_)
  rw [← hf i, ← hf j, g.dist_map, dist_smul₀, Real.norm_of_nonneg hk.le]

def sqc_s4d : Fin 4 → Fin 4 → ℤ := fun i j => ![![0, 5, 5, 5], ![5, 0, 12, 12], ![5, 12, 0, 16], ![5, 12, 16, 0]] i j

theorem sqc_s4d_eq (u v : Fin 4) : 4 * dist (![(!₂[1/2, 0, 1] : Space), (!₂[0, 0, 0] : Space), (!₂[1, 1, 1] : Space), (!₂[1, -1, 1] : Space)] u) (![(!₂[1/2, 0, 1] : Space), (!₂[0, 0, 0] : Space), (!₂[1, 1, 1] : Space), (!₂[1, -1, 1] : Space)] v) ^ 2 = (sqc_s4d u v : ℝ) := by
  rw [dist_sq3]; fin_cases u <;> fin_cases v <;> simp [sqc_s4d] <;> norm_num

theorem vol_s4d : volume sommerville4 ≠ 0 := by rw [vol_sommerville4]; norm_num

theorem dec_s4_fam1 : ∀ f : Fin 4 → Fin 4, ¬ relF1 sqc_s4d f := by decide +kernel

theorem s4_fam1_ncongr (a k : ℝ) (hk : 0 < k) : ¬ CongruentSets (scaleSet k (goldbergTetra1 a)) sommerville4 := by
  rintro ⟨g, hg⟩
  have hg' : g '' convexHull ℝ {k • (!₂[0, 0, 0] : Space), k • (!₂[1, 0, a] : Space), k • (!₂[1/2, √3/2, 2*a] : Space), k • (!₂[0, 0, 3*a] : Space)} = sommerville4 := by
    rw [← scaleSet_hull]; exact hg
  obtain ⟨f, hf⟩ := index_of_congr g (fun i => k • ![(!₂[0, 0, 0] : Space), (!₂[1, 0, a] : Space), (!₂[1/2, √3/2, 2*a] : Space), (!₂[0, 0, 3*a] : Space)] i) ![(!₂[1/2, 0, 1] : Space), (!₂[0, 0, 0] : Space), (!₂[1, 1, 1] : Space), (!₂[1, -1, 1] : Space)] hg' vol_s4d
  refine dec_s4_fam1 f (fam1_relF a k hk _ _ sqc_s4d_eq f fun i j => ?_)
  rw [← hf i, ← hf j, g.dist_map, dist_smul₀, Real.norm_of_nonneg hk.le]

theorem dec_s4_fam2 : ∀ f : Fin 4 → Fin 4, ¬ relF2 sqc_s4d f := by decide +kernel

theorem s4_fam2_ncongr (a k : ℝ) (hk : 0 < k) : ¬ CongruentSets (scaleSet k (goldbergTetra2 a)) sommerville4 := by
  rintro ⟨g, hg⟩
  have hg' : g '' convexHull ℝ {k • (!₂[0, 0, 0] : Space), k • (!₂[1, 0, a] : Space), k • (!₂[1/2, √3/2, 2*a] : Space), k • (!₂[0, 0, 3*a/2] : Space)} = sommerville4 := by
    rw [← scaleSet_hull]; exact hg
  obtain ⟨f, hf⟩ := index_of_congr g (fun i => k • ![(!₂[0, 0, 0] : Space), (!₂[1, 0, a] : Space), (!₂[1/2, √3/2, 2*a] : Space), (!₂[0, 0, 3*a/2] : Space)] i) ![(!₂[1/2, 0, 1] : Space), (!₂[0, 0, 0] : Space), (!₂[1, 1, 1] : Space), (!₂[1, -1, 1] : Space)] hg' vol_s4d
  refine dec_s4_fam2 f (fam2_relF a k hk _ _ sqc_s4d_eq f fun i j => ?_)
  rw [← hf i, ← hf j, g.dist_map, dist_smul₀, Real.norm_of_nonneg hk.le]

theorem dec_s4_fam3 : ∀ f : Fin 4 → Fin 4, ¬ relF3 sqc_s4d f := by decide +kernel

theorem s4_fam3_ncongr (a k : ℝ) (hk : 0 < k) : ¬ CongruentSets (scaleSet k (goldbergTetra3 a)) sommerville4 := by
  rintro ⟨g, hg⟩
  have hg' : g '' convexHull ℝ {k • (!₂[0, 0, 0] : Space), k • (!₂[1, 0, a] : Space), k • (!₂[0, 0, 3*a] : Space), k • (!₂[3/4, √3/4, 3*a/2] : Space)} = sommerville4 := by
    rw [← scaleSet_hull]; exact hg
  obtain ⟨f, hf⟩ := index_of_congr g (fun i => k • ![(!₂[0, 0, 0] : Space), (!₂[1, 0, a] : Space), (!₂[0, 0, 3*a] : Space), (!₂[3/4, √3/4, 3*a/2] : Space)] i) ![(!₂[1/2, 0, 1] : Space), (!₂[0, 0, 0] : Space), (!₂[1, 1, 1] : Space), (!₂[1, -1, 1] : Space)] hg' vol_s4d
  refine dec_s4_fam3 f (fam3_relF a k hk _ _ sqc_s4d_eq f fun i j => ?_)
  rw [← hf i, ← hf j, g.dist_map, dist_smul₀, Real.norm_of_nonneg hk.le]

theorem edgeDet_ABCD (a : ℝ) : edgeDet (!₂[0, 0, 0] : Space) (!₂[1, 0, a] : Space) (!₂[1/2, √3/2, 2*a] : Space) (!₂[0, 0, 3*a] : Space) = 3 * √3 * a / 2 := by
  simp [edgeDet]; ring

theorem edgeDet_BCDE (a : ℝ) : edgeDet (!₂[1, 0, a] : Space) (!₂[1/2, √3/2, 2*a] : Space) (!₂[0, 0, 3*a] : Space) (!₂[1, 0, 4*a] : Space) = 3 * √3 * a / 2 := by
  simp [edgeDet]; ring

theorem edgeDet_DCBA (a : ℝ) : edgeDet (!₂[0, 0, 3*a] : Space) (!₂[1/2, √3/2, 2*a] : Space) (!₂[1, 0, a] : Space) (!₂[0, 0, 0] : Space) = 3 * √3 * a / 2 := by
  simp [edgeDet]; ring

theorem screw_exists (a : ℝ) (ha : 0 < a) :
    ∃ g : Space ≃ᵃⁱ[ℝ] Space, isoDet g = 1 ∧ g (!₂[0, 0, 0] : Space) = (!₂[1, 0, a] : Space) ∧ g (!₂[1, 0, a] : Space) = (!₂[1/2, √3/2, 2*a] : Space) ∧
      g (!₂[1/2, √3/2, 2*a] : Space) = (!₂[0, 0, 3*a] : Space) ∧ g (!₂[0, 0, 3*a] : Space) = (!₂[1, 0, 4*a] : Space) ∧ g (!₂[1, 0, 4*a] : Space) = (!₂[1/2, √3/2, 5*a] : Space) ∧
      ∀ z : ℝ, g (!₂[1/2, √3/6, z] : Space) = (!₂[1/2, √3/6, z + a] : Space) := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hd : edgeDet (!₂[0, 0, 0] : Space) (!₂[1, 0, a] : Space) (!₂[1/2, √3/2, 2*a] : Space) (!₂[0, 0, 3*a] : Space) ≠ 0 := by rw [edgeDet_ABCD]; positivity
  obtain ⟨g, h0, h1, h2, h4, -⟩ := congr_of_lengths (!₂[0, 0, 0] : Space) (!₂[1, 0, a] : Space) (!₂[1/2, √3/2, 2*a] : Space) (!₂[0, 0, 3*a] : Space) (!₂[1, 0, a] : Space) (!₂[1/2, √3/2, 2*a] : Space) (!₂[0, 0, 3*a] : Space) (!₂[1, 0, 4*a] : Space)
    (dist_of_sq (by first | rfl | (simp only [dist_sq3]; simp; done) | (simp only [dist_sq3]; simp; linear_combination (-1/4) * h3)))
    (dist_of_sq (by first | rfl | (simp only [dist_sq3]; simp; done) | (simp only [dist_sq3]; simp; linear_combination (1/4) * h3)))
    (dist_of_sq (by first | rfl | (simp only [dist_sq3]; simp; done) | (simp only [dist_sq3]; simp; linear_combination (0) * h3)))
    (dist_of_sq (by first | rfl | (simp only [dist_sq3]; simp; done) | (simp only [dist_sq3]; simp; linear_combination (0) * h3)))
    (dist_of_sq (by first | rfl | (simp only [dist_sq3]; simp; done) | (simp only [dist_sq3]; simp; linear_combination (-1/4) * h3)))
    (dist_of_sq (by first | rfl | (simp only [dist_sq3]; simp; done) | (simp only [dist_sq3]; simp; linear_combination (1/4) * h3)))
  refine ⟨g, ?_, h0, h1, h2, h4, ?_, fun z => ?_⟩
  · rw [isoDet_of_corners g _ _ _ _ hd, h0, h1, h2, h4, edgeDet_BCDE, edgeDet_ABCD]; exact div_self (by positivity)
  · rw [iso_affine3 g (!₂[0, 0, 0] : Space) (!₂[1, 0, a] : Space) (!₂[1/2, √3/2, 2*a] : Space) (!₂[0, 0, 3*a] : Space) (!₂[1, 0, 4*a] : Space) 1 0 1
      (by ext i; fin_cases i <;> simp <;> ring), h0, h1, h2, h4]
    ext i; fin_cases i <;> simp <;> ring
  · rw [iso_affine3 g (!₂[0, 0, 0] : Space) (!₂[1, 0, a] : Space) (!₂[1/2, √3/2, 2*a] : Space) (!₂[0, 0, 3*a] : Space) (!₂[1/2, √3/6, z] : Space) (1/3) (1/3) ((z - a) / (3 * a))
      (by ext i; fin_cases i <;> simp <;> field_simp <;> ring), h0, h1, h2, h4]
    ext i; fin_cases i <;> simp <;> field_simp <;> ring

theorem halfturn_exists (a : ℝ) (ha : 0 < a) :
    ∃ g : Space ≃ᵃⁱ[ℝ] Space, isoDet g = 1 ∧ g (!₂[0, 0, 0] : Space) = (!₂[0, 0, 3*a] : Space) ∧ g (!₂[1, 0, a] : Space) = (!₂[1/2, √3/2, 2*a] : Space) ∧
      g (!₂[1/2, √3/2, 2*a] : Space) = (!₂[1, 0, a] : Space) ∧ g (!₂[0, 0, 3*a] : Space) = (!₂[0, 0, 0] : Space) ∧ g (!₂[0, 0, 3*a/2] : Space) = (!₂[0, 0, 3*a/2] : Space) ∧
      g (!₂[3/4, √3/4, 3*a/2] : Space) = (!₂[3/4, √3/4, 3*a/2] : Space) := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hd : edgeDet (!₂[0, 0, 0] : Space) (!₂[1, 0, a] : Space) (!₂[1/2, √3/2, 2*a] : Space) (!₂[0, 0, 3*a] : Space) ≠ 0 := by rw [edgeDet_ABCD]; positivity
  obtain ⟨g, h0, h1, h2, h4, -⟩ := congr_of_lengths (!₂[0, 0, 0] : Space) (!₂[1, 0, a] : Space) (!₂[1/2, √3/2, 2*a] : Space) (!₂[0, 0, 3*a] : Space) (!₂[0, 0, 3*a] : Space) (!₂[1/2, √3/2, 2*a] : Space) (!₂[1, 0, a] : Space) (!₂[0, 0, 0] : Space)
    (dist_of_sq (by first | rfl | (simp only [dist_sq3]; simp; done) | (simp only [dist_sq3]; simp; linear_combination (-1/4) * h3)))
    (dist_of_sq (by first | rfl | (simp only [dist_sq3]; simp; done) | (simp only [dist_sq3]; simp; linear_combination (1/4) * h3)))
    (dist_of_sq (by first | rfl | (simp only [dist_sq3]; simp; done) | (simp only [dist_sq3]; simp; linear_combination (0) * h3)))
    (dist_of_sq (by first | rfl | (simp only [dist_sq3]; simp; done) | (simp only [dist_sq3]; simp; linear_combination (0) * h3)))
    (dist_of_sq (by first | rfl | (simp only [dist_sq3]; simp; done) | (simp only [dist_sq3]; simp; linear_combination (-1/4) * h3)))
    (dist_of_sq (by first | rfl | (simp only [dist_sq3]; simp; done) | (simp only [dist_sq3]; simp; linear_combination (1/4) * h3)))
  refine ⟨g, ?_, h0, h1, h2, h4, ?_, ?_⟩
  · rw [isoDet_of_corners g _ _ _ _ hd, h0, h1, h2, h4, edgeDet_DCBA, edgeDet_ABCD]; exact div_self (by positivity)
  · rw [iso_affine3 g (!₂[0, 0, 0] : Space) (!₂[1, 0, a] : Space) (!₂[1/2, √3/2, 2*a] : Space) (!₂[0, 0, 3*a] : Space) (!₂[0, 0, 3*a/2] : Space) 0 0 (1/2)
      (by ext i; fin_cases i <;> simp <;> ring), h0, h1, h2, h4]
    ext i; fin_cases i <;> simp <;> ring
  · rw [iso_affine3 g (!₂[0, 0, 0] : Space) (!₂[1, 0, a] : Space) (!₂[1/2, √3/2, 2*a] : Space) (!₂[0, 0, 3*a] : Space) (!₂[3/4, √3/4, 3*a/2] : Space) (1/2) (1/2) 0
      (by ext i; fin_cases i <;> simp <;> ring), h0, h1, h2, h4]
    ext i; fin_cases i <;> simp <;> ring

theorem hill_congr1 (a r : ℝ) (ha : 0 < a) (hr : 0 < r) (hrel : 4 * r ^ 2 * a ^ 2 = 3 - r ^ 2) (A B C D : Space)
    (hAB : dist A B = √(r ^ 2 + 1)) (hAC : dist A C = √(9 - 3 * r ^ 2)) (hAD : dist A D = 2) (hBC : dist B C = 2) (hBD : dist B D = √(r ^ 2 + 1)) (hCD : dist C D = √(r ^ 2 + 1)) :
    CongruentSets (scaleSet (2 * r / √3) (goldbergTetra1 a)) (convexHull ℝ {A, B, C, D}) := by
  obtain ⟨g, -, -, -, -, hg⟩ := similar_of_lengths (2 * r / √3) (by positivity) _ _ _ _ _ _ _ _ _ _
    (hill_t1 a r ha hr hrel) A B C D hAB hAC hAD hBC hBD hCD
  have e : goldbergTetra1 a = convexHull ℝ {(!₂[0, 0, 0] : Space), (!₂[1, 0, a] : Space), (!₂[0, 0, 3*a] : Space), (!₂[1/2, √3/2, 2*a] : Space)} := by
    unfold goldbergTetra1; congr 1; ext y; simp only [mem_insert_iff, mem_singleton_iff]; tauto
  exact ⟨g, by rw [e]; exact hg⟩

theorem hill_congr2 (a r : ℝ) (ha : 0 < a) (hr : 0 < r) (hrel : 4 * r ^ 2 * a ^ 2 = 3 - r ^ 2) (A B C D : Space)
    (hAB : dist A B = √(r ^ 2 + 1)) (hAC : dist A C = √(5 * r ^ 2 + 1) / 2) (hAD : dist A D = √(r ^ 2 + 1)) (hBC : dist B C = √(5 * r ^ 2 + 1) / 2) (hBD : dist B D = 2) (hCD : dist C D = √(9 - 3 * r ^ 2) / 2) :
    CongruentSets (scaleSet (2 * r / √3) (goldbergTetra2 a)) (convexHull ℝ {A, B, C, D}) := by
  obtain ⟨g, -, -, -, -, hg⟩ := similar_of_lengths (2 * r / √3) (by positivity) _ _ _ _ _ _ _ _ _ _
    (hill_t2 a r ha hr hrel) A B C D hAB hAC hAD hBC hBD hCD
  have e : goldbergTetra2 a = convexHull ℝ {(!₂[1, 0, a] : Space), (!₂[1/2, √3/2, 2*a] : Space), (!₂[0, 0, 3*a/2] : Space), (!₂[0, 0, 0] : Space)} := by
    unfold goldbergTetra2; congr 1; ext y; simp only [mem_insert_iff, mem_singleton_iff]; tauto
  exact ⟨g, by rw [e]; exact hg⟩

theorem hill_congr3 (a r : ℝ) (ha : 0 < a) (hr : 0 < r) (hrel : 4 * r ^ 2 * a ^ 2 = 3 - r ^ 2) (A B C D : Space)
    (hAB : dist A B = √(9 - 3 * r ^ 2)) (hAC : dist A C = √(r ^ 2 + 9) / 2) (hAD : dist A D = √(r ^ 2 + 1)) (hBC : dist B C = √(r ^ 2 + 9) / 2) (hBD : dist B D = 2) (hCD : dist C D = √(r ^ 2 + 1) / 2) :
    CongruentSets (scaleSet (2 * r / √3) (goldbergTetra3 a)) (convexHull ℝ {A, B, C, D}) := by
  obtain ⟨g, -, -, -, -, hg⟩ := similar_of_lengths (2 * r / √3) (by positivity) _ _ _ _ _ _ _ _ _ _
    (hill_t3 a r ha hr hrel) A B C D hAB hAC hAD hBC hBD hCD
  have e : goldbergTetra3 a = convexHull ℝ {(!₂[0, 0, 0] : Space), (!₂[0, 0, 3*a] : Space), (!₂[3/4, √3/4, 3*a/2] : Space), (!₂[1, 0, a] : Space)} := by
    unfold goldbergTetra3; congr 1; ext y; simp only [mem_insert_iff, mem_singleton_iff]; tauto
  exact ⟨g, by rw [e]; exact hg⟩

theorem member_g1_s1_congr : CongruentSets (scaleSet (2 * √6 / 3) (goldbergTetra1 (√2/4))) sommerville1 := by
  have T := tab_sommerville1
  unfold TetraRow at T
  obtain ⟨t1, t2, t3, t4, t5, t6, -⟩ := T
  obtain ⟨g, -, -, -, -, hg⟩ := similar_of_lengths (2 * √6 / 3) (by positivity) _ _ _ _ _ _ _ _ _ _
    member_g1_s1 _ _ _ _ t1 t2 t3 t4 t5 t6
  have e : goldbergTetra1 (√2/4) = convexHull ℝ {(!₂[0, 0, 0] : Space), (!₂[1, 0, √2/4] : Space), (!₂[0, 0, 3*√2/4] : Space), (!₂[1/2, √3/2, √2/2] : Space)} := by
    unfold goldbergTetra1
    rw [show (2:ℝ) * (√2/4) = √2/2 from by ring, show (3:ℝ) * (√2/4) = 3*√2/4 from by ring]
    congr 1; ext y; simp only [mem_insert_iff, mem_singleton_iff]; tauto
  refine ⟨g, ?_⟩
  rw [e, hg]; unfold sommerville1; refine congrArg (convexHull ℝ) ?_; ext y; simp only [mem_insert_iff, mem_singleton_iff]; tauto

theorem member_g2_s3_congr : CongruentSets (scaleSet (2 * √6 / 3) (goldbergTetra2 (√2/2))) sommerville3 := by
  have T := tab_sommerville3
  unfold TetraRow at T
  obtain ⟨t1, t2, t3, t4, t5, t6, -⟩ := T
  obtain ⟨g, -, -, -, -, hg⟩ := similar_of_lengths (2 * √6 / 3) (by positivity) _ _ _ _ _ _ _ _ _ _
    member_g2_s3 _ _ _ _ t1 t2 t3 t4 t5 t6
  have e : goldbergTetra2 (√2/2) = convexHull ℝ {(!₂[0, 0, 0] : Space), (!₂[0, 0, 3*√2/4] : Space), (!₂[1/2, √3/2, √2] : Space), (!₂[1, 0, √2/2] : Space)} := by
    unfold goldbergTetra2
    rw [show (2:ℝ) * (√2/2) = √2 from by ring, show (3:ℝ) * (√2/2) / 2 = 3*√2/4 from by ring]
    congr 1; ext y; simp only [mem_insert_iff, mem_singleton_iff]; tauto
  refine ⟨g, ?_⟩
  rw [e, hg]; unfold sommerville3; refine congrArg (convexHull ℝ) ?_; ext y; simp only [mem_insert_iff, mem_singleton_iff]; tauto

theorem member_g2_t2_congr : CongruentSets (scaleSet (2 * √6 / 3) (goldbergTetra2 (√2/4))) baumgartnerT2 := by
  have T := tab_baumgartnerT2
  unfold TetraRow at T
  obtain ⟨t1, t2, t3, t4, t5, t6, -⟩ := T
  obtain ⟨g, -, -, -, -, hg⟩ := similar_of_lengths (2 * √6 / 3) (by positivity) _ _ _ _ _ _ _ _ _ _
    member_g2_t2 _ _ _ _ t1 t2 t3 t4 t5 t6
  have e : goldbergTetra2 (√2/4) = convexHull ℝ {(!₂[1, 0, √2/4] : Space), (!₂[1/2, √3/2, √2/2] : Space), (!₂[0, 0, 0] : Space), (!₂[0, 0, 3*√2/8] : Space)} := by
    unfold goldbergTetra2
    rw [show (2:ℝ) * (√2/4) = √2/2 from by ring, show (3:ℝ) * (√2/4) / 2 = 3*√2/8 from by ring]
    congr 1; ext y; simp only [mem_insert_iff, mem_singleton_iff]; tauto
  refine ⟨g, ?_⟩
  rw [e, hg]; unfold baumgartnerT2; refine congrArg (convexHull ℝ) ?_; ext y; simp only [mem_insert_iff, mem_singleton_iff]; tauto

theorem member_g3_t2_congr : CongruentSets (scaleSet (2 * √6 / 3) (goldbergTetra3 (√2/4))) baumgartnerT2 := by
  have T := tab_baumgartnerT2
  unfold TetraRow at T
  obtain ⟨t1, t2, t3, t4, t5, t6, -⟩ := T
  obtain ⟨g, -, -, -, -, hg⟩ := similar_of_lengths (2 * √6 / 3) (by positivity) _ _ _ _ _ _ _ _ _ _
    member_g3_t2 _ _ _ _ t1 t2 t3 t4 t5 t6
  have e : goldbergTetra3 (√2/4) = convexHull ℝ {(!₂[0, 0, 0] : Space), (!₂[0, 0, 3*√2/4] : Space), (!₂[1, 0, √2/4] : Space), (!₂[3/4, √3/4, 3*√2/8] : Space)} := by
    unfold goldbergTetra3
    rw [show (3:ℝ) * (√2/4) / 2 = 3*√2/8 from by ring, show (3:ℝ) * (√2/4) = 3*√2/4 from by ring]
    congr 1; ext y; simp only [mem_insert_iff, mem_singleton_iff]; tauto
  refine ⟨g, ?_⟩
  rw [e, hg]; unfold baumgartnerT2; refine congrArg (convexHull ℝ) ?_; ext y; simp only [mem_insert_iff, mem_singleton_iff]; tauto

theorem hill_params :
    (∀ r : ℝ, 0 < r → r ^ 2 < 3 → ∃ a : ℝ, 0 < a ∧ 4 * r ^ 2 * a ^ 2 = 3 - r ^ 2) ∧
      ∀ a : ℝ, 0 < a → ∃ r : ℝ, 0 < r ∧ r ^ 2 < 3 ∧ 4 * r ^ 2 * a ^ 2 = 3 - r ^ 2 := by
  refine ⟨fun r hr h3 => ⟨√(3 - r ^ 2) / (2 * r), by have : 0 < 3 - r ^ 2 := by linarith
                                                     positivity, ?_⟩, fun a ha => ?_⟩
  · rw [div_pow, Real.sq_sqrt (by linarith)]; field_simp; ring
  · have hp : (0 : ℝ) < 3 / (1 + 4 * a ^ 2) := by positivity
    have hs : √(3 / (1 + 4 * a ^ 2)) ^ 2 = 3 / (1 + 4 * a ^ 2) := Real.sq_sqrt hp.le
    refine ⟨√(3 / (1 + 4 * a ^ 2)), Real.sqrt_pos.2 hp, ?_, ?_⟩
    · rw [hs, div_lt_iff₀ (by positivity)]; nlinarith [sq_pos_of_pos ha]
    · rw [hs]; field_simp; ring

end GoldbergRevisited
