module

public import GoldbergRevisited.TetraParts

@[expose] public section

/-!
# No. 2 and No. 4 are in no family; `T₂` has no symmetry

The six squared lengths of a member of a family, times `k²`, are linear in `k²` and `k²a²`, so they satisfy four
linear relations (and one inequality) that do not depend on `a` and `k` (`rel1`, `rel2`, `rel3`). If the corners of a
member, in some order, had the six lengths of No. 2 or of No. 4, the integers `4 · length²` of that tetrahedron
would satisfy the relations in that order; a kernel evaluation over the 24 orders (`decide`) shows that none does.
In the same way the only order of the corners of `T₂` that keeps its six lengths is the identity.
-/

namespace GoldbergRevisited

open Real

theorem dist_sq3 (p q : Space) : dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 + (p 2 - q 2) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _), Fin.sum_univ_three]
  simp only [Real.dist_eq, sq_abs]


/-- the relations of the squared lengths of the family 1, for the table `D` in the order `τ` -/
abbrev rel1 (D : Fin 4 → Fin 4 → ℤ) (τ : Equiv.Perm (Fin 4)) : Prop :=
  D (τ 0) (τ 1) = D (τ 1) (τ 2) ∧
    D (τ 1) (τ 2) = D (τ 2) (τ 3) ∧
    D (τ 0) (τ 2) = D (τ 1) (τ 3) ∧
    3 * (D (τ 0) (τ 2) - D (τ 0) (τ 1)) = D (τ 0) (τ 3) ∧
    D (τ 0) (τ 3) ≤ 9 * D (τ 0) (τ 1)

/-- the relations of the squared lengths of the family 2, for the table `D` in the order `τ` -/
abbrev rel2 (D : Fin 4 → Fin 4 → ℤ) (τ : Equiv.Perm (Fin 4)) : Prop :=
  D (τ 0) (τ 1) = D (τ 1) (τ 2) ∧
    D (τ 1) (τ 3) = D (τ 2) (τ 3) ∧
    3 * (D (τ 0) (τ 2) - D (τ 0) (τ 1)) = 4 * D (τ 0) (τ 3) ∧
    3 * (D (τ 0) (τ 1) - D (τ 1) (τ 3)) = D (τ 0) (τ 3) ∧
    D (τ 0) (τ 3) ≤ 9 * D (τ 1) (τ 3)

/-- the relations of the squared lengths of the family 3, for the table `D` in the order `τ` -/
abbrev rel3 (D : Fin 4 → Fin 4 → ℤ) (τ : Equiv.Perm (Fin 4)) : Prop :=
  D (τ 0) (τ 3) = D (τ 2) (τ 3) ∧
    D (τ 0) (τ 1) = 4 * D (τ 1) (τ 3) ∧
    3 * (D (τ 1) (τ 2) - D (τ 0) (τ 1)) = D (τ 0) (τ 2) ∧
    12 * D (τ 0) (τ 3) = 9 * D (τ 0) (τ 1) + 2 * D (τ 0) (τ 2) ∧
    D (τ 0) (τ 2) ≤ 9 * D (τ 0) (τ 1)

/-- `4 · length²` of the corners of the tetrahedron (s2) -/
def sq_s2 : Fin 4 → Fin 4 → ℤ := fun i j => ![![0, 12, 8, 16], ![12, 0, 4, 12], ![8, 4, 0, 8], ![16, 12, 8, 0]] i j

theorem sq_s2_eq (u v : Fin 4) : 4 * dist (![(!₂[1, 1, 1] : Space), (!₂[0, 0, 0] : Space), (!₂[0, 0, 1] : Space), (!₂[1, -1, 1] : Space)] u) (![(!₂[1, 1, 1] : Space), (!₂[0, 0, 0] : Space), (!₂[0, 0, 1] : Space), (!₂[1, -1, 1] : Space)] v) ^ 2 = (sq_s2 u v : ℝ) := by
  rw [dist_sq3]; fin_cases u <;> fin_cases v <;> simp [sq_s2] <;> norm_num

/-- `4 · length²` of the corners of the tetrahedron (s4) -/
def sq_s4 : Fin 4 → Fin 4 → ℤ := fun i j => ![![0, 12, 12, 5], ![12, 0, 16, 5], ![12, 16, 0, 5], ![5, 5, 5, 0]] i j

theorem sq_s4_eq (u v : Fin 4) : 4 * dist (![(!₂[0, 0, 0] : Space), (!₂[1, 1, 1] : Space), (!₂[1, -1, 1] : Space), (!₂[1/2, 0, 1] : Space)] u) (![(!₂[0, 0, 0] : Space), (!₂[1, 1, 1] : Space), (!₂[1, -1, 1] : Space), (!₂[1/2, 0, 1] : Space)] v) ^ 2 = (sq_s4 u v : ℝ) := by
  rw [dist_sq3]; fin_cases u <;> fin_cases v <;> simp [sq_s4] <;> norm_num

/-- `4 · length²` of the corners of the tetrahedron (t2) -/
def sq_t2 : Fin 4 → Fin 4 → ℤ := fun i j => ![![0, 12, 12, 11], ![12, 0, 16, 11], ![12, 16, 0, 3], ![11, 11, 3, 0]] i j

theorem sq_t2_eq (u v : Fin 4) : 4 * dist (![(!₂[1, 1, 1] : Space), (!₂[0, 0, 0] : Space), (!₂[0, 0, 2] : Space), (!₂[1/2, -1/2, 3/2] : Space)] u) (![(!₂[1, 1, 1] : Space), (!₂[0, 0, 0] : Space), (!₂[0, 0, 2] : Space), (!₂[1/2, -1/2, 3/2] : Space)] v) ^ 2 = (sq_t2 u v : ℝ) := by
  rw [dist_sq3]; fin_cases u <;> fin_cases v <;> simp [sq_t2] <;> norm_num

theorem fam1_rel (a k : ℝ) (Q : Fin 4 → Space) (D : Fin 4 → Fin 4 → ℤ)
    (hQ : ∀ u v, 4 * dist (Q u) (Q v) ^ 2 = (D u v : ℝ)) (τ : Equiv.Perm (Fin 4))
    (h : ∀ i j : Fin 4, k * dist (![(!₂[0, 0, 0] : Space), (!₂[1, 0, a] : Space), (!₂[1/2, √3/2, 2*a] : Space), (!₂[0, 0, 3*a] : Space)] i) (![(!₂[0, 0, 0] : Space), (!₂[1, 0, a] : Space), (!₂[1/2, √3/2, 2*a] : Space), (!₂[0, 0, 3*a] : Space)] j) = dist (Q (τ i)) (Q (τ j))) : rel1 D τ := by
  have E : ∀ i j : Fin 4, 4 * k ^ 2 * dist (![(!₂[0, 0, 0] : Space), (!₂[1, 0, a] : Space), (!₂[1/2, √3/2, 2*a] : Space), (!₂[0, 0, 3*a] : Space)] i) (![(!₂[0, 0, 0] : Space), (!₂[1, 0, a] : Space), (!₂[1/2, √3/2, 2*a] : Space), (!₂[0, 0, 3*a] : Space)] j) ^ 2 = (D (τ i) (τ j) : ℝ) := fun i j => by
    rw [← hQ, ← h i j]; ring
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hk := sq_nonneg k
  have d01 : dist (![(!₂[0, 0, 0] : Space), (!₂[1, 0, a] : Space), (!₂[1/2, √3/2, 2*a] : Space), (!₂[0, 0, 3*a] : Space)] 0) (![(!₂[0, 0, 0] : Space), (!₂[1, 0, a] : Space), (!₂[1/2, √3/2, 2*a] : Space), (!₂[0, 0, 3*a] : Space)] 1) ^ 2 = 1 + a ^ 2 := by
    rw [dist_sq3]; simp
  have e01 : 4 * k ^ 2 * (1 + a ^ 2) = (D (τ 0) (τ 1) : ℝ) := by rw [← d01]; exact E 0 1
  have d02 : dist (![(!₂[0, 0, 0] : Space), (!₂[1, 0, a] : Space), (!₂[1/2, √3/2, 2*a] : Space), (!₂[0, 0, 3*a] : Space)] 0) (![(!₂[0, 0, 0] : Space), (!₂[1, 0, a] : Space), (!₂[1/2, √3/2, 2*a] : Space), (!₂[0, 0, 3*a] : Space)] 2) ^ 2 = 1 + 4 * a ^ 2 := by
    rw [dist_sq3]; simp; linear_combination (1/4) * h3
  have e02 : 4 * k ^ 2 * (1 + 4 * a ^ 2) = (D (τ 0) (τ 2) : ℝ) := by rw [← d02]; exact E 0 2
  have d03 : dist (![(!₂[0, 0, 0] : Space), (!₂[1, 0, a] : Space), (!₂[1/2, √3/2, 2*a] : Space), (!₂[0, 0, 3*a] : Space)] 0) (![(!₂[0, 0, 0] : Space), (!₂[1, 0, a] : Space), (!₂[1/2, √3/2, 2*a] : Space), (!₂[0, 0, 3*a] : Space)] 3) ^ 2 = 9 * a ^ 2 := by
    rw [dist_sq3]; simp; linear_combination (0) * h3
  have e03 : 4 * k ^ 2 * (9 * a ^ 2) = (D (τ 0) (τ 3) : ℝ) := by rw [← d03]; exact E 0 3
  have d12 : dist (![(!₂[0, 0, 0] : Space), (!₂[1, 0, a] : Space), (!₂[1/2, √3/2, 2*a] : Space), (!₂[0, 0, 3*a] : Space)] 1) (![(!₂[0, 0, 0] : Space), (!₂[1, 0, a] : Space), (!₂[1/2, √3/2, 2*a] : Space), (!₂[0, 0, 3*a] : Space)] 2) ^ 2 = 1 + a ^ 2 := by
    rw [dist_sq3]; simp; linear_combination (1/4) * h3
  have e12 : 4 * k ^ 2 * (1 + a ^ 2) = (D (τ 1) (τ 2) : ℝ) := by rw [← d12]; exact E 1 2
  have d13 : dist (![(!₂[0, 0, 0] : Space), (!₂[1, 0, a] : Space), (!₂[1/2, √3/2, 2*a] : Space), (!₂[0, 0, 3*a] : Space)] 1) (![(!₂[0, 0, 0] : Space), (!₂[1, 0, a] : Space), (!₂[1/2, √3/2, 2*a] : Space), (!₂[0, 0, 3*a] : Space)] 3) ^ 2 = 1 + 4 * a ^ 2 := by
    rw [dist_sq3]; simp; linear_combination (0) * h3
  have e13 : 4 * k ^ 2 * (1 + 4 * a ^ 2) = (D (τ 1) (τ 3) : ℝ) := by rw [← d13]; exact E 1 3
  have d23 : dist (![(!₂[0, 0, 0] : Space), (!₂[1, 0, a] : Space), (!₂[1/2, √3/2, 2*a] : Space), (!₂[0, 0, 3*a] : Space)] 2) (![(!₂[0, 0, 0] : Space), (!₂[1, 0, a] : Space), (!₂[1/2, √3/2, 2*a] : Space), (!₂[0, 0, 3*a] : Space)] 3) ^ 2 = 1 + a ^ 2 := by
    rw [dist_sq3]; simp; linear_combination (1/4) * h3
  have e23 : 4 * k ^ 2 * (1 + a ^ 2) = (D (τ 2) (τ 3) : ℝ) := by rw [← d23]; exact E 2 3
  exact ⟨by exact_mod_cast (by nlinarith : (D (τ 0) (τ 1) : ℝ) = (D (τ 1) (τ 2) : ℝ)),
    by exact_mod_cast (by nlinarith : (D (τ 1) (τ 2) : ℝ) = (D (τ 2) (τ 3) : ℝ)),
    by exact_mod_cast (by nlinarith : (D (τ 0) (τ 2) : ℝ) = (D (τ 1) (τ 3) : ℝ)),
    by exact_mod_cast (by nlinarith : 3 * ((D (τ 0) (τ 2) : ℝ) - (D (τ 0) (τ 1) : ℝ)) = (D (τ 0) (τ 3) : ℝ)),
    by exact_mod_cast (by nlinarith : (D (τ 0) (τ 3) : ℝ) ≤ 9 * (D (τ 0) (τ 1) : ℝ))⟩

theorem fam2_rel (a k : ℝ) (Q : Fin 4 → Space) (D : Fin 4 → Fin 4 → ℤ)
    (hQ : ∀ u v, 4 * dist (Q u) (Q v) ^ 2 = (D u v : ℝ)) (τ : Equiv.Perm (Fin 4))
    (h : ∀ i j : Fin 4, k * dist (![(!₂[0, 0, 0] : Space), (!₂[1, 0, a] : Space), (!₂[1/2, √3/2, 2*a] : Space), (!₂[0, 0, 3*a/2] : Space)] i) (![(!₂[0, 0, 0] : Space), (!₂[1, 0, a] : Space), (!₂[1/2, √3/2, 2*a] : Space), (!₂[0, 0, 3*a/2] : Space)] j) = dist (Q (τ i)) (Q (τ j))) : rel2 D τ := by
  have E : ∀ i j : Fin 4, 4 * k ^ 2 * dist (![(!₂[0, 0, 0] : Space), (!₂[1, 0, a] : Space), (!₂[1/2, √3/2, 2*a] : Space), (!₂[0, 0, 3*a/2] : Space)] i) (![(!₂[0, 0, 0] : Space), (!₂[1, 0, a] : Space), (!₂[1/2, √3/2, 2*a] : Space), (!₂[0, 0, 3*a/2] : Space)] j) ^ 2 = (D (τ i) (τ j) : ℝ) := fun i j => by
    rw [← hQ, ← h i j]; ring
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hk := sq_nonneg k
  have d01 : dist (![(!₂[0, 0, 0] : Space), (!₂[1, 0, a] : Space), (!₂[1/2, √3/2, 2*a] : Space), (!₂[0, 0, 3*a/2] : Space)] 0) (![(!₂[0, 0, 0] : Space), (!₂[1, 0, a] : Space), (!₂[1/2, √3/2, 2*a] : Space), (!₂[0, 0, 3*a/2] : Space)] 1) ^ 2 = 1 + a ^ 2 := by
    rw [dist_sq3]; simp
  have e01 : 4 * k ^ 2 * (1 + a ^ 2) = (D (τ 0) (τ 1) : ℝ) := by rw [← d01]; exact E 0 1
  have d02 : dist (![(!₂[0, 0, 0] : Space), (!₂[1, 0, a] : Space), (!₂[1/2, √3/2, 2*a] : Space), (!₂[0, 0, 3*a/2] : Space)] 0) (![(!₂[0, 0, 0] : Space), (!₂[1, 0, a] : Space), (!₂[1/2, √3/2, 2*a] : Space), (!₂[0, 0, 3*a/2] : Space)] 2) ^ 2 = 1 + 4 * a ^ 2 := by
    rw [dist_sq3]; simp; linear_combination (1/4) * h3
  have e02 : 4 * k ^ 2 * (1 + 4 * a ^ 2) = (D (τ 0) (τ 2) : ℝ) := by rw [← d02]; exact E 0 2
  have d03 : dist (![(!₂[0, 0, 0] : Space), (!₂[1, 0, a] : Space), (!₂[1/2, √3/2, 2*a] : Space), (!₂[0, 0, 3*a/2] : Space)] 0) (![(!₂[0, 0, 0] : Space), (!₂[1, 0, a] : Space), (!₂[1/2, √3/2, 2*a] : Space), (!₂[0, 0, 3*a/2] : Space)] 3) ^ 2 = 9 * a ^ 2 / 4 := by
    rw [dist_sq3]; simp; linear_combination (0) * h3
  have e03 : 4 * k ^ 2 * (9 * a ^ 2 / 4) = (D (τ 0) (τ 3) : ℝ) := by rw [← d03]; exact E 0 3
  have d12 : dist (![(!₂[0, 0, 0] : Space), (!₂[1, 0, a] : Space), (!₂[1/2, √3/2, 2*a] : Space), (!₂[0, 0, 3*a/2] : Space)] 1) (![(!₂[0, 0, 0] : Space), (!₂[1, 0, a] : Space), (!₂[1/2, √3/2, 2*a] : Space), (!₂[0, 0, 3*a/2] : Space)] 2) ^ 2 = 1 + a ^ 2 := by
    rw [dist_sq3]; simp; linear_combination (1/4) * h3
  have e12 : 4 * k ^ 2 * (1 + a ^ 2) = (D (τ 1) (τ 2) : ℝ) := by rw [← d12]; exact E 1 2
  have d13 : dist (![(!₂[0, 0, 0] : Space), (!₂[1, 0, a] : Space), (!₂[1/2, √3/2, 2*a] : Space), (!₂[0, 0, 3*a/2] : Space)] 1) (![(!₂[0, 0, 0] : Space), (!₂[1, 0, a] : Space), (!₂[1/2, √3/2, 2*a] : Space), (!₂[0, 0, 3*a/2] : Space)] 3) ^ 2 = 1 + a ^ 2 / 4 := by
    rw [dist_sq3]; simp; linear_combination (0) * h3
  have e13 : 4 * k ^ 2 * (1 + a ^ 2 / 4) = (D (τ 1) (τ 3) : ℝ) := by rw [← d13]; exact E 1 3
  have d23 : dist (![(!₂[0, 0, 0] : Space), (!₂[1, 0, a] : Space), (!₂[1/2, √3/2, 2*a] : Space), (!₂[0, 0, 3*a/2] : Space)] 2) (![(!₂[0, 0, 0] : Space), (!₂[1, 0, a] : Space), (!₂[1/2, √3/2, 2*a] : Space), (!₂[0, 0, 3*a/2] : Space)] 3) ^ 2 = 1 + a ^ 2 / 4 := by
    rw [dist_sq3]; simp; linear_combination (1/4) * h3
  have e23 : 4 * k ^ 2 * (1 + a ^ 2 / 4) = (D (τ 2) (τ 3) : ℝ) := by rw [← d23]; exact E 2 3
  exact ⟨by exact_mod_cast (by nlinarith : (D (τ 0) (τ 1) : ℝ) = (D (τ 1) (τ 2) : ℝ)),
    by exact_mod_cast (by nlinarith : (D (τ 1) (τ 3) : ℝ) = (D (τ 2) (τ 3) : ℝ)),
    by exact_mod_cast (by nlinarith : 3 * ((D (τ 0) (τ 2) : ℝ) - (D (τ 0) (τ 1) : ℝ)) = 4 * (D (τ 0) (τ 3) : ℝ)),
    by exact_mod_cast (by nlinarith : 3 * ((D (τ 0) (τ 1) : ℝ) - (D (τ 1) (τ 3) : ℝ)) = (D (τ 0) (τ 3) : ℝ)),
    by exact_mod_cast (by nlinarith : (D (τ 0) (τ 3) : ℝ) ≤ 9 * (D (τ 1) (τ 3) : ℝ))⟩

theorem fam3_rel (a k : ℝ) (Q : Fin 4 → Space) (D : Fin 4 → Fin 4 → ℤ)
    (hQ : ∀ u v, 4 * dist (Q u) (Q v) ^ 2 = (D u v : ℝ)) (τ : Equiv.Perm (Fin 4))
    (h : ∀ i j : Fin 4, k * dist (![(!₂[0, 0, 0] : Space), (!₂[1, 0, a] : Space), (!₂[0, 0, 3*a] : Space), (!₂[3/4, √3/4, 3*a/2] : Space)] i) (![(!₂[0, 0, 0] : Space), (!₂[1, 0, a] : Space), (!₂[0, 0, 3*a] : Space), (!₂[3/4, √3/4, 3*a/2] : Space)] j) = dist (Q (τ i)) (Q (τ j))) : rel3 D τ := by
  have E : ∀ i j : Fin 4, 4 * k ^ 2 * dist (![(!₂[0, 0, 0] : Space), (!₂[1, 0, a] : Space), (!₂[0, 0, 3*a] : Space), (!₂[3/4, √3/4, 3*a/2] : Space)] i) (![(!₂[0, 0, 0] : Space), (!₂[1, 0, a] : Space), (!₂[0, 0, 3*a] : Space), (!₂[3/4, √3/4, 3*a/2] : Space)] j) ^ 2 = (D (τ i) (τ j) : ℝ) := fun i j => by
    rw [← hQ, ← h i j]; ring
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hk := sq_nonneg k
  have d01 : dist (![(!₂[0, 0, 0] : Space), (!₂[1, 0, a] : Space), (!₂[0, 0, 3*a] : Space), (!₂[3/4, √3/4, 3*a/2] : Space)] 0) (![(!₂[0, 0, 0] : Space), (!₂[1, 0, a] : Space), (!₂[0, 0, 3*a] : Space), (!₂[3/4, √3/4, 3*a/2] : Space)] 1) ^ 2 = 1 + a ^ 2 := by
    rw [dist_sq3]; simp
  have e01 : 4 * k ^ 2 * (1 + a ^ 2) = (D (τ 0) (τ 1) : ℝ) := by rw [← d01]; exact E 0 1
  have d02 : dist (![(!₂[0, 0, 0] : Space), (!₂[1, 0, a] : Space), (!₂[0, 0, 3*a] : Space), (!₂[3/4, √3/4, 3*a/2] : Space)] 0) (![(!₂[0, 0, 0] : Space), (!₂[1, 0, a] : Space), (!₂[0, 0, 3*a] : Space), (!₂[3/4, √3/4, 3*a/2] : Space)] 2) ^ 2 = 9 * a ^ 2 := by
    rw [dist_sq3]; simp; linear_combination (0) * h3
  have e02 : 4 * k ^ 2 * (9 * a ^ 2) = (D (τ 0) (τ 2) : ℝ) := by rw [← d02]; exact E 0 2
  have d03 : dist (![(!₂[0, 0, 0] : Space), (!₂[1, 0, a] : Space), (!₂[0, 0, 3*a] : Space), (!₂[3/4, √3/4, 3*a/2] : Space)] 0) (![(!₂[0, 0, 0] : Space), (!₂[1, 0, a] : Space), (!₂[0, 0, 3*a] : Space), (!₂[3/4, √3/4, 3*a/2] : Space)] 3) ^ 2 = 3 / 4 + 9 * a ^ 2 / 4 := by
    rw [dist_sq3]; simp; linear_combination (1/16) * h3
  have e03 : 4 * k ^ 2 * (3 / 4 + 9 * a ^ 2 / 4) = (D (τ 0) (τ 3) : ℝ) := by rw [← d03]; exact E 0 3
  have d12 : dist (![(!₂[0, 0, 0] : Space), (!₂[1, 0, a] : Space), (!₂[0, 0, 3*a] : Space), (!₂[3/4, √3/4, 3*a/2] : Space)] 1) (![(!₂[0, 0, 0] : Space), (!₂[1, 0, a] : Space), (!₂[0, 0, 3*a] : Space), (!₂[3/4, √3/4, 3*a/2] : Space)] 2) ^ 2 = 1 + 4 * a ^ 2 := by
    rw [dist_sq3]; simp; linear_combination (0) * h3
  have e12 : 4 * k ^ 2 * (1 + 4 * a ^ 2) = (D (τ 1) (τ 2) : ℝ) := by rw [← d12]; exact E 1 2
  have d13 : dist (![(!₂[0, 0, 0] : Space), (!₂[1, 0, a] : Space), (!₂[0, 0, 3*a] : Space), (!₂[3/4, √3/4, 3*a/2] : Space)] 1) (![(!₂[0, 0, 0] : Space), (!₂[1, 0, a] : Space), (!₂[0, 0, 3*a] : Space), (!₂[3/4, √3/4, 3*a/2] : Space)] 3) ^ 2 = 1 / 4 + a ^ 2 / 4 := by
    rw [dist_sq3]; simp; linear_combination (1/16) * h3
  have e13 : 4 * k ^ 2 * (1 / 4 + a ^ 2 / 4) = (D (τ 1) (τ 3) : ℝ) := by rw [← d13]; exact E 1 3
  have d23 : dist (![(!₂[0, 0, 0] : Space), (!₂[1, 0, a] : Space), (!₂[0, 0, 3*a] : Space), (!₂[3/4, √3/4, 3*a/2] : Space)] 2) (![(!₂[0, 0, 0] : Space), (!₂[1, 0, a] : Space), (!₂[0, 0, 3*a] : Space), (!₂[3/4, √3/4, 3*a/2] : Space)] 3) ^ 2 = 3 / 4 + 9 * a ^ 2 / 4 := by
    rw [dist_sq3]; simp; linear_combination (1/16) * h3
  have e23 : 4 * k ^ 2 * (3 / 4 + 9 * a ^ 2 / 4) = (D (τ 2) (τ 3) : ℝ) := by rw [← d23]; exact E 2 3
  exact ⟨by exact_mod_cast (by nlinarith : (D (τ 0) (τ 3) : ℝ) = (D (τ 2) (τ 3) : ℝ)),
    by exact_mod_cast (by nlinarith : (D (τ 0) (τ 1) : ℝ) = 4 * (D (τ 1) (τ 3) : ℝ)),
    by exact_mod_cast (by nlinarith : 3 * ((D (τ 1) (τ 2) : ℝ) - (D (τ 0) (τ 1) : ℝ)) = (D (τ 0) (τ 2) : ℝ)),
    by exact_mod_cast (by nlinarith : 12 * (D (τ 0) (τ 3) : ℝ) = 9 * (D (τ 0) (τ 1) : ℝ) + 2 * (D (τ 0) (τ 2) : ℝ)),
    by exact_mod_cast (by nlinarith : (D (τ 0) (τ 2) : ℝ) ≤ 9 * (D (τ 0) (τ 1) : ℝ))⟩

theorem s2_fam1_dec : ∀ τ : Equiv.Perm (Fin 4), ¬ rel1 sq_s2 τ := by decide

theorem s2_fam2_dec : ∀ τ : Equiv.Perm (Fin 4), ¬ rel2 sq_s2 τ := by decide

theorem s2_fam3_dec : ∀ τ : Equiv.Perm (Fin 4), ¬ rel3 sq_s2 τ := by decide

theorem s4_fam1_dec : ∀ τ : Equiv.Perm (Fin 4), ¬ rel1 sq_s4 τ := by decide

theorem s4_fam2_dec : ∀ τ : Equiv.Perm (Fin 4), ¬ rel2 sq_s4 τ := by decide

theorem s4_fam3_dec : ∀ τ : Equiv.Perm (Fin 4), ¬ rel3 sq_s4 τ := by decide

theorem t2_sym_dec : ∀ τ : Equiv.Perm (Fin 4), (∀ i j : Fin 4, sq_t2 (τ i) (τ j) = sq_t2 i j) → τ = 1 := by decide

theorem s2_no_family (a k : ℝ) (τ : Equiv.Perm (Fin 4)) :
    (¬ ∀ i j : Fin 4, k * dist (![(!₂[0, 0, 0] : Space), (!₂[1, 0, a] : Space), (!₂[1/2, √3/2, 2*a] : Space), (!₂[0, 0, 3*a] : Space)] i) (![(!₂[0, 0, 0] : Space), (!₂[1, 0, a] : Space), (!₂[1/2, √3/2, 2*a] : Space), (!₂[0, 0, 3*a] : Space)] j) =
      dist (![(!₂[1, 1, 1] : Space), (!₂[0, 0, 0] : Space), (!₂[0, 0, 1] : Space), (!₂[1, -1, 1] : Space)] (τ i)) (![(!₂[1, 1, 1] : Space), (!₂[0, 0, 0] : Space), (!₂[0, 0, 1] : Space), (!₂[1, -1, 1] : Space)] (τ j))) ∧
    (¬ ∀ i j : Fin 4, k * dist (![(!₂[0, 0, 0] : Space), (!₂[1, 0, a] : Space), (!₂[1/2, √3/2, 2*a] : Space), (!₂[0, 0, 3*a/2] : Space)] i) (![(!₂[0, 0, 0] : Space), (!₂[1, 0, a] : Space), (!₂[1/2, √3/2, 2*a] : Space), (!₂[0, 0, 3*a/2] : Space)] j) =
      dist (![(!₂[1, 1, 1] : Space), (!₂[0, 0, 0] : Space), (!₂[0, 0, 1] : Space), (!₂[1, -1, 1] : Space)] (τ i)) (![(!₂[1, 1, 1] : Space), (!₂[0, 0, 0] : Space), (!₂[0, 0, 1] : Space), (!₂[1, -1, 1] : Space)] (τ j))) ∧
    (¬ ∀ i j : Fin 4, k * dist (![(!₂[0, 0, 0] : Space), (!₂[1, 0, a] : Space), (!₂[0, 0, 3*a] : Space), (!₂[3/4, √3/4, 3*a/2] : Space)] i) (![(!₂[0, 0, 0] : Space), (!₂[1, 0, a] : Space), (!₂[0, 0, 3*a] : Space), (!₂[3/4, √3/4, 3*a/2] : Space)] j) =
      dist (![(!₂[1, 1, 1] : Space), (!₂[0, 0, 0] : Space), (!₂[0, 0, 1] : Space), (!₂[1, -1, 1] : Space)] (τ i)) (![(!₂[1, 1, 1] : Space), (!₂[0, 0, 0] : Space), (!₂[0, 0, 1] : Space), (!₂[1, -1, 1] : Space)] (τ j))) :=
  ⟨fun h => s2_fam1_dec τ (fam1_rel a k _ _ sq_s2_eq τ h), fun h => s2_fam2_dec τ (fam2_rel a k _ _ sq_s2_eq τ h), fun h => s2_fam3_dec τ (fam3_rel a k _ _ sq_s2_eq τ h)⟩

theorem s4_no_family (a k : ℝ) (τ : Equiv.Perm (Fin 4)) :
    (¬ ∀ i j : Fin 4, k * dist (![(!₂[0, 0, 0] : Space), (!₂[1, 0, a] : Space), (!₂[1/2, √3/2, 2*a] : Space), (!₂[0, 0, 3*a] : Space)] i) (![(!₂[0, 0, 0] : Space), (!₂[1, 0, a] : Space), (!₂[1/2, √3/2, 2*a] : Space), (!₂[0, 0, 3*a] : Space)] j) =
      dist (![(!₂[0, 0, 0] : Space), (!₂[1, 1, 1] : Space), (!₂[1, -1, 1] : Space), (!₂[1/2, 0, 1] : Space)] (τ i)) (![(!₂[0, 0, 0] : Space), (!₂[1, 1, 1] : Space), (!₂[1, -1, 1] : Space), (!₂[1/2, 0, 1] : Space)] (τ j))) ∧
    (¬ ∀ i j : Fin 4, k * dist (![(!₂[0, 0, 0] : Space), (!₂[1, 0, a] : Space), (!₂[1/2, √3/2, 2*a] : Space), (!₂[0, 0, 3*a/2] : Space)] i) (![(!₂[0, 0, 0] : Space), (!₂[1, 0, a] : Space), (!₂[1/2, √3/2, 2*a] : Space), (!₂[0, 0, 3*a/2] : Space)] j) =
      dist (![(!₂[0, 0, 0] : Space), (!₂[1, 1, 1] : Space), (!₂[1, -1, 1] : Space), (!₂[1/2, 0, 1] : Space)] (τ i)) (![(!₂[0, 0, 0] : Space), (!₂[1, 1, 1] : Space), (!₂[1, -1, 1] : Space), (!₂[1/2, 0, 1] : Space)] (τ j))) ∧
    (¬ ∀ i j : Fin 4, k * dist (![(!₂[0, 0, 0] : Space), (!₂[1, 0, a] : Space), (!₂[0, 0, 3*a] : Space), (!₂[3/4, √3/4, 3*a/2] : Space)] i) (![(!₂[0, 0, 0] : Space), (!₂[1, 0, a] : Space), (!₂[0, 0, 3*a] : Space), (!₂[3/4, √3/4, 3*a/2] : Space)] j) =
      dist (![(!₂[0, 0, 0] : Space), (!₂[1, 1, 1] : Space), (!₂[1, -1, 1] : Space), (!₂[1/2, 0, 1] : Space)] (τ i)) (![(!₂[0, 0, 0] : Space), (!₂[1, 1, 1] : Space), (!₂[1, -1, 1] : Space), (!₂[1/2, 0, 1] : Space)] (τ j))) :=
  ⟨fun h => s4_fam1_dec τ (fam1_rel a k _ _ sq_s4_eq τ h), fun h => s4_fam2_dec τ (fam2_rel a k _ _ sq_s4_eq τ h), fun h => s4_fam3_dec τ (fam3_rel a k _ _ sq_s4_eq τ h)⟩

theorem t2_no_sym (τ : Equiv.Perm (Fin 4))
    (h : ∀ i j : Fin 4, dist (![(!₂[1, 1, 1] : Space), (!₂[0, 0, 0] : Space), (!₂[0, 0, 2] : Space), (!₂[1/2, -1/2, 3/2] : Space)] (τ i)) (![(!₂[1, 1, 1] : Space), (!₂[0, 0, 0] : Space), (!₂[0, 0, 2] : Space), (!₂[1/2, -1/2, 3/2] : Space)] (τ j)) = dist (![(!₂[1, 1, 1] : Space), (!₂[0, 0, 0] : Space), (!₂[0, 0, 2] : Space), (!₂[1/2, -1/2, 3/2] : Space)] i) (![(!₂[1, 1, 1] : Space), (!₂[0, 0, 0] : Space), (!₂[0, 0, 2] : Space), (!₂[1/2, -1/2, 3/2] : Space)] j)) :
    τ = 1 :=
  t2_sym_dec τ fun i j => by
    exact_mod_cast (by rw [← sq_t2_eq, ← sq_t2_eq, h i j] : (sq_t2 (τ i) (τ j) : ℝ) = sq_t2 i j)

end GoldbergRevisited
