module

public import Mathlib
public import GoldbergRevisited.TetraFamilies
public import GoldbergRevisited.TetraNo1
public import GoldbergRevisited.TetraNo2
public import GoldbergRevisited.TetraNo3
public import GoldbergRevisited.TetraNo4
public import GoldbergRevisited.TetraT2
public import GoldbergRevisited.TetraAngles
public import GoldbergRevisited.TetraTable

@[expose] public section

/-!
# Goldberg Revisited, the tetrahedra: every member of Goldberg's three families, Sommerville's four tetrahedra and Baumgartner's `T₂` fill space (proved)

**What "fills space" means here.** `IsTiling P g` (for a family `g : ι → Space ≃ᵃⁱ[ℝ] Space` of isometries of
Euclidean 3-space: rotations, reflections and translations) says: `P` is a convex body (compact, convex, with
non-empty interior); the index type `ι` is countable; the copies `g i '' P` cover space; they have pairwise disjoint
interiors; and they are locally finite (every bounded set meets only finitely many copies). `FillsSpace P` says that
some such family exists. A flat (degenerate) set cannot satisfy it, since it has empty interior.

**Goldberg's three families** (M. Goldberg, "Three infinite families of tetrahedral space-fillers", J. Combin.
Theory A 16 (1974) 348–354). In the prism over the equilateral triangle `(0, 0)`, `(1, 0)`, `(1/2, √3/2)` with
vertical lateral edges, `A`, `B`, `C`, `D` lie on the lateral edges through the three corners in turn, at the heights
`0, a, 2a, 3a`. `goldbergTetra1 a` is `ABCD` (first family), `goldbergTetra2 a` is `ABCG` with `G` the midpoint of
`AD` (second family), `goldbergTetra3 a` is `ABDH` with `H` the midpoint of `BC` (third family). Every member with
`a > 0` fills space; Goldberg's edge `e` is `1` here, which loses nothing up to similarity. These are the three
tetrahedra that M. J. M. Hill described in 1895 (Proc. London Math. Soc. 27, 39–53: his first, second and third
types); Hill computed their volumes and did not claim that they fill space.

**Goldberg's Table I.** `sommerville1` to `sommerville4` (D. M. Y. Sommerville, Proc. Edinburgh Math. Soc. 41
(1923) 49–57, Nos. 1–4) and `baumgartnerT2` (L. Baumgartner's `T₂`, as listed by Goldberg), in coordinates in which
all corners are rational. Each fills space.

**Four printed values of Goldberg's tables, corrected** (the sum of No. 4, the two angles of `T₂` at `AD` and `BD`, the sum
of the third family). `dihedral p q r s` is the dihedral angle of the tetrahedron
`p q r s` at its edge `p q` (the angle between the components of `r - p` and `s - p` perpendicular to `q - p`);
`dihedralSum` adds the six. The dihedral angles of Sommerville's No. 4 sum to `31π/12` (465°), not the 420° that
Goldberg's Table I prints. In Baumgartner's `T₂` (corners `P (0, 0, 0)`, `R (1, 1, 1)`, `N (1/2, -1/2, 3/2)`,
`Q (0, 0, 2)`; Goldberg's letters `A = R`, `B = P`, `C = Q`, `D = N`) the angle at `AD = RN` is obtuse, with
cosine `-√3/6`, and the angle at `BD = PN` is acute, with cosine `√3/6`; Table I prints `AD = 90° - φ` and
`BD = 90° + φ` with `φ > 0`. The six angles of `T₂` sum to `7π/3`; `T₂` is the member `α = π/3` (`a² = 1/8`, scale `2√6/3`) of Goldberg's third family, where his Table II prints the sum
`7π/3 - α = 2π` and `goldbergTetra3_dihedralSum` gives `8π/3 - α = 7π/3`; that `T₂` is this member is read from the
lengths of `goldbergTetra3_table` and `baumgartnerT2_table` and is not a compared statement.
-/

namespace GoldbergRevisited

open Set
open scoped Real

/-- **Goldberg's first family: every member fills space** -/
theorem goldbergTetra1_fillsSpace (a : ℝ) (ha : 0 < a) : FillsSpace (goldbergTetra1 a) := tetra1_fills a ha

/-- **Goldberg's second family: every member fills space** -/
theorem goldbergTetra2_fillsSpace (a : ℝ) (ha : 0 < a) : FillsSpace (goldbergTetra2 a) := tetra2_fills a ha

/-- **Goldberg's third family: every member fills space** -/
theorem goldbergTetra3_fillsSpace (a : ℝ) (ha : 0 < a) : FillsSpace (goldbergTetra3 a) := tetra3_fills a ha

/-- **Sommerville's No. 1 fills space** -/
theorem sommerville1_fillsSpace : FillsSpace sommerville1 := sommerville1_fills

/-- **Sommerville's No. 2 fills space** -/
theorem sommerville2_fillsSpace : FillsSpace sommerville2 := sommerville2_fills

/-- **Sommerville's No. 3 fills space** -/
theorem sommerville3_fillsSpace : FillsSpace sommerville3 := sommerville3_fills

/-- **Sommerville's No. 4 fills space** -/
theorem sommerville4_fillsSpace : FillsSpace sommerville4 := sommerville4_fills

/-- **Baumgartner's `T₂` fills space** -/
theorem baumgartnerT2_fillsSpace : FillsSpace baumgartnerT2 := baumgartnerT2_fills

/-- **the dihedral angles of Sommerville's No. 4 sum to `31π/12`** (465°) -/
theorem sommerville4_dihedralSum :
    dihedralSum !₂[1 / 2, 0, 1] !₂[0, 0, 0] !₂[1, 1, 1] !₂[1, -1, 1] = 31 * π / 12 := somm4_sum

/-- **Goldberg's Table I value 420° for Sommerville's No. 4 is not the angle sum** -/
theorem sommerville4_dihedralSum_ne_printed :
    dihedralSum !₂[1 / 2, 0, 1] !₂[0, 0, 0] !₂[1, 1, 1] !₂[1, -1, 1] ≠ 7 * π / 3 := by
  rw [somm4_sum]
  intro h
  have := Real.pi_pos
  linarith

/-- **the dihedral angles of Baumgartner's `T₂` sum to `7π/3`** (420°) -/
theorem baumgartnerT2_dihedralSum :
    dihedralSum !₂[0, 0, 0] !₂[1, 1, 1] !₂[1 / 2, -1 / 2, 3 / 2] !₂[0, 0, 2] = 7 * π / 3 := t2_sum

/-- **Baumgartner's `T₂`: the angle at Goldberg's `AD` (`RN`) is obtuse, with cosine `-√3/6`** -/
theorem baumgartnerT2_AD :
    Real.cos (dihedral !₂[1, 1, 1] !₂[1 / 2, -1 / 2, 3 / 2] !₂[0, 0, 0] !₂[0, 0, 2]) = -(√3 / 6) ∧
      π / 2 < dihedral !₂[1, 1, 1] !₂[1 / 2, -1 / 2, 3 / 2] !₂[0, 0, 0] !₂[0, 0, 2] := t2_AD

/-- **Baumgartner's `T₂`: the angle at Goldberg's `BD` (`PN`) is acute, with cosine `√3/6`** -/
theorem baumgartnerT2_BD :
    Real.cos (dihedral !₂[0, 0, 0] !₂[1 / 2, -1 / 2, 3 / 2] !₂[1, 1, 1] !₂[0, 0, 2]) = √3 / 6 ∧
      dihedral !₂[0, 0, 0] !₂[1 / 2, -1 / 2, 3 / 2] !₂[1, 1, 1] !₂[0, 0, 2] < π / 2 := t2_BD


theorem goldbergTetra1_table (a : ℝ) (ha : 0 < a) :
    TetraRow (!₂[0, 0, 0] : Space) (!₂[1, 0, a] : Space) (!₂[1/2, √3/2, 2*a] : Space) (!₂[0, 0, 3*a] : Space)
      (√(1 + a ^ 2)) (√(1 + 4 * a ^ 2)) (3 * a) (√(1 + a ^ 2)) (√(1 + 4 * a ^ 2)) (√(1 + a ^ 2)) (Real.arcsin (√(1 + a ^ 2) / √(1 + 4 * a ^ 2))) (π / 2) (π / 3) (π - 2 * Real.arcsin (√(1 + a ^ 2) / √(1 + 4 * a ^ 2))) (π / 2) (Real.arcsin (√(1 + a ^ 2) / √(1 + 4 * a ^ 2))) :=
  tab_g1 a ha

theorem goldbergTetra2_table (a : ℝ) (ha : 0 < a) :
    TetraRow (!₂[0, 0, 0] : Space) (!₂[1, 0, a] : Space) (!₂[1/2, √3/2, 2*a] : Space) (!₂[0, 0, 3*a/2] : Space)
      (√(1 + a ^ 2)) (√(1 + 4 * a ^ 2)) (3 * a / 2) (√(1 + a ^ 2)) (√(4 * √(1 + a ^ 2) ^ 2 - 3 * a ^ 2) / 2) (√(4 * √(1 + a ^ 2) ^ 2 - 3 * a ^ 2) / 2) (Real.arcsin (√(1 + a ^ 2) / √(1 + 4 * a ^ 2))) (π / 2) (π / 3) (π / 2 - Real.arcsin (√(1 + a ^ 2) / √(1 + 4 * a ^ 2))) (π / 2 + Real.arcsin (√3 * a / (2 * √(1 + a ^ 2)))) (π / 2 - Real.arcsin (√3 * a / (2 * √(1 + a ^ 2)))) :=
  tab_g2 a ha

theorem goldbergTetra3_table (a : ℝ) (ha : 0 < a) :
    TetraRow (!₂[0, 0, 0] : Space) (!₂[1, 0, a] : Space) (!₂[0, 0, 3*a] : Space) (!₂[3/4, √3/4, 3*a/2] : Space)
      (√(1 + a ^ 2)) (3 * a) (√(√(1 + a ^ 2) ^ 2 + 2 * √(1 + 4 * a ^ 2) ^ 2) / 2) (√(1 + 4 * a ^ 2)) (√(1 + a ^ 2) / 2) (√(√(1 + a ^ 2) ^ 2 + 2 * √(1 + 4 * a ^ 2) ^ 2) / 2) (Real.arcsin (√(1 + a ^ 2) / √(1 + 4 * a ^ 2))) (π / 6) (π / 2 + Real.arcsin (a / √(1 + 4 * a ^ 2))) (π / 2) (π - 2 * Real.arcsin (√(1 + a ^ 2) / √(1 + 4 * a ^ 2))) (π / 2 - Real.arcsin (a / √(1 + 4 * a ^ 2))) :=
  tab_g3 a ha

theorem sommerville1_table  :
    TetraRow (!₂[0, 0, 0] : Space) (!₂[1, 1, 1] : Space) (!₂[1, -1, 1] : Space) (!₂[0, 0, 2] : Space)
      (√3) (√3) (2) (2) (√3) (√3) (π / 3) (π / 3) (π / 2) (π / 2) (π / 3) (π / 3) :=
  tab_sommerville1

theorem sommerville2_table  :
    TetraRow (!₂[1, 1, 1] : Space) (!₂[0, 0, 0] : Space) (!₂[0, 0, 1] : Space) (!₂[1, -1, 1] : Space)
      (√3) (√2) (2) (1) (√3) (√2) (π / 3) (π / 2) (π / 4) (π / 2) (π / 3) (π / 2) :=
  tab_sommerville2

theorem sommerville3_table  :
    TetraRow (!₂[1, 1, 1] : Space) (!₂[0, 0, 0] : Space) (!₂[-1, -1, 1] : Space) (!₂[1, -1, 1] : Space)
      (√3) (2 * √2) (2) (√3) (√3) (2) (π / 3) (π / 2) (π / 4) (π / 3) (2 * π / 3) (π / 4) :=
  tab_sommerville3

theorem sommerville4_table  :
    TetraRow (!₂[0, 0, 0] : Space) (!₂[1, 1, 1] : Space) (!₂[1, -1, 1] : Space) (!₂[1/2, 0, 1] : Space)
      (√3) (√3) (√5 / 2) (2) (√5 / 2) (√5 / 2) (π / 6) (π / 6) (π - Real.arccos (2 / 3)) (π / 4) (π / 2 + Real.arccos (2 / 3) / 2) (π / 2 + Real.arccos (2 / 3) / 2) :=
  tab_sommerville4

theorem baumgartnerT2_table  :
    TetraRow (!₂[1, 1, 1] : Space) (!₂[0, 0, 0] : Space) (!₂[0, 0, 2] : Space) (!₂[1/2, -1/2, 3/2] : Space)
      (√3) (√3) (√11 / 2) (2) (√11 / 2) (√3 / 2) (π / 6) (π / 3) (π / 2 + Real.arcsin (√3 / 6)) (π / 2) (π / 2 - Real.arcsin (√3 / 6)) (π / 3) :=
  tab_baumgartnerT2

theorem goldbergTetra1_dihedralSum (a : ℝ) (ha : 0 < a) :
    dihedralSum (!₂[0, 0, 0] : Space) (!₂[1, 0, a] : Space) (!₂[1/2, √3/2, 2*a] : Space) (!₂[0, 0, 3*a] : Space) = 7 * π / 3 :=
  tab_g1_sum a ha

theorem goldbergTetra2_dihedralSum (a : ℝ) (ha : 0 < a) :
    dihedralSum (!₂[0, 0, 0] : Space) (!₂[1, 0, a] : Space) (!₂[1/2, √3/2, 2*a] : Space) (!₂[0, 0, 3*a/2] : Space) = 7 * π / 3 :=
  tab_g2_sum a ha

theorem goldbergTetra3_dihedralSum (a : ℝ) (ha : 0 < a) :
    dihedralSum (!₂[0, 0, 0] : Space) (!₂[1, 0, a] : Space) (!₂[0, 0, 3*a] : Space) (!₂[3/4, √3/4, 3*a/2] : Space) = 8 * π / 3 - Real.arcsin (√(1 + a ^ 2) / √(1 + 4 * a ^ 2)) :=
  tab_g3_sum a ha

theorem goldbergTetra3_dihedralSum_ne_printed (a : ℝ) (ha : 0 < a) :
    dihedralSum (!₂[0, 0, 0] : Space) (!₂[1, 0, a] : Space) (!₂[0, 0, 3*a] : Space) (!₂[3/4, √3/4, 3*a/2] : Space) ≠ 7 * π / 3 - Real.arcsin (√(1 + a ^ 2) / √(1 + 4 * a ^ 2)) :=
  tab_g3_sum_ne a ha

theorem sommerville1_dihedralSum  :
    dihedralSum (!₂[0, 0, 0] : Space) (!₂[1, 1, 1] : Space) (!₂[1, -1, 1] : Space) (!₂[0, 0, 2] : Space) = 7 * π / 3 :=
  tab_sommerville1_sum

theorem sommerville2_dihedralSum  :
    dihedralSum (!₂[1, 1, 1] : Space) (!₂[0, 0, 0] : Space) (!₂[0, 0, 1] : Space) (!₂[1, -1, 1] : Space) = 29 * π / 12 :=
  tab_sommerville2_sum

theorem sommerville3_dihedralSum  :
    dihedralSum (!₂[1, 1, 1] : Space) (!₂[0, 0, 0] : Space) (!₂[-1, -1, 1] : Space) (!₂[1, -1, 1] : Space) = 7 * π / 3 :=
  tab_sommerville3_sum

theorem baumgartnerT2_AD_ne_printed :
    dihedral (!₂[1, 1, 1] : Space) (!₂[1/2, -1/2, 3/2] : Space) (!₂[0, 0, 0] : Space) (!₂[0, 0, 2] : Space) ≠ π / 2 - Real.arcsin (√3 / 6) :=
  tab_t2_AD_ne

theorem hill_first_type (a r : ℝ) (ha : 0 < a) (hr : 0 < r) (hrel : 4 * r ^ 2 * a ^ 2 = 3 - r ^ 2) :
    ScaledLengths (2 * r / √3) (!₂[0, 0, 0] : Space) (!₂[1, 0, a] : Space) (!₂[0, 0, 3*a] : Space) (!₂[1/2, √3/2, 2*a] : Space)
      (√(r ^ 2 + 1)) (√(9 - 3 * r ^ 2)) (2) (2) (√(r ^ 2 + 1)) (√(r ^ 2 + 1)) :=
  hill_t1 a r ha hr hrel

theorem hill_second_type (a r : ℝ) (ha : 0 < a) (hr : 0 < r) (hrel : 4 * r ^ 2 * a ^ 2 = 3 - r ^ 2) :
    ScaledLengths (2 * r / √3) (!₂[1, 0, a] : Space) (!₂[1/2, √3/2, 2*a] : Space) (!₂[0, 0, 3*a/2] : Space) (!₂[0, 0, 0] : Space)
      (√(r ^ 2 + 1)) (√(5 * r ^ 2 + 1) / 2) (√(r ^ 2 + 1)) (√(5 * r ^ 2 + 1) / 2) (2) (√(9 - 3 * r ^ 2) / 2) :=
  hill_t2 a r ha hr hrel

theorem hill_third_type (a r : ℝ) (ha : 0 < a) (hr : 0 < r) (hrel : 4 * r ^ 2 * a ^ 2 = 3 - r ^ 2) :
    ScaledLengths (2 * r / √3) (!₂[0, 0, 0] : Space) (!₂[0, 0, 3*a] : Space) (!₂[3/4, √3/4, 3*a/2] : Space) (!₂[1, 0, a] : Space)
      (√(9 - 3 * r ^ 2)) (√(r ^ 2 + 9) / 2) (√(r ^ 2 + 1)) (√(r ^ 2 + 9) / 2) (2) (√(r ^ 2 + 1) / 2) :=
  hill_t3 a r ha hr hrel

theorem hill_sommerville1  :
    ScaledLengths (1) (!₂[0, 0, 0] : Space) (!₂[1, 1, 1] : Space) (!₂[1, -1, 1] : Space) (!₂[0, 0, 2] : Space)
      (√3) (√3) (2) (2) (√3) (√3) :=
  hill_s1

theorem hill_ABOD_sommerville2  :
    ScaledLengths (1) (!₂[1, 1, 1] : Space) (!₂[0, 0, 0] : Space) (!₂[0, 0, 1] : Space) (!₂[1, -1, 1] : Space)
      (√3) (√2) (2) (1) (√3) (√2) :=
  hill_s2

theorem hill_MABD_sommerville4  :
    ScaledLengths (1) (!₂[1/2, 0, 1] : Space) (!₂[1, 1, 1] : Space) (!₂[0, 0, 0] : Space) (!₂[1, -1, 1] : Space)
      (√5 / 2) (√5 / 2) (√5 / 2) (√3) (2) (√3) :=
  hill_s4

theorem edmonds_three_halves :
    ScaledLengths (1) (!₂[1/2, 0, √10/8] : Space) (!₂[-1/4, √5/4, -√10/8] : Space) (!₂[1/4, -√5/4, -√10/8] : Space) (!₂[-1/2, 0, √10/8] : Space) (√(3 / 2)) 1 1 (√(3 / 2)) 1 (√(3 / 2)) ∧
      2 * dihedral (!₂[1/2, 0, √10/8] : Space) (!₂[-1/4, √5/4, -√10/8] : Space) (!₂[1/4, -√5/4, -√10/8] : Space) (!₂[-1/2, 0, √10/8] : Space) + 3 * dihedral (!₂[-1/4, √5/4, -√10/8] : Space) (!₂[1/4, -√5/4, -√10/8] : Space) (!₂[1/2, 0, √10/8] : Space) (!₂[-1/2, 0, √10/8] : Space) = 2 * π ∧
      2 * dihedral (!₂[1/2, 0, √10/8] : Space) (!₂[1/4, -√5/4, -√10/8] : Space) (!₂[-1/4, √5/4, -√10/8] : Space) (!₂[-1/2, 0, √10/8] : Space) + 3 * dihedral (!₂[1/2, 0, √10/8] : Space) (!₂[-1/2, 0, √10/8] : Space) (!₂[-1/4, √5/4, -√10/8] : Space) (!₂[1/4, -√5/4, -√10/8] : Space) < 2 * π :=
  edm_e32_all

theorem edmonds_two_thirds :
    ScaledLengths (√5 / 3) (!₂[0, 0, 0] : Space) (!₂[1, 0, √5/5] : Space) (!₂[1/2, √3/2, 2*√5/5] : Space) (!₂[0, 0, 3*√5/5] : Space) (√(2 / 3)) 1 1 (√(2 / 3)) 1 (√(2 / 3)) ∧
      2 * dihedral (!₂[0, 0, 0] : Space) (!₂[1/2, √3/2, 2*√5/5] : Space) (!₂[1, 0, √5/5] : Space) (!₂[0, 0, 3*√5/5] : Space) + 3 * dihedral (!₂[0, 0, 0] : Space) (!₂[0, 0, 3*√5/5] : Space) (!₂[1, 0, √5/5] : Space) (!₂[1/2, √3/2, 2*√5/5] : Space) = 2 * π ∧
      2 * dihedral (!₂[0, 0, 0] : Space) (!₂[1, 0, √5/5] : Space) (!₂[1/2, √3/2, 2*√5/5] : Space) (!₂[0, 0, 3*√5/5] : Space) + 3 * dihedral (!₂[1, 0, √5/5] : Space) (!₂[1/2, √3/2, 2*√5/5] : Space) (!₂[0, 0, 0] : Space) (!₂[0, 0, 3*√5/5] : Space) < 2 * π :=
  edm_e23_all

end GoldbergRevisited
