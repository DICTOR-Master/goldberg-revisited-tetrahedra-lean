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
public import GoldbergRevisited.TetraParts
public import GoldbergRevisited.TetraSym
public import GoldbergRevisited.TetraCongr
public import GoldbergRevisited.TetraSame
public import GoldbergRevisited.TetraDehnInv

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
`BD = 90° + φ`: exchanged for `φ > 0` (the cell that defines `φ` is cut off in the copy read; `sin φ = √3/6` is the value of Table II at `α = π/3`). The six angles of `T₂` sum to `7π/3`; `T₂` is the member `α = π/3` (`a² = 1/8`, scale `2√6/3`) of Goldberg's third family, where his Table II prints the sum
`7π/3 - α = 2π` and `goldbergTetra3_dihedralSum` gives `8π/3 - α = 7π/3`; that `T₂` is this member is read from the
lengths of `goldbergTetra3_table` and `baumgartnerT2_table`, and is the compared statement
`goldbergTetra3_member_baumgartnerT2`.

**The printed values of Hill, Sommerville and Edmonds.** Hill's printed dihedral angles of his three types
(`DihedralRow`), his `cos CAD`, his footnote formula for a dihedral angle (`triArea` is the area of a triangle), his
`BCDH`, his figures of Art. 9, `APOC`, and his volume `(1/3) r² √(3 - r²)` of the first type; Sommerville's solid
angles (`cornerExcess`: the sum of the three dihedral angles at a corner minus `π`) and his prism relations;
Edmonds's Proposition 5.1; Goldberg's prism tetrahedra, special members, halves, quarters and volumes. All hold as
printed.

**Congruence.** Six lengths in a vertex order fix a tetrahedron up to an isometry of space
(`congruent_of_six_lengths`, `similar_of_scaled_lengths`), a congruence of tetrahedra carries corners to corners
(`congruence_carries_corners`), and an isometry multiplies the determinant of the edge vectors by its own determinant
(`congruence_determinant`), so for corners not in one plane the signs tell a direct congruence from a mirror image; the identifications, "in no family", "unsymmetric", Hill's mirror images,
Goldberg's screw and the half-turn are stated as congruences of sets.

**The Dehn invariants.** `dehnInvariant P`, defined from the set `P` alone, is zero for every member of the three
families and for the five tetrahedra of Table I.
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

theorem hill_first_type_angles (a r : ℝ) (ha : 0 < a) (hr : 0 < r) (hrel : 4 * r ^ 2 * a ^ 2 = 3 - r ^ 2) :
    DihedralRow (!₂[0, 0, 0] : Space) (!₂[1, 0, a] : Space) (!₂[0, 0, 3*a] : Space) (!₂[1/2, √3/2, 2*a] : Space)
      (Real.arccos (√(3 - r ^ 2) / 2)) (π / 3) (π / 2) (π / 2) (Real.arccos ((r ^ 2 - 1) / 2)) (Real.arccos (√(3 - r ^ 2) / 2)) :=
  hill_t1_angles a r ha hr hrel

theorem hill_second_type_angles (a r : ℝ) (ha : 0 < a) (hr : 0 < r) (hrel : 4 * r ^ 2 * a ^ 2 = 3 - r ^ 2) :
    DihedralRow (!₂[1, 0, a] : Space) (!₂[1/2, √3/2, 2*a] : Space) (!₂[0, 0, 3*a/2] : Space) (!₂[0, 0, 0] : Space)
      (Real.arccos (√(1 + r ^ 2) / 2)) (Real.arccos (-(√(3 - r ^ 2) / (2 * √(1 + r ^ 2))))) (Real.arccos (√(3 - r ^ 2) / 2)) (Real.arccos (√(3 - r ^ 2) / (2 * √(1 + r ^ 2)))) (π / 2) (π / 3) :=
  hill_t2_angles a r ha hr hrel

theorem hill_third_type_angles (a r : ℝ) (ha : 0 < a) (hr : 0 < r) (hrel : 4 * r ^ 2 * a ^ 2 = 3 - r ^ 2) :
    DihedralRow (!₂[0, 0, 0] : Space) (!₂[0, 0, 3*a] : Space) (!₂[3/4, √3/4, 3*a/2] : Space) (!₂[1, 0, a] : Space)
      (π / 6) (Real.arccos (-(√(3 - r ^ 2) / (2 * √3)))) (Real.arccos (√(3 - r ^ 2) / 2)) (Real.arccos (√(3 - r ^ 2) / (2 * √3))) (π / 2) (Real.arccos ((r ^ 2 - 1) / 2)) :=
  hill_t3_angles a r ha hr hrel

theorem hill_cos_CAD (a r : ℝ) (ha : 0 < a) (hr : 0 < r) (hrel : 4 * r ^ 2 * a ^ 2 = 3 - r ^ 2) :
    Real.cos (InnerProductGeometry.angle ((!₂[0, 0, 3*a] : Space) - !₂[0, 0, 0]) ((!₂[1/2, √3/2, 2*a] : Space) - !₂[0, 0, 0])) =
      √(3 - r ^ 2) / √3 :=
  hill_cosCAD' a r ha hr hrel

theorem hill_footnote_formula (A B C D : Space) (h1 : 0 < triArea B C A) (h2 : 0 < triArea B C D) :
    Real.cos (dihedral B C A D) =
      ((dist A C ^ 2 - dist A B ^ 2) * (dist B D ^ 2 - dist D C ^ 2) +
        dist B C ^ 2 * (dist A C ^ 2 + dist A B ^ 2 + dist B D ^ 2 + dist D C ^ 2 - dist B C ^ 2 - 2 * dist A D ^ 2)) /
        (16 * triArea B C A * triArea B C D) :=
  hill_dihedral_formula' A B C D h1 h2

theorem edmonds_prop_5_1 (A B C D : Space) (p q : ℝ) (hp : 0 < p) (hq : 0 < q) (h1 : q < 2 * p) (h2 : p < 2 * q)
    (hAB : dist A B = p) (hBC : dist B C = p) (hCD : dist C D = p) (hCA : dist C A = q) (hAD : dist A D = q)
    (hDB : dist D B = q) :
    Real.cos (dihedral C A B D) = q * (3 * p ^ 2 - 2 * q ^ 2) / (p * √((4 * p ^ 2 - q ^ 2) * (4 * q ^ 2 - p ^ 2))) ∧
      Real.cos (dihedral B D C A) = q * (3 * p ^ 2 - 2 * q ^ 2) / (p * √((4 * p ^ 2 - q ^ 2) * (4 * q ^ 2 - p ^ 2))) ∧
      Real.cos (dihedral A B C D) = p * (3 * q ^ 2 - 2 * p ^ 2) / (q * √((4 * p ^ 2 - q ^ 2) * (4 * q ^ 2 - p ^ 2))) ∧
      Real.cos (dihedral D C B A) = p * (3 * q ^ 2 - 2 * p ^ 2) / (q * √((4 * p ^ 2 - q ^ 2) * (4 * q ^ 2 - p ^ 2))) ∧
      Real.cos (dihedral B C A D) = ((p ^ 2 - q ^ 2) ^ 2 + p ^ 4) / (q ^ 2 * (4 * p ^ 2 - q ^ 2)) ∧
      Real.cos (dihedral A D B C) = ((p ^ 2 - q ^ 2) ^ 2 + q ^ 4) / (p ^ 2 * (4 * q ^ 2 - p ^ 2)) :=
  edmonds_formulas A B C D p q hp hq h1 h2 hAB hBC hCD hCA hAD hDB

theorem sommerville1_solidAngles :
    cornerExcess (!₂[0, 0, 0] : Space) (!₂[1, 1, 1] : Space) (!₂[1, -1, 1] : Space) (!₂[0, 0, 2] : Space) = 4 * π / 24 ∧
      cornerExcess (!₂[1, 1, 1] : Space) (!₂[0, 0, 0] : Space) (!₂[1, -1, 1] : Space) (!₂[0, 0, 2] : Space) = 4 * π / 24 ∧
      cornerExcess (!₂[1, -1, 1] : Space) (!₂[0, 0, 0] : Space) (!₂[1, 1, 1] : Space) (!₂[0, 0, 2] : Space) = 4 * π / 24 ∧
      cornerExcess (!₂[0, 0, 2] : Space) (!₂[0, 0, 0] : Space) (!₂[1, 1, 1] : Space) (!₂[1, -1, 1] : Space) = 4 * π / 24 :=
  so1_excess

theorem sommerville2_solidAngles :
    cornerExcess (!₂[1, 1, 1] : Space) (!₂[0, 0, 0] : Space) (!₂[0, 0, 1] : Space) (!₂[1, -1, 1] : Space) = 4 * π / 48 ∧
      cornerExcess (!₂[0, 0, 0] : Space) (!₂[1, 1, 1] : Space) (!₂[0, 0, 1] : Space) (!₂[1, -1, 1] : Space) = 4 * π / 24 ∧
      cornerExcess (!₂[0, 0, 1] : Space) (!₂[1, 1, 1] : Space) (!₂[0, 0, 0] : Space) (!₂[1, -1, 1] : Space) = 4 * π / 8 ∧
      cornerExcess (!₂[1, -1, 1] : Space) (!₂[1, 1, 1] : Space) (!₂[0, 0, 0] : Space) (!₂[0, 0, 1] : Space) = 4 * π / 48 :=
  so2_excess

theorem sommerville2_rightAngles :
    InnerProductGeometry.angle ((!₂[1, 1, 1] : Space) - (!₂[0, 0, 1] : Space)) ((!₂[0, 0, 0] : Space) - (!₂[0, 0, 1] : Space)) = π / 2 ∧
      InnerProductGeometry.angle ((!₂[1, 1, 1] : Space) - (!₂[0, 0, 1] : Space)) ((!₂[1, -1, 1] : Space) - (!₂[0, 0, 1] : Space)) = π / 2 ∧
      InnerProductGeometry.angle ((!₂[0, 0, 0] : Space) - (!₂[0, 0, 1] : Space)) ((!₂[1, -1, 1] : Space) - (!₂[0, 0, 1] : Space)) = π / 2 :=
  so2_right

theorem sommerville_prism_relations (p q : ℝ) :
    3 * ((p ^ 2 + 4 * q ^ 2) - (p ^ 2 + q ^ 2)) = (3 * q) ^ 2 ∧ (2 * √2 * q) ^ 2 + q ^ 2 = (3 * q) ^ 2 ∧
      3 * (2 : ℝ) ^ 2 = 4 * √3 ^ 2 :=
  so_prism p q

theorem sommerville2_in_no_family (a k : ℝ) (τ : Equiv.Perm (Fin 4)) :
    (¬ ∀ i j : Fin 4, k * dist (![(!₂[0, 0, 0] : Space), (!₂[1, 0, a] : Space), (!₂[1/2, √3/2, 2*a] : Space), (!₂[0, 0, 3*a] : Space)] i) (![(!₂[0, 0, 0] : Space), (!₂[1, 0, a] : Space), (!₂[1/2, √3/2, 2*a] : Space), (!₂[0, 0, 3*a] : Space)] j) =
      dist (![(!₂[1, 1, 1] : Space), (!₂[0, 0, 0] : Space), (!₂[0, 0, 1] : Space), (!₂[1, -1, 1] : Space)] (τ i)) (![(!₂[1, 1, 1] : Space), (!₂[0, 0, 0] : Space), (!₂[0, 0, 1] : Space), (!₂[1, -1, 1] : Space)] (τ j))) ∧
    (¬ ∀ i j : Fin 4, k * dist (![(!₂[0, 0, 0] : Space), (!₂[1, 0, a] : Space), (!₂[1/2, √3/2, 2*a] : Space), (!₂[0, 0, 3*a/2] : Space)] i) (![(!₂[0, 0, 0] : Space), (!₂[1, 0, a] : Space), (!₂[1/2, √3/2, 2*a] : Space), (!₂[0, 0, 3*a/2] : Space)] j) =
      dist (![(!₂[1, 1, 1] : Space), (!₂[0, 0, 0] : Space), (!₂[0, 0, 1] : Space), (!₂[1, -1, 1] : Space)] (τ i)) (![(!₂[1, 1, 1] : Space), (!₂[0, 0, 0] : Space), (!₂[0, 0, 1] : Space), (!₂[1, -1, 1] : Space)] (τ j))) ∧
    (¬ ∀ i j : Fin 4, k * dist (![(!₂[0, 0, 0] : Space), (!₂[1, 0, a] : Space), (!₂[0, 0, 3*a] : Space), (!₂[3/4, √3/4, 3*a/2] : Space)] i) (![(!₂[0, 0, 0] : Space), (!₂[1, 0, a] : Space), (!₂[0, 0, 3*a] : Space), (!₂[3/4, √3/4, 3*a/2] : Space)] j) =
      dist (![(!₂[1, 1, 1] : Space), (!₂[0, 0, 0] : Space), (!₂[0, 0, 1] : Space), (!₂[1, -1, 1] : Space)] (τ i)) (![(!₂[1, 1, 1] : Space), (!₂[0, 0, 0] : Space), (!₂[0, 0, 1] : Space), (!₂[1, -1, 1] : Space)] (τ j))) :=
  s2_no_family a k τ

theorem sommerville4_in_no_family (a k : ℝ) (τ : Equiv.Perm (Fin 4)) :
    (¬ ∀ i j : Fin 4, k * dist (![(!₂[0, 0, 0] : Space), (!₂[1, 0, a] : Space), (!₂[1/2, √3/2, 2*a] : Space), (!₂[0, 0, 3*a] : Space)] i) (![(!₂[0, 0, 0] : Space), (!₂[1, 0, a] : Space), (!₂[1/2, √3/2, 2*a] : Space), (!₂[0, 0, 3*a] : Space)] j) =
      dist (![(!₂[0, 0, 0] : Space), (!₂[1, 1, 1] : Space), (!₂[1, -1, 1] : Space), (!₂[1/2, 0, 1] : Space)] (τ i)) (![(!₂[0, 0, 0] : Space), (!₂[1, 1, 1] : Space), (!₂[1, -1, 1] : Space), (!₂[1/2, 0, 1] : Space)] (τ j))) ∧
    (¬ ∀ i j : Fin 4, k * dist (![(!₂[0, 0, 0] : Space), (!₂[1, 0, a] : Space), (!₂[1/2, √3/2, 2*a] : Space), (!₂[0, 0, 3*a/2] : Space)] i) (![(!₂[0, 0, 0] : Space), (!₂[1, 0, a] : Space), (!₂[1/2, √3/2, 2*a] : Space), (!₂[0, 0, 3*a/2] : Space)] j) =
      dist (![(!₂[0, 0, 0] : Space), (!₂[1, 1, 1] : Space), (!₂[1, -1, 1] : Space), (!₂[1/2, 0, 1] : Space)] (τ i)) (![(!₂[0, 0, 0] : Space), (!₂[1, 1, 1] : Space), (!₂[1, -1, 1] : Space), (!₂[1/2, 0, 1] : Space)] (τ j))) ∧
    (¬ ∀ i j : Fin 4, k * dist (![(!₂[0, 0, 0] : Space), (!₂[1, 0, a] : Space), (!₂[0, 0, 3*a] : Space), (!₂[3/4, √3/4, 3*a/2] : Space)] i) (![(!₂[0, 0, 0] : Space), (!₂[1, 0, a] : Space), (!₂[0, 0, 3*a] : Space), (!₂[3/4, √3/4, 3*a/2] : Space)] j) =
      dist (![(!₂[0, 0, 0] : Space), (!₂[1, 1, 1] : Space), (!₂[1, -1, 1] : Space), (!₂[1/2, 0, 1] : Space)] (τ i)) (![(!₂[0, 0, 0] : Space), (!₂[1, 1, 1] : Space), (!₂[1, -1, 1] : Space), (!₂[1/2, 0, 1] : Space)] (τ j))) :=
  s4_no_family a k τ

theorem baumgartnerT2_no_symmetry (τ : Equiv.Perm (Fin 4))
    (h : ∀ i j : Fin 4, dist (![(!₂[1, 1, 1] : Space), (!₂[0, 0, 0] : Space), (!₂[0, 0, 2] : Space), (!₂[1/2, -1/2, 3/2] : Space)] (τ i)) (![(!₂[1, 1, 1] : Space), (!₂[0, 0, 0] : Space), (!₂[0, 0, 2] : Space), (!₂[1/2, -1/2, 3/2] : Space)] (τ j)) = dist (![(!₂[1, 1, 1] : Space), (!₂[0, 0, 0] : Space), (!₂[0, 0, 2] : Space), (!₂[1/2, -1/2, 3/2] : Space)] i) (![(!₂[1, 1, 1] : Space), (!₂[0, 0, 0] : Space), (!₂[0, 0, 2] : Space), (!₂[1/2, -1/2, 3/2] : Space)] j)) :
    τ = 1 :=
  t2_no_sym τ h

theorem goldberg_prism_tetrahedra (a : ℝ) (ha : 0 < a) :
    ScaledLengths (1) (!₂[1, 0, a] : Space) (!₂[1/2, √3/2, 2*a] : Space) (!₂[0, 0, 3*a] : Space) (!₂[1, 0, 4*a] : Space) (√(1 + a ^ 2)) (√(1 + 4 * a ^ 2)) (3 * a) (√(1 + a ^ 2)) (√(1 + 4 * a ^ 2)) (√(1 + a ^ 2)) ∧
      ScaledLengths (1) (!₂[1/2, √3/2, 2*a] : Space) (!₂[0, 0, 3*a] : Space) (!₂[1, 0, 4*a] : Space) (!₂[1/2, √3/2, 5*a] : Space) (√(1 + a ^ 2)) (√(1 + 4 * a ^ 2)) (3 * a) (√(1 + a ^ 2)) (√(1 + 4 * a ^ 2)) (√(1 + a ^ 2)) :=
  ⟨prism_BCDE a ha, prism_CDEF a ha⟩

theorem goldbergTetra1_member_sommerville1  :
    ScaledLengths (2 * √6 / 3) (!₂[0, 0, 0] : Space) (!₂[1, 0, √2/4] : Space) (!₂[0, 0, 3*√2/4] : Space) (!₂[1/2, √3/2, √2/2] : Space) (√3) (√3) (2) (2) (√3) (√3) :=
  member_g1_s1

theorem goldbergTetra2_member_sommerville3  :
    ScaledLengths (2 * √6 / 3) (!₂[0, 0, 0] : Space) (!₂[0, 0, 3*√2/4] : Space) (!₂[1/2, √3/2, √2] : Space) (!₂[1, 0, √2/2] : Space) (√3) (2 * √2) (2) (√3) (√3) (2) :=
  member_g2_s3

theorem goldbergTetra2_member_baumgartnerT2  :
    ScaledLengths (2 * √6 / 3) (!₂[1, 0, √2/4] : Space) (!₂[1/2, √3/2, √2/2] : Space) (!₂[0, 0, 0] : Space) (!₂[0, 0, 3*√2/8] : Space) (√3) (√3) (√11 / 2) (2) (√11 / 2) (√3 / 2) :=
  member_g2_t2

theorem goldbergTetra3_member_baumgartnerT2  :
    ScaledLengths (2 * √6 / 3) (!₂[0, 0, 0] : Space) (!₂[0, 0, 3*√2/4] : Space) (!₂[1, 0, √2/4] : Space) (!₂[3/4, √3/4, 3*√2/8] : Space) (√3) (√3) (√11 / 2) (2) (√11 / 2) (√3 / 2) :=
  member_g3_t2

theorem sommerville2_halves  :
    ScaledLengths (1) (!₂[0, 0, 0] : Space) (!₂[0, 0, 1] : Space) (!₂[1, 1, 1] : Space) (!₂[1, -1, 1] : Space) (1) (√3) (√3) (√2) (√2) (2) ∧
      ScaledLengths (1) (!₂[0, 0, 2] : Space) (!₂[0, 0, 1] : Space) (!₂[1, 1, 1] : Space) (!₂[1, -1, 1] : Space) (1) (√3) (√3) (√2) (√2) (2) ∧
      ScaledLengths (1) (!₂[0, 0, 0] : Space) (!₂[0, 0, 1] : Space) (!₂[-1, -1, 1] : Space) (!₂[1, -1, 1] : Space) (1) (√3) (√3) (√2) (√2) (2) :=
  ⟨part_s2_a, part_s2_b, part_s2_c⟩

theorem sommerville4_quarters  :
    ScaledLengths (1) (!₂[1/2, 0, 1] : Space) (!₂[0, 0, 0] : Space) (!₂[1, 1, 1] : Space) (!₂[1, -1, 1] : Space) (√5 / 2) (√5 / 2) (√5 / 2) (√3) (√3) (2) ∧
      ScaledLengths (1) (!₂[1/2, 0, 1] : Space) (!₂[0, 0, 2] : Space) (!₂[1, 1, 1] : Space) (!₂[1, -1, 1] : Space) (√5 / 2) (√5 / 2) (√5 / 2) (√3) (√3) (2) ∧
      ScaledLengths (1) (!₂[1/2, 0, 1] : Space) (!₂[1, 1, 1] : Space) (!₂[0, 0, 0] : Space) (!₂[0, 0, 2] : Space) (√5 / 2) (√5 / 2) (√5 / 2) (√3) (√3) (2) ∧
      ScaledLengths (1) (!₂[1/2, 0, 1] : Space) (!₂[1, -1, 1] : Space) (!₂[0, 0, 0] : Space) (!₂[0, 0, 2] : Space) (√5 / 2) (√5 / 2) (√5 / 2) (√3) (√3) (2) :=
  ⟨part_s4_a, part_s4_b, part_s4_c, part_s4_d⟩

theorem baumgartnerT2_halves  :
    ScaledLengths (1) (!₂[0, 0, 0] : Space) (!₂[1, 1, 1] : Space) (!₂[1/2, -1/2, 3/2] : Space) (!₂[0, 0, 2] : Space) (√3) (√11 / 2) (2) (√11 / 2) (√3) (√3 / 2) ∧
      ScaledLengths (1) (!₂[1, 1, 1] : Space) (!₂[0, 0, 0] : Space) (!₂[1/2, -1/2, 3/2] : Space) (!₂[1, -1, 1] : Space) (√3) (√11 / 2) (2) (√11 / 2) (√3) (√3 / 2) :=
  ⟨part_t2_a, part_t2_b⟩

theorem hill_BCDH (a r R : ℝ) (ha : 0 < a) (hr : 0 < r) (hR : 0 < R) (hrel : 4 * r ^ 2 * a ^ 2 = 3 - r ^ 2) (hRr : R ^ 2 * (4 - r ^ 2) = r ^ 2) :
    ScaledLengths (2 * r / √3) (!₂[1, 0, a] : Space) (!₂[1/2, √3/2, -a] : Space) (!₂[0, 0, 3*a] : Space) (!₂[1/2, √3/2, 2*a] : Space) (2) (2) (√(r ^ 2 + 1)) (2 * √(4 - r ^ 2)) (√(9 - 3 * r ^ 2)) (√(r ^ 2 + 1)) ∧
      ScaledLengths (2 * R / √3) (!₂[1, 0, a] : Space) (!₂[1/2, √3/2, -a] : Space) (!₂[0, 0, 3*a] : Space) (!₂[1/2, √3/2, 2*a] : Space) (√(R ^ 2 + 1)) (√(R ^ 2 + 1)) (√(5 * R ^ 2 + 1) / 2) (2) (√(9 - 3 * R ^ 2) / 2) (√(5 * R ^ 2 + 1) / 2) :=
  ⟨hill_bcdh a r ha hr hrel, hill_bcdh2 a R ha hR (hill_bcdh_rel hr hrel hRr)⟩

theorem hill_APOC (a r : ℝ) (ha : 0 < a) (hr : 0 < r) (hrel : 4 * r ^ 2 * a ^ 2 = 3 - r ^ 2) :
    ScaledLengths (2 * r / √3) (!₂[0, 0, 0] : Space) (!₂[1/2, 0, 2*a] : Space) (!₂[1/4, √3/4, a] : Space) (!₂[0, 0, 3*a] : Space) (√(4 - r ^ 2)) (1) (√(9 - 3 * r ^ 2)) (1) (1) (√(4 - r ^ 2)) ∧
      2 * r / √3 * dist (!₂[1/2, 0, 2*a] : Space) (!₂[1/2, √3/2, 2*a] : Space) = r ∧
      2 * r / √3 * dist (!₂[1/4, √3/4, a] : Space) (!₂[1, 0, a] : Space) = r :=
  ⟨hill_apoc a r ha hr hrel, hill_apoc_PD a r ha hr hrel, hill_apoc_OB a r ha hr hrel⟩

theorem hill_ABEO  :
    ScaledLengths (1) (!₂[0, 0, 0] : Space) (!₂[1, 1, 1] : Space) (!₂[0, 0, 1] : Space) (!₂[1, 0, 1] : Space) (√3) (1) (√2) (√2) (1) (1) ∧
      ScaledLengths (1) (!₂[0, 0, 2] : Space) (!₂[1, 1, 1] : Space) (!₂[0, 0, 1] : Space) (!₂[1, 0, 1] : Space) (√3) (1) (√2) (√2) (1) (1) ∧
      ScaledLengths (√2) (!₂[0, 0, 0] : Space) (!₂[0, 0, 1] : Space) (!₂[1, 1, 1] : Space) (!₂[1, 0, 1] : Space) (√2) (√6) (2) (2) (√2) (√2) :=
  ⟨hill_abeo_a, hill_abeo_b, hill_abeo_c⟩

theorem hill_MPDB  :
    1 * dist (!₂[1/2, 0, 1] : Space) (!₂[0, 0, 0] : Space) = √5 / 2 ∧
      1 * dist (!₂[1/2, 0, 1] : Space) (!₂[1, 1, 1] : Space) = √5 / 2 ∧
      1 * dist (!₂[1/2, 0, 1] : Space) (!₂[1, -1, 1] : Space) = √5 / 2 ∧
      1 * dist (!₂[1/2, 0, 1] : Space) (!₂[0, 0, 2] : Space) = √5 / 2 ∧
      ScaledLengths (1) (!₂[1/2, 0, 1] : Space) (!₂[0, 0, 1] : Space) (!₂[0, 0, 2] : Space) (!₂[1, 1, 1] : Space) (1 / 2) (√5 / 2) (√5 / 2) (1) (√2) (√3) ∧
      ScaledLengths (1) (!₂[1/2, 0, 1] : Space) (!₂[0, 0, 1] : Space) (!₂[0, 0, 0] : Space) (!₂[1, 1, 1] : Space) (1 / 2) (√5 / 2) (√5 / 2) (1) (√2) (√3) ∧
      ScaledLengths (√2) (!₂[0, 0, 2] : Space) (!₂[1, 1, 1] : Space) (!₂[1/2, 0, 1] : Space) (!₂[0, 0, 1] : Space) (√6) (√10 / 2) (√2) (√10 / 2) (2) (√2 / 2) :=
  ⟨hill_M_A, hill_M_B, hill_M_C, hill_M_D, hill_mpdb_a, hill_mpdb_b, hill_mpdb_c⟩

theorem hill_circle_ABD  :
    1 * dist (!₂[1/4, 1/4, 1] : Space) (!₂[0, 0, 0] : Space) = 3 * √2 / 4 ∧
      1 * dist (!₂[1/4, 1/4, 1] : Space) (!₂[1, 1, 1] : Space) = 3 * √2 / 4 ∧
      1 * dist (!₂[1/4, 1/4, 1] : Space) (!₂[0, 0, 2] : Space) = 3 * √2 / 4 ∧
      (!₂[1/4, 1/4, 1] : Space) = (1 / 4 : ℝ) • (!₂[1, 1, 1] : Space) + (3 / 8 : ℝ) • (!₂[0, 0, 2] : Space) :=
  ⟨hill_X_A, hill_X_B, hill_X_D, hill_X_plane⟩

theorem goldbergFamilies_volume (a : ℝ) (ha : 0 < a) :
    MeasureTheory.volume (goldbergTetra1 a) = ENNReal.ofReal (√3 * a / 4) ∧
      MeasureTheory.volume (goldbergTetra2 a) = ENNReal.ofReal (√3 * a / 8) ∧
      MeasureTheory.volume (goldbergTetra3 a) = ENNReal.ofReal (√3 * a / 8) :=
  ⟨vol_g1 a ha, vol_g2 a ha, vol_g3 a ha⟩

theorem tableI_volume  :
    MeasureTheory.volume sommerville1 = ENNReal.ofReal (2 / 3) ∧
      MeasureTheory.volume sommerville2 = ENNReal.ofReal (1 / 3) ∧
      MeasureTheory.volume sommerville3 = ENNReal.ofReal (2 / 3) ∧
      MeasureTheory.volume sommerville4 = ENNReal.ofReal (1 / 6) ∧
      MeasureTheory.volume baumgartnerT2 = ENNReal.ofReal (1 / 3) :=
  ⟨vol_sommerville1, vol_sommerville2, vol_sommerville3, vol_sommerville4, vol_baumgartnerT2⟩

theorem hill_first_type_volume (r : ℝ) (hr : 0 < r) (hr3 : r ^ 2 < 3) :
    ScaledLengths (1) (!₂[0, 0, 0] : Space) (!₂[2*r*√3/3, 0, √3*√(3 - r ^ 2)/3] : Space) (!₂[0, 0, √3*√(3 - r ^ 2)] : Space) (!₂[r*√3/3, r, 2*√3*√(3 - r ^ 2)/3] : Space) (√(r ^ 2 + 1)) (√(9 - 3 * r ^ 2)) (2) (2) (√(r ^ 2 + 1)) (√(r ^ 2 + 1)) ∧
      MeasureTheory.volume (convexHull ℝ {(!₂[0, 0, 0] : Space), (!₂[2*r*√3/3, 0, √3*√(3 - r ^ 2)/3] : Space), (!₂[0, 0, √3*√(3 - r ^ 2)] : Space), (!₂[r*√3/3, r, 2*√3*√(3 - r ^ 2)/3] : Space)}) = ENNReal.ofReal (r ^ 2 * √(3 - r ^ 2) / 3) :=
  ⟨hill_unit r hr hr3, hill_unit_vol r hr hr3⟩

theorem congruent_of_six_lengths (A B C D A' B' C' D' : Space) (hAB : dist A B = dist A' B') (hAC : dist A C = dist A' C') (hAD : dist A D = dist A' D') (hBC : dist B C = dist B' C') (hBD : dist B D = dist B' D') (hCD : dist C D = dist C' D') :
    ∃ g : Space ≃ᵃⁱ[ℝ] Space, g A = A' ∧ g B = B' ∧ g C = C' ∧ g D = D' ∧
      g '' convexHull ℝ {A, B, C, D} = convexHull ℝ {A', B', C', D'} :=
  congr_of_lengths A B C D A' B' C' D' hAB hAC hAD hBC hBD hCD

theorem similar_of_scaled_lengths (k : ℝ) (hk : 0 ≤ k) (A B C D : Space) (lAB lAC lAD lBC lBD lCD : ℝ)
    (h : ScaledLengths k A B C D lAB lAC lAD lBC lBD lCD) (A' B' C' D' : Space)
    (hAB : dist A' B' = lAB) (hAC : dist A' C' = lAC) (hAD : dist A' D' = lAD) (hBC : dist B' C' = lBC)
    (hBD : dist B' D' = lBD) (hCD : dist C' D' = lCD) :
    ∃ g : Space ≃ᵃⁱ[ℝ] Space, g (k • A) = A' ∧ g (k • B) = B' ∧ g (k • C) = C' ∧ g (k • D) = D' ∧
      g '' scaleSet k (convexHull ℝ {A, B, C, D}) = convexHull ℝ {A', B', C', D'} :=
  similar_of_lengths k hk A B C D lAB lAC lAD lBC lBD lCD h A' B' C' D' hAB hAC hAD hBC hBD hCD

theorem congruence_carries_corners (A B C D A' B' C' D' : Space) (g : Space ≃ᵃⁱ[ℝ] Space)
    (h : g '' convexHull ℝ {A, B, C, D} = convexHull ℝ {A', B', C', D'})
    (hv : MeasureTheory.volume (convexHull ℝ ({A', B', C', D'} : Set Space)) ≠ 0) :
    g '' {A, B, C, D} = {A', B', C', D'} :=
  corners_of_congr A B C D A' B' C' D' g h hv

theorem congruence_determinant (g : Space ≃ᵃⁱ[ℝ] Space) (A B C D : Space) :
    edgeDet (g A) (g B) (g C) (g D) = isoDet g * edgeDet A B C D :=
  edgeDet_iso g A B C D

theorem isometry_fixing_corners (g : Space ≃ᵃⁱ[ℝ] Space) (A B C D : Space) (hv : edgeDet A B C D ≠ 0)
    (hA : g A = A) (hB : g B = B) (hC : g C = C) (hD : g D = D) :
    g = AffineIsometryEquiv.refl ℝ Space :=
  iso_eq_refl g A B C D hv hA hB hC hD

theorem hill_halves_orientation :
    ((∃ g : Space ≃ᵃⁱ[ℝ] Space, isoDet g = -1 ∧ g '' convexHull ℝ {(!₂[0, 0, 0] : Space), (!₂[1, 1, 1] : Space), (!₂[0, 0, 1] : Space), (!₂[1, 0, 1] : Space)} = convexHull ℝ {(!₂[0, 0, 2] : Space), (!₂[1, 1, 1] : Space), (!₂[0, 0, 1] : Space), (!₂[1, 0, 1] : Space)}) ∧
      ∀ g : Space ≃ᵃⁱ[ℝ] Space, g '' convexHull ℝ {(!₂[0, 0, 0] : Space), (!₂[1, 1, 1] : Space), (!₂[0, 0, 1] : Space), (!₂[1, 0, 1] : Space)} = convexHull ℝ {(!₂[0, 0, 2] : Space), (!₂[1, 1, 1] : Space), (!₂[0, 0, 1] : Space), (!₂[1, 0, 1] : Space)} → isoDet g = -1) ∧
      ((∃ g : Space ≃ᵃⁱ[ℝ] Space, isoDet g = -1 ∧ g '' convexHull ℝ {(!₂[1/2, 0, 1] : Space), (!₂[0, 0, 1] : Space), (!₂[0, 0, 2] : Space), (!₂[1, 1, 1] : Space)} = convexHull ℝ {(!₂[1/2, 0, 1] : Space), (!₂[0, 0, 1] : Space), (!₂[0, 0, 0] : Space), (!₂[1, 1, 1] : Space)}) ∧
      ∀ g : Space ≃ᵃⁱ[ℝ] Space, g '' convexHull ℝ {(!₂[1/2, 0, 1] : Space), (!₂[0, 0, 1] : Space), (!₂[0, 0, 2] : Space), (!₂[1, 1, 1] : Space)} = convexHull ℝ {(!₂[1/2, 0, 1] : Space), (!₂[0, 0, 1] : Space), (!₂[0, 0, 0] : Space), (!₂[1, 1, 1] : Space)} → isoDet g = -1) :=
  ⟨⟨ex_hA, all_hA⟩, ⟨ex_hB, all_hB⟩⟩

theorem tableI_parts_orientation :
    ((∃ g : Space ≃ᵃⁱ[ℝ] Space, isoDet g = 1 ∧ g '' convexHull ℝ {(!₂[0, 0, 0] : Space), (!₂[0, 0, 1] : Space), (!₂[1, 1, 1] : Space), (!₂[1, -1, 1] : Space)} = convexHull ℝ {(!₂[0, 0, 2] : Space), (!₂[0, 0, 1] : Space), (!₂[1, 1, 1] : Space), (!₂[1, -1, 1] : Space)}) ∧
      ∃ g : Space ≃ᵃⁱ[ℝ] Space, isoDet g = -1 ∧ g '' convexHull ℝ {(!₂[0, 0, 0] : Space), (!₂[0, 0, 1] : Space), (!₂[1, 1, 1] : Space), (!₂[1, -1, 1] : Space)} = convexHull ℝ {(!₂[0, 0, 2] : Space), (!₂[0, 0, 1] : Space), (!₂[1, 1, 1] : Space), (!₂[1, -1, 1] : Space)}) ∧
      ((∃ g : Space ≃ᵃⁱ[ℝ] Space, isoDet g = 1 ∧ g '' convexHull ℝ {(!₂[0, 0, 0] : Space), (!₂[0, 0, 1] : Space), (!₂[1, 1, 1] : Space), (!₂[1, -1, 1] : Space)} = convexHull ℝ {(!₂[0, 0, 0] : Space), (!₂[0, 0, 1] : Space), (!₂[-1, -1, 1] : Space), (!₂[1, -1, 1] : Space)}) ∧
      ∃ g : Space ≃ᵃⁱ[ℝ] Space, isoDet g = -1 ∧ g '' convexHull ℝ {(!₂[0, 0, 0] : Space), (!₂[0, 0, 1] : Space), (!₂[1, 1, 1] : Space), (!₂[1, -1, 1] : Space)} = convexHull ℝ {(!₂[0, 0, 0] : Space), (!₂[0, 0, 1] : Space), (!₂[-1, -1, 1] : Space), (!₂[1, -1, 1] : Space)}) ∧
      ((∃ g : Space ≃ᵃⁱ[ℝ] Space, isoDet g = 1 ∧ g '' convexHull ℝ {(!₂[1/2, 0, 1] : Space), (!₂[0, 0, 0] : Space), (!₂[1, 1, 1] : Space), (!₂[1, -1, 1] : Space)} = convexHull ℝ {(!₂[1/2, 0, 1] : Space), (!₂[0, 0, 2] : Space), (!₂[1, 1, 1] : Space), (!₂[1, -1, 1] : Space)}) ∧
      ∃ g : Space ≃ᵃⁱ[ℝ] Space, isoDet g = -1 ∧ g '' convexHull ℝ {(!₂[1/2, 0, 1] : Space), (!₂[0, 0, 0] : Space), (!₂[1, 1, 1] : Space), (!₂[1, -1, 1] : Space)} = convexHull ℝ {(!₂[1/2, 0, 1] : Space), (!₂[0, 0, 2] : Space), (!₂[1, 1, 1] : Space), (!₂[1, -1, 1] : Space)}) ∧
      ((∃ g : Space ≃ᵃⁱ[ℝ] Space, isoDet g = 1 ∧ g '' convexHull ℝ {(!₂[1/2, 0, 1] : Space), (!₂[0, 0, 0] : Space), (!₂[1, 1, 1] : Space), (!₂[1, -1, 1] : Space)} = convexHull ℝ {(!₂[1/2, 0, 1] : Space), (!₂[1, 1, 1] : Space), (!₂[0, 0, 0] : Space), (!₂[0, 0, 2] : Space)}) ∧
      ∃ g : Space ≃ᵃⁱ[ℝ] Space, isoDet g = -1 ∧ g '' convexHull ℝ {(!₂[1/2, 0, 1] : Space), (!₂[0, 0, 0] : Space), (!₂[1, 1, 1] : Space), (!₂[1, -1, 1] : Space)} = convexHull ℝ {(!₂[1/2, 0, 1] : Space), (!₂[1, 1, 1] : Space), (!₂[0, 0, 0] : Space), (!₂[0, 0, 2] : Space)}) ∧
      ((∃ g : Space ≃ᵃⁱ[ℝ] Space, isoDet g = 1 ∧ g '' convexHull ℝ {(!₂[1/2, 0, 1] : Space), (!₂[0, 0, 0] : Space), (!₂[1, 1, 1] : Space), (!₂[1, -1, 1] : Space)} = convexHull ℝ {(!₂[1/2, 0, 1] : Space), (!₂[1, -1, 1] : Space), (!₂[0, 0, 0] : Space), (!₂[0, 0, 2] : Space)}) ∧
      ∃ g : Space ≃ᵃⁱ[ℝ] Space, isoDet g = -1 ∧ g '' convexHull ℝ {(!₂[1/2, 0, 1] : Space), (!₂[0, 0, 0] : Space), (!₂[1, 1, 1] : Space), (!₂[1, -1, 1] : Space)} = convexHull ℝ {(!₂[1/2, 0, 1] : Space), (!₂[1, -1, 1] : Space), (!₂[0, 0, 0] : Space), (!₂[0, 0, 2] : Space)}) ∧
      ((∃ g : Space ≃ᵃⁱ[ℝ] Space, isoDet g = 1 ∧ g '' convexHull ℝ {(!₂[0, 0, 0] : Space), (!₂[1, 1, 1] : Space), (!₂[1/2, -1/2, 3/2] : Space), (!₂[0, 0, 2] : Space)} = convexHull ℝ {(!₂[1, 1, 1] : Space), (!₂[0, 0, 0] : Space), (!₂[1/2, -1/2, 3/2] : Space), (!₂[1, -1, 1] : Space)}) ∧
      ∀ g : Space ≃ᵃⁱ[ℝ] Space, g '' convexHull ℝ {(!₂[0, 0, 0] : Space), (!₂[1, 1, 1] : Space), (!₂[1/2, -1/2, 3/2] : Space), (!₂[0, 0, 2] : Space)} = convexHull ℝ {(!₂[1, 1, 1] : Space), (!₂[0, 0, 0] : Space), (!₂[1/2, -1/2, 3/2] : Space), (!₂[1, -1, 1] : Space)} → isoDet g = 1) :=
  ⟨⟨exp_n2a, exm_n2a⟩, ⟨exp_n2b, exm_n2b⟩, ⟨exp_n4a, exm_n4a⟩, ⟨exp_n4b, exm_n4b⟩, ⟨exp_n4c, exm_n4c⟩, ⟨ex_t2h, all_t2h⟩⟩

theorem baumgartnerT2_symmetry_trivial (g : Space ≃ᵃⁱ[ℝ] Space) (h : g '' baumgartnerT2 = baumgartnerT2) :
    g = AffineIsometryEquiv.refl ℝ Space :=
  t2_sym_refl g h

theorem sommerville2_congruent_to_no_member (a k : ℝ) (hk : 0 < k) :
    ¬ CongruentSets (scaleSet k (goldbergTetra1 a)) sommerville2 ∧
      ¬ CongruentSets (scaleSet k (goldbergTetra2 a)) sommerville2 ∧
      ¬ CongruentSets (scaleSet k (goldbergTetra3 a)) sommerville2 :=
  ⟨s2_fam1_ncongr a k hk, s2_fam2_ncongr a k hk, s2_fam3_ncongr a k hk⟩

theorem sommerville4_congruent_to_no_member (a k : ℝ) (hk : 0 < k) :
    ¬ CongruentSets (scaleSet k (goldbergTetra1 a)) sommerville4 ∧
      ¬ CongruentSets (scaleSet k (goldbergTetra2 a)) sommerville4 ∧
      ¬ CongruentSets (scaleSet k (goldbergTetra3 a)) sommerville4 :=
  ⟨s4_fam1_ncongr a k hk, s4_fam2_ncongr a k hk, s4_fam3_ncongr a k hk⟩

theorem goldberg_screw (a : ℝ) (ha : 0 < a) :
    ∃ g : Space ≃ᵃⁱ[ℝ] Space, isoDet g = 1 ∧ g (!₂[0, 0, 0] : Space) = (!₂[1, 0, a] : Space) ∧ g (!₂[1, 0, a] : Space) = (!₂[1/2, √3/2, 2*a] : Space) ∧
      g (!₂[1/2, √3/2, 2*a] : Space) = (!₂[0, 0, 3*a] : Space) ∧ g (!₂[0, 0, 3*a] : Space) = (!₂[1, 0, 4*a] : Space) ∧ g (!₂[1, 0, 4*a] : Space) = (!₂[1/2, √3/2, 5*a] : Space) ∧
      ∀ z : ℝ, g (!₂[1/2, √3/6, z] : Space) = (!₂[1/2, √3/6, z + a] : Space) :=
  screw_exists a ha

theorem goldberg_halfTurn (a : ℝ) (ha : 0 < a) :
    ∃ g : Space ≃ᵃⁱ[ℝ] Space, isoDet g = 1 ∧ g (!₂[0, 0, 0] : Space) = (!₂[0, 0, 3*a] : Space) ∧ g (!₂[1, 0, a] : Space) = (!₂[1/2, √3/2, 2*a] : Space) ∧
      g (!₂[1/2, √3/2, 2*a] : Space) = (!₂[1, 0, a] : Space) ∧ g (!₂[0, 0, 3*a] : Space) = (!₂[0, 0, 0] : Space) ∧ g (!₂[0, 0, 3*a/2] : Space) = (!₂[0, 0, 3*a/2] : Space) ∧
      g (!₂[3/4, √3/4, 3*a/2] : Space) = (!₂[3/4, √3/4, 3*a/2] : Space) :=
  halfturn_exists a ha

theorem hill_first_type_congruent (a r : ℝ) (ha : 0 < a) (hr : 0 < r) (hrel : 4 * r ^ 2 * a ^ 2 = 3 - r ^ 2) (A B C D : Space)
    (hAB : dist A B = √(r ^ 2 + 1)) (hAC : dist A C = √(9 - 3 * r ^ 2)) (hAD : dist A D = 2) (hBC : dist B C = 2) (hBD : dist B D = √(r ^ 2 + 1)) (hCD : dist C D = √(r ^ 2 + 1)) :
    CongruentSets (scaleSet (2 * r / √3) (goldbergTetra1 a)) (convexHull ℝ {A, B, C, D}) :=
  hill_congr1 a r ha hr hrel A B C D hAB hAC hAD hBC hBD hCD

theorem hill_second_type_congruent (a r : ℝ) (ha : 0 < a) (hr : 0 < r) (hrel : 4 * r ^ 2 * a ^ 2 = 3 - r ^ 2) (A B C D : Space)
    (hAB : dist A B = √(r ^ 2 + 1)) (hAC : dist A C = √(5 * r ^ 2 + 1) / 2) (hAD : dist A D = √(r ^ 2 + 1)) (hBC : dist B C = √(5 * r ^ 2 + 1) / 2) (hBD : dist B D = 2) (hCD : dist C D = √(9 - 3 * r ^ 2) / 2) :
    CongruentSets (scaleSet (2 * r / √3) (goldbergTetra2 a)) (convexHull ℝ {A, B, C, D}) :=
  hill_congr2 a r ha hr hrel A B C D hAB hAC hAD hBC hBD hCD

theorem hill_third_type_congruent (a r : ℝ) (ha : 0 < a) (hr : 0 < r) (hrel : 4 * r ^ 2 * a ^ 2 = 3 - r ^ 2) (A B C D : Space)
    (hAB : dist A B = √(9 - 3 * r ^ 2)) (hAC : dist A C = √(r ^ 2 + 9) / 2) (hAD : dist A D = √(r ^ 2 + 1)) (hBC : dist B C = √(r ^ 2 + 9) / 2) (hBD : dist B D = 2) (hCD : dist C D = √(r ^ 2 + 1) / 2) :
    CongruentSets (scaleSet (2 * r / √3) (goldbergTetra3 a)) (convexHull ℝ {A, B, C, D}) :=
  hill_congr3 a r ha hr hrel A B C D hAB hAC hAD hBC hBD hCD

theorem specialMembers_congruent :
    CongruentSets (scaleSet (2 * √6 / 3) (goldbergTetra1 (√2/4))) sommerville1 ∧
      CongruentSets (scaleSet (2 * √6 / 3) (goldbergTetra2 (√2/2))) sommerville3 ∧
      CongruentSets (scaleSet (2 * √6 / 3) (goldbergTetra2 (√2/4))) baumgartnerT2 ∧
      CongruentSets (scaleSet (2 * √6 / 3) (goldbergTetra3 (√2/4))) baumgartnerT2 :=
  ⟨member_g1_s1_congr, member_g2_s3_congr, member_g2_t2_congr, member_g3_t2_congr⟩

theorem hill_goldberg_parameters :
    (∀ r : ℝ, 0 < r → r ^ 2 < 3 → ∃ a : ℝ, 0 < a ∧ 4 * r ^ 2 * a ^ 2 = 3 - r ^ 2) ∧
      ∀ a : ℝ, 0 < a → ∃ r : ℝ, 0 < r ∧ r ^ 2 < 3 ∧ 4 * r ^ 2 * a ^ 2 = 3 - r ^ 2 :=
  hill_params

theorem goldbergTetra1_dehnInvariant (a : ℝ) (ha : 0 < a) : dehnInvariant (goldbergTetra1 a) = 0 :=
  dehnInv_g1 a ha

theorem goldbergTetra2_dehnInvariant (a : ℝ) (ha : 0 < a) : dehnInvariant (goldbergTetra2 a) = 0 :=
  dehnInv_g2 a ha

theorem goldbergTetra3_dehnInvariant (a : ℝ) (ha : 0 < a) : dehnInvariant (goldbergTetra3 a) = 0 :=
  dehnInv_g3 a ha

theorem sommerville1_dehnInvariant : dehnInvariant sommerville1 = 0 :=
  dehnInv_s1

theorem sommerville2_dehnInvariant : dehnInvariant sommerville2 = 0 :=
  dehnInv_s2

theorem sommerville3_dehnInvariant : dehnInvariant sommerville3 = 0 :=
  dehnInv_s3

theorem sommerville4_dehnInvariant : dehnInvariant sommerville4 = 0 :=
  dehnInv_s4

theorem baumgartnerT2_dehnInvariant : dehnInvariant baumgartnerT2 = 0 :=
  dehnInv_t2

end GoldbergRevisited
