module

public import Mathlib
public import GoldbergRevisited.TetraFamilies
public import GoldbergRevisited.TetraNo1
public import GoldbergRevisited.TetraNo2
public import GoldbergRevisited.TetraNo3
public import GoldbergRevisited.TetraNo4
public import GoldbergRevisited.TetraT2
public import GoldbergRevisited.TetraAngles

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

**Two printed values of Goldberg's tables, corrected.** `dihedral p q r s` is the dihedral angle of the tetrahedron
`p q r s` at its edge `p q` (the angle between the components of `r - p` and `s - p` perpendicular to `q - p`);
`dihedralSum` adds the six. The dihedral angles of Sommerville's No. 4 sum to `31π/12` (465°), not the 420° that
Goldberg's Table I prints. In Baumgartner's `T₂` (corners `P (0, 0, 0)`, `R (1, 1, 1)`, `N (1/2, -1/2, 3/2)`,
`Q (0, 0, 2)`; Goldberg's letters `A = R`, `B = P`, `C = Q`, `D = N`) the angle at `AD = RN` is obtuse, with
cosine `-√3/6`, and the angle at `BD = PN` is acute, with cosine `√3/6`; Table I prints `AD = 90° - φ` and
`BD = 90° + φ` with `φ > 0`. The six angles of `T₂` sum to `7π/3`; `T₂` is the member `α = π/3` of Goldberg's
third family, where his Table II prints the sum `7π/3 - α = 2π`.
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

end GoldbergRevisited
