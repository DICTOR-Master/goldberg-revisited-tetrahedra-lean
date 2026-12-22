module

public import Mathlib

@[expose] public section

/-!
# Goldberg Revisited, the tetrahedra: every member of Goldberg's three families, Sommerville's four tetrahedra and Baumgartner's `T₂` fill space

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

/-- Euclidean 3-space -/
abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- `P` is a convex body: compact, convex, with non-empty interior -/
def IsConvexBody (P : Set Space) : Prop :=
  IsCompact P ∧ Convex ℝ P ∧ (interior P).Nonempty

/-- **the isometric copies `g i '' P` tile space**: (d) `P` is a convex body (compact, convex, non-empty
interior), the index type is countable, and the copies (a) cover space, (b) have pairwise disjoint interiors, and
(c) are locally finite: every bounded set meets only finitely many of them -/
def IsTiling {ι : Type} (P : Set Space) (g : ι → Space ≃ᵃⁱ[ℝ] Space) : Prop :=
  IsConvexBody P ∧ Countable ι ∧ (⋃ i, g i '' P) = univ ∧
    (Pairwise fun i j => Disjoint (interior (g i '' P)) (interior (g j '' P))) ∧
    ∀ B : Set Space, Bornology.IsBounded B → {i | (g i '' P ∩ B).Nonempty}.Finite

/-- **`P` fills space**: some family of isometric copies of `P` (rotations, reflections, translations) is a
tiling in the sense of `IsTiling` -/
def FillsSpace (P : Set Space) : Prop :=
  ∃ (ι : Type) (g : ι → Space ≃ᵃⁱ[ℝ] Space), IsTiling P g

/-- the translation of space by the integer vector `x` -/
noncomputable def intShift (x : Fin 3 → ℤ) : Space ≃ᵃⁱ[ℝ] Space :=
  AffineIsometryEquiv.constVAdd ℝ Space (WithLp.toLp 2 fun i => (x i : ℝ))

/-- the centre pyramid of the unit cube: the convex hull of the face `z = 0` of `[0,1]³` and the centre -/
def cubePyramid : Set Space :=
  convexHull ℝ {!₂[0, 0, 0], !₂[1, 0, 0], !₂[1, 1, 0], !₂[0, 1, 0], !₂[1 / 2, 1 / 2, 1 / 2]}

/-- Goldberg's first family (1974), the tetrahedron `ABCD` of the inclined prism over the equilateral triangle
`(0, 0)`, `(1, 0)`, `(1/2, √3/2)` (Goldberg's `e = 1`): `A (0, 0, 0)`, `B (1, 0, a)`, `C (1/2, √3/2, 2a)`,
`D (0, 0, 3a)` -/
def goldbergTetra1 (a : ℝ) : Set Space :=
  convexHull ℝ {!₂[0, 0, 0], !₂[1, 0, a], !₂[1 / 2, √3 / 2, 2 * a], !₂[0, 0, 3 * a]}

/-- Goldberg's second family (1974), `ABCG`: half of `ABCD` by the plane through `BC` and the midpoint
`G (0, 0, 3a/2)` of `AD` -/
def goldbergTetra2 (a : ℝ) : Set Space :=
  convexHull ℝ {!₂[0, 0, 0], !₂[1, 0, a], !₂[1 / 2, √3 / 2, 2 * a], !₂[0, 0, 3 * a / 2]}

/-- Goldberg's third family (1974), `ABDH`: half of `ABCD` by the plane through `AD` and the midpoint
`H (3/4, √3/4, 3a/2)` of `BC` -/
def goldbergTetra3 (a : ℝ) : Set Space :=
  convexHull ℝ {!₂[0, 0, 0], !₂[1, 0, a], !₂[0, 0, 3 * a], !₂[3 / 4, √3 / 4, 3 * a / 2]}

/-- Sommerville's tetrahedron No. 1 (1923), the regular sphenoid: edges `PQ = RS = 2`, the other four `√3` -/
def sommerville1 : Set Space :=
  convexHull ℝ {!₂[0, 0, 0], !₂[0, 0, 2], !₂[1, 1, 1], !₂[1, -1, 1]}

/-- Sommerville's No. 2: half of No. 1 by the plane through `RS` and the midpoint `(0, 0, 1)` of `PQ`
(three right angles at `(0, 0, 1)`) -/
def sommerville2 : Set Space :=
  convexHull ℝ {!₂[0, 0, 0], !₂[0, 0, 1], !₂[1, 1, 1], !₂[1, -1, 1]}

/-- Sommerville's No. 3: the centre of the cube `[-1, 1]³` and half of its face `z = 1` (1/12 of the cube) -/
def sommerville3 : Set Space :=
  convexHull ℝ {!₂[0, 0, 0], !₂[1, 1, 1], !₂[1, -1, 1], !₂[-1, -1, 1]}

/-- Sommerville's No. 4: the centre `(1/2, 0, 1)` of No. 1 and the face `P R S` of No. 1 (1/4 of No. 1) -/
def sommerville4 : Set Space :=
  convexHull ℝ {!₂[1 / 2, 0, 1], !₂[0, 0, 0], !₂[1, 1, 1], !₂[1, -1, 1]}

/-- Baumgartner's `T₂`: half of No. 1 by the plane through the edge `P R` and the midpoint `(1/2, -1/2, 3/2)` of
`Q S` -/
def baumgartnerT2 : Set Space :=
  convexHull ℝ {!₂[0, 0, 0], !₂[1, 1, 1], !₂[1 / 2, -1 / 2, 3 / 2], !₂[0, 0, 2]}

/-- the component of `v` perpendicular to `u` -/
noncomputable def edgePerp (u v : Space) : Space :=
  v - (inner ℝ u v / inner ℝ u u) • u

/-- the dihedral angle of the tetrahedron `p q r s` at its edge `p q`: the angle between the components of
`r - p` and `s - p` perpendicular to `q - p` -/
noncomputable def dihedral (p q r s : Space) : ℝ :=
  InnerProductGeometry.angle (edgePerp (q - p) (r - p)) (edgePerp (q - p) (s - p))

/-- the sum of the six dihedral angles of the tetrahedron `p q r s` -/
noncomputable def dihedralSum (p q r s : Space) : ℝ :=
  dihedral p q r s + dihedral p r q s + dihedral p s q r + dihedral q r p s + dihedral q s p r +
    dihedral r s p q

-- END DEFINITIONS

/-- **Goldberg's first family: every member fills space** -/
theorem goldbergTetra1_fillsSpace (a : ℝ) (ha : 0 < a) : FillsSpace (goldbergTetra1 a) := by
  sorry

/-- **Goldberg's second family: every member fills space** -/
theorem goldbergTetra2_fillsSpace (a : ℝ) (ha : 0 < a) : FillsSpace (goldbergTetra2 a) := by
  sorry

/-- **Goldberg's third family: every member fills space** -/
theorem goldbergTetra3_fillsSpace (a : ℝ) (ha : 0 < a) : FillsSpace (goldbergTetra3 a) := by
  sorry

/-- **Sommerville's No. 1 fills space** -/
theorem sommerville1_fillsSpace : FillsSpace sommerville1 := by
  sorry

/-- **Sommerville's No. 2 fills space** -/
theorem sommerville2_fillsSpace : FillsSpace sommerville2 := by
  sorry

/-- **Sommerville's No. 3 fills space** -/
theorem sommerville3_fillsSpace : FillsSpace sommerville3 := by
  sorry

/-- **Sommerville's No. 4 fills space** -/
theorem sommerville4_fillsSpace : FillsSpace sommerville4 := by
  sorry

/-- **Baumgartner's `T₂` fills space** -/
theorem baumgartnerT2_fillsSpace : FillsSpace baumgartnerT2 := by
  sorry

/-- **the dihedral angles of Sommerville's No. 4 sum to `31π/12`** (465°) -/
theorem sommerville4_dihedralSum :
    dihedralSum !₂[1 / 2, 0, 1] !₂[0, 0, 0] !₂[1, 1, 1] !₂[1, -1, 1] = 31 * π / 12 := by
  sorry

/-- **Goldberg's Table I value 420° for Sommerville's No. 4 is not the angle sum** -/
theorem sommerville4_dihedralSum_ne_printed :
    dihedralSum !₂[1 / 2, 0, 1] !₂[0, 0, 0] !₂[1, 1, 1] !₂[1, -1, 1] ≠ 7 * π / 3 := by
  sorry

/-- **the dihedral angles of Baumgartner's `T₂` sum to `7π/3`** (420°) -/
theorem baumgartnerT2_dihedralSum :
    dihedralSum !₂[0, 0, 0] !₂[1, 1, 1] !₂[1 / 2, -1 / 2, 3 / 2] !₂[0, 0, 2] = 7 * π / 3 := by
  sorry

/-- **Baumgartner's `T₂`: the angle at Goldberg's `AD` (`RN`) is obtuse, with cosine `-√3/6`** -/
theorem baumgartnerT2_AD :
    Real.cos (dihedral !₂[1, 1, 1] !₂[1 / 2, -1 / 2, 3 / 2] !₂[0, 0, 0] !₂[0, 0, 2]) = -(√3 / 6) ∧
      π / 2 < dihedral !₂[1, 1, 1] !₂[1 / 2, -1 / 2, 3 / 2] !₂[0, 0, 0] !₂[0, 0, 2] := by
  sorry

/-- **Baumgartner's `T₂`: the angle at Goldberg's `BD` (`PN`) is acute, with cosine `√3/6`** -/
theorem baumgartnerT2_BD :
    Real.cos (dihedral !₂[0, 0, 0] !₂[1 / 2, -1 / 2, 3 / 2] !₂[1, 1, 1] !₂[0, 0, 2]) = √3 / 6 ∧
      dihedral !₂[0, 0, 0] !₂[1 / 2, -1 / 2, 3 / 2] !₂[1, 1, 1] !₂[0, 0, 2] < π / 2 := by
  sorry

end GoldbergRevisited
