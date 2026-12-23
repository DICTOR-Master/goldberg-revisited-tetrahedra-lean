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

/-- **a row of Goldberg's tables**: the six edge lengths and the six dihedral angles of the tetrahedron
`A B C D`, both in the order `AB, AC, AD, BC, BD, CD` (the angle at `AB` is `dihedral A B C D`, and so on) -/
def TetraRow (A B C D : Space) (lAB lAC lAD lBC lBD lCD θAB θAC θAD θBC θBD θCD : ℝ) : Prop :=
  dist A B = lAB ∧ dist A C = lAC ∧ dist A D = lAD ∧ dist B C = lBC ∧ dist B D = lBD ∧ dist C D = lCD ∧
    dihedral A B C D = θAB ∧ dihedral A C B D = θAC ∧ dihedral A D B C = θAD ∧ dihedral B C A D = θBC ∧
    dihedral B D A C = θBD ∧ dihedral C D A B = θCD

/-- **the six edge lengths of `A B C D`, multiplied by `k`**, in the order `AB, AC, AD, BC, BD, CD`. Two
tetrahedra whose corners, in a given order, have the same six lengths are congruent; with a factor `k` they are
similar (Hill gives his tetrahedra by their lengths in his own unit) -/
def ScaledLengths (k : ℝ) (A B C D : Space) (lAB lAC lAD lBC lBD lCD : ℝ) : Prop :=
  k * dist A B = lAB ∧ k * dist A C = lAC ∧ k * dist A D = lAD ∧ k * dist B C = lBC ∧ k * dist B D = lBD ∧
    k * dist C D = lCD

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


/-! ## Goldberg's tables cell by cell, the angle sums, Hill's types and Edmonds's two values

Every length and dihedral angle of Goldberg's Table II (three families, every `a > 0`, edge `e = 1`) and
Table I (in Goldberg's lettering), as rows `TetraRow`, as printed except the angles of `T₂` at `AD` and `BD`, which are
stated as computed; the angle sums; the printed values that fail; Hill's three types
and his tetrahedra of Art. 9 as `ScaledLengths` (six lengths in a given vertex order: congruence, or similarity with
the factor shown); Edmonds's two equations of case (xi). -/

/-- **Goldberg's Table II, first family `ABCD`, every cell** (lengths `AB` to `CD`, then the dihedral angles; `e = 1`, `b = √(1 + a²)`, `c = √(1 + 4a²)`, `sin α = b/c`) -/
theorem goldbergTetra1_table (a : ℝ) (ha : 0 < a) :
    TetraRow (!₂[0, 0, 0] : Space) (!₂[1, 0, a] : Space) (!₂[1/2, √3/2, 2*a] : Space) (!₂[0, 0, 3*a] : Space)
      (√(1 + a ^ 2)) (√(1 + 4 * a ^ 2)) (3 * a) (√(1 + a ^ 2)) (√(1 + 4 * a ^ 2)) (√(1 + a ^ 2)) (Real.arcsin (√(1 + a ^ 2) / √(1 + 4 * a ^ 2))) (π / 2) (π / 3) (π - 2 * Real.arcsin (√(1 + a ^ 2) / √(1 + 4 * a ^ 2))) (π / 2) (Real.arcsin (√(1 + a ^ 2) / √(1 + 4 * a ^ 2))) := by
  sorry

/-- **Goldberg's Table II, second family `ABCG`, every cell** (`sin β = √3 a/2b`; the lengths `BG`, `CG` as printed, `√(4b² - 3a²)/2`) -/
theorem goldbergTetra2_table (a : ℝ) (ha : 0 < a) :
    TetraRow (!₂[0, 0, 0] : Space) (!₂[1, 0, a] : Space) (!₂[1/2, √3/2, 2*a] : Space) (!₂[0, 0, 3*a/2] : Space)
      (√(1 + a ^ 2)) (√(1 + 4 * a ^ 2)) (3 * a / 2) (√(1 + a ^ 2)) (√(4 * √(1 + a ^ 2) ^ 2 - 3 * a ^ 2) / 2) (√(4 * √(1 + a ^ 2) ^ 2 - 3 * a ^ 2) / 2) (Real.arcsin (√(1 + a ^ 2) / √(1 + 4 * a ^ 2))) (π / 2) (π / 3) (π / 2 - Real.arcsin (√(1 + a ^ 2) / √(1 + 4 * a ^ 2))) (π / 2 + Real.arcsin (√3 * a / (2 * √(1 + a ^ 2)))) (π / 2 - Real.arcsin (√3 * a / (2 * √(1 + a ^ 2)))) := by
  sorry

/-- **Goldberg's Table II, third family `ABDH`, every cell** (in the order `AB, AD, AH, BD, BH, DH`; `sin γ = a/c`; `AH = DH = √(b² + 2c²)/2` as printed) -/
theorem goldbergTetra3_table (a : ℝ) (ha : 0 < a) :
    TetraRow (!₂[0, 0, 0] : Space) (!₂[1, 0, a] : Space) (!₂[0, 0, 3*a] : Space) (!₂[3/4, √3/4, 3*a/2] : Space)
      (√(1 + a ^ 2)) (3 * a) (√(√(1 + a ^ 2) ^ 2 + 2 * √(1 + 4 * a ^ 2) ^ 2) / 2) (√(1 + 4 * a ^ 2)) (√(1 + a ^ 2) / 2) (√(√(1 + a ^ 2) ^ 2 + 2 * √(1 + 4 * a ^ 2) ^ 2) / 2) (Real.arcsin (√(1 + a ^ 2) / √(1 + 4 * a ^ 2))) (π / 6) (π / 2 + Real.arcsin (a / √(1 + 4 * a ^ 2))) (π / 2) (π - 2 * Real.arcsin (√(1 + a ^ 2) / √(1 + 4 * a ^ 2))) (π / 2 - Real.arcsin (a / √(1 + 4 * a ^ 2))) := by
  sorry

/-- **Goldberg's Table I, Sommerville No. 1, every cell** in Goldberg's lettering -/
theorem sommerville1_table  :
    TetraRow (!₂[0, 0, 0] : Space) (!₂[1, 1, 1] : Space) (!₂[1, -1, 1] : Space) (!₂[0, 0, 2] : Space)
      (√3) (√3) (2) (2) (√3) (√3) (π / 3) (π / 3) (π / 2) (π / 2) (π / 3) (π / 3) := by
  sorry

/-- **Goldberg's Table I, Sommerville No. 2, every cell** in Goldberg's lettering -/
theorem sommerville2_table  :
    TetraRow (!₂[1, 1, 1] : Space) (!₂[0, 0, 0] : Space) (!₂[0, 0, 1] : Space) (!₂[1, -1, 1] : Space)
      (√3) (√2) (2) (1) (√3) (√2) (π / 3) (π / 2) (π / 4) (π / 2) (π / 3) (π / 2) := by
  sorry

/-- **Goldberg's Table I, Sommerville No. 3, every cell** in Goldberg's lettering -/
theorem sommerville3_table  :
    TetraRow (!₂[1, 1, 1] : Space) (!₂[0, 0, 0] : Space) (!₂[-1, -1, 1] : Space) (!₂[1, -1, 1] : Space)
      (√3) (2 * √2) (2) (√3) (√3) (2) (π / 3) (π / 2) (π / 4) (π / 3) (2 * π / 3) (π / 4) := by
  sorry

/-- **Goldberg's Table I, Sommerville No. 4, every cell** in Goldberg's lettering (the angles `180° - θ`, `90° + θ/2` with `cos θ = 2/3`) -/
theorem sommerville4_table  :
    TetraRow (!₂[0, 0, 0] : Space) (!₂[1, 1, 1] : Space) (!₂[1, -1, 1] : Space) (!₂[1/2, 0, 1] : Space)
      (√3) (√3) (√5 / 2) (2) (√5 / 2) (√5 / 2) (π / 6) (π / 6) (π - Real.arccos (2 / 3)) (π / 4) (π / 2 + Real.arccos (2 / 3) / 2) (π / 2 + Real.arccos (2 / 3) / 2) := by
  sorry

/-- **Goldberg's Table I, Baumgartner's T₂, every cell** in Goldberg's lettering (the angles at `AD` and `BD` as computed: Table I prints them exchanged) -/
theorem baumgartnerT2_table  :
    TetraRow (!₂[1, 1, 1] : Space) (!₂[0, 0, 0] : Space) (!₂[0, 0, 2] : Space) (!₂[1/2, -1/2, 3/2] : Space)
      (√3) (√3) (√11 / 2) (2) (√11 / 2) (√3 / 2) (π / 6) (π / 3) (π / 2 + Real.arcsin (√3 / 6)) (π / 2) (π / 2 - Real.arcsin (√3 / 6)) (π / 3) := by
  sorry

/-- the angle sum of the first family, as printed: `7π/3` -/
theorem goldbergTetra1_dihedralSum (a : ℝ) (ha : 0 < a) :
    dihedralSum (!₂[0, 0, 0] : Space) (!₂[1, 0, a] : Space) (!₂[1/2, √3/2, 2*a] : Space) (!₂[0, 0, 3*a] : Space) = 7 * π / 3 := by
  sorry

/-- the angle sum of the second family, as printed: `7π/3` -/
theorem goldbergTetra2_dihedralSum (a : ℝ) (ha : 0 < a) :
    dihedralSum (!₂[0, 0, 0] : Space) (!₂[1, 0, a] : Space) (!₂[1/2, √3/2, 2*a] : Space) (!₂[0, 0, 3*a/2] : Space) = 7 * π / 3 := by
  sorry

/-- **the angle sum of the third family is `8π/3 - α`** (Goldberg's Table II prints `7π/3 - α`) -/
theorem goldbergTetra3_dihedralSum (a : ℝ) (ha : 0 < a) :
    dihedralSum (!₂[0, 0, 0] : Space) (!₂[1, 0, a] : Space) (!₂[0, 0, 3*a] : Space) (!₂[3/4, √3/4, 3*a/2] : Space) = 8 * π / 3 - Real.arcsin (√(1 + a ^ 2) / √(1 + 4 * a ^ 2)) := by
  sorry

/-- the printed sum `7π/3 - α` of the third family fails for every member -/
theorem goldbergTetra3_dihedralSum_ne_printed (a : ℝ) (ha : 0 < a) :
    dihedralSum (!₂[0, 0, 0] : Space) (!₂[1, 0, a] : Space) (!₂[0, 0, 3*a] : Space) (!₂[3/4, √3/4, 3*a/2] : Space) ≠ 7 * π / 3 - Real.arcsin (√(1 + a ^ 2) / √(1 + 4 * a ^ 2)) := by
  sorry

/-- the angle sum of Sommerville's No. 1, as printed: 420° = `7π/3` -/
theorem sommerville1_dihedralSum  :
    dihedralSum (!₂[0, 0, 0] : Space) (!₂[1, 1, 1] : Space) (!₂[1, -1, 1] : Space) (!₂[0, 0, 2] : Space) = 7 * π / 3 := by
  sorry

/-- the angle sum of Sommerville's No. 2, as printed: 435° = `29π/12` -/
theorem sommerville2_dihedralSum  :
    dihedralSum (!₂[1, 1, 1] : Space) (!₂[0, 0, 0] : Space) (!₂[0, 0, 1] : Space) (!₂[1, -1, 1] : Space) = 29 * π / 12 := by
  sorry

/-- the angle sum of Sommerville's No. 3, as printed: 420° = `7π/3` -/
theorem sommerville3_dihedralSum  :
    dihedralSum (!₂[1, 1, 1] : Space) (!₂[0, 0, 0] : Space) (!₂[-1, -1, 1] : Space) (!₂[1, -1, 1] : Space) = 7 * π / 3 := by
  sorry

/-- the printed value `90° - φ` at `AD` of `T₂` fails (`sin φ = √3/6`, the value of Table II at `α = π/3`; the angle there is `90° + φ`) -/
theorem baumgartnerT2_AD_ne_printed :
    dihedral (!₂[1, 1, 1] : Space) (!₂[1/2, -1/2, 3/2] : Space) (!₂[0, 0, 0] : Space) (!₂[0, 0, 2] : Space) ≠ π / 2 - Real.arcsin (√3 / 6) := by
  sorry

/-- **Hill's first type is Goldberg's first family.** Hill (1895, Art. 4) gives `ABCD` by `AB = BD = DC = √(1 + r²)`, `AD = BC = 2`, `AC = √(9 - 3r²)` (his unit), `0 < r² < 3`. Read Hill's `A, B, D, C` as Goldberg's `A, B, C, D`: the member `a` with `4r²a² = 3 - r²`, scaled by `2r/√3` (Goldberg's `e` in Hill's unit), has Hill's six lengths -/
theorem hill_first_type (a r : ℝ) (ha : 0 < a) (hr : 0 < r) (hrel : 4 * r ^ 2 * a ^ 2 = 3 - r ^ 2) :
    ScaledLengths (2 * r / √3) (!₂[0, 0, 0] : Space) (!₂[1, 0, a] : Space) (!₂[0, 0, 3*a] : Space) (!₂[1/2, √3/2, 2*a] : Space)
      (√(r ^ 2 + 1)) (√(9 - 3 * r ^ 2)) (2) (2) (√(r ^ 2 + 1)) (√(r ^ 2 + 1)) := by
  sorry

/-- **Hill's second type is Goldberg's second family.** Hill's `BDJA` (Art. 6, `J` the midpoint of `AC`) with his printed lengths `BD = BA = √(r² + 1)`, `BJ = DJ = √(5r² + 1)/2`, `DA = 2`, `JA = √(9 - 3r²)/2` is Goldberg's `B, C, G, A` of the same member, scaled as in `hill_first_type` -/
theorem hill_second_type (a r : ℝ) (ha : 0 < a) (hr : 0 < r) (hrel : 4 * r ^ 2 * a ^ 2 = 3 - r ^ 2) :
    ScaledLengths (2 * r / √3) (!₂[1, 0, a] : Space) (!₂[1/2, √3/2, 2*a] : Space) (!₂[0, 0, 3*a/2] : Space) (!₂[0, 0, 0] : Space)
      (√(r ^ 2 + 1)) (√(5 * r ^ 2 + 1) / 2) (√(r ^ 2 + 1)) (√(5 * r ^ 2 + 1) / 2) (2) (√(9 - 3 * r ^ 2) / 2) := by
  sorry

/-- **Hill's third type is Goldberg's third family.** Hill's `ACKB` (Art. 7, `K` the midpoint of `BD`) with his printed lengths `AC = √(9 - 3r²)`, `AK = CK = √(r² + 9)/2`, `AB = √(r² + 1)`, `CB = 2`, `KB = √(r² + 1)/2` is Goldberg's `A, D, H, B` of the same member, scaled as in `hill_first_type` -/
theorem hill_third_type (a r : ℝ) (ha : 0 < a) (hr : 0 < r) (hrel : 4 * r ^ 2 * a ^ 2 = 3 - r ^ 2) :
    ScaledLengths (2 * r / √3) (!₂[0, 0, 0] : Space) (!₂[0, 0, 3*a] : Space) (!₂[3/4, √3/4, 3*a/2] : Space) (!₂[1, 0, a] : Space)
      (√(9 - 3 * r ^ 2)) (√(r ^ 2 + 9) / 2) (√(r ^ 2 + 1)) (√(r ^ 2 + 9) / 2) (2) (√(r ^ 2 + 1) / 2) := by
  sorry

/-- Hill's first type at `r² = 2` (Art. 9 (A): `AB = BD = DC = CA = √3`, `AD = BC = 2`) is Sommerville's No. 1, with Hill's `A, B, C, D` at `P, R, S, Q` -/
theorem hill_sommerville1  :
    ScaledLengths (1) (!₂[0, 0, 0] : Space) (!₂[1, 1, 1] : Space) (!₂[1, -1, 1] : Space) (!₂[0, 0, 2] : Space)
      (√3) (√3) (2) (2) (√3) (√3) := by
  sorry

/-- Hill's `ABOD` (Art. 9 (A), `O` the midpoint of `BC`: `AB = BD = √3`, `AO = OD = √2`, `AD = 2`, `BO = 1`) is Sommerville's No. 2 -/
theorem hill_ABOD_sommerville2  :
    ScaledLengths (1) (!₂[1, 1, 1] : Space) (!₂[0, 0, 0] : Space) (!₂[0, 0, 1] : Space) (!₂[1, -1, 1] : Space)
      (√3) (√2) (2) (1) (√3) (√2) := by
  sorry

/-- **Hill's `MABD` is Sommerville's No. 4** (Art. 9 (B), `M` the centre of the sphere through the corners of the `r² = 2` tetrahedron: `MA = MB = MD = √5/2`, `AB = BD = √3`, `AD = 2`); Goldberg's Table I marks No. 4 "(Not in HILL)" -/
theorem hill_MABD_sommerville4  :
    ScaledLengths (1) (!₂[1/2, 0, 1] : Space) (!₂[1, 1, 1] : Space) (!₂[0, 0, 0] : Space) (!₂[1, -1, 1] : Space)
      (√5 / 2) (√5 / 2) (√5 / 2) (√3) (2) (√3) := by
  sorry

/-- **Edmonds 2007, case (xi), `p = √(3/2)`**: the tetrahedron with `AB = BC = CD = √(3/2)`, `CA = AD = DB = 1` satisfies `2∠AB + 3∠BC = 2π` and not `2∠CA + 3∠AD = 2π` (Edmonds pp. 294–295 assign the first equation to `p = √(2/3)` and the second to `√(3/2)`: exchanged) -/
theorem edmonds_three_halves :
    ScaledLengths (1) (!₂[1/2, 0, √10/8] : Space) (!₂[-1/4, √5/4, -√10/8] : Space) (!₂[1/4, -√5/4, -√10/8] : Space) (!₂[-1/2, 0, √10/8] : Space) (√(3 / 2)) 1 1 (√(3 / 2)) 1 (√(3 / 2)) ∧
      2 * dihedral (!₂[1/2, 0, √10/8] : Space) (!₂[-1/4, √5/4, -√10/8] : Space) (!₂[1/4, -√5/4, -√10/8] : Space) (!₂[-1/2, 0, √10/8] : Space) + 3 * dihedral (!₂[-1/4, √5/4, -√10/8] : Space) (!₂[1/4, -√5/4, -√10/8] : Space) (!₂[1/2, 0, √10/8] : Space) (!₂[-1/2, 0, √10/8] : Space) = 2 * π ∧
      2 * dihedral (!₂[1/2, 0, √10/8] : Space) (!₂[1/4, -√5/4, -√10/8] : Space) (!₂[-1/4, √5/4, -√10/8] : Space) (!₂[-1/2, 0, √10/8] : Space) + 3 * dihedral (!₂[1/2, 0, √10/8] : Space) (!₂[-1/2, 0, √10/8] : Space) (!₂[-1/4, √5/4, -√10/8] : Space) (!₂[1/4, -√5/4, -√10/8] : Space) < 2 * π := by
  sorry

/-- **Edmonds 2007, case (xi), `p = √(2/3)`** (Goldberg's first family at `a = √5/5`, scaled by `√5/3`): `2∠CA + 3∠AD = 2π` holds and `2∠AB + 3∠BC = 2π` fails -/
theorem edmonds_two_thirds :
    ScaledLengths (√5 / 3) (!₂[0, 0, 0] : Space) (!₂[1, 0, √5/5] : Space) (!₂[1/2, √3/2, 2*√5/5] : Space) (!₂[0, 0, 3*√5/5] : Space) (√(2 / 3)) 1 1 (√(2 / 3)) 1 (√(2 / 3)) ∧
      2 * dihedral (!₂[0, 0, 0] : Space) (!₂[1/2, √3/2, 2*√5/5] : Space) (!₂[1, 0, √5/5] : Space) (!₂[0, 0, 3*√5/5] : Space) + 3 * dihedral (!₂[0, 0, 0] : Space) (!₂[0, 0, 3*√5/5] : Space) (!₂[1, 0, √5/5] : Space) (!₂[1/2, √3/2, 2*√5/5] : Space) = 2 * π ∧
      2 * dihedral (!₂[0, 0, 0] : Space) (!₂[1, 0, √5/5] : Space) (!₂[1/2, √3/2, 2*√5/5] : Space) (!₂[0, 0, 3*√5/5] : Space) + 3 * dihedral (!₂[1, 0, √5/5] : Space) (!₂[1/2, √3/2, 2*√5/5] : Space) (!₂[0, 0, 0] : Space) (!₂[0, 0, 3*√5/5] : Space) < 2 * π := by
  sorry

end GoldbergRevisited
