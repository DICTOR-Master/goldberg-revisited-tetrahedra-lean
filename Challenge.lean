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

/-- **a row of dihedral angles**: the six dihedral angles of the tetrahedron `A B C D`, in the order
`AB, AC, AD, BC, BD, CD` (as in `TetraRow`, without the lengths) -/
def DihedralRow (A B C D : Space) (θAB θAC θAD θBC θBD θCD : ℝ) : Prop :=
  dihedral A B C D = θAB ∧ dihedral A C B D = θAC ∧ dihedral A D B C = θAD ∧ dihedral B C A D = θBC ∧
    dihedral B D A C = θBD ∧ dihedral C D A B = θCD

/-- the area of the triangle `p q r`: half of `√(|q - p|² |r - p|² - ⟪q - p, r - p⟫²)` -/
noncomputable def triArea (p q r : Space) : ℝ :=
  √(inner ℝ (q - p) (q - p) * inner ℝ (r - p) (r - p) - inner ℝ (q - p) (r - p) ^ 2) / 2

/-- **the spherical excess of the corner `A` of the tetrahedron `A B C D`**: the sum of the dihedral angles at the
three edges through `A`, minus `π`. By Girard's theorem (not formalised here) this is the solid angle of the corner (the area that the
corner cuts out of the unit sphere about `A`); the whole sphere is `4π` -/
noncomputable def cornerExcess (A B C D : Space) : ℝ :=
  dihedral A B C D + dihedral A C B D + dihedral A D B C - π

/-- the rational multiples of `π`, a `ℚ`-subspace of `ℝ` -/
noncomputable def piRationals : Submodule ℚ ℝ := Submodule.span ℚ {π}

/-- angles modulo the rational multiples of `π` -/
abbrev AngleClass := ℝ ⧸ piRationals

/-- where Dehn invariants live: `ℝ ⊗[ℚ] (ℝ / ℚπ)` -/
abbrev DehnValue := TensorProduct ℚ ℝ AngleClass

/-- the cone of directions that stay in `P` near the point `x` of `P` (empty when `x ∉ P`) -/
def stayCone (P : Set Space) (x : Space) : Set Space := {v | x ∈ P ∧ ∃ t : ℝ, 0 < t ∧ x + t • v ∈ P}

/-- the span of the directions `v` of a cone for which `-v` is in the cone too -/
def coneLine (T : Set Space) : Submodule ℝ Space := Submodule.span ℝ {v | v ∈ T ∧ -v ∈ T}

/-- the part of the cone `T` inside the open unit disc of the space perpendicular to `K` -/
def wedgePart (T : Set Space) (K : Submodule ℝ Space) : Set K.orthogonal := {w | (w : Space) ∈ T ∧ ‖w‖ < 1}

/-- the angle of the cone `T` around the line `K`: `2π ×` (area of `T` inside the unit disc of the plane
perpendicular to `K`) / (area of that unit disc) -/
noncomputable def wedgeSize (T : Set Space) (K : Submodule ℝ Space) : ℝ :=
  2 * π * ((MeasureTheory.volume (wedgePart T K)).toReal /
    (MeasureTheory.volume (Metric.ball (0 : K.orthogonal) 1)).toReal)

/-- the angle class in `ℝ / ℚπ` of a cone: its angle around `coneLine` when that is a line, else `0` -/
noncomputable def coneClass (T : Set Space) : AngleClass :=
  if Module.finrank ℝ (coneLine T) = 1 then Submodule.Quotient.mk (wedgeSize T (coneLine T)) else 0

/-- the dihedral angle class of the set `P` at the point `x` (`0` unless `x` is an edge point) -/
noncomputable def edgeClass (P : Set Space) (x : Space) : AngleClass := coneClass (stayCone P x)

/-- **the Dehn invariant of a set**, in `ℝ ⊗[ℚ] (ℝ / ℚπ)`: the sum over the angle classes `θ` of (the length of
the set of edge points of `P` with class `θ`) `⊗ θ`; length is the 1-dimensional Hausdorff measure. The set alone
is the input: no list of edges is given -/
noncomputable def dehnInvariant (P : Set Space) : DehnValue :=
  ∑ᶠ θ : AngleClass,
    TensorProduct.tmul ℚ (MeasureTheory.Measure.hausdorffMeasure 1 {x | edgeClass P x = θ}).toReal θ

/-- `k` times the set `P` -/
def scaleSet (k : ℝ) (P : Set Space) : Set Space := (fun x => k • x) '' P

/-- **congruent sets**: an isometry of space (a rotation, reflection or translation, or a product of these)
carries `P` onto `Q` -/
def CongruentSets (P Q : Set Space) : Prop := ∃ g : Space ≃ᵃⁱ[ℝ] Space, g '' P = Q

/-- the determinant of the linear part of an isometry of space: `1` for a direct isometry (a rotation, a
translation, a screw), `-1` for one that reverses orientation (a mirror image) -/
noncomputable def isoDet (g : Space ≃ᵃⁱ[ℝ] Space) : ℝ :=
  LinearMap.det (g.linearIsometryEquiv.toLinearEquiv : Space →ₗ[ℝ] Space)

/-- the determinant of the edge vectors `B - A`, `C - A`, `D - A` of the tetrahedron `A B C D` (six times its
signed volume) -/
def edgeDet (A B C D : Space) : ℝ :=
  (B 0 - A 0) * ((C 1 - A 1) * (D 2 - A 2) - (C 2 - A 2) * (D 1 - A 1)) -
    (B 1 - A 1) * ((C 0 - A 0) * (D 2 - A 2) - (C 2 - A 2) * (D 0 - A 0)) +
    (B 2 - A 2) * ((C 0 - A 0) * (D 1 - A 1) - (C 1 - A 1) * (D 0 - A 0))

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


/-! ## The printed values of Hill, Sommerville and Edmonds, the parts and special members, the volumes

Hill's dihedral angles of his three types as printed (`DihedralRow`, on Goldberg's corners: angles do not depend on
the scale), his `cos CAD`, his footnote formula, his `BCDH`, his figures of Art. 9 and `APOC` (`ScaledLengths`), and
his volume of the first type in his own unit; Edmonds's Proposition 5.1 for every tetrahedron of case (xi);
Sommerville's solid angles of No. 1 and No. 2 as spherical excess and the relations of his prism case; Goldberg's
prism tetrahedra, the special members named in the header of his Table II, the halves and quarters of his Table I, and
the volumes of the three families and of the five tetrahedra of Table I (Lebesgue measure); No. 2 and No. 4 in no
family and `T₂` unsymmetric, in the form of lengths. Every one of these printed values holds as printed. -/

/-- **Hill's first type, the six dihedral angles as printed** (1895, Art. 4, p. 46): right angles at `BC` and `AD`, 60° at `AC`, `cos = √(3 - r²)/2` at `AB` and `CD`, `cos = (r² - 1)/2` at `BD`. Hill's `A, B, C, D` are Goldberg's `A, B, D, C` of the member `a` with `4r²a² = 3 - r²`, as in `hill_first_type` (dihedral angles do not depend on the scale); the row is in the order `AB, AC, AD, BC, BD, CD` of Hill's letters -/
theorem hill_first_type_angles (a r : ℝ) (ha : 0 < a) (hr : 0 < r) (hrel : 4 * r ^ 2 * a ^ 2 = 3 - r ^ 2) :
    DihedralRow (!₂[0, 0, 0] : Space) (!₂[1, 0, a] : Space) (!₂[0, 0, 3*a] : Space) (!₂[1/2, √3/2, 2*a] : Space)
      (Real.arccos (√(3 - r ^ 2) / 2)) (π / 3) (π / 2) (π / 2) (Real.arccos ((r ^ 2 - 1) / 2)) (Real.arccos (√(3 - r ^ 2) / 2)) := by
  sorry

/-- **Hill's second type `BDJA`, the six dihedral angles as printed** (Art. 6, p. 49): a right angle at `AD`, 60° at `AJ`, `cos = √(3 - r²)/2` at `AB`, `cos = √(1 + r²)/2` at `DB`, `cos = ±√(3 - r²)/(2√(1 + r²))` at `JD` (plus) and `JB` (minus). The corners are Goldberg's `B, C, G, A`, as in `hill_second_type`; the row is in the order `BD, BJ, BA, DJ, DA, JA` -/
theorem hill_second_type_angles (a r : ℝ) (ha : 0 < a) (hr : 0 < r) (hrel : 4 * r ^ 2 * a ^ 2 = 3 - r ^ 2) :
    DihedralRow (!₂[1, 0, a] : Space) (!₂[1/2, √3/2, 2*a] : Space) (!₂[0, 0, 3*a/2] : Space) (!₂[0, 0, 0] : Space)
      (Real.arccos (√(1 + r ^ 2) / 2)) (Real.arccos (-(√(3 - r ^ 2) / (2 * √(1 + r ^ 2))))) (Real.arccos (√(3 - r ^ 2) / 2)) (Real.arccos (√(3 - r ^ 2) / (2 * √(1 + r ^ 2)))) (π / 2) (π / 3) := by
  sorry

/-- **Hill's third type `ACKB`, the six dihedral angles as printed** (Art. 7, p. 50): a right angle at `BC`, 30° at `AC`, `cos = √(3 - r²)/2` at `AB`, `cos = (r² - 1)/2` at `BK`, `cos = ±√(3 - r²)/(2√3)` at `KC` (plus) and `KA` (minus). The corners are Goldberg's `A, D, H, B`, as in `hill_third_type`; the row is in the order `AC, AK, AB, CK, CB, KB` -/
theorem hill_third_type_angles (a r : ℝ) (ha : 0 < a) (hr : 0 < r) (hrel : 4 * r ^ 2 * a ^ 2 = 3 - r ^ 2) :
    DihedralRow (!₂[0, 0, 0] : Space) (!₂[0, 0, 3*a] : Space) (!₂[3/4, √3/4, 3*a/2] : Space) (!₂[1, 0, a] : Space)
      (π / 6) (Real.arccos (-(√(3 - r ^ 2) / (2 * √3)))) (Real.arccos (√(3 - r ^ 2) / 2)) (Real.arccos (√(3 - r ^ 2) / (2 * √3))) (π / 2) (Real.arccos ((r ^ 2 - 1) / 2)) := by
  sorry

/-- **Hill's `cos CAD = √(3 - r²)/√3`** (p. 46): the angle at `A` between Hill's edges `AC` and `AD` of the first type (Goldberg's `AD` and `AC`) -/
theorem hill_cos_CAD (a r : ℝ) (ha : 0 < a) (hr : 0 < r) (hrel : 4 * r ^ 2 * a ^ 2 = 3 - r ^ 2) :
    Real.cos (InnerProductGeometry.angle ((!₂[0, 0, 3*a] : Space) - !₂[0, 0, 0]) ((!₂[1/2, √3/2, 2*a] : Space) - !₂[0, 0, 0])) =
      √(3 - r ^ 2) / √3 := by
  sorry

/-- **Hill's footnote formula for the cosine of a dihedral angle** (1895, p. 46), for every tetrahedron `A B C D` whose faces `ABC` and `DBC` are not degenerate: the cosine of the angle at `BC` is `((AC² - AB²)(BD² - DC²) + BC²(AC² + AB² + BD² + DC² - BC² - 2AD²)) / (16 · area ABC · area DBC)` -/
theorem hill_footnote_formula (A B C D : Space) (h1 : 0 < triArea B C A) (h2 : 0 < triArea B C D) :
    Real.cos (dihedral B C A D) =
      ((dist A C ^ 2 - dist A B ^ 2) * (dist B D ^ 2 - dist D C ^ 2) +
        dist B C ^ 2 * (dist A C ^ 2 + dist A B ^ 2 + dist B D ^ 2 + dist D C ^ 2 - dist B C ^ 2 - 2 * dist A D ^ 2)) /
        (16 * triArea B C A * triArea B C D) := by
  sorry

/-- **Edmonds's Proposition 5.1** (2007, p. 291), for every tetrahedron with `AB = BC = CD = p` and `CA = AD = DB = q` (`q < 2p`, `p < 2q`: the faces are not degenerate): the cosines of the dihedral angles at `CA` and `DB`, at `AB` and `CD`, at `BC` and at `AD`. `edmonds_three_halves` and `edmonds_two_thirds` give such tetrahedra at `p = √(3/2)` and `p = √(2/3)`, `q = 1` -/
theorem edmonds_prop_5_1 (A B C D : Space) (p q : ℝ) (hp : 0 < p) (hq : 0 < q) (h1 : q < 2 * p) (h2 : p < 2 * q)
    (hAB : dist A B = p) (hBC : dist B C = p) (hCD : dist C D = p) (hCA : dist C A = q) (hAD : dist A D = q)
    (hDB : dist D B = q) :
    Real.cos (dihedral C A B D) = q * (3 * p ^ 2 - 2 * q ^ 2) / (p * √((4 * p ^ 2 - q ^ 2) * (4 * q ^ 2 - p ^ 2))) ∧
      Real.cos (dihedral B D C A) = q * (3 * p ^ 2 - 2 * q ^ 2) / (p * √((4 * p ^ 2 - q ^ 2) * (4 * q ^ 2 - p ^ 2))) ∧
      Real.cos (dihedral A B C D) = p * (3 * q ^ 2 - 2 * p ^ 2) / (q * √((4 * p ^ 2 - q ^ 2) * (4 * q ^ 2 - p ^ 2))) ∧
      Real.cos (dihedral D C B A) = p * (3 * q ^ 2 - 2 * p ^ 2) / (q * √((4 * p ^ 2 - q ^ 2) * (4 * q ^ 2 - p ^ 2))) ∧
      Real.cos (dihedral B C A D) = ((p ^ 2 - q ^ 2) ^ 2 + p ^ 4) / (q ^ 2 * (4 * p ^ 2 - q ^ 2)) ∧
      Real.cos (dihedral A D B C) = ((p ^ 2 - q ^ 2) ^ 2 + q ^ 4) / (p ^ 2 * (4 * q ^ 2 - p ^ 2)) := by
  sorry

/-- **Sommerville's solid angles of No. 1** (1923, p. 56): `1/24` of the whole (`4π`) at each of the four corners, as the spherical excess `cornerExcess` (corners in the lettering of `sommerville1_table`) -/
theorem sommerville1_solidAngles :
    cornerExcess (!₂[0, 0, 0] : Space) (!₂[1, 1, 1] : Space) (!₂[1, -1, 1] : Space) (!₂[0, 0, 2] : Space) = 4 * π / 24 ∧
      cornerExcess (!₂[1, 1, 1] : Space) (!₂[0, 0, 0] : Space) (!₂[1, -1, 1] : Space) (!₂[0, 0, 2] : Space) = 4 * π / 24 ∧
      cornerExcess (!₂[1, -1, 1] : Space) (!₂[0, 0, 0] : Space) (!₂[1, 1, 1] : Space) (!₂[0, 0, 2] : Space) = 4 * π / 24 ∧
      cornerExcess (!₂[0, 0, 2] : Space) (!₂[0, 0, 0] : Space) (!₂[1, 1, 1] : Space) (!₂[1, -1, 1] : Space) = 4 * π / 24 := by
  sorry

/-- **Sommerville's solid angles of No. 2** (1923, p. 56): `1/48, 1/48, 1/24, 1/8` of the whole (`4π`), as the spherical excess `cornerExcess`; in the lettering of `sommerville2_table` the corners `A, B, C, D` have `1/48, 1/24, 1/8, 1/48` -/
theorem sommerville2_solidAngles :
    cornerExcess (!₂[1, 1, 1] : Space) (!₂[0, 0, 0] : Space) (!₂[0, 0, 1] : Space) (!₂[1, -1, 1] : Space) = 4 * π / 48 ∧
      cornerExcess (!₂[0, 0, 0] : Space) (!₂[1, 1, 1] : Space) (!₂[0, 0, 1] : Space) (!₂[1, -1, 1] : Space) = 4 * π / 24 ∧
      cornerExcess (!₂[0, 0, 1] : Space) (!₂[1, 1, 1] : Space) (!₂[0, 0, 0] : Space) (!₂[1, -1, 1] : Space) = 4 * π / 8 ∧
      cornerExcess (!₂[1, -1, 1] : Space) (!₂[1, 1, 1] : Space) (!₂[0, 0, 0] : Space) (!₂[0, 0, 1] : Space) = 4 * π / 48 := by
  sorry

/-- **No. 2 has three right angles at one corner** (Goldberg 1974, Table I): the three face angles at `C (0, 0, 1)` in the lettering of `sommerville2_table` -/
theorem sommerville2_rightAngles :
    InnerProductGeometry.angle ((!₂[1, 1, 1] : Space) - (!₂[0, 0, 1] : Space)) ((!₂[0, 0, 0] : Space) - (!₂[0, 0, 1] : Space)) = π / 2 ∧
      InnerProductGeometry.angle ((!₂[1, 1, 1] : Space) - (!₂[0, 0, 1] : Space)) ((!₂[1, -1, 1] : Space) - (!₂[0, 0, 1] : Space)) = π / 2 ∧
      InnerProductGeometry.angle ((!₂[0, 0, 0] : Space) - (!₂[0, 0, 1] : Space)) ((!₂[1, -1, 1] : Space) - (!₂[0, 0, 1] : Space)) = π / 2 := by
  sorry

/-- **the relations of Sommerville's prism case** (1923, pp. 54–55): with `a² = p² + 4q²`, `b² = p² + q²`, `d = 3q`, `3(a² - b²) = d²`; for No. 1, `p = 2√2 q` gives `AB = 3q`; and `3a² = 4b²` for `a = 2`, `b = √3` -/
theorem sommerville_prism_relations (p q : ℝ) :
    3 * ((p ^ 2 + 4 * q ^ 2) - (p ^ 2 + q ^ 2)) = (3 * q) ^ 2 ∧ (2 * √2 * q) ^ 2 + q ^ 2 = (3 * q) ^ 2 ∧
      3 * (2 : ℝ) ^ 2 = 4 * √3 ^ 2 := by
  sorry

/-- **No. 2 is a member of none of the three families** (Goldberg 1974, p. 354), in the form of lengths: for every `a`, every factor `k` and every order `τ` of the corners of No. 2 (lettering of `sommerville2_table`), the corners of the member `a` of the first, the second and the third family (in the order of the tables), scaled by `k`, do not have the six lengths of No. 2 in the order `τ`. (A similarity between two tetrahedra carries corners to corners, so it would give such a `k` and `τ`.) -/
theorem sommerville2_in_no_family (a k : ℝ) (τ : Equiv.Perm (Fin 4)) :
    (¬ ∀ i j : Fin 4, k * dist (![(!₂[0, 0, 0] : Space), (!₂[1, 0, a] : Space), (!₂[1/2, √3/2, 2*a] : Space), (!₂[0, 0, 3*a] : Space)] i) (![(!₂[0, 0, 0] : Space), (!₂[1, 0, a] : Space), (!₂[1/2, √3/2, 2*a] : Space), (!₂[0, 0, 3*a] : Space)] j) =
      dist (![(!₂[1, 1, 1] : Space), (!₂[0, 0, 0] : Space), (!₂[0, 0, 1] : Space), (!₂[1, -1, 1] : Space)] (τ i)) (![(!₂[1, 1, 1] : Space), (!₂[0, 0, 0] : Space), (!₂[0, 0, 1] : Space), (!₂[1, -1, 1] : Space)] (τ j))) ∧
    (¬ ∀ i j : Fin 4, k * dist (![(!₂[0, 0, 0] : Space), (!₂[1, 0, a] : Space), (!₂[1/2, √3/2, 2*a] : Space), (!₂[0, 0, 3*a/2] : Space)] i) (![(!₂[0, 0, 0] : Space), (!₂[1, 0, a] : Space), (!₂[1/2, √3/2, 2*a] : Space), (!₂[0, 0, 3*a/2] : Space)] j) =
      dist (![(!₂[1, 1, 1] : Space), (!₂[0, 0, 0] : Space), (!₂[0, 0, 1] : Space), (!₂[1, -1, 1] : Space)] (τ i)) (![(!₂[1, 1, 1] : Space), (!₂[0, 0, 0] : Space), (!₂[0, 0, 1] : Space), (!₂[1, -1, 1] : Space)] (τ j))) ∧
    (¬ ∀ i j : Fin 4, k * dist (![(!₂[0, 0, 0] : Space), (!₂[1, 0, a] : Space), (!₂[0, 0, 3*a] : Space), (!₂[3/4, √3/4, 3*a/2] : Space)] i) (![(!₂[0, 0, 0] : Space), (!₂[1, 0, a] : Space), (!₂[0, 0, 3*a] : Space), (!₂[3/4, √3/4, 3*a/2] : Space)] j) =
      dist (![(!₂[1, 1, 1] : Space), (!₂[0, 0, 0] : Space), (!₂[0, 0, 1] : Space), (!₂[1, -1, 1] : Space)] (τ i)) (![(!₂[1, 1, 1] : Space), (!₂[0, 0, 0] : Space), (!₂[0, 0, 1] : Space), (!₂[1, -1, 1] : Space)] (τ j))) := by
  sorry

/-- **No. 4 is a member of none of the three families** (Goldberg 1974, p. 354), in the form of lengths, as `sommerville2_in_no_family` (lettering of `sommerville4_table`) -/
theorem sommerville4_in_no_family (a k : ℝ) (τ : Equiv.Perm (Fin 4)) :
    (¬ ∀ i j : Fin 4, k * dist (![(!₂[0, 0, 0] : Space), (!₂[1, 0, a] : Space), (!₂[1/2, √3/2, 2*a] : Space), (!₂[0, 0, 3*a] : Space)] i) (![(!₂[0, 0, 0] : Space), (!₂[1, 0, a] : Space), (!₂[1/2, √3/2, 2*a] : Space), (!₂[0, 0, 3*a] : Space)] j) =
      dist (![(!₂[0, 0, 0] : Space), (!₂[1, 1, 1] : Space), (!₂[1, -1, 1] : Space), (!₂[1/2, 0, 1] : Space)] (τ i)) (![(!₂[0, 0, 0] : Space), (!₂[1, 1, 1] : Space), (!₂[1, -1, 1] : Space), (!₂[1/2, 0, 1] : Space)] (τ j))) ∧
    (¬ ∀ i j : Fin 4, k * dist (![(!₂[0, 0, 0] : Space), (!₂[1, 0, a] : Space), (!₂[1/2, √3/2, 2*a] : Space), (!₂[0, 0, 3*a/2] : Space)] i) (![(!₂[0, 0, 0] : Space), (!₂[1, 0, a] : Space), (!₂[1/2, √3/2, 2*a] : Space), (!₂[0, 0, 3*a/2] : Space)] j) =
      dist (![(!₂[0, 0, 0] : Space), (!₂[1, 1, 1] : Space), (!₂[1, -1, 1] : Space), (!₂[1/2, 0, 1] : Space)] (τ i)) (![(!₂[0, 0, 0] : Space), (!₂[1, 1, 1] : Space), (!₂[1, -1, 1] : Space), (!₂[1/2, 0, 1] : Space)] (τ j))) ∧
    (¬ ∀ i j : Fin 4, k * dist (![(!₂[0, 0, 0] : Space), (!₂[1, 0, a] : Space), (!₂[0, 0, 3*a] : Space), (!₂[3/4, √3/4, 3*a/2] : Space)] i) (![(!₂[0, 0, 0] : Space), (!₂[1, 0, a] : Space), (!₂[0, 0, 3*a] : Space), (!₂[3/4, √3/4, 3*a/2] : Space)] j) =
      dist (![(!₂[0, 0, 0] : Space), (!₂[1, 1, 1] : Space), (!₂[1, -1, 1] : Space), (!₂[1/2, 0, 1] : Space)] (τ i)) (![(!₂[0, 0, 0] : Space), (!₂[1, 1, 1] : Space), (!₂[1, -1, 1] : Space), (!₂[1/2, 0, 1] : Space)] (τ j))) := by
  sorry

/-- **`T₂` is unsymmetric** (Goldberg 1974, Table I and p. 349), in the form of lengths: the only order `τ` of the corners of `T₂` (lettering of `baumgartnerT2_table`) that keeps all six lengths is the identity. (A direct congruence of `T₂` with its mirror image would give a symmetry of `T₂` that reverses orientation, and a symmetry carries corners to corners keeping the lengths; so `T₂` is not directly congruent to its mirror image.) -/
theorem baumgartnerT2_no_symmetry (τ : Equiv.Perm (Fin 4))
    (h : ∀ i j : Fin 4, dist (![(!₂[1, 1, 1] : Space), (!₂[0, 0, 0] : Space), (!₂[0, 0, 2] : Space), (!₂[1/2, -1/2, 3/2] : Space)] (τ i)) (![(!₂[1, 1, 1] : Space), (!₂[0, 0, 0] : Space), (!₂[0, 0, 2] : Space), (!₂[1/2, -1/2, 3/2] : Space)] (τ j)) = dist (![(!₂[1, 1, 1] : Space), (!₂[0, 0, 0] : Space), (!₂[0, 0, 2] : Space), (!₂[1/2, -1/2, 3/2] : Space)] i) (![(!₂[1, 1, 1] : Space), (!₂[0, 0, 0] : Space), (!₂[0, 0, 2] : Space), (!₂[1/2, -1/2, 3/2] : Space)] j)) :
    τ = 1 := by
  sorry

/-- **Goldberg's prism (1974, Section 3): the three tetrahedra `ABCD`, `BCDE`, `CDEF` are congruent.** With `E (1, 0, 4a)` and `F (1/2, √3/2, 5a)` the next two points of the prism, `BCDE` and `CDEF` have the six lengths of `ABCD` (`goldbergTetra1_table`: `b, c, 3a, b, c, b`) in the same vertex order; this gives the printed lengths `DE = EF = b`, `CE = DF = c` -/
theorem goldberg_prism_tetrahedra (a : ℝ) (ha : 0 < a) :
    ScaledLengths (1) (!₂[1, 0, a] : Space) (!₂[1/2, √3/2, 2*a] : Space) (!₂[0, 0, 3*a] : Space) (!₂[1, 0, 4*a] : Space) (√(1 + a ^ 2)) (√(1 + 4 * a ^ 2)) (3 * a) (√(1 + a ^ 2)) (√(1 + 4 * a ^ 2)) (√(1 + a ^ 2)) ∧
      ScaledLengths (1) (!₂[1/2, √3/2, 2*a] : Space) (!₂[0, 0, 3*a] : Space) (!₂[1, 0, 4*a] : Space) (!₂[1/2, √3/2, 5*a] : Space) (√(1 + a ^ 2)) (√(1 + 4 * a ^ 2)) (3 * a) (√(1 + a ^ 2)) (√(1 + 4 * a ^ 2)) (√(1 + a ^ 2)) := by
  sorry

/-- **Goldberg's Table II, header: the first family at `α = π/3` is Sommerville's No. 1.** The member `a = √2/4` (`a² = 1/8`), scaled by `2√6/3`, with its corners in the order `A, B, D, C`, has the six lengths of the row of No. 1 in Table I (`sommerville1_table`) -/
theorem goldbergTetra1_member_sommerville1  :
    ScaledLengths (2 * √6 / 3) (!₂[0, 0, 0] : Space) (!₂[1, 0, √2/4] : Space) (!₂[0, 0, 3*√2/4] : Space) (!₂[1/2, √3/2, √2/2] : Space) (√3) (√3) (2) (2) (√3) (√3) := by
  sorry

/-- **Goldberg's Table II, header: the second family at `α = π/4` is Sommerville's No. 3.** The member `a = √2/2` (`a² = 1/2`), scaled by `2√6/3`, with its corners in the order `A, G, C, B`, has the six lengths of the row of No. 3 in Table I (`sommerville3_table`) -/
theorem goldbergTetra2_member_sommerville3  :
    ScaledLengths (2 * √6 / 3) (!₂[0, 0, 0] : Space) (!₂[0, 0, 3*√2/4] : Space) (!₂[1/2, √3/2, √2] : Space) (!₂[1, 0, √2/2] : Space) (√3) (2 * √2) (2) (√3) (√3) (2) := by
  sorry

/-- **Goldberg's Table II, header: the second family at `α = π/3` is Baumgartner's `T₂`.** The member `a = √2/4`, scaled by `2√6/3`, with its corners in the order `B, C, A, G`, has the six lengths of the row of `T₂` in Table I (`baumgartnerT2_table`) -/
theorem goldbergTetra2_member_baumgartnerT2  :
    ScaledLengths (2 * √6 / 3) (!₂[1, 0, √2/4] : Space) (!₂[1/2, √3/2, √2/2] : Space) (!₂[0, 0, 0] : Space) (!₂[0, 0, 3*√2/8] : Space) (√3) (√3) (√11 / 2) (2) (√11 / 2) (√3 / 2) := by
  sorry

/-- **Goldberg's Table II, header: the third family at `α = π/3` is Baumgartner's `T₂`.** The member `a = √2/4`, scaled by `2√6/3`, with its corners in the order `A, D, B, H`, has the six lengths of the row of `T₂` in Table I (`baumgartnerT2_table`) -/
theorem goldbergTetra3_member_baumgartnerT2  :
    ScaledLengths (2 * √6 / 3) (!₂[0, 0, 0] : Space) (!₂[0, 0, 3*√2/4] : Space) (!₂[1, 0, √2/4] : Space) (!₂[3/4, √3/4, 3*√2/8] : Space) (√3) (√3) (√11 / 2) (2) (√11 / 2) (√3 / 2) := by
  sorry

/-- **No. 2 is half of No. 1 and half of No. 3** (Goldberg 1974, Table I and p. 349). `M (0, 0, 1)` is the midpoint of the edge `PQ` of No. 1 (`P (0, 0, 0)`, `Q (0, 0, 2)`, `R (1, 1, 1)`, `S (1, -1, 1)`) and of the edge `RT` of No. 3 (`P, R, S, T (-1, -1, 1)`). The halves `PMRS` and `QMRS` of No. 1 and the halves `PMRS` and `PMTS` of No. 3 have the same six lengths in the same vertex order; `PMRS` is `sommerville2` -/
theorem sommerville2_halves  :
    ScaledLengths (1) (!₂[0, 0, 0] : Space) (!₂[0, 0, 1] : Space) (!₂[1, 1, 1] : Space) (!₂[1, -1, 1] : Space) (1) (√3) (√3) (√2) (√2) (2) ∧
      ScaledLengths (1) (!₂[0, 0, 2] : Space) (!₂[0, 0, 1] : Space) (!₂[1, 1, 1] : Space) (!₂[1, -1, 1] : Space) (1) (√3) (√3) (√2) (√2) (2) ∧
      ScaledLengths (1) (!₂[0, 0, 0] : Space) (!₂[0, 0, 1] : Space) (!₂[-1, -1, 1] : Space) (!₂[1, -1, 1] : Space) (1) (√3) (√3) (√2) (√2) (2) := by
  sorry

/-- **No. 4 is a quarter of No. 1: the four parts about the centre are congruent** (Goldberg 1974, p. 349). `Z (1/2, 0, 1)` is at the distance `√5/2` from the four corners of No. 1; the four tetrahedra on `Z` and the faces `PRS`, `QRS`, `RPQ`, `SPQ` have the same six lengths in the same vertex order; `ZPRS` is `sommerville4` -/
theorem sommerville4_quarters  :
    ScaledLengths (1) (!₂[1/2, 0, 1] : Space) (!₂[0, 0, 0] : Space) (!₂[1, 1, 1] : Space) (!₂[1, -1, 1] : Space) (√5 / 2) (√5 / 2) (√5 / 2) (√3) (√3) (2) ∧
      ScaledLengths (1) (!₂[1/2, 0, 1] : Space) (!₂[0, 0, 2] : Space) (!₂[1, 1, 1] : Space) (!₂[1, -1, 1] : Space) (√5 / 2) (√5 / 2) (√5 / 2) (√3) (√3) (2) ∧
      ScaledLengths (1) (!₂[1/2, 0, 1] : Space) (!₂[1, 1, 1] : Space) (!₂[0, 0, 0] : Space) (!₂[0, 0, 2] : Space) (√5 / 2) (√5 / 2) (√5 / 2) (√3) (√3) (2) ∧
      ScaledLengths (1) (!₂[1/2, 0, 1] : Space) (!₂[1, -1, 1] : Space) (!₂[0, 0, 0] : Space) (!₂[0, 0, 2] : Space) (√5 / 2) (√5 / 2) (√5 / 2) (√3) (√3) (2) := by
  sorry

/-- **`T₂` is half of No. 1** (Goldberg 1974, Table I and p. 349). `N (1/2, -1/2, 3/2)` is the midpoint of the edge `QS` of No. 1; the halves `PRNQ` (`baumgartnerT2`) and `RPNS` have the same six lengths in the same vertex order (the half-turn about the line through `N` and the midpoint of `PR` exchanges them) -/
theorem baumgartnerT2_halves  :
    ScaledLengths (1) (!₂[0, 0, 0] : Space) (!₂[1, 1, 1] : Space) (!₂[1/2, -1/2, 3/2] : Space) (!₂[0, 0, 2] : Space) (√3) (√11 / 2) (2) (√11 / 2) (√3) (√3 / 2) ∧
      ScaledLengths (1) (!₂[1, 1, 1] : Space) (!₂[0, 0, 0] : Space) (!₂[1/2, -1/2, 3/2] : Space) (!₂[1, -1, 1] : Space) (√3) (√11 / 2) (2) (√11 / 2) (√3) (√3 / 2) := by
  sorry

/-- **Hill's `BCDH` (1895, p. 50) and its type.** `O` is the midpoint of Hill's `AD` and `H` the reflection of Hill's `C` in `O` (in Goldberg's coordinates `H (1/2, √3/2, -a)`). Hill's printed lengths `BH = BC = 2`, `BD = DC = √(r² + 1)`, `HC = 2√(4 - r²)`, `HD = √(9 - 3r²)` hold (first part, in the order `BH, BC, BD, HC, HD, CD`, scale `2r/√3` as in `hill_first_type`); and `BCDH` is a tetrahedron of the second type with the parameter `R`, `R²(4 - r²) = r²`: with the scale `2R/√3` its corners `B, H, C, D` have the lengths of `B, A, D, J` of `hill_second_type` at `R` (second part) -/
theorem hill_BCDH (a r R : ℝ) (ha : 0 < a) (hr : 0 < r) (hR : 0 < R) (hrel : 4 * r ^ 2 * a ^ 2 = 3 - r ^ 2) (hRr : R ^ 2 * (4 - r ^ 2) = r ^ 2) :
    ScaledLengths (2 * r / √3) (!₂[1, 0, a] : Space) (!₂[1/2, √3/2, -a] : Space) (!₂[0, 0, 3*a] : Space) (!₂[1/2, √3/2, 2*a] : Space) (2) (2) (√(r ^ 2 + 1)) (2 * √(4 - r ^ 2)) (√(9 - 3 * r ^ 2)) (√(r ^ 2 + 1)) ∧
      ScaledLengths (2 * R / √3) (!₂[1, 0, a] : Space) (!₂[1/2, √3/2, -a] : Space) (!₂[0, 0, 3*a] : Space) (!₂[1/2, √3/2, 2*a] : Space) (√(R ^ 2 + 1)) (√(R ^ 2 + 1)) (√(5 * R ^ 2 + 1) / 2) (2) (√(9 - 3 * R ^ 2) / 2) (√(5 * R ^ 2 + 1) / 2) := by
  sorry

/-- **Hill's `APOC` (1895, p. 53).** `P` is the midpoint of Hill's `BC` and `O` the midpoint of his `AD` (in Goldberg's coordinates `P (1/2, 0, 2a)`, `O (1/4, √3/4, a)`; Hill's `C` is Goldberg's `D`). Hill's printed lengths `PA = OC = √(4 - r²)`, `PO = AO = PC = 1`, `AC = √(9 - 3r²)` (in the order `AP, AO, AC, PO, PC, OC`) and `PD = OB = r`, scale `2r/√3` -/
theorem hill_APOC (a r : ℝ) (ha : 0 < a) (hr : 0 < r) (hrel : 4 * r ^ 2 * a ^ 2 = 3 - r ^ 2) :
    ScaledLengths (2 * r / √3) (!₂[0, 0, 0] : Space) (!₂[1/2, 0, 2*a] : Space) (!₂[1/4, √3/4, a] : Space) (!₂[0, 0, 3*a] : Space) (√(4 - r ^ 2)) (1) (√(9 - 3 * r ^ 2)) (1) (1) (√(4 - r ^ 2)) ∧
      2 * r / √3 * dist (!₂[1/2, 0, 2*a] : Space) (!₂[1/2, √3/2, 2*a] : Space) = r ∧
      2 * r / √3 * dist (!₂[1/4, √3/4, a] : Space) (!₂[1, 0, a] : Space) = r := by
  sorry

/-- **Hill's Art. 9 (A): the halves `ABEO` and `DBEO` of `ABOD`, and `ABEO` is of the first type with `r² = 1`.** Hill's tetrahedron at `r² = 2` is placed as in `hill_sommerville1` (`A (0, 0, 0)`, `B (1, 1, 1)`, `C (1, -1, 1)`, `D (0, 0, 2)`); `O (1, 0, 1)` is the midpoint of `BC` and `E (0, 0, 1)` the midpoint of `AD`. Hill's printed lengths `AB = √3`, `AE = OE = BO = 1`, `AO = BE = √2` (first part); `DBEO` has the same six lengths with `B, E, O` fixed, so the two halves are mirror images in the plane `BEO` (second part); scaled by `√2`, `A, E, B, O` have the lengths `√2, √6, 2, 2, √2, √2` of `A, B, C, D` of the first type at `r = 1` (third part) -/
theorem hill_ABEO  :
    ScaledLengths (1) (!₂[0, 0, 0] : Space) (!₂[1, 1, 1] : Space) (!₂[0, 0, 1] : Space) (!₂[1, 0, 1] : Space) (√3) (1) (√2) (√2) (1) (1) ∧
      ScaledLengths (1) (!₂[0, 0, 2] : Space) (!₂[1, 1, 1] : Space) (!₂[0, 0, 1] : Space) (!₂[1, 0, 1] : Space) (√3) (1) (√2) (√2) (1) (1) ∧
      ScaledLengths (√2) (!₂[0, 0, 0] : Space) (!₂[0, 0, 1] : Space) (!₂[1, 1, 1] : Space) (!₂[1, 0, 1] : Space) (√2) (√6) (2) (2) (√2) (√2) := by
  sorry

/-- **Hill's Art. 9 (B): `M` is equidistant from `A, B, C, D`; the halves `MPDB` and `MPAB` of `MABD`; `MPDB` is of the third type with `r² = 1`.** Placement as in `hill_ABEO`; `M (1/2, 0, 1)`, and `P (0, 0, 1)` is the midpoint of `AD`. `MA = MB = MC = MD = √5/2` (first four parts); Hill's printed lengths `MP = 1/2`, `MD = MB = √5/2`, `PD = 1`, `PB = √2`, `DB = √3` (fifth part); `MPAB` has the same six lengths with `M, P, B` fixed, so the two halves are mirror images in the plane `MPB` (sixth part); scaled by `√2`, `D, B, M, P` have the lengths `√6, √10/2, √2, √10/2, 2, √2/2` of `A, C, K, B` of the third type at `r = 1` (last part) -/
theorem hill_MPDB  :
    1 * dist (!₂[1/2, 0, 1] : Space) (!₂[0, 0, 0] : Space) = √5 / 2 ∧
      1 * dist (!₂[1/2, 0, 1] : Space) (!₂[1, 1, 1] : Space) = √5 / 2 ∧
      1 * dist (!₂[1/2, 0, 1] : Space) (!₂[1, -1, 1] : Space) = √5 / 2 ∧
      1 * dist (!₂[1/2, 0, 1] : Space) (!₂[0, 0, 2] : Space) = √5 / 2 ∧
      ScaledLengths (1) (!₂[1/2, 0, 1] : Space) (!₂[0, 0, 1] : Space) (!₂[0, 0, 2] : Space) (!₂[1, 1, 1] : Space) (1 / 2) (√5 / 2) (√5 / 2) (1) (√2) (√3) ∧
      ScaledLengths (1) (!₂[1/2, 0, 1] : Space) (!₂[0, 0, 1] : Space) (!₂[0, 0, 0] : Space) (!₂[1, 1, 1] : Space) (1 / 2) (√5 / 2) (√5 / 2) (1) (√2) (√3) ∧
      ScaledLengths (√2) (!₂[0, 0, 2] : Space) (!₂[1, 1, 1] : Space) (!₂[1/2, 0, 1] : Space) (!₂[0, 0, 1] : Space) (√6) (√10 / 2) (√2) (√10 / 2) (2) (√2 / 2) := by
  sorry

/-- **Hill's Art. 9 (B), p. 52: the radius of the circle through `A, B, D` is `3√2/4`.** The point `X (1/4, 1/4, 1)` is at the distance `3√2/4` from `A (0, 0, 0)`, `B (1, 1, 1)` and `D (0, 0, 2)` and lies in their plane (`X = B/4 + 3D/8`, `A` the origin) -/
theorem hill_circle_ABD  :
    1 * dist (!₂[1/4, 1/4, 1] : Space) (!₂[0, 0, 0] : Space) = 3 * √2 / 4 ∧
      1 * dist (!₂[1/4, 1/4, 1] : Space) (!₂[1, 1, 1] : Space) = 3 * √2 / 4 ∧
      1 * dist (!₂[1/4, 1/4, 1] : Space) (!₂[0, 0, 2] : Space) = 3 * √2 / 4 ∧
      (!₂[1/4, 1/4, 1] : Space) = (1 / 4 : ℝ) • (!₂[1, 1, 1] : Space) + (3 / 8 : ℝ) • (!₂[0, 0, 2] : Space) := by
  sorry

/-- **Goldberg's Table II: the first family is 1/3 of the triangular prism, the second and the third are 1/2 of the first.** The prism over the triangle of edge `1` (area `√3/4`) cut off at the heights of `A, B, C` and `D, E, F` has the volume `(√3/4) · 3a`; the volumes are `√3 a/4`, `√3 a/8`, `√3 a/8` (Lebesgue measure) -/
theorem goldbergFamilies_volume (a : ℝ) (ha : 0 < a) :
    MeasureTheory.volume (goldbergTetra1 a) = ENNReal.ofReal (√3 * a / 4) ∧
      MeasureTheory.volume (goldbergTetra2 a) = ENNReal.ofReal (√3 * a / 8) ∧
      MeasureTheory.volume (goldbergTetra3 a) = ENNReal.ofReal (√3 * a / 8) := by
  sorry

/-- **Goldberg's Table I, the fractions** (No. 2 = 1/2 of No. 1 = 1/2 of No. 3, No. 3 = 1/12 of the cube, No. 4 = 1/4 of No. 1, `T₂` = 1/2 of No. 1): the volumes of No. 1 to No. 4 and `T₂` are `2/3`, `1/3`, `2/3`, `1/6`, `1/3` (Lebesgue measure; the cube `[-1, 1]³` of No. 3 has the volume `8`) -/
theorem tableI_volume  :
    MeasureTheory.volume sommerville1 = ENNReal.ofReal (2 / 3) ∧
      MeasureTheory.volume sommerville2 = ENNReal.ofReal (1 / 3) ∧
      MeasureTheory.volume sommerville3 = ENNReal.ofReal (2 / 3) ∧
      MeasureTheory.volume sommerville4 = ENNReal.ofReal (1 / 6) ∧
      MeasureTheory.volume baumgartnerT2 = ENNReal.ofReal (1 / 3) := by
  sorry

/-- **Hill's volume of the first type, `(1/3) r² √(3 - r²)`** (1895, p. 47; Hill's unit `a = 1`). For `0 < r² < 3` the tetrahedron with the corners `A (0, 0, 0)`, `B (2r/√3, 0, s/√3)`, `C (0, 0, √3 s)`, `D (r/√3, r, 2s/√3)`, `s = √(3 - r²)` (Goldberg's member `a = s/2r` of the first family, scaled by `2r/√3`), has Hill's six lengths `AB = BD = DC = √(r² + 1)`, `AC = √(9 - 3r²)`, `AD = BC = 2` (first part), and its volume (Lebesgue measure) is `r² √(3 - r²)/3` (second part) -/
theorem hill_first_type_volume (r : ℝ) (hr : 0 < r) (hr3 : r ^ 2 < 3) :
    ScaledLengths (1) (!₂[0, 0, 0] : Space) (!₂[2*r*√3/3, 0, √3*√(3 - r ^ 2)/3] : Space) (!₂[0, 0, √3*√(3 - r ^ 2)] : Space) (!₂[r*√3/3, r, 2*√3*√(3 - r ^ 2)/3] : Space) (√(r ^ 2 + 1)) (√(9 - 3 * r ^ 2)) (2) (2) (√(r ^ 2 + 1)) (√(r ^ 2 + 1)) ∧
      MeasureTheory.volume (convexHull ℝ {(!₂[0, 0, 0] : Space), (!₂[2*r*√3/3, 0, √3*√(3 - r ^ 2)/3] : Space), (!₂[0, 0, √3*√(3 - r ^ 2)] : Space), (!₂[r*√3/3, r, 2*√3*√(3 - r ^ 2)/3] : Space)}) = ENNReal.ofReal (r ^ 2 * √(3 - r ^ 2) / 3) := by
  sorry


/-! ## Congruence: from lengths, corners, direct and mirror images

`CongruentSets P Q`: an isometry of space carries `P` onto `Q`; `scaleSet k P` is `k` times `P`; `isoDet g` is the
determinant of the isometry `g` (`1` direct, `-1` mirror image); `edgeDet A B C D` is the determinant of the edge
vectors. Six lengths in a vertex order give a congruence; a congruence of tetrahedra carries corners to corners;
an isometry multiplies the determinant of the edge vectors by its own determinant, so for corners not in one plane the signs
tell a direct congruence from a mirror image. With these: Hill's three types and the
special members as congruences, No. 2 and No. 4 congruent to no similar copy of a member, `T₂` with no symmetry,
Hill's halves as mirror images, the parts of Table I, Goldberg's screw and the half-turn of `ABCD`, and the
correspondence of Hill's `r` with Goldberg's `a`. -/

/-- **Six lengths in a vertex order fix a tetrahedron up to congruence.** If the corners `A, B, C, D` and `A', B', C', D'` of two tetrahedra of space have the same six lengths in this order, an isometry of space carries each corner to the corresponding corner and the first tetrahedron onto the second. (This turns every statement of six lengths in this file into a congruence.) -/
theorem congruent_of_six_lengths (A B C D A' B' C' D' : Space) (hAB : dist A B = dist A' B') (hAC : dist A C = dist A' C') (hAD : dist A D = dist A' D') (hBC : dist B C = dist B' C') (hBD : dist B D = dist B' D') (hCD : dist C D = dist C' D') :
    ∃ g : Space ≃ᵃⁱ[ℝ] Space, g A = A' ∧ g B = B' ∧ g C = C' ∧ g D = D' ∧
      g '' convexHull ℝ {A, B, C, D} = convexHull ℝ {A', B', C', D'} := by
  sorry

/-- **`ScaledLengths` identifies the scaled solid up to isometry** (a similarity when `k > 0`; at `k = 0` the scaled solid is a single point). If `k ≥ 0` times the six lengths of `A B C D` are `l₁, …, l₆` (`ScaledLengths`), every tetrahedron `A' B' C' D'` with the six lengths `l₁, …, l₆` in this order is the image of `k` times `A B C D` under an isometry of space, corner by corner. (So each `ScaledLengths` theorem of this file, all with `k > 0`, says: every tetrahedron with the printed lengths is congruent to `k` times the stated solid, a similarity.) -/
theorem similar_of_scaled_lengths (k : ℝ) (hk : 0 ≤ k) (A B C D : Space) (lAB lAC lAD lBC lBD lCD : ℝ)
    (h : ScaledLengths k A B C D lAB lAC lAD lBC lBD lCD) (A' B' C' D' : Space)
    (hAB : dist A' B' = lAB) (hAC : dist A' C' = lAC) (hAD : dist A' D' = lAD) (hBC : dist B' C' = lBC)
    (hBD : dist B' D' = lBD) (hCD : dist C' D' = lCD) :
    ∃ g : Space ≃ᵃⁱ[ℝ] Space, g (k • A) = A' ∧ g (k • B) = B' ∧ g (k • C) = C' ∧ g (k • D) = D' ∧
      g '' scaleSet k (convexHull ℝ {A, B, C, D}) = convexHull ℝ {A', B', C', D'} := by
  sorry

/-- **A congruence of tetrahedra carries corners to corners.** If an isometry of space carries the tetrahedron `A B C D` onto the tetrahedron `A' B' C' D'`, and this has non-zero volume, it carries the set of the four corners onto the set of the four corners -/
theorem congruence_carries_corners (A B C D A' B' C' D' : Space) (g : Space ≃ᵃⁱ[ℝ] Space)
    (h : g '' convexHull ℝ {A, B, C, D} = convexHull ℝ {A', B', C', D'})
    (hv : MeasureTheory.volume (convexHull ℝ ({A', B', C', D'} : Set Space)) ≠ 0) :
    g '' {A, B, C, D} = {A', B', C', D'} := by
  sorry

/-- **Direct or mirror image, by the sign of the determinant of the edge vectors.** An isometry `g` of space multiplies the determinant of the edge vectors of every tetrahedron by its own determinant `isoDet g`: the identity holds for all four points, coplanar or not. When the source determinant is nonzero (corners not in one plane), the sign comparison determines the orientation of the given correspondence of corners: direct when the two determinants agree, a mirror image when they are opposite. (For coplanar corners both determinants are zero, and the reflection in their plane fixes every corner and reverses orientation.) -/
theorem congruence_determinant (g : Space ≃ᵃⁱ[ℝ] Space) (A B C D : Space) :
    edgeDet (g A) (g B) (g C) (g D) = isoDet g * edgeDet A B C D := by
  sorry

/-- **An isometry that fixes the four corners of a tetrahedron with non-zero determinant is the identity** (so the congruence carrying four given corners to four given corners is unique) -/
theorem isometry_fixing_corners (g : Space ≃ᵃⁱ[ℝ] Space) (A B C D : Space) (hv : edgeDet A B C D ≠ 0)
    (hA : g A = A) (hB : g B = B) (hC : g C = C) (hD : g D = D) :
    g = AffineIsometryEquiv.refl ℝ Space := by
  sorry

/-- **Hill's Art. 9: the halves are mirror images** (1895, pp. 41, 51, 52). The halves `ABEO` and `DBEO` of `ABOD` (first part) and the halves `MPDB` and `MPAB` of `MABD` (second part), placed as in `hill_ABEO` and `hill_MPDB`: an isometry with determinant `-1` carries one half onto the other, and every isometry that carries one half onto the other has determinant `-1` (`isoDet`), so the halves are mirror images and are not directly congruent -/
theorem hill_halves_orientation :
    ((∃ g : Space ≃ᵃⁱ[ℝ] Space, isoDet g = -1 ∧ g '' convexHull ℝ {(!₂[0, 0, 0] : Space), (!₂[1, 1, 1] : Space), (!₂[0, 0, 1] : Space), (!₂[1, 0, 1] : Space)} = convexHull ℝ {(!₂[0, 0, 2] : Space), (!₂[1, 1, 1] : Space), (!₂[0, 0, 1] : Space), (!₂[1, 0, 1] : Space)}) ∧
      ∀ g : Space ≃ᵃⁱ[ℝ] Space, g '' convexHull ℝ {(!₂[0, 0, 0] : Space), (!₂[1, 1, 1] : Space), (!₂[0, 0, 1] : Space), (!₂[1, 0, 1] : Space)} = convexHull ℝ {(!₂[0, 0, 2] : Space), (!₂[1, 1, 1] : Space), (!₂[0, 0, 1] : Space), (!₂[1, 0, 1] : Space)} → isoDet g = -1) ∧
      ((∃ g : Space ≃ᵃⁱ[ℝ] Space, isoDet g = -1 ∧ g '' convexHull ℝ {(!₂[1/2, 0, 1] : Space), (!₂[0, 0, 1] : Space), (!₂[0, 0, 2] : Space), (!₂[1, 1, 1] : Space)} = convexHull ℝ {(!₂[1/2, 0, 1] : Space), (!₂[0, 0, 1] : Space), (!₂[0, 0, 0] : Space), (!₂[1, 1, 1] : Space)}) ∧
      ∀ g : Space ≃ᵃⁱ[ℝ] Space, g '' convexHull ℝ {(!₂[1/2, 0, 1] : Space), (!₂[0, 0, 1] : Space), (!₂[0, 0, 2] : Space), (!₂[1, 1, 1] : Space)} = convexHull ℝ {(!₂[1/2, 0, 1] : Space), (!₂[0, 0, 1] : Space), (!₂[0, 0, 0] : Space), (!₂[1, 1, 1] : Space)} → isoDet g = -1) := by
  sorry

/-- **The parts of Goldberg's Table I: direct or mirror congruence** (`isoDet g` is the determinant of the isometry `g`; points as in `sommerville2_halves`, `sommerville4_quarters`, `baumgartnerT2_halves`). Five pairs of parts, each with both a direct congruence and a mirror image between the two parts (the part has a mirror symmetry): the halves `PMRS`, `QMRS` of No. 1; the halves `PMRS`, `PMTS` of No. 3; the quarter `ZPRS` of No. 1 with each of the quarters `ZQRS`, `ZRPQ`, `ZSPQ`. Then the halves `PRNQ`, `RPNS` of No. 1 (`T₂`): a direct congruence exists and every congruence is direct (determinant `1`) -/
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
      ∀ g : Space ≃ᵃⁱ[ℝ] Space, g '' convexHull ℝ {(!₂[0, 0, 0] : Space), (!₂[1, 1, 1] : Space), (!₂[1/2, -1/2, 3/2] : Space), (!₂[0, 0, 2] : Space)} = convexHull ℝ {(!₂[1, 1, 1] : Space), (!₂[0, 0, 0] : Space), (!₂[1/2, -1/2, 3/2] : Space), (!₂[1, -1, 1] : Space)} → isoDet g = 1) := by
  sorry

/-- **`T₂` is unsymmetric** (Goldberg 1974, Table I and p. 349): the only isometry of space that carries `T₂` onto itself is the identity. In particular no isometry that reverses orientation does, so `T₂` is not directly congruent to its mirror image -/
theorem baumgartnerT2_symmetry_trivial (g : Space ≃ᵃⁱ[ℝ] Space) (h : g '' baumgartnerT2 = baumgartnerT2) :
    g = AffineIsometryEquiv.refl ℝ Space := by
  sorry

/-- **No. 2 is a member of none of the three families** (Goldberg 1974, p. 354): for every `a` and every factor `k > 0`, no isometry of space carries `k` times the member `a` of the first, the second or the third family onto No. 2 (`CongruentSets`, `scaleSet`) -/
theorem sommerville2_congruent_to_no_member (a k : ℝ) (hk : 0 < k) :
    ¬ CongruentSets (scaleSet k (goldbergTetra1 a)) sommerville2 ∧
      ¬ CongruentSets (scaleSet k (goldbergTetra2 a)) sommerville2 ∧
      ¬ CongruentSets (scaleSet k (goldbergTetra3 a)) sommerville2 := by
  sorry

/-- **No. 4 is a member of none of the three families** (Goldberg 1974, p. 354): for every `a` and every factor `k > 0`, no isometry of space carries `k` times the member `a` of the first, the second or the third family onto No. 4 (`CongruentSets`, `scaleSet`) -/
theorem sommerville4_congruent_to_no_member (a k : ℝ) (hk : 0 < k) :
    ¬ CongruentSets (scaleSet k (goldbergTetra1 a)) sommerville4 ∧
      ¬ CongruentSets (scaleSet k (goldbergTetra2 a)) sommerville4 ∧
      ¬ CongruentSets (scaleSet k (goldbergTetra3 a)) sommerville4 := by
  sorry

/-- **Goldberg's screw** (1974, Section 3): for every `a > 0` a direct isometry of space (`isoDet g = 1`) carries `A` to `B`, `B` to `C`, `C` to `D`, `D` to `E` and `E` to `F`, hence `ABCD` onto `BCDE` and `BCDE` onto `CDEF`, and moves every point `(1/2, √3/6, z)` of the axis of the prism to `(1/2, √3/6, z + a)`: a rotation about the axis (by 120°, the lateral edge of `A` going to that of `B`) with the rise `a` -/
theorem goldberg_screw (a : ℝ) (ha : 0 < a) :
    ∃ g : Space ≃ᵃⁱ[ℝ] Space, isoDet g = 1 ∧ g (!₂[0, 0, 0] : Space) = (!₂[1, 0, a] : Space) ∧ g (!₂[1, 0, a] : Space) = (!₂[1/2, √3/2, 2*a] : Space) ∧
      g (!₂[1/2, √3/2, 2*a] : Space) = (!₂[0, 0, 3*a] : Space) ∧ g (!₂[0, 0, 3*a] : Space) = (!₂[1, 0, 4*a] : Space) ∧ g (!₂[1, 0, 4*a] : Space) = (!₂[1/2, √3/2, 5*a] : Space) ∧
      ∀ z : ℝ, g (!₂[1/2, √3/6, z] : Space) = (!₂[1/2, √3/6, z + a] : Space) := by
  sorry

/-- **The half-turn of `ABCD`** (Goldberg 1974, Section 3): for every `a > 0` a direct isometry (`isoDet g = 1`) exchanges `A` with `D` and `B` with `C` and fixes the midpoints `G` of `AD` and `H` of `BC`; it carries the half `ABCG` onto `DCBG` (the two halves of the second family) and `ABDH` onto `DCAH` (the two halves of the third family), which are therefore directly congruent -/
theorem goldberg_halfTurn (a : ℝ) (ha : 0 < a) :
    ∃ g : Space ≃ᵃⁱ[ℝ] Space, isoDet g = 1 ∧ g (!₂[0, 0, 0] : Space) = (!₂[0, 0, 3*a] : Space) ∧ g (!₂[1, 0, a] : Space) = (!₂[1/2, √3/2, 2*a] : Space) ∧
      g (!₂[1/2, √3/2, 2*a] : Space) = (!₂[1, 0, a] : Space) ∧ g (!₂[0, 0, 3*a] : Space) = (!₂[0, 0, 0] : Space) ∧ g (!₂[0, 0, 3*a/2] : Space) = (!₂[0, 0, 3*a/2] : Space) ∧
      g (!₂[3/4, √3/4, 3*a/2] : Space) = (!₂[3/4, √3/4, 3*a/2] : Space) := by
  sorry

/-- **Hill's first type is Goldberg's first family, as a congruence.** For `r, a > 0` with `4r²a² = 3 - r²`: every tetrahedron of space whose corners (here named `A, B, C, D` in the order of the six lengths `AB, AC, AD, BC, BD, CD`) are Hill's `A B C D` with Hill's lengths `AB = BD = DC = √(r² + 1)`, `AC = √(9 - 3r²)`, `AD = BC = 2` (his unit) is congruent to the member `a` of the first family scaled by `2r/√3` -/
theorem hill_first_type_congruent (a r : ℝ) (ha : 0 < a) (hr : 0 < r) (hrel : 4 * r ^ 2 * a ^ 2 = 3 - r ^ 2) (A B C D : Space)
    (hAB : dist A B = √(r ^ 2 + 1)) (hAC : dist A C = √(9 - 3 * r ^ 2)) (hAD : dist A D = 2) (hBC : dist B C = 2) (hBD : dist B D = √(r ^ 2 + 1)) (hCD : dist C D = √(r ^ 2 + 1)) :
    CongruentSets (scaleSet (2 * r / √3) (goldbergTetra1 a)) (convexHull ℝ {A, B, C, D}) := by
  sorry

/-- **Hill's second type is Goldberg's second family, as a congruence.** For `r, a > 0` with `4r²a² = 3 - r²`: every tetrahedron of space whose corners (here named `A, B, C, D` in the order of the six lengths `AB, AC, AD, BC, BD, CD`) are Hill's `B D J A` with Hill's lengths `BD = BA = √(r² + 1)`, `BJ = DJ = √(5r² + 1)/2`, `DA = 2`, `JA = √(9 - 3r²)/2` (his unit) is congruent to the member `a` of the second family scaled by `2r/√3` -/
theorem hill_second_type_congruent (a r : ℝ) (ha : 0 < a) (hr : 0 < r) (hrel : 4 * r ^ 2 * a ^ 2 = 3 - r ^ 2) (A B C D : Space)
    (hAB : dist A B = √(r ^ 2 + 1)) (hAC : dist A C = √(5 * r ^ 2 + 1) / 2) (hAD : dist A D = √(r ^ 2 + 1)) (hBC : dist B C = √(5 * r ^ 2 + 1) / 2) (hBD : dist B D = 2) (hCD : dist C D = √(9 - 3 * r ^ 2) / 2) :
    CongruentSets (scaleSet (2 * r / √3) (goldbergTetra2 a)) (convexHull ℝ {A, B, C, D}) := by
  sorry

/-- **Hill's third type is Goldberg's third family, as a congruence.** For `r, a > 0` with `4r²a² = 3 - r²`: every tetrahedron of space whose corners (here named `A, B, C, D` in the order of the six lengths `AB, AC, AD, BC, BD, CD`) are Hill's `A C K B` with Hill's lengths `AC = √(9 - 3r²)`, `AK = CK = √(r² + 9)/2`, `AB = √(r² + 1)`, `CB = 2`, `KB = √(r² + 1)/2` (his unit) is congruent to the member `a` of the third family scaled by `2r/√3` -/
theorem hill_third_type_congruent (a r : ℝ) (ha : 0 < a) (hr : 0 < r) (hrel : 4 * r ^ 2 * a ^ 2 = 3 - r ^ 2) (A B C D : Space)
    (hAB : dist A B = √(9 - 3 * r ^ 2)) (hAC : dist A C = √(r ^ 2 + 9) / 2) (hAD : dist A D = √(r ^ 2 + 1)) (hBC : dist B C = √(r ^ 2 + 9) / 2) (hBD : dist B D = 2) (hCD : dist C D = √(r ^ 2 + 1) / 2) :
    CongruentSets (scaleSet (2 * r / √3) (goldbergTetra3 a)) (convexHull ℝ {A, B, C, D}) := by
  sorry

/-- **The special members of Goldberg's Table II, as congruences**: scaled by `2√6/3`, the member `a = √2/4` (`α = π/3`) of the first family is congruent to No. 1, the member `a = √2/2` (`α = π/4`) of the second family to No. 3, and the members `a = √2/4` of the second and of the third family to `T₂` -/
theorem specialMembers_congruent :
    CongruentSets (scaleSet (2 * √6 / 3) (goldbergTetra1 (√2/4))) sommerville1 ∧
      CongruentSets (scaleSet (2 * √6 / 3) (goldbergTetra2 (√2/2))) sommerville3 ∧
      CongruentSets (scaleSet (2 * √6 / 3) (goldbergTetra2 (√2/4))) baumgartnerT2 ∧
      CongruentSets (scaleSet (2 * √6 / 3) (goldbergTetra3 (√2/4))) baumgartnerT2 := by
  sorry

/-- **Hill's `r` and Goldberg's `a`**: the relation `4r²a² = 3 - r²` matches every `r` with `0 < r² < 3` with some `a > 0`, and every `a > 0` with some such `r`; so Hill's three types (all `0 < r² < 3`) and Goldberg's three families (all `a > 0`) are the same families of shapes -/
theorem hill_goldberg_parameters :
    (∀ r : ℝ, 0 < r → r ^ 2 < 3 → ∃ a : ℝ, 0 < a ∧ 4 * r ^ 2 * a ^ 2 = 3 - r ^ 2) ∧
      ∀ a : ℝ, 0 < a → ∃ r : ℝ, 0 < r ∧ r ^ 2 < 3 ∧ 4 * r ^ 2 * a ^ 2 = 3 - r ^ 2 := by
  sorry


/-! ## The Dehn invariants

`dehnInvariant P` is defined from the set `P` alone (no list of edges is given): the sum over the angle classes `θ`
in `ℝ / ℚπ` of (the length of the set of edge points of `P` with class `θ`) `⊗ θ`. It vanishes for every member of
the three families and for the five tetrahedra of Table I. -/

/-- **the Dehn invariant of every member of the first family is zero** -/
theorem goldbergTetra1_dehnInvariant (a : ℝ) (ha : 0 < a) : dehnInvariant (goldbergTetra1 a) = 0 := by
  sorry

/-- **the Dehn invariant of every member of the second family is zero** -/
theorem goldbergTetra2_dehnInvariant (a : ℝ) (ha : 0 < a) : dehnInvariant (goldbergTetra2 a) = 0 := by
  sorry

/-- **the Dehn invariant of every member of the third family is zero** -/
theorem goldbergTetra3_dehnInvariant (a : ℝ) (ha : 0 < a) : dehnInvariant (goldbergTetra3 a) = 0 := by
  sorry

/-- **the Dehn invariant of Sommerville's No. 1 is zero** -/
theorem sommerville1_dehnInvariant : dehnInvariant sommerville1 = 0 := by
  sorry

/-- **the Dehn invariant of Sommerville's No. 2 is zero** -/
theorem sommerville2_dehnInvariant : dehnInvariant sommerville2 = 0 := by
  sorry

/-- **the Dehn invariant of Sommerville's No. 3 is zero** -/
theorem sommerville3_dehnInvariant : dehnInvariant sommerville3 = 0 := by
  sorry

/-- **the Dehn invariant of Sommerville's No. 4 is zero** -/
theorem sommerville4_dehnInvariant : dehnInvariant sommerville4 = 0 := by
  sorry

/-- **the Dehn invariant of Baumgartner's `T₂` is zero** -/
theorem baumgartnerT2_dehnInvariant : dehnInvariant baumgartnerT2 = 0 := by
  sorry

end GoldbergRevisited
