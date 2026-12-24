module

public import Mathlib

@[expose] public section

/-!
# Goldberg Revisited, the tetrahedra: the definitions of the statements (copied from Challenge.lean)

All the definitions of `Challenge.lean`, copied word for word, in the same order and context, in this one
module: Lean names the auxiliary proof terms of a file after the first definition that needs one and reuses them,
so the comparator accepts the library only when the whole definitions block is one verbatim copy
(`scripts/compare_statements.py` checks this).

A solid `P` in Euclidean 3-space *fills space* (`FillsSpace P`) when some family of isometries of space
(rotations, reflections and translations), indexed by a countable type, carries `P` to copies that form a tiling
(`IsTiling`): `P` is a convex body (compact, convex, non-empty interior), and the copies cover space, have pairwise
disjoint interiors, and are locally finite (every bounded set meets only finitely many copies).

The pieces: Goldberg's three families of tetrahedra (M. Goldberg, "Three infinite families of tetrahedral
space-fillers", J. Combin. Theory A 16 (1974) 348–354), the four tetrahedra of D. M. Y. Sommerville ("Space-filling
tetrahedra in Euclidean space", Proc. Edinburgh Math. Soc. 41 (1923) 49–57) and Baumgartner's `T₂` (Goldberg 1974,
Table I), in coordinates. The dihedral angle of a tetrahedron at an edge is the angle between the components of
the other two edge vectors perpendicular to the edge. The centre pyramid of the cube (`cubePyramid`) and `intShift`
are kept from Part I because the framework modules use them. `DihedralRow`, `triArea` and `cornerExcess` serve the
printed values of Hill and Sommerville; `scaleSet`, `CongruentSets`, `isoDet` and `edgeDet` the congruences; `dehnInvariant` and the definitions before it are the Dehn invariant of the
DehnCanon library, for sets of Euclidean 3-space (`TetraDehnInv.lean` shows the two equal).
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

end GoldbergRevisited
