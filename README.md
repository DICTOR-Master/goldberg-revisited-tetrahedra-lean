# Goldberg Revisited (including Hill); the Tetrahedra (Lean 4)

DICTO · Goldberg Revisited (including Hill); the Tetrahedra · with Claude (Anthropic).

Every member of each of Goldberg's three families of tetrahedra (M. Goldberg, "Three infinite families of
tetrahedral space-fillers", J. Combin. Theory A 16 (1974) 348–354; Hill's three types of 1895), Sommerville's four
tetrahedra (1923) and Baumgartner's `T₂` fill space; every length and angle of Goldberg's two tables is proved as a cell of the exact solid (as printed, except the
angles of `T₂` at `AD` and `BD`, which the print exchanges for `φ > 0`; the cell defining `φ` was not read, see CLAIMS.md), and the wrong printed values are proved to fail; Hill's three types are Goldberg's three
families and Hill's `MABD` is Sommerville's No. 4; two exchanged values of Edmonds (2007) are decided; the Dehn
invariants of every family member and of the five tetrahedra of Goldberg's Table I are zero. The other printed values
are compared theorems too, and all hold as printed: Hill's dihedral angles, his `cos CAD`, his footnote formula, his
volume and his special figures; Sommerville's solid angles and prism relations; Edmonds's Proposition 5.1; Goldberg's
prism tetrahedra, special members, halves, quarters and volumes; No. 2 and No. 4 in no family; `T₂` unsymmetric.
Six lengths in a vertex order are proved to fix a tetrahedron up to an isometry of space, a congruence of tetrahedra
to carry corners to corners, and the sign of the determinant of the edge vectors to tell a direct congruence from a
mirror image; with these the identifications are congruences of sets, Hill's halves are mirror images, and
Goldberg's screw is a direct isometry.
Lean `v4.35.0-rc2`, Mathlib `v4.35.0-rc2`. No `sorry` outside `Challenge.lean`, no `native_decide`; axioms
`propext`, `Classical.choice`, `Quot.sound` only.

## Compared statements (`Challenge.lean`, `Solution.lean`, `comparator.json`: 91 selected theorems; the 33 definitions and 3 abbreviations are part of the statement file)

* `goldbergTetra1_fillsSpace`, `goldbergTetra2_fillsSpace`, `goldbergTetra3_fillsSpace` (every `a > 0`).
* `sommerville1_fillsSpace` to `sommerville4_fillsSpace`, `baumgartnerT2_fillsSpace`.
* `sommerville4_dihedralSum` (`31π/12`, 465°) and `sommerville4_dihedralSum_ne_printed` (not the printed 420°);
  `baumgartnerT2_dihedralSum` (`7π/3`); `baumgartnerT2_AD`, `baumgartnerT2_BD` (the angle at Goldberg's `AD` is obtuse,
  cosine `-√3/6`; at `BD` acute, cosine `√3/6`).
* The tables cell by cell (`TetraRow A B C D` = the six lengths and the six dihedral angles, order `AB, AC, AD, BC, BD,
  CD`): `goldbergTetra1_table`, `goldbergTetra2_table`, `goldbergTetra3_table` (Table II, every `a > 0`, in the printed
  forms with `b = √(1 + a²)`, `c = √(1 + 4a²)`, `sin α = b/c`, `sin β = √3 a/2b`, `sin γ = a/c`); `sommerville1_table`
  to `sommerville4_table`, `baumgartnerT2_table` (Table I in Goldberg's lettering).
* The sums: `goldbergTetra1_dihedralSum`, `goldbergTetra2_dihedralSum` (`7π/3`), `goldbergTetra3_dihedralSum`
  (`8π/3 - α`) and `goldbergTetra3_dihedralSum_ne_printed` (not the printed `7π/3 - α`); `sommerville1_dihedralSum` to
  `sommerville3_dihedralSum` (420°, 435°, 420°); `baumgartnerT2_AD_ne_printed` (the printed `90° - φ` fails).
* Hill (`ScaledLengths k A B C D …`: the six lengths in a vertex order, times `k`): `hill_first_type`,
  `hill_second_type`, `hill_third_type` (Hill's printed lengths on Goldberg's corners, `k = 2r/√3`, `4r²a² = 3 - r²`);
  `hill_sommerville1`, `hill_ABOD_sommerville2`, `hill_MABD_sommerville4` (Art. 9).
* Edmonds 2007, case (xi): `edmonds_three_halves`, `edmonds_two_thirds` (at `p = √(3/2)` the equation
  `2∠AB + 3∠BC = 2π` holds and `2∠CA + 3∠AD = 2π` fails; at `p = √(2/3)` the reverse).
* Hill's printed angles and volume: `hill_first_type_angles`, `hill_second_type_angles`, `hill_third_type_angles`
  (`DihedralRow`: the six dihedral angles in the order `AB, AC, AD, BC, BD, CD`, as printed in Arts. 4, 6, 7, for every
  `r, a > 0` with `4r²a² = 3 - r²`); `hill_cos_CAD`; `hill_footnote_formula` (his formula for the cosine of a dihedral
  angle from the six lengths and two face areas, for every tetrahedron with non-degenerate faces; `triArea`);
  `hill_first_type_volume` (`r²√(3 - r²)/3` in Hill's unit, `0 < r² < 3`, Lebesgue measure); `hill_BCDH` (his six
  lengths, and `BCDH` is of the second type with `R²(4 - r²) = r²`); `hill_APOC`; `hill_ABEO`, `hill_MPDB`,
  `hill_circle_ABD` (Art. 9: the halves, their types at `r² = 1`, `M` equidistant, the radius `3√2/4`).
* Sommerville 1923: `sommerville1_solidAngles`, `sommerville2_solidAngles` (`1/24` four times; `1/48, 1/24, 1/8, 1/48`
  of `4π`, as the spherical excess `cornerExcess`); `sommerville2_rightAngles`; `sommerville_prism_relations`. His
  angles of Figs. 7–10 and of p. 57 are the cells of `sommerville1_table` to `sommerville4_table`.
* Edmonds 2007, Proposition 5.1: `edmonds_prop_5_1` (the six cosines, for every tetrahedron with `AB = BC = CD = p`,
  `CA = AD = DB = q`, `q < 2p`, `p < 2q`).
* Goldberg 1974, the other printed statements: `goldberg_prism_tetrahedra` (`ABCD`, `BCDE`, `CDEF` have the same six
  lengths); `goldbergTetra1_member_sommerville1`, `goldbergTetra2_member_sommerville3`,
  `goldbergTetra2_member_baumgartnerT2`, `goldbergTetra3_member_baumgartnerT2` (the special members of Table II);
  `sommerville2_halves`, `sommerville4_quarters`, `baumgartnerT2_halves`; `goldbergFamilies_volume` (`√3a/4`, `√3a/8`,
  `√3a/8`: 1/3 of the prism, and 1/2 of that); `tableI_volume` (`2/3, 1/3, 2/3, 1/6, 1/3`);
  `sommerville2_in_no_family`, `sommerville4_in_no_family`, `baumgartnerT2_no_symmetry` (in the form of lengths, for
  every order of the corners).
* Congruence (`CongruentSets P Q`: an isometry of space carries `P` onto `Q`; `scaleSet k P`; `isoDet g`: the
  determinant of the isometry, `1` direct, `-1` mirror image; `edgeDet A B C D`: the determinant of the edge vectors):
  `congruent_of_six_lengths` (equal six lengths in a vertex order give an isometry, corner to corner and tetrahedron
  onto tetrahedron), `similar_of_scaled_lengths` (the same from a `ScaledLengths` statement: every tetrahedron with
  the printed lengths is the image of `k` times the stated solid), `congruence_carries_corners` (an isometry carrying
  a tetrahedron onto one of non-zero volume carries corners to corners), `congruence_determinant`
  (`edgeDet (g A) (g B) (g C) (g D) = isoDet g * edgeDet A B C D`), `isometry_fixing_corners`.
* With these: `hill_first_type_congruent`, `hill_second_type_congruent`, `hill_third_type_congruent` (every
  tetrahedron with Hill's six lengths is congruent to the member `a` scaled by `2r/√3`); `hill_goldberg_parameters`
  (`4r²a² = 3 - r²` matches all `0 < r² < 3` with all `a > 0`); `specialMembers_congruent`;
  `sommerville2_congruent_to_no_member`, `sommerville4_congruent_to_no_member` (every `a`, every `k > 0`);
  `baumgartnerT2_symmetry_trivial` (the only isometry carrying `T₂` onto itself is the identity);
  `hill_halves_orientation` (the halves `ABEO`, `DBEO` and `MPDB`, `MPAB` are mirror images: a congruence with
  determinant `-1` exists and every congruence between them has determinant `-1`); `tableI_parts_orientation` (the
  halves of No. 1 and of No. 3 that are No. 2, and the quarters that are No. 4: a direct congruence and a mirror image
  both exist; the two halves of No. 1 that are `T₂`: every congruence is direct); `goldberg_screw` (a direct isometry
  carries `A, B, C, D, E` to `B, C, D, E, F` and raises the axis of the prism by `a`); `goldberg_halfTurn` (a direct
  isometry exchanges `A, D` and `B, C` and fixes `G` and `H`: the two halves of the second and of the third family).
* The Dehn invariants (`dehnInvariant P`, defined from the set `P` alone): `goldbergTetra1_dehnInvariant`,
  `goldbergTetra2_dehnInvariant`, `goldbergTetra3_dehnInvariant` (every `a > 0`), `sommerville1_dehnInvariant` to
  `sommerville4_dehnInvariant`, `baumgartnerT2_dehnInvariant`.

## The identifications and their certificates

Two tetrahedra given by corners in a vertex order are identified by their six lengths (`ScaledLengths k A B C D …`:
`k` times the six lengths, order `AB, AC, AD, BC, BD, CD`). Each certificate is: the parameter of the member, the
factor `k`, the order of the corners, and for each of the six lengths `l` the identity `k² · |PQ|² = l²` between the
exact squared distance of the coordinates and the square of the printed value, closed by `linear_combination` with
cofactors of `√n² - n` (and of Hill's relation) computed in exact arithmetic by the generating script.

* Hill's types and Goldberg's families (`hill_first_type`, `hill_second_type`, `hill_third_type`): member `a` with
  `4r²a² = 3 - r²`, `k = 2r/√3`, Hill's `A, B, C, D` = Goldberg's `A, B, D, C`; `BDJA` = `B, C, G, A`; `ACKB` =
  `A, D, H, B`. The dihedral angles (`hill_…_type_angles`) are the cells of Goldberg's Table II at these corners,
  converted: `cos α = √(3 - r²)/2`, `cos(π - 2α) = (r² - 1)/2`, and the like for `β`, `γ` (`TetraValues.lean`).
* The special members: first family, `a² = 1/8`, `k = 2√6/3`, order `A, B, D, C` = No. 1; second family, `a² = 1/2`,
  order `A, G, C, B` = No. 3; second family, `a² = 1/8`, order `B, C, A, G` = `T₂`; third family, `a² = 1/8`, order
  `A, D, B, H` = `T₂` (all `k = 2√6/3`).
* Hill's Art. 9: the `r² = 2` tetrahedron on the corners of No. 1 (`hill_sommerville1`); `ABOD` = No. 2; `MABD` =
  No. 4; `ABEO`, scaled by `√2`, in the order `A, E, B, O` = the first type at `r = 1`; `MPDB`, scaled by `√2`, in
  the order `D, B, M, P` = the third type at `r = 1`; `BCDH`, in the order `B, H, C, D` with `k = 2R/√3`, = the second
  type at `R`, `R²(4 - r²) = r²` (the script derives `16R²a² = 3 - R²`).
* Halves and quarters: the parts have the same six lengths in the same vertex order (`k = 1`).
* Not a member (`sommerville2_in_no_family`, `sommerville4_in_no_family`): the six squared lengths of a member, times
  `k²`, are linear in `k²` and `k²a²`, so they satisfy four linear relations and one inequality free of `a` and `k`
  (`rel1`, `rel2`, `rel3` in `TetraSym.lean`; first family: `AB² = BC² = CD²`, `AC² = BD²`, `3(AC² - AB²) = AD²`,
  `AD² ≤ 9AB²`). The integers `4 · length²` of No. 2 (`12, 8, 16, 4, 12, 8`) and of No. 4 (`12, 12, 5, 16, 5, 5`)
  satisfy them in none of the 24 orders of the corners (`decide`, kernel evaluation). In the same way the only order
  of the corners of `T₂` (`12, 12, 11, 16, 11, 3`) that keeps the six lengths is the identity
  (`baumgartnerT2_no_symmetry`).
* Volumes: `volume_tet` (`TetVolume.lean`): the convex hull of `a, b, c, d` has Lebesgue measure
  `|det(b - a, c - b, d - c)|/6`, exactly (the six orthoschemes of the unit cube, one for each order of the
  coordinates, cover it and meet in null sets, so each has measure `1/6`; an affine map multiplies by `|det|`). Each
  volume statement is this with the determinant computed by the script.
* Congruence (`TetraCongr.lean`): `exists_isometry_of_dist` (two finite families of points with the same mutual
  distances are carried one to the other by an isometry: the linear map on the span of the differences is well
  defined because Gram values are distances, and `LinearIsometry.extend` extends it); corners: an isometry keeps
  volume, and a corner of a tetrahedron of non-zero volume is an extreme point (otherwise, by Krein–Milman, the
  tetrahedron would lie in the hull of the other three corners, of volume zero), and extreme points go to extreme
  points; determinant: the edge vectors are multiplied by the linear part. For a pair of tetrahedra with rational
  corners (`TetraSame.lean`, generated by `scripts/emit_congruence.py`): the integers `4 · length²` of both, a kernel
  evaluation over all 256 maps of corners to corners that lists those that keep the six lengths, and for each of them
  the quotient of the two determinants.
* Solid angles: Sommerville's fractions are stated for the spherical excess at a corner, `cornerExcess A B C D`, the
  sum of the three dihedral angles at the edges through `A` minus `π`; the values follow from the table cells. That
  the spherical excess is the area cut out on the unit sphere (Girard's theorem) is not formalised (Mathlib has no
  area of spherical triangles).

## The modules

* `TetraFamilies.lean`: the first family by Goldberg's screw (three truncated prisms of one column stack to a prism);
  the second and third by the half-turn about the 2-fold axis of `ABCD` and a clipping lemma. The frame and the
  first-family argument are copied from DICTO's Part I entry (PALOMAR-2026-12-06-000062, module `PentaColumns`, piece
  5-XII at `h = 0`). Part I's compared theorems are 5-XII for `a, h > 0` and 5-XI for `0 < l < 1`; the three families
  here (`h = 0`; `l = 0` and `l = 1` of the cut of 5-XI) are not among them. The definition of `FillsSpace` is also that
  of DICTO's Part II and Part III entries (PALOMAR-2026-12-12-000015, PALOMAR-2026-12-19-000331); no theorem is shared
  with them.
* `TetraNo1.lean` … `TetraNo4.lean`, `TetraT2.lean`: tiling certificates (rational motions, period lattice,
  separating normals, volume count) checked by `decide +kernel`; generated by `scripts/tet_certs.py` (exact rational
  simulation of the check) and `scripts/emit_tet_modules.py`. The certificates: No. 1, six copies per period of the
  body-centred cubic lattice with basis `(2, 0, 0)`, `(0, 2, 0)`, `(1, 1, 1)` (signed permutation matrices); No. 2,
  twelve (each copy of No. 1 and its half-turn about the `x`-direction through `(0, 0, 1)`); No. 3, twelve per period
  of `2ℤ³` (the twelve rotations of the cube `[-1, 1]³` that keep an inscribed regular tetrahedron); No. 4, twenty-four
  (each copy of No. 1 cut from its centre into the four cones over its faces); `T₂`, twelve (each copy of No. 1 and its
  half-turn about the axis through `(1/2, 1/2, 1/2)` and `(1/2, -1/2, 3/2)`).
* `TetraAngles.lean`: every dihedral angle of No. 4 and `T₂`, exactly.
* `TetraDehn.lean`: `sommerville1_dehnSet` … `baumgartnerT2_dehnSet`, with the Dehn invariant
  of the `DehnCanon` library (copied word for word from DICTO's entry dehn-canon-lean, PALOMAR-2026-11-20-000003); proof bodies generated by `scripts/emit_dehn.py`.
* `TetraFamDehn.lean`: `goldbergTetra1_dehnSet`, `goldbergTetra2_dehnSet`,
  `goldbergTetra3_dehnSet`: the Dehn invariant of every member of the three families is zero (the angle relations
  `2α + (π − 2α) = π` and their analogues, proved for every `a > 0`); proof bodies generated by
  `scripts/emit_fam_dehn.py` (exact cofactors of `s² − 3` and `a · ai − 1`).
* `TetraTable.lean`: the table cells, sums, Hill and Edmonds statements; helpers `cos_dihedral_of` (the cosine of a
  dihedral angle from the six inner products of the edge vectors at one corner), `dist_eq_of`, `smul_dist_eq_of`;
  cell proofs generated by `scripts/emit_table.py` (exact values and `linear_combination` cofactors from sympy).
* `TetraDehnInv.lean`: `dehnInvariant_eq` (`dehnInvariant P`, the definition of the statement file, equals
  `DehnCanon.Library.dehnSet P` by unfolding) and the eight Dehn theorems for `dehnInvariant`.
* `TetVolume.lean`: `volume_T0_eq` (the orthoscheme has volume exactly `1/6`) and `volume_tet`.
* `TetraValues.lean`: Hill's angles, `cos CAD` and footnote formula (`cos_dihedral_gram`: the cosine of a dihedral
  angle from inner products; `inner_of_dist`: inner products from lengths), Edmonds's Proposition 5.1
  (`edmonds_formulas`), the solid angles (`cornerExcess_of_row`), `dihedral_swap`, `dihedral_rev`.
* `TetraParts.lean`: the lengths of the prism, the special members, the parts, Hill's figures, and the volumes;
  generated by `scripts/emit_values.py` (the module header followed by the generated theorems).
* `TetraSym.lean`: No. 2 and No. 4 in no family, `T₂` without symmetry, in the form of lengths (see above).
* `TetraCongr.lean`, `TetraSame.lean`: the congruence theorems (see above).
* `TetraControls.lean`: negative controls (a moved copy fails the separation check; doubled lattices fail the volume
  check).
* `checks/Axioms.lean`: `#print axioms` for every theorem above.

## The framework

* `GoldbergRevisited/Statement.lean`: `IsConvexBody P` (compact, convex, non-empty interior); `IsTiling P g` (for
  `g : ι → Space ≃ᵃⁱ[ℝ] Space`: `P` is a convex body, `ι` is countable, the copies `g i '' P` cover space, have
  pairwise disjoint interiors, and are locally finite: every bounded set meets only finitely many copies);
  `FillsSpace P` (some such family exists); `intShift` and the piece `cubePyramid` (both from the statement file of Part I; used by no compared statement here); the pieces, `dihedral`,
  `TetraRow`, `ScaledLengths`, `DihedralRow`, `triArea`, `cornerExcess`, `scaleSet`, `CongruentSets`, `isoDet`,
  `edgeDet`; and the Dehn invariant: `piRationals`
  (`ℚπ`), `AngleClass` (`ℝ/ℚπ`), `DehnValue` (`ℝ ⊗ ℝ/ℚπ`), `stayCone` (the directions that stay in the set near a
  point), `coneLine`, `wedgePart`, `wedgeSize`, `coneClass`, `edgeClass` (the angle class of the set at a point: zero
  unless the point is on an edge) and `dehnInvariant` (the sum over the classes `θ` of the length of the set of points
  of class `θ`, `⊗ θ`).
* `GoldbergRevisited/Basic.lean`: rational vectors (`Q3`, `toSp`), the functional `lin n`, separation of convex
  hulls (`hull_sub_le`, `hull_sub_lt`, `volume_hull_inter_of_le`), the linear map with given columns (`colMap`,
  `det_colMap`, `volume_colMap_image`), planes are null.
* `GoldbergRevisited/Volume.lean`: `volume_T0` (the orthoscheme `0 ≤ z₂ ≤ z₁ ≤ z₀ ≤ 1` has volume ≥ 1/6: six
  permuted copies cover the unit cube) and `volume_tet_ge` (the convex hull of `a, b, c, d` has volume
  ≥ `|det(b − a, c − b, d − c)| / 6`). The tiling certificates need only lower bounds; the equalities are in
  `TetVolume.lean`.
* `GoldbergRevisited/Cert.lean`: rational rigid motions `Mot` (`v ↦ A v + t`, `A` orthogonal, checked) as isometries
  of space; hulls of rational point lists; soundness of the separation check (`sepAny_sound`) and of the tetrahedron
  volumes (`volume_tetL_ge`).
* `GoldbergRevisited/Tiling.lean`: the certificate `Cert` (corners, `m` placed copies, period basis, reach, candidate
  normals, tetrahedra), the Boolean `Cert.check`, and the main theorem

  ```lean
  theorem GoldbergRevisited.Cert.tiles {c : Cert} (h : c.check = true) :
      IsTiling c.piece (fun p : Fin c.m × (Fin 3 → ℤ) => c.motion h p.1 p.2)
  ```

  Besides cover and disjointness: the piece is a convex body (`Cert.isConvexBody_piece`: some placed copy has
  positive volume because the tetrahedron volumes add up to `delta > 0`, and a convex set of positive volume has
  non-empty interior since its frontier is null), the index type `Fin m × ℤ³` is countable, and the copies are
  locally finite (`Cert.locFinite`: a copy meeting a set of norm `≤ R₁` has lattice coefficients bounded through the
  dual vectors).

  `c.check` tests: motions orthogonal; normals non-zero; lattice determinant `delta > 0`; the reach bound along the
  dual vectors; a separating plane (one of the normals) for every two placed copies, over all lattice shifts within
  the reach except a copy and itself; the tetrahedra of each copy pairwise separated; total tetrahedron volume
  `= delta`. Proof of the covering: the parts of the translates inside a fundamental domain `F0` of the lattice are
  almost disjoint with total volume ≥ `vol F0`, so the union `U` of all translates has full measure in `F0`; `U` is
  lattice-invariant, so its complement is null; `U` is closed (locally finite), so the complement is an open null
  set, hence empty (the method of `GET.PB_cover` in DICTO's Grünbaum k = 10 entry (PALOMAR-2026-11-20-000013), here for several copies and any
  rational lattice).


Submission, when the author decides: <https://submit.palomar-registry.org/>.
