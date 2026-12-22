# Claims and the theorems that prove them

Goldberg Revisited (including Hill); the Tetrahedra.

Each line: claim :: kind :: checked theorems :: why the theorems prove the claim itself and not only instances of it.
`FillsSpace P`: `P` is compact and convex with non-empty interior, and countably many isometric copies cover space, have
pairwise disjoint interiors and are locally finite.

- Theorem 1, every member of Goldberg's three families of tetrahedra fills space :: construction :: goldbergTetra1_fillsSpace, goldbergTetra2_fillsSpace, goldbergTetra3_fillsSpace :: each theorem is quantified over every a > 0 (edge e = 1 of the prism section, no loss up to similarity)
- Theorem 1, Sommerville's Nos. 1–4 and Baumgartner's T2 fill space :: construction :: sommerville1_fillsSpace, sommerville2_fillsSpace, sommerville3_fillsSpace, sommerville4_fillsSpace, baumgartnerT2_fillsSpace :: one fixed solid each, given by its corners; periodic tilings certified in the kernel
- Proposition 3, the angle sum of Sommerville No. 4 is 31π/12 (465°), not the printed 7π/3 (420°) :: classification :: sommerville4_dihedralSum, sommerville4_dihedralSum_ne_printed :: the sum of the six dihedral angles of the stated solid, and its inequality with the printed value
- Proposition 3, the angle sum of T2 is 7π/3, and its angles at AD and BD are exchanged in the print :: classification :: baumgartnerT2_dihedralSum, baumgartnerT2_AD, baumgartnerT2_BD :: the dihedral angles at the two edges as exact arc cosines
- Section 4, Goldberg's Table II, every printed length and dihedral angle of the three families :: construction :: goldbergTetra1_table, goldbergTetra2_table, goldbergTetra3_table :: each row (`TetraRow`: six lengths and six angles of the stated corners) for every a > 0, in the printed forms (b = √(1 + a²), c = √(1 + 4a²), sin α = b/c, sin β = √3 a/2b, sin γ = a/c)
- Section 4, Goldberg's Table I, every printed length and dihedral angle :: construction :: sommerville1_table, sommerville2_table, sommerville3_table, sommerville4_table, baumgartnerT2_table :: each row in Goldberg's lettering (a labelling matching every printed length); T2 with the angles at AD and BD as computed
- Section 4, the angle sums as printed :: construction :: goldbergTetra1_dihedralSum, goldbergTetra2_dihedralSum, sommerville1_dihedralSum, sommerville2_dihedralSum, sommerville3_dihedralSum :: the sum of the six angles of the stated solid
- Section 4, the third family sums to 8π/3 - α, not the printed 7π/3 - α :: classification :: goldbergTetra3_dihedralSum, goldbergTetra3_dihedralSum_ne_printed :: for every a > 0
- Section 4, the printed 90° - φ at AD of T2 fails :: classification :: baumgartnerT2_AD_ne_printed :: the angle at AD is 90° + φ (sin φ = √3/6)
- Section 2, Hill's three types are Goldberg's three families :: construction :: hill_first_type, hill_second_type, hill_third_type :: for every r and a with 4r²a² = 3 - r² (all 0 < r² < 3), Hill's six printed lengths in his vertex order on Goldberg's corners, scaled by 2r/√3 (`ScaledLengths`: six lengths in order fix a tetrahedron up to isometry)
- Section 2, Hill's Art. 9: the r² = 2 tetrahedron is Sommerville No. 1, ABOD is No. 2, MABD is No. 4 (against Goldberg's "(Not in HILL)") :: construction :: hill_sommerville1, hill_ABOD_sommerville2, hill_MABD_sommerville4 :: Hill's printed lengths on Sommerville's corners
- Section 4.3, Edmonds's two equations of case (xi) belong to the other values of p :: classification :: edmonds_three_halves, edmonds_two_thirds :: at p = √(3/2) and √(2/3), lengths and both equations (one holds, one fails)
Proved in the library but not among the compared theorems: Proposition 4, the Dehn invariant of every member of the three families (every a > 0) and of the five tetrahedra of Table I is zero (TetraFamDehn.lean, TetraDehn.lean; standard axioms, checks/Axioms.lean).
Not formalised: Hill's printed angles and volumes (the identifications are proved through his lengths); that the tilings are face to face or use directly congruent copies only; which tetrahedra fill space (open).
