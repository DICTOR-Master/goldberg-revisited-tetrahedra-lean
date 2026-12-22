# Claims and the theorems that prove them

Each line: claim :: kind :: checked theorems :: why the theorems prove the claim itself and not only instances of it.
`FillsSpace P`: `P` is compact and convex with non-empty interior, and countably many isometric copies cover space, have
pairwise disjoint interiors and are locally finite.

- Theorem 1, every member of Goldberg's three families of tetrahedra fills space :: construction :: goldbergTetra1_fillsSpace, goldbergTetra2_fillsSpace, goldbergTetra3_fillsSpace :: each theorem is quantified over every a > 0 (edge e = 1 of the prism section, no loss up to similarity)
- Theorem 1, Sommerville's Nos. 1–4 and Baumgartner's T2 fill space :: construction :: sommerville1_fillsSpace, sommerville2_fillsSpace, sommerville3_fillsSpace, sommerville4_fillsSpace, baumgartnerT2_fillsSpace :: one fixed solid each, given by its corners; periodic tilings certified in the kernel
- Proposition 3, the angle sum of Sommerville No. 4 is 31π/12 (465°), not the printed 7π/3 (420°) :: classification :: sommerville4_dihedralSum, sommerville4_dihedralSum_ne_printed :: the sum of the six dihedral angles of the stated solid, and its inequality with the printed value
- Proposition 3, the angle sum of T2 is 7π/3, and its angles at AD and BD are exchanged in the print :: classification :: baumgartnerT2_dihedralSum, baumgartnerT2_AD, baumgartnerT2_BD :: the dihedral angles at the two edges as exact arc cosines
Proved in the library but not among the compared theorems: Proposition 4, the Dehn invariant of every member of the three families (every a > 0) and of the five tetrahedra of Table I is zero (TetraFamDehn.lean, TetraDehn.lean; standard axioms, checks/Axioms.lean).
Not formalised: the exact check of the printed table cells (Section 4, computer algebra outside Lean); the identifications with Hill's types (Section 2, an exact computation outside Lean); that the tilings are face to face or use directly congruent copies only; which tetrahedra fill space (open).
