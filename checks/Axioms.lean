module

public import Solution
public import GoldbergRevisited.TetraControls
public import GoldbergRevisited.TetraDehn
public import GoldbergRevisited.TetraFamDehn
public import GoldbergRevisited.TetraTable
/-! Axioms of every compared theorem and of the library theorems (Dehn invariants, controls). Expected for each:
`[propext, Classical.choice, Quot.sound]`. Run: `lake env lean checks/Axioms.lean`. -/

open GoldbergRevisited

#print axioms goldbergTetra1_fillsSpace
#print axioms goldbergTetra2_fillsSpace
#print axioms goldbergTetra3_fillsSpace
#print axioms sommerville1_fillsSpace
#print axioms sommerville2_fillsSpace
#print axioms sommerville3_fillsSpace
#print axioms sommerville4_fillsSpace
#print axioms baumgartnerT2_fillsSpace
#print axioms sommerville4_dihedralSum
#print axioms sommerville4_dihedralSum_ne_printed
#print axioms baumgartnerT2_dihedralSum
#print axioms baumgartnerT2_AD
#print axioms baumgartnerT2_BD
#print axioms sommerville1_dehnSet
#print axioms sommerville2_dehnSet
#print axioms sommerville3_dehnSet
#print axioms sommerville4_dehnSet
#print axioms baumgartnerT2_dehnSet
#print axioms somm1Shifted_check_fails
#print axioms somm1Shifted_others_pass
#print axioms somm1Wide_vol_fails
#print axioms somm4Wide_vol_fails
#print axioms goldbergTetra1_dehnSet
#print axioms goldbergTetra2_dehnSet
#print axioms goldbergTetra3_dehnSet
#print axioms goldbergTetra1_table
#print axioms goldbergTetra2_table
#print axioms goldbergTetra3_table
#print axioms sommerville1_table
#print axioms sommerville2_table
#print axioms sommerville3_table
#print axioms sommerville4_table
#print axioms baumgartnerT2_table
#print axioms goldbergTetra1_dihedralSum
#print axioms goldbergTetra2_dihedralSum
#print axioms goldbergTetra3_dihedralSum
#print axioms goldbergTetra3_dihedralSum_ne_printed
#print axioms sommerville1_dihedralSum
#print axioms sommerville2_dihedralSum
#print axioms sommerville3_dihedralSum
#print axioms baumgartnerT2_AD_ne_printed
#print axioms hill_first_type
#print axioms hill_second_type
#print axioms hill_third_type
#print axioms hill_sommerville1
#print axioms hill_ABOD_sommerville2
#print axioms hill_MABD_sommerville4
#print axioms edmonds_three_halves
#print axioms edmonds_two_thirds
