module

public import GoldbergRevisited.TetraFamDehn

@[expose] public section

/-!
# The Dehn invariants, in the definitions of the statement file

`dehnInvariant` (`Statement.lean`) is the Dehn invariant of the DehnCanon library (`DehnCanon.Library.dehnSet`) for
sets of Euclidean 3-space, definition for definition (`piRationals` is `ratPi`, `AngleClass` is `Angle`, `DehnValue`
is `DehnSpace`, `stayCone` is `tcone`, `coneLine` is `linSpace`, `wedgePart` is `wedgeSet`, `wedgeSize` is
`wedgeAngle`, `coneClass` is `theta`, `edgeClass` is `edgeAngle`); the two are equal by unfolding
(`dehnInvariant_eq`). The eight theorems of `TetraDehn.lean` and `TetraFamDehn.lean` are restated for `dehnInvariant`.
-/

namespace GoldbergRevisited

theorem dehnInvariant_eq (P : Set Space) : dehnInvariant P = DehnCanon.Library.dehnSet P := rfl

theorem dehnInv_g1 (a : ℝ) (ha : 0 < a) : dehnInvariant (goldbergTetra1 a) = 0 :=
  (dehnInvariant_eq _).trans (goldbergTetra1_dehnSet a ha)

theorem dehnInv_g2 (a : ℝ) (ha : 0 < a) : dehnInvariant (goldbergTetra2 a) = 0 :=
  (dehnInvariant_eq _).trans (goldbergTetra2_dehnSet a ha)

theorem dehnInv_g3 (a : ℝ) (ha : 0 < a) : dehnInvariant (goldbergTetra3 a) = 0 :=
  (dehnInvariant_eq _).trans (goldbergTetra3_dehnSet a ha)

theorem dehnInv_s1 : dehnInvariant sommerville1 = 0 := (dehnInvariant_eq _).trans sommerville1_dehnSet

theorem dehnInv_s2 : dehnInvariant sommerville2 = 0 := (dehnInvariant_eq _).trans sommerville2_dehnSet

theorem dehnInv_s3 : dehnInvariant sommerville3 = 0 := (dehnInvariant_eq _).trans sommerville3_dehnSet

theorem dehnInv_s4 : dehnInvariant sommerville4 = 0 := (dehnInvariant_eq _).trans sommerville4_dehnSet

theorem dehnInv_t2 : dehnInvariant baumgartnerT2 = 0 := (dehnInvariant_eq _).trans baumgartnerT2_dehnSet

end GoldbergRevisited
