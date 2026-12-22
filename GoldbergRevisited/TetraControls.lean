module

public import GoldbergRevisited.TetraNo1
public import GoldbergRevisited.TetraNo4

@[expose] public section

/-!
# Negative controls: the certificate check rejects wrong tilings

* `somm1Shifted`: the certificate of Sommerville's No. 1 with its second copy moved by `(1/10, 0, 0)`: the
  separation check fails (the copy overlaps its neighbours); every other check passes, the volume included.
* `somm1Wide`: the same certificate with the period lattice doubled (basis `(4, 0, 0)`, `(0, 4, 0)`, `(2, 2, 2)`):
  the volume check fails (`4 ≠ 32`: six copies of volume `2/3` cannot fill a period of volume 32).
* `somm4Wide`: the certificate of No. 4 with the lattice doubled: the volume check fails (`4 ≠ 32`).
-/

namespace GoldbergRevisited

/-- the second copy of No. 1 moved by `(1/10, 0, 0)` -/
def somm1Shifted : Cert :=
  { somm1Cert with
    mot := ![somm1Mots 0, ⟨(somm1Mots 1).A, (somm1Mots 1).t + ![1 / 10, 0, 0]⟩, somm1Mots 2, somm1Mots 3,
      somm1Mots 4, somm1Mots 5] }

/-- **negative control 1**: the shifted copy overlaps; the separation check fails -/
theorem somm1Shifted_sep_fails : somm1Shifted.sepOK = false := by decide +kernel

/-- every other check passes for the shifted certificate -/
theorem somm1Shifted_others_pass : somm1Shifted.orthoOK = true ∧ somm1Shifted.normalsOK = true ∧
    somm1Shifted.detOK = true ∧ somm1Shifted.reachOK = true ∧ somm1Shifted.tetsIdxOK = true ∧
    somm1Shifted.tetSepOK = true ∧ somm1Shifted.volOK = true := by decide +kernel

theorem somm1Shifted_check_fails : somm1Shifted.check = false := by decide +kernel

/-- the period lattice of No. 1 doubled -/
def somm1Wide : Cert := { somm1Cert with basis := ![![4, 0, 0], ![0, 4, 0], ![2, 2, 2]] }

/-- **negative control 2**: with the doubled lattice the volume check fails (`4 ≠ 32`) -/
theorem somm1Wide_vol_fails : somm1Wide.volOK = false ∧ somm1Wide.volQ = 4 ∧ somm1Wide.delta = 32 := by
  decide +kernel

/-- the period lattice of No. 4 doubled -/
def somm4Wide : Cert := { somm4Cert with basis := ![![4, 0, 0], ![0, 4, 0], ![2, 2, 2]] }

/-- **negative control 3**: with the doubled lattice the volume check of No. 4 fails (`4 ≠ 32`) -/
theorem somm4Wide_vol_fails : somm4Wide.volOK = false ∧ somm4Wide.volQ = 4 ∧ somm4Wide.delta = 32 := by
  decide +kernel

end GoldbergRevisited
