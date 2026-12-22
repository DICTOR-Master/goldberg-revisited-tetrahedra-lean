module

public import GoldbergRevisited.Tiling

@[expose] public section

/-!
# The first piece: the centre pyramid of the cube

The piece: the convex hull of the face `z = 0` of the unit cube and the centre `(1/2, 1/2, 1/2)`. The certificate:
six copies, one on each face of the cube (rotations about the centre by signed permutation matrices, all of
determinant 1), the period lattice `ℤ³` (`delta = 1`), reach 1, nine candidate normals (the three axes and the six
face diagonals `x = ±y`, `x = ±z`, `y = ±z` through the centre), and two tetrahedra (the base cut along its diagonal
`x = y`), each of volume `1/12`: `6 · (1/12 + 1/12) = 1`.

`pyrCert_check`: the check passes (`decide +kernel`). Negative controls: `shifted_check_fails` (the top copy moved by
`(1/10, 0, 0)`: the separation check fails, every other check passes) and `wide_check_fails` (the period lattice
`2ℤ³`: the volume check fails, `1 ≠ 8`, every other check passes).
-/

namespace GoldbergRevisited

open Set

/-- the centre of the unit cube -/
def cen : Q3 := ![1 / 2, 1 / 2, 1 / 2]

/-- the motion `v ↦ A (v - cen) + cen` (a rotation about the centre when `A` is orthogonal of determinant 1) -/
def aboutCentre (A : Fin 3 → Fin 3 → ℚ) : Mot :=
  ⟨A, fun i => cen i - (A i 0 * cen 0 + A i 1 * cen 1 + A i 2 * cen 2)⟩

/-- the corners: the face `z = 0` and the centre -/
def pyrCorners : List Q3 := [![0, 0, 0], ![1, 0, 0], ![1, 1, 0], ![0, 1, 0], ![1 / 2, 1 / 2, 1 / 2]]

/-- the six copies, on the faces `z = 0`, `z = 1`, `x = 0`, `x = 1`, `y = 0`, `y = 1` -/
def pyrMots : Fin 6 → Mot := ![
  aboutCentre ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]],
  aboutCentre ![![1, 0, 0], ![0, -1, 0], ![0, 0, -1]],
  aboutCentre ![![0, 0, 1], ![0, 1, 0], ![-1, 0, 0]],
  aboutCentre ![![0, 0, -1], ![0, 1, 0], ![1, 0, 0]],
  aboutCentre ![![1, 0, 0], ![0, 0, 1], ![0, -1, 0]],
  aboutCentre ![![1, 0, 0], ![0, 0, -1], ![0, 1, 0]]]

/-- the candidate normals: three axes, six diagonals -/
def pyrNormals : List Q3 :=
  [![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![1, -1, 0], ![1, 1, 0], ![1, 0, -1], ![1, 0, 1], ![0, 1, -1], ![0, 1, 1]]

/-- the identity basis of `ℤ³` -/
def idBasis : Fin 3 → Q3 := ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]]

/-- **the certificate for the centre pyramid** -/
def pyrCert : Cert where
  corners := pyrCorners
  m := 6
  mot := pyrMots
  basis := idBasis
  reach := 1
  normals := pyrNormals
  tets := [(0, 1, 2, 4), (0, 2, 3, 4)]

/-- **the certificate checks** -/
theorem pyrCert_check : pyrCert.check = true := by decide +kernel

/-- the volume count: the twelve tetrahedra have total volume 1, the covolume of `ℤ³` -/
theorem pyrCert_vol : pyrCert.volQ = 1 ∧ pyrCert.delta = 1 := by decide +kernel

/-! ## Negative controls -/

/-- the top copy moved by `(1/10, 0, 0)` -/
def shiftedCert : Cert :=
  { pyrCert with
    m := 6
    mot := ![pyrMots 0, ⟨(pyrMots 1).A, (pyrMots 1).t + ![1 / 10, 0, 0]⟩, pyrMots 2, pyrMots 3, pyrMots 4,
      pyrMots 5] }

/-- **negative control 1**: the shifted copy overlaps; the separation check fails -/
theorem shifted_sep_fails : shiftedCert.sepOK = false := by decide +kernel

/-- every other check passes for the shifted certificate (the volume is unchanged) -/
theorem shifted_others_pass : shiftedCert.orthoOK = true ∧ shiftedCert.normalsOK = true ∧
    shiftedCert.detOK = true ∧ shiftedCert.reachOK = true ∧ shiftedCert.tetsIdxOK = true ∧
    shiftedCert.tetSepOK = true ∧ shiftedCert.volOK = true := by decide +kernel

theorem shifted_check_fails : shiftedCert.check = false := by decide +kernel

/-- the period lattice `2ℤ³` -/
def wideCert : Cert := { pyrCert with basis := ![![2, 0, 0], ![0, 2, 0], ![0, 0, 2]] }

/-- **negative control 2**: with the lattice `2ℤ³` the volume check fails (`1 ≠ 8`) -/
theorem wide_vol_fails : wideCert.volOK = false ∧ wideCert.volQ = 1 ∧ wideCert.delta = 8 := by decide +kernel

/-- every other check passes for the wide certificate -/
theorem wide_others_pass : wideCert.orthoOK = true ∧ wideCert.normalsOK = true ∧
    wideCert.detOK = true ∧ wideCert.reachOK = true ∧ wideCert.sepOK = true ∧ wideCert.tetsIdxOK = true ∧
    wideCert.tetSepOK = true := by decide +kernel

theorem wide_check_fails : wideCert.check = false := by decide +kernel

/-! ## The tiling -/

theorem toSp_lit (a b d : ℚ) : toSp ![a, b, d] = !₂[(a : ℝ), b, d] := by
  ext i; fin_cases i <;> rfl

theorem pyrCert_piece : pyrCert.piece = cubePyramid := by
  rw [Cert.piece, hullL, cubePyramid]
  congr 1
  ext z
  simp only [cornerSet, pyrCert, pyrCorners, List.mem_cons, List.not_mem_nil, or_false, mem_ofPred_eq,
    mem_insert_iff, mem_singleton_iff]
  have e0 : toSp ![0, 0, 0] = !₂[0, 0, 0] := by rw [toSp_lit]; simp
  have e1 : toSp ![1, 0, 0] = !₂[1, 0, 0] := by rw [toSp_lit]; simp
  have e2 : toSp ![1, 1, 0] = !₂[1, 1, 0] := by rw [toSp_lit]; simp
  have e3 : toSp ![0, 1, 0] = !₂[0, 1, 0] := by rw [toSp_lit]; simp
  have e4 : toSp ![1 / 2, 1 / 2, 1 / 2] = !₂[1 / 2, 1 / 2, 1 / 2] := by rw [toSp_lit]; simp
  constructor
  · rintro ⟨v, hv, rfl⟩
    rcases hv with rfl | rfl | rfl | rfl | rfl
    · exact Or.inl e0
    · exact Or.inr (Or.inl e1)
    · exact Or.inr (Or.inr (Or.inl e2))
    · exact Or.inr (Or.inr (Or.inr (Or.inl e3)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr e4)))
  · rintro (rfl | rfl | rfl | rfl | rfl)
    · exact ⟨_, Or.inl rfl, e0.symm⟩
    · exact ⟨_, Or.inr (Or.inl rfl), e1.symm⟩
    · exact ⟨_, Or.inr (Or.inr (Or.inl rfl)), e2.symm⟩
    · exact ⟨_, Or.inr (Or.inr (Or.inr (Or.inl rfl))), e3.symm⟩
    · exact ⟨_, Or.inr (Or.inr (Or.inr (Or.inr rfl))), e4.symm⟩

/-- the six placed copies (no translation) -/
noncomputable def pyrMotion (k : Fin 6) : Space ≃ᵃⁱ[ℝ] Space :=
  (pyrCert.mot k).motion (Cert.ortho_of pyrCert_check k) 0

theorem pyrCert_motion (k : Fin 6) (x : Fin 3 → ℤ) :
    pyrCert.motion pyrCert_check k x = (pyrMotion k).trans (intShift x) := by
  ext z i
  have hl : pyrCert.lat x = WithLp.toLp 2 fun i => (x i : ℝ) := by
    ext j
    fin_cases j <;> simp [Cert.lat, pyrCert, idBasis, Fin.sum_univ_three, toSp]
  simp only [Cert.motion, pyrMotion, AffineIsometryEquiv.coe_trans, Function.comp_apply, Mot.motion_apply, hl,
    intShift]
  show _ = ((WithLp.toLp 2 fun i => (x i : ℝ)) + _) i
  simp only [PiLp.add_apply, add_zero]
  ring

/-- **the centre pyramid tiles space**: six copies around the centre of the unit cube and their `ℤ³` translates -/
theorem pyr_tiles_Z3 :
    ∃ g : Fin 6 → Space ≃ᵃⁱ[ℝ] Space,
      IsTiling cubePyramid (fun p : Fin 6 × (Fin 3 → ℤ) => (g p.1).trans (intShift p.2)) := by
  refine ⟨pyrMotion, ?_⟩
  have h := Cert.tiles pyrCert_check
  rw [pyrCert_piece] at h
  have e : (fun p : Fin 6 × (Fin 3 → ℤ) => (pyrMotion p.1).trans (intShift p.2)) =
      fun p : Fin pyrCert.m × (Fin 3 → ℤ) => pyrCert.motion pyrCert_check p.1 p.2 := by
    funext p; rw [pyrCert_motion]
  rw [e]
  exact h

theorem pyr_fillsSpace : FillsSpace cubePyramid :=
  pyrCert_piece ▸ Cert.fillsSpace pyrCert_check

end GoldbergRevisited
