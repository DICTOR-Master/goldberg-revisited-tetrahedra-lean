module

public import GoldbergRevisited.Cert

@[expose] public section

/-!
# A checked certificate gives a tiling

`Cert.tiles`: if `c.check = true` (decided in the kernel), the copies `c.motion h k x '' c.piece` — the piece moved
by the `k`-th rational rigid motion and translated by the lattice vector with integer coordinates `x` — cover space
and have pairwise disjoint interiors.

Proof. Disjointness: a placed copy and a lattice translate of a placed copy can meet only within the reach (the dual
vectors bound the integer coordinates of the shift), and within the reach a separating plane from the certificate
puts their intersection inside a plane, a null set. Covering: the tetrahedra give each placed copy volume at least
its share, and the shares add up to the covolume `delta`, the volume of a fundamental domain `F0` of the lattice
(Mathlib's `ZSpan.fundamentalDomain`). The parts of the translates inside `F0` are almost disjoint and have total
volume `Σₖ vol (copy k) ≥ vol F0`, so the union `U` of all translates meets `F0` in a set of full measure; `U` is
invariant under the lattice, so its complement is null; `U` is closed (finitely many translates meet each ball),
so the complement is an open null set, hence empty. The covering step follows the Grünbaum k = 10 entry
(`GET.PB_cover`), here for several copies and any rational lattice.
-/

namespace GoldbergRevisited

open Set MeasureTheory
open scoped Pointwise

/-- a tiling certificate for the convex piece `hull corners` -/
structure Cert where
  /-- the corners of the piece -/
  corners : List Q3
  /-- the number of placed copies in one period cell -/
  m : ℕ
  /-- the placed copies (rational rigid motions) -/
  mot : Fin m → Mot
  /-- the period lattice -/
  basis : Fin 3 → Q3
  /-- the reach: only shifts with integer coordinates in `[-reach, reach]` can meet -/
  reach : ℕ
  /-- candidate normals of separating planes -/
  normals : List Q3
  /-- tetrahedra on the corners (indices into `corners`) -/
  tets : List (ℕ × ℕ × ℕ × ℕ)

/-- the integers `-K, …, K` -/
def rng (K : ℕ) : List ℤ := (List.range (2 * K + 1)).map fun i : ℕ => (i : ℤ) - (K : ℤ)

theorem mem_rng {K : ℕ} {a : ℤ} (h1 : -(K : ℤ) ≤ a) (h2 : a ≤ K) : a ∈ rng K := by
  unfold rng
  rw [List.mem_map]
  refine ⟨(a + K).toNat, ?_, ?_⟩
  · rw [List.mem_range]; omega
  · omega

namespace Cert

variable (c : Cert)

/-- the piece: the convex hull of the corners -/
def piece : Set Space := hullL c.corners

/-- the lattice vector with integer coordinates `x` (rational) -/
def latQ (x : Fin 3 → ℤ) : Q3 := fun i => x 0 * c.basis 0 i + x 1 * c.basis 1 i + x 2 * c.basis 2 i

/-- the corners of the `k`-th placed copy -/
def copyL (k : Fin c.m) : List Q3 := c.corners.map (c.mot k).apQ

/-- the corners of all placed copies -/
def allCorners : List Q3 := (List.finRange c.m).flatMap c.copyL

/-- the determinant of the period lattice -/
def delta : ℚ := det3Q (c.basis 0) (c.basis 1) (c.basis 2)

/-- the dual vectors: `dual r · basis r' = delta` if `r = r'`, else `0` -/
def dual (r : Fin 3) : Q3 := crossQ (c.basis (r + 1)) (c.basis (r + 2))

/-- the corners of tetrahedron `t` in the `k`-th copy -/
def tetPts (k : Fin c.m) (t : ℕ × ℕ × ℕ × ℕ) : List Q3 :=
  [(c.copyL k).getD t.1 0, (c.copyL k).getD t.2.1 0, (c.copyL k).getD t.2.2.1 0, (c.copyL k).getD t.2.2.2 0]

/-- the volume of tetrahedron `p` in the `k`-th copy -/
def tetVol (k : Fin c.m) (p : Fin c.tets.length) : ℚ :=
  tetVolQ ((c.copyL k).getD c.tets[p].1 0) ((c.copyL k).getD c.tets[p].2.1 0)
    ((c.copyL k).getD c.tets[p].2.2.1 0) ((c.copyL k).getD c.tets[p].2.2.2 0)

/-- the total volume of the tetrahedra of all copies -/
def volQ : ℚ := ((List.finRange c.m).map fun k => ((List.finRange c.tets.length).map fun p => c.tetVol k p).sum).sum

/-! ## The checks -/

def orthoOK : Bool := (List.finRange c.m).all fun k => (c.mot k).ortho

def normalsOK : Bool := c.normals.all nz

def detOK : Bool := decide (0 < c.delta)

def reachOK : Bool :=
  (List.finRange 3).all fun r => c.allCorners.all fun u => c.allCorners.all fun w =>
    decide (dotQ (c.dual r) u - dotQ (c.dual r) w < ((c.reach : ℚ) + 1) * c.delta)

/-- the separation check for the `i`-th placed copy against all copies and lattice shifts within the reach -/
def sepRow (i : Fin c.m) : Bool :=
  (List.finRange c.m).all fun j =>
    (rng c.reach).all fun a => (rng c.reach).all fun b => (rng c.reach).all fun d =>
      (i == j && a == 0 && b == 0 && d == 0) ||
        sepAny c.normals (c.copyL i) (shiftL (c.latQ ![a, b, d]) (c.copyL j))

def sepOK : Bool := (List.finRange c.m).all c.sepRow

def tetsIdxOK : Bool :=
  c.tets.all fun t => decide (t.1 < c.corners.length ∧ t.2.1 < c.corners.length ∧
    t.2.2.1 < c.corners.length ∧ t.2.2.2 < c.corners.length)

def tetSepOK : Bool :=
  (List.finRange c.m).all fun k => (List.finRange c.tets.length).all fun p =>
    (List.finRange c.tets.length).all fun q =>
      p == q || sepAny c.normals (c.tetPts k c.tets[p]) (c.tetPts k c.tets[q])

def volOK : Bool := decide (c.volQ = c.delta)

/-- **the certificate check** -/
def check : Bool :=
  c.orthoOK && c.normalsOK && c.detOK && c.reachOK && c.sepOK && c.tetsIdxOK && c.tetSepOK && c.volOK

variable {c}

theorem parts (h : c.check = true) :
    c.orthoOK = true ∧ c.normalsOK = true ∧ c.detOK = true ∧ c.reachOK = true ∧ c.sepOK = true ∧
      c.tetsIdxOK = true ∧ c.tetSepOK = true ∧ c.volOK = true := by
  simp only [check, Bool.and_eq_true] at h
  tauto

/-- the check assembled from its parts, the separation check row by row (for large certificates, so that each
kernel evaluation stays small) -/
theorem check_of_rows (h1 : (c.orthoOK && c.normalsOK && c.detOK && c.reachOK && c.tetsIdxOK && c.tetSepOK &&
    c.volOK) = true) (h2 : ∀ i, c.sepRow i = true) : c.check = true := by
  have h3 : c.sepOK = true := List.all_eq_true.mpr fun i _ => h2 i
  simp only [Bool.and_eq_true] at h1
  simp only [check, Bool.and_eq_true]
  tauto

theorem ortho_of (h : c.check = true) (k : Fin c.m) : (c.mot k).ortho = true :=
  List.all_eq_true.mp (parts h).1 k (List.mem_finRange k)

theorem delta_pos (h : c.check = true) : (0 : ℝ) < c.delta := by
  have := (parts h).2.2.1
  simp only [detOK, decide_eq_true_eq] at this
  exact_mod_cast this

variable (c)

/-! ## The real objects -/

/-- the lattice vector with integer coordinates `x` -/
noncomputable def lat (x : Fin 3 → ℤ) : Space := ∑ r, (x r : ℝ) • toSp (c.basis r)

theorem toSp_latQ (x : Fin 3 → ℤ) : toSp (c.latQ x) = c.lat x := by
  ext i
  simp only [toSp_apply, latQ, lat, Fin.sum_univ_three, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  push_cast; ring

theorem lat_sub (x y : Fin 3 → ℤ) : c.lat (x - y) = c.lat x - c.lat y := by
  simp only [lat, Fin.sum_univ_three, Pi.sub_apply]; push_cast; module

/-- the `k`-th placed copy -/
def cell (k : Fin c.m) : Set Space := hullL (c.copyL k)

/-- the `k`-th copy translated by the lattice vector `x`, as an isometry -/
noncomputable def motion (h : c.check = true) (k : Fin c.m) (x : Fin 3 → ℤ) : Space ≃ᵃⁱ[ℝ] Space :=
  (c.mot k).motion (ortho_of h k) (c.lat x)

theorem motion_image (h : c.check = true) (k : Fin c.m) (x : Fin 3 → ℤ) :
    c.motion h k x '' c.piece = c.lat x +ᵥ c.cell k := by
  rw [piece, hullL, image_hull, image_cornerSet (f := fun v => (c.mot k).apQ v + c.latQ x)
    (fun v => by rw [motion, ← toSp_latQ, Mot.motion_toSp]), ← toSp_latQ, cell, vadd_hullL, shiftL, copyL,
    List.map_map]
  rfl

theorem lin_dual_comb (g : Fin 3 → ℝ) (r : Fin 3) :
    lin (c.dual r) (∑ i, g i • toSp (c.basis i)) = g r * c.delta := by
  fin_cases r <;>
  · simp [lin, dual, crossQ, delta, det3Q, dotQ, Fin.sum_univ_three]
    ring

theorem lin_dual_lat (x : Fin 3 → ℤ) (r : Fin 3) : lin (c.dual r) (c.lat x) = x r * c.delta :=
  c.lin_dual_comb (fun i => (x i : ℝ)) r

variable {c}

/-! ## Disjointness -/

theorem cornerSet_copy_sub (k : Fin c.m) : cornerSet (c.copyL k) ⊆ cornerSet c.allCorners := by
  rintro _ ⟨v, hv, rfl⟩
  exact ⟨v, List.mem_flatMap.mpr ⟨k, List.mem_finRange k, hv⟩, rfl⟩

theorem reach_real (h : c.check = true) (r : Fin 3) :
    ∀ u ∈ cornerSet c.allCorners, ∀ w ∈ cornerSet c.allCorners,
      lin (c.dual r) u - lin (c.dual r) w < ((c.reach : ℝ) + 1) * c.delta := by
  rintro _ ⟨u, hu, rfl⟩ _ ⟨w, hw, rfl⟩
  have h1 := List.all_eq_true.mp (parts h).2.2.2.1 r (List.mem_finRange r)
  have h2 := List.all_eq_true.mp (List.all_eq_true.mp h1 u hu) w hw
  simp only [decide_eq_true_eq] at h2
  rw [lin_toSp, lin_toSp]
  exact_mod_cast h2

theorem coeff_bound (h : c.check = true) {i j : Fin c.m} {x : Fin 3 → ℤ} {z : Space}
    (hzi : z ∈ c.cell i) (hzj : z ∈ c.lat x +ᵥ c.cell j) (r : Fin 3) :
    -(c.reach : ℤ) ≤ x r ∧ x r ≤ c.reach := by
  obtain ⟨w, hw, rfl⟩ := Set.mem_vadd_set.mp hzj
  have hR := reach_real h r
  have a1 := hull_sub_lt (lin_isLinear (c.dual r))
    (fun u hu w hw => hR u (cornerSet_copy_sub i hu) w (cornerSet_copy_sub j hw)) _ hzi w hw
  have a2 := hull_sub_lt (lin_isLinear (c.dual r))
    (fun u hu w hw => hR u (cornerSet_copy_sub j hu) w (cornerSet_copy_sub i hw)) w hw _ hzi
  rw [vadd_eq_add, lin_add, lin_dual_lat] at a1 a2
  have hδ := delta_pos h
  have v1 : (x r : ℝ) < c.reach + 1 := by nlinarith
  have v2 : -((c.reach : ℝ) + 1) < x r := by nlinarith
  have w1 : x r < (c.reach : ℤ) + 1 := by exact_mod_cast v1
  have w2 : -((c.reach : ℤ) + 1) < x r := by exact_mod_cast v2
  omega

theorem pair_null (h : c.check = true) (i j : Fin c.m) {x : Fin 3 → ℤ} (hx : ¬ (i = j ∧ x = 0)) :
    volume (c.cell i ∩ (c.lat x +ᵥ c.cell j)) = 0 := by
  rcases (c.cell i ∩ (c.lat x +ᵥ c.cell j)).eq_empty_or_nonempty with he | ⟨z, hzi, hzj⟩
  · rw [he, measure_empty]
  have hb := coeff_bound h hzi hzj
  have m : ∀ r, x r ∈ rng c.reach := fun r => mem_rng (hb r).1 (hb r).2
  have hs : c.sepRow i = true := List.all_eq_true.mp (parts h).2.2.2.2.1 i (List.mem_finRange i)
  unfold sepRow at hs
  have hs := List.all_eq_true.mp hs j (List.mem_finRange j)
  have hs := List.all_eq_true.mp hs (x 0) (m 0)
  have hs := List.all_eq_true.mp hs (x 1) (m 1)
  have hs := List.all_eq_true.mp hs (x 2) (m 2)
  have e : (![x 0, x 1, x 2] : Fin 3 → ℤ) = x := by funext r; fin_cases r <;> rfl
  rw [e] at hs
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hs
  rcases hs with ⟨⟨⟨hij, h0⟩, h1⟩, h2⟩ | hs
  · exact absurd ⟨hij, by funext r; fin_cases r <;> assumption⟩ hx
  · rw [cell, cell, ← toSp_latQ, vadd_hullL]
    exact sepAny_sound (parts h).2.1 hs

theorem trans_null (h : c.check = true) (k k' : Fin c.m) (x x' : Fin 3 → ℤ) (hne : ¬ (k = k' ∧ x = x')) :
    volume ((c.lat x +ᵥ c.cell k) ∩ (c.lat x' +ᵥ c.cell k')) = 0 := by
  have e : (c.lat x +ᵥ c.cell k) ∩ (c.lat x' +ᵥ c.cell k') =
      c.lat x +ᵥ (c.cell k ∩ (c.lat (x' - x) +ᵥ c.cell k')) := by
    rw [Set.vadd_set_inter, vadd_vadd, lat_sub, add_sub_cancel]
  rw [e, measure_vadd]
  apply pair_null h
  rintro ⟨rfl, h0⟩
  exact hne ⟨rfl, (sub_eq_zero.mp h0).symm⟩

/-! ## Volumes -/

theorem tetVol_nonneg (k : Fin c.m) (p : Fin c.tets.length) : 0 ≤ c.tetVol k p := by
  unfold tetVol tetVolQ; positivity

theorem tetPts_sub (h : c.check = true) (k : Fin c.m) (p : Fin c.tets.length) :
    hullL (c.tetPts k c.tets[p]) ⊆ c.cell k := by
  apply convexHull_mono
  have hi := List.all_eq_true.mp (parts h).2.2.2.2.2.1 c.tets[p] (List.getElem_mem _)
  simp only [decide_eq_true_eq] at hi
  obtain ⟨h1, h2, h3, h4⟩ := hi
  have hl : (c.copyL k).length = c.corners.length := List.length_map _
  rintro _ ⟨v, hv, rfl⟩
  refine ⟨v, ?_, rfl⟩
  simp only [tetPts, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl
  · rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
  · rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
  · rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
  · rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _

theorem volume_cell_ge (h : c.check = true) (k : Fin c.m) :
    ENNReal.ofReal (((List.finRange c.tets.length).map fun p => c.tetVol k p).sum : ℝ) ≤ volume (c.cell k) := by
  rw [← Fin.sum_univ_def, Rat.cast_sum, ENNReal.ofReal_sum_of_nonneg (fun p _ => by
    exact_mod_cast tetVol_nonneg k p)]
  have hU : volume (⋃ p : Fin c.tets.length, hullL (c.tetPts k c.tets[p])) =
      ∑ p : Fin c.tets.length, volume (hullL (c.tetPts k c.tets[p])) := by
    rw [measure_iUnion₀, tsum_fintype]
    · intro p q hpq
      have hs := List.all_eq_true.mp (parts h).2.2.2.2.2.2.1 k (List.mem_finRange k)
      have hs := List.all_eq_true.mp hs p (List.mem_finRange p)
      have hs := List.all_eq_true.mp hs q (List.mem_finRange q)
      simp only [Bool.or_eq_true, beq_iff_eq] at hs
      rcases hs with hs | hs
      · exact absurd hs hpq
      · exact sepAny_sound (parts h).2.1 hs
    · intro p; exact (measurableSet_hullL _).nullMeasurableSet
  refine le_trans ?_ (measure_mono (iUnion_subset fun p => tetPts_sub h k p))
  rw [hU]
  gcongr with p
  exact volume_tetL_ge _ _ _ _

/-! ## The lattice and its fundamental domain -/

variable (c)

/-- the period vectors in space -/
noncomputable def bvec (r : Fin 3) : Space := toSp (c.basis r)

theorem bvec_li (h : c.check = true) : LinearIndependent ℝ c.bvec := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have := c.lin_dual_comb g i
  simp only [bvec] at hg
  rw [hg, (lin_isLinear _).map_zero] at this
  have hδ := delta_pos h
  rcases mul_eq_zero.mp this.symm with h0 | h0
  · exact h0
  · exact absurd h0 hδ.ne'

/-- the period lattice as a basis -/
noncomputable def bb (h : c.check = true) : Module.Basis (Fin 3) ℝ Space :=
  basisOfLinearIndependentOfCardEqFinrank (c.bvec_li h) (by simp)

theorem bb_coe (h : c.check = true) : ⇑(c.bb h) = c.bvec := coe_basisOfLinearIndependentOfCardEqFinrank _ _

/-- the period lattice as an additive subgroup -/
noncomputable abbrev GB (h : c.check = true) : AddSubgroup Space :=
  (Submodule.span ℤ (range (c.bb h))).toAddSubgroup

variable {c}

theorem mem_GB (h : c.check = true) {g : Space} : g ∈ c.GB h ↔ ∃ x, g = c.lat x := by
  show g ∈ (Submodule.span ℤ (range (c.bb h))).toAddSubgroup ↔ _
  rw [Submodule.span_int_eq_addSubgroupClosure, AddSubgroup.mem_closure_range_iff_of_fintype, bb_coe]
  simp only [lat, bvec, Int.cast_smul_eq_zsmul]

instance (h : c.check = true) : Countable (c.GB h) := by
  have : Function.Surjective (fun x : Fin 3 → ℤ =>
      (⟨c.lat x, (mem_GB h).mpr ⟨x, rfl⟩⟩ : c.GB h)) := by
    rintro ⟨g, hg⟩
    obtain ⟨x, hx⟩ := (mem_GB h).mp hg
    exact ⟨x, Subtype.ext hx.symm⟩
  exact this.countable

/-- `volume (p + parallelepiped v) = |det v|` (as in the Grünbaum k = 10 entry) -/
theorem volume_vadd_parallelepiped (p : Space) (v : Fin 3 → Space) :
    volume (p +ᵥ parallelepiped v) = ENNReal.ofReal |(Matrix.of fun i j => v j i).det| := by
  rw [measure_vadd, ← (EuclideanSpace.basisFun (Fin 3) ℝ).addHaar_eq_volume,
    Measure.addHaar_parallelepiped, Module.Basis.det_apply]
  rfl

theorem volume_F0 (h : c.check = true) :
    volume (ZSpan.fundamentalDomain (c.bb h)) = ENNReal.ofReal (c.delta : ℝ) := by
  rw [measure_congr (ZSpan.fundamentalDomain_ae_parallelepiped (c.bb h) volume), bb_coe]
  have e := volume_vadd_parallelepiped 0 c.bvec
  rw [zero_vadd] at e
  rw [e]
  congr 1
  rw [← abs_of_pos (delta_pos h)]
  congr 1
  rw [Matrix.det_fin_three]
  simp [bvec, delta, det3Q, dotQ, crossQ]
  ring

/-! ## Local finiteness -/

theorem coeff_le_of_norm (h : c.check = true) {x : Fin 3 → ℤ} {K : ℝ} (hK : ‖c.lat x‖ ≤ K) (r : Fin 3) :
    |(x r : ℝ)| * c.delta ≤ ‖toSp (c.dual r)‖ * K := by
  have := abs_real_inner_le_norm (toSp (c.dual r)) (c.lat x)
  rw [← lin_eq_inner, lin_dual_lat, abs_mul, abs_of_pos (delta_pos h)] at this
  calc |(x r : ℝ)| * c.delta ≤ ‖toSp (c.dual r)‖ * ‖c.lat x‖ := this
    _ ≤ ‖toSp (c.dual r)‖ * K := by gcongr

theorem translates_locallyFinite (h : c.check = true) {S : Set Space} (hS : IsCompact S) :
    LocallyFinite fun g : c.GB h => (g : Space) +ᵥ S := by
  intro y
  obtain ⟨R, hR⟩ := hS.isBounded.exists_norm_le
  refine ⟨Metric.ball y 1, Metric.ball_mem_nhds y one_pos, ?_⟩
  set K := ‖y‖ + 1 + R
  set M := (‖toSp (c.dual 0)‖ + ‖toSp (c.dual 1)‖ + ‖toSp (c.dual 2)‖) * K / (c.delta : ℝ)
  set N : ℤ := ⌈M⌉
  apply Set.Finite.of_finite_image (f := Subtype.val) _ Subtype.val_injective.injOn
  apply ((Set.finite_Icc (-fun _ => N) (fun _ => N)).image c.lat).subset
  rintro _ ⟨g, ⟨z, hz1, hz2⟩, rfl⟩
  obtain ⟨w, hw, rfl⟩ := Set.mem_vadd_set.mp hz1
  obtain ⟨x, hx⟩ := (mem_GB h).mp g.2
  refine ⟨x, ?_, hx.symm⟩
  have hgK : ‖c.lat x‖ ≤ K := by
    rw [← hx]
    have h1 : ‖((g : Space) +ᵥ w) - y‖ < 1 := by
      have := Metric.mem_ball.mp hz2; rwa [dist_eq_norm] at this
    have h2 := hR w hw
    have : (g : Space) = (((g : Space) +ᵥ w) - y) + y - w := by rw [vadd_eq_add]; abel
    rw [this]
    calc ‖(((g : Space) +ᵥ w) - y) + y - w‖ ≤ ‖(((g : Space) +ᵥ w) - y) + y‖ + ‖w‖ := norm_sub_le _ _
      _ ≤ ‖((g : Space) +ᵥ w) - y‖ + ‖y‖ + ‖w‖ := by gcongr; exact norm_add_le _ _
      _ ≤ K := by simp only [K]; linarith
  have hK : 0 ≤ K := le_trans (norm_nonneg _) hgK
  have hM : ∀ r, |(x r : ℝ)| ≤ M := by
    intro r
    have := coeff_le_of_norm h hgK r
    have hδ := delta_pos h
    rw [le_div_iff₀ hδ]
    have hs : ‖toSp (c.dual r)‖ ≤ ‖toSp (c.dual 0)‖ + ‖toSp (c.dual 1)‖ + ‖toSp (c.dual 2)‖ := by
      fin_cases r <;> simp <;> linarith [norm_nonneg (toSp (c.dual 0)), norm_nonneg (toSp (c.dual 1)),
        norm_nonneg (toSp (c.dual 2))]
    nlinarith
  constructor
  · intro r
    have h1 := (abs_le.mp (hM r)).1
    have h2 : -(N : ℝ) ≤ (x r : ℝ) := by linarith [Int.le_ceil M]
    show -N ≤ x r
    exact_mod_cast h2
  · intro r
    have h1 := (abs_le.mp (hM r)).2
    have h2 : (x r : ℝ) ≤ N := by linarith [Int.le_ceil M]
    show x r ≤ N
    exact_mod_cast h2

/-! ## Covering -/

/-- **the lattice translates of the placed copies cover space** -/
theorem cover (h : c.check = true) : (⋃ k, ⋃ g : c.GB h, (g : Space) +ᵥ c.cell k) = univ := by
  have hF : IsAddFundamentalDomain (c.GB h) (ZSpan.fundamentalDomain (c.bb h)) volume :=
    ZSpan.isAddFundamentalDomain' (c.bb h) volume
  set F0 := ZSpan.fundamentalDomain (c.bb h)
  set U := ⋃ k, ⋃ g : c.GB h, (g : Space) +ᵥ c.cell k with hUdef
  have hUc : IsClosed U := isClosed_iUnion_of_finite fun k =>
    (translates_locallyFinite h (isCompact_hullL _)).isClosed_iUnion fun g => by
      rw [← Set.image_vadd]; exact ((isCompact_hullL _).image (continuous_const.add continuous_id)).isClosed
  have hUm : MeasurableSet U := hUc.measurableSet
  have hnull : ∀ p q : Fin c.m × c.GB h, p ≠ q →
      volume (((p.2 : Space) +ᵥ c.cell p.1) ∩ ((q.2 : Space) +ᵥ c.cell q.1)) = 0 := by
    rintro ⟨k, g⟩ ⟨k', g'⟩ hpq
    obtain ⟨x, hx⟩ := (mem_GB h).mp g.2
    obtain ⟨x', hx'⟩ := (mem_GB h).mp g'.2
    simp only
    rw [hx, hx']
    apply trans_null h
    rintro ⟨rfl, rfl⟩
    exact hpq (Prod.ext rfl (Subtype.ext (hx.trans hx'.symm)))
  have hpieces : volume (⋃ p : Fin c.m × c.GB h, ((p.2 : Space) +ᵥ c.cell p.1) ∩ F0) =
      ∑ k, volume (c.cell k) := by
    rw [measure_iUnion₀]
    · rw [show (∑' p : Fin c.m × c.GB h, volume (((p.2 : Space) +ᵥ c.cell p.1) ∩ F0)) =
          ∑' k, ∑' g : c.GB h, volume (((g : Space) +ᵥ c.cell k) ∩ F0) from
          ENNReal.tsum_prod (f := fun k (g : c.GB h) => volume (((g : Space) +ᵥ c.cell k) ∩ F0)),
        tsum_fintype]
      congr 1
      funext k
      exact (hF.measure_eq_tsum (c.cell k)).symm
    · intro p q hpq
      apply measure_mono_null (t := ((p.2 : Space) +ᵥ c.cell p.1) ∩ ((q.2 : Space) +ᵥ c.cell q.1))
      · intro z hz; exact ⟨hz.1.1, hz.2.1⟩
      · exact hnull p q hpq
    · intro p
      exact ((measurableSet_hullL _).const_vadd _).nullMeasurableSet.inter hF.nullMeasurableSet
  have hsum : volume F0 ≤ ∑ k, volume (c.cell k) := by
    have hv := (parts h).2.2.2.2.2.2.2
    simp only [volOK, decide_eq_true_eq] at hv
    rw [volume_F0 h, ← hv, volQ, ← Fin.sum_univ_def, Rat.cast_sum,
      ENNReal.ofReal_sum_of_nonneg (fun k _ => by
        exact_mod_cast List.sum_nonneg (fun a ha => by
          obtain ⟨p, _, rfl⟩ := List.mem_map.mp ha; exact tetVol_nonneg k p))]
    exact Finset.sum_le_sum fun k _ => volume_cell_ge h k
  have hF0fin : volume F0 ≠ ⊤ := by rw [volume_F0 h]; exact ENNReal.ofReal_ne_top
  have hsub : (⋃ p : Fin c.m × c.GB h, ((p.2 : Space) +ᵥ c.cell p.1) ∩ F0) ⊆ F0 ∩ U := by
    intro z hz
    obtain ⟨⟨k, g⟩, hg1, hg2⟩ := mem_iUnion.mp hz
    exact ⟨hg2, mem_iUnion.mpr ⟨k, mem_iUnion.mpr ⟨g, hg1⟩⟩⟩
  have hge : volume F0 ≤ volume (F0 ∩ U) :=
    hsum.trans (hpieces.symm.le.trans (measure_mono hsub))
  have hdiff : volume (F0 \ U) = 0 := by
    have e := measure_inter_add_sdiff (μ := volume) F0 hUm
    have heq : volume (F0 ∩ U) = volume F0 := le_antisymm (measure_mono inter_subset_left) hge
    rw [heq] at e
    exact (ENNReal.add_right_inj hF0fin).mp (e.trans (add_zero _).symm)
  have hinv : ∀ g : c.GB h, g +ᵥ Uᶜ = Uᶜ := by
    intro g
    have hgU : (g : Space) +ᵥ U = U := by
      rw [hUdef, Set.vadd_set_iUnion]
      ext z
      simp only [Set.vadd_set_iUnion, mem_iUnion, vadd_vadd]
      constructor
      · rintro ⟨k, j, hz⟩; exact ⟨k, g + j, by simpa using hz⟩
      · rintro ⟨k, j, hz⟩; exact ⟨k, -g + j, by simpa using hz⟩
    show (g : Space) +ᵥ Uᶜ = Uᶜ
    rw [Set.vadd_set_compl, hgU]
  have hV0 : volume Uᶜ = 0 :=
    hF.measure_zero_of_invariant Uᶜ hinv (by rw [inter_comm, ← Set.sdiff_eq]; exact hdiff)
  have hVe : Uᶜ = ∅ := (hUc.isOpen_compl.measure_eq_zero_iff volume).mp hV0
  exact compl_empty_iff.mp hVe

/-! ## Local finiteness of the copies, and the piece is a convex body -/

theorem lat_zero : c.lat 0 = 0 := by simp [Cert.lat]

/-- **local finiteness**: a bounded set meets only finitely many of the copies `c.motion h k x '' c.piece` (the
lattice coefficients of a copy meeting the set are bounded through the dual vectors) -/
theorem locFinite (h : c.check = true) {B : Set Space} (hB : Bornology.IsBounded B) :
    {p : Fin c.m × (Fin 3 → ℤ) | (c.motion h p.1 p.2 '' c.piece ∩ B).Nonempty}.Finite := by
  obtain ⟨R1, hR1⟩ := hB.exists_norm_le
  obtain ⟨R2, hR2⟩ := (isCompact_hullL c.allCorners).isBounded.exists_norm_le
  set K := R1 + R2
  set M := (‖toSp (c.dual 0)‖ + ‖toSp (c.dual 1)‖ + ‖toSp (c.dual 2)‖) * K / (c.delta : ℝ)
  set N : ℤ := ⌈M⌉
  apply ((Set.finite_univ (α := Fin c.m)).prod (Set.finite_Icc (-fun _ => N) (fun _ => N))).subset
  rintro ⟨k, x⟩ ⟨z, hz1, hz2⟩
  rw [motion_image] at hz1
  obtain ⟨w, hw, rfl⟩ := Set.mem_vadd_set.mp hz1
  have hw' : w ∈ hullL c.allCorners := convexHull_mono (cornerSet_copy_sub k) hw
  have hgK : ‖c.lat x‖ ≤ K := by
    have e : c.lat x = (c.lat x +ᵥ w) - w := by rw [vadd_eq_add]; abel
    rw [e]
    calc ‖(c.lat x +ᵥ w) - w‖ ≤ ‖c.lat x +ᵥ w‖ + ‖w‖ := norm_sub_le _ _
      _ ≤ K := add_le_add (hR1 _ hz2) (hR2 _ hw')
  have hM : ∀ r, |(x r : ℝ)| ≤ M := by
    intro r
    have := coeff_le_of_norm h hgK r
    have hδ := delta_pos h
    rw [le_div_iff₀ hδ]
    have hs : ‖toSp (c.dual r)‖ ≤ ‖toSp (c.dual 0)‖ + ‖toSp (c.dual 1)‖ + ‖toSp (c.dual 2)‖ := by
      fin_cases r <;> simp <;> linarith [norm_nonneg (toSp (c.dual 0)), norm_nonneg (toSp (c.dual 1)),
        norm_nonneg (toSp (c.dual 2))]
    have hK : 0 ≤ K := le_trans (norm_nonneg _) hgK
    nlinarith
  refine ⟨Set.mem_univ _, ?_, ?_⟩
  · intro r
    have h1 := (abs_le.mp (hM r)).1
    have h2 : -(N : ℝ) ≤ (x r : ℝ) := by linarith [Int.le_ceil M]
    show -N ≤ x r
    exact_mod_cast h2
  · intro r
    have h1 := (abs_le.mp (hM r)).2
    have h2 : (x r : ℝ) ≤ N := by linarith [Int.le_ceil M]
    show x r ≤ N
    exact_mod_cast h2

/-- the volumes of the placed copies add up to at least the covolume `delta` -/
theorem delta_le_sum_cells (h : c.check = true) :
    ENNReal.ofReal (c.delta : ℝ) ≤ ∑ k, volume (c.cell k) := by
  have hv := (parts h).2.2.2.2.2.2.2
  simp only [volOK, decide_eq_true_eq] at hv
  rw [← hv, volQ, ← Fin.sum_univ_def, Rat.cast_sum,
    ENNReal.ofReal_sum_of_nonneg (fun k _ => by
      exact_mod_cast List.sum_nonneg (fun a ha => by
        obtain ⟨p, _, rfl⟩ := List.mem_map.mp ha; exact tetVol_nonneg k p))]
  exact Finset.sum_le_sum fun k _ => volume_cell_ge h k

/-- a convex set of positive volume has non-empty interior (the frontier of a convex set is null) -/
theorem interior_nonempty_of_volume_pos {s : Set Space} (hs : Convex ℝ s) (hv : 0 < volume s) :
    (interior s).Nonempty := by
  by_contra hne
  rw [Set.not_nonempty_iff_eq_empty] at hne
  have hsub : s ⊆ frontier s := by
    intro z hz
    rw [frontier, hne, sdiff_empty]
    exact subset_closure hz
  exact hv.ne' (measure_mono_null hsub (hs.addHaar_frontier volume))

/-- **the piece of a checked certificate is a convex body**: compact and convex (a convex hull of finitely many
points) with non-empty interior (some placed copy has positive volume, since the volumes add up to `delta > 0`) -/
theorem isConvexBody_piece (h : c.check = true) : IsConvexBody c.piece := by
  refine ⟨isCompact_hullL _, convex_convexHull ℝ _, ?_⟩
  obtain ⟨k, hk⟩ : ∃ k, 0 < volume (c.cell k) := by
    by_contra hne
    simp only [not_exists, not_lt] at hne
    have h0 : ∑ k, volume (c.cell k) = 0 := Finset.sum_eq_zero fun k _ => le_antisymm (hne k) bot_le
    have := delta_le_sum_cells h
    rw [h0, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at this
    exact absurd this (not_le.mpr (delta_pos h))
  have hi : (interior (c.cell k)).Nonempty := interior_nonempty_of_volume_pos (convex_convexHull ℝ _) hk
  have e : c.cell k = c.motion h k 0 '' c.piece := by rw [motion_image, lat_zero, zero_vadd]
  rw [e, ← AffineIsometryEquiv.coe_toHomeomorph, ← Homeomorph.image_interior] at hi
  exact hi.of_image

/-! ## The tiling -/

/-- **A checked certificate gives a tiling of space by isometric copies of the piece**: the piece is a convex
body, and the copies `c.motion h k x '' c.piece` (`k` a placed copy, `x` an integer vector; countably many) cover
space, have pairwise disjoint interiors, and are locally finite. -/
theorem tiles (h : c.check = true) :
    IsTiling c.piece (fun p : Fin c.m × (Fin 3 → ℤ) => c.motion h p.1 p.2) := by
  refine ⟨isConvexBody_piece h, inferInstance, ?_, ?_, fun B hB => locFinite h hB⟩
  · ext z
    simp only [mem_iUnion, mem_univ, iff_true]
    have hz : z ∈ ⋃ k, ⋃ g : c.GB h, (g : Space) +ᵥ c.cell k := (cover h).symm ▸ mem_univ z
    simp only [mem_iUnion] at hz
    obtain ⟨k, g, hg⟩ := hz
    obtain ⟨x, hx⟩ := (mem_GB h).mp g.2
    exact ⟨(k, x), by rw [motion_image, ← hx]; exact hg⟩
  · rintro ⟨k, x⟩ ⟨k', x'⟩ hne
    simp only [motion_image]
    rw [Set.disjoint_iff_inter_eq_empty, ← interior_inter]
    apply interior_eq_empty_of_null
    exact trans_null h k k' x x' (fun ⟨h1, h2⟩ => hne (by rw [h1, h2]))

/-- a checked certificate shows that its piece fills space -/
theorem fillsSpace (h : c.check = true) : FillsSpace c.piece :=
  ⟨_, _, tiles h⟩

end Cert

end GoldbergRevisited
