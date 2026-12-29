-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.ShellBox
public import OneDrop.ExposedFaces
public import HubbardSurface.Sec2Surface
public import HubbardSurface.Sec7TypicalBase
public import HubbardCoexistence.Phys.Bridge.Projected

@[expose] public section
noncomputable section

namespace OneDrop.Shell

open Filter MeasureTheory HubbardCoexistence HubbardFerro
open HubbardRegion (Space Lattice)
open scoped Classical InnerProductSpace ENNReal

variable {d : Dim}

/-! ## The translated half-open tiling -/

private def cellIndex (b x : Space d) : Lattice d := fun j => ⌊x j - b j⌋

private lemma mem_unitCell_iff {x b : Space d} {k : Lattice d} :
    x ∈ unitCell b k ↔ cellIndex b x = k := by
  simp only [unitCell, Set.mem_ofPred_eq, Set.mem_Ico, cellIndex, funext_iff, Int.floor_eq_iff]
  apply forall_congr'
  intro j
  constructor <;> rintro ⟨h, h'⟩ <;> constructor <;> linarith

theorem unitCell_disjoint (b : Space d) {k l : Lattice d} (hne : k ≠ l) :
    Disjoint (unitCell b k) (unitCell b l) :=
  Set.disjoint_left.mpr fun _ hk hl =>
    hne ((mem_unitCell_iff.mp hk).symm.trans (mem_unitCell_iff.mp hl))

theorem unitCell_measure (b : Space d) (k : Lattice d) :
    MeasurableSet (unitCell b k) ∧ volume (unitCell b k) = 1 := by
  let I := fun j => Set.Ico (b j + (k j : ℝ)) (b j + (k j : ℝ) + 1)
  have hm : MeasurableSet (Set.univ.pi I) :=
    MeasurableSet.univ_pi fun _ => measurableSet_Ico
  have hp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d.toNat)
  have he : unitCell b k =
      (MeasurableEquiv.toLp 2 (Fin d.toNat → ℝ)).symm ⁻¹' (Set.univ.pi I) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_univ_pi]
    rfl
  rw [he]
  refine ⟨hm.preimage hp.measurable, ?_⟩
  rw [← Measure.map_apply hp.measurable hm, hp.map_eq, volume_pi_pi]
  simp [I, Real.volume_Ico]

theorem gridUnion_measurable (b : Space d) (J : Set (Lattice d)) :
    MeasurableSet (gridUnion b J) :=
  MeasurableSet.biUnion (Set.to_countable J) fun k _ => (unitCell_measure b k).1

private lemma mem_gridUnion_iff {x b : Space d} {J : Set (Lattice d)} :
    x ∈ gridUnion b J ↔ cellIndex b x ∈ J := by
  simp [gridUnion, mem_unitCell_iff]

theorem subset_outerCover (b : Space d) (O : Set (Space d)) :
    O ⊆ outerCover b O := by
  intro x hx
  exact mem_gridUnion_iff.mpr ⟨x, mem_unitCell_iff.mpr rfl, hx⟩

/-- Boundedness of the actual region suffices even for an infinite grid selection. -/
theorem finite_meeting_cells (a : Parameters d) (s : Drop d) (b : Space d) :
    {k | (unitCell b k ∩ region a s).Nonempty}.Finite := by
  have hc : IsCompact (region a s) := by
    rw [← gridUnion_eq_region]
    exact Cut.isCompact_gridUnion _ _ _
  obtain ⟨C, hC⟩ := hc.isBounded.subset_closedBall 0
  let K := Fintype.piFinset fun j => Finset.Icc ⌊-C - b j⌋ ⌊C - b j⌋
  refine K.finite_toSet.subset ?_
  rintro k ⟨x, hx, ho⟩
  rw [← mem_unitCell_iff.mp hx]
  refine Fintype.mem_piFinset.mpr fun j => Finset.mem_Icc.mpr ?_
  have h : |x j| ≤ C := by
    rw [← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le x j).trans (mem_closedBall_zero_iff.mp (hC ho))
  exact ⟨Int.floor_mono (sub_le_sub (abs_le.mp h).1 le_rfl),
    Int.floor_mono (sub_le_sub (abs_le.mp h).2 le_rfl)⟩

/-- Keep precisely the selected cells that meet the region. -/
theorem grid_inter_outerCover (a : Parameters d) (s : Drop d)
    (b : Space d) (J : Set (Lattice d)) :
    ∃ K : Finset (Lattice d),
      (∀ k ∈ K, (unitCell b k ∩ region a s).Nonempty) ∧
      gridUnion b J ∩ outerCover b (region a s) = gridUnion b K := by
  have hf := (finite_meeting_cells a s b).inter_of_right J
  refine ⟨hf.toFinset, fun k hk => (hf.mem_toFinset.mp hk).2, ?_⟩
  ext x
  simp only [outerCover, Set.mem_inter_iff, mem_gridUnion_iff, Finset.mem_coe,
    Set.Finite.mem_toFinset]

theorem gridUnion_measure (b : Space d) (K : Finset (Lattice d)) :
    volume (gridUnion b K) = K.card := by
  have hp : (K : Set (Lattice d)).PairwiseDisjoint (unitCell b) :=
    fun _ _ _ _ h => unitCell_disjoint b h
  have hv := measure_biUnion_finset (μ := volume) hp (fun k _ => (unitCell_measure b k).1)
  simpa [gridUnion, fun k => (unitCell_measure b k).2] using hv

theorem gridUnion_volume (b : Space d) (K : Finset (Lattice d)) :
    volume.real (gridUnion b K) = K.card := by
  rw [measureReal_def, gridUnion_measure, ENNReal.toReal_natCast]

/-- The error volume is finite before passing to real-valued volume. -/
theorem grid_inter_outerCover_lt_top (a : Parameters d) (s : Drop d)
    (b : Space d) (J : Set (Lattice d)) :
    volume (gridUnion b J ∩ outerCover b (region a s)) < ⊤ := by
  obtain ⟨K, _, he⟩ := grid_inter_outerCover a s b J
  rw [he, gridUnion_measure]
  exact ENNReal.natCast_lt_top _

private lemma gridUnion_integral (b : Space d) (K : Finset (Lattice d))
    {f : Space d → ℝ} (hf : Integrable f volume) :
    (∫ x in gridUnion b K, f x) = ∑ k ∈ K, ∫ x in unitCell b k, f x :=
  integral_biUnion_finset K (fun k _ => (unitCell_measure b k).1)
    (fun _ _ _ _ h => unitCell_disjoint b h) (fun _ _ => hf.integrableOn)

private lemma gridUnion_sum (b : Space d) (K : Finset (Lattice d))
    (A : Finset (Lattice d)) (R : ℝ) (f : ↥A → ℝ) :
    ∑ x ∈ latticeSites A R (gridUnion b K), f x =
      ∑ k ∈ K, ∑ x ∈ latticeSites A R (unitCell b k), f x := by
  have he : latticeSites A R (gridUnion b K) =
      K.biUnion (fun k => latticeSites A R (unitCell b k)) := by
    ext x
    simp [latticeSites, gridUnion]
  rw [he]
  apply Finset.sum_biUnion
  intro k _ l _ hne
  refine Finset.disjoint_left.mpr fun x hx hy => ?_
  exact Set.disjoint_left.mp (unitCell_disjoint b hne)
    (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2

/-! ## Positivity on a single bond, with no restriction on particle number -/

section Bond

open HubbardCoexistence.Phys (annihilate_apply create_annihilate_self_apply
  not_noDouble_of_mem projectionOp_eq_self)
open HubbardSurface.Sec2 (emptyOp_apply)

variable {V : Type} [Fintype V] [DecidableEq V] {v : Fock (V × Fin 2)}
  {x y : V}

/-- Removing an electron from a projected vector leaves a vacant site. -/
private lemma annihilate_support (hv : v ∈ projectedSpace V) (σ : Fin 2)
    (S : Occupation V) (hn : annihilate (x, σ) v S ≠ 0) :
    (x, (0 : Fin 2)) ∉ S ∧ (x, (1 : Fin 2)) ∉ S := by
  have he (τ : Fin 2) : (x, τ) ∉ S := by
    intro ht
    by_cases h : σ = τ
    · subst τ
      exact hn (by rw [annihilate_apply, ite_eq_left ht])
    have hb := not_noDouble_of_mem h (Finset.mem_insert_self (x, σ) S)
      (Finset.mem_insert_of_mem ht)
    exact hn (by simp [annihilate_apply, hv _ hb])
  exact ⟨he 0, he 1⟩

private lemma annihilate_empty (hxy : x ≠ y) (σ : Fin 2)
    (S : Occupation V) :
    annihilate (x, σ) (emptyOp y v) S =
      if (y, (0 : Fin 2)) ∉ S ∧ (y, (1 : Fin 2)) ∉ S then
        annihilate (x, σ) v S else 0 := by
  simp only [annihilate_apply, emptyOp_apply, Finset.mem_insert,
    Prod.mk.injEq, hxy.symm, false_and, false_or]
  split_ifs <;> simp

/-- In the overlap of the two annihilated vectors both sites are vacant. -/
private lemma hop_inner (hv : v ∈ projectedSpace V) (hxy : x ≠ y) (σ : Fin 2) :
    ⟪v, (create (x, σ) * annihilate (y, σ)) v⟫_ℂ =
    ⟪annihilate (x, σ) (emptyOp y v), annihilate (y, σ) (emptyOp x v)⟫_ℂ := by
  rw [Module.End.mul_apply, create, LinearMap.adjoint_inner_right,
    PiLp.inner_apply, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [annihilate_empty hxy, annihilate_empty hxy.symm]
  by_cases hx : annihilate (x, σ) v S = 0
  · simp [hx]
  by_cases hy : annihilate (y, σ) v S = 0
  · simp [hy]
  rw [ite_eq_left (annihilate_support hv σ S hy), ite_eq_left (annihilate_support hv σ S hx)]

/-- After imposing a vacancy at y, the two spin contributions at x are
disjoint on the support of a projected vector. -/
private lemma spin_sum_le_empty (hv : v ∈ projectedSpace V) (x y : V) :
    ∑ σ : Fin 2, ‖annihilate (x, σ) (emptyOp y v)‖ ^ 2 ≤
      (⟪v, emptyOp y v⟫_ℂ).re := by
  have hs (σ : Fin 2) :
      ‖annihilate (x, σ) (emptyOp y v)‖ ^ 2 =
        (⟪emptyOp y v, (create (x, σ) * annihilate (x, σ)) (emptyOp y v)⟫_ℂ).re := by
    rw [Module.End.mul_apply, create, LinearMap.adjoint_inner_right]
    exact (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm
  simp only [hs, Fin.sum_univ_two, PiLp.inner_apply, Complex.re_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun S _ => ?_
  rw [create_annihilate_self_apply, create_annihilate_self_apply, emptyOp_apply]
  have hn : 0 ≤ (⟪v S, v S⟫_ℂ).re :=
    (sq_nonneg ‖v S‖).trans_eq (inner_self_eq_norm_sq (𝕜 := ℂ) (v S)).symm
  by_cases hd : NoDouble S
  · have hx := hd x
    split_ifs <;> simp_all only [inner_zero_right, Complex.zero_re,
      add_zero, zero_add, le_refl]
    tauto
  · simp [hv S hd]

omit [DecidableEq V] in
private lemma re_cross_le (u w : Fock (V × Fin 2)) :
    (⟪u, w⟫_ℂ).re + (⟪w, u⟫_ℂ).re ≤ ‖u‖ ^ 2 + ‖w‖ ^ 2 := by
  have h₁ : (⟪u, w⟫_ℂ).re ≤ ‖u‖ * ‖w‖ := re_inner_le_norm (𝕜 := ℂ) _ _
  have h₂ : (⟪w, u⟫_ℂ).re ≤ ‖w‖ * ‖u‖ := re_inner_le_norm (𝕜 := ℂ) _ _
  nlinarith only [h₁, h₂, sq_nonneg (‖u‖ - ‖w‖)]

theorem kineticBond_inner_nonneg (hv : v ∈ projectedSpace V) (hxy : x ≠ y) :
    0 ≤ (⟪v, kineticBond x y v⟫_ℂ).re := by
  have hproj (w : Fock (V × Fin 2)) :
      ⟪v, projectionOp V w⟫_ℂ = ⟪v, w⟫_ℂ := by
    rw [PiLp.inner_apply, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun S _ => ?_
    by_cases hd : NoDouble S
    · simp [projectionOp, hd]
    · simp [hv S hd]
  unfold kineticBond
  dsimp only
  rw [LinearMap.sub_apply, LinearMap.add_apply, Module.End.mul_apply,
    Module.End.mul_apply, projectionOp_eq_self hv, inner_sub_right,
    inner_add_right, hproj, Complex.sub_re, Complex.add_re, sub_nonneg]
  simp only [LinearMap.sum_apply, inner_sum, Complex.re_sum, LinearMap.add_apply,
    inner_add_right, Complex.add_re, hop_inner hv hxy, hop_inner hv hxy.symm]
  rw [add_comm (⟪v, emptyOp x v⟫_ℂ).re]
  refine le_trans ?_ (add_le_add (spin_sum_le_empty hv x y) (spin_sum_le_empty hv y x))
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun _ _ => re_cross_le _ _

/-- The spectral expansion needs the range hypothesis only for positive weights. -/
theorem kineticBond_nonneg {Φ : ElectronOp V} (hΦ : IsState Φ)
    (hp : LinearMap.range Φ ≤ projectedSpace V) (hxy : x ≠ y) :
    0 ≤ stateExpect (kineticBond x y) Φ := by
  obtain ⟨n, w, ψ, hw, _, he, hexp⟩ :=
    HubbardSurface.Sec7.stateExpect_spectral_decomp Φ hΦ.1
  rw [hexp]
  refine Finset.sum_nonneg fun i _ => ?_
  by_cases hz : w i = 0
  · simp [hz]
  have hv : ψ i ∈ projectedSpace V := by
    have hm := (projectedSpace V).smul_mem (w i : ℂ)⁻¹
      (hp (LinearMap.mem_range_self Φ (ψ i)))
    rwa [he i, inv_smul_smul₀ (Complex.ofReal_ne_zero.mpr hz)] at hm
  exact mul_nonneg (hw i) (kineticBond_inner_nonneg hv hxy)

end Bond

/-! ## Orienting lattice bonds -/

variable {A : Finset (Lattice d)} {Φ : ElectronOp ↥A}

theorem kineticBond_comm {V : Type} [Fintype V] [DecidableEq V] (x y : V) :
    kineticBond x y = kineticBond y x := by
  have h (σ : Fin 2) :
      create (x, σ) * annihilate (y, σ) + create (y, σ) * annihilate (x, σ) =
      create (y, σ) * annihilate (x, σ) + create (x, σ) * annihilate (y, σ) := add_comm _ _
  simp only [kineticBond, h, add_comm (emptyOp x) (emptyOp y)]

def rightBond (A : Finset (Lattice d)) (Φ : ElectronOp ↥A) (x y : ↥A) : ℝ :=
  if ∃ j : Fin d.toNat, y.val = x.val + Pi.single j 1 then
    stateExpect (kineticBond x y) Φ else 0

/-- Only the initial site is localized. All positive coordinate steps
whose endpoint belongs to A are charged, even steps across a grid face. -/
def rightKineticAt (A : Finset (Lattice d)) (Φ : ElectronOp ↥A) (x : ↥A) : ℝ :=
  ∑ y : ↥A, rightBond A Φ x y

private lemma right_not_left {x y : Lattice d}
    (h : ∃ j : Fin d.toNat, y = x + Pi.single j 1) :
    ¬ ∃ j : Fin d.toNat, x = y + Pi.single j 1 := by
  rintro ⟨k, hk⟩
  obtain ⟨j, hj⟩ := h
  have he := congrFun hj j
  have he' := congrFun hk j
  rw [Pi.add_apply, Pi.single_eq_same] at he
  rw [Pi.add_apply] at he'
  by_cases hjk : j = k
  · subst k
    rw [Pi.single_eq_same] at he'
    omega
  · rw [Pi.single_eq_of_ne hjk] at he'
    omega

private lemma split_bond (A : Finset (Lattice d)) (Φ : ElectronOp ↥A) (x y : ↥A) :
    (if (HubbardSurface.latSubGraph A).Adj x y then
      stateExpect (kineticBond x y) Φ else 0) = rightBond A Φ x y + rightBond A Φ y x := by
  have ha : (HubbardSurface.latSubGraph A).Adj x y ↔
      (∃ j, y.val = x.val + Pi.single j 1) ∨ (∃ j, x.val = y.val + Pi.single j 1) :=
    exists_or
  by_cases h : ∃ j, y.val = x.val + Pi.single j 1
  · rw [ite_eq_left (ha.mpr (.inl h)), rightBond, rightBond, ite_eq_left h,
      ite_eq_right (right_not_left h), add_zero]
  by_cases h' : ∃ j, x.val = y.val + Pi.single j 1
  · rw [ite_eq_left (ha.mpr (.inr h')), rightBond, rightBond, ite_eq_right h,
      ite_eq_left h', zero_add, kineticBond_comm x y]
  rw [ite_eq_right (mt ha.mp (not_or.mpr ⟨h, h'⟩)), rightBond, rightBond,
    ite_eq_right h, ite_eq_right h', add_zero]

/-- The factor 1/2 in kineticIn cancels against the two orientations. -/
theorem kineticIn_eq_right (A : Finset (Lattice d)) (B : Finset ↥A) (Φ : ElectronOp ↥A) :
    kineticIn A B Φ = ∑ x ∈ B, ∑ y ∈ B, rightBond A Φ x y := by
  unfold kineticIn
  simp only [split_bond, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun x y => rightBond A Φ y x)]
  ring

theorem kineticIn_le_right (hΦ : IsState Φ) (hp : LinearMap.range Φ ≤ projectedSpace ↥A)
    (B : Finset ↥A) :
    kineticIn A B Φ ≤ ∑ x ∈ B, rightKineticAt A Φ x := by
  rw [kineticIn_eq_right]
  refine Finset.sum_le_sum fun x _ =>
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun y _ _ => ?_
  unfold rightBond
  split_ifs with h
  · obtain ⟨j, hj⟩ := h
    have ha : (HubbardSurface.latSubGraph A).Adj x y := ⟨j, Or.inl hj⟩
    exact kineticBond_nonneg hΦ hp ha.ne
  · exact le_rfl

/-! ## From one translated cube to any union -/

variable {a : Parameters d} {s : Drop d} {R ξ ε : ℝ}

/-- Both local bounds at lower corner z. The kinetic sum includes the
outgoing bonds, and the tolerance is per unit volume. -/
def UnitCellEstimates (s : Drop d) (R ξ ε : ℝ) (A : Finset (Lattice d))
    (Φ : ElectronOp ↥A) (z : Space d) : Prop :=
  let Q := unitCell z 0
  let B := latticeSites A R Q
  R ^ 2 * (∑ x ∈ B, rightKineticAt A Φ x) ≤
    (∫ x in Q, s.u.kineticAt x + ξ * s.u.D₂ x) + ε ∧
  |holesIn A B Φ - (∫ x in Q, s.u.rho x)| ≤ ε

private lemma translated_unitCell (b : Space d) (k : Lattice d) :
    unitCell (b + latticePoint k) 0 = unitCell b k := by
  ext x
  simp [unitCell, latticePoint]

private lemma sites_inter_outerCover (hA : IsOmega R (region a s) A)
    (b : Space d) (Y : Set (Space d)) :
    latticeSites A R (Y ∩ outerCover b (region a s)) = latticeSites A R Y := by
  ext x
  have hx := subset_outerCover b (region a s) ((hA x.val).mp x.property)
  simp [latticeSites, hx]

private lemma rho_inter_outerCover (hu : s.u.IsState)
    (ho : ∀ᵐ x ∂volume, x ∈ s.u.occupied → x ∈ region a s)
    (b : Space d) (J : Set (Lattice d)) :
    (∫ x in gridUnion b J ∩ outerCover b (region a s), s.u.rho x) =
      ∫ x in gridUnion b J, s.u.rho x := by
  have hY := gridUnion_measurable b J
  have hO : MeasurableSet (outerCover b (region a s)) := gridUnion_measurable b _
  rw [← integral_indicator (hY.inter hO), ← integral_indicator hY]
  apply integral_congr_ae
  filter_upwards [ho] with x hx
  by_cases h : x ∈ outerCover b (region a s)
  · simp [Set.indicator, h]
  have hzero : s.u.rho x = 0 := by
    refine le_antisymm (le_of_not_gt fun hpos => h (subset_outerCover b _ (hx hpos))) ?_
    exact tsum_nonneg fun i => mul_nonneg (hu.weights i).1 (sq_nonneg _)
  simp [Set.indicator, hzero]

private lemma kinetic_density_nonneg (hu : s.u.IsState) (hξ : 0 ≤ ξ) (x : Space d) :
    0 ≤ s.u.kineticAt x + ξ * s.u.D₂ x := by
  refine add_nonneg (tsum_nonneg fun i => mul_nonneg (hu.weights i).1
    (Finset.sum_nonneg fun _ _ => ?_)) (mul_nonneg hξ ?_)
  · exact add_nonneg (sq_nonneg _) (mul_nonneg (HubbardRegion.alpha_pos d).le (sq_nonneg _))
  · exact tsum_nonneg fun i => mul_nonneg (hu.weights i).1
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- The summation only needs estimates for translated unit cubes meeting O.
For the kinetic upper bound, nonnegativity controls the unused part of Y.
For the vacancy error, the density there vanishes almost everywhere. -/
theorem gridEstimates_of_meeting_cells
    (hu : s.u.IsState)
    (ho : ∀ᵐ x ∂volume, x ∈ s.u.occupied → x ∈ region a s)
    (hi : Integrable s.u.rho volume ∧ Integrable s.u.kineticAt volume ∧
      Integrable s.u.D₂ volume)
    (hξ : 0 ≤ ξ) (hA : IsOmega R (region a s) A)
    (hΦ : IsState Φ) (hp : LinearMap.range Φ ≤ projectedSpace ↥A)
    (hc : ∀ z : Space d, (unitCell z 0 ∩ region a s).Nonempty →
      UnitCellEstimates s R ξ ε A Φ z) :
    GridEstimates a s R ξ ε A Φ := by
  intro b J
  dsimp only
  obtain ⟨K, hK, he⟩ := grid_inter_outerCover a s b J
  have hsites := sites_inter_outerCover hA b (gridUnion b J)
  have hrho := rho_inter_outerCover hu ho b J
  rw [he] at hsites hrho
  have hk (k : Lattice d) (hk : k ∈ K) := by
    have h := hc (b + latticePoint k)
    unfold UnitCellEstimates at h
    rw [translated_unitCell] at h
    exact h (hK k hk)
  have hi' : Integrable (fun x => s.u.kineticAt x + ξ * s.u.D₂ x) volume :=
    hi.2.1.add (hi.2.2.const_mul ξ)
  have hsub : gridUnion b K ⊆ gridUnion b J := he ▸ Set.inter_subset_left
  have herr : ε * volume.real (gridUnion b J ∩ outerCover b (region a s)) =
      ∑ _k ∈ K, ε := by
    rw [he, gridUnion_volume, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [← hsites, herr]
  constructor
  · refine (mul_le_mul_of_nonneg_left (kineticIn_le_right hΦ hp _) (sq_nonneg R)).trans ?_
    have hmono : (∫ x in gridUnion b K, s.u.kineticAt x + ξ * s.u.D₂ x) ≤
        ∫ x in gridUnion b J, s.u.kineticAt x + ξ * s.u.D₂ x :=
      setIntegral_mono_set hi'.integrableOn (Eventually.of_forall (kinetic_density_nonneg hu hξ))
        (Eventually.of_forall hsub)
    refine le_trans ?_ (add_le_add hmono le_rfl)
    rw [gridUnion_sum, gridUnion_integral b K hi', Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun k h => (hk k h).1
  · rw [← hrho, holesIn, gridUnion_sum, gridUnion_integral b K hi.1,
      ← Finset.sum_sub_distrib]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k h => (hk k h).2)

/-- Lemma 2.3(a) for all grids from a common error on all translations
of a single unit cube, using the data supplied by Lemma 2.2. -/
theorem gridEstimates_of_unitCellEstimates {ζ r : ℝ}
    (hs : SmoothAt ζ a r s) (hξ : 0 ≤ ξ) (hA : IsOmega R (region a s) A)
    (hΦ : IsState Φ) (hp : LinearMap.range Φ ≤ projectedSpace ↥A)
    (hc : ∀ z : Space d, UnitCellEstimates s R ξ ε A Φ z) :
    GridEstimates a s R ξ ε A Φ :=
  gridEstimates_of_meeting_cells hs.state hs.occupied hs.integrable hξ hA hΦ hp
    fun z _ => hc z

end OneDrop.Shell

#print axioms OneDrop.Shell.finite_meeting_cells
#print axioms OneDrop.Shell.grid_inter_outerCover_lt_top
#print axioms OneDrop.Shell.gridUnion_volume
#print axioms OneDrop.Shell.kineticBond_nonneg
#print axioms OneDrop.Shell.kineticIn_le_right
#print axioms OneDrop.Shell.gridEstimates_of_meeting_cells
#print axioms OneDrop.Shell.gridEstimates_of_unitCellEstimates
