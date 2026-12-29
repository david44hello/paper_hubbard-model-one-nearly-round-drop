-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.Torus
public import OneDrop.SectorMinimum
public import FromZero.Sector
public import FromZero.NegativeSector

@[expose] public section
noncomputable section

namespace OneDrop.Torus
open Filter Topology HubbardCoexistence HubbardFerro FixedU
open HubbardSurface (torusEMinus)
open RoundDrop (surfaceScale)
open scoped Classical

set_option autoImplicit false

/-! ## Proposition 3.3, Steps 4 and 5

The argument of sectorValue counts electrons. The two lists used in
light_minimum therefore have indices N - h and N + h, respectively. -/

variable {d : Dim} {U C₁ θ₀ c₀ : ℝ} {L h : ℕ}

private lemma charge_sub (hh : h ≤ torusSites d L) :
    signedCharge d L (torusSites d L - h) = (h : ℝ) := by
  rw [signedCharge, Nat.cast_sub hh, sub_sub_cancel]

private lemma charge_add (d : Dim) (L h : ℕ) :
    signedCharge d L (torusSites d L + h) = -(h : ℝ) := by
  rw [signedCharge, Nat.cast_add, ← sub_sub, sub_self, zero_sub]

section Sectors
variable [NeZero L]

theorem sectorValue_holes (U : ℝ) (hh : h ≤ torusSites d L) :
    sectorValue d U L (torusSites d L - h) =
      polaronR d U ^ 2 *
        (OneDrop.energy d U h L - rawE d U 0 * torusSites d L + 2 * d.toReal * h) -
      scaledSlope d U * h := by
  simp only [sectorValue, charge_sub hh, OneDrop.energy, sectorH]

/-- The extensive reference energy cancels exactly, including at h = 0. -/
theorem excess_eq_sectorValue_sub (U : ℝ) (hh : h ≤ torusSites d L) :
    OneDrop.excess d U h L =
      sectorValue d U L (torusSites d L - h) - undopedValue d U L := by
  have hzero := sectorValue_holes U (Nat.zero_le (torusSites d L))
  rw [Nat.sub_zero] at hzero
  rw [sectorValue_holes U hh, undopedValue, hzero, OneDrop.excess, scaledSlope,
    OneDrop.slope, Nat.cast_zero]
  ring

/-- Undo centering in both sectors. A basis vector of the required
cardinality ensures both minima above half filling are attained. -/
theorem energy_above_half (U : ℝ) (hL : IsEvenTorusSize L) (hh : h ≤ torusSites d L) :
    groundEnergy (OneDrop.hamiltonian d U L)
        (electronSector (V d L × Fin 2) (torusSites d L + h)) =
      OneDrop.energy d U h L + U * h := by
  have hne : ∃ ψ ∈ electronSector (V d L × Fin 2) (torusSites d L + h), ψ ≠ 0 := by
    have hcard : Fintype.card (V d L) = torusSites d L :=
      HubbardCoexistence.Phys.card_site d.toNat L
    obtain ⟨S, hS⟩ := FixedU.exists_conf_card (V := V d L) (n := torusSites d L + h)
      (by rw [hcard]; omega)
    refine ⟨EuclideanSpace.single S 1, ?_, ?_⟩
    · intro T hT
      have hts : T ≠ S := fun e => hT (e ▸ hS)
      simp [hts]
    · intro he
      have := congrArg (fun ψ : Vec d L => ψ S) he
      simp at this
  have hraw : OneDrop.energy d U h L = rawH d L U h := (raw_actual U hh).symm
  rw [hraw]
  apply le_antisymm
  · obtain ⟨φ, hφ, h1, hm⟩ :=
      exists_groundVector (hubbardOp (torusGraph d.toNat L) U) _ hne
    change expect (hubbardOp (torusGraph d.toNat L) U) φ = torusEMinus d L U h at hm
    rw [FromZero.negative_center_expect (d := d) U hφ h1,
      HubbardSurface.Sec1.particle_hole_symm d L U h hL hh] at hm
    refine (FixedU.variational (OneDrop.hamiltonian d U L) hφ h1).trans ?_
    unfold OneDrop.hamiltonian rawH
    linarith only [hm]
  · obtain ⟨ψ, hψ, h1, hm⟩ := exists_groundVector (OneDrop.hamiltonian d U L) _ hne
    rw [← hm]
    exact FromZero.negative_sector_lower U hL hh hψ h1

/-- The exact signed-sector shift of Step 4 on an even torus. -/
theorem sectorValue_particle_hole (U : ℝ) (hL : IsEvenTorusSize L)
    (hh : h ≤ torusSites d L) :
    sectorValue d U L (torusSites d L + h) =
      sectorValue d U L (torusSites d L - h) +
        (2 * scaledSlope d U + polaronR d U ^ 2 * (U - 4 * d.toReal)) * h := by
  rw [sectorValue_holes U hh]
  simp only [sectorValue, charge_add, energy_above_half U hL hh]
  ring

/-- The two inequalities in light_minimum include every physical electron count. -/
theorem admissible_iff_sectors (d : Dim) (U : ℝ) (L : ℕ) [NeZero L] (C₁ e : ℝ) :
    Admissible d U L C₁ e ↔ ∀ i ≤ torusSites d L,
      e - 2 * (C₁ / ell d U L) * i ≤ sectorValue d U L (torusSites d L - i) ∧
      e ≤ sectorValue d U L (torusSites d L + i) := by
  constructor
  · intro ha i hi
    have hp := ha (torusSites d L - i) (by omega)
    have hn := ha (torusSites d L + i) (by omega)
    rw [charge_sub hi, max_eq_left (Nat.cast_nonneg i), mul_div_assoc] at hp
    rw [charge_add, max_eq_right (neg_nonpos.mpr (Nat.cast_nonneg i)), mul_zero, sub_zero] at hn
    exact ⟨hp, hn⟩
  · intro ha n hn
    rcases le_total n (torusSites d L) with hle | hge
    · obtain ⟨i, hi, rfl⟩ : ∃ i ≤ torusSites d L, n = torusSites d L - i :=
        ⟨torusSites d L - n, by omega, by omega⟩
      rw [charge_sub hi, max_eq_left (Nat.cast_nonneg i), mul_div_assoc]
      exact (ha i hi).1
    · obtain ⟨i, hi, rfl⟩ : ∃ i ≤ torusSites d L, n = torusSites d L + i :=
        ⟨n - torusSites d L, by omega, by omega⟩
      rw [charge_add, max_eq_right (neg_nonpos.mpr (Nat.cast_nonneg i)), mul_zero, sub_zero]
      exact (ha i hi).2

/-! ## The input from Step 3 -/

/-- Only the minimum in each positive light sector is tested, with an arbitrary
admissible reference. No admissibility of the undoped energy is assumed. -/
def Step3GainAt (d : Dim) (U : ℝ) (L : ℕ) [NeZero L] (C₁ θ₀ c₀ : ℝ) : Prop :=
  ∀ e : ℝ, Admissible d U L C₁ e →
    ∀ h : ℕ, 1 ≤ h → h ≤ torusSites d L →
      (h : ℝ) ≤ θ₀ * ExactHubbard.volume d U L →
        e + c₀ * surfaceScale d h ≤ sectorValue d U L (torusSites d L - h)

/-- The constants and the side threshold are fixed before U and L. -/
def Step3Gain (d : Dim) (C₁ : ℝ) : Prop :=
  ∃ θ₀ c₀ l₀ : ℝ, 0 < θ₀ ∧ 0 < c₀ ∧
    ∀ᶠ U : ℝ in atTop, ∀ L : ℕ, ∀ [NeZero L], OneDrop.admissibleSide L →
      l₀ ≤ ell d U L → Step3GainAt d U L C₁ θ₀ c₀

/-- Test the normalized-state version of Step 3 on the transformed ground
vector supplied by N. The cost uses precisely the reference in sectorValue. -/
theorem step3GainAt_of_grandCost {D : FromZero.Setup} {Z : FromZero.Potential d L}
    (ha : FromZero.Applies D U Z)
    (hg : ∀ e : ℝ, Admissible d U L C₁ e →
      ∀ h : ℕ, 1 ≤ h → h ≤ torusSites d L →
        (h : ℝ) ≤ θ₀ * ExactHubbard.volume d U L →
        ∀ ψ ∈ sectorH d L h, ‖ψ‖ = 1 →
          e + c₀ * surfaceScale d h ≤ FromZero.grandCost Z U h ψ) :
    Step3GainAt d U L C₁ θ₀ c₀ := by
  intro e he i hi hiN hiD
  obtain ⟨ψ, hψ, h1, hm⟩ := FromZero.transformed_trial ha hiN
  refine (hg e he i hi hiN hiD ψ hψ h1).trans_eq ?_
  have hraw : rawH d L U i = OneDrop.energy d U i L := raw_actual U hiN
  rw [FromZero.grandCost, h1, hm, hraw, sectorValue_holes U hiN,
    show FromZero.mZero d U = scaledSlope d U from rfl]
  ring

end Sectors

/-! ## Uniform estimates needed for the minimum -/

/-- Use the lower half of N's slope comparison. Taking both tolerances
equal to κ/2 makes every sufficiently small positive secant nonnegative. -/
theorem scaledSlope_eventually_nonneg (d : Dim) :
    ∀ᶠ U : ℝ in atTop, 0 ≤ scaledSlope d U := by
  have he := half_pos (HubbardSurface.Sec1.kappaConst_pos d)
  filter_upwards [FromZero.initial_exists d, eventually_gt_atTop (0 : ℝ),
    small_exchange.eventually (WeakExchange.volume_bounds d he),
    small_exchange.eventually (FixedU.comparison d he)] with U hi hu hv hc
  have hj : 0 < exchangeJ U := div_pos (by norm_num) hu
  have hp := Real.rpow_pos_of_pos hj (WeakExchange.costExp d)
  rw [show 4 / exchangeJ U = U from WeakExchange.exchange_of_inverse U] at hc
  change 0 ≤ polaronR d U ^ 2 * FromZero.initial d U
  apply mul_nonneg (sq_nonneg _)
  apply ge_of_tendsto (FromZero.tangent_limit (thermodynamicH d hu).2.2.2 hi)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (Iio_mem_nhds (zero_lt_one : (0 : ℝ) < 1))] with δ hδ hδ'
  have hmem : δ ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_lt hδ, le_of_lt hδ'⟩
  have hlo := (hv (WeakExchange.thermodynamic d hj).1).1 δ hmem
  rw [inv_mul_eq_div, le_div_iff₀ hp] at hlo
  exact div_nonneg (by linarith only [hlo, (abs_le.mp (hc δ hmem)).1]) hmem.1

private lemma even_side (hL : OneDrop.admissibleSide L) : IsEvenTorusSize L := by
  rcases hL with ⟨hl, k, rfl⟩
  refine ⟨hl, even_iff_two_dvd.mpr ?_⟩
  cases k with
  | zero => norm_num at hl
  | succ k => rw [pow_succ]; exact dvd_mul_left _ _

private lemma volume_eq_pow (d : Dim) (U : ℝ) (L : ℕ) :
    ExactHubbard.volume d U L = ell d U L ^ d.toNat := by
  rw [ExactHubbard.volume, torusSites, Nat.cast_pow, ell, div_pow]

private lemma error_scale (C₁ θ₀ : ℝ) (hl : 0 < ell d U L) :
    2 * (C₁ * θ₀ / 2 * ell d U L ^ (d.toNat - 1)) =
      C₁ / ell d U L * (θ₀ * ExactHubbard.volume d U L) := by
  have hd : d.toNat - 1 + 1 = d.toNat := by cases d <;> rfl
  have hp : ell d U L ^ d.toNat = ell d U L ^ (d.toNat - 1) * ell d U L := by
    rw [← pow_succ, hd]
  rw [volume_eq_pow, hp]
  conv_rhs => rw [div_mul_eq_mul_div]
  rw [eq_div_iff hl.ne']
  ring

/-- Uniform form of Steps 4 and 5. The lower threshold for U depends only
on d, C₁ and θ₀. At each torus the implication takes just the Step 3 gain. -/
theorem complete_light_sectors (ht : TorusConstant d C₁) (hθ : 0 < θ₀) (hc : 0 < c₀) :
    ∀ᶠ U : ℝ in atTop, ∀ L : ℕ, ∀ [NeZero L], OneDrop.admissibleSide L →
      1 ≤ ell d U L → Step3GainAt d U L C₁ θ₀ c₀ →
      Admissible d U L C₁ (undopedValue d U L) ∧
      ∀ h : ℕ, 1 ≤ h → h ≤ torusSites d L →
        (h : ℝ) ≤ θ₀ * ExactHubbard.volume d U L →
          c₀ * surfaceScale d h ≤ OneDrop.excess d U h L := by
  have hε := half_pos (mul_pos ht.1 hθ)
  filter_upwards [ht.2 _ hε, FromZero.radius_large d, scaledSlope_eventually_nonneg d,
    eventually_ge_atTop (4 * d.toReal + 2 * C₁)] with U htU hR hm hu
  intro L inst hL hl hg
  have hl' : 0 < ell d U L := zero_lt_one.trans_le hl
  have hV : 0 ≤ ExactHubbard.volume d U L := by
    rw [volume_eq_pow]
    exact pow_nonneg hl'.le _
  let x := fun i => sectorValue d U L (torusSites d L - i)
  let y := fun i => sectorValue d U L (torusSites d L + i)
  let err := C₁ * θ₀ / 2 * ell d U L ^ (d.toNat - 1)
  have hx0 : x 0 = undopedValue d U L := by simp only [x, Nat.sub_zero, undopedValue]
  have hzero : x 0 ≤ err := hx0.le.trans (abs_le.mp (htU L hL hl).2).2
  have hbulk (i : ℕ) (hi : i ≤ torusSites d L) :
      -err - C₁ / ell d U L * i ≤ x i := by
    have hb := (htU L hL hl).1 (torusSites d L - i) (by omega)
    rw [charge_sub hi, max_eq_left (Nat.cast_nonneg i)] at hb
    exact hb
  have hshift := OneDrop.shift_covers_loss hR hl ht.1.le hm hu
  have hopp (i : ℕ) (hi : i ≤ torusSites d L) :
      x i + 2 * (C₁ / ell d U L) * i ≤ y i := by
    dsimp only [x, y]
    rw [sectorValue_particle_hole U (even_side hL) hi]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hshift (Nat.cast_nonneg i))
  have hpos (i : ℕ) (hi : 0 < i) : 0 < c₀ * surfaceScale d i :=
    mul_pos hc (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hi) _)
  obtain ⟨ha, hgain⟩ := OneDrop.light_minimum (torusSites d L) x y
    (θ₀ * ExactHubbard.volume d U L) err (C₁ / ell d U L)
    (mul_nonneg hθ.le hV) (div_nonneg ht.1.le hl'.le) (error_scale C₁ θ₀ hl').le
    hbulk hzero hopp (fun i => c₀ * surfaceScale d i) hpos
    (fun e he i hi hp hd => hg e ((admissible_iff_sectors d U L C₁ e).mpr he) i hp hi hd)
  constructor
  · rw [← hx0]
    exact (admissible_iff_sectors d U L C₁ (x 0)).mpr ha
  · intro i hi hiN hiD
    rw [excess_eq_sectorValue_sub U hiN, le_sub_iff_add_le', ← hx0]
    exact hgain i hiN hi hiD

/-- It suffices to find one common torus constant per dimension. The
light fraction can be capped at one after applying the minimum argument. -/
theorem proposition_3_3_of_gain
    (inputs : ∀ d : Dim, ∃ C₁ : ℝ, TorusConstant d C₁ ∧ Step3Gain d C₁) :
    proposition_3_3 := by
  intro d
  obtain ⟨C, ht, θ, c, l, hθ, hc, hg⟩ := inputs d
  obtain ⟨u, hready⟩ := eventually_atTop.mp (hg.and (complete_light_sectors ht hθ hc))
  refine ⟨C, ht, min θ 1, c, max 4 u, max 1 l,
    ⟨lt_min hθ zero_lt_one, min_le_right _ _⟩, hc, le_max_left _ _, le_max_left _ _, ?_⟩
  intro U hu L inst hL hlen
  have hu4 : 4 ≤ U := (le_max_left _ _).trans hu
  have hR := HubbardSurface.polaronR_pos d (show 0 < U by linarith only [hu4])
  have hl : max 1 l ≤ ell d U L := (le_div_iff₀ hR).mpr hlen
  obtain ⟨hstep, hfinish⟩ := hready U ((le_max_right _ _).trans hu)
  have hl1 : 1 ≤ ell d U L := (le_max_left _ _).trans hl
  obtain ⟨ha, hbound⟩ := hfinish L hL hl1 (hstep L hL ((le_max_right _ _).trans hl))
  refine ⟨ha, ?_⟩
  intro i hi hiN hiD
  have hV : 0 ≤ ExactHubbard.volume d U L := by
    rw [volume_eq_pow]
    exact pow_nonneg (zero_le_one.trans hl1) _
  exact hbound i hi hiN (hiD.trans (mul_le_mul_of_nonneg_right (min_le_left θ 1) hV))

/-- Proposition 3.3 from the finite-torus estimates and the uniform
Step 3 implication for an arbitrary torus constant. -/
theorem proposition_3_3_of_step3
    (torus : ∀ d : Dim, ∃ C₁ : ℝ, TorusConstant d C₁)
    (gain : ∀ d : Dim, ∀ C₁ : ℝ, TorusConstant d C₁ → Step3Gain d C₁) :
    proposition_3_3 := by
  apply proposition_3_3_of_gain
  intro d
  obtain ⟨C, ht⟩ := torus d
  exact ⟨C, ht, gain d C ht⟩

end OneDrop.Torus

#print axioms OneDrop.Torus.sectorValue_holes
#print axioms OneDrop.Torus.excess_eq_sectorValue_sub
#print axioms OneDrop.Torus.energy_above_half
#print axioms OneDrop.Torus.sectorValue_particle_hole
#print axioms OneDrop.Torus.admissible_iff_sectors
#print axioms OneDrop.Torus.step3GainAt_of_grandCost
#print axioms OneDrop.Torus.scaledSlope_eventually_nonneg
#print axioms OneDrop.Torus.complete_light_sectors
#print axioms OneDrop.Torus.proposition_3_3_of_gain
#print axioms OneDrop.Torus.proposition_3_3_of_step3
