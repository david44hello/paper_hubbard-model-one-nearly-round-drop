-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.CleanCharge
public import OneDrop.SignedClean
public import OneDrop.AdmissibleTilt
public import OneDrop.TorusEnsemble
public import OneDrop.LinearSeed
public import OneDrop.SectorComplete

@[expose] public section
noncomputable section
namespace OneDrop.Cut

open Filter Topology HubbardCoexistence HubbardFerro FixedU
open FromZero FromZero.Match
open ExactHubbard (Ensemble)
open scoped Classical

variable {d : Dim} {L : ℕ} [NeZero L] {U C ε : ℝ}

open OneDrop.Torus

variable {Z : Potential d L} {D : Setup} {f : Ensemble d L} {K t : ℝ}

theorem admissible_of_lower (hu : 0 < U) (hz : Applies D U Z)
    (hl : torusLower Z U C ε) :
    Admissible d U L (C/2) (-(ε * ell d U L ^ (d.toNat-1))) := by
  obtain ⟨Y,hy⟩ := hz.2.2.2
  intro n hn
  obtain ⟨g,_,hq,_,he⟩ := sectorValue_realized hu hy hn
  have hr := hl ((torusSites d L:ℤ)-n) ⟨by omega,by omega⟩ g hq
  rw [he, Int.cast_sub, Int.cast_natCast, Int.cast_natCast] at hr
  rw [show 2*(C/2) = C by ring]
  exact hr

/-- Quantity remaining above the lower bound, in the original energy
units without the factor R squared. -/
def residual (Z : Potential d L) (U ε : ℝ) (f : Ensemble d L) :=
  (polaronR d U ^ 2)⁻¹ * (torusEnergy Z U f + ε * ell d U L ^ (d.toNat-1))

lemma residual_nn (hl : torusLower Z U C ε) (hf : ∀ i, f.v i ∈ sectorH d L 0) :
    0 ≤ residual Z U ε f := by
  have hq : hasCharge (d := d) Finset.univ 0 f := by
    intro i
    simpa only [Nat.cast_zero,Int.cast_zero,zero_smul] using
      chargeOp_univ_sectorH (d := d) (Nat.zero_le _) (hf i)
  have h := hl 0 ⟨by simp,by simp⟩ f hq
  simp only [Int.cast_zero,max_self,mul_zero,sub_zero] at h
  exact mul_nonneg (inv_nonneg.mpr (sq_nonneg _)) (by unfold ell; linarith only [h])

def shiftMu (d : Dim) (U C : ℝ) (L : ℕ) :=
  mZero d U - 2 * (C/2) / ell d U L

theorem shift_le (hu : 0 < U) (hz : Applies D U Z)
    (hl : torusLower Z U C ε) (hf : ∀ i, f.v i ∈ sectorH d L 0)
    (hbig : 4 * d.toReal + 2 ≤ U) (hμ : -1 ≤ shiftMu d U C L / polaronR d U ^ 2) :
    f.avg (Z.ham U) - groundEnergy (tilted Z U (shiftMu d U C L)) ⊤ ≤ residual Z U ε f := by
  have hR := HubbardSurface.polaronR_pos d hu
  have hlow := AdmissibleTilt.ground_signed hz (admissible_of_lower hu hz hl)
    (by unfold shiftMu at hμ; linarith only [hμ,hbig])
  refine (sub_le_sub_left hlow _).trans_eq ?_
  rw [AdmissibleTilt.reference,residual,torusEnergy_zero hf]
  field_simp
  ring

/-- All scales t at once, including t = 1 for the entire population.
The diagonal seed cost is proportional to N / t. -/
def PairCost (d : Dim) {L : ℕ} [NeZero L] (f : Ensemble d L) (U K v : ℝ) :=
  ∀ t : ℝ, 1 ≤ t → pairMean t f ≤ K/U *
    (circuitError d U * exchangeJ U * (torusSites d L:ℝ) / t + v)

theorem pair_cost (hu : 0 < U) (hz : Applies D U Z)
    (hl : torusLower Z U C ε) (hf : ∀ i, f.v i ∈ sectorH d L 0)
    (hbig : 4 * d.toReal + 2 ≤ U) (hμ : -1 ≤ shiftMu d U C L / polaronR d U ^ 2)
    (he : 0 ≤ circuitError d U)
    (hc : ∀ t : ℝ, 1 ≤ t → ∀ i, cleaning Z U (shiftMu d U C L) (circuitError d U)
      0 K (linear d L t) (f.v i)) :
    PairCost d f U (max K 2) (residual Z U ε f) := by
  intro t ht
  have h := (clean_ensemble hu (linear_bounded ht) hf (hc t ht)).trans
    (shift_le hu hz hl hf hbig hμ)
  rw [linear_base_sum ht] at h
  have hnn := residual_nn hl hf
  have hp : 0 ≤ circuitError d U * exchangeJ U * (torusSites d L:ℝ) / t := by
    have ht' := zero_lt_one.trans_le ht
    unfold exchangeJ
    positivity
  change U/2 * pairMean t f - _ ≤ _ at h
  rw [div_mul_eq_mul_div,le_div_iff₀ hu]
  simp only [div_eq_mul_inv _ t] at h hp ⊢
  linarith only [h, mul_le_mul_of_nonneg_right (le_max_left K 2) hp,
    mul_le_mul_of_nonneg_right (le_max_right K 2) hnn]

end OneDrop.Cut
#print axioms OneDrop.Cut.pair_cost
