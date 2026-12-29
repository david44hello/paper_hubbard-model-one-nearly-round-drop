-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.CleaningLaw
public import FromZero.CleaningScalar
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero.Clean
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

open Match FixedU.BeforeCut HubbardCoexistence.Phys
variable {d : Dim} {L h : ℕ} [NeZero L] {s : Seeds (V d L)}
    {ψ : Vec d L} {κ K H U μ ε : ℝ}

theorem cleaning_signed (hs : s.bounded) (hh : h ≤ torusSites d L)
    (hψ : ψ ∈ sectorH d L h) (Z : Potential d L) (hμ : -1 ≤ μ / polaronR d U ^ 2)
    (hε : ε ∈ Set.Icc (0:ℝ) 1) (hK : 0 < K) (hH : 1 ≤ H)
    (hu : 4 ≤ U) (hU : 2*(2*d.toReal + 1 + K*(H+1)) ≤ U)
    (he : shift (d := d) s ψ (interactions Z U) ≤
      H * (K * avg (d := d) ψ (mainError (d := d) s κ)) +
      ε*exchangeJ U * (K * avg (d := d) ψ (tailError (d := d) s))) :
    cleaning Z U μ ε κ (K*(H+1)) s ψ := by
  have hp : 0 < U := by linarith only [hu]
  have hj : exchangeJ U ∈ Set.Icc (0:ℝ) 1 :=
    ⟨div_nonneg (by norm_num) hp.le,(div_le_one hp).mpr hu⟩
  have ht : ε*exchangeJ U ∈ Set.Icc (0:ℝ) 1 :=
    ⟨mul_nonneg hε.1 hj.1,(mul_le_of_le_one_right hε.1 hj.2).trans hε.2⟩
  have hM := countMean_nonneg hs ψ (f := s.single) (fun x => (hs.1 x).1)
  have hB := countMean_nonneg hs ψ (f := s.base) (fun x => (hs.2 x x).1)
  have hA := mul_nonneg (Finset.sum_nonneg (s := Finset.univ)
    (f := s.base) (fun x _ => (hs.2 x x).1)) (sq_nonneg ‖ψ‖)
  have hD := stoppedMean_nonnegative hs hh hψ
  have h := removal_energy hs hh hψ Z U μ
  rw [mainError_avg,tailError_avg] at he
  have h₀ := absorb_costs (E := expect (tilted Z U μ) ψ -
      groundEnergy (tilted Z U μ) ⊤ * ‖ψ‖^2) (κ := κ)
    hD hM hA hB ht hK hH hU
    (by linarith only [h,he,mul_le_mul_of_nonneg_right hμ hD])
  rw [← cleanCount_avg] at h₀
  unfold cleaning
  dsimp only
  unfold stoppedMean avg at h₀
  linarith only [h₀]


/-- The chemical potential used to pay for the finite side may
be negative when the side is short. It suffices to absorb one
extra unit in the threshold of the cleaning estimate. -/
theorem signed_cleaning (d : Dim) (r : ℕ) (hr : 3 ≤ r) (C₀ C₁ : ℝ)
    (hc : 0 < C₀) (hc' : 0 < C₁) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ U : ℝ in atTop,
    ∀ L : ℕ, ∀ [NeZero L], 4 ∣ L → ∀ ε ∈ Set.Icc (0:ℝ) 1,
    ∀ Z : Potential d L, Z.good U C₀ ε r → ∀ μ : ℝ, -1 ≤ μ / polaronR d U ^ 2 →
    ∀ s : Seeds (V d L), ∀ κ, s.good d.toNat r (distance (d := d)) C₁ κ →
      ∀ h ≤ torusSites d L, ∀ ψ ∈ sectorH d L h, cleaning Z U μ ε κ K s ψ := by
  obtain ⟨K,hk,hb⟩ := site_law d r hr C₁ hc'
  have hh := totalCost_ge d hc
  refine ⟨K*(totalCost d C₀+1),mul_pos hk (by linarith only [hh]),?_⟩
  filter_upwards [eventually_ge_atTop (4:ℝ),
    eventually_ge_atTop (2*(2*d.toReal + 1 + K*(totalCost d C₀+1)))] with U hu hU
  intro L inst hL ε he Z hz μ hm s κ hs h' ht ψ hψ
  exact cleaning_signed hs.1 ht hψ Z hm he hk hh hu hU
    (shift_bound hs.1 hu hr hc he hz (hb L hL s κ hs) ht hψ)

end FromZero.Clean
#print axioms FromZero.Clean.signed_cleaning
