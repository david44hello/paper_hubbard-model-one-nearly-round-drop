-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.ChargePay
public import OneDrop.CountVolume
public import OneDrop.DrawZones

@[expose] public section
noncomputable section

namespace OneDrop.Shell.Joining

open Filter HubbardCoexistence HubbardFerro FixedU
open ExactHubbard (Ensemble volume)
open ExactHubbard.Coherent (moved)
open FromZero.Patch (box periodicMean samples)
open HubbardRegion (Lattice)
open WeakExchange (Region thicken)
open scoped Classical

/-- The charge tolerance is uniform over all regions between the inner core
and the placed drop. The inner grid pays the bulk error and the remaining
band pays both the missing volume and the error in the target charge. -/
theorem small_charge (d : Dim) (ζ : ℝ) (hζ : 0 < ζ) :
    ∃ ν₀ : ℝ, 0 < ν₀ ∧ ν₀ ≤ 1/16 ∧ ∀ ν ∈ Set.Ioc (0 : ℝ) ν₀,
      ∃ δ S₀ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ 1 ≤ S₀ ∧ ∀ᶠ U : ℝ in atTop,
      ∀ (L q : ℕ) [NeZero L], ∀ hL : 4 ∣ L, q ∣ L → 2 * q < L →
      S₀ ≤ (q : ℝ) / polaronR d U → ∀ h ≤ torusSites d L,
      (1 - ν) * rhoStarConst d * volume d U L ≤ (h : ℝ) →
      (h : ℝ) ≤ 2 * rhoStarConst d * volume d U L →
      ∀ f : Ensemble d L, (∀ i, f.v i ∈ sectorH d L h) →
      box (Shell.potential d U hL) U (Shell.m₀ d U) f Finset.univ ≤ δ * volume d U L →
      ∀ (a : Parameters d) (S r : ℝ) (s : Drop d) (A : Finset (Lattice d)),
      CoreScale a (polaronR d U) r S q → SmoothAt ζ a r s →
      IsOmega (polaronR d U) (region a s) A → 2 * padding A + Cut.s₀ d < L →
      bandCost a * S ≤ r →
      samples d * (Patchwork.M d + 2) * (bandCost a * S) ≤ ζ / 4 * r →
      ∀ J : Region d L, J ⊆ placed A L →
      Jᶜ ⊆ thicken d (4*q) (coreSites a r (polaronR d U) (202*S) A L)ᶜ →
      periodicMean d (fun t => localDeviation J (r^d.toNat) (moved f t)) ≤
        ζ / 2 * r^d.toNat := by
  have hn : 0 < samples d := Nat.cast_pos.mpr Fintype.card_pos
  let C := samples d * 5 * ballScale d
  have hC : 0 < C := mul_pos (mul_pos hn (by norm_num)) (ballScale_pos d)
  refine ⟨min (1/16) (ζ / 4 / C), lt_min (by norm_num) (by positivity),
    min_le_left _ _, ?_⟩
  intro ν hν
  have hbulk : ν * C ≤ ζ / 4 := (le_div_iff₀ hC).mp (hν.2.trans (min_le_right _ _))
  obtain ⟨δ, S₀, hδ, hδ₁, hS₀, hpay⟩ :=
    Patchwork.charge_pay d ν ⟨hν.1, hν.2.trans (min_le_left _ _)⟩
  refine ⟨δ, S₀, hδ, hδ₁, hS₀, ?_⟩
  filter_upwards [hpay] with U hU
  intro L q inst hL hd hq hsize h hh hlo hhi f hf hbox
    a S r s A e hs hA hfit hr hband J hJ hj
  obtain ⟨Z, hZ, hb, hnear⟩ := exists_inner_grid hd J
  obtain ⟨hrest, htarget⟩ := e.residual hs hA hfit hJ hj hb hnear
  have hvol := e.small_total hs hA hfit hr (hb.trans hJ)
  have hν₅ : 0 ≤ 5 * ν := mul_nonneg (by norm_num) hν.1.le
  refine (hU L q hL hd hq hsize h hh hlo hhi f hf hbox Z hZ J hb (r^d.toNat)).trans ?_
  refine (mul_le_mul_of_nonneg_left (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left hvol hν₅)
    (mul_le_mul_of_nonneg_left hrest (Patchwork.M_nonneg d))) htarget) hn.le).trans ?_
  have h₁ := mul_le_mul_of_nonneg_right hbulk (pow_pos e.rpos d.toNat).le
  have h₂ := mul_le_mul_of_nonneg_right hband (pow_pos e.rpos (d.toNat-1)).le
  rw [mul_assoc (ζ / 4) r, ← radius_power d r] at h₂
  unfold C at h₁
  linarith only [h₁, h₂]

end OneDrop.Shell.Joining

#print axioms OneDrop.Shell.Joining.small_charge
