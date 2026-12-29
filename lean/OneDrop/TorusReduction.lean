-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.ZeroSurface
public import OneDrop.TilingFloor

@[expose] public section
noncomputable section
namespace OneDrop.Neutral
open Filter Topology HubbardCoexistence HubbardFerro FixedU
open HubbardCoexistence.Phys
open OneDrop.Torus
open scoped Classical
variable {d : Dim} {L q : ℕ} [NeZero L] {C U ε : ℝ}

lemma lower_mono {Z : FromZero.Potential d L} {δ : ℝ} (hR : 0 < polaronR d U)
    (hl : Cut.torusLower Z U C ε) (he : ε ≤ δ) :
    Cut.torusLower Z U C δ := by
  intro n hn f hf
  have hp : 0 ≤ (L:ℝ) / polaronR d U := div_nonneg (Nat.cast_nonneg _) hR.le
  exact (sub_le_sub (neg_le_neg (mul_le_mul_of_nonneg_right he (pow_nonneg hp _)))
    le_rfl).trans (hl n hn f hf)

/-- The charge-zero comparison in Lemma 2.6 does not require a bound
on nonzero sectors, or a charge correction after cutting the boxes. -/
theorem undoped_ensemble (d : Dim) :
    ∃ e : ℝ → ℝ, Cut.vanishes e ∧
    ∀ᶠ U : ℝ in atTop, ∀ L : ℕ, ∀ [NeZero L], ∀ hL : upperSide L,
      ∀ f : ExactHubbard.Ensemble d L, Cut.groundZero (Cut.potential d U hL.2) U f →
        |Cut.torusEnergy (Cut.potential d U hL.2) U f| ≤
          e (polaronR d U) * ell d U L ^ (d.toNat-1) := by
  obtain ⟨K,hK,h⟩ := finite_rate d
  obtain ⟨B,n,hy⟩ := cut_potential_realization d
  have ht : Tendsto (fun R : ℝ => K/R) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  refine ⟨fun R => |K/R|,⟨fun _ => abs_nonneg _,by simpa only [abs_zero] using ht.abs⟩,?_⟩
  filter_upwards [h,hy,eventually_gt_atTop (0:ℝ)] with U hU hr hu
  intro L inst hL f hf
  obtain ⟨Y,hY⟩ := hr L hL.2
  rw [torusEnergy_eq_undopedValue hu hY hf,abs_of_pos (div_pos hK (HubbardSurface.polaronR_pos d hu))]
  exact hU L hL

theorem lemma_2_6_of_lower (h : Cut.LowerLaw) : Cut.lemma_2_6 := by
  intro d
  obtain ⟨C,hC,ε,hε,lower⟩ := h d
  obtain ⟨δ,hδ,upper⟩ := undoped_ensemble d
  refine ⟨C,hC,fun R => max (ε R) (δ R),
    ⟨fun R => (hε.1 R).trans (le_max_left _ _),by
      simpa only [max_self] using hε.2.max hδ.2⟩,?_⟩
  filter_upwards [lower,upper,eventually_gt_atTop (0:ℝ)] with U hl hu hp
  intro L inst hL R l Z hs
  refine ⟨lower_mono (HubbardSurface.polaronR_pos d hp) (hl L hL hs) (le_max_left _ _),?_⟩
  intro f hf
  exact (hu L hL f hf).trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
    (pow_nonneg (zero_le_one.trans hs) _))

theorem lemma_2_6_of_tiling (h : ∀ d, Dense.TilingLaw d) : Cut.lemma_2_6 :=
  lemma_2_6_of_lower (Dense.lower_of_tiling h)

end OneDrop.Neutral
#print axioms OneDrop.Neutral.undoped_ensemble
#print axioms OneDrop.Neutral.lemma_2_6_of_lower
#print axioms OneDrop.Neutral.lemma_2_6_of_tiling
