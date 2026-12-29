-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib

@[expose] public section
noncomputable section
open Filter Topology
namespace OneDrop

/-- The first drop, the geometric tail and the small residue fit under a
single tolerance when the initial fraction is chosen first. -/
theorem surface_tolerance {p σ A C ζ : ℝ} (hp : 0 < p) (hA : 0 < A) (hζ : 0 < ζ) :
    ∃ τ ∈ Set.Ioo (0:ℝ) (1/8),
      (σ * A + 5 * τ^2) / (1 - τ) +
        C * (4 * τ)^p / (1 - (4 * τ)^p) + C * τ + τ ≤ (σ + ζ) * A := by
  let f : ℝ → ℝ := fun τ =>
    (σ * A + 5 * τ ^ 2) / (1 - τ) +
      C * (4 * τ) ^ p / (1 - (4 * τ) ^ p) + C * τ + τ
  have hid : ContinuousAt (fun τ : ℝ => τ) 0 := continuousAt_id
  have hc : ∀ c : ℝ, ContinuousAt (fun _ : ℝ => c) 0 := fun _ => continuousAt_const
  have h4 : ContinuousAt (fun τ : ℝ => 4 * τ) 0 := (hc 4).mul hid
  have hpow : ContinuousAt (fun τ : ℝ => (4 * τ) ^ p) 0 :=
    (Real.continuous_rpow_const hp.le).continuousAt.comp h4
  have hden1 : (1 : ℝ) - 0 ≠ 0 := by norm_num
  have hden2 : (1 : ℝ) - (4 * (0 : ℝ)) ^ p ≠ 0 := by
    simp [Real.zero_rpow hp.ne']
  have h1 : ContinuousAt (fun τ : ℝ => (σ * A + 5 * τ ^ 2) / (1 - τ)) 0 :=
    ((hc (σ * A)).add ((hc 5).mul (hid.pow 2))).div ((hc 1).sub hid) hden1
  have h2 : ContinuousAt (fun τ : ℝ => C * (4 * τ) ^ p / (1 - (4 * τ) ^ p)) 0 :=
    ((hc C).mul hpow).div ((hc 1).sub hpow) hden2
  have hf : ContinuousAt f 0 :=
    ((h1.add h2).add ((hc C).mul hid)).add hid
  have hf0 : f 0 = σ * A := by
    simp [f, Real.zero_rpow hp.ne']
  have hlt : f 0 < (σ + ζ) * A := by
    rw [hf0, add_mul]
    exact lt_add_of_pos_right (σ * A) (mul_pos hζ hA)
  have hpos : ∀ᶠ τ in 𝓝[>] (0 : ℝ), 0 < τ := self_mem_nhdsWithin
  have hsmall : ∀ᶠ τ in 𝓝[>] (0 : ℝ), τ < 1 / 8 :=
    (hid.tendsto.mono_left nhdsWithin_le_nhds).eventually
      (show ∀ᶠ y : ℝ in 𝓝 0, y < 1 / 8 from Iio_mem_nhds (by norm_num))
  have hbound : ∀ᶠ τ in 𝓝[>] (0 : ℝ), f τ < (σ + ζ) * A :=
    (hf.tendsto.mono_left nhdsWithin_le_nhds).eventually
      (show ∀ᶠ y : ℝ in 𝓝 (f 0), y < (σ + ζ) * A from Iio_mem_nhds hlt)
  obtain ⟨τ, ⟨hτ0, hτ8⟩, hτf⟩ := ((hpos.and hsmall).and hbound).exists
  exact ⟨τ, ⟨hτ0, hτ8⟩, hτf.le⟩

end OneDrop
