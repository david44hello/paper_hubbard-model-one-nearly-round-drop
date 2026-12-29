-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.Repeat

@[expose] public section
noncomputable section
namespace OneDrop.Patchwork

open Filter Topology HubbardCoexistence HubbardFerro FixedU
open OneDrop.Torus
open ExactHubbard (volume)

/-- In scaled units the whole interval up to the chosen fraction of ρ* is
physical and has exactly the slope used in the finite sector energy. -/
private lemma linear_band (d : Dim) {η : ℝ} (hη : η ∈ Set.Ioo (0:ℝ) 1) :
    ∀ᶠ U : ℝ in atTop, 0 < U ∧ (1-η) * rhoStarConst d ≤ polaronR d U ^ d.toNat ∧
      ∀ x ∈ Set.Icc (0:ℝ) ((1-η) * rhoStarConst d),
        Steep.physical d U x = scaledSlope d U * x := by
  filter_upwards [FromZero.linearity d η hη.1 hη.2, ExactHubbard.critical_eventually d,
    eventually_gt_atTop (0:ℝ)] with U hlin hc hu
  have hr := HubbardSurface.polaronR_pos d hu
  have hd := pow_pos hr d.toNat
  let q := (1-η) * ExactHubbard.critical d U
  have hq : 0 < q := mul_pos (sub_pos.mpr hη.2) hc.1
  have hq1 : q ≤ 1 := (mul_le_of_le_one_left hc.1.le (sub_le_self _ hη.1.le)).trans hc.2
  have he : (1-η) * rhoStarConst d = q * polaronR d U ^ d.toNat := by
    unfold q
    rw [mul_assoc, mul_comm (ExactHubbard.critical d U), FromZero.scaled_critical d hu]
  have htop := he.trans_le (mul_le_of_le_one_left hd.le hq1)
  obtain ⟨m, hm⟩ := hlin.2
  have hs : FromZero.initial d U = m := FromZero.ray_slope hq hm
  refine ⟨hu, htop, fun x hx => ?_⟩
  have hxq := (div_le_iff₀ hd).mpr (hx.2.trans_eq he)
  rw [ScaleGap.eq_hubEnergy hu (Steep.limit_physical d hu) ⟨hx.1, hx.2.trans htop⟩,
    hm _ ⟨div_nonneg hx.1 hd.le, hxq⟩, ← hs, pow_add]
  change _ = polaronR d U ^ 2 * FromZero.initial d U * x
  field_simp

/-- Trial sectors for Lemma 3.1. Rounding the target charge up costs less
than one hole, absorbed by the gap to the end of the linear interval. -/
theorem dense_seed (d : Dim) {ν : ℝ} (hν : ν ∈ Set.Ioc (0:ℝ) (1/16)) :
    ∀ᶠ U : ℝ in atTop, ∀ δ : ℝ, 0 < δ → ∀ᶠ M : ℕ in atTop, ∀ [NeZero M], IsEvenTorusSize M →
      ∃ h ≤ torusSites d M, (1-ν/4) * rhoStarConst d * volume d U M ≤ (h:ℝ) ∧
        (h:ℝ) ≤ 2 * rhoStarConst d * volume d U M ∧
        sectorValue d U M (torusSites d M-h) ≤ δ * volume d U M := by
  have hη : ν/8 ∈ Set.Ioo (0:ℝ) 1 := ⟨by linarith only [hν.1], by linarith only [hν.2]⟩
  let a := (1-ν/4) * rhoStarConst d
  let b := (1-ν/8) * rhoStarConst d
  have hρ := HubbardSurface.Sec1.rhoStarConst_pos d
  have ha : 0 < a := mul_pos (by linarith only [hν.2]) hρ
  have hab : a < b := mul_lt_mul_of_pos_right (by linarith only [hν.1]) hρ
  have hb : b ≤ 2 * rhoStarConst d := mul_le_mul_of_nonneg_right (by linarith only [hν.1]) hρ.le
  filter_upwards [linear_band d hη] with U hU
  obtain ⟨hu, hcap, hlinear⟩ := hU
  have hd := pow_pos (HubbardSurface.polaronR_pos d hu) d.toNat
  have hsites : Tendsto (fun M : ℕ => (torusSites d M : ℝ)) atTop atTop := by
    apply tendsto_natCast_atTop_atTop.comp
    exact tendsto_atTop_mono (fun M => Nat.le_self_pow (by cases d <;> decide : d.toNat ≠ 0)
      M) tendsto_id
  have hvol : Tendsto (volume d U) atTop atTop := hsites.atTop_div_const hd
  intro δ hδ
  filter_upwards [(hvol.const_mul_atTop (sub_pos.mpr hab)).eventually_ge_atTop 1,
    Clearing.sectorValue_uniform d hu hδ] with M hgap hsector
  intro inst hev
  have hv := FromZero.volume_pos d M hu
  let h := ⌈a * volume d U M⌉₊
  have hmax : (h:ℝ) ≤ b * volume d U M := by
    refine (Nat.ceil_lt_add_one (mul_nonneg ha.le hv.le)).le.trans ?_
    rw [add_comm, ← le_sub_iff_add_le, ← sub_mul]
    exact hgap
  have hh : h ≤ torusSites d M := by
    apply (Nat.cast_le (α := ℝ)).mp
    refine hmax.trans ((mul_le_mul_of_nonneg_right hcap hv.le).trans_eq ?_)
    rw [volume, mul_div_cancel₀ _ hd.ne']
  refine ⟨h, hh, Nat.le_ceil _, hmax.trans (mul_le_mul_of_nonneg_right hb hv.le), ?_⟩
  have hx : Dense.density d U M (torusSites d M-h) ∈ Set.Icc (0:ℝ) b := by
    rw [Dense.density, signedCharge, Nat.cast_sub hh, sub_sub_cancel]
    exact ⟨div_nonneg (Nat.cast_nonneg _) hv.le, (div_le_iff₀ hv).mpr hmax⟩
  have he := (abs_le.mp (hsector hev (torusSites d M-h) (by omega))).2
  rw [hlinear _ hx, sub_self, sub_zero, Dense.cost, div_le_iff₀ hv] at he
  exact he

end OneDrop.Patchwork

#print axioms OneDrop.Patchwork.dense_seed
