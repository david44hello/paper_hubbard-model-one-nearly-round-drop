-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.Repeat

@[expose] public section
noncomputable section
namespace OneDrop.Clearing
open Filter Topology HubbardCoexistence HubbardFerro FixedU WeakExchange
open OneDrop.Torus
open scoped Classical

theorem scale_open (d : Dim) (C : ℝ) (hc : 0 ≤ C) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ U : ℝ in atTop, ∀ (L : ℕ) [NeZero L],
      polaronR d U ^ 2 * (C / U * blockSurface d.toNat L) ≤
        ε * ell d U L ^ (d.toNat-1) := by
  have hR : Tendsto (polaronR d) atTop atTop := by
    have hd : -(1 : ℝ) / (d.toReal + 2) < 0 := by cases d <;> norm_num [Dim.toReal]
    exact (tendsto_rpow_neg_nhdsGT_zero hd).comp FixedU.small_exchange
  have ht : Tendsto (fun U => (C * d.toNat / 2) / polaronR d U) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hR
  filter_upwards [ht.eventually_le_const he,eventually_gt_atTop (0:ℝ)] with U h hu
  intro L inst
  have hr := HubbardSurface.polaronR_pos d hu
  have hl : 0 < (L : ℝ) := Nat.cast_pos.mpr (NeZero.pos L)
  have hp := (le_div_iff₀' hl).mpr (blockSurface_bound d.toNat L)
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp (div_nonneg hc hu.le))
    (sq_nonneg _)).trans (le_trans (le_of_eq ?_)
      (mul_le_mul_of_nonneg_right h (pow_nonneg (div_pos hl hr).le (d.toNat-1))))
  have hpow : 1 ≤ d.toNat := by cases d <;> decide
  have H (x : ℝ) : x^d.toNat = x^(d.toNat-1)*x := by
    rw [← pow_succ, Nat.sub_add_cancel hpow]
  conv_lhs => arg 2; arg 1; arg 2; rw [FromZero.energy_scale_eq d hu]
  rw [pow_add,H (polaronR d U),H (L:ℝ),ell,div_pow]
  field_simp
  <;> ring

end OneDrop.Clearing
#print axioms OneDrop.Clearing.scale_open
