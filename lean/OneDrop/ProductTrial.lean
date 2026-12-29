-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.MarkLaw
public import OneDrop.Torus
import OneDrop.PayDichotomy
import FromZero.Prescribed
import FromZero.ChainRate

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OneDrop.Pairs.Trial

open HubbardCoexistence HubbardFerro FixedU
open ExactHubbard (Layout)

variable {d : Dim} {L : ℕ} [NeZero L]

/-- The trial's fixed dyadic base accommodates every requested period
whose next power of two is at most the polaron radius. -/
theorem product_layout {A : Trial d L} {B : GridPlan d} {S δ : ℝ}
    (ha : A.compatible B S) (hR : 0 < A.R) (hd : δ ≤ 1/2) (h1 : 1 ≤ δ * A.R) :
    OneDrop.Torus.ProductLayout A.G A.U S δ A.par.M A.G.k := by
  obtain ⟨_, hs, _, ⟨hst, hm, _⟩, hpr, _, _, hside, htop, _⟩ := ha
  have hdy (i : ℕ) (hi : i ≤ A.G.k) := (hside i hi).2
  refine ⟨hpr, fun _ hi _ ha' x => FromZero.profile_eq A.G hpr hi ha' x,
    hst, hm, rfl, hdy, hs, ?_, ?_⟩
  · have hbase : A.G.sideAt 0 = A.G.q := by rw [Layout.sideAt, A.G.base, one_mul]
    have hscale : 1 ≤ (A.G.q : ℝ) / A.R := by
      simpa only [Layout.scale, hbase, R] using hst.2.2.2.1
    have hq := (one_le_div hR).mp hscale
    obtain ⟨j, hj⟩ := hdy 0 (Nat.zero_le _)
    rw [hbase] at hj
    obtain ⟨k, hk, hk'⟩ := exists_nat_pow_near h1 (by norm_num : (1 : ℝ) < 2)
    refine ⟨k, hk, hk', ?_⟩
    have hle : (2 : ℝ) ^ (k + 1) ≤ A.G.q := by
      rw [pow_succ]
      linarith only [hk, mul_le_mul_of_nonneg_right hd hR.le, hq]
    rw [hj] at hle ⊢
    push_cast at hle
    apply pow_dvd_pow
    by_contra! h
    exact hle.not_gt (pow_lt_pow_right₀ (by norm_num) h)
  · change 8 * ((A.G.sideAt A.G.k : ℝ) / A.R) ≤ (L : ℝ) / A.R
    rw [← mul_div_assoc, div_le_div_iff_of_pos_right hR]
    exact_mod_cast htop

/-- At the stopping level the trial rate uses the actual rounded scales.
Standardness already supplies the lower bound on the base scale. -/
theorem loss_eq (A : Trial d L) {B : GridPlan d} {S η : ℝ}
    (ha : A.compatible B S) (hp : A.par.valid d η) :
    A.levelLoss A.G.k =
      OneDrop.Torus.topLoss A.G A.U A.par.b A.par.c₅ A.par.rateConst := by
  obtain ⟨_, _, _, ⟨hst, _⟩, _⟩ := ha
  obtain ⟨hb, _, _, _, _, _, _, _, _, _, _, _, _, _, h₅⟩ := hp
  exact FromZero.ChainRate.errorAt_eq A.G A.par.rateConst hb.1.le h₅.1.le
    (zero_le_one.trans hst.2.2.2.1) hst.2.1

/-- The full region counts all full base cubes, even for an arbitrary record. -/
theorem full_vol (A : Trial d L) (s : A.G.Record) :
    WeakExchange.vol d A.R (A.full s) =
      ((FromZero.Labels.F A.G s).card : ℝ) * A.s₁ ^ d.toNat := by
  have hv := OneDrop.Torus.actual_volume A.G A.U s
  rw [MarkCharge.density, div_mul_eq_mul_div, mul_div_assoc, PaySurface.fullVolume,
    mul_comm (A.G.scale A.U 0 ^ d.toNat)] at hv
  exact mul_left_cancel₀ (HubbardSurface.Sec1.rhoStarConst_pos d).ne' hv

#print axioms product_layout
#print axioms loss_eq
#print axioms full_vol

end OneDrop.Pairs.Trial
