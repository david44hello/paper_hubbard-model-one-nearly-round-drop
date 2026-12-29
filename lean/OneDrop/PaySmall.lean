-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Version 0.10. Count the unmatched holes when the full blocks occupy little volume.
module

public import OneDrop.MainClaims
public import FromZero.Charge
public import RoundDrop.Geometry

@[expose] public section
noncomputable section
namespace OneDrop.PaySmall

open HubbardCoexistence HubbardFerro HubbardSurface WeakExchange FixedU ExactHubbard
open FromZero FromZero.Labels
open RoundDrop (power surfaceScale)
open scoped Classical

variable {d : Dim} {L : ℕ} [NeZero L] (G : Layout d L)
  {U S b c₅ : ℝ} {h : ℕ} {s : G.Record} {X : Occupation d L}

def cost (d : Dim) (S : ℝ) :=
  1 + 8 * rhoStarConst d * ((2*S)^d.toNat + ((2*S)^d.toNat)^2) + 2*(2*S)^(d.toNat+2)

theorem cost_pos (d : Dim) (hS : 0 < S) : 0 < cost d S := by
  have := Sec1.rhoStarConst_pos d
  unfold cost
  positivity

/-- The factor eight in the earlier charge decomposition is absorbed
by splitting the cases at h/(48ρ*) instead of h/(6ρ*). -/
theorem real_count (hu : 0 < U) (hb : b ∈ Set.Ioo (0:ℝ) (1/8))
    (hx : amp G U b c₅ s X ≠ 0) (hs : s ∈ leaves G) (hscale : G.scale U 0 ≤ 2*S)
    (hh : h ≤ torusSites d L) (hX : X.card = torusSites d L - h) :
    (h:ℝ) ≤ 24 * rhoStarConst d * (G.scale U 0 ^ d.toNat * (F G s).card) +
      cost d S * (P G U s X + Jcost G U b c₅ s X) := by
  have hρ := Sec1.rhoStarConst_pos d
  have ht := unit_volume_pos G hu 0
  have hS := ht.trans_le hscale
  have hP : 0 ≤ P G U s X := pay_nonnegative G hu s X _
  have hJ := J_nonnegative G hu b c₅ s X
  have he := pow_le_pow_left₀ ht.le hscale d.toNat
  have he' := pow_le_pow_left₀ ht.le hscale (d.toNat+2)
  have hm := (mixed_bound G hu s X).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he hρ.le) hP)
  have ho := (occupied_bound G hu hb hx).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (pow_nonneg ht.le _) he 2) hρ.le) hP)
  have hj := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left he' (by norm_num : (0:ℝ) ≤ 2)) hJ
  apply (split_total G hu hx hh hX).trans
  let A := 8 * rhoStarConst d * ((2*S)^d.toNat + ((2*S)^d.toNat)^2)
  let B := 2*(2*S)^(d.toNat+2)
  have ha : 0 ≤ A := by unfold A; positivity
  have hb' : 0 ≤ B := by unfold B; positivity
  have hc := mul_nonneg ha hJ
  have hd := mul_nonneg hb' hP
  unfold A at hc
  unfold B at hd
  unfold cost
  linarith only [full_bound G hu hb hx hs,hm,ho,hj,hP,hJ,hc,hd]

theorem pay_small (hu : 0 < U) (hb : b ∈ Set.Ioo (0:ℝ) (1/8))
    (hx : amp G U b c₅ s X ≠ 0) (hs : s ∈ leaves G) (hscale : G.scale U 0 ≤ 2*S)
    (hh : h ≤ torusSites d L) (hX : X.card = torusSites d L - h)
    (hpos : 1 ≤ h)
    (hv : G.scale U 0 ^ d.toNat * (F G s).card ≤ (h:ℝ) / (48 * rhoStarConst d)) :
    (2 * cost d S)⁻¹ * surfaceScale d h ≤ P G U s X + Jcost G U b c₅ s X := by
  have hρ := Sec1.rhoStarConst_pos d
  have hp := cost_pos d (by linarith [(unit_volume_pos G hu 0).trans_le hscale] : 0 < S)
  rw [inv_mul_le_iff₀ (by positivity : 0 < 2 * cost d S)]
  refine (Real.rpow_le_self_of_one_le (by exact_mod_cast hpos : (1 : ℝ) ≤ h)
    (RoundDrop.power_lt d).le).trans ?_
  linarith only [real_count G hu hb hx hs hscale hh hX,(le_div_iff₀ (by positivity)).mp hv]

end OneDrop.PaySmall
#print axioms OneDrop.PaySmall.pay_small
