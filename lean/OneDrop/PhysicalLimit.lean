-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.SignedLimit
public import FixedU.ThermoH

@[expose] public section
noncomputable section
namespace OneDrop.Steep

open Filter Topology HubbardCoexistence HubbardFerro FixedU
open WeakExchange (side side_top side_size rounded rounded_le density_rounded)
open scoped Classical
variable {d : Dim} {U : ℝ} {E : ℝ → ℝ}

/-- A witness for the signed-density thermodynamic function. -/
def physical (d : Dim) (U x : ℝ) :=
  polaronR d U ^ (d.toNat + 2) * hubEnergy d U (|x| / polaronR d U ^ d.toNat) +
    polaronR d U ^ 2 * (U - 4*d.toReal) * max (-x) 0

variable {L n : ℕ} [NeZero L]

lemma positive_energy (d : Dim) (U : ℝ) {h : ℕ} (hh : h ≤ torusSites d L) :
    signedEnergy d U L (torusSites d L - h) =
      polaronR d U ^ (d.toNat + 2) * hubExcess d U L h := by
  rw [signedEnergy]
  rw [ScaleGap.hubExcess_eq_minimum U hh,Nat.cast_sub hh,sub_sub_cancel,
    pow_add,volume,div_div_eq_mul_div]
  ring

lemma absolute_charge (hu : 0 < U) (hl : IsEvenTorusSize L) (hn : n ≤ 2 * torusSites d L) :
    let x := ((torusSites d L:ℝ) - n) / volume d U L
    ∃ h ≤ torusSites d L, holeDensity d L h = |x| / polaronR d U ^ d.toNat ∧
      signedEnergy d U L n = polaronR d U ^ (d.toNat+2) * hubExcess d U L h +
        polaronR d U ^ 2 * (U - 4*d.toReal) * max (-x) 0 := by
  intro x
  have hp := pow_pos (HubbardSurface.polaronR_pos d hu) d.toNat
  have hv : 0 < volume d U L := div_pos (Nat.cast_pos.mpr (pow_pos (NeZero.pos L) d.toNat)) hp
  have hd (h : ℕ) : holeDensity d L h =
      ((h:ℝ) / volume d U L) / polaronR d U ^ d.toNat := by
    rw [volume,div_div_eq_mul_div,← div_mul_eq_mul_div,mul_div_cancel_right₀ _ hp.ne']
    rfl
  rcases le_total n (torusSites d L) with he | he
  · let h := torusSites d L - n
    have hh : h ≤ torusSites d L := Nat.sub_le _ _
    have hx : x = h / volume d U L := by unfold x h; rw [Nat.cast_sub he]
    have hpos : 0 ≤ x := hx.symm ▸ div_nonneg (Nat.cast_nonneg _) hv.le
    refine ⟨h,hh,by rw [abs_of_nonneg hpos,hx,hd],?_⟩
    rw [max_eq_right (neg_nonpos.mpr hpos),mul_zero,add_zero,← positive_energy d U hh]
    rw [show torusSites d L - h = n from Nat.sub_sub_self he]
  · let h := n - torusSites d L
    have hh : h ≤ torusSites d L := by unfold h; omega
    have hx : -x = h / volume d U L := by unfold x h; rw [Nat.cast_sub he,← neg_div,neg_sub]
    have hpos : 0 ≤ -x := hx.symm ▸ div_nonneg (Nat.cast_nonneg _) hv.le
    refine ⟨h,hh,by rw [abs_of_nonpos (neg_nonneg.mp hpos),hx,hd],?_⟩
    rw [max_eq_left hpos,hx,← positive_energy d U hh,← electron_hole d U hl hh]
    rw [show torusSites d L + h = n from Nat.add_sub_of_le he]

private lemma negpart {x y : ℝ} : |max (-x) 0 - max (-y) 0| ≤ |x-y| := by
  rw [abs_le]
  obtain ⟨h₁,h₂⟩ := abs_le.mp (le_refl |x-y|)
  constructor <;> rcases le_total (-x) 0 with hx|hx <;> rcases le_total (-y) 0 with hy|hy <;>
    simp [hx,hy] <;> linarith

set_option maxHeartbeats 650000 in
theorem limit_physical (d : Dim) (hu : 0 < U) : Limit d U (physical d U) := by
  intro x hx ε hε
  let V := polaronR d U ^ d.toNat
  let G := polaronR d U ^ (d.toNat+2)
  let C := polaronR d U ^ 2 * (U-4*d.toReal)
  have hv : 0 < V := pow_pos (HubbardSurface.polaronR_pos d hu) _
  have hg : 0 < G := pow_pos (HubbardSurface.polaronR_pos d hu) _
  have hx' : |x| / V ∈ Set.Icc (0:ℝ) 1 :=
    ⟨div_nonneg (abs_nonneg _) hv.le,(div_le_one hv).mpr (abs_le.mpr hx)⟩
  obtain ⟨m,hm⟩ := local_uniform_hub (thermoH d U hu) hx' (div_pos (half_pos hε) hg)
  refine ⟨min (1 / ((m:ℝ)+1) * V) ((ε/2)/(|C|+1)),by positivity,?_⟩
  filter_upwards [eventually_ge_atTop m] with L hL
  intro inst hl n hn N h hnear
  let y := h / volume d U L
  have hδ : |y-x| < min (1 / ((m:ℝ)+1) * V) ((ε/2)/(|C|+1)) := hnear
  obtain ⟨k,hk,hd,he⟩ := absolute_charge hu hl hn
  have hclose : dist (holeDensity d L k) (|x| / V) < 1 / ((m:ℝ)+1) := by
    rw [Real.dist_eq,hd,← sub_div,abs_div,abs_of_pos hv,div_lt_iff₀ hv]
    exact (abs_abs_sub_abs_le_abs_sub _ _).trans_lt (lt_min_iff.mp hδ).1
  have h₁ := hm L k hl hk hL hclose
  rw [Real.dist_eq,lt_div_iff₀ hg,mul_comm] at h₁
  have h₂ : |C * (max (-y) 0 - max (-x) 0)| ≤ ε/2 := by
    rw [abs_mul]
    refine (mul_le_mul (le_add_of_nonneg_right zero_le_one) negpart
      (abs_nonneg _) (by positivity)).trans ?_
    exact (mul_comm _ _).trans_le ((lt_div_iff₀ (by positivity : 0 < |C|+1)).mp
      (lt_min_iff.mp hδ).2).le
  change |signedEnergy d U L n - physical d U x| ≤ ε
  rw [he]
  change |G * hubExcess d U L k + C * max (-y) 0 -
    (G * hubEnergy d U (|x| / V) + C * max (-x) 0)| ≤ ε
  rw [add_sub_add_comm,← mul_sub,← mul_sub]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_pos hg]
  exact (add_le_add h₁.le h₂).trans_eq (add_halves ε)

end OneDrop.Steep
#print axioms OneDrop.Steep.limit_physical
