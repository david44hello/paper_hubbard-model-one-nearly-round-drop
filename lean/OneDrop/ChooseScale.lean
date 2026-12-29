-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.Piece
public import OneDrop.MarkChargeScale
public import OneDrop.LocalTrial
public import OneDrop.ShellBox
import Mathlib

@[expose] public section
noncomputable section

namespace OneDrop.Shell

open Filter Topology MeasureTheory HubbardCoexistence HubbardFerro FixedU
open RoundDrop (stretch power surfaceScale surfaceTerm)
open HubbardRegion (Space Lattice)
open OneDrop.Cut (openCost costPart)
open WeakExchange (boundary)
open scoped Classical ENNReal

variable {d : Dim} {m n q : ℕ} {U τ δ r R K C E X : ℝ}

theorem choose_scale (d : Dim) (ht : τ ∈ Set.Ioo (0:ℝ) (1/8)) (r₀ : ℝ) :
    ∀ᶠ m : ℕ in atTop, ∃ r : ℝ, 1 ≤ r ∧ r₀ ≤ r ∧
      r^d.toNat = (1-2*τ)*m ∧ r ≤ stretch d m ∧
      r^(d.toNat-1) ≤ surfaceScale d m := by
  have hp : 0 < 1-2*τ := by linarith only [ht.2]
  let a := (1-2*τ) ^ (1 / d.toReal)
  have ha : 0 < a := Real.rpow_pos_of_pos hp _
  have hdim : 0 < d.toReal := by cases d <;> norm_num [Dim.toReal]
  have hd : (d.toNat:ℝ) = d.toReal := by cases d <;> norm_num [Dim.toReal,Dim.toNat]
  have h1 : a ≤ 1 := Real.rpow_le_one hp.le (by linarith only [ht.1]) (by positivity)
  have hadd : a ^ d.toNat = 1-2*τ := by
    rw [← Real.rpow_natCast,hd]
    unfold a
    rw [← Real.rpow_mul hp.le,one_div,inv_mul_cancel₀ hdim.ne',Real.rpow_one]
  have htend : Tendsto (fun m : ℕ => a * stretch d m) atTop atTop :=
    (tendsto_rpow_atTop (one_div_pos.mpr hdim) |>.comp tendsto_natCast_atTop_atTop).const_mul_atTop ha
  filter_upwards [htend.eventually_ge_atTop 1,htend.eventually_ge_atTop r₀,
    eventually_ge_atTop 1] with m hg hr hm
  have hs : 0 ≤ stretch d m := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hle := mul_le_of_le_one_left hs h1
  refine ⟨a * stretch d m,hg,hr,?_,hle,?_⟩
  · rw [mul_pow,hadd,OneDrop.MarkCharge.stretch_volume]
  refine (pow_le_pow_left₀ (zero_le_one.trans hg) hle _).trans_eq ?_
  rw [stretch,surfaceScale,power,← Real.rpow_natCast,← Real.rpow_mul (Nat.cast_nonneg _)]
  congr 1
  cases d <;> norm_num [Dim.toReal,Dim.toNat]

private lemma choose_sector_arith {S m a n j T E X σ : ℝ}
    (hσ : 0 ≤ σ) (hτ : τ ∈ Set.Ioo (0:ℝ) (1/8)) (hm : 0 < m)
    (hr : 1 ≤ r) (hS : 0 < S) (hSr : r*S = (1-2*τ)*m)
    (hK : 0 < K) (hk : K*τ = σ+2) (hkr : K ≤ r)
    (hδ : 0 < δ) (hδτ : (6+K)*δ ≤ τ) (ht : 1 ≤ T) (hj : j ≤ n)
    (hX : X + K/r * |a-n-(1-2*τ)*m| ≤ (σ+(4+K)*δ)*S)
    (hE : E + T*(n-j) ≤ X + δ*S)
    (hl : -(δ*S) ≤ E) :
    (1-4*τ)*m ≤ a-j ∧ a-j ≤ m ∧ E + δ*S ≤ (σ+τ)*S := by
  have hr0 := zero_lt_one.trans_le hr
  have ht₀ := hτ.1
  have hn := sub_nonneg.mpr hj
  have hq := div_pos hK hr0
  have ht' : K/r ≤ T := (div_le_one_of_le₀ hkr hr0.le).trans ht
  have hx : E + K/r * |a-j-(1-2*τ)*m| ≤ (σ+(5+K)*δ)*S := by
    have ha : |a-j-(1-2*τ)*m| ≤ |a-n-(1-2*τ)*m| + (n-j) := by
      rw [show a-j-(1-2*τ)*m = (a-n-(1-2*τ)*m)+(n-j) by ring]
      simpa only [abs_of_nonneg hn] using abs_add_le (a-n-(1-2*τ)*m) (n-j)
    linarith only [hX,hE,mul_le_mul_of_nonneg_left ha hq.le,mul_le_mul_of_nonneg_right ht' hn]
  have hfee := mul_le_mul_of_nonneg_right hδτ hS.le
  have hcost : K/r * |a-j-(1-2*τ)*m| ≤ K/r * (τ*(r*S)) := by
    rw [show K/r * (τ*(r*S)) = (K*τ)*S by field_simp,hk]
    linarith only [hx,hl,hfee,mul_le_mul_of_nonneg_right hτ.2.le hS.le,hS]
  have htarget := le_of_mul_le_mul_left hcost hq
  rw [hSr] at htarget
  have hle : τ*((1-2*τ)*m) ≤ τ*m := by
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hm.le (by linarith)) ht₀.le
  obtain ⟨hlo,hhi⟩ := abs_le.mp (htarget.trans hle)
  have h0 := mul_pos ht₀ hm
  exact ⟨by linarith only [hlo,h0],by linarith only [hhi,h0],
    by linarith only [hx,hfee,mul_nonneg hq.le (abs_nonneg (a-j-(1-2*τ)*m))]⟩

theorem select_piece_charge {A n j : ℕ} {T : ℝ}
    (hs : 0 ≤ surfaceTerm d) (ht : τ ∈ Set.Ioo (0:ℝ) (1/8)) (hm : 1 ≤ m)
    (hr : 1 ≤ r) (hvol : r^d.toNat = (1-2*τ)*m)
    (hK : 0 < K) (hk : K*τ = surfaceTerm d+2) (hkr : K ≤ r)
    (hδ : 0 < δ) (hδτ : (6+K)*δ ≤ τ) (hT : 1 ≤ T) (hj : j ≤ n)
    (hX : X + K/r * |(A:ℝ)-n-r^d.toNat| ≤ (surfaceTerm d+(4+K)*δ)*r^(d.toNat-1))
    (hE : E + T*((n:ℝ)-j) ≤ X + δ*r^(d.toNat-1))
    (hl : -(δ*r^(d.toNat-1)) ≤ E) :
    j ≤ A ∧ (1-4*τ)*m ≤ ((A-j:ℕ):ℝ) ∧ A-j ≤ m ∧
    E + δ*r^(d.toNat-1) ≤ (surfaceTerm d+τ)*r^(d.toNat-1) := by
  have h1 : 1 ≤ d.toNat := by cases d <;> decide
  have hsr : r*r^(d.toNat-1) = (1-2*τ)*m := by rw [← pow_succ',Nat.sub_add_cancel h1,hvol]
  rw [hvol] at hX
  have hm' : (0:ℝ) < m := Nat.cast_pos.mpr hm
  obtain ⟨h₁,h₂,h₃⟩ := choose_sector_arith hs ht hm' hr (pow_pos (zero_lt_one.trans_le hr) _)
    hsr hK hk hkr hδ hδτ hT (Nat.cast_le.mpr hj) hX hE hl
  have ha : (j:ℝ) ≤ A := sub_nonneg.mp ((mul_nonneg
    (by linarith only [ht.2] : 0 ≤ 1-4*τ) hm'.le).trans h₁)
  have ha' := Nat.cast_le.mp ha
  refine ⟨ha',by rwa [Nat.cast_sub ha'],?_,h₃⟩
  exact Nat.cast_le.mp (by rwa [Nat.cast_sub ha'] : ((A-j:ℕ):ℝ) ≤ m)

end OneDrop.Shell
#print axioms OneDrop.Shell.select_piece_charge
