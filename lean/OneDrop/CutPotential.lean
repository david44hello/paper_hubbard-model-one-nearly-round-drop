-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.CutMetrics
public import OneDrop.AdmissibleTilt
public import OneDrop.TorusEnsemble
public import FromZero.CircuitProof
public import FromZero.CleaningLaw

@[expose] public section
noncomputable section
namespace OneDrop.Cut

open Filter Topology HubbardCoexistence HubbardFerro FixedU
open FromZero FromZero.Match
open ExactHubbard (Ensemble)
open scoped Classical

variable {d : Dim} {L : ℕ} [NeZero L] {U C ε : ℝ}

open FromZero.Circuit FixedU.BeforeCut

def cap (d : Dim) := max (runCap d) (totalCap d)

theorem cap_pos (d : Dim) : 0 < cap d := (runCap_pos d).trans_le (le_max_left _ _)

set_option maxHeartbeats 1200000 in
/-- Use the specific finite circuit of the paper and keep its original
tail error, even if a larger bound is used for the charge displacement. -/
theorem good_at (hL : 4 ∣ L) (hu : 1 ≤ U) (hs : 32 * cap d ≤ U)
    (hc : cap d ≤ C) :
    (potential d U hL).good U 8300 (C/U) (s₀ d) := by
  have hp := zero_lt_one.trans_le hu
  have hB := (cap_pos d).trans_le hc
  have hr : runCap d / U ≤ 1/32 := by
    rw [div_le_iff₀ hp]
    linarith only [hs,show runCap d ≤ cap d from le_max_left _ _]
  let l := program d hL U
  let n := l.length - 1
  have hl : l.length = 3 * colorCount d := program_length hL U
  have hn : n+1 = l.length := by
    unfold n
    have h := colorCount_pos d
    omega
  have p := schedule_of_list (l := l) (fun x hx => (program_valid hL hu x hx).1) hn
  have tr := p.trace (fun i hi =>
    (program_valid hL hu _ (entry_mem l (by omega : i < l.length))).2.trans hr)
  obtain ⟨hloc,hherm,hper,hshort⟩ :=
    exchange_short (d := d) hp (show 3 < L from Nat.le_of_dvd (NeZero.pos L) hL)
  have ht := tr.remainder
  rw [hn,evolve_all] at ht
  obtain ⟨htl,hth,htp,hsize⟩ := ht
  refine ⟨hloc,hherm,hper,htl,hth,htp,hshort,?_,?_⟩
  · intro S hS
    apply hsize S
    exact lt_of_le_of_lt (Nat.pow_le_pow_right (by decide)
      (by omega : n+2 ≤ 3 * colorCount d + 2)) hS
  · intro x
    have h := weight_at (two_pass_estimate (d := d) hL hu
      (hr.trans (by norm_num : (1:ℝ)/32 ≤ 1/2))) x
    simp only [zero_mul,Real.exp_zero,one_mul] at h
    refine h.trans ?_
    rw [exchangeJ]
    have hj : totalCap d ≤ C := (le_max_right _ _).trans hc
    field_simp
    linarith only [hj,hB]

theorem applies_at (d : Dim) :
    ∃ D : Setup, ∀ᶠ U : ℝ in atTop, circuitError d U ∈ Set.Icc (0:ℝ) 1 ∧
    ∀ L : ℕ, ∀ [NeZero L], ∀ hL : 4 ∣ L,
      Applies D U (potential d U hL) ∧
      (potential d U hL).good U 8300 (circuitError d U) (s₀ d) := by
  obtain ⟨B,n,hrot⟩ := Torus.cut_potential_realization d
  let M := max 4 (max (cap d) B)
  have hm : 4 ≤ M := le_max_left _ _
  have hc : cap d ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hb : B ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨⟨8300,M,s₀ d,n,by norm_num,hm,le_self_pow₀ (by decide) (by omega : 3 * colorCount d + 2 ≠ 0)⟩,?_⟩
  filter_upwards [hrot,eventually_ge_atTop M,eventually_ge_atTop (32 * cap d)] with U hr hu hlarge
  have hu₁ : 1 ≤ U := by linarith only [hm,hu]
  have hp := zero_lt_one.trans_le hu₁
  refine ⟨⟨div_nonneg (cap_pos d).le hp.le,(div_le_one hp).mpr (hc.trans hu)⟩,?_⟩
  intro L inst hL
  obtain ⟨Y,⟨h₁,h₂,h₃,h₄,h₅⟩⟩ := hr L hL
  refine ⟨⟨hu,hL,good_at hL hu₁ hlarge hc,Y,h₁,h₂,h₃,h₄,?_⟩,
    good_at hL hu₁ hlarge le_rfl⟩
  intro χ Δ hΔ hχ hgrad
  exact (h₅ χ Δ hΔ hχ hgrad).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hb hp.le) hΔ) (Nat.cast_nonneg _))

end OneDrop.Cut
#print axioms OneDrop.Cut.good_at
#print axioms OneDrop.Cut.applies_at
