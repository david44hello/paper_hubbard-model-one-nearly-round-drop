-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.StateSplit
public import OneDrop.Shell
import HubbardCoexistence.Phys.Bridge.Lattice
import WeakExchange.TruncatedPair
import WeakExchange.WhitneyGrid
import Mathlib

@[expose] public section
noncomputable section

namespace OneDrop.Shell

open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro
open WeakExchange (Law)
open scoped Classical InnerProductSpace

/-! ### Signed charge on a finite electron sector -/

variable {V : Type} [Fintype V] [DecidableEq V]

private lemma charge_apply (ψ : Fock (V × Fin 2)) (X : Occupation V) :
    chargeOp V ψ X = ((Fintype.card V : ℂ) - X.card) * ψ X := by
  have hsite (x : V) : emptyOp x - doubleOp x = 1 - siteNumber x := by
    rw [emptyOp, doubleOp, siteNumber, Fin.sum_univ_two]
    noncomm_ring
  have hcount : ∑ x : V, siteOcc X x = X.card := by
    have h : ∑ p : V × Fin 2, (if p ∈ X then (1 : ℂ) else 0) = X.card := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      simp
    rw [Fintype.sum_prod_type] at h
    exact h
  rw [chargeOp, end_sum_apply]
  simp only [hsite, LinearMap.sub_apply, PiLp.sub_apply, Module.End.one_apply, siteNumber_apply]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Finset.sum_mul, hcount, sub_mul]

private lemma expect_charge_sector {n : ℕ} {ψ : Fock (V × Fin 2)}
    (hψ : ψ ∈ electronSector (V × Fin 2) n) (hn : ‖ψ‖ = 1) :
    expect (chargeOp V) ψ = (Fintype.card V : ℝ) - n := by
  have he : chargeOp V ψ = (((Fintype.card V : ℝ) - n : ℝ) : ℂ) • ψ := by
    ext X
    rw [charge_apply, PiLp.smul_apply, smul_eq_mul, Complex.ofReal_sub,
      Complex.ofReal_natCast, Complex.ofReal_natCast]
    by_cases hx : X.card = n
    · rw [hx]
    · rw [hψ X hx, mul_zero, mul_zero]
  rw [expect, he, inner_smul_right, inner_self_eq_norm_sq_to_K, hn]
  simp

/-! ### Selection with the absolute charge penalty -/

private lemma mean_cost {ι : Type} [Fintype ι] (π : Law ι) (E q : ι → ℝ)
    (α μ B k t : ℝ) :
    π.mean (fun i => α * (E i - μ * q i - B) + k * |q i - t|) =
      α * (π.mean E - B) - α * μ * π.mean q + k * π.mean (fun i => |q i - t|) := by
  have mean_sub (f g : ι → ℝ) : π.mean (fun i => f i - g i) = π.mean f - π.mean g := by
    simp only [Law.mean, mul_sub, Finset.sum_sub_distrib]
  rw [Law.mean_add, Law.mean_scale, mean_sub, mean_sub, Law.mean_scale,
    Law.mean_const, Law.mean_scale]
  ring

variable {d : Dim}

/-- The same component pays for energy and charge deviation. Positive weight
preserves all the vanishing projections on the original collar. -/
private lemma select_component {A : Finset (HubbardRegion.Lattice d)} {ρ : ElectronOp ↥A}
    {b : ℝ} (T : ElectronOp ↥A) (U K r : ℝ) (hρ : IsState ρ) (hc : NoBoundaryDefects A b ρ) :
    ∃ n : ℕ, ∃ ψ : Fock (↥A × Fin 2),
      ψ ∈ electronSector (↥A × Fin 2) n ∧ ‖ψ‖ = 1 ∧
      (∀ x : ↥A, nearComplement A b x → emptyOp x ψ = 0) ∧
      (∀ x : ↥A, nearComplement A b x → doubleOp x ψ = 0) ∧
      polaronR d U ^ 2 * (expect T ψ - OneDrop.slope d U * ((A.card : ℝ) - n) -
        FixedU.rawE d U 0 * A.card) + K / r * |(A.card : ℝ) - n - r ^ d.toNat| ≤
      polaronR d U ^ 2 * (stateExpect T ρ - FixedU.rawE d U 0 * A.card) -
        m₀ d U * stateExpect (chargeOp ↥A) ρ + K / r * chargeDeviation d r A ρ := by
  obtain ⟨ι, inst, p, m, ψ, hp, hsum, hψ, he, hf, h₀, h₂⟩ := state_split_with_defects hρ
  let π : Law ι := ⟨p, hp, hsum⟩
  let E (i : ι) := expect T (ψ i)
  let q (i : ι) := (A.card : ℝ) - m i
  have hE : π.mean E = stateExpect T ρ := (he T).symm
  have hq : π.mean q = stateExpect (chargeOp ↥A) ρ := by
    rw [he]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [expect_charge_sector (hψ i).1 (hψ i).2, Fintype.card_coe]
  have hdev : π.mean (fun i => |q i - r ^ d.toNat|) = chargeDeviation d r A ρ :=
    (hf (fun n => |(A.card : ℝ) - n - r ^ d.toNat|)).symm
  obtain ⟨i, hi, hle⟩ := WeakExchange.TruncatedPair.Law.exists_le_mean π (fun i =>
    polaronR d U ^ 2 * (E i - OneDrop.slope d U * q i - FixedU.rawE d U 0 * A.card) +
      K / r * |q i - r ^ d.toNat|)
  rw [mean_cost, hE, hq, hdev] at hle
  exact ⟨m i, ψ i, (hψ i).1, (hψ i).2,
    fun x hx => h₀ x (hc.1 x hx) i hi, fun x hx => h₂ x (hc.2 x hx) i hi, hle⟩

private lemma cost_bound {E D K r δ : ℝ} (hr : 1 ≤ r) (hK : 0 < K)
    (hE : E ≤ (RoundDrop.surfaceTerm d + 4 * δ) * r ^ (d.toNat - 1))
    (hD : D ≤ δ * r ^ d.toNat) :
    E + K / r * D ≤ (RoundDrop.surfaceTerm d + (4 + K) * δ) * r ^ (d.toNat - 1) := by
  have hr₀ : 0 < r := zero_lt_one.trans_le hr
  have hp : r ^ d.toNat = r ^ (d.toNat - 1) * r := by
    rw [← pow_succ, Nat.sub_add_cancel (WeakExchange.Whitney.dim_toNat_pos d)]
  refine (add_le_add hE (mul_le_mul_of_nonneg_left hD (div_pos hK hr₀).le)).trans_eq ?_
  rw [hp, ← mul_assoc δ, ← mul_assoc (K / r), mul_right_comm (K / r), div_mul_cancel₀ _ hr₀.ne']
  ring

/-- Select a unit vector of definite electron number in the joined region,
with a defect-free unit collar and the penalized surface bound. -/
theorem select_state {d : Dim} {a : Parameters d} {s : Drop d} {U K r δ : ℝ}
    (hr : 1 ≤ r) (hK : 0 < K) (hR : 2 / a.c ≤ polaronR d U) (h : JoinedAt δ a s U r) :
    ∃ A : Finset (HubbardRegion.Lattice d), IsOmega (polaronR d U) (region a s) A ∧
      ∃ n : ℕ, ∃ ψ : Fock (↥A × Fin 2), ψ ∈ electronSector (↥A × Fin 2) n ∧ ‖ψ‖ = 1 ∧
        (∀ x : ↥A, nearComplement A 1 x → emptyOp x ψ = 0) ∧
        (∀ x : ↥A, nearComplement A 1 x → doubleOp x ψ = 0) ∧
        polaronR d U ^ 2 * (expect (finiteRegionalOp d U A) ψ -
          OneDrop.slope d U * ((A.card : ℝ) - n) - FixedU.rawE d U 0 * A.card) +
          K / r * |(A.card : ℝ) - n - r ^ d.toNat| ≤
        (RoundDrop.surfaceTerm d + (4 + K) * δ) * r ^ (d.toNat - 1) := by
  obtain ⟨A, hA, ρ, hρ, hc, hE, hD⟩ := h
  have hb : 1 ≤ a.c * polaronR d U / 2 := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2), one_mul, mul_comm]
    exact (div_le_iff₀ a.mesh_pos).mp hR
  have near (x : ↥A) (hx : nearComplement A 1 x) :
      nearComplement A (a.c * polaronR d U / 2) x := by
    obtain ⟨y, hy, hxy⟩ := hx
    exact ⟨y, hy, hxy.trans hb⟩
  obtain ⟨n, ψ, hs, hn, h₀, h₂, hle⟩ :=
    select_component (finiteRegionalOp d U A) U K r hρ hc
  exact ⟨A, hA, n, ψ, hs, hn, fun x hx => h₀ x (near x hx),
    fun x hx => h₂ x (near x hx), hle.trans (cost_bound hr hK hE hD)⟩

#print axioms select_state

end OneDrop.Shell
