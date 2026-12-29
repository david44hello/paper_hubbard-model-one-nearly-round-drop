-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.GridSum
public import OneDrop.MatchSites
public import OneDrop.ShellOperator
import Mathlib

@[expose] public section
noncomputable section

namespace OneDrop.Shell

open HubbardCoexistence HubbardFerro
open HubbardRegion (Space Lattice)
open ExactHubbard (Ensemble regionVol)
open FromZero (Potential)
open FromZero.Patch (box background localRate)
open scoped Classical

/-- Split the chemical term at κ. Only the discrepancy μ - κ needs
an absolute value, since the density loss is charged at positive κ. -/
private lemma site_cost_le {v k w μ κ σ ρ δ q cap b e ε η : ℝ}
    (hv : 0 < v) (hκ : 0 ≤ κ) (hq : 0 ≤ q)
    (hk : v * k ≤ w + η) (hσ : 0 ≤ σ) (hm : σ ≤ cap) (hd : ρ - σ ≤ δ) :
    k - μ * (v⁻¹ * σ) + (b + ε) / v + q * (v⁻¹ * σ) ≤
      (w - κ * ρ + e) / v + (η + κ * δ + (|μ - κ| + q) * cap + |b - e| + ε) / v := by
  have hμ : κ - μ ≤ |μ - κ| := by
    rw [abs_sub_comm]
    exact le_abs_self _
  have hcost : (κ - μ + q) * σ ≤ (|μ - κ| + q) * cap :=
    mul_le_mul (add_le_add hμ le_rfl) hm hσ (add_nonneg (abs_nonneg _) hq)
  rw [← add_div]
  calc
    _ = (v * k - μ * σ + (b + ε) + q * σ) / v := by field_simp
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ hv.le
      linarith only [hk, hcost, mul_le_mul_of_nonneg_left hd hκ, le_abs_self (b - e)]

variable {d : Dim} {L : ℕ} [NeZero L] {Z : Potential d L} {r₁ : ℕ}
    {U C ε R η δ cap : ℝ} {A : Finset (Lattice d)}
    {Φ : ElectronOp ↥A} {g : Ensemble d L} {W ρ σ : Space d → ℝ}

/-- Compare any subset of the padded lattice with a sum over its original
sites. Here σ is the scaled vacancy density and ρ is its target. -/
theorem projected_shell_bill (hRU : R = polaronR d U) (hR : 1 ≤ R)
    (hsize : 2 * padding A + Cut.s₀ d < L)
    (hz : Z.good U C ε r₁) (hu : 0 < U) (hc : 0 < C) (he : 0 ≤ ε)
    (hstate : IsState Φ) (hp : LinearMap.range Φ ≤ projectedSpace ↥A)
    (hg : ∀ i, g.v i ∈ projectedSpace (FixedU.V d L))
    (havg : ∀ T : FixedU.Op d L,
      g.avg T = stateExpect (pullOp (spinMap (wrapSite A L)) T) Φ)
    (hv : ∀ x : ↥A, stateExpect (emptyOp x) Φ =
      (R ^ d.toNat)⁻¹ * σ (scaledPoint R x.val))
    (hρ : ∀ z, 0 ≤ σ z ∧ σ z ≤ cap ∧ ρ z - σ z ≤ δ)
    (hk : ∀ x : ↥A, R ^ d.toNat * (R ^ 2 * rightKineticAt A Φ x) ≤
      W (scaledPoint R x.val) + η)
    (B : Finset ↥A) (μ : ℝ) :
    let err := η + kappaConst d * δ +
      (|μ - kappaConst d| + localRate d C / R ^ d.toNat) * cap +
      |background d U - exchangeDensity d.toNat| + ε
    box Z U μ g (B.image (wrapSite A L)) ≤
      (∑ x ∈ B, (W (scaledPoint R x.val) - kappaConst d * ρ (scaledPoint R x.val) +
        exchangeDensity d.toNat)) / R ^ d.toNat + err * (B.card / R ^ d.toNat) := by
  intro err
  have hj := wrapSite_injective hsize
  have hb := projected_box_le hz hu hc he hj hstate hp hg havg μ B
  rw [regionVol, Finset.card_image_of_injective _ hj, ← hRU] at hb
  simp only [wrapSite_adj_iff hsize] at hb
  have hkin := mul_le_mul_of_nonneg_left (kineticIn_le_right hstate hp B) (sq_nonneg R)
  refine hb.trans ((add_le_add (add_le_add (sub_le_sub hkin le_rfl) le_rfl) le_rfl).trans ?_)
  have hvol := pow_pos (zero_lt_one.trans_le hR) d.toNat
  have hq : 0 ≤ localRate d C / R ^ d.toNat :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg _) hc.le) hvol.le
  have hconst (c : ℝ) : c * (B.card / R ^ d.toNat) = ∑ _x ∈ B, c / R ^ d.toNat := by
    rw [Finset.sum_const, nsmul_eq_mul, ← mul_div_assoc, ← mul_div_assoc, mul_comm c]
  simp only [hconst, Finset.mul_sum, Finset.sum_div, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [hv x]
  obtain ⟨hσ, hm, hd⟩ := hρ (scaledPoint R x.val)
  exact site_cost_le hvol (HubbardSurface.Sec1.kappaConst_pos d).le hq (hk x) hσ hm hd

#print axioms projected_shell_bill

end OneDrop.Shell
