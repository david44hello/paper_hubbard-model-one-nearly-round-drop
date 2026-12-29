-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.DelayCut
public import OneDrop.DeepIdentity
public import OneDrop.FieldShift
public import OneDrop.FieldContract
import Mathlib

@[expose] public section
noncomputable section
namespace OneDrop.Transfer

open MeasureTheory Filter Topology HubbardCoexistence HubbardFerro
open HubbardRegion (Space Spinor Direction axis)
open OneDrop.ScaleTransfer
open RoundDrop (aCost)
open SeaCost (cost_integrable aligned_axis)
open scoped Classical ENNReal

variable {d : Dim} {P : Lines d} {g : LatticePair P} {w : Scales d}
  {R D t a : ℝ} {S : Finset (SiteZ d)} {p : Direction} {φ ψ : Space d → ℝ}

/-- A centered bond sum, before the spatial integral. -/
def averageSteps (w : Scales d) (R : ℝ)
    (c : ℝ → Space d → Space d → ℝ) (x : Space d) :=
  ∑ i : Fin d.toNat, ∫ σ : ℝ, (c σ x (x + σ • axis i) + c σ x (x - σ • axis i))/2 ∂w.ν R

/-- The old kinetic energy density, with both endpoints counted. -/
def LatticePair.localK (g : LatticePair P) (w : Scales d) (R a : ℝ) :=
  averageSteps w R (g.differenceCost R (fun z _ => P.endpoint a z))

def LatticePair.net (g : LatticePair P) (w : Scales d) (R a : ℝ) (x : Space d) :=
  g.localK w R a x - w.kappa R * g.rho R x

def LatticePair.weighted (g : LatticePair P) (w : Scales d) (R a : ℝ)
    (φ : Space d → ℝ) (x : Space d) :=
  φ x ^ 2 * g.net w R a x

theorem integrate_step (w : Scales d) (R : ℝ) (q : ℝ → Space d → ℝ)
    (h : ∀ k ∈ Finset.Ico (w.s R) (2^w.n*w.s R), Integrable (q ((k:ℝ)/R))) :
    Integrable (fun x => ∫ σ, q σ x ∂w.ν R) ∧
    (∫ x, ∫ σ, q σ x ∂w.ν R) = ∫ σ, (∫ x, q σ x) ∂w.ν R := by
  simp_rw [integral_ν_eq_blockAverage w R (fun σ => q σ _)]
  constructor
  · unfold HubbardRegion.blockAverage
    refine (integrable_finsetSum _ fun i hi => (integrable_finsetSum _ fun k hk => ?_).div_const _).div_const _
    obtain ⟨hl,hu⟩ := Finset.mem_Ico.mp hk
    apply h
    refine Finset.mem_Ico.mpr ⟨(Nat.le_mul_of_pos_left _ (by positivity)).trans hl,?_⟩
    rw [← mul_assoc,← pow_succ'] at hu
    exact hu.trans_le (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide)
      (Finset.mem_range.mp hi)))
  · exact (integral_ν_integral_eq_integral_blockAverage w R volume q h).symm

theorem integral_steps_eq (w : Scales d) (R : ℝ)
    (c : ℝ → Space d → Space d → ℝ)
    (h : ∀ (i : Fin d.toNat) k, k ∈ Finset.Ico (w.s R) (2^w.n*w.s R) →
      let σ := (k:ℝ)/R
      Integrable (fun x : Space d => (c σ x (x + σ • axis i) + c σ x (x - σ • axis i))/2)) :
    Integrable (averageSteps w R c) ∧
    (∫ x, averageSteps w R c x) =
      ∑ i : Fin d.toNat, ∫ σ : ℝ, (∫ x : Space d,
        (c σ x (x + σ • axis i) + c σ x (x - σ • axis i))/2) ∂w.ν R := by
  let q (i : Fin d.toNat) (σ : ℝ) (x : Space d) :=
    (c σ x (x + σ • axis i) + c σ x (x - σ • axis i))/2
  have hi i := integrate_step w R (q i) (h i)
  exact ⟨integrable_finsetSum _ fun i _ => (hi i).1,
    (integral_finsetSum _ fun i _ => (hi i).1).trans
      (Finset.sum_congr rfl fun i _ => (hi i).2)⟩

namespace LatticePair

theorem localK_integral (g : LatticePair P) (w : Scales d) (hr : 0 < R) (a : ℝ) :
    Integrable (g.localK w R a) ∧
    (∫ x, g.localK w R a x) =
      g.transferEnergy w R a + w.kappa R * g.trace - aCost d * (P.Ω.card : ℝ) / R ^ d.toNat := by
  let A := fun z (_ : SiteZ d) => P.endpoint a z
  have hi := integral_steps_eq w R (g.differenceCost R A) (fun i k _ => by
    simp only [sub_eq_add_neg]
    exact ((cost_integrable g A hr _ (aligned_axis hr i k)).add
      (cost_integrable g A hr _ (aligned_axis hr i k).neg)).div_const _)
  refine ⟨hi.1,hi.2.trans ?_⟩
  unfold transferEnergy form A
  ring

theorem net_integral (g : LatticePair P) (w : Scales d) (hr : 0 < R) (a : ℝ) :
    Integrable (g.net w R a) ∧ (∫ x, g.net w R a x) =
      g.transferEnergy w R a - aCost d * volume.real (cells d R P.Ω) := by
  obtain ⟨h₁,h₂⟩ := g.localK_integral w hr a
  obtain ⟨h₃,h₄⟩ := SeaCost.rho_integral g hr
  refine ⟨h₁.sub (h₃.const_mul _),?_⟩
  unfold net
  rw [integral_sub h₁ (h₃.const_mul _),integral_const_mul,h₂,h₄,Measure.real,cells_volume hr,
    ENNReal.toReal_ofReal (by positivity)]
  ring

theorem weighted_eq (h : g.seaOn w R S p) (hr : 0 < R) (hD : 10 ≤ D)
    (hs : w.epsilon R ≤ 1) (hd : Delayed R D t S φ ψ) (a : ℝ) (x : Space d) :
    g.weighted w R a φ x = g.net w R a x + aCost d * (1 - φ x^2) := by
  by_cases hφ : φ x = 1
  · simp [weighted,hφ]
  have hx : D+1 < depth R S x := lt_of_not_ge (fun ht => hφ (hd.phi_one x ht))
  have hi : 1 < Metric.infDist x (cells d R S)ᶜ := by unfold depth at hx; linarith only [hx,hD]
  have hm : x ∈ cells d R S := by
    by_contra hn
    rw [Metric.infDist_zero_of_mem (show x ∈ (cells d R S)ᶜ from hn)] at hi
    linarith
  have he : g.net w R a x = - aCost d := by
    rw [net,localK,averageSteps,deep_sea_balance h hr hs hi,Windows.rho_on_cells h hm]
    ring
  rw [weighted,he]
  ring

end LatticePair
end OneDrop.Transfer
#print axioms OneDrop.Transfer.LatticePair.localK_integral
#print axioms OneDrop.Transfer.LatticePair.weighted_eq
