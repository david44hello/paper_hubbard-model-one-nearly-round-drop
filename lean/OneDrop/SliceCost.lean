-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.DelayCut
public import OneDrop.DeepIdentity
public import OneDrop.FieldShift
public import OneDrop.OldEnergy
public import OneDrop.FieldBond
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

abbrev Bonds (d : Dim) := ℝ → Space d → Space d → ℝ

def energyOf (w : Scales d) (R : ℝ) (c : Bonds d) :=
  ∑ i : Fin d.toNat, ∫ σ : ℝ, (∫ x : Space d,
    (c σ x (x + σ • axis i) + c σ x (x - σ • axis i))/2) ∂w.ν R

def SliceInt (w : Scales d) (R : ℝ) (c : Bonds d) :=
  ∀ (i : Fin d.toNat) k, k ∈ Finset.Ico (w.s R) (2^w.n*w.s R) →
    let σ := (k:ℝ)/R
    Integrable (fun x => c σ x (x + σ • axis i)) ∧
    Integrable (fun x => c σ x (x - σ • axis i))

namespace SliceInt
variable {c c' : Bonds d} {m : Space d → ℝ}

theorem value (hc : SliceInt w R c) :
    Integrable (averageSteps w R c) ∧ (∫ x, averageSteps w R c x) = energyOf w R c :=
  integral_steps_eq w R c fun i k hk => ((hc i k hk).1.add (hc i k hk).2).div_const 2

theorem swap_step (hc : SliceInt w R c)
    (i : Fin d.toNat) (k : ℕ) (hk : k ∈ Finset.Ico (w.s R) (2^w.n*w.s R)) :
    let σ := (k:ℝ)/R
    let v := σ • axis (d := d) i
    Integrable (fun x => (c σ x (x+v) + c σ (x+v) x)/2) ∧
    (∫ x, (c σ x (x+v) + c σ x (x-v))/2) =
      ∫ x, (c σ x (x+v) + c σ (x+v) x)/2 := by
  intro σ v
  obtain ⟨hp,hm⟩ := hc i k hk
  let f (x : Space d) := c σ x (x-v)
  have hm' : (fun x => c σ (x+v) x) = fun x => f (x+v) := by simp [f]
  simp_rw [show ∀ x, c σ (x+v) x = f (x+v) from fun x => congrFun hm' x]
  have ha : Integrable (fun x => f (x+v)) volume := (measurePreserving_add_right volume v).integrable_comp_of_integrable
    (show Integrable f volume from hm)
  refine ⟨(hp.add ha).div_const 2,?_⟩
  simp only [integral_div]
  rw [integral_add hp hm,integral_add hp ha,integral_add_right_eq_self f]

theorem compare (hc : SliceInt w R c) (hc' : SliceInt w R c') (hr : 0 < R)
    (hm : Integrable m volume)
    (h : ∀ (i : Fin d.toNat) k, k ∈ Finset.Ico (w.s R) (2^w.n*w.s R) →
      let σ := (k:ℝ)/R
      ∀ x, let y := x + σ • axis i; c σ x y + c σ y x ≤ c' σ x y + c' σ y x + 2*m x) :
    energyOf w R c ≤ energyOf w R c' + d.toNat * ∫ x, m x := by
  have hsum : d.toNat * (∫ x, m x) = ∑ _i : Fin d.toNat, (∫ x, m x) := by simp
  rw [energyOf,energyOf,hsum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← SeaCost.ν_const w hr (∫ x, m x),← integral_add (Windows.integrable_ν _ _ _)
    (Windows.integrable_ν _ _ _)]
  refine integral_mono_ae (Windows.integrable_ν ..) (Windows.integrable_ν ..) ?_
  filter_upwards [show ∀ᵐ σ ∂w.ν R, σ ∈ (w.ν R).support from Measure.support_mem_ae] with σ hσ
  rw [Windows.ν_support w hr] at hσ
  obtain ⟨k,hk,rfl⟩ := hσ
  obtain ⟨hi,he⟩ := hc.swap_step i k hk
  obtain ⟨hi',he'⟩ := hc'.swap_step i k hk
  dsimp only at he he' hi hi' ⊢
  rw [he,he',← integral_add hi' hm]
  exact integral_mono hi (hi'.add hm) (fun x => by
    have hx := h i k hk x
    dsimp only at hx ⊢
    linarith only [hx])

end SliceInt

namespace LatticePair
def held (g : LatticePair P) (R a : ℝ) (φ : Space d → ℝ) : Bonds d :=
  fun σ x y => φ x ^ 2 * g.differenceCost R (fun z _ => P.endpoint a z) σ x y

theorem held_int (g : LatticePair P) (w : Scales d) (hr : 0 < R)
    (hd : Delayed R D t S φ ψ) (a : ℝ) :
    SliceInt w R (g.held R a φ) := by
  have hφ : Measurable (fun x => φ x ^ 2) := hd.phi_measurable.pow_const 2
  have hle : ∀ᵐ x ∂volume, ‖φ x ^ 2‖ ≤ 1 := Eventually.of_forall fun x => by
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_one₀ (hd.phi_range x).1 (hd.phi_range x).2
  intro i k _ σ
  unfold held
  refine ⟨(cost_integrable g _ hr σ (aligned_axis hr i k)).bdd_mul hφ.aestronglyMeasurable hle,?_⟩
  simp only [sub_eq_add_neg]
  exact (cost_integrable g _ hr σ (aligned_axis hr i k).neg).bdd_mul hφ.aestronglyMeasurable hle

theorem held_integral (g : LatticePair P) (w : Scales d) (hr : 0 < R)
    (hd : Delayed R D t S φ ψ) (a : ℝ) :
    Integrable (fun x => φ x^2 * g.localK w R a x) volume ∧
    (∫ x, φ x^2 * g.localK w R a x) = energyOf w R (g.held R a φ) := by
  have h := (g.held_int w hr hd a).value
  have he : averageSteps w R (g.held R a φ) = fun x => φ x^2 * g.localK w R a x := by
    funext x
    simp only [averageSteps,localK,held,← mul_add,mul_div_assoc,integral_const_mul,Finset.mul_sum]
  rwa [he] at h

end LatticePair
end OneDrop.Transfer
#print axioms OneDrop.Transfer.SliceInt.compare
#print axioms OneDrop.Transfer.LatticePair.held_integral
