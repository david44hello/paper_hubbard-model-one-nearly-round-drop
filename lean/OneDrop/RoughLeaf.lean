-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.Pairs
public import Mathlib

@[expose] public section
noncomputable section
namespace OneDrop.Pairs.Prices

open Filter Topology MeasureTheory HubbardCoexistence HubbardFerro FixedU
open RoundDrop (surfaceTerm surfaceScale stretch power)
open OneDrop.Transfer
open WeakExchange (Law)
open scoped Classical ENNReal

theorem deficit_event {ι : Type} [Fintype ι] (π : Law ι) (m y price : ι → ℝ)
    {η ν b h γ J : ℝ} (hη : η ∈ Set.Ioc (0:ℝ) 1) (hb : 4*b ≤ η)
    (hn : ν ∈ Set.Icc (0:ℝ) (η/8)) (hh : 0 < h) (hg : 0 < γ)
    (hm : ∀ i, (1-2*b)*m i ≤ h)
    (hp : ∀ i, 0 ≤ y i + price i)
    (hd : ∀ i, γ*(h-(1+ν)*m i) ≤ y i + price i)
    (hY : π.mean y + π.mean price ≤ J)
    (hJ : J ≤ γ*(η/4*h)*η) :
    1-η ≤ π.mean (fun i => if |m i-h| ≤ η*h then 1 else 0) := by
  have hη0 : 0 < η := hη.1
  have hη1 : η ≤ 1 := hη.2
  have hν0 : 0 ≤ ν := hn.1
  have hν1 : ν ≤ η / 8 := hn.2
  let t : ℝ := γ * (η / 4 * h)
  let ind : ι → ℝ := fun i => if |m i - h| ≤ η * h then 1 else 0
  have ht : 0 < t := mul_pos hg (mul_pos (by linarith) hh)
  have h12b : 0 < 1 - 2 * b := by linarith
  have hprod : 1 ≤ (1 - 2 * b) * (1 + η) := by
    have h1 : 0 ≤ (η - 4 * b) * (1 + η) := mul_nonneg (by linarith) (by linarith)
    have h2 : 0 ≤ η * (1 - η) := mul_nonneg (by linarith) (by linarith)
    have h3 : (1 - 2 * b) * (1 + η) - 1 =
        (1 / 2) * ((η - 4 * b) * (1 + η)) + (1 / 2) * (η * (1 - η)) := by ring
    linarith
  have hm_upper : ∀ i, m i ≤ (1 + η) * h := fun i => by
    have h1 : 1 * h ≤ (1 - 2 * b) * (1 + η) * h :=
      mul_le_mul_of_nonneg_right hprod hh.le
    rw [one_mul, mul_assoc] at h1
    exact le_of_mul_le_mul_left ((hm i).trans h1) h12b
  have hcoef : η / 4 ≤ 1 - (1 + ν) * (1 - η) := by
    have h1 : 0 ≤ (η / 8 - ν) * (1 - η) := mul_nonneg (by linarith) (by linarith)
    have h2 : 0 ≤ η * η := mul_nonneg hη0.le hη0.le
    have h3 : 1 - (1 + ν) * (1 - η) - η / 4 =
        (5 / 8) * η + (η / 8 - ν) * (1 - η) + (1 / 8) * (η * η) := by ring
    linarith
  have hpt : ∀ i, t ≤ t * ind i + (y i + price i) := by
    intro i
    by_cases hgood : |m i - h| ≤ η * h
    · dsimp only [ind]
      rw [ite_eq_left hgood, mul_one]
      linarith [hp i]
    · dsimp only [ind]
      rw [ite_eq_right hgood, mul_zero, zero_add]
      have hml : m i ≤ (1 - η) * h := by
        by_contra hlt
        have hlt' : (1 - η) * h < m i := lt_of_not_ge hlt
        have h1 : -(η * h) ≤ m i - h := by
          linarith [show (1 - η) * h = h - η * h by ring]
        have h2 : m i - h ≤ η * h := by
          linarith [hm_upper i, show (1 + η) * h = h + η * h by ring]
        exact hgood (abs_le.mpr ⟨h1, h2⟩)
      have hmul : (1 + ν) * m i ≤ (1 + ν) * ((1 - η) * h) :=
        mul_le_mul_of_nonneg_left hml (by linarith)
      have hcoef_h : η / 4 * h ≤ (1 - (1 + ν) * (1 - η)) * h :=
        mul_le_mul_of_nonneg_right hcoef hh.le
      have hgap : η / 4 * h ≤ h - (1 + ν) * m i := by
        have hrew : (1 - (1 + ν) * (1 - η)) * h = h - (1 + ν) * ((1 - η) * h) := by ring
        linarith
      have ht_le : t ≤ γ * (h - (1 + ν) * m i) :=
        mul_le_mul_of_nonneg_left hgap hg.le
      exact ht_le.trans (hd i)
  have hmean : π.mean (fun _ => t) ≤ π.mean (fun i => t * ind i + (y i + price i)) := by
    apply π.mean_le
    intro i
    try intro _
    exact hpt i
  have hconst : π.mean (fun _ => t) = t := by
    apply π.mean_const
  have hadd1 : π.mean (fun i => t * ind i + (y i + price i)) =
      π.mean (fun i => t * ind i) + π.mean (fun i => y i + price i) := by
    apply π.mean_add
  have hscale : π.mean (fun i => t * ind i) = t * π.mean ind := by
    apply π.mean_scale
  have hadd2 : π.mean (fun i => y i + price i) = π.mean y + π.mean price := by
    apply π.mean_add
  have hJ' : J ≤ t * η := hJ
  have hcomb : t * (1 - η) ≤ t * π.mean ind := by
    have hmul_sub : t * (1 - η) = t - t * η := by ring
    linarith
  exact le_of_mul_le_mul_left hcomb ht

end OneDrop.Pairs.Prices
