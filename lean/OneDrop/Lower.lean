-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.Headlines
public import OneDrop.Geometry
public import Mathlib

@[expose] public section
noncomputable section

namespace OneDrop
open Filter Topology MeasureTheory HubbardCoexistence HubbardFerro FixedU
open HubbardRegion (Period Torus Space periodic)
open RoundDrop (stretch power surfaceScale surfaceTerm sigma area Orbitals)
open scoped Classical InnerProductSpace ENNReal

/-- Only the expected excess and the trace part of the good event in
Proposition 5.2 enter Theorem 5.4. We allow a nested finite expectation.
The support excludes outcomes whose conditional probability vanishes. -/
def TraceDraw (d : Dim) (h : ℕ) (η X : ℝ) : Prop :=
  ∃ (ι : Type) (mean : (ι → ℝ) → ℝ) (live good : ι → Prop) (u : ι → Orbitals d),
    (∀ f g : ι → ℝ, (∀ i, live i → f i ≤ g i) → mean f ≤ mean g) ∧
    (∀ (a : ℝ) (f : ι → ℝ), mean (fun i => a * f i) = a * mean f) ∧
    mean (fun i => (u i).excess) ≤ X + η * surfaceScale d h ∧
    1 - η ≤ mean (fun i => if good i then (1:ℝ) else 0) ∧
    ∀ i, live i → (u i).IsState ∧ (good i → |(u i).trace - (h : ℝ)| ≤ η * h)

/-- Specialization of Proposition 5.2 to a ground vector, omitting
the spatial conclusions. The mean is taken on the same experiment. -/
def GroundDraws (d : Dim) : Prop :=
  ∀ η ∈ Set.Ioc (0 : ℝ) 1,
    large d admissibleSide fun U h L [NeZero L] =>
      excess d U h L ≤ (surfaceTerm d + 1) * surfaceScale d h →
        TraceDraw d h η (excess d U h L)

variable {d : Dim}

private theorem choose_loss {S e : ℝ} (hs : 0 < S) (he : 0 < e) :
    ∃ η : ℝ, 0 < η ∧ η < 1 ∧ η < S ∧
      S - e ≤ (S - η) * (1 - η) ^ 2 - η := by
  let f := fun t : ℝ => (S - t) * (1 - t)^2 - t
  have hc : Continuous f := by unfold f; fun_prop
  have ht : Tendsto f (𝓝[>] (0:ℝ)) (𝓝 (f 0)) :=
    hc.continuousWithinAt
  have h : S - e < f 0 := by simp [f,he]
  have choice : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t ∧ t < 1 ∧ t < S ∧ S - e ≤ f t := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (zero_lt_one : (0:ℝ) < 1)),
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hs),
      ht.eventually_const_lt h] with t ht0 ht1 htS hf
    exact ⟨ht0,ht1,htS,hf.le⟩
  exact choice.exists

private theorem cut_power {n p r h : ℝ} (hr : r ∈ Set.Ioo (0:ℝ) 1)
    (hh : 0 ≤ h) (hp : 0 < p) (hp1 : p < 1) (hn : r * h ≤ n) :
    r * h ^ p ≤ n ^ p := by
  have hpow : r ≤ r ^ p := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_ge hr.1 hr.2.le hp1.le
  have hmul := mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg hh p)
  rw [← Real.mul_rpow hr.1.le hh] at hmul
  exact hmul.trans (Real.rpow_le_rpow (mul_nonneg hr.1.le hh) hn hp.le)

theorem draw_floor {η X N : ℝ} {h : ℕ} (hη : η ∈ Set.Ioo (0:ℝ) 1)
    (hs : η < surfaceTerm d)
    (hn : N ≤ (1-η) * h)
    (htrace : ∀ u : Orbitals d, u.IsState → N ≤ u.trace →
      (surfaceTerm d - η) * u.trace ^ power d ≤ u.excess)
    (hpos : ∀ u : Orbitals d, u.IsState → 0 ≤ u.excess)
    (draw : TraceDraw d h η X) :
    ((surfaceTerm d - η) * (1 - η) ^ 2 - η) * surfaceScale d h ≤ X := by
  obtain ⟨ι,mean,live,good,u,mono,scale,energyBound,prob,H⟩ := draw
  let a := (surfaceTerm d - η) * ((1-η) * surfaceScale d h)
  have hg : 1 - η ∈ Set.Ioo (0:ℝ) 1 :=
    ⟨sub_pos.mpr hη.2,sub_lt_self 1 hη.1⟩
  have ha : 0 ≤ a := mul_nonneg (sub_nonneg.mpr hs.le)
    (mul_nonneg hg.1.le (Real.rpow_nonneg (Nat.cast_nonneg h) _))
  let f := fun i => if good i then (1:ℝ) else 0
  have hb : mean (fun i => a * f i) ≤ mean (fun i => (u i).excess) := by
    refine mono _ _ ?_
    intro i hi
    obtain ⟨hu,hgood⟩ := H i hi
    by_cases hgi : good i
    · have ht : (1-η) * (h : ℝ) ≤ (u i).trace := by
        linarith only [(abs_le.mp (hgood hgi)).1]
      have hpow := cut_power hg (Nat.cast_nonneg h)
        (RoundDrop.power_pos d) (RoundDrop.power_lt d) ht
      simp [f,hgi]
      exact (mul_le_mul_of_nonneg_left hpow (sub_nonneg.mpr hs.le)).trans
        (htrace _ hu (hn.trans ht))
    · simpa [f,hgi] using hpos _ hu
  rw [scale] at hb
  have bound := (mul_le_mul_of_nonneg_left prob ha).trans (hb.trans energyBound)
  unfold a at bound
  linarith only [bound]

/-- Theorem 5.4 from the trace and mean assertions. Thresholds are
enlarged before quantifying over the physical parameters. -/
theorem lower_of_draws (hs : 0 < surfaceTerm d)
    (hpos : ∀ u : Orbitals d, u.IsState → 0 ≤ u.excess)
    (trace : TraceLaw d) (draws : GroundDraws d) : LowerLaw d := by
  intro ζ hζ
  have ha : 0 < area d := pos_of_mul_pos_right hs (by
    by_contra! hn
    exact hs.not_ge (mul_nonpos_of_nonpos_of_nonneg hn.le ENNReal.toReal_nonneg))
  obtain ⟨η,hη,hη1,hηs,he⟩ := choose_loss hs (mul_pos hζ ha)
  obtain ⟨N,_,htrace⟩ := trace η hη
  obtain ⟨m,hm⟩ := exists_nat_ge (N / (1-η))
  obtain ⟨u,hu,k,hk,C,hC,H⟩ := draws η ⟨hη,hη1.le⟩
  refine ⟨u,hu,max k m,lt_max_of_lt_left hk,C,hC,?_⟩
  intro U hU h hh L inst hL hN hl
  have hscale : 0 ≤ surfaceScale d h := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have heq : (sigma d - ζ) * area d = surfaceTerm d - ζ * area d := by
    rw [surfaceTerm,sub_mul]
  rw [heq]
  by_cases hlow : excess d U h L ≤ (surfaceTerm d + 1) * surfaceScale d h
  · have ht := H U hU h ((le_max_left k m).trans hh) L hL hN hl hlow
    have hn : N ≤ (1-η) * (h : ℝ) := (div_le_iff₀' (sub_pos.mpr hη1)).mp
      (hm.trans (Nat.cast_le.mpr ((le_max_right k m).trans hh)))
    exact (mul_le_mul_of_nonneg_right he hscale).trans
      (draw_floor ⟨hη,hη1⟩ hηs hn htrace hpos ht)
  · exact (mul_le_mul_of_nonneg_right (by linarith [mul_pos hζ ha]) hscale).trans
      (le_of_not_ge hlow)

end OneDrop
