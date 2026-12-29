-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.SelectSector
public import OneDrop.Packing
public import OneDrop.SurfaceTolerance
public import OneDrop.Geometry
public import Mathlib

@[expose] public section
noncomputable section

namespace OneDrop
open Filter Topology MeasureTheory HubbardCoexistence HubbardFerro FixedU
open HubbardRegion (Period Torus Space periodic)
open RoundDrop (stretch power surfaceScale surfaceTerm sigma area Orbitals)
open scoped Classical InnerProductSpace ENNReal

namespace UpperSelection

/-- Select the charge before adjoining the exterior. The center of
the charge interval is the intended continuum volume times the density.
The tolerance δ controls both the mean deviation and the energy. -/
theorem choose_charge {ι : Type} [Fintype ι] {S m τ δ η p : ℝ}
    (hm : 0 < m) (ht : τ ∈ Set.Ioo (0:ℝ) (1/8)) (hs : 0 ≤ S)
    (hp : 0 < p) (hδ : 0 ≤ δ) (hη : η ∈ Set.Ioo (0:ℝ) 1) (hsmall : δ ≤ η * (2*τ))
    (w E charge : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (htot : ∑ i, w i = 1)
    (hD : ∑ i, w i * |charge i - (1-2*τ)*m| ≤ δ * ((1-2*τ)*m))
    (hlow : ∀ i, 0 < w i → -(δ * ((1-2*τ)*m)^p) ≤ E i)
    (hmean : ∑ i, w i * E i ≤ (S+4*δ) * ((1-2*τ)*m)^p) :
    ∃ i, 0 < w i ∧ charge i ∈ Set.Icc ((1-4*τ)*m) m ∧
      E i ≤ (S+5*δ)/(1-η) * m^p := by
  let v := (1-2*τ)*m
  have hv : 0 < v := mul_pos (by linarith [ht.2]) hm
  have hv' : v ≤ m := by
    unfold v
    nlinarith [ht.1]
  have hclose := hD.trans (mul_le_mul_of_nonneg_right hsmall hv.le)
  have ht' : 0 < 2 * τ * v := mul_pos (by linarith [ht.1]) hv
  rw [mul_assoc η] at hclose
  obtain ⟨i,hi,hq,he⟩ := select_sector w E (fun j => charge j - v) ht' hη
    (mul_nonneg hδ (Real.rpow_nonneg hv.le p))
    (mul_nonneg (show 0 ≤ S + 4*δ by linarith) (Real.rpow_nonneg hv.le p))
    hw htot hclose hlow hmean
  have hj := mul_le_mul_of_nonneg_left hv' (show 0 ≤ 2 * τ by linarith [ht.1])
  refine ⟨i,hi,?_,he.trans ?_⟩
  · obtain ⟨h₁,h₂⟩ := abs_le.mp hq
    dsimp only [v] at h₁ h₂ hj
    constructor <;> linarith only [h₁,h₂,hj]
  · have hh := Real.rpow_le_rpow hv.le hv' hp.le
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (by
      linarith only [mul_le_mul_of_nonneg_left hh (show 0 ≤ S + 5*δ by linarith)])
        (sub_nonneg.mpr hη.2.le)

/-- The first drop uses δ = τ² and misses at most 4τ times the
requested mass. All subsequent drops together have surface cost
bounded by the geometric tail. -/
theorem combine_cost {σ A C ζ p : ℝ} (hp : 0 < p) (hA : 0 < A)
    (hζ : 0 < ζ) (hC : 0 ≤ C) :
    ∃ τ ∈ Set.Ioo (0:ℝ) (1/8), ∀ h r X Y Z : ℝ, 0 ≤ h → 0 ≤ r →
      r ≤ 4*τ*h →
      X ≤ (σ*A+5*τ^2)/(1-τ)*h^p →
      Y ≤ C/(1-(4*τ)^p)*r^p →
      Z ≤ (C*τ+τ)*h^p →
      X + Y + Z ≤ (σ+ζ)*A*h^p := by
  obtain ⟨τ,hτ,ht⟩ := surface_tolerance (σ := σ) (C := C) hp hA hζ
  refine ⟨τ,hτ,?_⟩
  intro h r X Y Z hh hr hs hx hy hz
  have hv : (4*τ)^p < 1 :=
    Real.rpow_lt_one (by linarith [hτ.1]) (by linarith [hτ.2]) hp
  have hc := div_nonneg hC (sub_nonneg.mpr hv.le)
  have ht' := mul_le_mul_of_nonneg_right ht (Real.rpow_nonneg hh p)
  have hr' := Real.rpow_le_rpow hr hs hp.le
  rw [Real.mul_rpow (by linarith [hτ.1] : 0 ≤ 4*τ) hh] at hr'
  have hy' := hy.trans (mul_le_mul_of_nonneg_left hr' hc)
  rw [← mul_assoc, div_mul_eq_mul_div] at hy'
  linarith only [ht',hx,hy',hz]

end UpperSelection
end OneDrop

#print axioms OneDrop.select_sector
#print axioms OneDrop.fill_remaining
#print axioms OneDrop.surface_tolerance
#print axioms OneDrop.UpperSelection.choose_charge
#print axioms OneDrop.UpperSelection.combine_cost
