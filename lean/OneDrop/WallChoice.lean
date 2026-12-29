-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.Coating
import Mathlib

@[expose] public section
noncomputable section
namespace OneDrop.Shell

open MeasureTheory Filter Topology HubbardCoexistence HubbardFerro HubbardSurface
open HubbardRegion (Space Spinor Direction Lattice pauliProject)
open RoundDrop RoundDrop.Faces
open scoped Classical ENNReal InnerProductSpace ContDiff

open OneDrop.Transfer

variable {d : Dim} {W : Poly d} {r s : ℝ} {c : Layer d}

variable {ζ B D C t : ℝ} {p : Direction} {φ ψ : Space d → ℝ} {w : Layer d} {u v : Orbitals d}

open HubbardSurface.Sec1
variable {M₀ V : ℝ}

open HubbardRegion (alpha alpha_pos alpha_le_one)
open OneDrop.Nodal (HilbertH1 total gradSq)
variable {ι : Type} [Fintype ι] {f : Space d → Bundle ι}
    {g : Fin d.toNat → Space d → Bundle ι} {n : Space d → Direction} {A : Set (Space d)}
    {U δ : ℝ}

open OneDrop.SmoothShift (dir smooth)
variable {K : Space d → ℝ} {G : Space d → Bundle ι} {θ ε t₀ m Λ J : ℝ}

variable {b b₀ c₀ H₀ : ℝ} {O : Set (Space d)} {H : Space d → Bundle ι}

variable {a : Parameters d} {I : Finset (Lattice d)}

variable {Q : ℝ}

def seamFee (d : Dim) (D t : ℝ) :=
  bandFee d D t + rhoStarConst d * (d.toNat:ℝ) * (1 / D)^2

def errorRate (d : Dim) := 1 + 2*kappaConst d + 4*aCost d

structure Allowance (W : Poly d) (B ζ D t₀ Q δ : ℝ) : Prop where
  wide : B+2 < D
  depth : 10 ≤ D
  scale : t₀ ∈ Set.Ioc (0:ℝ) 1
  large : 1 ≤ Q
  width : 48 * W.surface * D ≤ Q
  small : 0 < δ
  seam : seamFee d D t₀ * Q ≤ ζ
  smoothing : errorRate d * δ * Q ≤ ζ

lemma allowance_exists (W : Poly d) (B : ℝ) (hζ : 0 < ζ) :
    ∃ D t₀ Q δ, Allowance W B ζ D t₀ Q δ := by
  let L := 1 + 48 * W.surface
  have hL : 1 ≤ L := le_add_of_nonneg_right (mul_nonneg (by norm_num) W.surface_pos.le)
  have hL' := zero_lt_one.trans_le hL
  have hρ := rhoStarConst_pos d
  have ha : 0 < aCost d := exchangeDensity_pos d
  have hκ := kappaConst_pos d
  let X := rhoStarConst d * (1+(d.toNat:ℝ)) * L
  let Y := aCost d * 3 * L
  have hy : 0 < Y := by unfold Y; positivity
  let D := max 10 (max (B+3) (X/(ζ/2)))
  have hd : 10 ≤ D := le_max_left _ _
  have hD : 0 < D := by linarith only [hd]
  let t := min 1 (ζ/2/Y)
  have ht : 0 < t := by unfold t; positivity
  let Q := L * D
  have hQ : 1 ≤ Q := one_le_mul_of_one_le_of_one_le hL (by linarith only [hd])
  have hQ' := zero_lt_one.trans_le hQ
  have hr : 0 < errorRate d := by unfold errorRate; positivity
  refine ⟨D,t,Q,ζ / Q / errorRate d,?_,hd,⟨ht,min_le_left _ _⟩,hQ,?_,by positivity,?_,?_⟩
  · exact (by linarith : B+2 < B+3).trans_le ((le_max_left _ _).trans (le_max_right _ _))
  · exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hD.le
  · have hx : X/D ≤ ζ/2 := (div_le_iff₀ hD).mpr
      ((div_le_iff₀' (half_pos hζ)).mp ((le_max_right _ _).trans (le_max_right _ _)))
    have ht' : t*Y ≤ ζ/2 := (le_div_iff₀ hy).mp (min_le_right _ _)
    have he : seamFee d D t * Q = X/D + t*Y := by
      unfold seamFee bandFee Q X Y
      field_simp
      <;> ring
    linarith only [he,hx,ht']
  rw [mul_div_cancel₀ _ hr.ne',div_mul_cancel₀ _ hQ'.ne']

namespace Allowance
variable (h : Allowance W B ζ D t₀ Q δ)
include h

lemma slab_le (hr : 0 < r) (hsize : volume.real (slab W r D) ≤
    48*W.surface*D*r^(d.toNat-1)) :
    volume.real (slab W r D) ≤ Q*r^(d.toNat-1) :=
  hsize.trans (mul_le_mul_of_nonneg_right h.width (pow_pos hr _).le)

lemma net_le (hr : 0 < r) (hu : Rough ζ W r B p u)
    (hs : SmoothSwitch D t₀ C (level W r) φ ψ)
    (hbill : net v + aCost d * (volume.real u.occupied - ∫ x, ψ x ^ 2) ≤
      u.excess + bandFee d D t₀ * (Q*r^(d.toNat-1))) :
    net v ≤ (surfaceTerm d + 2*ζ)*r^(d.toNat-1) := by
  have hprice := mul_nonneg (exchangeDensity_pos d).le
    (sub_nonneg.mpr (switch_mass hs hu (by linarith only [h.wide])))
  have h₁ : bandFee d D t₀ * Q ≤ ζ :=
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by
      have := rhoStarConst_pos d
      positivity : 0 ≤ rhoStarConst d * (d.toNat:ℝ) * (1 / D)^2))
        (zero_le_one.trans h.large)).trans h.seam
  linarith only [hprice,hu.cost,hbill,mul_le_mul_of_nonneg_right h₁ (pow_pos hr (d.toNat-1)).le]

lemma pay (hr : 0 < r) (hu : Rough ζ W r B p u)
    (hbill : net v + aCost d * (volume.real u.occupied - ∫ x, ψ x ^ 2) ≤
      u.excess + bandFee d D t₀ * (Q*r^(d.toNat-1)))
    {z : Orbitals d} {E : ℝ}
    (hc : E ≤ net v + (1+2*kappaConst d)*δ*(Q*r^(d.toNat-1)))
    (hz : net z ≤ E - aCost d*(∫ x, ψ x ^ 2) +
      rhoStarConst d * (d.toNat : ℝ) * (1/D)^2 * (Q*r^(d.toNat-1)))
    (hvol : volume.real O ≤ volume.real u.occupied + 4*θ^2*(Q*r^(d.toNat-1)))
    (hθ : θ^2 ≤ δ) :
    net z + aCost d * volume.real O ≤ (surfaceTerm d + 3*ζ) * r^(d.toNat-1) := by
  have hy := (pow_pos hr (d.toNat-1)).le
  have hQ := zero_le_one.trans h.large
  have hseam := mul_le_mul_of_nonneg_right h.seam hy
  have hsm := mul_le_mul_of_nonneg_right h.smoothing hy
  have ha : 0 ≤ aCost d := (exchangeDensity_pos d).le
  have hm := mul_le_mul_of_nonneg_left hvol ha
  have hs := mul_le_mul_of_nonneg_right hθ (mul_nonneg ha (mul_nonneg hQ hy))
  unfold seamFee at hseam
  unfold errorRate at hsm
  linarith only [hbill,hc,hz,hu.cost,hm,hs,hseam,hsm]

end Allowance
end OneDrop.Shell
#print axioms OneDrop.Shell.allowance_exists
#print axioms OneDrop.Shell.Allowance.pay
