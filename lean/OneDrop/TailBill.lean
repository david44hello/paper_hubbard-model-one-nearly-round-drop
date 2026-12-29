-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.PriceData
import Mathlib

@[expose] public section
noncomputable section
namespace OneDrop.Shell

open HubbardCoexistence HubbardFerro HubbardSurface MeasureTheory Filter Topology
open HubbardRegion (Space Spinor Lattice Direction axis pauliProject alpha)
open RoundDrop.SpinFrame (baseSpinor baseSpinor_norm baseSpinor_pauliProject pauliProject_idem)
open OneDrop.Transfer
open OneDrop.SmoothShift (dir smooth)
open scoped InnerProductSpace Classical ContDiff ENNReal

variable {d : Dim} {a : Parameters d} {ζ r R : ℝ} {s : Drop d}
    {x y : Space d} {A : Finset (Lattice d)} {ι : Type} [Fintype ι]
    {H f : Space d → Bundle ι} {K ψ φ : Space d → ℝ} {m t : ℝ}

open HubbardSurface.Sec1 (rhoStarConst_pos)
open HubbardRegion.Trial (Rotation)
open scoped ComplexOrder ComplexConjugate

variable {h : ℝ} {γ : Matrix ↥A ↥A ℂ}

open HubbardRegion.Trial (Profile)
variable {P : Profile d} {M : ℝ} {l : ℕ} {Φ : ElectronOp ↥A}

variable {C J η ξ : ℝ} {L : Space d → ℝ}

open HubbardRegion.Pieces.Turn (turnDiff)
open RoundDrop (aCost Wave)
open RoundDrop.Splice (response)
variable {hs : SmoothAt ζ a r s} {hA : IsOmega R (region a s) A}

variable {i : Fin d.toNat} {z w : ↥A}

def massCap (a : Parameters d) := a.C^2 + rhoStarConst d

def linesCap (a : Parameters d) := a.C * (1+a.C)

lemma massCap_pos (a : Parameters d) : 0 < massCap a :=
  add_pos_of_nonneg_of_pos (sq_nonneg _) (rhoStarConst_pos d)

lemma linesCap_pos (a : Parameters d) : 0 < linesCap a :=
  mul_pos a.bound_pos (add_pos one_pos a.bound_pos)

lemma linesCap_ge (a : Parameters d) : a.C ≤ linesCap a :=
  le_mul_of_one_le_right a.bound_pos.le (le_add_of_nonneg_right a.bound_pos.le)

variable (hrow : SamplePlan a r s K m t f H φ ψ)

include hrow in
lemma SamplePlan.charge (hR : seaSamplingThreshold d ≤ R) (hh : 0 ≤ h) (A : Finset (Lattice d))
    (z : ↥A) :
    0 ≤ (covariance R A s H ψ h z z).re ∧
    (covariance R A s H ψ h z z).re ≤ massCap a / R^d.toNat := by
  have hpos := pow_pos ((seaSamplingThreshold_pos d).trans_le hR) d.toNat
  rw [hrow.diagonal hR,div_eq_inv_mul]
  obtain ⟨h₁,h₂,h₃,_⟩ := reducedRho_bounds hrow hh (scaledPoint R z.val)
  exact ⟨mul_nonneg (inv_pos.mpr hpos).le h₁,
    mul_le_mul_of_nonneg_left (h₂.trans h₃) (inv_pos.mpr hpos).le⟩

lemma SamplePlan.profile_shift (hs : SmoothAt ζ a r s)
    (hR : 0 < R) (z : ↥A)
    (hframe : ∀ u ∈ P.frame, ‖latticePoint u‖/R < a.c)
    (hz : scaledPoint R z.val ∈ coated H ψ)
    (hrow : SamplePlan a r s K m t f H φ ψ) :
    ∀ u ∈ P.frame, ∀ c,
      |‖∑ j, turnDiff P.q u c j • slopeSpin s j (scaledPoint R (z.val+u))‖ -
        ‖∑ j, turnDiff P.q u c j • siteSlope s R A j z‖| ≤
          linesCap a * ‖latticePoint u‖ * (∑ j, |turnDiff P.q u c j|) / R := by
  have hb := hrow.buffer hs hz
  have hnear (u) (hu : u ∈ P.frame) :
      dist (scaledPoint R (z.val+u)) (scaledPoint R z.val) < a.c :=
    (scaled_dist hR _ _).trans_lt (hframe u hu)
  have hx := hb (Metric.mem_ball_self a.mesh_pos)
  refine profileTurn_shift_le (C := a.C) (C' := a.C) P z (siteSlope s R A)
    (fun j y => slopeSpin s j (scaledPoint R y)) (fun y => rowSpin s (scaledPoint R y))
    (fun j y => diffP s j (scaledPoint R y)) (fun y => s.P (scaledPoint R y))
    (fun _ => rfl) (fun _ _ _ => rfl)
    (fun u hu => hs.rowSpin_norm (hb (hnear u hu)))
    (fun u hu v => (hs.fixed (hb (hnear u hu)) v).symm)
    (fun j => hs.diffP_norm hx j) ?_ ?_
  · intro u hu j
    refine ((hs.near hb (hnear u hu)).2 j).trans_eq ?_
    rw [scaled_dist hR,mul_div_assoc]
  intro u hu
  refine (hs.near hb (hnear u hu)).1.trans_eq ?_
  rw [scaled_dist hR,mul_div_assoc]

set_option maxHeartbeats 1100000 in
theorem profile_tail (P : Profile d) (a : Parameters d) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ R : ℝ in atTop,
    ∀ {ζ r : ℝ} {s : Drop d} {ι : Type} [Fintype ι] {K ψ φ : Space d → ℝ} {m t : ℝ}
      {f H : Space d → Bundle ι} {A : Finset (Lattice d)} (hs : SmoothAt ζ a r s)
      (hA : IsOmega R (region a s) A), SamplePlan a r s K m t f H φ ψ →
      ∀ h : ℝ, 0 ≤ h → ∀ (i : Fin d.toNat) (z w : ↥A), w.val = z.val + Pi.single i 1 →
      R^d.toNat*R^2*((covariance R A s H ψ h z z).re*(trialRotation P hs hA).tail z w) ≤
        tailBill P s H ψ i (scaledPoint R z.val) + B/R := by
  obtain ⟨B,hB,h⟩ := profileRotation_tail_shift_le P _ (linesCap_pos a)
  refine ⟨massCap a*B,mul_pos (massCap_pos a) hB,?_⟩
  filter_upwards [frame_inside P a,eventually_ge_atTop (1:ℝ),
    eventually_ge_atTop (seaSamplingThreshold d)] with R hf hr hR
  intro ζ r s ι inst K ψ φ m t f H A hs hA hrow ε hε i z w he
  have hr₀ := zero_lt_one.trans_le hr
  let X := scaledPoint R z.val
  let ρ := reducedRho H ψ ε X
  let Q := ∑ u ∈ P.frame, ‖∑ j, turnDiff P.q u i j • siteSlope s R A j z‖^2
  have hQ : 0 ≤ Q := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hmass := massCap_pos a
  by_cases hx : X ∈ coated H ψ
  · have ht : R^2*(trialRotation P hs hA).tail z w ≤ Q + B/R :=
      h A R hr _ _ (hrow.unit R A) (fun j y => hs.slope_tangent (hA.site hs y) j)
        (fun j y => slopeSpin s j (scaledPoint R y)) (fun _ _ => rfl) z
        (fun j => (hs.slope_bound (hA.site hs z) j).trans (linesCap_ge a))
        (hrow.profile_shift hs hr₀ z hf hx) i w he
    obtain ⟨hρ,hρ',hρ'',_⟩ := reducedRho_bounds hrow hε X
    rw [hrow.diagonal hR]
    calc
      _ = ρ * (R^2*(trialRotation P hs hA).tail z w) := by
        unfold ρ X
        field_simp
      _ ≤ ρ * (Q+B/R) := mul_le_mul_of_nonneg_left ht hρ
      _ ≤ _ := by
        rw [mul_add,tailBill,mul_div_assoc (massCap a)]
        exact add_le_add (mul_le_mul_of_nonneg_right hρ' hQ)
          (mul_le_mul_of_nonneg_right (hρ'.trans hρ'') (div_pos hB hr₀).le)
  have h₁ : H X = 0 := by_contra (fun h => hx (Or.inl h))
  have h₂ : ψ X = 0 := by_contra (fun h => hx (Or.inr h))
  have hz : (covariance R A s H ψ ε z z).re = 0 := by
    rw [hrow.diagonal hR]
    simp [reducedRho,← show X = scaledPoint R z.val from rfl,h₁,h₂]
  rw [hz,zero_mul,mul_zero]
  exact add_nonneg (tailBill_nn ..) (by positivity)

end OneDrop.Shell
#print axioms OneDrop.Shell.profile_tail
