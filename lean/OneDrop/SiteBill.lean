-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.PriceForm
public import OneDrop.MoveBill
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

lemma common_cap (P : Profile d) (a : Parameters d) (B : ℝ) :
    ∃ C, 0 < C ∧ massCap a ≤ C ∧ B ≤ C ∧ ∀ j, stepFee a P j ≤ C ∧ chargeCap a P j ≤ C := by
  let W (i : Fin d.toNat) := max (stepFee a P i) (chargeCap a P i)
  obtain ⟨M,hM⟩ := (Set.finite_range W).bddAbove
  let C := max (massCap a) (max B M)
  have h₁ : massCap a ≤ C := le_max_left _ _
  have h₂ : max B M ≤ C := le_max_right _ _
  exact ⟨C,(massCap_pos a).trans_le h₁,h₁,(le_max_left _ _).trans h₂,fun j =>
    max_le_iff.mp ((hM (Set.mem_range_self j)).trans ((le_max_right _ _).trans h₂))⟩

/- The bound first holds bond by bond. The exact coefficient of the
orthogonal gradient only emerges after summing the profile over the axes. -/
set_option maxHeartbeats 2200000 in
theorem site_bill (P : Profile d) (a : Parameters d)
    (hP : (1-P.v)^2+P.S ≤ alpha d+ξ) (l : ℕ) (hM : 0 < M) :
    ∃ η : ℝ → ℝ, Tendsto η atTop (𝓝 0) ∧ ∀ᶠ R : ℝ in atTop, 0 ≤ η R ∧
      ∀ {ζ r : ℝ} {s : Drop d} {ι : Type} [Fintype ι] {K ψ φ : Space d → ℝ}
        {m t : ℝ} {f H : Space d → Bundle ι} {A : Finset (Lattice d)}
        {hs : SmoothAt ζ a r s} {hA : IsOmega R (region a s) A} {h : ℝ} {Φ : ElectronOp ↥A},
        SamplePlan a r s K m t f H φ ψ → 0 ≤ h → Sampled P hs hA H ψ h l M Φ →
        ∀ z : ↥A, R^d.toNat*(R^2*rightKineticAt A Φ z) ≤
          lineBill s H ψ ξ (scaledPoint R z.val) + η R := by
  obtain ⟨B,hB,htail⟩ := profile_tail P a
  obtain ⟨C,hC,hρ,hBC,hfees⟩ := common_cap P a B
  obtain ⟨e,he,he'⟩ := exists_rotationError d l M C hM hC
  refine ⟨fun R => (d.toNat:ℝ)*e R,by simpa using he.const_mul (d.toNat:ℝ),?_⟩
  filter_upwards [he',htail,eventually_ge_atTop (1:ℝ),eventually_ge_atTop (seaSamplingThreshold d)]
    with R herr ht hr hR
  obtain ⟨hn,δ,hδ,heR⟩ := herr
  have hr₀ := zero_lt_one.trans_le hr
  have hv := pow_pos hr₀ d.toNat
  refine ⟨mul_nonneg (Nat.cast_nonneg _) hn,?_⟩
  intro ζ r s ι inst K ψ φ m t f H A hs hA h Φ hrow hh hΦ z
  let X := scaledPoint R z.val
  let γ := covariance R A s H ψ h
  let U := trialRotation P hs hA
  let F := fun i => moveBill P s H ψ i X
  let G := fun i => tailBill P s H ψ i X
  have hpos i : 0 ≤ F i := (move_bound P i hrow hs X).1
  have hΓ (x : ↥A) : 0 ≤ (γ x x).re ∧ (γ x x).re ≤ C / R^d.toNat :=
    ⟨(hrow.charge hR hh A x).1,(hrow.charge hR hh A x).2.trans (div_le_div_of_nonneg_right hρ hv.le)⟩
  rw [← mul_assoc]
  refine (rightKineticAt_le_sum A Φ z (mul_pos hv (pow_pos hr₀ 2))
    (fun i => F i + G i + e R) (fun i => add_nonneg (add_nonneg (hpos i) (tailBill_nn ..)) hn)
    ?_).trans (hrow.sum_bill hs (hA.site hs z) hP _)
  intro i w hw
  have ha : (latSubGraph A).Adj z w := ⟨i,Or.inl hw⟩
  have hb := hΦ.dressed.bond hΦ.localSmall hδ (fun x => (hΓ x).2) z w ha
  have hwm := hrow.move hs hA hr hR hh P i z w hw
  have hwt := ht hs hA hrow h hh i z w hw
  exact heR (γ z z).re (γ w w).re (F i) (G i) (U.tail z w) (leadCost U γ z w)
    (stateExpect (kineticBond z w) Φ) (hΓ z).1 (hΓ z).2 (hΓ w).1 (hΓ w).2
    (hpos i) ((move_bound P i hrow hs X).2.trans (hfees i).2) (tailBill_nn ..)
    (hwm.trans (add_le_add le_rfl (div_le_div_of_nonneg_right (hfees i).1 hr₀.le)))
    (hwt.trans (add_le_add le_rfl (div_le_div_of_nonneg_right hBC hr₀.le))) hb

end OneDrop.Shell
#print axioms OneDrop.Shell.site_bill
