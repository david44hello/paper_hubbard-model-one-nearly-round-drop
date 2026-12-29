-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.RegularSup
public import OneDrop.CutBundle
public import OneDrop.TransferLocal
public import OneDrop.BundlePrice
public import OneDrop.SmoothPrices
public import OneDrop.DerivativeIntegral
public import OneDrop.ConeChoice
public import OneDrop.TestDirection
public import OneDrop.BundleAverage
public import OneDrop.GoodEnergy
public import OneDrop.SmoothRows
public import OneDrop.ProjectedMotion
public import OneDrop.MaskGradient
public import OneDrop.MaskMismatch
public import OneDrop.SmoothDual
public import OneDrop.ScaleSup
public import OneDrop.SmoothTest
public import OneDrop.RowFamily
import Mathlib

@[expose] public section
noncomputable section
namespace OneDrop.Transfer
open MeasureTheory Filter Topology HubbardCoexistence HubbardFerro
open HubbardRegion (Space Spinor Direction axis pauliProject alpha)
open OneDrop.SmoothShift (dir smooth)
open OneDrop.Nodal (normTwo gradSq total)
open scoped Classical ENNReal InnerProductSpace ContDiff

variable {d : Dim} {ι : Type} [Fintype ι] {x : Space d}
  {K φ ψ : Space d → ℝ} {f G : Space d → Bundle ι} {Ω : Set (Space d)}
  {θ ε t t₀ a B V Λ : ℝ}


open RoundDrop.Splice
open OneDrop.ScaleTransfer
variable {w : Scales d} {R D U C δ : ℝ} {p₀ : Direction}
    {P : Lines d} (g : LatticePair P) {S : Finset (SiteZ d)}

def Motion (ε C : ℝ) : Prop :=
  ∀ (d : Dim) (ι : Type) [Fintype ι] (G : Space d → Bundle ι),
      ContDiff ℝ ∞ G → HasCompactSupport G →
      ∀ b : ℝ, 0 < b → ∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ i : Fin d.toNat,
        let H := projected ε b G
        let Y := testColumn ε b a G i
        ContDiff ℝ ∞ H ∧ HasCompactSupport H ∧ ContDiff ℝ ∞ Y ∧ HasCompactSupport Y ∧
          ∀ (x : Space d) (j : Fin d.toNat),
            ‖dir H j x‖ ^ 2 ≤ C * (‖dir G j x‖ ^ 2 + b ^ 2 * ∑ k, ‖dir (dir G k) j x‖ ^ 2) ∧
            ‖Y x‖ ^ 2 ≤ ‖dir G i x‖ ^ 2 ∧
            ‖dir Y j x‖ ^ 2 ≤ C * ((∑ k, ‖dir (dir G k) j x‖ ^ 2) + ‖dir G j x‖ ^ 2 / b ^ 2)

set_option maxHeartbeats 1800000 in
theorem projected_energy {G : Space d → Bundle P.Index}
    (h : Regular (g.bundled R φ) G (nearOmega P R D S) V Λ t θ)
    (hd : Delayed R D t₀ S φ ψ) (hr : 0 < R) (hp : ‖p₀‖ = 1)
    (hε : ε ∈ Set.Ioc (0:ℝ) (1/10)) (hC : 0 < C) (hmove : Motion ε C)
    (ha : a ∈ Set.Icc 0 (alpha d)) (ha' : alpha d-a ≤ ε) (ht : w.epsilon R ≤ θ^2*t)
    (h₀ : 4*smallSetFee Λ ε θ ≤ ε^2)
    (hq : g.forwardK w R φ ≤ U*V) :
    let F := projects ε θ t G p₀
    Integrable (shellCost F) volume ∧
      (∫ x, shellCost F x) ≤ energyOf w R (g.cutCost R a φ) + energyFee d U Λ ε θ C * V := by
  intro F
  let n := spinAt ε (θ*t) G p₀
  let H := projected ε (θ*t) G
  have hn := measurable_spinAt h.smooth ε (θ*t) p₀
  have hunit := norm_spinAt hε hp (θ*t) G
  have hb := mul_pos h.ratio.1 h.radius.1
  have hα : a ∈ Set.Icc (0:ℝ) 1 := ⟨ha.1,ha.2.trans (HubbardRegion.alpha_le_one d)⟩
  have hm := hmove d P.Index G h.smooth h.compact _ hb a hα
  obtain ⟨hH,hcH,_,_,hpoint⟩ := hm (RoundDrop.firstAxis d)
  have hline : shellCost F =
      fun x => ∑ i, linePrice (alpha d) Set.univ n x (dir H i x) :=
    funext fun x => (sum_linePrice_dir_eq_rowFrame_cost H hunit x).symm
  rw [hline]
  refine ⟨integrable_sum_linePrice_dir hn hunit hH hcH,?_⟩
  have hli i := linePrice_integrable (alpha d) MeasurableSet.univ hn hunit
    (((OneDrop.BundleNodal.hilbertH1_dir hH hcH).2 i).1)
  change (∫ x, ∑ i, linePrice (alpha d) Set.univ n x (dir H i x)) ≤ _
  rw [integral_finsetSum _ fun i _ => hli i]
  have hsub : nearOmega P R D S ⊆ cells d R P.Ω := fun _ hx => hx.1
  have hA := cells_measurable hr P.Ω
  have hal := g.aligned_bundled R φ
  have hgood := integral_linePrice_projected_le h hsub hA hal hp hε ha hC hH hcH
    (fun x j => (hpoint x j).1)
  have hold := g.sum_integral_linePrice_dir_le_energyOf (G := G)
    (a := a) (ε := ε) (F := directionFee Λ ε θ C * V) w hr hd ht
    (fun i σ hσ hσ' => by
      obtain ⟨_,_,hy,hyc,hm'⟩ := hm i
      exact test_direction h hA hsub hal hε ha h₀ hC i hσ hσ' hy hyc
        (fun x => (hm' x i).2.1) (fun x => (hm' x i).2.2))
  refine hgood.trans ?_
  have hu := mul_le_mul_of_nonneg_left hq hε.1.le
  have hw := mul_le_mul_of_nonneg_right ha' (mul_nonneg (zero_le_one.trans h.cap) h.v_nn)
  unfold energyFee smallSetFee
  unfold LatticePair.forwardK LatticePair.diffSq at hu
  linarith only [hold,hu,hw]

end OneDrop.Transfer
#print axioms OneDrop.Transfer.projected_energy
