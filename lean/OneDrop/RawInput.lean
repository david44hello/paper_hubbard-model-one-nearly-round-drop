-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.RegularSup
public import OneDrop.CutBundle
public import OneDrop.TransferLocal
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


open OneDrop.ScaleTransfer
variable {w : Scales d} {R D U : ℝ}
    {P : Lines d} {S : Finset (SiteZ d)} (g : LatticePair P)

def magnify (d : Dim) (U : ℝ) := U + shiftRatio d * U

lemma magnify_pos (d : Dim) (hu : 0 < U) : 0 < magnify d U :=
  add_pos_of_pos_of_nonneg hu (mul_nonneg (sq_nonneg _) hu.le)

theorem input_law (w : Scales d) (hr : 0 < R) (hD : 10 ≤ D)
    (hd : Delayed R D t₀ S φ ψ) (hu : 0 < U) (hV : 0 ≤ V)
    (hvol : volume.real (nearOmega P R D S) ≤ V)
    (hm : (∫ x, g.keptDensity R φ x) ≤ U*V) (hq : g.forwardK w R φ ≤ U*V) :
    RawField (g.bundled R φ) (nearOmega P R D S) V (magnify d U) (w.epsilon R) := by
  have he : 0 < w.epsilon R := by
    have hs : 0 < w.s R := w.first R hr
    unfold Scales.epsilon
    positivity
  refine ⟨hV,he,near_meas P hr D S,near_finite P hr D S,hvol,
    fun _ hx => g.bundled_off hD hd hx,g.bundled_measurable hr hd,g.bundled_mem hr hd,
    g.bundled_compact hr φ,?_,?_,?_⟩
  · simp_rw [g.bundled_rho hr]
    exact hm.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right
      (mul_nonneg (sq_nonneg _) hu.le)) hV)
  · intro y
    refine (g.bundled_shift w hr hd y).trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
    exact (mul_le_mul_of_nonneg_left hq (sq_nonneg _)).trans (by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hu.le) hV)
  intro v hv
  refine (g.cutField_bessel hr hD hd v hv).trans ?_
  exact setIntegral_le_integral (hv.integrable_norm_pow (p := 2) (by decide))
    (Eventually.of_forall fun _ => sq_nonneg _)

theorem reserve_of_input (hk : SmoothKernel K) (hr : 0 < R)
    (hd : Delayed R D t₀ S φ ψ) (ht : t ∈ Set.Ioc (0:ℝ) t₀)
    (v : Space d → Spinor) (hv : MemLp v 2 volume) :
    ∑ i, ‖∫ x, ⟪smooth K t (g.bundled R φ) x i,v x⟫_ℂ‖ ^ 2 ≤
      ∫ x, (1 - ψ x^2) * ‖v x‖^2 := by
  have hc := SmoothShift.compact hk.supp
  have he (x : Space d) (i : P.Index) :
      smooth K t (g.bundled R φ) x i = smoothColumns (g.field R) φ K t i x :=
    col_smooth (g.bundled_mem hr hd) hk.smooth.continuous hc ht.1 i x
  simp_rw [he]
  exact smoothColumns_bessel (g.field_measurable hr) (g.field_mem hr) (g.field_bessel hr)
    hd.phi_measurable hd.phi_range hd.psi_lip.choose_spec.1.continuous.measurable hd.psi_range
    ht.1 hk.smooth.continuous hc hk.pos hk.mass
    (fun y hy => by simpa [Metric.mem_closedBall] using hk.supp hy)
    (fun x y hxy => hd.overlap x y (hxy.trans ht.2)) v hv

end OneDrop.Transfer
#print axioms OneDrop.Transfer.input_law
#print axioms OneDrop.Transfer.reserve_of_input
