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

variable {U σ : ℝ}

def hessCost (G : Space d → Bundle ι) (x : Space d) :=
  ∑ j : Fin d.toNat, ∑ k : Fin d.toNat, ‖dir (dir G k) j x‖^2

def hessCap (t : ℝ) (K : Space d → ℝ) :=
  ∑ j : Fin d.toNat, ∑ k : Fin d.toNat, ((t^2)⁻¹)^2 * smoothCap t (dir (dir K k) j)

lemma hessCost_nn (G : Space d → Bundle ι) (x : Space d) : 0 ≤ hessCost G x :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem RawField.hess_le (h : RawField f Ω V U σ) (hk : SmoothKernel K)
    (ht₀ : 0 < t₀) (hl : t₀ ≤ t) (x : Space d) :
    hessCost (smooth K t f) x ≤ hessCap t₀ K := by
  have ht := ht₀.trans_le hl
  have hc := SmoothShift.compact hk.supp
  refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => ?_
  rw [SmoothShift.dir_dir_smooth hk.smooth hc ht h.integrable.locallyIntegrable]
  dsimp only
  rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  have h₂ := inv_anti₀ (pow_pos ht₀ 2) (pow_le_pow_left₀ ht₀.le hl 2)
  exact mul_le_mul (pow_le_pow_left₀ (by positivity) h₂ _)
    ((h.sup (SmoothShift.dir_smoothness (SmoothShift.dir_smoothness hk.smooth k) j).continuous
      (SmoothShift.dir_compact (SmoothShift.dir_compact hc k) j) ht x).trans
        (cap_mono hl ht₀ _)) (sq_nonneg _) (sq_nonneg _)

lemma Regular.hess_int (h : Regular f G Ω V Λ t θ) :
    Integrable (hessCost G) volume ∧ (∫ x, hessCost G x) ≤ Λ*V/t^2 := by
  have hi (k j : Fin d.toNat) :
      Integrable (fun x => ‖dir (dir G k) j x‖^2) volume :=
    (show MemLp (dir (dir G k) j) 2 volume from
      (SmoothShift.dir_smoothness (SmoothShift.dir_smoothness h.smooth k) j).continuous.memLp_of_hasCompactSupport
        (SmoothShift.dir_compact (SmoothShift.dir_compact h.compact k) j)).integrable_norm_pow (p := 2) (by decide)
  refine ⟨integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => hi k j,?_⟩
  have heq : hessCost G = fun x => ∑ k : Fin d.toNat, gradSq (dir (dir G k)) x := by
    funext x
    exact Finset.sum_comm
  have hki (k) : Integrable (gradSq (dir (dir G k))) volume :=
    integrable_finsetSum _ fun j _ => hi k j
  rw [heq]
  dsimp only
  rw [integral_finsetSum _ fun k _ => hki k]
  exact h.hessian

end OneDrop.Transfer
#print axioms OneDrop.Transfer.RawField.hess_le
#print axioms OneDrop.Transfer.Regular.hess_int
