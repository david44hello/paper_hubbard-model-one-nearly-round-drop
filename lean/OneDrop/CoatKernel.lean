-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.WallJet
public import OneDrop.SeaOperator
public import OneDrop.SmoothRows
public import OneDrop.SmoothSwitch
public import OneDrop.Respin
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

def coatKernel (H : Space d → Bundle ι) (p : Direction) (ψ : Space d → ℝ) : Kernel d :=
  wallKernel H + seaKernel p ψ

lemma coatKernel_operator (hH : ContDiff ℝ ∞ H) (hcomp : HasCompactSupport H)
    (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
    (hb : ∀ x, ψ x ∈ Set.Icc (0:ℝ) 1) (hp : ‖p‖ = 1)
    (hq : ∀ v w : Wave d, (∀ᵐ x ∂volume, ψ x • v x = w x) →
       u.gammaForm v = ‖Splice.response (rowFrame H n).A v‖^2 + seaForm p w) :
    ∃ Γ : Wave d →L[ℂ] Wave d,
      (∀ v : Wave d, ∀ᵐ x ∂volume, Γ v x = ∫ y, coatKernel H p ψ (x,y) (v y)) ∧
      (∀ v : Wave d, ⟪v,Γ v⟫_ℂ = (u.gammaForm v : ℂ)) := by
  obtain ⟨A,ha,ha'⟩ := wallKernel_operator hH hcomp
  obtain ⟨B,hb',he⟩ := seaKernel_operator hp hψ hc hb
  have hg : MemLp H 2 volume := hH.continuous.memLp_of_hasCompactSupport hcomp
  refine ⟨A + B,?_,?_⟩
  · intro v
    filter_upwards [Lp.coeFn_add (A v) (B v),ha' v,hb' v] with x hx hy hz
    change ((A v + B v : Wave d) x) = _
    rw [hx,Pi.add_apply,hy,hz,← integral_add (wallKernel_integral hg v x).1 (seaKernel_integrable p hψ hc x v)]
    rfl
  intro v
  have hi : MemLp (fun x => ψ x • v x) 2 volume := by
    refine (Lp.memLp v).of_le (hψ.continuous.aestronglyMeasurable.smul
      (Lp.aestronglyMeasurable v)) ?_
    filter_upwards with x
    change ‖ψ x • v x‖ ≤ ‖v x‖
    rw [norm_smul,Real.norm_of_nonneg (hb x).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (hb x).2
  rw [ContinuousLinearMap.add_apply,inner_add_right,ha v,he v (hi.toLp _) hi.coeFn_toLp.symm,
    hq v (hi.toLp _) hi.coeFn_toLp.symm,Complex.ofReal_add]
  have hcols : ∀ i, MemLp (col H i) 2 volume := memLp_piLp_iff.mp hg
  unfold rowFrame
  rw [RowFamily.response_sq _ _ hcols (Lp.memLp v)]
  rfl

theorem coatKernel_bound (d : Dim) {J : ℝ} (hJ : 0 < J) (C : ℝ) :
    ∃ B : ℝ, 0 < B ∧ ∀ {ι : Type} [Fintype ι] (H : Space d → Bundle ι)
      (p : Direction) (ψ : Space d → ℝ), ContDiff ℝ ∞ H →
      (∀ n : ℕ, n ≤ 4 → ∀ x, ‖iteratedFDeriv ℝ n H x‖ ≤ J) →
      ‖p‖ = 1 → ContDiff ℝ ∞ ψ →
      (∀ n : ℕ, n ≤ 4 → ∀ x, ‖iteratedFDeriv ℝ n ψ x‖ ≤ C) →
      ContDiff ℝ ∞ (coatKernel H p ψ) ∧
      (∀ n : ℕ, n ≤ 4 → ∀ x, ‖iteratedFDeriv ℝ n (coatKernel H p ψ) x‖ ≤ B) := by
  obtain ⟨b,hb,h⟩ := wallKernel_smooth_bound d J hJ
  obtain ⟨a,ha,g⟩ := seaKernel_smooth_bound d C
  refine ⟨b+a,add_pos hb ha,?_⟩
  intro ι _ H p ψ hH hd hp hψ hk
  obtain ⟨h₁,h₂⟩ := g p hp ψ hψ hk
  have h₃ := wallKernel_contDiff hH
  refine ⟨h₃.add h₁,?_⟩
  intro k h4 x
  have h₄ : ContDiffAt ℝ k (wallKernel H) x := h₃.contDiffAt.of_le (by simp)
  have h₅ : ContDiffAt ℝ k (seaKernel p ψ) x := h₁.contDiffAt.of_le (by simp)
  rw [coatKernel,iteratedFDeriv_add_apply h₄ h₅]
  exact (norm_add_le _ _).trans (add_le_add (h ι H hH hd k h4 x) (h₂ k h4 x))

lemma coatKernel_zero (H : Space d → Bundle ι) (p : Direction) (ψ : Space d → ℝ)
    {x y : Space d} (hx : H x = 0) (hψ : ψ x = 0) :
    coatKernel H p ψ (x,y) = 0 ∧ coatKernel H p ψ (y,x) = 0 := by
  constructor <;> apply ContinuousLinearMap.ext <;> intro v <;>
    simp [coatKernel,wallKernel_apply,seaKernel_apply,hx,hψ]

lemma coatKernel_support (H : Space d → Bundle ι) (p : Direction) (ψ : Space d → ℝ)
    (hsep : ∀ x ∈ closure (Function.support H ∪ Function.support ψ),
      ∀ y ∉ O, c₀ ≤ dist x y) :
    ∀ z ∈ tsupport (coatKernel H p ψ), ∀ w : Space d × Space d,
      w ∉ O.prod O → c₀ ≤ dist z w := by
  let S := Function.support H ∪ Function.support ψ
  have hs : Function.support (coatKernel H p ψ) ⊆ S ×ˢ S := by
    rintro ⟨x,y⟩ h
    exact ⟨by_contra (fun hx => h (coatKernel_zero H p ψ
      (not_not.mp (fun h => hx (Or.inl h))) (not_not.mp (fun h => hx (Or.inr h)))).1),
      by_contra (fun hy => h (coatKernel_zero H p ψ
      (not_not.mp (fun h => hy (Or.inl h))) (not_not.mp (fun h => hy (Or.inr h)))).2)⟩
  intro z hz w hw
  have hh := closure_mono hs hz
  rw [closure_prod_eq] at hh
  rw [Prod.dist_eq]
  by_cases hx : w.1 ∈ O
  · exact (hsep _ hh.2 w.2 (fun hy => hw ⟨hx,hy⟩)).trans (le_max_right _ _)
  exact (hsep _ hh.1 w.1 hx).trans (le_max_left _ _)

end OneDrop.Shell
#print axioms OneDrop.Shell.coatKernel_operator
#print axioms OneDrop.Shell.coatKernel_bound
#print axioms OneDrop.Shell.coatKernel_support
