-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.DropRecipe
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

/- Fix every regularization and grid parameter before the dilation starts. -/
set_option maxHeartbeats 1600000 in
theorem exists_recipe (W : Poly d) (B : ℝ) (hM : 0 < M₀) (hζ : 0 < ζ)
    (hrough : ∀ᶠ r : ℝ in atTop, ∃ u : Orbitals d, Rough ζ W r B p u ∧
      (∀ᵐ x ∂volume, u.rho x ≤ M₀) ∧ ∃ w, Pasted W r B p u w) :
    ∃ (a : Parameters d) (D t₀ Q δ m : ℝ) (K : Space d → ℝ),
      Nonempty (Recipe a B ζ M₀ D t₀ Q δ m K) ∧
      ∀ r ≥ a.r₀, GridFits a.W r (5*D+2) a.c a.C ∧
        volume.real (slab a.W r D) ≤ Q*r^(d.toNat-1) ∧
        ∃ u, Rough ζ a.W r B p u ∧
          (∀ᵐ x ∂volume, u.rho x ≤ M₀) ∧ ∃ w, Pasted a.W r B p u w := by
  obtain ⟨D,t₀,Q,δ,h⟩ := allowance_exists W B hζ
  have hd := h.depth
  have hD : 0 < D := by linarith only [hd]
  obtain ⟨C,hC,hcut⟩ := smoothSwitch_exists h.scale
  obtain ⟨K,hK⟩ := exists_smoothKernel d
  have hU : 0 < maxInput d ζ M₀ := hM.trans_le (le_max_left _ _)
  obtain ⟨Λ,_,hΛ⟩ := hK.pick hU
  obtain ⟨ε,he,hselect⟩ := cone_choice d (maxInput d ζ M₀) Λ h.small
  obtain ⟨L,hL,hmove⟩ := projected_motion he
  obtain ⟨θ,hθ,hs,hen,hloss,hspill⟩ := hselect L
  obtain ⟨m,hm,hpick⟩ := hΛ θ hθ t₀ h.scale
  obtain ⟨E,hE,hraw⟩ := hK.exists_jetCap hm
  obtain ⟨J,hJ,hjet⟩ := exists_projected_jetCap d he (mul_pos hθ.1 hm) hE
  obtain ⟨A,hA,hker⟩ := coatKernel_bound d hJ C
  obtain ⟨c₀,hc,hc₁,hcJ⟩ := mesh_size (mul_pos hθ.1 hm) hJ
  obtain ⟨P,hP,hgrid⟩ := poly_cover W hc (D := 5*D+2) (by linarith only [hD])
  obtain ⟨H₀,h₀,hencl⟩ := level_radius W (D := 5*D+3) (by positivity)
  let bound := max (max C A) (max P (max 1 J))
  have h₁ : C ≤ bound := (le_max_left _ _).trans (le_max_left _ _)
  have h₂ : A ≤ bound := (le_max_right _ _).trans (le_max_left _ _)
  have h₃ : P ≤ bound := (le_max_left _ _).trans (le_max_right _ _)
  have h₄ : max 1 J ≤ bound := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨R,hR⟩ := eventually_atTop.1
    (hrough.and (hgrid.and (eventually_slab W hD)))
  let a : Parameters d := ⟨W,H₀,c₀,bound,max 1 R,by linarith only [hD,h₀],hc,hC.trans_le h₁,
    one_pos.trans_le (le_max_left _ _)⟩
  refine ⟨a,D,t₀,Q,δ,m,K,⟨⟨h,hK,C,Λ,θ,ε,E,J,L,h₁,?_,he,hθ,hmove,hL,hs,hen,
    hloss,hspill,hm,?_,?_,hjet,hJ,h₄,?_,hc₁,hcJ,h₀,hencl⟩⟩,?_⟩
  · intro r hr
    refine hcut d D hd (level W r) (level_lip W r) ?_
    rw [level_mem]
    exact bounded_scale hr W.bounded
  · intro V Ω ι _ f hf
    exact hpick hf le_rfl
  · intro t ht ι _ f Ω V hf
    exact hraw t ht hf
  · intro ι _ H p ψ hH hh hp hψ hψ'
    obtain ⟨hsm,hjets⟩ := hker H p ψ hH hh hp hψ hψ'
    exact ⟨hsm,fun n hn z => (hjets n hn z).trans h₂⟩
  intro r hr
  obtain ⟨hrough',hgrid',hslab⟩ := hR r ((le_max_right _ _).trans hr)
  have hr' := a.scale_pos.trans_le hr
  have hgrid'' : GridFits W r (5*D+2) c₀ P := hgrid'
  exact ⟨hgrid''.mono hr' h₃,h.slab_le hr' hslab,hrough'⟩

end OneDrop.Shell
#print axioms OneDrop.Shell.exists_recipe
