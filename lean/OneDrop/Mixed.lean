-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.Spectral
public import OneDrop.Quadratic
public import OneDrop.Barycenter
public import Mathlib

@[expose] public section
noncomputable section

namespace OneDrop
open Filter Topology MeasureTheory HubbardCoexistence HubbardFerro FixedU
open HubbardRegion (Period Torus Space periodic)
open RoundDrop (stretch power surfaceScale surfaceTerm sigma area Orbitals)
open scoped Classical InnerProductSpace ENNReal

/-- Transfer a half-space inequality from unit vectors to an arbitrary
density operator on the same sector. Only the pair straddling the linear
energy constraint needs a superposition. -/
theorem mixed_event {ι : Type} [Fintype ι] [DecidableEq ι]
    {K : Submodule ℂ (Fock ι)} {A ρ : Module.End ℂ (Fock ι)}
    {T b : ℝ} (S : Finset (Finset ι)) (hpos : ρ.IsPositive)
    (htr : LinearMap.trace ℂ (Fock ι) ρ = 1)
    (hran : LinearMap.range ρ ≤ K) (hE : stateExpect A ρ ≤ T)
    (h : ∀ ψ ∈ K, ‖ψ‖ = 1 → (⟪ψ, A ψ⟫_ℂ).re ≤ T → b ≤ ∑ X ∈ S, ‖ψ X‖ ^ 2) :
    b ≤ ∑ X ∈ S, basisProb ρ X := by
  obtain ⟨n,w,v,hw,hs,hv,hK,he,hp⟩ := spectral_expansion K A ρ hpos htr hran S
  let E (i : Fin n) := (⟪v i, A (v i)⟫_ℂ).re
  let P (i : Fin n) := ∑ X ∈ S, ‖v i X‖ ^ 2
  rw [hp]
  rw [he] at hE
  apply average_budget w E P T b hw hs hE
  · exact fun i hi => h (v i) (hK i hi) (hv.1 i)
  intro i j hi hj hiT hTj
  have hij : i ≠ j := fun e => (hiT.trans hTj).ne (congrArg E e)
  have hd := sub_pos.mpr (hiT.trans hTj)
  let p := (E j - T) / (E j - E i)
  let q := (T - E i) / (E j - E i)
  have hp0 : 0 ≤ p := div_nonneg (sub_nonneg.mpr hTj.le) hd.le
  have hq0 : 0 ≤ q := div_nonneg (sub_nonneg.mpr hiT.le) hd.le
  have hsum : p + q = 1 := by
    unfold p q
    rw [← add_div, div_eq_iff hd.ne']
    ring
  have hmix : p * E i + q * E j = T := by
    unfold p q
    field_simp
    ring
  obtain ⟨c,z,hx,ex,px⟩ :=
    pure_superposition A S (v i) (v j) (hv.1 i) (hv.1 j) (hv.2 hij) p q hp0 hq0 hsum
  have hm := h _ (K.add_mem (K.smul_mem c (hK i hi)) (K.smul_mem z (hK j hj)))
    hx (ex.trans hmix).le
  have hb : b ≤ p * P i + q * P j := hm.trans px
  unfold p q at hb
  field_simp at hb
  linarith only [hb]

/-- Theorem 1.2 from Theorem 5.6. The phase can depend on the grid.
Neither the probability tolerance nor the energy tolerance changes. -/
theorem drop_of_place {d : Dim} (h : PlaceLaw d) : DropLaw d := by
  intro ζ hζ
  obtain ⟨ε,hε,u,hu,m,hm,C,hC,H⟩ := h ζ hζ
  refine ⟨ε,hε,u,hu,m,hm,C,hC,?_⟩
  intro U hU k hk L inst hL hN hside hcap ρ hρ he q Z hgrid
  let S := (Finset.univ : Finset (Config d L)).filter (Good d U k L ζ q Z)
  unfold probability
  rw [← Finset.sum_filter]
  refine mixed_event S hρ.1 hρ.2.1 hρ.2.2 he ?_
  intro ψ hψ hn hbound
  have hp := H U hU k hk L hL hN hside hcap ψ hψ hn hbound q Z hgrid
  simpa only [S,Finset.sum_filter,probability] using hp

end OneDrop
