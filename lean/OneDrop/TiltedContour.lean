-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.FromProjection
public import OneDrop.LocalFee

@[expose] public section
noncomputable section
namespace OneDrop.Boundary
open Filter Topology HubbardCoexistence HubbardFerro FixedU WeakExchange ExactHubbard
open FromZero FromZero.Patch FromZero.Leaf FromZero.Labels OneDrop.Torus
open scoped Classical

variable {d : Dim} {L h k M : ℕ} [NeZero L] {G : Layout d L} {Z : Potential d L}
    {ψ : Vec d L} {t : G.Record} {D₀ : Setup} {U S b c δ ε e C₁ α K γ : ℝ}

variable {A B D p : ℝ}

def Tilted (G : Layout d L) (Z : Potential d L) (U b c α D K γ m p : ℝ) :=
  ∀ h ≤ torusSites d L, ∀ t ∈ leaves G, ∀ ψ ∈ sectorH d L h,
    Supported G U b c t ψ → ∀ hn : ‖ψ‖ = 1, ∀ u : Draw d G.q,
    let A := voidSide G t u
    let f := filled A (pureState (d := d) ψ hn)
    ∀ n : ℕ, ∀ P₀ : Recorded d L n, f.RecordedBy P₀ →
    ∃ g : V d L → ℝ, (∀ a, 0 ≤ g a) ∧
    (∀ a ∈ eligible G t, g a ≤ 2 * G.scale U 0 ^ d.toNat) ∧
    ∀ r : ℕ, 10 ≤ r → r+10 ≤ G.M → ∃ I : SetOfSites d L, NearDense G t r I ∧
      7 * unitPrice d b α * area G U t ψ + γ * ∑ a ∈ earns G t r, g a ≤
      box Z U m f I + p * regionVol (d := d) U I +
      Restore.projectedEnergy P₀ U (exchangeDensity d.toNat) (mZero d U) (I ∪ A)ᶜ +
      chargePrice G t r U (priceTarget d b α) K g +
      3 * priceSlack d b α / 8 * (pairs G U t ψ + path G U b c t ψ) + D*h/ell d U L


private lemma box_charge {I : SetOfSites d L} {r : ℕ} (hz : Applies D₀ U Z) (hu : 0 < U)
    (hg : standard G U) (hb : b ∈ Set.Ioo (0:ℝ) (1/8))
    (ht : t ∈ leaves G) (hh : h ≤ torusSites d L) (hψ : ψ ∈ sectorH d L h)
    (hn : ‖ψ‖ = 1) (hs : Supported G U b c t ψ)
    (hi : NearDense G t r I) (hr : 10 ≤ r) (hm : r+10 ≤ G.M) (u : Draw d G.q)
    (hA : 0 ≤ A) (hcross : A * crossFactor d ≤ ε * (polaronR d U ^ 2 * U)) :
    let f := filled (voidSide G t u) (pureState (d := d) ψ hn)
    box Z U (mZero d U + A) f I ≤ box Z U (mZero d U) f I + ε * pairs G U t ψ := by
  intro f
  have hgap := void_gap hi hr u
  have hsub : I ⊆ (voidSide G t u)ᶜ := fun _ hx =>
    Finset.mem_compl.mpr (Finset.disjoint_left.mp hgap.disjoint hx)
  have heq : Same I f (pureState (d := d) ψ hn) :=
    fun _ h => filled_same _ _ _ (h.trans hsub)
  rw [box_same hz.2.2.1 heq,box_same hz.2.2.1 heq,
    box_slope Z U (mZero d U) (mZero d U + A), add_sub_cancel_left,pure_avg]
  have hc := dense_charge hu hg hb ht hh hψ hn hs hi hr hm
  have hρ := HubbardSurface.Sec1.rhoStarConst_pos d
  have h₁ := mul_nonneg (mul_nonneg (show 0 ≤ 1-2*b by linarith only [hb.2]) hρ.le)
    (volume_nonnegative G hu t)
  have h₂ := mul_le_mul_of_nonneg_left (h₁.trans hc) hA
  have h₃ := mul_le_mul_of_nonneg_right hcross (avg_nonnegative ψ (selected_nn (collar G t)))
  unfold pairs
  linarith only [h₂,h₃]

private lemma press_volume {I : SetOfSites d L} {r : ℕ}
    (hu : 0 < U) (hg : standard G U) (hb : b ∈ Set.Ioo (0:ℝ) (1/8))
    (ht : t ∈ leaves G) (hh : h ≤ torusSites d L) (hψ : ψ ∈ sectorH d L h)
    (hn : ‖ψ‖ = 1) (hs : Supported G U b c t ψ)
    (hi : NearDense G t r I) (hr : 10 ≤ r)
    (hp : p ≤ B / ell d U L) (hB : 0 ≤ B) :
    p * regionVol (d := d) U I ≤ (2*B/rhoStarConst d)*h/ell d U L := by
  have hR := HubbardSurface.polaronR_pos d hu
  have hl : 0 < ell d U L := div_pos (Nat.cast_pos.mpr (NeZero.pos L)) hR
  have hv : regionVol (d := d) U I ≤ 2/rhoStarConst d*h :=
    interior_le hu hg hb ht hh hψ hn hs hi hr
  exact (mul_le_mul hp hv (by unfold regionVol; positivity)
    (div_nonneg hB hl.le)).trans_eq (by ring)

set_option maxHeartbeats 1000000 in
theorem projection_at (hz : Applies D₀ U Z) (hu : 0 < U) (hg : standard G U)
    (hb : b ∈ Set.Ioo (0:ℝ) (1/8)) (hα : 0 < α) (hA : 0 ≤ A)
    (hcross : A * crossFactor d ≤ priceSlack d b α / 8 * (polaronR d U ^ 2 * U))
    (hp : p ≤ B / ell d U L) (hB : 0 ≤ B)
    (h : Tilted G Z U b c α D K γ (mZero d U + A) p) :
    Projection G Z U b c α (D+2*B/rhoStarConst d) K γ := by
  intro i hh t ht ψ hψ hs hn u V f n P₀ hrec
  obtain ⟨g,hg₀,hcap,hg'⟩ := h i hh t ht ψ hψ hs hn u n P₀ hrec
  refine ⟨g,hg₀,hcap,?_⟩
  intro r hr hm
  obtain ⟨I,hi,he⟩ := hg' r hr hm
  refine ⟨I,hi,?_⟩
  have hf := box_charge hz hu hg hb ht hh hψ hn hs hi hr hm u hA hcross
  have hv := press_volume hu hg hb ht hh hψ hn hs hi hr hp hB
  have hnn := mul_nonneg (slack_pos d hb.1 hα).le (costs_nonneg G hu b c t ψ).2.1
  dsimp only [f,V] at *
  rw [add_mul D,add_div]
  linarith only [he,hf,hv,hnn]

end OneDrop.Boundary
#print axioms OneDrop.Boundary.projection_at
