-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.DeficitProjection
public import OneDrop.LeafReduction

@[expose] public section
noncomputable section
namespace OneDrop.Boundary
open Filter Topology HubbardCoexistence HubbardFerro FixedU WeakExchange ExactHubbard
open FromZero FromZero.Patch FromZero.Leaf FromZero.Labels OneDrop.Torus
open scoped Classical

variable {d : Dim} {L h k M : ℕ} [NeZero L] {G : Layout d L} {Z : Potential d L}
    {ψ : Vec d L} {t : G.Record} {D₀ : Setup} {U S b c δ ε e C₁ α K γ : ℝ}

variable {D ν z : ℝ}

/-- A positive tilt retains the full-cube charge deficit at the
cost of one of the seven units of area in the projected estimate. -/
def DeficitSecond (G : Layout d L) (Z : Potential d L)
    (U b c α Cb C₁ ν z : ℝ) : Prop :=
  ∀ e : ℝ, Admissible d U L C₁ e →
    ∀ h ≤ torusSites d L, ∀ t ∈ leaves G, ∀ ψ ∈ sectorH d L h,
      Supported G U b c t ψ → ‖ψ‖ = 1 →
      e + 2 * unitPrice d b α * area G U t ψ + z * deficit G U ν h t -
        (1/40:ℝ) * (pairs G U t ψ + path G U b c t ψ) - Cb * h / ell d U L ≤ grandCost Z U h ψ

private lemma deficit_balance {a X Y V E O I m j Q A B σ W : ℝ}
    (ha : 0 ≤ a) (hp : 0 ≤ m) (hx : 0 ≤ X) (hy : 0 ≤ Y)
    (hσ : σ ≤ 1/120) (hδ : σ ≤ m/2)
    (hs : V + O = E)
    (h₁ : e ≤ V + A + σ*(a+X+Y))
    (h₂ : I ≤ O - 0 + 3*(σ/6)*a + 3*(σ/6)*(X+Y))
    (h₃ : 6*m*a + W + j ≤ I + Q + σ/2*(X+Y) + B) :
    e + 4*m*a + W + j ≤ E + 1/40*(X+Y) + (A+B) + Q := by
  linarith only [hs,h₁,h₂,h₃,mul_nonneg hp ha,
    mul_le_mul_of_nonneg_right hσ (add_nonneg hx hy),mul_le_mul_of_nonneg_right hδ ha,
    hx,hy]

set_option maxHeartbeats 1250000 in
theorem deficit_second_at (hz : Applies D₀ U Z) (hu : 24 ≤ U) (hR : 1 ≤ polaronR d U)
    (hav : available d D₀ U) (hμ : 0 ≤ mZero d U) (hg : standard G U)
    (hq : affordable G D₀ U (priceSlack d b α / 6))
    (hα : 0 < α) (hb : b ∈ Set.Ioo (0:ℝ) (1/8))
    (hk : 0 ≤ K) (hc : 0 ≤ γ) (hwide : 147456*K ≤ γ * G.scale U 0)
    (hprice : allowance d G.M (priceTarget d b α) K ≤ 2 * unitPrice d b α)
    (hv : VoidBound G Z U b c C₁ (priceSlack d b α))
    (he : DeficitProjection G Z U b c α D K γ ν z) :
    DeficitSecond G Z U b c α (voidRate d C₁ + D) C₁ ν z := by
  intro e ha h hh t ht ψ hψ hs hn
  have hp : 0 < U := by linarith only [hu]
  have hd := slack_pos d hb.1 hα
  obtain ⟨u,hvoid⟩ := hv e ha h hh t ht ψ hψ hs hn
  obtain ⟨n,R,hrec⟩ := ExactHubbard.Leaf.recorded_exists
    (filled (voidSide G t u) (pureState (d := d) ψ hn))
  obtain ⟨g,hg₀,hcap,hr⟩ := he h hh t ht ψ hψ hs hn u n R hrec
  have hsplit := (split_energy Z U (mZero d U) (pureState (d := d) ψ hn)
    (voidSide G t u)).trans (pure_grand hz.2.2.1 hp hh hψ hn)
  have hrad : atRadius G t U (priceTarget d b α) K γ
      (e+4*unitPrice d b α*area G U t ψ + z*deficit G U ν h t)
      (grandCost Z U h ψ + 1/40*(pairs G U t ψ + path G U b c t ψ) +
        (voidRate d C₁ * h / ell d U L + D*h/ell d U L)) := by
    refine ⟨g,hg₀,hcap,?_⟩
    intro r hr₀ hm
    obtain ⟨I,hi,hg'⟩ := hr r hr₀ hm
    have hproj := project_exterior hz hu hR hav hμ hg hq (by positivity) hb ht hh hψ hn hs
      hrec hi hr₀ hm (mZero d U)
    rw [sub_self,zero_mul] at hproj
    obtain ⟨ha',hj,hl⟩ := costs_nonneg G hp b c t ψ
    exact deficit_balance ha' (mul_pos hα (Real.rpow_pos_of_pos hb.1 _)).le hl hj
      (min_le_left _ _) (min_le_right _ _) hsplit hvoid hproj hg'
  have hb' := absorb_radius hp hg.2.2.1 hn hk hc (priceTarget_pos d hb.1 hα).le
    hwide hprice hrad
  rw [add_mul (voidRate d C₁),add_div]
  linarith only [hb']

end OneDrop.Boundary
#print axioms OneDrop.Boundary.deficit_second_at
