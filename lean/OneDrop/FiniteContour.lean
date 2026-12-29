-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.VoidUniform
public import OneDrop.LeafReduction

@[expose] public section
noncomputable section
namespace OneDrop.Boundary
open Filter Topology HubbardCoexistence HubbardFerro FixedU WeakExchange ExactHubbard
open FromZero FromZero.Patch FromZero.Leaf FromZero.Labels OneDrop.Torus
open scoped Classical

variable {d : Dim} {L h k M : ℕ} [NeZero L] {G : Layout d L} {Z : Potential d L}
    {ψ : Vec d L} {t : G.Record} {D₀ : Setup} {U S b c δ ε e C₁ α K γ : ℝ}

/-- The energy on the inside is still in the transformed state. Outside
both displaced regions we use its recorded, projected configuration. The
finite-size loss is proportional to the hole count. -/
def Projection (G : Layout d L) (Z : Potential d L) (U b c α D K γ : ℝ) :=
  ∀ h ≤ torusSites d L, ∀ t ∈ leaves G, ∀ ψ ∈ sectorH d L h,
    Supported G U b c t ψ → ∀ hn : ‖ψ‖ = 1, ∀ u : Draw d G.q,
    let A := voidSide G t u
    let f := filled A (pureState (d := d) ψ hn)
    ∀ n : ℕ, ∀ P₀ : Recorded d L n, f.RecordedBy P₀ →
    ∃ g : V d L → ℝ, (∀ a, 0 ≤ g a) ∧
    (∀ a ∈ eligible G t, g a ≤ 2 * G.scale U 0 ^ d.toNat) ∧
    ∀ r : ℕ, 10 ≤ r → r+10 ≤ G.M → ∃ I : SetOfSites d L, NearDense G t r I ∧
      7 * unitPrice d b α * area G U t ψ + γ * ∑ a ∈ earns G t r, g a ≤
      box Z U (mZero d U) f I +
      Restore.projectedEnergy P₀ U (exchangeDensity d.toNat) (mZero d U) (I ∪ A)ᶜ +
      chargePrice G t r U (priceTarget d b α) K g +
      priceSlack d b α / 2 * (pairs G U t ψ + path G U b c t ψ) + D*h/ell d U L

def ProjectionLaw (d : Dim) (D₀ : Setup) :=
  ∃ b₀ ∈ Set.Ioc (0:ℝ) (1/128), ∃ α : ℝ, 0 < α ∧
    ∀ b ∈ Set.Ioc (0:ℝ) b₀, ∃ K γ D : ℝ, 0 < K ∧ 0 < γ ∧ 0 < D ∧
    ∀ M : ℕ, 20 ≤ M → ∀ c ∈ Set.Ioc (0:ℝ) 1,
    ∀ᶠ S : ℝ in atTop, ∃ δ ∈ Set.Ioc (0:ℝ) (1/2), ∃ l : ℝ, ∀ᶠ U : ℝ in atTop,
    ∀ L : ℕ, ∀ [NeZero L], admissibleSide L → l ≤ ell d U L →
    ∀ Z : Potential d L, Applies D₀ U Z →
    ∀ k : ℕ, ∀ G : Layout d L, ProductLayout G U S δ M k →
      Projection G Z U b c α D K γ

variable {D : ℝ}
private lemma balance {a X Y V E O I m j Q A B σ : ℝ}
    (ha : 0 ≤ a) (hp : 0 ≤ m) (hx : 0 ≤ X) (hy : 0 ≤ Y)
    (hσ : σ ≤ 1/120) (hδ : σ ≤ m/2)
    (hs : V + O = E)
    (h₁ : e ≤ V + A + σ*(a+X+Y))
    (h₂ : I ≤ O - 0 + 3*(σ/6)*a + 3*(σ/6)*(X+Y))
    (h₃ : 7*m*a + j ≤ I + Q + σ/2*(X+Y) + B) :
    e + 5*m*a + j ≤ E + 1/40*(X+Y) + (A+B) + Q := by
  linarith only [hs,h₁,h₂,h₃,mul_nonneg hp ha,
    mul_le_mul_of_nonneg_right hσ (add_nonneg hx hy),mul_le_mul_of_nonneg_right hδ ha,
    hx,hy]

set_option maxHeartbeats 1250000 in
theorem second_at (hz : Applies D₀ U Z) (hu : 24 ≤ U) (hR : 1 ≤ polaronR d U)
    (hav : available d D₀ U) (hμ : 0 ≤ mZero d U) (hg : standard G U)
    (hq : affordable G D₀ U (priceSlack d b α / 6))
    (hα : 0 < α) (hb : b ∈ Set.Ioo (0:ℝ) (1/8))
    (hk : 0 ≤ K) (hc : 0 ≤ γ) (hwide : 147456*K ≤ γ * G.scale U 0)
    (hprice : allowance d G.M (priceTarget d b α) K ≤ 2 * unitPrice d b α)
    (hv : VoidBound G Z U b c C₁ (priceSlack d b α))
    (he : Projection G Z U b c α D K γ) :
    OneDrop.Leaf.Second G Z U b c α (voidRate d C₁ + D) C₁ := by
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
      (e+5*unitPrice d b α*area G U t ψ)
      (grandCost Z U h ψ + 1/40*(pairs G U t ψ + path G U b c t ψ) +
        (voidRate d C₁ * h / ell d U L + D*h/ell d U L)) := by
    refine ⟨g,hg₀,hcap,?_⟩
    intro r hr₀ hm
    obtain ⟨I,hi,hg'⟩ := hr r hr₀ hm
    have hproj := project_exterior hz hu hR hav hμ hg hq (by positivity) hb ht hh hψ hn hs
      hrec hi hr₀ hm (mZero d U)
    rw [sub_self,zero_mul] at hproj
    obtain ⟨ha',hj,hl⟩ := costs_nonneg G hp b c t ψ
    exact balance ha' (mul_pos hα (Real.rpow_pos_of_pos hb.1 _)).le hl hj
      (min_le_left _ _) (min_le_right _ _) hsplit hvoid hproj hg'
  have hb' := absorb_radius hp hg.2.2.1 hn hk hc (priceTarget_pos d hb.1 hα).le
    hwide hprice hrad
  rw [add_mul (voidRate d C₁),add_div]
  linarith only [hb']

end OneDrop.Boundary
#print axioms OneDrop.Boundary.second_at
