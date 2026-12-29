-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.FirstLaw
public import OneDrop.AdmissibleTilt
public import OneDrop.RoundedChain
import Mathlib

@[expose] public section
noncomputable section
namespace OneDrop.Leaf
open FromZero FromZero.Leaf FromZero.ChainRate OneDrop.Torus
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

open Labels Match Contours
variable {d : Dim} {L : ℕ} [NeZero L] {U b c : ℝ} {G : Layout d L}
    {t : G.Record} {X : Occupation d L} {i : ℕ} {x : V d L}

open Clean HubbardCoexistence.Phys
variable {I : SetOfSites d L} {h : ℕ} {ψ : Vec d L} {Z : Potential d L}
    {κ K C ε μ : ℝ} {s : Seeds (V d L)}


/-- The first inequality in Proposition 3.2. The admissible energy is
arbitrary. Its shift adds only the fee 2 C₁ h / ℓ. -/
def First (G : Layout d L) (Z : Potential d L) (U b c δ a C₁ H : ℝ) :=
  ∀ e : ℝ, Admissible d U L C₁ e →
  ∀ h ≤ torusSites d L, ∀ t ∈ leaves G, ∀ ψ ∈ sectorH d L h,
    Supported G U b c t ψ → ‖ψ‖ = 1 →
    (1/20:ℝ) * (pairs G U t ψ + path G U b c t ψ) ≤
      grandCost Z U h ψ + H*δ*area G U t ψ + H*a*h +
        (2 * C₁ / ell d U L * h - e)

theorem admissible_first_bound {D : Setup} {B δ a C₁ : ℝ} (hu : 0 < U) (he : 0 ≤ ε)
    (hK : 0 ≤ K) (hC : 1 ≤ C) (hB : DiagonalLimit d B) (hb : 0 ≤ B)
    (hd : 0 ≤ δ) (ha : 0 ≤ a) (hδ : (K*C^2+1)*δ ≤ 1/20)
    (hprice : Record.seedPrice G U b c ε δ a)
    (hz : Applies D U Z) (hU : 4 * d.toReal ≤ U)
    (hμ : 0 ≤ mZero d U - 2 * C₁ / ell d U L) (hs : 1 ≤ G.scale U 0)
    (hdg : 2*K*ε*B*collarFactor d G.M (G.scale U 0) ≤ δ)
    (hgood : ∀ t : G.Record, (joint G U b c t).bounded)
    (hclean : ∀ h ≤ torusSites d L, ∀ t : G.Record, ∀ ψ ∈ sectorH d L h,
      cleaning Z U (mZero d U - 2 * C₁ / ell d U L) ε (C/G.q) K (joint G U b c t) ψ) :
    First G Z U b c δ a C₁ (K*C^2 + 1) := by
  intro e he₀ h hh t ht ψ hψ hsup hn
  have h₁ := scaled_gain hu he hK (hgood t) hh hψ hn (hclean h hh t ψ hψ)
  have h₂ := scaled_single hu he hC hprice ht hh hψ hn hsup
  have h₃ := scaled_pair hu he hK hb hB hs hn hdg b c t
  have h₄ := AdmissibleTilt.defect_le hz he₀ hU hμ hh hψ hn
  rw [sub_add_eq_add_sub, add_sub_assoc] at h₄
  have h₅ := h₁.trans (add_le_add
    (add_le_add h₄ (mul_le_mul_of_nonneg_left h₂ hK)) h₃)
  obtain ⟨hp,hj,hl⟩ := costs_nonneg G hu b c t ψ
  rw [mul_assoc (K*C^2 + 1) a]
  exact absorb_first hp hj hl (mul_nonneg ha (Nat.cast_nonneg _)) hK hδ hd h₅ rfl


def UniformFirst (d : Dim) (D : Setup) (R H : ℝ) :=
  ∀ b ∈ Set.Ioo (0:ℝ) (1/8), ∀ M : ℕ, 20 ≤ M →
    ∀ δ : ℝ, 0 < δ → H * δ ≤ 1/20 → ∀ c ∈ Set.Ioc (0:ℝ) 1,
    ∀ᶠ S : ℝ in atTop, ∀ᶠ U : ℝ in atTop,
    ∀ L : ℕ, ∀ [NeZero L], ∀ Z : Potential d L, Applies D U Z →
    ∀ G : Layout d L, rangeOf G M G.k U S → Prescribed G →
    ∀ C₁ : ℝ, 0 < C₁ → 4 * C₁ / kappaConst d ≤ ell d U L →
      First G Z U b c δ (levelLoss R G U b c G.k) C₁ H

/-- Proposition 3.2, part (1). The earlier cleaning estimate applies
at a modified chemical potential in a fixed compact interval. Neither
the initial threshold nor the error term depends on the torus volume. -/
theorem uniform_first (d : Dim) (D : Setup) :
    ∃ H : ℝ, 0 < H ∧ ∀ᶠ R : ℝ in atTop, UniformFirst d D R H := by
  let C := max (2:ℝ) (max (kappaConst d+1) (2^(2*d.toNat+2)*(D.s₀:ℝ)))
  have hC : 2 ≤ C := le_max_left _ _
  have hC' : 0 < C := by linarith
  have hr' : (2:ℝ)^(2*d.toNat+2) * D.s₀ ≤ C :=
    (le_max_right _ _).trans (le_max_right _ _)
  have hm' : kappaConst d+1 ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hD : 0 < D.C := by linarith only [D.hu]
  obtain ⟨K,hK,hcl⟩ := cleaning_law d D.s₀ D.hs D.C₀ C D.hc hC'
  obtain ⟨B,hB,hdiag⟩ := surface_seed_sum d
  refine ⟨K*C^2 + 1,by positivity,?_⟩
  have hseed : ∀ᶠ R : ℝ in atTop, Record.seedInput d D R := seed_goal d D
  filter_upwards [hseed,eventually_ge_atTop (0:ℝ)] with R hR hR'
  intro b hb M hm δ hd hδ c hc
  filter_upwards [hR b hb M hm δ hd c hc,eventually_ge_atTop (4:ℝ),
    eventually_ge_atTop C] with S hpr hs hs'
  filter_upwards [hpr,hcl,initial_bounds d,initial_limit d |>.eventually_const_le
    (show kappaConst d/2 < kappaConst d from half_lt_self (Sec1.kappaConst_pos d)),
    eventually_ge_atTop (4 * d.toReal),diagonal_eventual d M
    (S := S) hK.le hD hB.le hd,eventually_ge_atTop D.C,radius_large d,
    eventually_ge_atTop ((20*(S+1)*overlapFactor d)^2)] with U hpr hcl hμ hlo hU hdg hu hr hhigh
  have hμ' : mZero d U ∈ Set.Icc (0:ℝ) C := ⟨hμ.1.1,hμ.1.2.trans hm'⟩
  have hu' := hD.trans_le hu
  have he : D.C/U ∈ Set.Icc (0:ℝ) 1 :=
    ⟨div_nonneg hD.le hu'.le,(div_le_one hu').mpr hu⟩
  intro L inst Z hz G hG hp C₁ h₁ hside
  have hg := seeds_good hu' hr hC hr' hs hs' hhigh hb hc hG.2.2.2
  have hl : 0 < ell d U L :=
    div_pos (Nat.cast_pos.mpr (NeZero.pos L)) (HubbardSurface.polaronR_pos d hu')
  have hκ := Sec1.kappaConst_pos d
  have htilt : mZero d U - 2 * C₁ / ell d U L ∈ Set.Icc (0:ℝ) C := by
    constructor
    · apply sub_nonneg.mpr
      refine le_trans ?_ hlo
      rw [div_le_iff₀ hl]
      linarith only [(div_le_iff₀ hκ).mp hside]
    · exact (sub_le_self _ (by positivity)).trans hμ'.2
  refine admissible_first_bound hu' he.1 hK.le (by linarith only [hC] : 1 ≤ C)
    hdiag hB.le hd.le (Record.levelLoss_nn hu' hR' G b c G.k) hδ
    (hpr L G hG hp) hz hU htilt.1 hG.1.2.2.2.1 (hdg L G hG) (fun t => (hg t).1) ?_
  exact fun h hh t ψ hψ => hcl L hz.2.1 _ he Z hz.2.2.1 _ htilt _ _ (hg t) h hh ψ hψ

end OneDrop.Leaf
#print axioms OneDrop.Leaf.admissible_first_bound
#print axioms OneDrop.Leaf.uniform_first
