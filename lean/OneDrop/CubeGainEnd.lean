-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.TiltedContour
public import OneDrop.RealCube
public import FromZero.CubicProjected
public import OneDrop.CubeMeshFee
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero.Patch
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

open HubbardCoexistence.Phys Labels Leaf Restore Coherent CellSurface FixedU.Marginal

/-- Select one surface for the sum of both energies. The dense estimate
uses an eighth of the slack on pairs only. -/
private lemma surface_select_fee {d : Dim} {L n r h : ℕ} [NeZero L] (G : Layout d L)
    {t : G.Record} {P₀ : Recorded d L n} {Z : Potential d L} {ψ : Vec d L}
    {U b c m α x K γ : ℝ} (hu : 0 < U) (hb : 0 < b) (hα : 0 < α)
    (f : Ensemble d L) (A : Region d L) (v : V d L → ℝ)
    (π : Law (Region d L)) (hi : ∀ I, 0 < π.weight I → NearDense G t r I)
    (hD : 0 ≤ π.mean (denseNet Z U m (OneDrop.Dense.press Z U m) f) +
      chargePrice G t r U (priceTarget d b α) K v / 2 +
      priceSlack d b α / 8 * pairs G U t ψ)
    (hY : 7 * unitPrice d b α * area G U t ψ + γ * ∑ a ∈ earns G t r, v a ≤
      π.mean (fun I => projectedEnergy P₀ U (exchangeDensity d.toNat) (mZero d U) (I ∪ A)ᶜ) +
        chargePrice G t r U (priceTarget d b α) K v / 2 +
        priceSlack d b α / 4 * (pairs G U t ψ + path G U b c t ψ) +
        x * h / OneDrop.Torus.ell d U L) :
    ∃ I : Region d L, NearDense G t r I ∧
      7 * unitPrice d b α * area G U t ψ + γ * ∑ a ∈ earns G t r, v a ≤
      box Z U m f I + OneDrop.Dense.press Z U m * regionVol (d := d) U I +
      projectedEnergy P₀ U (exchangeDensity d.toNat) (mZero d U) (I ∪ A)ᶜ +
      chargePrice G t r U (priceTarget d b α) K v +
      3 * priceSlack d b α / 8 * (pairs G U t ψ + path G U b c t ψ) +
      x * h / OneDrop.Torus.ell d U L := by
  let E := denseNet Z U m (OneDrop.Dense.press Z U m) f
  let F := fun I => projectedEnergy P₀ U (exchangeDensity d.toNat) (mZero d U) (I ∪ A)ᶜ
  obtain ⟨I,hI,hv⟩ := TruncatedPair.Law.exists_le_mean π (fun I => -(E I + F I))
  have he : π.mean E + π.mean F ≤ E I + F I := by
    simp only [Law.mean,mul_neg,Finset.sum_neg_distrib,neg_le_neg_iff,
      mul_add,Finset.sum_add_distrib] at hv ⊢
    exact hv
  refine ⟨I,hi I hI,?_⟩
  have hp := mul_nonneg (slack_pos d hb hα).le (costs_nonneg G hu b c t ψ).2.1
  dsimp only [E,F,denseNet] at he hD
  linarith only [he,hD,hY,hp]

set_option maxHeartbeats 2400000 in
/-- Finite cubic projection. A single spin table and profile work for all radii,
and the collar fee is charged once to the sector. -/
theorem cubic_projected_fee :
    ∃ B H : ℝ, 0 < B ∧ 0 < H ∧
    ∀ {L j : ℕ} [NeZero L] (G : Layout .d3 L) {D₀ : Setup}
      {C C₂ b w ς ζ τ η U m x c μ ε α K γ : ℝ} {Z : Potential .d3 L} {W : Window},
    TrialData D₀ Z U m (OneDrop.Dense.press Z U m) → 0 < α →
    ∀ (hq : 2 ≤ G.q) (hτ : 0 < τ),
    OneDrop.Boundary.PhysicalComparison D₀ Z U m b C C₂ w ς ζ η hτ hq →
    standard G U → affordable G D₀ U (priceSlack .d3 b α / 8) →
    ∀ (hp : CellParams L j (Exterior.side (polaronR .d3 U))),
    8*Exterior.side (polaronR .d3 U) ≤ G.q →
    ∀ D : Cells .d3 L (polaronR .d3 U) w, OneDrop.dyadic D.k → D.k ∣ G.q → D.offset = 0 →
    b ∈ Set.Ioo (0:ℝ) (1/8) → 1 ≤ w → w ≤ 3*G.scale U 0 → 0 < η → 2*η ≤ b →
    joinArea C D₀.C₀ C₂ ς B * (1/w+b) ≤ priceTarget .d3 b α / 2 →
    joinPrice D₀.C₀ C₂ w ς ζ η H ≤ K / 2 →
    CollarGainFee G U b c α K γ x C₂ τ μ ε η W hq hp hτ D →
    OneDrop.Boundary.Tilted G Z U b c α x K γ m (OneDrop.Dense.press Z U m) := by
  obtain ⟨B,H,hB,hH,hcost⟩ := Layout.interface_price
  refine ⟨B,H,hB,hH,?_⟩
  intro L j inst G D₀ C C₂ b w ς ζ τ η U m x c μ ε α K γ Z W hf hα hq hτ hc
    hstd ha hp hlq D hdy hd hoff hb hw hw3 hη hηb hwall hside hgain
  have hu : 0 < U := by linarith only [D₀.hu,hf.applies.1]
  have hR := HubbardSurface.polaronR_pos .d3 hu
  have hscale : G.scale U 0 = (G.q:ℝ) / polaronR .d3 U := by
    simp [Layout.scale,Layout.sideAt,G.base]
  rw [hscale] at hw3
  have heven := even_iff_two_dvd.mpr ((by decide : 2 ∣ 4).trans hstd.1)
  obtain ⟨g,hg⟩ := exists_localGauge (torusGraph 3 L) (torus_bipartite 3 L heven)
  intro h hh t ht ψ hψ hs hn u A f n P₀ hP
  let F := family P₀ g
  obtain ⟨T,hT⟩ := spin_realization G hp hτ hR Aᶜ F (register_unit P₀ hg) D W μ ε η
  let hv := validCellParams_iff_cellParams.mpr hp
  let β := recordBeta hv hτ G.q D η F
  let z := G.profile D W η C₂ F β T Aᶜ
  have hz (a) : z a ∈ Set.Icc (0:ℝ) (2 * G.scale U 0 ^ Dim.d3.toNat) := by
    rw [hscale]
    exact G.profile_bounds hR (recordBeta_nonneg hv hτ G.q D η F) a
  have hmatch := original_matches (S := T) hn hP hg hT.positions
  refine ⟨z,fun a => (hz a).1,fun a _ => (hz a).2,?_⟩
  intro r hr hm
  have hfull := G.boundary_full hu hstd hb ht hs hh hψ hn u hmatch hr hm
  have hp₁ := hcost (C := C) (C₀ := D₀.C₀) (C₂ := C₂) (ς := ς) (ζ := ζ)
    G hp hτ hT hfull hR hw hw3 hb.1.le hη hηb
  have hp₂ := collar_le (r := r) G t hu hwall hside z (fun a => (hz a).1)
  have hsl := slack_pos .d3 hb.1 hα
  have he := finite_cubic_near G hf (by positivity : 0 ≤ priceSlack .d3 b α / 8)
    hq hτ hc hh hψ hn ha hr hm hg u hp hlq D hdy hd hoff hP
  let π := Exterior.law hq j (Exterior.side (polaronR .d3 U)) (inside G t r)
  refine surface_select_fee G hu hb.1 hα f A z π (fun _ hI => snapped_near hp hlq hI)
    ?_ (hgain h hh t ht ψ hψ hs hn u n P₀ hP g hg T hT r hr hm)
  rw [show chargePrice G t r U (priceTarget .d3 b α) K z / 2 =
    chargePrice G t r U (priceTarget .d3 b α / 2) (K / 2) z by unfold chargePrice; ring]
  exact he.trans (add_le_add (add_le_add le_rfl (hp₁.trans hp₂)) le_rfl)

end FromZero.Patch
#print axioms FromZero.Patch.cubic_projected_fee
