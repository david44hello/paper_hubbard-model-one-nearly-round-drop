-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.FeeTrials
public import OneDrop.FeeGain
public import OneDrop.LocalFee
public import FromZero.MeshTheorem
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero.Patch
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

open HubbardCoexistence.Phys Labels Leaf Restore Coherent CellSurface FixedU.Marginal
variable {L j : ℕ} [NeZero L] (G : Layout .d3 L) {w : ℝ}

/-- At every admissible radius the finite-torus error scales with the sector charge. -/
def CollarGainFee (U b c α K γ x C₂ τ μ ε η : ℝ) (W : Window)
    (hq : 2 ≤ G.q) (hp : CellParams L j (Exterior.side (polaronR .d3 U))) (hτ : 0 < τ)
    (D : Cells .d3 L (polaronR .d3 U) w) :=
  ∀ h ≤ torusSites .d3 L, ∀ t ∈ Labels.leaves G, ∀ ψ ∈ sectorH .d3 L h,
    Supported G U b c t ψ → ∀ hn : ‖ψ‖ = 1, ∀ u : Draw .d3 G.q,
    let A := voidSide G t u
    let f := filled A (pureState (d := .d3) ψ hn)
    ∀ n : ℕ, ∀ P₀ : Recorded .d3 L n, f.RecordedBy P₀ →
      ∀ g : TJConf (V .d3 L) → ℝ, IsLocalGauge (torusGraph 3 L) g →
    let F := family P₀ g
    ∀ T : SpinTable .d3 L, T.Realizes G hp hτ Aᶜ F D W μ ε η →
    let R := polaronR .d3 U
    let hv := validCellParams_iff_cellParams.mpr hp
    let z := G.profile D W η C₂ F (recordBeta hv hτ G.q D η F) T Aᶜ
    ∀ r : ℕ, 10 ≤ r → r+10 ≤ G.M →
      let π := Exterior.law hq j (Exterior.side R) (inside G t r)
      7 * unitPrice .d3 b α * area G U t ψ + γ * ∑ a ∈ earns G t r, z a ≤
        π.mean (fun I => projectedEnergy P₀ U (exchangeDensity 3) (mZero .d3 U) (I ∪ A)ᶜ) +
          chargePrice G t r U (priceTarget .d3 b α) K z / 2 +
          priceSlack .d3 b α / 4 * (pairs G U t ψ + path G U b c t ψ) +
          x * h / OneDrop.Torus.ell .d3 U L

end FromZero.Patch

namespace ExactHubbard.Layout
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

open FromZero FromZero.Patch FromZero.Labels FromZero.Leaf
open HubbardCoexistence.Phys Join Coherent Restore Absorb CellSurface FixedU.Marginal
open Outside (lossCoeff)

set_option maxHeartbeats 3500000 in
/-- Cubic mesh gain with a shared cube budget and a fee for the mean interior volume.
The zero layer allowance is the one supplied by `FromZero.Patch.cubic_bracket_zero`. -/
theorem mesh_gain_fee :
    ∃ B H C C₃ C₄ R₀ : ℝ,
    0 < B ∧ 0 < H ∧ 0 < C ∧ 0 < C₃ ∧ 0 < C₄ ∧ 1 ≤ R₀ ∧
    ∀ {L p N : ℕ} [NeZero L] [NeZero N] (G : Layout .d3 L) (W : Window)
      {U b c₅ cT cp c₀ w η Cr C₂ C₁ Cw τ μ ε δ δ₁ δ₂ Bcut k : ℝ},
    let R := polaronR .d3 U
    let l := Exterior.side R
    let s₁ := (G.q:ℝ)/R
    ∀ (_hu : 0 < U) (hτ : 0 < τ) (hq : 2 ≤ G.q) (hp : CellParams L p l)
      (K : Cells .d3 L R w),
    R₀ ≤ R → 20*(2*l+2) ≤ L → 1 ≤ w → 42*w*R ≤ (G.q:ℝ) →
    Exterior.Geometry R w G.q l N → standard G U → b ∈ Set.Ioo (0:ℝ) (1/8) →
    0 < η → 2*η ≤ b → 0 ≤ C₁ → 1 ≤ C₂ → 0 ≤ Cw → 0 < cT → 0 < cp → 0 < c₀ →
    0 ≤ ε → 0 ≤ δ → δ ≤ 1/2 → (1-δ)*ε ≤ δ/4 → 0 < Bcut →
    0 ≤ δ₁ → δ₁ ≤ b → 0 ≤ δ₂ →
    G.GainRates U b C₂ C cp cT c₀ δ₁ δ₂ (priceSlack .d3 b (gainConstant cT cp)/16) →
    C₁*(1+B) * (1/w+b) ≤ priceTarget .d3 b (gainConstant cT cp)/2 →
    C₁*H*3^Dim.d3.toNat+Cw ≤ k/2 →
    lossCoeff .d3 C₃ C₄ (C₂+1) R τ l N ≤ rhoStarConst .d3 * δ₁ →
    Exterior.factor w η * (lossCoeff .d3 C₃ C₄ (C₂+1) R τ l N * s₁^3) ≤ δ₂ →
    (∃ A₀, CubeBudget G.grid W (fun _ : Unit => K) μ η C₂ b cT cp c₀ 0 A₀ ∧
      ∀ O, IsGridUnion (cornerTorusGrid .d3 L G.q) O →
        let π := Exterior.law hq p l O
        SurfaceLaw .d3 R w 10 G.q O π → ∀ p,
          OneDrop.Uniform.FeeReplacement (OneDrop.Uniform.cubeFee G.q cT A₀) W K μ η C₁ C₂ Cw ε
            (Bcut / OneDrop.Torus.ell .d3 U L * π.complRegion.mean (fun I => WeakExchange.vol .d3 R Iᶜ))
            G.q O π.complRegion p) →
    LayerSpend G.M (G.scale U 0) U R (bulkRate Cr μ δ R (G.scale U 0) l)
      (changeRate Cr (G.scale U 0)) (hotFactor .d3 C C₂) (FromZero.unitPrice .d3 b (gainConstant cT cp))
      (priceSlack .d3 b (gainConstant cT cp)/16) →
    LayerBounds G W U b c₅ C₂ Cr μ δ τ (priceSlack .d3 b (gainConstant cT cp)/16) 0 hq hp →
    CollarGainFee G U b c₅ (gainConstant cT cp) k (earningRate cT c₀)
      (OneDrop.Boundary.rate .d3 Bcut) C₂ τ μ δ η W hq hp hτ K := by
  obtain ⟨B,H,hB,hH,hcollar⟩ := collar_fee
  obtain ⟨C,R₁,hC,hR₁,hocc⟩ := Heat.occupation_enlarged_eps .d3 zero_lt_one
  obtain ⟨C₃,C₄,R₂,hC₃,hC₄,hR₂,hloss⟩ := spin_bounds
  refine ⟨B,H,C,C₃,C₄,max R₁ R₂,hB,hH,hC,hC₃,hC₄,hR₁.trans (le_max_left _ _),?_⟩
  intro L p N inst instN G W U b c₅ cT cp c₀ w η Cr C₂ C₁ Cw τ μ ε δ δ₁ δ₂ Bcut k
    R l s₁ hu hτ hq hp K hbig hL hw h42 hgeo hstd hb hη hηb h₁ h₂ hwc hcT hcp hc₀
    hε hd hd' he hBcut hd₁ hd₁' hd₂ hrates hlead htail hl₁ hl₂ hbudget hsp hbound
  have hr₁ := (le_max_left _ _).trans hbig
  have hr₂ := (le_max_right _ _).trans hbig
  have hr := zero_lt_one.trans_le (hR₁.trans hr₁)
  have hw' := zero_lt_one.trans_le hw
  have hv : 42*w ≤ s₁ := (le_div_iff₀ hr).mpr h42
  have hwidth : 1 ≤ s₁ := by linarith only [hv,hw]
  have h4 : 4*R ≤ (G.q:ℝ) := by linarith only [h42,le_mul_of_one_le_left hr.le hw,hr]
  have h21 : 21*w*R ≤ (G.q:ℝ) := (le_add_of_nonneg_right (Nat.cast_nonneg _)).trans hgeo.loop
  obtain ⟨A₀,hA,hrep⟩ := hbudget
  intro m hm s hs ψ hψ ho hn t B₀ f n P hP g hg F T hT R' v z r h10 hM π
  have hF : nsq F = 1 := register_unit P hg
  let β := recordBeta v hτ G.q K η F
  have hβ := recordBeta_nonneg v hτ G.q K η F
  have htrace := hloss G t hp F hgeo.read hgeo.pos hL hτ hr₂ hwidth
    hgeo.loop hF hw hη hl₁ hl₂ hT
  have hz (a) : 0 ≤ z a := (G.profile_bounds hr hβ a).1
  have hocc' (a) (ha : a ∈ corners .d3 L G.q) :
      occupation .d3 (enlarged .d3 L G.q a) F ≤
        Heat.fiveEnergy .d3 R G.q F a + C * G.scale U 0^3 := by
    have h := hocc (by omega : 3 ≤ L) G.grid hr₁ hwidth ha F
    rw [hF,mul_one,one_mul] at h
    rw [G.base_scale_eq]
    exact h
  let O := inside G s r
  have hπ : SurfaceLaw .d3 R w 10 G.q O π := by
    unfold π O
    rw [inside_eq]
    exact Exterior.shape G.grid hp hgeo.fine hgeo.surface (FromZero.Leaf.phase G s) r
  have hf := G.boundary_full hu hstd hb hs ho hm hψ hn t
    (original_matches (S := T) hn hP hg hT.positions) h10 hM
  have hgrid : IsGridUnion (cornerTorusGrid .d3 L G.q) O := by
    unfold O
    rw [inside_eq]
    exact cornerTorusGrid_isGridUnion .d3 G.grid.divides
      (show outerCorners .d3 L G.q (FromZero.Leaf.phase G s) r ⊆ corners .d3 L G.q
        from Finset.filter_subset _ _)
  have hnear : ∀ I, 0 < π.weight I → NearDense G s r I :=
    fun _ hi => snapped_near hp hgeo.fine hi
  let ξ := Bcut / OneDrop.Torus.ell .d3 U L * π.complRegion.mean (fun I => WeakExchange.vol .d3 R Iᶜ)
  have hξ : ξ ∈ Set.Icc (0:ℝ) (OneDrop.Boundary.rate .d3 Bcut * m / OneDrop.Torus.ell .d3 U L) :=
    OneDrop.Boundary.mean_fee hBcut hu hstd hb hs hm hψ hn ho h10 π hnear
  have htrial := hcollar (Y := OneDrop.Uniform.cubeFee G.q cT A₀) (ξ := ξ) G F t π
    hr hw h42 hb.1.le hη.le (by linarith only [hηb,hη]) hd₁'
    h₁ hwc hε h10 hM hβ hf htrace (fun i => hrep O hgrid hπ _)
  have hfee := collar_nonneg (T := boundaryCubes G s r) hw' hb.1
    (zero_lt_one.trans_le hwidth) (mul_nonneg h₁ (by positivity : 0 ≤ 1+B))
    (by positivity : 0 ≤ C₁*H*3^Dim.d3.toNat + Cw) hz
  have hprice := G.physical_fee_gain hu hb hstd h₂ hC.le hw' h4 h21 h10 hM hp hτ
    (π := π) hnear hcT hcp hc₀ hd hd' he hξ.1 hfee hd₁ hd₂ hrates hm hψ hs ho hn t
    hP hg hA hT hβ htrace hocc' htrial
  have hfee' := collar_le (r := r) G s hu hlead htail z hz
  have halpha : 0 < gainConstant cT cp := by unfold gainConstant; positivity
  obtain ⟨hhot,hraw⟩ := hbound h10 hM hs hm hψ ho hn t hP hg
  have hlayer := collar_at_radius (x := 0) (γ := earningRate cT c₀) hu hstd hb hs hm hψ ho hn h10 hM
    (zero_lt_one.trans_le h₂) halpha hP hg hw' hp hπ z Cr
    (chargePrice G s r U (priceTarget .d3 b (gainConstant cT cp)) k z / 2 + ξ)
    (fun a ha => hocc (by omega : 3 ≤ L) G.grid hr₁ hwidth ha F) hsp hhot hraw
  refine (hlayer ?_).trans ?_
  · have hsl := slack_pos .d3 hb.1 halpha
    have hpath := mul_nonneg hsl.le (costs_nonneg G hu b c₅ s ψ).2.1
    rw [zero_div, zero_mul, add_zero,
      show chargePrice G s r U (priceTarget .d3 b (gainConstant cT cp)) k z / 2 =
        chargePrice G s r U (priceTarget .d3 b (gainConstant cT cp)/2) (k/2) z by
          unfold chargePrice
          ring]
    dsimp only [s₁,R,R',l,π,F,z,v,B₀] at hprice hfee' ⊢
    linarith only [hprice,hfee',hpath]
  · rw [zero_div, zero_mul, add_zero, ← add_assoc _ _ ξ, add_right_comm _ ξ]
    exact add_le_add le_rfl hξ.2

end ExactHubbard.Layout

#print axioms ExactHubbard.Layout.mesh_gain_fee
