-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.FeeTrials
public import OneDrop.FeeGain
public import OneDrop.LocalFee
public import FromZero.PlaneMesh
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Layout
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

open FromZero FromZero.Leaf FromZero.Patch FromZero.Labels
open HubbardCoexistence.Phys Join Restore Coherent Absorb CellSurface Coherent.PlanarCost
open SquareTJ SquareTJ.Statements2D SquareTJ.PlanarZ
open SquareTJ.NoReadLaw2D SquareTJ.ReductionStep1_2D
open FixedU.Marginal

variable {L : ℕ} [NeZero L] (G : Layout .d2 L) {w : ℝ}

/-- The planar mesh bound with error proportional to the sector charge divided
by the rescaled side length. -/
def PlanarMeshFee (W : Window) (C₁ Cw C₂ U b c c₅ η μ δ τ x k γ : ℝ)
    (hq : 2 ≤ G.q) (p p₁ l l₁ : ℕ) [NeZero p] [NeZero p₁]
    (D : Cells .d2 L (polaronR .d2 U) w) : Prop :=
  ∀ h ≤ torusSites .d2 L, ∀ s ∈ FromZero.Labels.leaves G, ∀ ψ ∈ sectorH .d2 L h,
    Supported G U b c₅ s ψ → ∀ hn : ‖ψ‖ = 1, ∀ t : Draw .d2 G.q,
  ∀ {n : ℕ} {P : Recorded .d2 L n} {g : TJConf (V .d2 L) → ℝ},
  (filled (voidSide G s t) (pureState (d := .d2) ψ hn)).RecordedBy P →
  IsLocalGauge (torusGraph 2 L) g →
  ∃ z : V .d2 L → ℝ, (∀ a, 0 ≤ z a) ∧ (∀ a ∈ eligible G s, z a ≤ 2 * G.scale U 0 ^ 2) ∧
    ∀ r : ℕ, 10 ≤ r → r+10 ≤ G.M →
    let R := polaronR .d2 U
    let O := inside G s r
    let π := Exterior.law hq p l O
    let B := voidSide G s t
    let F := family P g
    9 * FromZero.unitPrice .d2 b c * area G U s ψ +
      γ * (∑ a ∈ earns G s r, z a) +
      PlanarCost.interfaceCost p p₁ l l₁ G.q W D C₁ Cw C₂ b τ η O F ≤
    G.planeBill s r p p₁ l l₁ W R μ δ τ C₂ π B F +
      chargePrice G s r U (priceTarget .d2 b c) k z +
      priceSlack .d2 b c / 16 * pairs G U s ψ + x * h / OneDrop.Torus.ell .d2 U L

set_option maxHeartbeats 2700000 in
/-- The planar mesh estimate with a common cube budget for all exterior laws.
The cut fee is bounded separately at each radius for the same profile. -/
theorem planar_mesh_fee :
    ∃ B H B' H' C R₀ : ℝ,
    0 < B ∧ 0 < H ∧ 0 < B' ∧ 0 < H' ∧ 0 < C ∧ 1 ≤ R₀ ∧
    ∀ {L p p₁ l l₁ : ℕ} [NeZero L] [NeZero p] [NeZero p₁] (G : Layout .d2 L) (W : Window)
      {U b c₅ cT cp c₀ w η C₂ C₁ Cw A M τ μ ε δ δ₁ δ₂ Bcut k m : ℝ},
    let R := polaronR .d2 U
    let s₁ := (G.q:ℝ)/R
    ∀ (_hu : 0 < U) (hq : 2 ≤ G.q) (K : Cells .d2 L R w),
    LayerConditions L p p₁ l l₁ G.q W R w m μ δ τ → R₀ ≤ R → 1 ≤ w → 1000*w ≤ s₁ →
    (l:ℝ) ≤ R → (l₁:ℝ) ≤ R → standard G U → b ∈ Set.Ioo (0:ℝ) (1/8) →
    0 < η → 2*η ≤ b → 0 ≤ C₁ → 1 ≤ C₂ → 0 ≤ Cw → 1 ≤ A → 0 ≤ M → 0 < cT → 0 < cp → 0 < c₀ →
    0 ≤ ε → (1-δ)*ε ≤ δ/4 → 0 < Bcut →
    0 ≤ δ₁ → δ₁ ≤ b → 0 ≤ δ₂ →
    G.PlaneRates U b C₂ C cp cT c₀ δ₁ δ₂ (priceSlack .d2 b (planeGainConstant cT cp)/16) →
    planarLeading B B' C₁ A * (1/w+b) ≤ priceTarget .d2 b (planeGainConstant cT cp) →
    planarTail H H' C₁ Cw A M ≤ k →
    traceRate l l₁ R τ (C₂+1) ≤ rhoStarConst .d2 * δ₁ →
    PlanarCost.lossCoeff w η * (traceRate l l₁ R τ (C₂+1) * s₁^2) ≤ δ₂ →
    (∃ A₀, CubeBudget G.grid W (fun _ : Unit => K) μ η C₂ b cT cp c₀ 0 A₀ ∧
      ∀ O, IsGridUnion (cornerTorusGrid .d2 L G.q) O →
        let π := Exterior.law hq p l O
        SurfaceLaw .d2 R w 10 G.q O π → ∀ p,
          OneDrop.Uniform.FeeReplacement (OneDrop.Uniform.cubeFee G.q cT A₀)
            W K μ η C₁ C₂ Cw ε
            (Bcut / OneDrop.Torus.ell .d2 U L * π.complRegion.mean (fun I => WeakExchange.vol .d2 R Iᶜ))
            G.q O π.complRegion p) →
    G.PlanarMeshFee W A M C₂ U b (planeGainConstant cT cp) c₅ η μ δ τ
      (OneDrop.Boundary.rate .d2 Bcut) k (planeEarningRate cT c₀) hq p p₁ l l₁ K := by
  obtain ⟨B,H,hB,hH,hcollar⟩ := planar_collar_fee
  obtain ⟨B',H',hB',hH',hfirst⟩ := planar_interface
  obtain ⟨C,R₀,hC,hR₀,hocc⟩ := Heat.occupation_enlarged_eps .d2 zero_lt_one
  refine ⟨B,H,B',H',C,R₀,hB,hH,hB',hH',hC,hR₀,?_⟩
  intro L p p₁ l l₁ inst ip ip₁ G W U b c₅ cT cp c₀ w η C₂ C₁ Cw A M τ μ ε δ δ₁ δ₂ Bcut k m
    R s₁ hu hq K hc hbig hw h1000 hl hl₁ hstd hb hη hηb h₁ h₂ hwc hA hM hcT hcp hc₀
    hε he hBcut hd₁ hd₁' hd₂ hrates hlead htail hloss hloss' hbudget
  have hR := hR₀.trans hbig
  have hr := zero_lt_one.trans_le hR
  have hw' := zero_lt_one.trans_le hw
  have h42 : 42*w*R ≤ (G.q:ℝ) := (le_div_iff₀ hr).mp (by linarith only [h1000,hw])
  have hwidth : 10 ≤ s₁ := by linarith only [h1000,hw]
  have hw3 : w ≤ 3*s₁ := by linarith only [h1000,hw]
  have h4 : 4*R ≤ (G.q:ℝ) := by linarith only [h42,le_mul_of_one_le_left hr.le hw,hr]
  have h21 : 21*w*R ≤ (G.q:ℝ) := by linarith only [h42,mul_pos hw' hr]
  obtain ⟨A₀,hA₀,hrep⟩ := hbudget
  intro j hj s hs ψ hψ ho hn t n P g hP hg
  let Z := (voidSide G s t)ᶜ
  let F := family P g
  have hF : nsq F = 1 := register_unit P hg
  obtain ⟨T,hT⟩ := spin_sample p p₁ l l₁ G.q hF Z K W μ δ τ η
  let β := planeBeta T K η G.q
  have hβ := planeBeta_nonneg T K η G.q
  let e := familyExcess p₁ l₁ G.q W R F
  have hep := familyExcess_nonneg p₁ l₁ G.q W R F
  have htrace := G.planar_trace t hc hR hw hη h1000 hl hl₁ hloss hloss' hT
  let z := G.planeProfile K W η C₂ F (β+e) T Z
  have hz (a) : z a ∈ Set.Icc (0:ℝ) (2*s₁^2) :=
    G.planar_profile_bounds hr (β := β+e) (fun y => add_nonneg (hβ y) (hep y)) a
  have hocc' (a) (ha : a ∈ corners .d2 L G.q) :
      occupation .d2 (enlarged .d2 L G.q a) F ≤
        Heat.fiveEnergy .d2 R G.q F a + C * G.scale U 0^2 := by
    have h := hocc (le_trans (by decide : 3 ≤ 4) hc.even.1) G.grid hbig
      (by linarith only [hwidth] : 1 ≤ s₁) ha F
    rw [hF,mul_one,one_mul] at h
    rw [G.plane_base_scale_eq]
    exact h
  refine ⟨z,fun a => (hz a).1,fun a _ => by rw [G.plane_base_scale_eq]; exact (hz a).2,?_⟩
  intro r h10 hfit
  let O := inside G s r
  let π := Exterior.law hq p l O
  have hπ : SurfaceLaw .d2 R w 10 G.q O π := by
    unfold π O
    rw [inside_eq]
    exact Exterior.shape G.grid hc.small hc.geometry.fine_small hc.geometry.surface (FromZero.Leaf.phase G s) r
  have hnear : ∀ I, 0 < π.weight I → NearDense G s r I :=
    fun _ hi => snapped_near hc.small hc.geometry.fine_small hi
  have hcut := OneDrop.Boundary.mean_fee hBcut hu hstd hb hs hj hψ hn ho h10 π hnear
  have hf := G.planar_boundary_full hu hstd hb hs ho hj hψ hn t (original_matches (S := T) hn hP hg hT.positions) h10 hfit
  have hgrid : IsGridUnion (cornerTorusGrid .d2 L G.q) O := by
    unfold O
    rw [inside_eq]
    exact cornerTorusGrid_isGridUnion .d2 G.grid.divides
      (show outerCorners .d2 L G.q (FromZero.Leaf.phase G s) r ⊆ corners .d2 L G.q from Finset.filter_subset _ _)
  have htrial := hcollar G F t π hr hw h42 hb.1.le hη.le (by linarith only [hηb,hη]) hd₁'
    h₁ hwc hε h10 hfit e hep hβ hf htrace (fun i => hrep O hgrid hπ _)
  have hcost := hfirst (C₂ := C₂) G hT hf hr hw hw3 hb.1.le hη hηb hA hM
  have hfee := G.planar_collar_nonnegative hw' hb.1 hr (mul_nonneg h₁ (by positivity : 0 ≤ 1+B))
    (by positivity : 0 ≤ C₁*H*3^Dim.d2.toNat + Cw) (fun a => (hz a).1) (boundaryCubes G s r)
  have hprice := G.plane_physical_fee_gain hu hb hstd h₂ hC.le hw' h4 h21 h10 hfit
    (π := π) hnear hcT hcp hc₀
    hc.tolerance.1.le hc.tolerance.2 he hcut.1 hfee hd₁ hd₂ hrates hj hψ hs ho hn t hP hg
    hA₀ hT hβ e hep htrace hocc' htrial
  unfold planarLeading at hlead
  unfold planarTail at htail
  exact add_plane_prices (hprice.trans (add_le_add le_rfl hcut.2)) hcost
    (planar_cost_pair (r := r) G s hu z (fun a => (hz a).1) hlead htail)

end ExactHubbard.Layout

#print axioms ExactHubbard.Layout.PlanarMeshFee
#print axioms ExactHubbard.Layout.planar_mesh_fee
