-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.CubicComponent
public import OneDrop.CubicZero
public import FromZero.FineRecord
public import FromZero.CubicReduction
public import FromZero.CubicBracket
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero.Patch
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard ExactHubbard.Coherent
open HubbardCoexistence.Phys HubbardCoexistence.Phys.Plaquette
open WeakExchange.Outside (siteCorner extProfile nonVoidZone extNonVoidCubes cubeWeight
  weightedKinetic weightedOccupation unifSiteLaw)
open scoped Classical

section
open WeakExchange.Flex ExactHubbard.Join ExactHubbard.Restore
open MeasureTheory HubbardDoping HubbardDoping.Spin HubbardDoping.Body
open scoped InnerProductSpace Matrix ComplexConjugate

set_option maxHeartbeats 2000000 in
/-- Sum the exact finite reduction over the coordinates of the recorded family.
The occupation term counts actual vacancies in the surface cubes. -/
theorem fine_record_zero :
    ∃ C_red : ℝ, 0 < C_red ∧
      ∀ (q l N_read : ℕ) [NeZero N_read] (W : Window)
        {J b R m μ δ δ' τ₀ A C_II C_φ C_ψ : ℝ},
        1 / 2 ≤ W.α →
        2 ≤ N_read → 1 ≤ l → 2 * l ≤ q →
        (loopLen 3 (2 * l) : ℝ) ≤ (q : ℝ) →
        0 < J → R = polaronR .d3 (4 / J) → (W.s : ℝ) ≤ R →
        0 < δ → δ ≤ 1 → 0 < δ' → δ' ≤ 1 → 0 < τ₀ →
        Reading.readBondConst .d3 δ' τ₀ ≤ (1 + 1 / δ') * 32 * (N_read : ℝ) ^ 2 →
        0 ≤ A → 0 ≤ C_II → 0 ≤ C_φ → 0 ≤ C_ψ →
        |m - R ^ 2 * μ| ≤ δ' →
        (1 - δ / 2) * (1 + C_red * (1 + C_II) * δ' +
            (C_red / (δ' * τ₀)) * ((l : ℝ) / (W.s : ℝ)) ^ 2) +
          |R ^ 2 * μ| * (C_red / τ₀) * ((l : ℝ) / R) ^ 2 ≤ 1 - δ' →
        τ₀ + 1 / (N_read : ℝ) + 1 / (l : ℝ) + (l : ℝ) / (q : ℝ) +
          (1 + C_II) * δ' +
          ((1 + C_II) / δ') * (R ^ 2 * (N_read : ℝ) ^ 2 / (l : ℝ) ^ 6) +
          (1 + |R ^ 2 * μ|) * (1 / (δ' * τ₀ * (N_read : ℝ))) * (R / (W.s : ℝ)) ^ 2 +
          (1 + |R ^ 2 * μ|) * (1 / (δ' * τ₀)) * (R / (W.s : ℝ)) ^ 2 *
            ((l : ℝ) ^ 4 * (1 + C_φ + C_ψ) ^ 2 / (q : ℝ) ^ 2) ≤ δ →
        ∀ L : ℕ, q ≤ L → 20 * (2 * l + 2) ≤ L →
        ∀ [NeZero L] [Mesh] (D : Grid .d3 L q) {u : Sites .d3 L → Kind} (B : Region .d3 L),
        Bᶜ ⊆ nonVoidZone .d3 L q u →
          SpinLabelOneBodyFixedShift L l W R δ' C_II (loopLen 3 (2 * l) : ℝ) ((C_φ + C_ψ) / (q : ℝ)) →
          ∀ (π : Law (Region .d3 L))
            (ψ ψt : Sites .d3 L → ℝ) (hψ : ∀ x, ψ x ∈ Set.Icc (0 : ℝ) 1),
          (∀ x, ψ x ^ 2 + ψt x ^ 2 = 1) →
          (∀ x, ψt x ≠ 0 → extProfile π x = 1) →
          ∀ (S₂ : Finset (Sites .d3 L)), S₂ ⊆ corners .d3 L q →
          (∀ I, 0 < π.weight I →
            (∀ x ∈ rim .d3 (I ∪ B) ∪ rim .d3 (I ∪ B)ᶜ, siteCorner q x ∈ S₂) ∧
            (∀ z ∈ S₂, ∀ j, ((planes .d3 (I ∪ B) (cube q z) j).card : ℝ) ≤ A)) →
          (∀ x, x ∉ S₂.biUnion (cube q) →
            (∀ y, (torusGraph Dim.d3.toNat L).Adj x y →
              extProfile π y = extProfile π x ∧ ψ y = ψ x ∧ ψt y = ψt x) ∧
            (∀ a : Fin Dim.d3.toNat, ∀ t : ℕ, t < W.stop →
              extProfile π (x + (Pi.single a (t : ZMod L) : Sites .d3 L)) = extProfile π x ∧
              extProfile π (x - (Pi.single a (t : ZMod L) : Sites .d3 L)) = extProfile π x)) →
          (∀ x ∈ S₂.biUnion (cube q), ∀ y, (torusGraph Dim.d3.toNat L).Adj x y →
            |extProfile π y - extProfile π x| ≤ C_φ / (q : ℝ)) →
          (∀ x ∈ S₂.biUnion (cube q),
            |∑ y ∈ Finset.univ.filter (fun y => (torusGraph Dim.d3.toNat L).Adj x y),
              (extProfile π y ^ 2 - extProfile π x ^ 2)| ≤ C_φ / (q : ℝ) ^ 2) →
          (∀ z : Sites .d3 L, ∀ a : Fin Dim.d3.toNat,
            |extProfile π (z + (Pi.single a 1 : Sites .d3 L)) ^ 2 +
              extProfile π (z - (Pi.single a 1 : Sites .d3 L)) ^ 2 -
              2 * extProfile π z ^ 2| ≤ C_φ / (q : ℝ) ^ 2) →
          (∀ x ∈ S₂.biUnion (cube q), ∀ y, (torusGraph Dim.d3.toNat L).Adj x y →
            |ψ y - ψ x| ≤ C_ψ / (q : ℝ) ∧ |ψt y - ψt x| ≤ C_ψ / (q : ℝ)) →
          ∀ {n : ℕ} {U : ℝ} {r : Recorded .d3 L n} {f : Ensemble .d3 L}
            {g : TJConf (V .d3 L) → ℝ},
          4 ≤ L → 0 < U → R = polaronR .d3 U → f.RecordedBy r →
          IsLocalGauge (torusGraph 3 L) g →
          (∀ I, 0 < π.weight I → Gap (d := .d3) I B) →
          (∀ x ∈ B, f.avg (emptyOp x) = 0) →
          let F := family r g
          (∀ η, F η ≠ 0 → ∀ a ∈ corners .d3 L q, D.fits J b (u a) a (holes η)) →
          π.mean (fun I =>
            mixedMean l τ₀ (unifSiteLaw .d3 L) Bᶜ (coord F) (fun v s ω =>
              reducedPrice W R μ δ Iᶜ ψ hψ (mixedPairObs l τ₀ Bᶜ (coord F) v s ω))) +
            weightedKinetic .d3 R ψt F - m * weightedOccupation ψt F -
            C_red * (1 + |R ^ 2 * μ|) * δ * ((q : ℝ) / R) ^ 3 *
              cubeWeight D J (normShadow F) (extNonVoidCubes .d3 L q π u) -
            C_red * A * ((l : ℝ) / R) * ((q : ℝ) / R)^2 * cubeWeight D J (normShadow F) S₂ -
            C_red * (1 + C_φ + C_φ ^ 2 + C_ψ ^ 2) * ((q : ℝ) / R) *
              (f.avg (localVacancies (S₂.biUnion (cube q))) /
                (8 * rhoStarConst .d3 * ((q:ℝ)/R)^3)) ≤
          π.mean (fun I => projectedEnergy r U (exchangeDensity 3) m (I ∪ B)ᶜ +
            (boundary .d3 L (I ∪ B)).card / R^3) := by
  obtain ⟨C,hC,hred⟩ := Flex.occupied_reduction_zero Flex.mask_exchange_zero
  refine ⟨C,hC,?_⟩
  intro q l N _ W J b R m μ δ δ' τ A CII Cφ Cψ hα hN hl hlq hloop hJ hr hs
    hδ hδ1 he he1 hτ hbond hA hII hφ hψ hsl hk hc
    L hqL h20 inst mesh D u B hb htest π ψ ψt hψ' hpart hsupp S₂ hS₂ hsurf hloc hlip hlap hd2
    hψlip n U r f g _hL hu hR hr' hg hgap hzero F hfits
  have hz (i) (x) (hx : Exclusion.siteWt (coord F i) x ≠ 0) : x ∈ Bᶜ :=
    Finset.mem_compl.mpr fun hmem => hx (register_zero hr' hg (hzero x hmem) i)
  have hf (i) (η) (hη : coord F i η ≠ 0) : F η ≠ 0 := by
    intro heq
    apply hη
    simp [coord,heq]
  have h₁ := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    hred L q l N D W B hb hα hN hl hlq hqL h20 hloop hJ hr hs hδ hδ1 he he1 hτ hbond
      hA hII hφ hψ htest hsl hk hc π ψ ψt hψ' hpart hsupp S₂ hS₂ hsurf hloc hlip hlap hd2 hψlip
      (hz i) (fun η hη => hfits η (hf i η hη))
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,
    weight_kinetic,weight_occupation,sum_weight] at h₁
  have ho : (∑ i, occupiedWeight q R S₂ (coord F i)) = _ := sum_occupied hr' hg q R S₂
  rw [ho] at h₁
  have heq : π.mean (fun I =>
      mixedMean l τ (unifSiteLaw .d3 L) Bᶜ (coord F) (fun v s ω =>
        reducedPrice W R μ δ Iᶜ ψ hψ' (mixedPairObs l τ Bᶜ (coord F) v s ω))) =
      ∑ i, π.mean (fun I => Flex.labelMean .d3 L l τ (unifSiteLaw .d3 L) Bᶜ (coord F i)
        (scalarPrice l τ W R μ δ Bᶜ Iᶜ ψ hψ' (coord F i))) := by
    simp_rw [mixed_price_eq,Law.mean_sum]
  rw [heq]
  refine h₁.trans ?_
  rw [← Law.mean_sum]
  refine π.mean_le fun I hi => ?_
  rw [hR]
  exact active_register hu hr' hg (hgap I hi) hzero m

#print axioms fine_record_zero

end

open Labels Leaf Absorb CellSurface Restore
open Exterior (smallCosts smallKinetic)

set_option maxHeartbeats 2600000 in
/-- Apply the finite recorded estimate to the hot core and the snapped
exterior. Only the regional and change-set costs remain. -/
theorem cubic_layer_zero :
    ∃ C : ℝ, 0 < C ∧ ∀ {q l N : ℕ} [NeZero N] (W : Window)
      {U b R m μ δ δ' τ CII : ℝ},
      1/2 ≤ W.α → 2 ≤ N → 1 ≤ l → 8*l ≤ q →
      (loopLen 3 (2*l) : ℝ) ≤ q → W.stop ≤ q →
      0 < U → 0 < b → R = polaronR .d3 U → (W.s : ℝ) ≤ R →
      0 < δ → δ ≤ 1 → 0 < δ' → δ' ≤ 1 → 0 < τ →
      Reading.readBondConst .d3 δ' τ ≤ (1 + 1 / δ') * 32 * (N:ℝ)^2 →
      0 ≤ CII → |m - R^2*μ| ≤ δ' →
      smallKinetic C CII δ δ' τ R μ l W → smallCosts CII δ δ' τ R μ q l N W →
      ∀ L : ℕ, q ≤ L → 20 * (2 * l + 2) ≤ L →
      ∀ [NeZero L] [Flex.Mesh] (G : Layout .d3 L),
        G.q = q → Flex.SpinLabelOneBodyFixedShift L l W R δ' CII (loopLen 3 (2*l) : ℝ) ((1800+4)/(q:ℝ)) →
        ∀ {p n r : ℕ} {w C₂ : ℝ} {s : G.Record} {ψ : Vec .d3 L}
          {P : Recorded .d3 L n} {g : TJConf (V .d3 L) → ℝ},
        CellParams L p l → 0 < w → 10*w*R + 6*(l:ℝ) ≤ G.q → 0 < C₂ →
        ∀ (hq : 2 ≤ G.q), 10 ≤ r → r+10 ≤ G.M → standard G U → ∀ hn : ‖ψ‖ = 1, ∀ t : Draw .d3 G.q,
        (filled (voidSide G s t) (pureState (d := .d3) ψ hn)).RecordedBy P →
        IsLocalGauge (torusGraph 3 L) g →
        let π := Exterior.law hq p l (inside G s r)
        let B := voidSide G s t
        let f := filled B (pureState (d := .d3) ψ hn)
        let F := family P g
        let A := Heat.hotCore .d3 L G.q G.M R C₂ (phase G s) F r
        let ψt := psiTildeHot G.q A
        π.mean (layerBill G W l R μ δ τ B F A) +
          weightedKinetic .d3 R ψt F - m * weightedOccupation ψt F ≤
        π.mean (fun I => projectedEnergy P U (exchangeDensity 3) m (I ∪ B)ᶜ +
          (boundary .d3 L (I ∪ B)).card / R^3) +
        (C * (1+|R^2*μ|)*δ*((G.q:ℝ)/R)^3 + C * 12 * ((l:ℝ)/R) * ((G.q:ℝ)/R)^2) *
          regionCost G s U ψ hn f +
        C * (1+1800+1800^2+4^2) * ((G.q:ℝ)/R) *
          (f.avg (localVacancies ((changesAt G s r U C₂ F).biUnion (cube G.q))) /
            (8*rhoStarConst .d3*((G.q:ℝ)/R)^3)) := by
  obtain ⟨C,hC,hred⟩ := fine_record_zero
  refine ⟨C,hC,?_⟩
  intro q l N _ W U b R m μ δ δ' τ CII hα hN hl hlq hloop hst hU hb hRJ hsR hδ hδ1
    hd hd1 ht hbond hII hsl hkin hcost
  have hR : 0 < R := hRJ.symm ▸ polaronR_pos .d3 hU
  have he : R = polaronR .d3 (4/exchangeJ U) := by rw [hRJ,exchangeJ,div_div_eq_mul_div]; congr 1; ring
  have ha := hred q l N W (b := b) (A := 12) (C_φ := 1800) (C_ψ := 4)
    hα hN hl (by omega) hloop (by unfold exchangeJ; positivity) he hsR hδ hδ1 hd hd1 ht hbond
    (by norm_num) hII (by norm_num) (by norm_num) hsl hkin hcost
  intro L hqL h20
  have h4 : 4 ≤ L := by omega
  intro inst mesh G hq' hfix p n r w C₂ s ψ P g hp hw hcoll h₂ hq hr hrM hstandard hn t
    hP hg π B f F A ψt
  subst q
  let O := inside G s r
  let v := phase G s
  let T := changesAt G s r U C₂ F
  have hshape : SurfaceLaw .d3 R w 10 G.q O π := by
    unfold π O
    rw [inside_eq]
    exact Exterior.shape G.grid hp hlq hcoll v r
  have hloc := fun I (hi : 0 < π.weight I) => snapped_near hp hlq hi
  have hsup := Heat.profile_hot (R := R) (M := G.M) (C₂ := C₂) (f := F) (r := r)
    (u := v) G.grid (by omega) (π := π) (fun I hi => by
      rw [← inside_eq]; exact (hloc I hi).1)
  have hsub : T ⊆ nearCubes G s := changes_near hU h₂ hP hg hr hrM
  have hc : T ⊆ corners .d3 L G.q := by
    rw [← base_corners]; exact hsub.trans (Finset.filter_subset _ _)
  have hzone : collarBoundary .d3 G.q O ∪ Heat.hotZone .d3 L G.q G.M R C₂ v F r ⊆ T := by
    unfold T changesAt
    rw [← hRJ]
    exact Finset.union_subset_union Finset.subset_union_left (Finset.Subset.refl _)
  obtain ⟨_,hlip,haxis,hlap⟩ := Quartic.section8_profile (by omega : 3 ≤ L) hq p l O
  have hprofile := Heat.support_split G.grid (by omega) hw hR hshape hst G.M r C₂ v F
  have hz (x) (hx : x ∈ B) : f.avg (emptyOp x) = 0 := filled_empty _ hx
  have hx := ha L hqL h20 G.grid (u := activeKind G B) B (active_cover G B) hfix π
    (psiHot G.q A) ψt (psiHot_mem_Icc G.q A) (psiHot_sq_add_psiTildeHot_sq G.q A) hsup
    T hc (fun I hi => ⟨fun x hx => Finset.mem_union_left _ (two_rims t hw hR hshape hi x hx),
      fun z _ j => (two_planes t hshape hi z j).trans (by norm_num)⟩)
    (fun x hx => hprofile x (fun hh => hx (Finset.biUnion_subset_biUnion_of_subset_left (cube G.q) hzone hh)))
    (fun x _ y h => (hlip x y h).trans (div_le_div_of_nonneg_right (by norm_num) (by positivity)))
    (fun x _ => (hlap x).trans (div_le_div_of_nonneg_right (by norm_num [Dim.toNat]) (by positivity)))
    (fun z a => (haxis z a).trans (div_le_div_of_nonneg_right (by norm_num) (by positivity)))
    (fun _ _ _ h => psiHot_lipschitz G.grid.positive A h.symm)
    h4 hU hRJ hP hg (fun I hi => void_gap (hloc I hi) hr t) hz (active_fits G hP hg hb)
  have hcost' {S : SetOfSites .d3 L} (hS : S ⊆ nearCubes G s) :
      Outside.cubeWeight G.grid (exchangeJ U) (normShadow F) S ≤ regionCost G s U ψ hn f :=
    (active_mass hU hS hP hg).trans (add_le_add (near_count hU hstandard hn hS) le_rfl)
  have h₁ := mul_le_mul_of_nonneg_left (hcost' (active_near hr hrM hloc t))
    (by positivity : 0 ≤ C * (1+|R^2*μ|)*δ*((G.q:ℝ)/R)^3)
  have h₂' := mul_le_mul_of_nonneg_left (hcost' hsub)
    (by positivity : 0 ≤ C * 12 * ((l:ℝ)/R) * ((G.q:ℝ)/R)^2)
  dsimp only [f,F,T,B] at h₁ h₂' hx ⊢
  unfold layerBill
  linarith only [hx,h₁,h₂']

#print axioms cubic_layer_zero

set_option maxHeartbeats 2000000 in
/-- The cubic bracket with zero volume allowance. The large-`U` condition
comes from `hot_gain`, and the two size bounds suffice for every `L`. -/
theorem cubic_bracket_zero {C₂₀ : ℝ} (hbase : 1 ≤ C₂₀) :
    ∃ Cr C₂ : ℝ, 0 < Cr ∧ C₂₀ ≤ C₂ ∧ ∀ e : ℝ, 0 < e → ∀ᶠ U : ℝ in atTop,
      ∀ (_hu : 0 < U) {q N : ℕ} [NeZero N] (W : Window)
      {b w μ δ δ' τ CII : ℝ},
      let R := polaronR .d3 U
      let l := Exterior.side R
      b ∈ Set.Ioo (0:ℝ) (1/8) → 0 < w → Exterior.Geometry R w q l N →
      1/2 ≤ W.α → W.stop ≤ q → (W.s : ℝ) ≤ R →
      0 < δ → δ ≤ 1 → 0 < δ' → δ' ≤ 1 → 0 < τ →
      Reading.readBondConst .d3 δ' τ ≤ (1 + 1 / δ') * 32 * (N:ℝ)^2 →
      0 ≤ CII → |mZero .d3 U - R^2*μ| ≤ δ' →
      smallKinetic Cr CII δ δ' τ R μ l W → smallCosts CII δ δ' τ R μ q l N W →
      ∀ L : ℕ, q ≤ L → 20 * (2 * l + 2) ≤ L →
      ∀ [NeZero L] (G : Layout .d3 L),
        G.q = q → standard G U → (∀ [Flex.Mesh], Flex.fixed L q l W R δ' CII) →
        ∀ (hq : 2 ≤ G.q) {j : ℕ} (hp : CellParams L j l) (c : ℝ),
        LayerBounds G W U b c C₂ Cr μ δ τ e 0 hq hp := by
  obtain ⟨Cr,hCr,hlayer⟩ := cubic_layer_zero
  obtain ⟨C₂,h₂,hheat⟩ := hot_gain .d3 hbase
  refine ⟨Cr,C₂,hCr,h₂,?_⟩
  intro e he
  filter_upwards [hheat e he] with U hhot
  intro hu q N inst W b w μ δ δ' τ CII R l hb hw hgeo hα hstop hs
    hd hd1 hd' hd1' hτ hbond hII hsl hkin hcost L hqL h20
  have hR := HubbardSurface.polaronR_pos .d3 hu
  have hloop := (le_add_of_nonneg_left (show 0 ≤ 21*w*R by unfold R; positivity)).trans hgeo.loop
  intro instL G heq hstd hfix hq j hp c n k r t ψ P₀ g hr hm ht hk hψ hsu hn u hP hg
    R' l' s A f F Y v π
  refine ⟨hhot hstd hb ht hk hψ hsu hn hP hg hr hm,?_⟩
  intro mesh
  have hmain := hlayer W hα hgeo.read hgeo.pos hgeo.fine hloop hstop hu hb.1 rfl hs
    hd hd1 hd' hd1' hτ hbond hII hsl hkin hcost L hqL h20
    G heq hfix hp hw (by rw [heq]; exact hgeo.surface)
    (zero_lt_one.trans_le (hbase.trans h₂)) hq hr hm hstd hn u hP hg
  dsimp only at hmain
  rw [rate_identity] at hmain
  unfold s bulkRate
  rw [show G.scale U 0 = (G.q:ℝ)/polaronR .d3 U by simp [Layout.scale,Layout.sideAt,G.base]]
  rw [zero_div, zero_mul, add_zero]
  exact hmain

#print axioms cubic_bracket_zero

end FromZero.Patch
