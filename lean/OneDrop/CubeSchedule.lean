-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.Schedule
public import OneDrop.CubicSeams
public import OneDrop.DenseGrid3
public import OneDrop.PickSea3
public import OneDrop.TrialPeriod
public import OneDrop.TrialPlan
public import FromZero.MeshLengths
public import FromZero.HighPhysical
public import ExactHubbard.UniformPrices
import Mathlib

@[expose] public section
noncomputable section
namespace OneDrop.Shell.Joining

open Filter HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open WeakExchange WeakExchange.JointState WeakExchange.Geometry
open WeakExchange.GlueAverage WeakExchange.CellSurface WeakExchange.FullCharge
open FixedU FixedU.Marginal FixedU.Marginal.RefCells
open ExactHubbard ExactHubbard.Coherent
open FromZero (Setup Potential)
open FromZero.Patch (TrialData adjusted samples mesh_aperture mesh_lengths radius_tends)
open scoped Classical

set_option autoImplicit false

private def seaCap := max 0 (seaLimit .d3)

private def cubeArea (D₀ : Setup) (ς : ℝ) :=
  Cube.areaRate (Cube.hotRate .d3 D₀.C₀) (Cube.coldRate .d3) ς seaCap

private def cubeEmpty := Cube.coldRate .d3 * Cube.emptyRate .d3

private def cubeDefect (D₀ : Setup) (w ς ζ η : ℝ) :=
  Cube.defectRate (Cube.hotRate .d3 D₀.C₀) (Cube.coldRate .d3)
    (totalBadFactor .d3 w ς ζ 24) ς w η

private lemma cubeArea_nonneg (D₀ : Setup) {ς : ℝ} (hs : 0 < ς) :
    0 ≤ cubeArea D₀ ς := by
  have hc : 0 ≤ Cube.coldRate .d3 := zero_le_one.trans Cube.coldRate_one
  exact add_nonneg (mul_nonneg (hc.trans (le_max_left _ _))
    (Cube.kineticRate_nonneg hs (le_max_left _ _))) hc

private lemma cubeEmpty_nonneg : 0 ≤ cubeEmpty :=
  mul_nonneg (zero_le_one.trans Cube.coldRate_one) (by unfold Cube.emptyRate; positivity)

private lemma cubeDefect_nonneg (D₀ : Setup) (w ς ζ η : ℝ) :
    0 ≤ cubeDefect D₀ w ς ζ η := by
  have hc : 0 ≤ Cube.coldRate .d3 := zero_le_one.trans Cube.coldRate_one
  have ha : 0 ≤ Cube.hotRate .d3 D₀.C₀ := le_max_left _ _
  unfold cubeDefect Cube.defectRate Cube.excess
  exact add_nonneg (add_nonneg
    (mul_nonneg (hc.trans (le_max_left _ _)) (zero_le_one.trans (le_max_right _ _)))
    (mul_nonneg ((show 0 ≤ 2 * Cube.hotRate .d3 D₀.C₀ by positivity).trans (le_max_right _ _))
      (zero_le_one.trans (le_max_right _ _))))
    (mul_nonneg hc (Cube.shellPositive.le.trans (le_max_right _ _)))

private lemma small_product (a : ℝ) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    ∃ t : ℝ, 0 < t ∧ t ≤ x ∧ a*t ≤ y := by
  have ha : 0 < max a 1 := zero_lt_one.trans_le (le_max_right _ _)
  let t := min x (y / max a 1)
  have ht : 0 < t := lt_min hx (div_pos hy ha)
  exact ⟨t, ht, min_le_left _ _, (mul_le_mul_of_nonneg_right (le_max_left _ _) ht.le).trans
    ((le_div_iff₀' ha).mp (min_le_right _ _))⟩

/-- The fixed area terms decay with the layer width. Both empty fractions
are paid with the density deficit ν. Only the bad fraction needs a choice
after the cell tolerance η is known. -/
private lemma cube_budget (D₀ : Setup) (ς : ℝ) {b : ℝ} (hb : 0 < b) (w₀ : ℝ) :
    ∃ w : ℝ, 24 ≤ w ∧ w₀ ≤ w ∧
    ∀ ν₀ : ℝ, 0 < ν₀ → ∃ ν : ℝ, 0 < ν ∧ ν ≤ ν₀ ∧
    ∀ ζ η : ℝ, 0 < η → ∃ ω : ℝ, 0 < ω ∧ ω ≤ RefCells.tolerance .d3 w ν η ς ζ ∧
      samples .d3 * (cubeArea D₀ ς / w + 54 * cubeEmpty * (3*ν) +
        54 * cubeDefect D₀ w ς ζ η * ω +
        (Reference.stripRate ς (Dense.denseLoad .d3) / w + areaCharge .d3 w ν)) ≤ b := by
  let A := samples .d3 * (cubeArea D₀ ς + Reference.stripRate ς (Dense.denseLoad .d3) +
    totalAreaFactor .d3 24 + 1)
  let E := samples .d3 * (54 * cubeEmpty * 3 + 11 * RefCells.emptyRate .d3 24)
  have hb' : 0 < b/3 := by positivity
  let w := max 24 (max w₀ (A/(b/3)))
  have hw : 24 ≤ w := le_max_left _ _
  have hw' : 0 < w := by linarith only [hw]
  have hA : A / w ≤ b/3 := (div_le_iff₀ hw').mpr ((div_le_iff₀' hb').mp
    ((le_max_right _ _).trans (le_max_right _ _)))
  refine ⟨w, hw, (le_max_left _ _).trans (le_max_right _ _), ?_⟩
  intro ν₀ hν₀
  obtain ⟨ν, hν, hν', hE⟩ := small_product E hν₀ hb'
  refine ⟨ν, hν, hν', ?_⟩
  intro ζ η hη
  let J := samples .d3 * (54 * cubeDefect D₀ w ς ζ η)
  obtain ⟨ω, hω, hω', hJ⟩ := small_product J (tolerance_pos .d3 hw' hν hη ς ζ) hb'
  refine ⟨ω, hω, hω', ?_⟩
  calc
    _ = A/w + E*ν + J*ω := by unfold A E J areaCharge; ring
    _ ≤ b := by linarith only [hA, hE, hJ]

private lemma cube_density {L k : ℕ} [NeZero L] {U ν ε : ℝ} {φ : Recorded .d3 L k}
    {v : TJConf (V .d3 L) → ℝ} {Y : Ensemble .d3 L}
    (hU : 0 < U) (hν : 0 < ν) (h : LowRecord U ν ε Y φ v) :
    (1-9*ν) * rhoStarConst .d3 ≤
      occupation .d3 Finset.univ (amplitudes v φ.ψ) / volume .d3 U L := by
  have hV := FromZero.volume_pos .d3 L hU
  refine le_trans (mul_le_mul_of_nonneg_right (show 1-9*ν ≤ 1-ν by linarith only [hν])
    (Sec1.rhoStarConst_pos .d3).le) ((le_div_iff₀ hV).mpr ?_)
  exact h.lower.trans_eq h.occupation_eq.symm

/-- The enlarged-cube control is available on the allowed set of
translations, which is precisely where the surplus has to vanish. -/
private lemma zero_surplus {L q j : ℕ} [NeZero L] {R : ℝ} {z : V .d3 L}
    {f : TJConf (V .d3 L) → EuclideanSpace ℂ (Fin j)} (hr : 0 < R)
    (h : R^2 * kinetic .d3 (enlarged .d3 L q z) f ≤
      seaLimit .d3 * ((q:ℝ)/R)^Dim.d3.toNat) :
    Cube.surplus R seaCap q f z = 0 := by
  apply max_eq_right
  apply sub_nonpos.mpr
  exact h.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

private lemma combine_prices {P Q A B X Y N : ℝ} (hA : 0 ≤ A) (hN : 0 ≤ N)
    (hp : P ≤ Q + Y*A) (hq : Q ≤ X*A) (hB : N*(X+Y) ≤ B) :
    N*P ≤ B*A := by
  have h := hp.trans (add_le_add hq le_rfl)
  rw [← add_mul] at h
  exact (mul_le_mul_of_nonneg_left h hN).trans
    ((mul_assoc _ _ _).symm.le.trans (mul_le_mul_of_nonneg_right hB hA))

set_option maxHeartbeats 3600000 in
/-- The same cells and reading law test the two original records. The
comparison sea supplies one translation for the entire surface, while the
shell and the dense ensemble in the priced seams stay fixed. -/
theorem schedule_three (D₀ : FromZero.Setup) : Schedule .d3 D₀ := by
  intro b hb w₀
  obtain ⟨ς, hs, hs', hpath, hshell⟩ := mesh_aperture
  obtain ⟨w, hw, hw₀, hbudget⟩ := cube_budget D₀ ς hb w₀
  refine ⟨w, hw, hw₀, ?_⟩
  have hw0 : 0 < w := by linarith only [hw]
  have hw8 : 8 ≤ w := by linarith only [hw]
  let ζ := (1/100)/w
  have hz : 0 < ζ := by unfold ζ; positivity
  have hzw : ζ*w ≤ 1/100 := (div_mul_cancel₀ _ hw0.ne').le
  have hzw' : ζ < 1/w := (lt_div_iff₀ hw0).mpr (by linarith only [hzw])
  have hsz : ς*ζ ≤ 1/2 := by
    have hz' : ζ ≤ 1/2 := (div_le_iff₀ hw0).mpr (by linarith only [hw])
    exact (mul_le_of_le_one_left hz.le hs'.le).trans hz'
  obtain ⟨e₁, δ₁, R₁, he₁, hδ₁, _, hseam⟩ := cubic_seams_of_matches w ς ζ hw hs hs' hz hzw
  obtain ⟨e₂, δ₂, R₂, he₂, hδ₂, _, hdraw⟩ := draw_thresholds .d3 hw hs hs' hz hzw
  have hρ := Sec1.rhoStarConst_pos .d3
  have hκ := Sec1.kappaConst_pos .d3
  let η' := min (min e₁ e₂) (rhoStarConst .d3 / 4)
  have he : 0 < η' := lt_min (lt_min he₁ he₂) (by positivity)
  have he₁' : η' ≤ e₁ := (min_le_left _ _).trans (min_le_left _ _)
  have he₂' : η' ≤ e₂ := (min_le_left _ _).trans (min_le_right _ _)
  have heρ : 2*η' < rhoStarConst .d3 := by
    linarith only [show η' ≤ rhoStarConst .d3 / 4 from min_le_right _ _, hρ]
  let δ := min (min δ₁ δ₂) (kappaConst .d3 / 2)
  have hδ : 0 < δ := lt_min (lt_min hδ₁ hδ₂) (half_pos hκ)
  intro ν₀ hν₀
  obtain ⟨ν, hν, hν', hbudget'⟩ := hbudget ν₀ hν₀
  refine ⟨ν, hν, hν', ?_⟩
  obtain ⟨e₃, he₃, hgrid⟩ := denseGrid3 hν hw8
  let e := min e₃ (min (cellsEta0 .d3 w η') (ν * rhoStarConst .d3))
  have he' : 0 < e := lt_min he₃ (lt_min (cellsEta0_pos .d3 hw0.le he) (mul_pos hν hρ))
  let η := e / 2
  have hη : 0 < η := half_pos he'
  have hη' : 2*η ≤ cellsEta0 .d3 w η' := by
    rw [show 2*η = e by unfold η; ring]
    exact (min_le_right _ _).trans (min_le_left _ _)
  have hην : η ≤ ν * rhoStarConst .d3 / 2 :=
    div_le_div_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _)) (by norm_num)
  obtain ⟨S₁, hS₁, htest⟩ := hgrid e ⟨he', min_le_left _ _⟩
  obtain ⟨ω, hω, hω', hcost⟩ := hbudget' ζ η hη
  obtain ⟨ε, τ, hε, _, hτ, hscale⟩ := htest ω hω
  intro S₀
  let S := max S₀ S₁
  have hS : S₁ ≤ S := le_max_right _ _
  refine ⟨S, ε, δ, le_max_left _ _, hS₁.trans hS, hε, hδ, ?_⟩
  obtain ⟨R₃, hR₃, hlarge⟩ := hscale S hS τ hτ le_rfl
  have hcap : 0 ≤ seaCap := le_max_left _ _
  have href := Reference.surface_bound hν hην hτ hs hpath hshell hz hw8 hzw' hcap
    he heρ hη hη' (Dense.denseLoad_pos .d3).le (le_refl 1) D₀.C₀
  have htend := radius_tends .d3
  filter_upwards [eventually_ge_atTop (300000:ℝ), htend.eventually_ge_atTop R₁,
    htend.eventually_ge_atTop R₂, htend.eventually_ge_atTop R₃,
    htend.eventually_ge_atTop (1/(ς*ζ)), htend.eventually (mesh_lengths hw),
    htend.eventually href] with U hU hr₁ hr₂ hr₃ hcut hlength hprice
  intro R l
  have hu0 : 0 < U := by linarith only [hU]
  have hr1 : 1 ≤ R := hR₃.trans hr₃
  have hr : 0 < R := zero_lt_one.trans_le hr1
  obtain ⟨hlow, hupp⟩ := hlength
  have hl : 1 ≤ l := by
    exact_mod_cast (show (1:ℝ) ≤ l by nlinarith only [hlow, hw])
  have hlR : (l:ℝ) ≤ R := by
    nlinarith only [hupp, hw, Nat.cast_nonneg (α := ℝ) l]
  refine ⟨hl, hlR, ?_⟩
  intro q hq hdy hwidth
  have hqR : 1000*w ≤ (q:ℝ)/R := (hS₁.trans hS).trans hwidth.1
  have hRq : R ≤ (q:ℝ) := (one_le_div hr).mp (by linarith only [hqR, hw])
  have hper := OneDrop.Pairs.correctPeriod_of_dyadic hdy
    ((div_le_iff₀' (mul_pos hs hz)).mp hcut) hsz hr hRq
  filter_upwards [hlarge U hu0 hr₃] with L hgridL
  intro inst _ hd4 hd hL p instp hp C hC O ho ho' m p₀ Z hA hμ
    n k j v u hu X Y F ψ φ χ T hI
  have ht : IsEvenTorusSize L := ⟨Nat.le_of_dvd (NeZero.pos L) hd4,
    even_iff_two_dvd.mpr ((by decide : 2 ∣ 4).trans hd4)⟩
  obtain ⟨hclose, hδκ⟩ := le_min_iff.mp hμ
  have hm : 0 ≤ adjusted .d3 D₀ U m := by
    linarith only [(abs_le.mp hδκ).1, hκ]
  have D := hdraw (L := L) hr₂ he₂' hm (le_min_iff.mp hclose).2 (by omega) hd
    hqR hlow hupp hper
  have hn := D.nonempty hp hC ho ho'
  have hfit : 2*l ≤ L := (Nat.le_add_right (2*l) 2).trans D.geometry.2.2.2.1
  let G := symGrid .d3 L q hd (by omega)
  obtain ⟨K, _, hK, hk, hoff⟩ := OneDrop.Pairs.GridPlan.cellsAt_valid (d := .d3)
    (show 8 ≤ w*R from hw8.trans (le_mul_of_one_le_right hw0.le hr1))
    ((le_div_iff₀ hr).mp (by linarith only [hqR, hw] : w ≤ (q:ℝ)/R)) hdy hd
  let hv := validCellParams_iff_cellParams.mpr hp
  -- Both applications use the same threshold for L, before either register is given.
  have htestL := hgridL ht q hq hd hwidth
  have hsea := (htestL j χ v hI.gauge u hu hI.sea.sectors
    (hI.sea.lower.trans_eq hI.sea.occupation_eq.symm)
    (hI.sea.occupation_eq.le.trans hI.sea.upper) hI.sea.surface).2
    K hK hk hoff p hp hfit
  obtain ⟨hload, hdense⟩ := htestL k φ v hI.gauge u hu hI.dense.sectors
    (hI.dense.lower.trans_eq hI.dense.occupation_eq.symm)
    (hI.dense.occupation_eq.le.trans hI.dense.upper) hI.dense.surface
  have hbad : surfaceMean q O (badFraction hv hτ q K η (ensemble v hu φ)) ≤
      RefCells.tolerance .d3 w ν η ς ζ := by
    apply surfaceMean_le (hω.le.trans hω')
    intro z hz'
    exact (hdense K hK hk hoff p hp hfit z (Finset.mem_filter.mp hz').1).1.trans hω'
  obtain ⟨t, htT, hfirst⟩ := pickSea3 (C₂ := seaCap) hq hd (by omega) hr hw0 K hv hτ
    hη (ensemble v hu χ) O (cubeArea_nonneg D₀ hs) cubeEmpty_nonneg
    (cubeDefect_nonneg D₀ w ς ζ η) (show 0 ≤ 3*ν by positivity) hω.le
    (fun z hz' => (hsea z (Finset.mem_filter.mp hz').1).2)
    (fun z hz' => (hsea z (Finset.mem_filter.mp hz').1).1)
    T hI.half (fun t ht' z hz' => zero_surplus hr (hI.enlarged t ht' z hz'))
  let χ' := movedRecord χ (hu t)
  have hmean := hprice hI.gauge hu χ' φ hq hp K K G hk hoff D hC hper hload
    _ (cube_density hu0 hν hI.dense) (ensemble_density hu0 φ hI.gauge hu) hbad ho hn
  have hunif := Coherent.price_uniform hq hp K K O D₀.C₀ ς ζ η' τ hI.gauge.sq_one hu χ' φ
    hn hr ((div_le_one hu0).mpr hA.applies.1)
  refine hseam hr₁ he₁' hA ht hU hI.gauge rfl (le_min_iff.mp hclose).1 D K K hq hp C hC
    hI.shell hI.dense.record hτ hI.sectors hI.dense.sectors hu hn χ' (hI.fronts t htT) b ?_
  exact combine_prices (area_nonneg q hr O) (show 0 ≤ samples .d3 from Nat.cast_nonneg _)
    (hunif.trans hmean) hfirst hcost

#print axioms schedule_three

end OneDrop.Shell.Joining
