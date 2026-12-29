-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.Torus
public import FromZero.CubicComparison
public import FromZero.FilledSector
public import FromZero.NegativeSector
public import FromZero.SpatialScale
import Mathlib

@[expose] public section
noncomputable section

namespace ExactHubbard.Coherent.DenseCell3

/- The density in Lemma 3.1 can be above rhoStarConst. The proof below adapts
GlueAverageDefectBase, RegisterReduction, RegisterLoss and RegisterScale to
the upper bound V, allowing densities on both sides of rhoStarConst. Only the total cube weight
and the choice of the small energy tolerance change. -/

open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys
open scoped InnerProductSpace Classical

open HubbardSurface
open WeakExchange.Flex
open MeasureTheory HubbardDoping HubbardDoping.Spin HubbardDoping.Body
open scoped Matrix ComplexConjugate

variable {d : Dim} {L l : ℕ} [NeZero L] {ι : Type} [Fintype ι]

open HubbardCoexistence.Phys.Plaquette
open CellSurface GluePrice GlueAverage
open Exterior (redVolume smallCosts smallKinetic)
open GlueAverage.Defect (whole whole_mean profile zone scale_one grid_volume)

open Exterior (root readings)
open Absorb (torus_cube_budgets_with)
open GlueAverage.Defect (choose_delta totalCap settle)

section
variable {q : ℕ} {J R : ℝ} {f : Wave .d3 L}

lemma unit_weight (D : Grid .d3 L q) (hJ : 0 < J) (hr : R = polaronR .d3 (4/J))
    (hn : nsq f = 1)
    (ho : occupation .d3 Finset.univ f ≤ vol .d3 R (Finset.univ : Region .d3 L))
    {A : Region .d3 L} (ha : A ⊆ corners .d3 L q) :
    ((q:ℝ)/R)^3 * Outside.cubeWeight D J f A ≤
      (1 + (rhoStarConst .d3)⁻¹) * vol .d3 R (Finset.univ : Region .d3 L) := by
  have hR : 0 < R := hr.symm ▸ polaronR_pos .d3 (by positivity)
  have hq : 0 < (q:ℝ) := Nat.cast_pos.mpr D.positive
  have hρ := Sec1.rhoStarConst_pos .d3
  have he (X : Region .d3 L) :
      ∑ a ∈ corners .d3 L q, D.occ J a X =
        (X.card:ℝ) / (rhoStarConst .d3 * ((q:ℝ)/R)^3) := by
    unfold Grid.occ width blockCount
    rw [← Finset.sum_div, Finset.sum_comm]
    simp only [D.partition,Finset.sum_const,nsmul_eq_mul,mul_one,hr,Dim.toNat]
  rw [Exterior.weight_eq]
  refine (mul_le_mul_of_nonneg_left (Absorb.cubeWeight_mono D hJ f ha)
    (by positivity : 0 ≤ ((q:ℝ)/R)^3)).trans ?_
  unfold Absorb.cubeWeight
  rw [Finset.sum_add_distrib,Finset.sum_const,hn,nsmul_eq_mul,mul_one,Finset.sum_comm]
  simp only [← Finset.mul_sum,he]
  rw [mul_add,mul_comm _ ((corners .d3 L q).card:ℝ),grid_volume D]
  have ho' : (∑ x, ((holes x).card:ℝ) * ‖f x‖^2) ≤
      vol .d3 R (Finset.univ : Region .d3 L) := by
    simpa [occupation] using ho
  rw [show (∑ x, ‖f x‖^2 * ((holes x).card / (rhoStarConst .d3 * ((q:ℝ)/R)^3))) =
      (∑ x, ((holes x).card:ℝ)*‖f x‖^2) / (rhoStarConst .d3 * ((q:ℝ)/R)^3) by
        rw [Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ => by ring]
  have hs := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ho'
    (show 0 ≤ rhoStarConst .d3 * ((q:ℝ)/R)^3 by positivity)) (by positivity : 0 ≤ ((q:ℝ)/R)^3)
  refine (add_le_add_right hs _).trans_eq ?_
  field_simp

end

def enlargedCoeff (C : ℝ) := (1 + (rhoStarConst .d3)⁻¹) / 2 * C

set_option maxHeartbeats 1700000 in
theorem unit_reduction :
    ∃ C : ℝ, 0 < C ∧ ∀ {q l N : ℕ} [NeZero N] (W : Window)
      {J R m μ δ δ' τ CII ξ : ℝ},
      1/2 ≤ W.α → 2 ≤ N → 1 ≤ l → 2*l ≤ q →
      (loopLen 3 (2*l) : ℝ) ≤ q →
      0 < J → R = polaronR .d3 (4/J) → (W.s : ℝ) ≤ R →
      0 < δ → δ ≤ 1 → 0 < δ' → δ' ≤ 1 → 0 < τ →
      Reading.readBondConst .d3 δ' τ ≤ (1 + 1 / δ') * 32 * (N:ℝ)^2 → 0 < ξ →
      0 ≤ CII → |m - R^2*μ| ≤ δ' → |R^2*μ| ≤ kappaConst .d3 + 1 →
      smallKinetic C CII δ δ' τ R μ l W → smallCosts CII δ δ' τ R μ q l N W →
      ∀ (L : ℕ) [NeZero L] [Mesh] (_D : Grid .d3 L q),
        20*(2*l+2) ≤ L → ⌈12/ξ⌉₊ ≤ L →
        fixed L q l W R δ' CII →
        ∀ {ι : Type} [Fintype ι] (f : TJConf (Sites .d3 L) → EuclideanSpace ℂ ι), nsq f = 1 →
        occupation .d3 Finset.univ f ≤ vol .d3 R (Finset.univ : Region .d3 L) →
        (∑ i, labelMean .d3 L l τ (Outside.unifSiteLaw .d3 L) Finset.univ (coord f i)
          (refEnergyObs l W R μ δ τ (coord f i))) ≤
          surfaceEnergy .d3 R (m) Finset.univ f +
          (2 * redVolume (enlargedCoeff C) * δ + ξ) * vol .d3 R (Finset.univ : Region .d3 L) := by
  obtain ⟨C,hC,hred⟩ := Flex.proposition_4_6_finite
  refine ⟨C,hC,?_⟩
  intro q l N _ W J R m μ δ δ' τ CII ξ hα hN hl hlq hloop hJ hr hs hd hd' he he' ht hbond hξ
    hII hsl hμ hk hc L _ _ D h20L hceilL hfix ι inst f hn ho
  have hL : 4 ≤ L := by omega
  have hqL := Nat.le_of_dvd (NeZero.pos L) D.divides
  have h12_le : 12 ≤ ξ * (L : ℝ) := by
    have h1 : 12 / ξ ≤ (L : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hceilL)
    rw [mul_comm]
    exact (div_le_iff₀ hξ).mp h1
  have hR : 0 < R := hr ▸ polaronR_pos .d3 (show 0 < 4 / J by positivity)
  have hvol_eq : vol .d3 R (Finset.univ : Region .d3 L) = (L : ℝ) ^ 3 / R ^ 3 := by
    unfold vol
    rw [Finset.card_univ, Phys.card_site]
    simp [Dim.toNat]
  have hcut_le (f : CWave .d3 L) : (12 * (L : ℝ) ^ 2 / R ^ 3) * nsq f ≤
      ξ * vol .d3 R (Finset.univ : Region .d3 L) * nsq f := by
    rw [hvol_eq]
    refine mul_le_mul_of_nonneg_right ?_ (nsq_nonneg f)
    have hm := mul_le_mul_of_nonneg_right h12_le (show 0 ≤ (L : ℝ) ^ 2 / R ^ 3 by positivity)
    linarith only [hm, show 12 * ((L : ℝ) ^ 2 / R ^ 3) = 12 * (L : ℝ) ^ 2 / R ^ 3 by ring,
      show (ξ * (L : ℝ)) * ((L : ℝ) ^ 2 / R ^ 3) = ξ * ((L : ℝ) ^ 3 / R ^ 3) by ring]
  let u : Sites .d3 L → Kind := fun _ => .unread
  have h := hred L q l N D W (b := 0) (A := 0) (C_φ := 1800) (C_ψ := 4) (u := u)
    hα hN hl hlq hqL h20L hloop hJ hr hs hd hd' he he' ht hbond (by norm_num) hII
    (by norm_num) (by norm_num) hfix hsl hk hc
  have hv : ∀ _ : Sites .d3 L, (1:ℝ) ∈ Set.Icc (0:ℝ) 1 := fun _ => ⟨zero_le_one,le_rfl⟩
  have hb₀ (i : ι) := h (whole L) (fun _ => 1) (fun _ => 0) hv
    (by simp) (by simp) ∅ (Finset.empty_subset _) (by
      intro I hi
      have hI : I = ∅ := by by_contra hne; simp [whole,hne] at hi
      simp [hI,rim,boundary])
    (by simp [profile]) (by simp) (by simp)
    (by intro z a; simp only [profile]; norm_num; positivity) (by simp)
    (f := coord f i) (fun _ _ _ _ => trivial)
  have hb (i : ι) := (sub_le_sub le_rfl (hcut_le (coord f i))).trans (hb₀ i)
  have h0 (i : ι) : Outside.weightedKinetic .d3 R (fun _ => 0) (coord f i) = 0 := by
    simp [Outside.weightedKinetic,Outside.weightedOrdCost]
  have h0' (i : ι) : Outside.weightedOccupation (fun _ => 0) (coord f i) = 0 := by
    simp [Outside.weightedOccupation]
  have hZ : Outside.nonVoidZone .d3 L q u = Finset.univ := zone D.positive
  let S := Outside.extNonVoidCubes .d3 L q (whole L) u
  have hw := unit_weight D hJ hr ((shadow_nsq f).trans hn) ((shadow_occ f _).trans_le ho)
    (Outside.extNonVoidCubes_subset_corners (q := q) (whole L) u)
  have hc0 (i : ι) : Outside.cubeWeight D J (normWave (coord f i)) ∅ = 0 := by
    simp [Outside.cubeWeight]
  have hh := Finset.sum_le_sum (s := Finset.univ) fun i _ => hb i
  simp only [whole_mean,hZ,Finset.compl_empty,scale_one _ hv,h0,h0',add_zero,mul_zero,sub_zero,
    active_univ hL,hc0,Finset.sum_sub_distrib,← Finset.mul_sum,sum_mass,hn,mul_one,
    sum_weight] at hh
  have hv' : (∑ i, surfaceEnergy .d3 R m Finset.univ (coord f i)) =
      surfaceEnergy .d3 R m Finset.univ f := surface_register _ f R m
  rw [hv'] at hh
  have hw0 := Outside.cubeWeight_nonneg D hJ (normShadow f) S
  have hc₁ : C * (1 + |R^2 * μ|) * δ ≤ redVolume C * δ := by
    unfold redVolume
    gcongr
  have hk0 := mul_le_mul hc₁ hw (by unfold S at hw0; positivity) (by
    have := Sec1.kappaConst_pos .d3
    unfold redVolume; positivity)
  unfold refEnergyObs
  rw [show 2 * redVolume (enlargedCoeff C) =
    (1 + (rhoStarConst .d3)⁻¹) * redVolume C by unfold enlargedCoeff redVolume; ring]
  linarith only [hh,hk0]

lemma unit_total {L : ℕ} [NeZero L] {R : ℝ} {f : TJConf (Sites .d3 L) → EuclideanSpace ℂ ι}
    (ht : IsEvenTorusSize L) (hR : 0 < R) (hn : nsq f = 1)
    (ho : occupation .d3 Finset.univ f ≤ vol .d3 R (Finset.univ : Region .d3 L))
    (he : surfaceEnergy .d3 R (kappaConst .d3) Finset.univ f ≤ vol .d3 R (Finset.univ : Region .d3 L)) :
    R^2 * kinetic .d3 Finset.univ f + occupation .d3 Finset.univ f ≤
      totalCap * vol .d3 R (Finset.univ : Region .d3 L) := by
  have hμ : kappaConst .d3 ≤ kappaConst .d3+1 := by linarith
  have hv := (volume_pos .d3 L hR).le
  have hocc : 0 ≤ occupation .d3 Finset.univ f :=
    Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  have hnV := ho
  have hμn := (mul_le_mul_of_nonneg_right hμ hocc).trans
    (mul_le_mul_of_nonneg_left hnV (by linarith [Sec1.kappaConst_pos .d3]))
  have hs := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    FixedU.singlets_linear ht Finset.univ (coord f i)
  rw [← Finset.mul_sum,sum_mass,hn,mul_one] at hs
  have heq : (∑ i, singlets .d3 Finset.univ (coord f i)) = singlets .d3 Finset.univ f :=
    singlets_register _ f
  rw [heq] at hs
  have hx : singlets .d3 Finset.univ f / R^Dim.d3.toNat ≤
      Dim.d3.toReal * vol .d3 R (Finset.univ : Region .d3 L) :=
    (div_le_div_of_nonneg_right hs (by positivity)).trans_eq
      (mul_div_assoc _ _ _)
  have hbdy : boundary .d3 L Finset.univ = ∅ := by simp [boundary]
  rw [surface_local_eq .d3 ht.1,hbdy,Finset.card_empty,Nat.cast_zero,mul_zero,zero_mul,
    zero_div,sub_zero,localGrand,hn,mul_one,mul_div_assoc] at he
  have hbg := mul_nonneg (Sec1.exchangeDensity_pos .d3).le hv
  unfold totalCap vol at *
  linarith only [he,hμn,hx,hbg,hnV,hv]

/-- Parameters shared by the fixed-shift theorem and the torus cube budget. -/
structure Tests where
  W : Window
  μ : ℝ
  δ' : ℝ
  CII : ℝ
  C₂ : ℝ
  b : ℝ
  c : ℝ
  cp : ℝ
  c₀ : ℝ

/-- The only two size-dependent analytic inputs. The cube budget involves
all pairs and no measurement amplitudes. The fixed-shift inequality involves
one wave and no reference ensemble. -/
def Tests.Valid (T : Tests) {q : ℕ} {R w : ℝ} (η δ : ℝ)
    [Mesh] (D : Grid .d3 L q) (K : Cells .d3 L R w) : Prop :=
  fixed L q (Exterior.side R) T.W R T.δ' T.CII ∧
    Absorb.CubeBudget D T.W (fun _ : Unit => K) T.μ η
      ((3:ℝ)^Dim.d3.toNat*T.C₂) T.b T.c T.cp T.c₀ δ
      (fun p => Period.budget p K T.W T.μ η T.C₂ T.c₀ q)

set_option maxHeartbeats 1800000 in
/-- The torus is read everywhere. The smallness threshold for the cell
tolerance precedes the collar width. The requested defect per volume may
be chosen after the lower bound on the grid width. -/
theorem unit_bad_eventually {α : ℝ} (hα : 1-thetaVal .d3 ≤ α) (hα1 : α ≤ 1)
    (hfixed : Flex.FixedAtRatio α) :
    ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ {b w η : ℝ}, 0 < b → b < 1/8 → 8 ≤ w → 0 < η → η ≤ η₀ →
    ∃ S₀ : ℝ, 1000*w ≤ S₀ ∧ ∀ ε : ℝ, 0 < ε →
    ∃ δ τ₀ : ℝ, 0 < δ ∧ δ ≤ 1/2 ∧ 0 < τ₀ ∧ ∀ τ : ℝ, 0 < τ → τ ≤ τ₀ →
    ∀ᶠ R : ℝ in atTop, ∀ {J : ℝ}, 0 < J → R = polaronR .d3 (4/J) →
      ∃ T : Tests,
      ∀ q : ℕ, S₀ ≤ (q:ℝ)/R → Exterior.Geometry R w q (Exterior.side R) (readings R) →
      (∀ᶠ L : ℕ in atTop, ∀ [NeZero L] [Mesh], IsEvenTorusSize L →
        ∀ (D : Grid .d3 L q) (K : Cells .d3 L R w), K.offset = 0 → T.Valid η δ D K) ∧
      ∀ (L : ℕ) [NeZero L] [Mesh], IsEvenTorusSize L →
      20*(2*Exterior.side R+2) ≤ L → ⌈12/δ⌉₊ ≤ L →
      ∀ (D : Grid .d3 L q) (K : Cells .d3 L R w), K.offset = 0 → T.Valid η δ D K →
      ∀ {ι : Type} [Fintype ι] (f : TJConf (Sites .d3 L) → EuclideanSpace ℂ ι), nsq f = 1 →
      let V := vol .d3 R (Finset.univ : Region .d3 L)
      occupation .d3 Finset.univ f ≤ V →
      surfaceEnergy .d3 R (kappaConst .d3) Finset.univ f ≤ δ*V →
      mixBad (Exterior.side R) K τ η (coord f) Finset.univ ≤ ε*V := by
  have ha : 1/2 ≤ α := by norm_num [thetaVal] at hα; linarith
  obtain ⟨test,hsch⟩ := Flex.schedule_of_ratio hfixed
  obtain ⟨C₂,c,b₀,cp,_,hc,hb₀,_,_,s,hs,hbud⟩ := torus_cube_budgets_with .d3 test
  obtain ⟨η₀,hη₀,hbase⟩ := hbud b₀ hb₀ le_rfl
  refine ⟨η₀,hη₀,?_⟩
  intro b w η hb hb8 hw hη hη'
  have hw1 : 1 ≤ w := by linarith
  have hw0 : 0 < w := by linarith
  obtain ⟨c₀,S,hc₀,_,hh⟩ := hbase η w hη hη' hw1
  refine ⟨max (1000*w) S,le_max_left _ _,?_⟩
  intro ε he
  obtain ⟨C,hC,hred⟩ := unit_reduction
  have hC' : 0 < enlargedCoeff C := by
    have := Sec1.rhoStarConst_pos .d3
    unfold enlargedCoeff
    positivity
  obtain ⟨δ,hδ,hδ',hsettle⟩ := choose_delta hC' (by positivity : 0 < c*c₀/2) he
  obtain ⟨CII,hII,hschedule⟩ := hsch
  obtain ⟨e,he0,he1,hslack⟩ := Exterior.choose_slack C hII hδ
  obtain ⟨δ',hd,hde,n,hn,hfix⟩ := hschedule e he0
  refine ⟨δ,e,hδ,hδ',he0,?_⟩
  intro τ ht ht'
  obtain ⟨hpass,hslow,hstop,hsz,hpow,hμ,_⟩ := hs n hn
  have hd1 := hde.trans he1
  let μ := fun R => Balanced.balancedMu .d3 R n (s n R)
  filter_upwards [eventually_ge_atTop (1:ℝ),Exterior.root_grows.eventually_ge_atTop 1,
    Exterior.slow_window hslow,(Metric.tendsto_nhds.mp hμ _ hd),
    Exterior.eventual_tests (hslack δ' τ hd hde ht ht'),family_loss_small hw0 hη ht hδ,
    hh n hn,hfix _ hpass hslow hstop hsz hpow,hstop.eventually_ge_atTop 1,
    readBondConst_le_readings .d3 τ]
    with R hR hroot hslowR hμR htest hloss hbudget hfx hs1 hbond
  intro J hJ hr
  let W : Window := ⟨n,s n R,hn,hs1,α,by linarith,hα1,1/16,by norm_num,by norm_num⟩
  let T : Tests := ⟨W,μ R,δ',CII,C₂,b₀,c,cp,c₀⟩
  refine ⟨T,?_⟩
  intro q hq hgeo
  rw [Real.dist_eq] at hμR
  have hclose : |kappaConst .d3 - R^2 * μ R| ≤ δ' := by rw [abs_sub_comm]; exact hμR.le
  have hμb : |R^2 * μ R| ≤ kappaConst .d3 + 1 := by
    rw [abs_le]; constructor <;> linarith [abs_lt.mp hμR,Sec1.kappaConst_pos .d3]
  have hR0 := zero_lt_one.trans_le hR
  have hwidth := (le_max_left _ _).trans hq
  have hrq : R ≤ (q:ℝ) := by
    simpa using (le_div_iff₀ hR0).mp (by linarith : 1 ≤ (q:ℝ)/R)
  have hq0 := Nat.cast_pos.mp (hR0.trans_le hrq)
  have hbds := Exterior.length_bounds (s := W.s) hR0 hroot hslowR.1 hrq
  have hbal : balanced .d3 R (μ R) W.n W.s := Balanced.balanced_balancedMu .d3 hR0 n _
  have hδ1 : δ ≤ 1 := by linarith
  obtain ⟨hkin,hcost⟩ := Exterior.tests hR0 hroot hC hII hd ht hδ1 hbds hμb htest.1 htest.2
  have hloop : (loopLen 3 (2*Exterior.side R):ℝ) ≤ q := by
    linarith only [hgeo.loop, mul_pos (show (0:ℝ) < 21*w by positivity) hR0]
  let _ : NeZero (readings R) := ⟨by have := hgeo.read; omega⟩
  have hout := hred W ha hgeo.read hgeo.pos (by have := hgeo.fine; omega) hloop hJ hr
    hslowR.2 hδ hδ1 hd hd1 ht (hbond δ' hd) hδ hII hclose hμb hkin hcost
  constructor
  · filter_upwards [hbudget (μ R) W rfl rfl hα hbal q hq0 ((le_max_right _ _).trans hq) δ hδ,
      hfx W rfl rfl rfl rfl q hrq] with L hbudL hfxL
    intro _ _ hev D K hK
    exact ⟨hfxL hev D.divides,hbudL K D hK _ le_rfl Unit⟩
  intro L _ _ hev hL hceil D K _ hvalid ι inst f hn' V ho hf
  have hu := hout L D hL hceil hvalid.1 f hn' ho
  have htotal := unit_total hev hR0 hn' ho
    (hf.trans (mul_le_of_le_one_left (volume_pos .d3 L hR0).le hδ1))
  have hl := hloss hbds hgeo.read hgeo.pos hL f htotal
  have hB := hvalid.2
  have hbad := mix_bad_le hR hw (by linarith only [hw,hwidth]) hc hc₀ hδ hδ' hδ hB
    hη ht (Exterior.side R) (coord f) ((sum_mass f).trans hn')
  rw [mul_assoc (c*c₀/2)] at hbad
  exact settle (volume_pos .d3 L hR0).le (by positivity : 0 < c*c₀/2) hsettle hf hl hu hbad

end ExactHubbard.Coherent.DenseCell3

namespace OneDrop.Torus.DenseCell3

open Filter HubbardCoexistence HubbardFerro WeakExchange FixedU HubbardSurface
open HubbardCoexistence.Phys FixedU.BeforeCut
open ExactHubbard ExactHubbard.Coherent ExactHubbard.Restore
open WeakExchange.JointState WeakExchange.CellSurface WeakExchange.ReadingMatch
open FixedU.Marginal FixedU.Marginal.RefCells
open scoped Classical

set_option autoImplicit false
set_option maxHeartbeats 1400000

variable {L n r q p l : ℕ} [NeZero L] {U R w ν η ω τ δ ξ : ℝ}
    {φ : Recorded .d3 L r} {f : Ensemble .d3 L}
    {g : TJConf (V .d3 L) → ℝ} {u : V .d3 L → Occupation .d3 L → ℝ}

/-- The recorded branches of a fixed-charge ensemble already have definite number. -/
lemma sectors (hf : ∀ i, f.v i ∈ electronSector (V .d3 L × Fin 2) n)
    (hr : f.RecordedBy φ) (g : TJConf (V .d3 L) → ℝ) :
    SectorMixture (projectedFamily φ g) := by
  obtain ⟨e,he⟩ := hr
  intro i
  have hi : FromZero.Patch.Definite (d := .d3) (L := L) (φ.ψ i) := by
    rw [he]
    exact FromZero.Patch.erase_definite (d := .d3) (L := L) ⟨n,hf (e i).1⟩ _
  obtain ⟨k,hk⟩ := hi
  refine ⟨Fintype.card (V .d3 L) - k,fun ζ hζ => ?_⟩
  have he' : (emb ζ).card ≠ k := by
    have ht := card_emb ζ
    omega
  change (g ζ:ℂ) * φ.ψ i (emb ζ) = 0
  rw [hk _ he',mul_zero]

section
variable [NeZero p]

lemma partition_eq (hp : CellParams L p l) (hl : 2*l ≤ L)
    (P : PartDraw .d3 L p l) (v : Sites .d3 L) :
    Cubic.cells hp hl P (fun _ => Finset.univ) (shiftRegion ∅ v) =
      partReadCells (d := .d3) (validCellParams_iff_cellParams.mpr hp) P := by
  let hv := validCellParams_iff_cellParams.mpr hp
  have hc : Geometry.cell L p l P = partCell (d := .d3) P := by
    funext i
    ext x
    rw [Geometry.mem_cell_iff,mem_partCell_iff]
    exact Iff.rfl
  have hi : Cubic.index P = partCellIdx (d := .d3) hv P := by
    funext x
    rw [Cubic.index_iff hp hl,← hc,mem_cell_iff_partCellIdx hv P]
  have ht : Cubic.tag P = partCellTag (d := .d3) hv P := by
    funext D
    by_cases h : ∃ i, D = partCell P i
    · rw [Cubic.tag,dite_eq_left h]
      have htag := partCellTag_cell (d := .d3) hv P
      rw [hc] at htag
      exact (congrArg (partCellTag (d := .d3) hv P) h.choose_spec |>.trans (htag h.choose)).symm
    · have hh : ¬∃ i, Geometry.cell L p l P i = D := by
        rw [hc]
        exact fun ⟨i,hi'⟩ => h ⟨i,hi'.symm⟩
      rw [Cubic.tag, dite_eq_right h, partCellTag, dite_eq_right hh]
      rfl
  have he : (Finset.univ.filter fun i => partCorner P i ∉ shiftRegion ∅ v) = Finset.univ := by
    ext i
    simp
  unfold Cubic.cells partReadCells
  simp only [hi,he,ht,hc]

/-- On the empty joining region the shift disappears from the full-cell readout. -/
lemma read_eq (hp : CellParams L p l) (hl : 2*l ≤ L) (hq : 2 ≤ q)
    (K : Cells .d3 L R w) (hτ : 0 < τ) (a : ℝ)
    (g : TJConf (V .d3 L) → ℝ) (φ : Recorded .d3 L r) (b : Bool) :
    let hv := validCellParams_iff_cellParams.mpr hp
    Cubic.readMeanC hp hl hq ∅ (fun _ => Finset.univ) K hτ a (φ.waves g)
      (enlarged .d3 L q 0) b =
      if b then recordEmpty hv hτ q K a (amplitudes g φ.ψ) 0
      else recordBeta hv hτ q K a (amplitudes g φ.ψ) 0 := by
  intro hv
  unfold Cubic.readMeanC Cubic.jointLaw
  rw [Law.mean_prodUniform]
  simp only [partition_eq hp hl,Law.mean_const]
  cases b <;> rfl

theorem mean_eq (hp : CellParams L p l) (hl : 2*l ≤ L) (hq : 2 ≤ q)
    (K : Cells .d3 L R w) (hτ : 0 < τ) (a : ℝ)
    (g : TJConf (V .d3 L) → ℝ) (hu : ∀ t, Spin.shiftSigns (d := .d3) t (u t))
    (φ : Recorded .d3 L r) :
    let hv := validCellParams_iff_cellParams.mpr hp
    let obs := Cubic.meanRef hp hl hq ∅ K hτ a g u φ
    obs true = emptyFraction hv hτ q K a (ensemble g hu φ) 0 ∧
      obs false = badFraction hv hτ q K a (ensemble g hu φ) 0 := by
  intro hv obs
  constructor
  · exact congrArg (Outside.unifSiteLaw .d3 L).mean (funext fun t =>
      congrArg (· / WeakExchange.vol .d3 R (enlarged .d3 L q 0))
        (read_eq hp hl hq K hτ a g (φ.shift hu t) true))
  · exact congrArg (Outside.unifSiteLaw .d3 L).mean (funext fun t =>
      congrArg (· / WeakExchange.vol .d3 R (enlarged .d3 L q 0))
        (read_eq hp hl hq K hτ a g (φ.shift hu t) false))

end

#print axioms mean_eq

section
open ExactHubbard.Join
variable {d : Dim} {F : Ensemble d L} {v : Recorded d L n}
  {g : TJConf (V d L) → ℝ}

/-- Removing the redundant number measurement preserves every surface energy. -/
theorem original_surface (hL : 4 ≤ L) (hp : 0 < U) (hr : F.RecordedBy v)
    (hsec : SectorMixture (projectedFamily v g))
    (hg : IsLocalGauge (torusGraph d.toNat L) g) (m : ℝ) :
    surfaceEnergy d (polaronR d U) m Finset.univ (amplitudes g v.ψ) =
      surfaceEnergy d (polaronR d U) m Finset.univ (amplitudes g (numbered v).ψ) := by
  change surfaceEnergy d _ _ _ (projectedFamily v g) =
    surfaceEnergy d _ _ _ (projectedFamily (numbered v) g)
  rw [records_surface hg hL hp (records_fixed hr hsec) hr,
    records_surface hg hL hp (numbered_records hr g) hr]

lemma original_vacancy (hL : 4 ≤ L) (hp : 0 < U) (hr : F.RecordedBy v)
    (hsec : SectorMixture (projectedFamily v g))
    (hg : IsLocalGauge (torusGraph d.toNat L) g) :
    occupation d Finset.univ (amplitudes g v.ψ) = F.avg (localVacancies Finset.univ) := by
  have h := original_surface hL hp hr hsec hg 0
  have h' := original_surface hL hp hr hsec hg 1
  have hv := numbered_vacancy hL hp hr hg
  unfold surfaceEnergy at h h'
  linarith only [h,h',hv]

theorem original_density (ht : IsEvenTorusSize L) (hp : 0 < U) (hr : F.RecordedBy v)
    (hsec : SectorMixture (projectedFamily v g))
    (hg : IsLocalGauge (torusGraph d.toNat L) g)
    {u : V d L → Occupation d L → ℝ} (hu : ∀ t, Spin.shiftSigns (d := d) t (u t))
    (Y : Region d L) :
    (Outside.unifSiteLaw d L).mean (fun t => occupation d Y (ensemble g hu v t)) =
      WeakExchange.vol d (polaronR d U) Y * vacancyDensity U F := by
  let s := v
  let G := fun t => amplitudes g (s.shift hu t).ψ
  change (Outside.unifSiteLaw d L).mean (fun t => occupation d Y (G t)) = _
  have hc : ∀ t, occupation d Y (G t) = ∑ i, occupation d Y ((s.shift hu t).waves g i) :=
    fun t => (occupation_register Y (G t)).symm
  have hb : (∑ i, occupation d Finset.univ (s.waves g i)) = F.avg (localVacancies Finset.univ) :=
    (occupation_register Finset.univ (amplitudes g s.ψ)).trans
      (original_vacancy ht.1 hp hr hsec hg)
  have hm (i) : (Outside.unifSiteLaw d L).mean (fun t => occupation d Y ((s.shift hu t).waves g i)) =
      Y.card / (torusSites d L:ℝ) * occupation d Finset.univ (s.waves g i) :=
    Spin.mean_occupation hg hu (s.projected i) Y
  have hv : 0 < ExactHubbard.volume d U L :=
    div_pos (torusSites_pos_real d) (pow_pos (polaronR_pos d hp) _)
  have he := Spin.fraction_vol Y (polaronR d U)
  rw [GlueAverage.vol_univ] at he
  simp_rw [hc,Law.mean_sum,hm]
  rw [← Finset.mul_sum,hb,← he,mul_assoc,vacancyDensity]
  exact congrArg (fun y : ℝ => (Y.card:ℝ) / torusSites d L * y)
    (mul_div_cancel₀ (F.avg (localVacancies Finset.univ)) hv.ne').symm

end

section
open WeakExchange.Flex WeakExchange.Geometry
variable {m : ℕ}

/-- Translation averaging in the original register, using the branch sectors
to apply gauge covariance separately to each coordinate. -/
theorem original_defect (ht : IsEvenTorusSize L)
    (r : Recorded .d3 L n) (hg : IsLocalGauge (torusGraph 3 L) g)
    (hu : ∀ t, Spin.shiftSigns (d := .d3) t (u t))
    (hsec : SectorMixture (projectedFamily r g))
    (D : WeakExchange.Grid .d3 L q) (K : Cells .d3 L R w)
    (hL : 3*q ≤ L) (hk : K.k ∣ q) (hK : K.offset = 0)
    (hR : 0 < R) (hτ : 0 < τ) (hv : ValidCellParams L m l)
    (H : ∀ [Mesh], ∀ t, mixBad l K τ η (coord (ensemble g hu r t)) Finset.univ ≤
      ξ * WeakExchange.vol .d3 R (Finset.univ : Region .d3 L))
    {a : Sites .d3 L} (ha : a ∈ corners .d3 L q) :
    badFraction hv hτ q K η (ensemble g hu r) a ≤ ξ := by
  let V := WeakExchange.vol .d3 R (enlarged .d3 L q a)
  let ν := Outside.unifSiteLaw .d3 L
  let A := PartSample Dim.d3.toNat L m l
  let G := ensemble g hu r
  let F (ω : A) (t : Sites .d3 L) :=
    let _ := jitterMesh hv ω
    mixBad l K τ η (coord (G t)) (enlarged .d3 L q a) / V
  have hdiv (f : Sites .d3 L → ℝ) : ν.mean (fun t => f t / V) = ν.mean f / V := by
    simp only [Law.mean, Finset.sum_div, mul_div_assoc]
  have hcov (t x : Sites .d3 L) (i) :
      WaveMove x (coord (G (t+x)) i) (coord (G t) i) := by
    let h := (hsec i).choose
    have hp : ∀ η, (holes η).card ≠ h →
        LocalGauge.gauged g (r.ψ i) η = 0 := (hsec i).choose_spec
    exact Classical.choice (motion_covariant ht hp hg hu t x)
  have h₁ (ω : A) : ν.mean (F ω) ≤ ξ := by
    let _ := jitterMesh hv ω
    unfold F
    rw [hdiv]
    exact mix_local_mean D K hL hk hK hR (fun t => coord (G t)) hcov H ha
  have he (t : Sites .d3 L) :
      recordBeta hv hτ q K η (G t) a / V =
        (Fintype.card A:ℝ)⁻¹ * ∑ ω, F ω t := by
    rw [mesh_beta hv hτ q K η (G t) a]
    rw [div_eq_inv_mul _ (Fintype.card A:ℝ),mul_div_assoc,Finset.sum_div]
  change ν.mean (fun t => recordBeta hv hτ q K η (G t) a / V) ≤ ξ
  simp_rw [he]
  rw [Law.mean_scale, Law.mean_sum _ _ F]
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ω _ => h₁ ω)
    (by positivity : 0 ≤ (Fintype.card A:ℝ)⁻¹)).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,inv_mul_cancel_left₀ (by positivity)]

end

open scoped InnerProductSpace

lemma avg_charge_sector {d : Dim} {f : Ensemble d L}
    (hf : ∀ i : Fin f.n, f.v i ∈ electronSector (V d L × Fin 2) n) :
    f.avg (ExactHubbard.chargeOp (d := d) Finset.univ) = signedCharge d L n := by
  have he (i : Fin f.n) :
      expect (ExactHubbard.chargeOp (d := d) Finset.univ) (f.v i) =
        signedCharge d L n * ‖f.v i‖ ^ 2 := by
    have hq : ExactHubbard.chargeOp (d := d) Finset.univ (f.v i) =
        (signedCharge d L n : ℂ) • f.v i := by
      rw [FromZero.chargeOp_univ_electronSector (d := d) (hf i), signedCharge,
        Complex.ofReal_sub, Complex.ofReal_natCast, Complex.ofReal_natCast]
    rw [expect, hq, inner_smul_right, inner_self_eq_norm_sq_to_K, Complex.re_ofReal_mul]
    simp [← Complex.ofReal_pow]
  simp only [Ensemble.avg, he, ← Finset.mul_sum, f.unit, mul_one]

lemma charge_le_vacancy (hf : ∀ i, f.v i ∈ electronSector (V .d3 L × Fin 2) n) :
    signedCharge .d3 L n ≤ f.avg (localVacancies Finset.univ) := by
  rw [← avg_charge_sector (d := .d3) hf, ExactHubbard.chargeOp, ExactHubbard.Join.avg_sub]
  apply sub_le_self
  change 0 ≤ f.avg (D .d3 L)
  rw [D,ExactHubbard.Join.avg_sum]
  exact Finset.sum_nonneg fun _ _ => ExactHubbard.Join.avg_double _ _

/-- Finite-size accounting, including the numerical tolerance used by CellBounds.
No bound on the upper vacancy density or on the energy is needed here. -/
theorem account [NeZero p] (ht : IsEvenTorusSize L) (hU : 0 < U)
    (hq : 2 ≤ q) (hd : q ∣ L) (hL : 2*q ≤ L)
    (hw : 8 ≤ w) (hη : 0 ≤ η) (hτ : 0 < τ)
    (hf : ∀ i, f.v i ∈ electronSector (V .d3 L × Fin 2) n) (hr : f.RecordedBy φ)
    (K : Cells .d3 L (polaronR .d3 U) w) (hk : K.k ∣ q) (hK : K.offset = 0)
    (hp : CellParams L p l) (hl : 2*l ≤ L)
    (hg : IsLocalGauge (torusGraph 3 L) g) (hu : ∀ t, Spin.shiftSigns (d := .d3) t (u t)) :
    let obs := Cubic.meanRef hp hl hq ∅ K hτ (η/2) g u φ
    signedCharge .d3 L n / ExactHubbard.volume .d3 U L + rhoStarConst .d3 * obs true ≤
      rhoStarConst .d3 + η + obs false := by
  intro obs
  obtain ⟨he,hb⟩ := mean_eq hp hl hq K hτ (η/2) g hu φ
  dsimp only [obs]
  rw [he,hb]
  have hs := sectors hf hr g
  have hdens := original_density ht hU hr hs hg hu
  have hunit (t) : nsq (ensemble g hu φ t) = 1 :=
    amplitudes_unit (d := .d3) (L := L) (g := g) hg.sq_one (φ.shift hu t)
  have hz : (0 : Sites .d3 L) ∈ corners .d3 L q := by simp [corners]
  have h := fraction_account (symGrid .d3 L q hd hL)
    (validCellParams_iff_cellParams.mpr hp) K hk hK (polaronR_pos .d3 hU) hw
    hτ (show 0 ≤ η/2 by positivity) hunit hdens hz
  rw [show 2*(η/2) = η by ring] at h
  exact le_trans (add_le_add_left (div_le_div_of_nonneg_right (charge_le_vacancy hf)
    (FromZero.volume_pos .d3 L hU).le) _) h

/-- Finite reduction to the whole-torus estimate of RegisterScale.  The energy
is the physical projected energy of the actual record, without any gauge choice.
The only grid-size restriction here beyond divisibility is 3q ≤ L. -/
theorem of_family {n₀ : ℕ} (ht : IsEvenTorusSize L) (hU : 0 < U)
    (hq : 2 ≤ q) (hd : q ∣ L) (hL : 3*q ≤ L)
    (hw : 8 ≤ w) (hη : 0 ≤ η) (hτ : 0 < τ)
    (hξ : ξ ≤ ω) (hsmall : η + ξ ≤ 2*ν*rhoStarConst .d3)
    (hf : ∀ i, f.v i ∈ electronSector (V .d3 L × Fin 2) n) (hr : f.RecordedBy φ)
    (hc : (1-ν)*rhoStarConst .d3 * ExactHubbard.volume .d3 U L ≤ signedCharge .d3 L n)
    (ho : f.avg (localVacancies Finset.univ) ≤ ExactHubbard.volume .d3 U L)
    (he : projectedEnergy φ U (exchangeDensity 3) (kappaConst .d3) Finset.univ ≤
      δ * ExactHubbard.volume .d3 U L)
    (hdef : ∀ [Flex.Mesh], ∀ K : Cells .d3 L (polaronR .d3 U) w, K.offset = 0 →
      ∀ {ι : Type} [Fintype ι] (y : TJConf (Sites .d3 L) → EuclideanSpace ℂ ι),
        nsq y = 1 → occupation .d3 Finset.univ y ≤ ExactHubbard.volume .d3 U L →
        surfaceEnergy .d3 (polaronR .d3 U) (kappaConst .d3) Finset.univ y ≤
          δ * ExactHubbard.volume .d3 U L →
        mixBad (Exterior.side (polaronR .d3 U)) K τ (η/2) (coord y) Finset.univ ≤
          ξ * ExactHubbard.volume .d3 U L) :
    CellBounds L r q n₀ 0 hq (polaronR .d3 U) ν w η ω τ hτ .d3 φ := by
  rw [CellBounds]
  intro K _ hk hK p inst hp hl g hg u hu obs
  have hs := sectors hf hr g
  have hv := validCellParams_iff_cellParams.mpr hp
  have hz : (0 : Sites .d3 L) ∈ corners .d3 L q := by simp [corners]
  have h2 : 2*q ≤ L := by omega
  have hb : obs false ≤ ξ := by
    dsimp only [obs]
    rw [(mean_eq hp hl hq K hτ (η/2) g hu φ).2]
    refine original_defect ht φ hg hu hs (symGrid .d3 L q hd h2) K hL hk hK
      (polaronR_pos .d3 hU) hτ hv ?_ hz
    intro mesh t
    rw [GlueAverage.vol_univ]
    refine hdef K hK _ (amplitudes_unit (g := g) (d := .d3) (L := L) hg.sq_one (φ.shift hu t)) ?_ ?_
    · unfold ensemble Recorded.shift
      rw [count_measured (d := .d3) (g := g) hg,pull_count (d := .d3),
        ← count_measured (d := .d3) (g := g) hg,original_vacancy ht.1 hU hr hs hg]
      exact ho
    · unfold ensemble Recorded.shift
      rw [pull_energy (d := .d3) (g := g) ht.1 hU hg,original_surface ht.1 hU hr hs hg,torus_read ht.1 hU hr hg]
      exact he
  have ha := account ht hU hq hd h2 hw hη hτ hf hr K hk hK hp hl hg hu
  have hc' := (le_div_iff₀ (FromZero.volume_pos .d3 L hU)).mpr hc
  refine ⟨le_of_mul_le_mul_left ?_ (Sec1.rhoStarConst_pos .d3),hb.trans hξ⟩
  dsimp only [obs] at hb ⊢
  dsimp only at ha
  linarith only [ha,hb,hsmall,hc']

#print axioms account
#print axioms of_family

/-- The chosen window is independent of q. Only the two clauses of
Tests.Valid need an upgrade from an eventual bound at each U. The second
conjunct applies at any finite side with 8*q ≤ L, independently of that limit. -/
theorem cellBounds_tests (hν : 0 < ν) (hw : 8 ≤ w) :
    ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η ∈ Set.Ioc (0:ℝ) η₀,
    ∃ S₀ : ℝ, 1000*w ≤ S₀ ∧ ∀ ω : ℝ, 0 < ω →
    ∃ δ τ₀ : ℝ, 0 < δ ∧ δ ≤ 1/2 ∧ 0 < τ₀ ∧
    ∀ S ≥ S₀, ∀ τ : ℝ, ∀ hτ : 0 < τ, τ ≤ τ₀ →
    ∃ R₀ : ℝ, 1 ≤ R₀ ∧ ∀ U : ℝ, 0 < U → R₀ ≤ polaronR .d3 U →
    ∃ T : ExactHubbard.Coherent.DenseCell3.Tests,
    ∀ q : ℕ, (q:ℝ) / polaronR .d3 U ∈ Set.Icc S (2*S) →
    (∀ᶠ L : ℕ in atTop, ∀ [NeZero L] [Flex.Mesh], IsEvenTorusSize L →
      ∀ (D : WeakExchange.Grid .d3 L q) (K : Cells .d3 L (polaronR .d3 U) w),
        K.offset = 0 → T.Valid (η/2) δ D K) ∧
    ∀ (L : ℕ) [NeZero L], IsEvenTorusSize L → ∀ hq : 2 ≤ q, ∀ hd : q ∣ L, ∀ hL : 8*q ≤ L,
    (∀ [Flex.Mesh] (K : Cells .d3 L (polaronR .d3 U) w), K.offset = 0 →
      T.Valid (η/2) δ (symGrid .d3 L q hd (by omega)) K) →
    ∀ (n r n₀ : ℕ) (f : Ensemble .d3 L) (φ : Recorded .d3 L r),
      (∀ i, f.v i ∈ electronSector (V .d3 L × Fin 2) n) → f.RecordedBy φ →
      (1-ν)*rhoStarConst .d3 * ExactHubbard.volume .d3 U L ≤ signedCharge .d3 L n →
      f.avg (localVacancies Finset.univ) ≤ ExactHubbard.volume .d3 U L →
      projectedEnergy φ U (exchangeDensity 3) (kappaConst .d3) Finset.univ ≤
        δ * ExactHubbard.volume .d3 U L →
      CellBounds L r q n₀ 0 hq (polaronR .d3 U) ν w η ω τ hτ .d3 φ := by
  obtain ⟨e₀,he₀,hbad⟩ := ExactHubbard.Coherent.DenseCell3.unit_bad_eventually (α := HubbardTexture.alpha0)
    (by norm_num [thetaVal,HubbardTexture.alpha0]) (by norm_num [HubbardTexture.alpha0])
    Flex.fixed_at_ratio
  have hρ := Sec1.rhoStarConst_pos .d3
  refine ⟨min (2*e₀) (ν*rhoStarConst .d3), by positivity, ?_⟩
  intro η hη
  obtain ⟨hηe,hην⟩ := le_min_iff.mp hη.2
  obtain ⟨S₀,hS₀,hb⟩ := hbad (b := 1/16) (by norm_num) (by norm_num) hw
    (half_pos hη.1) (by linarith only [hηe])
  refine ⟨S₀,hS₀,?_⟩
  intro ω hω
  let ξ := min ω (ν*rhoStarConst .d3)
  have hξ : 0 < ξ := lt_min hω (mul_pos hν hρ)
  have hsmall : η + ξ ≤ 2*ν*rhoStarConst .d3 := by
    linarith only [hην, show ξ ≤ ν*rhoStarConst .d3 from min_le_right _ _]
  obtain ⟨δ,τ₀,hδ,hδ',hτ₀,hdef⟩ := hb ξ hξ
  refine ⟨δ,τ₀,hδ,hδ',hτ₀,?_⟩
  intro S hS τ hτ hτ'
  obtain ⟨R₀,hR₀⟩ := eventually_atTop.mp
    (((hdef τ hτ hτ').and (Exterior.root_grows.eventually_ge_atTop 2)).and
      (Exterior.root_grows.eventually_ge_atTop (2*(2*S))))
  refine ⟨max (max 1 R₀) (max 16 (⌈12/δ⌉₊:ℝ)), (le_max_left _ _).trans (le_max_left _ _),?_⟩
  intro U hU hR
  let R := polaronR .d3 U
  have hr : 0 < R := polaronR_pos .d3 hU
  obtain ⟨hbase,hlarge⟩ := max_le_iff.mp hR
  obtain ⟨hR1,hbig⟩ := max_le_iff.mp hbase
  obtain ⟨⟨hd,ht⟩,hts⟩ := hR₀ R hbig
  have heq : R = polaronR .d3 (4/exchangeJ U) := by
    simp only [R,exchangeJ,div_div_eq_mul_div]; congr 1; ring
  have hj : 0 < exchangeJ U := by unfold exchangeJ; positivity
  obtain ⟨T,hT⟩ := hd hj heq
  refine ⟨T,?_⟩
  intro q hqS
  have hwidth := hS.trans hqS.1
  have hrq : R ≤ (q:ℝ) := by
    simpa using (le_div_iff₀ hr).mp (show 1 ≤ (q:ℝ)/R by linarith only [hw,hS₀,hwidth])
  have hbds := Exterior.length_bounds hr (by linarith only [ht])
    (le_refl (Exterior.root R ^ 19)) hrq
  have hgeo := Exterior.geometry hR1 (by linarith only [hw] : 1 ≤ w) ht hts
    (hS₀.trans hwidth) hqS.2 hbds
  obtain ⟨hvalid,huse⟩ := hT q hwidth hgeo
  refine ⟨hvalid,?_⟩
  intro L inst htL hq2 hdL h8 htests n r n₀ f φ hf hrφ hc ho he
  have h3 : 3*q ≤ L := by omega
  have hq16 : 16 ≤ q := by
    exact_mod_cast (show (16:ℝ) ≤ q from (max_le_iff.mp hlarge).1.trans hrq)
  have h12 : ⌈12/δ⌉₊ ≤ L :=
    le_trans ((Nat.cast_le (α := ℝ)).mp ((max_le_iff.mp hlarge).2.trans hrq)) (by omega)
  have h20 : 20*(2*Exterior.side (polaronR .d3 U)+2) ≤ L := by
    have := hgeo.fine
    omega
  refine of_family htL hU hq2 hdL h3 hw hη.1.le hτ (min_le_left _ _) hsmall hf hrφ hc ho he ?_
  intro mesh K hK ι instι y hy
  let D := symGrid .d3 L q hdL (by omega)
  have H := huse L htL h20 h12 D K hK (htests K hK) y hy
  dsimp only at H
  rw [GlueAverage.vol_univ] at H
  exact H

#print axioms cellBounds_tests

/-- The constants for the two cubic measurements are fixed before choosing
the rounded grid. For each repulsion a single side threshold covers the
entire interval, every record length and every n₀. -/
theorem cellBounds (hν : 0 < ν) (hw : 8 ≤ w) :
    ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η ∈ Set.Ioc (0:ℝ) η₀,
    ∃ S₀ : ℝ, 1000*w ≤ S₀ ∧ ∀ ω : ℝ, 0 < ω →
    ∃ δ τ₀ : ℝ, 0 < δ ∧ δ ≤ 1/2 ∧ 0 < τ₀ ∧
    ∀ S ≥ S₀, ∀ τ : ℝ, ∀ hτ : 0 < τ, τ ≤ τ₀ →
    ∃ R₀ : ℝ, 1 ≤ R₀ ∧ ∀ U : ℝ, 0 < U → R₀ ≤ polaronR .d3 U →
    ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], IsEvenTorusSize L →
    ∀ q : ℕ, ∀ hq : 2 ≤ q, q ∣ L → (q:ℝ) / polaronR .d3 U ∈ Set.Icc S (2*S) →
    ∀ (n r n₀ : ℕ) (f : Ensemble .d3 L) (φ : Recorded .d3 L r),
      (∀ i, f.v i ∈ electronSector (V .d3 L × Fin 2) n) → f.RecordedBy φ →
      (1-ν)*rhoStarConst .d3 * ExactHubbard.volume .d3 U L ≤ signedCharge .d3 L n →
      f.avg (localVacancies Finset.univ) ≤ ExactHubbard.volume .d3 U L →
      projectedEnergy φ U (exchangeDensity 3) (kappaConst .d3) Finset.univ ≤
        δ * ExactHubbard.volume .d3 U L →
      CellBounds L r q n₀ 0 hq (polaronR .d3 U) ν w η ω τ hτ .d3 φ := by
  obtain ⟨η₀,hη₀,hη⟩ := cellBounds_tests hν hw
  refine ⟨η₀,hη₀,?_⟩
  intro η hη'
  obtain ⟨S₀,hS₀,hS⟩ := hη η hη'
  refine ⟨S₀,hS₀,?_⟩
  intro ω hω
  obtain ⟨δ,τ₀,hδ,hδ',hτ₀,h⟩ := hS ω hω
  refine ⟨δ,τ₀,hδ,hδ',hτ₀,?_⟩
  intro S hS' τ hτ hτ'
  obtain ⟨R₀,hR₀,hR⟩ := h S hS' τ hτ hτ'
  refine ⟨R₀,hR₀,?_⟩
  intro U hU hbig
  obtain ⟨T,hT⟩ := hR U hU hbig
  let R := polaronR .d3 U
  have hr : 0 < R := polaronR_pos .d3 hU
  let Q : Finset ℕ := (Finset.range (⌈2*S*R⌉₊+1)).filter fun q : ℕ => (q:ℝ)/R ∈ Set.Icc S (2*S)
  have hall : ∀ᶠ L : ℕ in atTop, ∀ q ∈ Q, ∀ [NeZero L], IsEvenTorusSize L →
      ∀ hq : 2 ≤ q, q ∣ L →
      ∀ (n r n₀ : ℕ) (f : Ensemble .d3 L) (φ : Recorded .d3 L r),
        (∀ i, f.v i ∈ electronSector (V .d3 L × Fin 2) n) → f.RecordedBy φ →
        (1-ν)*rhoStarConst .d3 * ExactHubbard.volume .d3 U L ≤ signedCharge .d3 L n →
        f.avg (localVacancies Finset.univ) ≤ ExactHubbard.volume .d3 U L →
        projectedEnergy φ U (exchangeDensity 3) (kappaConst .d3) Finset.univ ≤
          δ * ExactHubbard.volume .d3 U L →
        CellBounds L r q n₀ 0 hq R ν w η ω τ hτ .d3 φ := by
    rw [Filter.eventually_all_finset]
    intro q hq
    have hqS := (Finset.mem_filter.mp hq).2
    obtain ⟨hvalid,huse⟩ := hT q hqS
    filter_upwards [hvalid,eventually_ge_atTop (8*q)] with L hdefL h8
    intro inst htL hq2 hdL
    apply huse L htL hq2 hdL h8
    intro mesh K hK
    exact hdefL htL _ K hK
  filter_upwards [hall] with L hL
  intro inst htL q hq hdL hqS
  have hm : q ∈ Q := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le ?_),hqS⟩
    exact (Nat.cast_le (α := ℝ)).mp (((div_le_iff₀ hr).mp hqS.2).trans (Nat.le_ceil _))
  exact hL q hm htL hq hdL

#print axioms cellBounds

end OneDrop.Torus.DenseCell3
