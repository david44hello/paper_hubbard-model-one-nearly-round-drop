-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.DenseEnd
public import FromZero.CubicComparison
import Mathlib

@[expose] public section
noncomputable section

namespace OneDrop.Boundary

open Filter HubbardCoexistence HubbardFerro WeakExchange FixedU HubbardSurface
open HubbardCoexistence.Phys FixedU.BeforeCut
open ExactHubbard ExactHubbard.Coherent
open FixedU.Marginal FixedU.Marginal.RefCells
open WeakExchange.JointState WeakExchange.Geometry CellSurface GlueAverage
open scoped Classical Matrix ComplexConjugate ComplexOrder

set_option autoImplicit false

variable {d : Dim} {L q l n p : ℕ} [NeZero L] {R w τ η : ℝ}

section Number

open WeakExchange.Flex MeasureTheory HubbardDoping HubbardDoping.Spin HubbardDoping.Body

/-- Splitting the auxiliary register according to the number of holes preserves
both the label weight and the conditional pair. In a matrix entry the two
insertions into the same hole set have the same size whenever both survive. -/
private theorem split_pair {ι κ σ : Type} [Fintype ι] [Fintype κ] [Fintype σ]
    [DecidableEq σ] (e : κ ≃ σ × ι) (a : ℕ → σ)
    {F : ι → Region d L → ℂ} {G : κ → Region d L → ℂ}
    (h : ∀ j X, G j X = if a X.card = (e j).1 then F (e j).2 X else 0)
    (χ : Sites d L → Spinor) (hχ : ∀ x, ∑ i, ‖χ x i‖^2 = 1) :
    holeWeight G = holeWeight F ∧
      pauliPair (stdSign _) Finset.univ χ hχ G =
        pauliPair (stdSign _) Finset.univ χ hχ F := by
  have hw : holeWeight G = holeWeight F := by
    unfold holeWeight
    rw [Finset.sum_comm, Finset.sum_comm (f := fun i X => ‖F i X‖^2)]
    refine Finset.sum_congr rfl fun X _ => ?_
    simp_rw [h]
    rw [e.sum_comp (fun z => ‖if a X.card = z.1 then F z.2 X else (0:ℂ)‖^2),
      Fintype.sum_prod_type, Finset.sum_eq_single (a X.card)]
    · simp
    · intro k _ hk
      simp [Ne.symm hk]
    · simp
  let s := stdSign (Sites d L)
  have he (x y : Sites d L) (X : Region d L) :
      (∑ j, Body.amp s.sgn (G j) X x * conj (Body.amp s.sgn (G j) X y)) =
      ∑ i, Body.amp s.sgn (F i) X x * conj (Body.amp s.sgn (F i) X y) := by
    have ha (j : κ) (z : Sites d L) :
        Body.amp s.sgn (G j) X z =
          if a (X.card+1) = (e j).1 then Body.amp s.sgn (F (e j).2) X z else 0 := by
      by_cases hz : z ∈ X
      · simp [Body.amp,hz]
      simp only [Body.amp, ite_eq_right hz, h, Finset.card_insert_of_notMem hz, smul_ite, smul_zero]
    simp_rw [ha]
    rw [e.sum_comp (fun z =>
      (if a (X.card+1) = z.1 then Body.amp s.sgn (F z.2) X x else 0) *
      conj (if a (X.card+1) = z.1 then Body.amp s.sgn (F z.2) X y else 0)),
      Fintype.sum_prod_type, Finset.sum_eq_single (a (X.card+1))]
    · simp
    · intro k _ hk
      simp [Ne.symm hk]
    · simp
  have hΓ : unnormHoleGamma s Finset.univ χ G = unnormHoleGamma s Finset.univ χ F := by
    ext i j
    simp only [unnormHoleGamma,Matrix.of_apply,Finset.mem_univ,and_self,ite_true]
    congr 1
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun X _ => he _ _ X
  have hn : normHoleGamma s Finset.univ χ G = normHoleGamma s Finset.univ χ F := by
    unfold normHoleGamma
    rw [hw,hΓ]
  have hs : (⟨_,normHoleGamma_posSemidef s Finset.univ χ G⟩ :
      {M : Kernel d L // M.PosSemidef}) = ⟨_,normHoleGamma_posSemidef s Finset.univ χ F⟩ :=
    Subtype.ext hn
  have hroot := congrArg (fun M : {M : Kernel d L // M.PosSemidef} =>
    Classical.choose (posSemidef_exists_herm_sqrt' M.2)) hs
  refine ⟨hw,?_⟩
  unfold pauliPair
  congr 1

private def electronSlot (d : Dim) (L : ℕ) [NeZero L] (k : ℕ) : Slots d L :=
  ⟨Fintype.card (V d L) - k, by rw [Fintype.card_prod, Fintype.card_fin]; omega⟩

/-- The smooth reading acts separately on each fixed set of holes. -/
private lemma numbered_label [Mesh] (r : Recorded d L n) (g : TJConf (V d L) → ℝ)
    (v : Sites d L) (s : Outcome d L l τ v) (ω : Sites d L → Label (Sites d L))
    (j : Fin (Fintype.card (Slots d L × Fin n))) (X : Region d L) :
    let e := (Fintype.equivFin (Slots d L × Fin n)).symm
    let A := coord (amplitudes g (numbered r).ψ)
    let B := coord (amplitudes g r.ψ)
    labelList l v (mixRead l τ Finset.univ v s A) ω j X =
      if electronSlot d L X.card = (e j).1 then
        labelList l v (mixRead l τ Finset.univ v s B) ω (e j).2 X else 0 := by
  intro e A B
  have hv : holeVec (A j) X =
      if electronSlot d L X.card = (e j).1 then holeVec (B (e j).2) X else 0 := by
    funext σ
    have hx : slot d (emb (mkConf X σ)) = electronSlot d L X.card := by
      have hc := card_emb (mkConf X σ)
      rw [holes_mkConf] at hc
      exact Fin.ext (show (emb (mkConf X σ)).card = Fintype.card (Sites d L) - X.card by omega)
    rw [HubbardDoping.holeVec_eq,ite_apply,HubbardDoping.holeVec_eq]
    change (if ∀ x ∈ X, σ x = 0 then
        (g (mkConf X σ):ℂ) * numberedComponents r (e j) (emb (mkConf X σ)) else 0) = _
    by_cases h : electronSlot d L X.card = (e j).1
    · simp only [numberedComponents,WithLp.ofLp_toLp,hx,ite_eq_left h]
      rfl
    · simp [numberedComponents,hx,h]
  unfold labelList mixRead readWave labelAmp
  rw [Reading.holeVec_readWave,Reading.holeVec_readWave]
  unfold Reading.readSpinState
  rw [hv]
  split
  · rfl
  · simp [ampl]

set_option maxHeartbeats 1200000 in
theorem numbered_mixBad [Mesh] (r : Recorded .d3 L n) (g : TJConf (V .d3 L) → ℝ)
    (l : ℕ) (K : Cells .d3 L R w) (τ η : ℝ) (Y : Region .d3 L) :
    mixBad l K τ η (coord (amplitudes g (numbered r).ψ)) Y =
      mixBad l K τ η (coord (amplitudes g r.ψ)) Y := by
  unfold mixBad
  refine congrArg (Outside.unifSiteLaw .d3 L).mean (funext fun v =>
    Finset.sum_congr rfl fun s _ => integral_congr_ae (Eventually.of_forall fun ω => ?_))
  have H := split_pair (Fintype.equivFin (Slots .d3 L × Fin n)).symm (electronSlot .d3 L)
    (numbered_label r g v s ω) _ (labelSpinor_unit .d3 L l v ω)
  dsimp only [mixWeight,mixPair]
  rw [H.1,H.2]

end Number

section Surface

open WeakExchange.Flex
variable {g : TJConf (V .d3 L) → ℝ} {u : V .d3 L → Occupation .d3 L → ℝ}

set_option maxHeartbeats 1500000 in
/-- Number pinning commutes with the translated record. The defect observed
at any grid corner therefore equals the original observation at zero. -/
theorem numbered_fraction (ht : IsEvenTorusSize L) (r : Recorded .d3 L n)
    (hg : IsLocalGauge (torusGraph 3 L) g)
    (hu : ∀ t, Spin.shiftSigns (d := .d3) t (u t))
    (D : WeakExchange.Grid .d3 L q) (K : Cells .d3 L R w)
    (hL : 3*q ≤ L) (hk : K.k ∣ q) (hK : K.offset = 0)
    (hτ : 0 < τ) (hv : ValidCellParams L p l) (η : ℝ)
    {a : Sites .d3 L} (ha : a ∈ corners .d3 L q) :
    badFraction hv hτ q K η (ensemble g hu (numbered r)) a =
      badFraction hv hτ q K η (ensemble g hu r) 0 := by
  have hz : (0 : Sites .d3 L) ∈ corners .d3 L q := by simp [corners]
  have hak : a ∈ corners .d3 L K.k :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun i => hk.trans ((Finset.mem_filter.mp ha).2 i)⟩
  have hmove := Defect.move_enlarged D hL ha hz
  rw [sub_zero] at hmove
  let G := ensemble g hu (numbered r)
  have hcov (t : Sites .d3 L) (i) : WaveMove a (coord (G (t+a)) i) (coord (G t) i) := by
    let h := (numbered_sectors r g i).choose
    have he : ∀ y, (holes y).card ≠ h → LocalGauge.gauged g ((numbered r).ψ i) y = 0 :=
      (numbered_sectors r g i).choose_spec
    exact Classical.choice (motion_covariant ht he hg hu t a)
  unfold badFraction RefCells.fraction
  rw [Defect.window_volume D R hL ha, Defect.window_volume D R hL hz]
  refine Eq.trans ?_ (Defect.mean_perm (Equiv.addRight a) _)
  refine congrArg (Outside.unifSiteLaw .d3 L).mean (funext fun t => ?_)
  change recordBeta hv hτ q K η (G t) a / _ =
    recordBeta hv hτ q K η (ensemble g hu r (t+a)) 0 / _
  rw [mesh_beta,mesh_beta]
  refine congrArg (· / _) (congrArg (· / _) (Finset.sum_congr rfl fun ω _ => ?_))
  let _ := jitterMesh hv ω
  rw [hmove, ← mix_bad_move (hcov t) hK hak l τ η]
  unfold G ensemble Recorded.shift
  rw [numbered_moved,numbered_mixBad]

/-- Only the false clause is used. The cubic readout divides its tolerance
argument by two before applying the reference measurement. -/
theorem surface_fraction {ν ω ξ : ℝ} {n₀ s₀ : ℕ}
    (ht : IsEvenTorusSize L) (r : Recorded .d3 L n)
    (hg : IsLocalGauge (torusGraph 3 L) g)
    (hu : ∀ t, Spin.shiftSigns (d := .d3) t (u t))
    (D : WeakExchange.Grid .d3 L q) (K : Cells .d3 L R w)
    (hL : 3*q ≤ L) (hdy : OneDrop.dyadic K.k) (hk : K.k ∣ q) (hK : K.offset = 0)
    (hτ : 0 < τ) (hq : 2 ≤ q) (hp : CellParams L p (Exterior.side R))
    (hl : 2*Exterior.side R ≤ L) (hξ : 0 ≤ ξ) (hω : ω ≤ ξ)
    (hc : Torus.CellBounds L n q n₀ s₀ hq R ν w (2*η) ω τ hτ .d3 r)
    (O : Region .d3 L) :
    surfaceMean q O (badFraction (validCellParams_iff_cellParams.mpr hp) hτ q K η
      (ensemble g hu (numbered r))) ≤ ξ := by
  let _ : NeZero p := ⟨by have := hp.m_pos; omega⟩
  rw [Torus.CellBounds] at hc
  have h := (hc K hdy hk hK p hp hl g hg u hu).2
  rw [show 2*η/2 = η by ring, (Torus.DenseCell3.mean_eq hp hl hq K hτ η g hu r).2] at h
  apply surfaceMean_le hξ
  intro a ha
  rw [numbered_fraction ht r hg hu D K hL hk hK hτ _ η (Finset.mem_filter.mp ha).1]
  exact h.trans hω

end Surface

open CrudeApply FullCharge GluePrice FromZero.Patch

/-- The tested ensemble and its record are independent of the minimizing
reference. The entire interior is priced at the finite-volume pressure. -/
def PhysicalComparison (D₀ : FromZero.Setup) (Z : FromZero.Potential .d3 L)
    (U m b C C₂ w ς ζ η : ℝ) (hτ : 0 < τ) (hq : 2 ≤ q) : Prop :=
  let R := polaronR .d3 U
  let l := Exterior.side R
  ∀ {g : TJConf (V .d3 L) → ℝ} {u : V .d3 L → Occupation .d3 L → ℝ},
    IsLocalGauge (torusGraph 3 L) g → (∀ t, Spin.shiftSigns (d := .d3) t (u t)) →
    ∀ {p n : ℕ} (hp : CellParams L p l) (K : Cells .d3 L R w)
      (_G : WeakExchange.Grid .d3 L q), OneDrop.dyadic K.k → K.k ∣ q → K.offset = 0 →
    ∀ (S : Region .d3 L), S ⊆ corners .d3 L q →
    let O := S.biUnion (cube q)
    let ρ := Exterior.law hq p l O
    let hv := validCellParams_iff_cellParams.mpr hp
    O.Nonempty → Oᶜ.Nonempty →
    ∀ {f : Ensemble .d3 L} {ψ : Recorded .d3 L n}, f.RecordedBy ψ →
      SectorMixture (projectedFamily ψ g) →
    -Dense.press Z U m * ρ.mean (WeakExchange.vol .d3 R) ≤
      ρ.mean (denseSide Z U m f) +
      interfaceCost C D₀.C₀ C₂ b w ς ζ η R q O K hv hτ (amplitudes g ψ.ψ)

private lemma wall_fee (d : Dim) (D₀ : FromZero.Setup) (hw : 0 < w) (hR : 0 < R)
    (hbig : 2 * walls d D₀.C₀ (Dense.denseWall d D₀) * w ≤ R) :
    walls d D₀.C₀ (Dense.denseWall d D₀) / R + shellLimit d w * shellCoeff d * w ≤ 1/w := by
  have h₁ : walls d D₀.C₀ (Dense.denseWall d D₀) / R ≤ 1/(2*w) := by
    rw [div_le_div_iff₀ hR (by positivity)]
    linarith only [hbig]
  have h₂ : shellLimit d w * shellCoeff d * w = 1/(2*w) := by
    have hs := shellCoeff_pos d
    unfold shellLimit
    field_simp
  linarith only [h₁,h₂,show 1/(2*w) + 1/(2*w) = 1/w by ring]

private lemma exact_price {a v p E T c A : ℝ} (hc : c ≤ 1/w) (hA : 0 ≤ A)
    (h : -p*a - 0*v ≤ E + T + c*A) :
    -p*a ≤ E + (T + 1/w*A) := by
  rw [zero_mul,sub_zero,add_assoc] at h
  exact h.trans (add_le_add le_rfl (add_le_add le_rfl (mul_le_mul_of_nonneg_right hc hA)))

set_option maxHeartbeats 3600000 in
/-- Finite cubic comparison. The two tolerances are chosen before the
reading parameter, and the radius threshold precedes the grid and torus.
There is no limiting procedure in the side or in the pressure. -/
theorem cubic_comparison {b ς ζ : ℝ} (hb : 0 < b) (hw : 24 ≤ w)
    (hs : 0 < ς) (hs' : ς < 1) (hpath : pathConst .d3 * ς ≤ 1/2)
    (hshell : ((24 * (Dim.d3.toNat:ℝ) + 4) * 21 + 2) * ς ≤ 1/4)
    (hz : 0 < ζ) (hzw : ζ*w ≤ 1/100) :
    ∃ η₀ δ₀ : ℝ, 0 < η₀ ∧ 0 < δ₀ ∧ δ₀ ≤ kappaConst .d3 / 2 ∧
    ∀ {C₂ η τ : ℝ}, 0 ≤ C₂ → 0 < η → η ≤ η₀ → ∀ hτ : 0 < τ,
    ∃ R₀ : ℝ, 1 ≤ R₀ ∧ ∀ U : ℝ, R₀ ≤ polaronR .d3 U →
    let R := polaronR .d3 U
    let D₀ := FromZero.setupFor .d3
    ∀ (q : ℕ) (hq : 2 ≤ q), 1000*w ≤ (q:ℝ)/R → CorrectPeriod R (ς*ζ) q →
    ∀ (L : ℕ) [NeZero L], 3*q ≤ L →
    ∀ (Z : FromZero.Potential .d3 L) (m δ ν ω : ℝ) (n₀ s₀ : ℕ) (f : Ensemble .d3 L),
      δ ≤ δ₀ → Dense.Physical Z U m (4*b) (4*b) δ f →
      ω ≤ RefCells.tolerance .d3 w b η ς ζ →
      (∀ r : ℕ, ∀ φ : Recorded .d3 L r, f.RecordedBy φ →
        Torus.CellBounds L r q n₀ s₀ hq R ν w (2*η) ω τ hτ .d3 φ) →
      seaBulkDefect .d3 L R (adjusted .d3 D₀ U m) + 2*(D₀.C/U) +
        Dense.press Z U m ≤ shellLimit .d3 w →
      PhysicalComparison D₀ Z U m b (Dense.denseLoad .d3) C₂ w ς ζ η hτ hq := by
  let D₀ := FromZero.setupFor .d3
  have hw' : 0 < w := by linarith only [hw]
  have hρ := Sec1.rhoStarConst_pos .d3
  have hκ := Sec1.kappaConst_pos .d3
  obtain ⟨e₁,s₁,he₁,hs₁,hbud⟩ := cubic_budget D₀ hb hw hs hs' hpath hshell hz hzw
    (Dense.denseLoad_pos .d3).le
  obtain ⟨e₂,s₂,R₁,he₂,hs₂,_,hdraw⟩ := FullCharge.draw_thresholds .d3 hw hs hs' hz hzw
  let t := min (min e₁ e₂) (rhoStarConst .d3/4)
  have ht : 0 < t := lt_min (lt_min he₁ he₂) (by positivity)
  have htρ : 2*t < rhoStarConst .d3 := by
    linarith only [show t ≤ rhoStarConst .d3 / 4 from min_le_right _ _,hρ]
  refine ⟨min (cellsEta0 .d3 w t / 2) (b*rhoStarConst .d3/2),
    min (min s₁ s₂) (kappaConst .d3/2),
    lt_min (half_pos (cellsEta0_pos .d3 hw'.le ht)) (by positivity),
    lt_min (lt_min hs₁ hs₂) (half_pos hκ), min_le_right _ _,?_⟩
  intro C₂ η τ h₂ hη he hτ
  obtain ⟨hsmall,hbη⟩ := le_min_iff.mp he
  have hbud' := hbud ht ((min_le_left _ _).trans (min_le_left _ _)) htρ hη
    (by linarith only [hsmall]) hbη h₂ hτ
  obtain ⟨r₀,hr₀⟩ := eventually_atTop.mp ((hbud'.and (mesh_lengths hw)).and
    ((eventually_ge_atTop R₁).and
      (eventually_ge_atTop (2*walls .d3 D₀.C₀ (Dense.denseWall .d3 D₀)*w))))
  refine ⟨max 1 r₀, le_max_left _ _,?_⟩
  intro U hR R D q hq hscale hper L inst hL Z m δ ν ω n₀ s₀ f hδ V hω hc hsea
  obtain ⟨⟨hbU,hl,hu⟩,hrU,hbig⟩ := hr₀ R ((le_max_right _ _).trans hR)
  have hr : 0 < R := zero_lt_one.trans_le ((le_max_left _ _).trans hR)
  have hU : 0 < U := by linarith only [V.large]
  have hd := V.trial.applies.2.1
  have htL : IsEvenTorusSize L := ⟨Nat.le_of_dvd (NeZero.pos L) hd,
    even_iff_two_dvd.mpr ((by decide : 2 ∣ 4).trans hd)⟩
  obtain ⟨hδ',hδκ⟩ := le_min_iff.mp hδ
  have hm : 0 ≤ adjusted .d3 D₀ U m := by
    linarith only [(abs_le.mp V.adjusted_near).1,hδκ,hκ]
  have hM : 0 ≤ shellLimit .d3 w := by
    have := shellCoeff_pos .d3
    unfold shellLimit
    positivity
  have hn : (1-9*b)*rhoStarConst .d3 ≤ vacancyDensity U f :=
    le_trans (mul_le_mul_of_nonneg_right (by linarith only [hb]) hρ.le) V.lower
  obtain ⟨j,φ,hφ⟩ := ExactHubbard.Leaf.recorded_exists f
  unfold PhysicalComparison
  intro R' l g u hg hsg p n hp K G hdy hk hoff S hS O ρ hv ho ho' F ψ hψ hsector
  have hdraw' := hdraw (L := L) hrU
    (show t ≤ e₂ from (min_le_left _ _).trans (min_le_right _ _)) hm
    (V.adjusted_near.trans (le_min_iff.mp hδ').2) (by omega) G.divides hscale hl hu hper
  have hfit : 2*Exterior.side R ≤ L := by have := hdraw'.geometry.2.2.2.1; omega
  have hB := surface_fraction htL φ hg hsg G K hL hdy hk hoff hτ hq hp hfit
    (RefCells.tolerance_pos .d3 hw' hb hη ς ζ).le hω (hc j φ hφ) O
  have H := hbU V.trial htL V.large rfl hg hsg
    (V.adjusted_near.trans (le_min_iff.mp hδ').1) hdraw' hq hp K K G hk hoff hper
    S hS ho ho' hψ hsector hφ hM (le_refl 0) (Dense.denseWall_nonneg .d3 D₀)
    hsea V.bound (V.pinned hφ hg).load _ hn
    (Coherent.translated_density htL hU hφ hg hsg) hB
  exact exact_price (wall_fee .d3 D₀ hw' hr hbig) (area_nonneg q hr O) H

end OneDrop.Boundary

#print axioms OneDrop.Boundary.numbered_mixBad
#print axioms OneDrop.Boundary.numbered_fraction
#print axioms OneDrop.Boundary.surface_fraction
#print axioms OneDrop.Boundary.PhysicalComparison
#print axioms OneDrop.Boundary.cubic_comparison
