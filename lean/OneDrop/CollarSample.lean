-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.PairArea
public import OneDrop.ActualSea
public import OneDrop.CollarSampleSelect
public import OneDrop.CollarSampleMean
public import OneDrop.CollarSampleExterior
public import FromZero.Collar
public import WeakExchange.NearChargeMean
public import WeakExchange.OutsideCut

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OneDrop.Pairs.Experiment

open HubbardCoexistence HubbardFerro FixedU
open WeakExchange WeakExchange.TruncatedPair WeakExchange.HotCubes
open FromZero.Leaf
open scoped Classical

variable {d : Dim} {L : ℕ} [NeZero L] {A : Trial d L} {f : Vec d L}
    {B : GridPlan d} {a : ℝ} (E : Experiment A f)

abbrev CollarDraw (s : A.Leaf f) (ω : E.Outcome s) :=
  SmoothDraw A.par.w A.par.ς A.kc A.R (E.retained s ω) ω.Iᶜ

abbrev CollarDraws := (s : A.Leaf f) → (ω : E.Outcome s) → E.CollarDraw s ω

/-- Realize the given section 15.3 profiles on O's *same* outcome space. -/
def assembleCollar (ha : A.compatible B a) (C : E.CollarDraws) : E.PairFamily :=
  fun s ω => (C s ω).toPair isRadialCutoff_smooth
    (whitneyKernel_isSubMarkovKernel (CollarSea.compatible_dvd ha) A.par.ς (ω.Iᶜ)ᶜ) A.W A.μ

theorem assembleCollar_spec (ha : A.compatible B a) (C : E.CollarDraws)
    (s : A.Leaf f) (ω : E.Outcome s) :
    E.isCollar s ω (E.assembleCollar ha C s ω) := by
  exact ⟨C s ω, rfl, rfl, (C s ω).toPair_Γ _ _ _ _, (C s ω).toPair_preserves _ _ _ _⟩

/-- The exact matrix and spinor in isCollar already determine the common direction
and the full two-site kernel. No uniqueness of a matrix square root is needed. -/
theorem sea_of_isCollar (ha : A.compatible B a) (hw : 24 ≤ A.par.w)
    {s : A.Leaf f} {ω : E.Outcome s} {Q : Pair d L} (h : E.isCollar s ω Q) :
    E.sea s ω Q := by
  obtain ⟨C, hΩ, hχ, hΓ, _⟩ := h
  have hK := whitneyKernel_isSubMarkovKernel (CollarSea.compatible_dvd ha) A.par.ς (ω.Iᶜ)ᶜ
  let r := C.toPair isRadialCutoff_smooth hK A.W A.μ
  have hw' : 0 < A.par.w := by linarith
  have hR := ActualSea.radius_pos ha
  obtain ⟨u, hu, hp, hg⟩ := C.toPair_joinsSea isRadialCutoff_smooth hK A.W A.μ (by positivity)
  have he : Q.Γ = r.Γ := hΓ.trans (C.toPair_Γ isRadialCutoff_smooth hK A.W A.μ).symm
  refine ⟨u, hu, fun x hx => ?_, ?_⟩
  · rw [Pair.siteP, hΩ, hχ]
    exact hp x hx
  · rw [he]
    exact hg

/-- The hot set uses the unshifted dense region for the surface cubes and the
complement of the snapped draw for the retained side, as in ExteriorDraw. -/
def collarHot (s : A.Leaf f) (ω : E.Outcome s) : Region d L :=
  let p := E.retained s ω
  let Q := NearSurface.cubeCost A.W A.par.ς A.kc A.par.ζc A.R A.G.q p ω.Iᶜ
  let D := badCost A.K A.par.η A.G.q p ω.Iᶜ
  hotSet A.G.q A.R (inside A.G s.val ω.r.val) Q D

/-- A total construction, including draws off the support. Use the actual hot
cutoff. The exceptional set may be the whole torus for the geometric assertions. -/
def patchDraws (ha : A.compatible B a) (hw : 24 ≤ A.par.w)
    (hwR : 64 ≤ A.par.w * A.R) : E.CollarDraws :=
  fun s ω => patchCollar (ActualSea.radius_pos ha) hw hwR ω.Iᶜ Finset.univ
    (hotBoundary_subset_I A.R A.G.q (ω.Iᶜ)ᶜ (E.collarHot s ω))
    WeakExchange.textureCutoff (kernel A.par.ς A.kc ω.Iᶜ) (E.retained s ω)
    (SpinGrid.spin_unit A.par.w (0, 0)) (fun x _ hx => (hx (Finset.mem_univ x)).elim)

theorem patchDraws_cutoff (ha : A.compatible B a) (hw : 24 ≤ A.par.w)
    (hwR : 64 ≤ A.par.w * A.R) (s : A.Leaf f) (ω : E.Outcome s) :
    (E.patchDraws ha hw hwR s ω).χ_S =
      interiorCutoff A.R (hotBoundary d A.R A.G.q (ω.Iᶜ)ᶜ (E.collarHot s ω)) := rfl

/-- Proposition 3.4(c) on every outcome, without additional randomness. -/
theorem exists_collar_sea (ha : A.compatible B a) (hw : 24 ≤ A.par.w)
    (hwR : 64 ≤ A.par.w * A.R) :
    ∃ Q : E.PairFamily, ∀ s ω, E.isCollar s ω (Q s ω) ∧ E.sea s ω (Q s ω) := by
  let C := E.patchDraws ha hw hwR
  refine ⟨E.assembleCollar ha C, fun s ω => ?_⟩
  have h := E.assembleCollar_spec ha C s ω
  exact ⟨h, E.sea_of_isCollar ha hw h⟩

/-- The cutoff acts on the factor. The retained support is exactly the
small-exchange region left by the void mask. -/
theorem retained_support (s : A.Leaf f) (ω : E.Outcome s) :
    (E.retained s ω).Ω =
      ((E.read s ω.t).table.row ω.i).low ∩ (A.voidSet s.val ω.t)ᶜ := by
  let e := (E.read s ω.t).table.row ω.i
  exact e.raw.restrictSupport_Ω (Ω := e.low ∩ (A.voidSet s.val ω.t)ᶜ)
    (by rw [e.full]; exact Finset.subset_univ _)

/-- Exact exterior support, independent of the patch and sea direction. -/
theorem collar_support {s : A.Leaf f} {ω : E.Outcome s} {Q : Pair d L}
    (h : E.isCollar s ω Q) :
    Q.Ω \ ω.I = ((E.read s ω.t).table.row ω.i).low ∩
      (ω.I ∪ A.voidSet s.val ω.t)ᶜ := by
  obtain ⟨_, _, _, _, hp⟩ := h
  ext x
  by_cases hx : x ∈ ω.I
  · simp [hx]
  · have he := (hp.1 x (Finset.mem_compl.mpr hx)).1
    rw [E.retained_support] at he
    simp [hx, he]

/-- Any site within ten base widths of the exterior support lies in N's
fixed fringe. This also covers small neighborhoods for local trace estimates. -/
theorem collar_support_near (ha : A.compatible B a) {s : A.Leaf f}
    {ω : E.Outcome s} {Q : Pair d L} (hω : E.positive s ω) (h : E.isCollar s ω Q)
    {x y : Sites d L} (hx : x ∈ Q.Ω \ ω.I)
    (hd : HubbardSurface.torusMaxDist x y ≤ 10 * A.G.q) :
    y ∈ collar A.G s.val := by
  have hfit : 8 * Exterior.side A.R ≤ A.G.q := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hq, _⟩ := ha
    exact hq
  have hi := snapped_near A.small hfit hω.2.2.1
  obtain ⟨hr, hm⟩ := Finset.mem_Icc.mp ω.r.property
  have hM := A.hM
  rw [E.collar_support h] at hx
  exact layer_collar hi hr (by omega) (Finset.mem_inter.mp hx).2 hd

theorem collar_support_subset (ha : A.compatible B a) {s : A.Leaf f}
    {ω : E.Outcome s} {Q : Pair d L} (hω : E.positive s ω) (h : E.isCollar s ω Q) :
    Q.Ω \ ω.I ⊆ collar A.G s.val :=
  fun _ hx => E.collar_support_near ha hω h hx (by simp)

/- The counting estimate in N takes a positive repulsion. Compatibility
gives positive R. Both the base scale and the payment depend on U only
through R, so apply that estimate at the positive representative of R.
No change is made to the record, branch vector, or sampling law. -/
private theorem same_scale_payment (ha : A.compatible B a) (t : A.G.Record) :
    ∃ U : ℝ, 0 < U ∧ polaronR d U = A.R ∧ A.G.scale U 0 = A.s₁ ∧
      FromZero.Labels.P A.G U t = FromZero.Labels.P A.G A.U t := by
  have hR := ActualSea.radius_pos ha
  let U := 4 * A.R ^ (d.toNat + 2)
  have he : polaronR d U = A.R := by
    have hd : ((d.toNat + 2 : ℕ) : ℝ) = d.toReal + 2 := by
      cases d <;> norm_num [Dim.toNat, Dim.toReal]
    rw [polaronR, exchangeJ, show 4 / U = (A.R ^ (d.toNat + 2))⁻¹ by
      unfold U; field_simp, neg_div, Real.rpow_neg (by positivity),
      Real.inv_rpow (by positivity), inv_inv, ← hd, ← Real.rpow_natCast,
      ← Real.rpow_mul hR.le, one_div, mul_inv_cancel₀ (by positivity), Real.rpow_one]
  have hs : A.G.scale U 0 = A.G.scale A.U 0 := by
    rw [ExactHubbard.Layout.scale, ExactHubbard.Layout.scale, he]; rfl
  refine ⟨U, by unfold U; positivity, he, hs, ?_⟩
  funext X
  simp only [FromZero.Labels.P, FromZero.Labels.pay, FromZero.Labels.u, hs]

include E in
theorem collar_volume_le (ha : A.compatible B a) (s : A.Leaf f) :
    WeakExchange.vol d A.R (collar A.G s.val) ≤ collarFactor d A.par.M (2 * a) * A.pay f s := by
  obtain ⟨U, hu, hR, hs, hp⟩ := same_scale_payment ha s.val
  have hs₁ : 1 ≤ A.s₁ := ha.2.2.2.1.1.2.2.2.1
  have hM : A.G.M = A.par.M := ha.2.2.2.1.2.1
  have hc := collar_average hu (hs₁.trans_eq hs.symm) s.val (E.unit s)
  rw [hs, hR, hp, hM, mul_right_comm] at hc
  have hpay : 0 ≤ A.pay f s := by
    rw [Trial.pay, ← hp]
    exact FromZero.avg_nonnegative _ (fun X => FromZero.pay_nonnegative A.G hu s.val X _)
  refine ((div_le_iff₀ (pow_pos (ActualSea.radius_pos ha) d.toNat)).mpr hc).trans ?_
  exact mul_le_mul_of_nonneg_right
    (collarFactor_mono d A.par.M (zero_le_one.trans hs₁) ha.2.1.2) hpay

/-- Proposition 3.4(d), pointwise part. This applies also to any subsequently
selected price-controlled collar. -/
theorem positive_collar_volume_le (ha : A.compatible B a)
    {s : A.Leaf f} {ω : E.Outcome s} {Q : Pair d L}
    (hω : E.positive s ω) (h : E.isCollar s ω Q) :
    WeakExchange.vol d A.R (Q.Ω \ ω.I) ≤ collarFactor d A.par.M (2 * a) * A.pay f s := by
  exact (div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (Finset.card_le_card (E.collar_support_subset ha hω h)))
    (pow_pos (ActualSea.radius_pos ha) _).le).trans (E.collar_volume_le ha s)

/-- On the retained side both multipliers decrease the local trace. After the
void mask this only charges the raw reading in the fixed leaf fringe. -/
theorem positive_collar_trace_le (ha : A.compatible B a)
    {s : A.Leaf f} {ω : E.Outcome s} {Q : Pair d L}
    (hω : E.positive s ω) (h : E.isCollar s ω Q) :
    Q.localTrace ω.Iᶜ ≤
      ((E.read s ω.t).table.row ω.i).raw.localTrace (collar A.G s.val) := by
  let e := (E.read s ω.t).table.row ω.i
  let Z := (A.voidSet s.val ω.t)ᶜ
  have hsub : ω.Iᶜ ∩ (e.low ∩ Z) ⊆ collar A.G s.val := by
    refine Finset.Subset.trans ?_ (E.collar_support_subset ha hω h)
    rw [E.collar_support h]
    intro x hx
    obtain ⟨hi, he⟩ := Finset.mem_inter.mp hx
    obtain ⟨hl, hz⟩ := Finset.mem_inter.mp he
    exact Finset.mem_inter.mpr ⟨hl, Finset.mem_compl.mpr fun hu =>
      (Finset.mem_union.mp hu).elim (Finset.mem_compl.mp hi) (Finset.mem_compl.mp hz)⟩
  obtain ⟨_, _, _, _, _, u, hu, _, hΓ⟩ := h
  let p := E.retained s ω
  calc
    Q.localTrace ω.Iᶜ = (Outside.scalePair p u hu).localTrace ω.Iᶜ := by
      refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun i _ => ?_
      rw [hΓ x hx x hx, Outside.scalePair_Γ_apply]
    _ ≤ p.localTrace ω.Iᶜ := Outside.scalePair_localTrace_le _ _ _ _
    _ ≤ (e.cut Z).localTrace ω.Iᶜ := by
      let H := Absorb.Heat.hotCore d L A.G.q A.G.M A.R A.par.C₂
        (phase A.G s.val) (E.read s ω.t).waves ω.r.val
      exact Outside.scalePair_localTrace_le (e.cut Z) (Absorb.psiHot A.G.q H)
        (Absorb.psiHot_mem_Icc A.G.q H) ω.Iᶜ
    _ = e.raw.localTrace (ω.Iᶜ ∩ (e.low ∩ Z)) := e.raw.restrictSupport_localTrace _ _
    _ ≤ e.raw.localTrace (collar A.G s.val) := e.raw.localTrace_mono hsub

/-- The requested support version of (c), with the deterministic part of (d)
and the exterior trace charged to the same geometric band. -/
theorem exists_collar_volume (ha : A.compatible B a) (hw : 24 ≤ A.par.w)
    (hwR : 64 ≤ A.par.w * A.R) :
    ∃ Q : E.PairFamily, ∀ s ω, E.positive s ω →
      E.isCollar s ω (Q s ω) ∧ E.sea s ω (Q s ω) ∧
      (Q s ω).Ω \ ω.I ⊆ collar A.G s.val ∧
      WeakExchange.vol d A.R ((Q s ω).Ω \ ω.I) ≤ collarFactor d A.par.M (2 * a) * A.pay f s ∧
      (Q s ω).localTrace ω.Iᶜ ≤
        ((E.read s ω.t).table.row ω.i).raw.localTrace (collar A.G s.val) := by
  obtain ⟨Q, hQ⟩ := E.exists_collar_sea ha hw hwR
  refine ⟨Q, fun s ω hω => ?_⟩
  obtain ⟨h, hsea⟩ := hQ s ω
  exact ⟨h, hsea, E.collar_support_subset ha hω h, E.positive_collar_volume_le ha hω h,
    E.positive_collar_trace_le ha hω h⟩

#print axioms positive_collar_trace_le
#print axioms exists_collar_volume

/-! ### A family admitting the original exterior estimates for either coefficient -/

/-- The price in DrawPrice, with the interior hot-cube coefficient u added. -/
def collarBill (s : A.Leaf f) (ω : E.Outcome s) (c b u : ℝ)
    (v : Region d L → Sites d L → Fin 3 → ℝ) (i : SpinGrid.Index A.par.w) : ℝ :=
  let p := E.retained s ω
  drawPrice A.G.q A.R A.par.w (inside A.G s.val ω.r.val)
    (NearSurface.cubeCost A.W A.par.ς A.kc A.par.ζc A.R A.G.q p ω.Iᶜ)
    (badCost A.K A.par.η A.G.q p ω.Iᶜ) (emptyCost A.K A.par.η A.G.q p ω.Iᶜ)
    (directionCost A.K A.G.q v i ω.Iᶜ) (c + u) c b

variable (ha : A.compatible B a) (hw : 24 ≤ A.par.w) (hwR : 64 ≤ A.par.w * A.R)
    (c b : ℝ)

/-- Fix c and b before the outcome. Minimize over the finite list of available
direction prices and the explicit construction, keeping the actual hot cutoff. -/
def selectedDraws : E.CollarDraws := fun s ω =>
  Classical.choose (CollarSample.select_exterior A.W A.K A.μ A.par.η A.par.ς A.par.ζc
    A.kc A.G.q (inside A.G s.val ω.r.val) (E.retained s ω) c b ω.Iᶜ
    (E.patchDraws ha hw hwR s ω) (E.patchDraws_cutoff ha hw hwR s ω))

theorem selectedDraws_spec (s : A.Leaf f) (ω : E.Outcome s) :
    let C := E.selectedDraws ha hw hwR c b s ω
    C.χ_S = interiorCutoff A.R (hotBoundary d A.R A.G.q (ω.Iᶜ)ᶜ (E.collarHot s ω)) ∧
    exteriorPrice A.W A.μ C ≤ exteriorPrice A.W A.μ (E.patchDraws ha hw hwR s ω) ∧
    ∀ (W : Window), W.n = A.W.n → W.s = A.W.s → ∀ v i,
      ExteriorDraw W A.K A.μ A.par.η A.par.ς A.par.ζc A.kc A.G.q
        (inside A.G s.val ω.r.val) (E.retained s ω) c b v i ω.Iᶜ →
      exteriorPrice A.W A.μ C ≤ E.collarBill s ω c b 0 v i := by
  simp only [collarBill, add_zero]
  exact Classical.choose_spec (CollarSample.select_exterior A.W A.K A.μ A.par.η
    A.par.ς A.par.ζc A.kc A.G.q (inside A.G s.val ω.r.val) (E.retained s ω) c b ω.Iᶜ
    (E.patchDraws ha hw hwR s ω) (E.patchDraws_cutoff ha hw hwR s ω))

/-- A single reusable family. All choices are made before testing the energy
coefficient, the reference directions, and the spin index. -/
def collarFamily : E.PairFamily :=
  E.assembleCollar ha (E.selectedDraws ha hw hwR c b)

theorem collarFamily_spec (s : A.Leaf f) (ω : E.Outcome s) :
    E.isCollar s ω (E.collarFamily ha hw hwR c b s ω) ∧
    E.sea s ω (E.collarFamily ha hw hwR c b s ω) := by
  have h := E.assembleCollar_spec ha (E.selectedDraws ha hw hwR c b) s ω
  exact ⟨h, E.sea_of_isCollar ha hw h⟩

theorem positive_collarFamily (s : A.Leaf f) (ω : E.Outcome s) (hω : E.positive s ω) :
    let Q := E.collarFamily ha hw hwR c b s ω
    E.isCollar s ω Q ∧ ω.I ⊆ A.full s.val ∧
      ThickBoxes d A.G.q ω.I ∧ ThickBoxes d A.G.q ω.Iᶜ ∧ E.sea s ω Q ∧
      Q.Ω \ ω.I ⊆ collar A.G s.val ∧
      WeakExchange.vol d A.R (Q.Ω \ ω.I) ≤ collarFactor d A.par.M (2 * a) * A.pay f s := by
  obtain ⟨h, hs⟩ := E.collarFamily_spec ha hw hwR c b s ω
  obtain ⟨hi, hi₁, hi₂⟩ := E.positive_geometry ha s ω hω
  exact ⟨h, hi, hi₁, hi₂, hs, E.collar_support_subset ha hω h,
    E.positive_collar_volume_le ha hω h⟩

/-- Exact common price on any multiscale window with these lengths.
The bulk defect is multiplied by the volume of O's sampled interior. -/
theorem collarFamily_excess (s : A.Leaf f) (ω : E.Outcome s) (W : Window)
    (hn : W.n = A.W.n) (hs : W.s = A.W.s) :
    let C := E.selectedDraws ha hw hwR c b s ω
    let p := E.retained s ω
    (E.collarFamily ha hw hwR c b s ω).excess W A.R A.μ Finset.univ ≤
      (truncateKeep p C.χ_S C.hχ_S).excess W A.R A.μ ω.Iᶜ +
        exteriorPrice A.W A.μ C +
        seaBulkDefect d L A.W A.R A.μ * WeakExchange.vol d A.R ω.I := by
  have h := CollarSample.common_excess (μ := A.μ) (E.selectedDraws ha hw hwR c b s ω)
    (CollarSea.compatible_dvd ha) (ActualSea.radius_pos ha) hn hs
  refine h.trans_eq ?_
  rw [compl_compl]

/-- The two upstream one-body estimates give the combined price for this
family. The window certifying the exterior draw may differ from the window
used for the energy. The same exterior estimate can pay for both energies. -/
theorem collarFamily_price (s : A.Leaf f) (ω : E.Outcome s)
    {W W' : Window} (hn : W.n = A.W.n) (hs : W.s = A.W.s)
    (hn' : W'.n = A.W.n) (hs' : W'.s = A.W.s)
    {ε u : ℝ} (hin : InsideBound W A.R A.μ ε u A.G.q ω.Iᶜ (E.retained s ω))
    {v : Region d L → Sites d L → Fin 3 → ℝ} {i : SpinGrid.Index A.par.w}
    (hout : ExteriorDraw W' A.K A.μ A.par.η A.par.ς A.par.ζc A.kc A.G.q
      (inside A.G s.val ω.r.val) (E.retained s ω) c b v i ω.Iᶜ) :
    let p := E.retained s ω
    (E.collarFamily ha hw hwR c b s ω).excess W A.R A.μ Finset.univ ≤
      p.excess W A.R A.μ ω.Iᶜ + ε * p.q W A.R (Pair.innerStrip d A.R ω.Iᶜ) +
      E.collarBill s ω c b u v i + seaBulkDefect d L A.W A.R A.μ * WeakExchange.vol d A.R ω.I := by
  intro p
  let C := E.selectedDraws ha hw hwR c b s ω
  have hC := E.selectedDraws_spec ha hw hwR c b s ω
  have hi := hin (E.collarHot s ω)
  dsimp only at hi
  rw [← interior_eq_of_cutoff C hC.1] at hi
  have ho := hC.2.2 W' hn' hs' v i hout
  refine (E.collarFamily_excess ha hw hwR c b s ω W hn hs).trans (add_le_add ?_ le_rfl)
  refine (add_le_add hi ho).trans_eq ?_
  unfold collarBill
  dsimp only
  rw [add_zero, drawPrice_add]
  unfold collarHot
  dsimp only [p]
  ring

/-! ### The conditional price on the original snapped surface law -/

include ha in
private lemma price_geometry :
    2 ≤ A.R ∧ 2 * A.G.q < L ∧ 8 * Exterior.side A.R ≤ A.G.q := by
  obtain ⟨_, _, _, _, _, _, _, _, htop, _, _, _, _, _, _, _, _, _, _, _, _, hfit,
    _, _, hstop, _⟩ := ha
  have hq : A.G.q ≤ A.G.sideAt A.G.k := Nat.le_mul_of_pos_left _ (A.G.positive _)
  have hq₀ := A.hq
  have h₂ : 2 ≤ A.W.stop := calc
    2 = 2 ^ (1 : ℕ) * 1 := by simp
    _ ≤ 2 ^ A.W.n * A.W.s :=
      Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) A.W.blocks) A.W.first
  exact ⟨le_trans (by exact_mod_cast h₂ : (2 : ℝ) ≤ A.W.stop) hstop, by omega, hfit⟩

include ha in
theorem collar_surfaceLaw (h40 : 40 * A.par.w ≤ A.s₁) (s : A.Leaf f)
    (r : Absorb.Radii A.G.M) :
    SurfaceLaw d A.R A.par.w 10 A.G.q (inside A.G s.val r.val)
      (A.interiorLaw s.val r) := by
  have hfit := (price_geometry ha).2.2
  have hr := ActualSea.radius_pos ha
  have hs : A.s₁ = (A.G.q : ℝ) / A.R := by
    simp only [Trial.s₁, ExactHubbard.Layout.scale, ExactHubbard.Layout.sideAt, A.G.base,
      one_mul, Trial.R]
  have h₁ := (le_div_iff₀ hr).mp (h40.trans_eq hs)
  have h₂ : 8 * (Exterior.side A.R : ℝ) ≤ A.G.q := by exact_mod_cast hfit
  have h₃ : 10 * A.par.w * A.R + 6 * (Exterior.side A.R : ℝ) ≤ A.G.q := by
    linarith only [h₁, h₂]
  rw [Trial.interiorLaw, inside_eq]
  exact Exterior.shape A.G.grid A.small hfit h₃ (phase A.G s.val) r.val

set_option maxHeartbeats 600000 in
/-- Fix the record, shift, radius and actual spin reading. Average over the
original I law. The numerical price has exactly the coefficients of DrawMean.
Its charge can be measured in the common test window for either energy. -/
theorem collarFamily_mean (s : A.Leaf f) (ω : E.Outcome s)
    (h40 : 40 * A.par.w ≤ A.s₁) {W W' : Window}
    (hn : W.n = A.W.n) (hs : W.s = A.W.s)
    (hn' : W'.n = A.W.n) (hs' : W'.s = A.W.s) {ε u : ℝ}
    (hu : 0 ≤ u) (hc : 0 ≤ c) (hb : 0 ≤ b)
    (hin : ∀ I, 0 < (A.interiorLaw s.val ω.r).weight I →
      InsideBound W A.R A.μ ε u A.G.q Iᶜ (E.retained s ω))
    (hnear : NearMean A.W A.R A.par.C₂ A.par.ς A.par.ζc A.kc A.G.q
      (inside A.G s.val ω.r.val) (A.interiorLaw s.val ω.r).complRegion
      (E.retained s ω) A.par.w)
    {v : Region d L → Sites d L → Fin 3 → ℝ}
    (hout : ∀ i I, 0 < (A.interiorLaw s.val ω.r).weight I →
      ExteriorDraw W' A.K A.μ A.par.η A.par.ς A.par.ζc A.kc A.G.q
        (inside A.G s.val ω.r.val) (E.retained s ω) c b v i Iᶜ) :
    let π := A.interiorLaw s.val ω.r
    let p := E.retained s ω
    let O := inside A.G s.val ω.r.val
    π.mean (fun I => (E.collarFamily ha hw hwR c b s { ω with I := I }).excess
      W A.R A.μ Finset.univ) ≤
    π.mean (fun I => p.excess W A.R A.μ Iᶜ + ε * p.q W A.R (Pair.innerStrip d A.R Iᶜ)) +
      seaBulkDefect d L A.W A.R A.μ * π.mean (WeakExchange.vol d A.R) +
      ∑ z ∈ surfaceCubes d A.G.q O, A.K.price A.W A.par.η (mainFee d u c) A.par.C₂
        (badFee d u c b A.par.w A.par.ζc) A.G.q p z := by
  intro π p O
  have hπ := CellSurface.surfaceLaw_complRegion (collar_surfaceLaw ha h40 s ω.r)
  obtain ⟨hR, h2q, _⟩ := price_geometry ha
  have h₁ : 1 ≤ A.par.w := by linarith
  have h28 : 28 * A.par.w * A.R ≤ A.G.q := by
    apply (le_div_iff₀ (ActualSea.radius_pos ha)).mp
    have he : A.s₁ = (A.G.q : ℝ) / A.R := by
      simp only [Trial.s₁, ExactHubbard.Layout.scale, ExactHubbard.Layout.sideAt, A.G.base,
        one_mul, Trial.R]
    exact (show 28 * A.par.w ≤ A.s₁ by linarith).trans_eq he
  obtain ⟨i, hi⟩ := CollarSample.mean_drawPrice A.W A.K hπ hR h₁ h28
    A.G.grid.positive A.G.grid.divides h2q A.par.η hu hc hb p hnear v
  rw [Law.mean_complRegion] at hi
  have hpt (I) (hI : 0 < π.weight I) :=
    E.collarFamily_price ha hw hwR c b s { ω with I := I } hn hs hn' hs'
      (hin I hI) (hout i I hI)
  have hm := π.mean_le hpt
  dsimp only at hm
  rw [Law.mean_add, Law.mean_add, Law.mean_scale, add_right_comm] at hm
  exact hm.trans (add_le_add le_rfl hi)

include ha in
/-- The averaged local bulk term is exactly the unsnapped dense volume. -/
theorem interiorLaw_volume (t : A.G.Record) (r : Absorb.Radii A.G.M) :
    (A.interiorLaw t r).mean (WeakExchange.vol d A.R) =
      WeakExchange.vol d A.R (inside A.G t r.val) ∧
    WeakExchange.vol d A.R (inside A.G t r.val) ≤ WeakExchange.vol d A.R (A.full t) := by
  obtain ⟨_, h2q, hfit⟩ := price_geometry ha
  constructor
  · have h2l : 2 * Exterior.side A.R ≤ L := by omega
    exact CellSurface.section8Law_mean_vol A.small h2l A.R
      (CellSurface.quarticShiftWeights_valid d.toNat A.hq) (inside A.G t r.val)
  · have hsub : inside A.G t r.val ⊆ A.full t := by
      intro x hx
      obtain ⟨z, hz, hxz⟩ := Finset.mem_biUnion.mp hx
      exact Finset.mem_biUnion.mpr ⟨z, (Finset.mem_sdiff.mp hz).1, hxz⟩
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hsub))
      (pow_pos (ActualSea.radius_pos ha) _).le

include ha hw in
/-- Resolve the dyadic index returned by the near-surface theorem to the
prescribed kc of this very trial. -/
theorem collar_nearMean (h40 : 40 * A.par.w ≤ A.s₁)
    (hς : A.par.ς ∈ Set.Ioc (0 : ℝ) (1/32)) (hζ : A.par.ζc ∈ Set.Ioc (0 : ℝ) (1/200))
    (hstop : (A.W.stop : ℝ) / A.R ≤ A.par.ς * A.par.ζc)
    (hcap : 2 * NearSurface.areaFactor d * A.par.ζc * NearSurface.capFactor d A.par.C₂ ≤
      1 / A.par.w)
    (s : A.Leaf f) (r : Absorb.Radii A.G.M) (p : Pair d L) :
    NearMean A.W A.R A.par.C₂ A.par.ς A.par.ζc A.kc A.G.q
      (inside A.G s.val r.val) (A.interiorLaw s.val r).complRegion p A.par.w := by
  have hπ := CellSurface.surfaceLaw_complRegion (collar_surfaceLaw ha h40 s r)
  have he : A.s₁ = (A.G.q : ℝ) / A.R := by
    simp only [Trial.s₁, ExactHubbard.Layout.scale, ExactHubbard.Layout.sideAt, A.G.base,
      one_mul, Trial.R]
  have hq : 5 ≤ (A.G.q : ℝ) / A.R := (show 5 ≤ A.s₁ by linarith).trans_eq he
  have hr := (price_geometry ha).1
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hper, hlow, hhigh, _⟩ := ha
  obtain ⟨k, _, hl, hh, h⟩ := NearSurface.cube_mean hπ A.W hr
    hς.1 hς.2 hζ.1 hζ.2 hq hper A.G.grid.divides hstop hcap
  have hlow' : ((2 ^ A.kc : ℕ) : ℝ) ≤ A.par.ς * A.par.ζc * A.R := by exact_mod_cast hlow
  have hhigh' : A.par.ς * A.par.ζc * A.R < ((2 ^ (A.kc+1) : ℕ) : ℝ) := by
    exact_mod_cast hhigh
  have hlt (i j : ℕ) (hij : ((2^i : ℕ) : ℝ) < ((2^j : ℕ) : ℝ)) : i < j := by
    by_contra! hji
    exact hij.not_ge (Nat.cast_le.mpr (Nat.pow_le_pow_right (by decide) hji))
  have hk : k = A.kc := Nat.le_antisymm (Nat.le_of_lt_succ (hlt _ _ (hl.trans_lt hhigh')))
    (Nat.le_of_lt_succ (hlt _ _ (hlow'.trans_lt hh)))
  subst k
  exact h p

include ha hw in
/-- Discharge the interior estimate using just the quantitative thresholds
of the hot-boundary theorem. The input surface is the complement draw. -/
theorem collar_insideBound (h40 : 40 * A.par.w ≤ A.s₁) (W : Window)
    {M ε : ℝ} (hm : A.R ^ 2 * A.μ ≤ M)
    (hstep : 64 * (2 : ℝ) ^ Pair.oneBodyWhitneyExp d W.α M * (W.stop : ℝ) ≤ A.R)
    (herr : Pair.oneBodyRemConst d W.α M * ((W.stop : ℝ) / A.R) ^ 2 ≤ min ε 1)
    (s : A.Leaf f) (r : Absorb.Radii A.G.M) (p : Pair d L)
    (I : Region d L) (hi : 0 < (A.interiorLaw s.val r).weight I) :
    InsideBound W A.R A.μ ε (interiorHotConst d W.α M 10) A.G.q Iᶜ p := by
  obtain ⟨hr, h2q, hfit⟩ := price_geometry ha
  have h14 : 14 * A.R ≤ A.G.q := by
    apply (le_div_iff₀ (ActualSea.radius_pos ha)).mp
    have he : A.s₁ = (A.G.q : ℝ) / A.R := by
      simp only [Trial.s₁, ExactHubbard.Layout.scale, ExactHubbard.Layout.sideAt, A.G.base,
        one_mul, Trial.R]
    exact (show 14 ≤ A.s₁ by linarith).trans_eq he
  have hO : CellSurface.IsGridUnion (CellSurface.cornerTorusGrid d L A.G.q)
      (inside A.G s.val r.val) := by
    apply CellSurface.cornerTorusGrid_isGridUnion d A.G.grid.divides
    intro z hz
    rw [← FromZero.base_corners]
    exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hz).1).1
  have hi' : 0 < (A.interiorLaw s.val r).complRegion.weight Iᶜ := by
    simpa only [Law.complRegion, compl_compl] using hi
  exact hot_interior p W hm hstep herr (by linarith) h14 h2q A.hq A.small hfit
    A.G.grid.divides hO (collar_surfaceLaw ha h40 s r) hi'

set_option maxHeartbeats 700000 in
/-- Use the uniform constants from exterior_scales. The remaining tests concern
only the numerical scales and the scalar mode count. The price carries no
whole-torus error, even before taking the mean over the spin measurements. -/
theorem collarFamily_mean_at_scales (s : A.Leaf f) (ω : E.Outcome s)
    {R₀ τ : ℝ} (hc : 0 ≤ c) (hb : 0 ≤ b)
    (he : CollarSample.ExteriorAt d A.par.w A.par.ζc A.par.η c b R₀ τ)
    (hτ : τ ≤ (1/32) * A.par.ζc) (hr : R₀ ≤ A.R)
    (hwide : 1000 * A.par.w ≤ A.s₁)
    (hς : A.par.ς = 1/32) (hζ : A.par.ζc ∈ Set.Ioc (0 : ℝ) (1/200))
    (hstop : (A.W.stop : ℝ) / A.R ≤ τ)
    (hcap : 2 * NearSurface.areaFactor d * A.par.ζc * NearSurface.capFactor d A.par.C₂ ≤
      1 / A.par.w)
    (hρ : ((fermiModes d L A.W A.μ).card : ℝ) / (torusSites d L : ℝ) ≤
      densityCap d / A.R ^ d.toNat)
    (W : Window) (hn : W.n = A.W.n) (hs : W.s = A.W.s)
    {M ε : ℝ} (hm : A.R ^ 2 * A.μ ≤ M)
    (hstep : 64 * (2 : ℝ) ^ Pair.oneBodyWhitneyExp d W.α M * (W.stop : ℝ) ≤ A.R)
    (herr : Pair.oneBodyRemConst d W.α M * ((W.stop : ℝ) / A.R) ^ 2 ≤ min ε 1) :
    let π := A.interiorLaw s.val ω.r
    let p := E.retained s ω
    let O := inside A.G s.val ω.r.val
    let u := interiorHotConst d W.α M 10
    π.mean (fun I => (E.collarFamily ha hw hwR c b s { ω with I := I }).excess
      W A.R A.μ Finset.univ) ≤
    π.mean (fun I => p.excess W A.R A.μ Iᶜ + ε * p.q W A.R (Pair.innerStrip d A.R Iᶜ)) +
      seaBulkDefect d L A.W A.R A.μ * WeakExchange.vol d A.R O +
      ∑ z ∈ surfaceCubes d A.G.q O, A.K.price A.W A.par.η (mainFee d u c) A.par.C₂
        (badFee d u c b A.par.w A.par.ζc) A.G.q p z := by
  intro π p O u
  have h40 : 40 * A.par.w ≤ A.s₁ := by linarith only [hw, hwide]
  have hπ := collar_surfaceLaw ha h40 s ω.r
  have hq : 1000 * A.par.w * A.R ≤ A.G.q := by
    apply (le_div_iff₀ (ActualSea.radius_pos ha)).mp
    simpa only [Trial.s₁, ExactHubbard.Layout.scale, ExactHubbard.Layout.sideAt, A.G.base,
      one_mul, Trial.R] using hwide
  have hd := CollarSea.compatible_dvd ha
  have h2q := (price_geometry ha).2.1
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hk, hk₀, _, hlo, hhi,
    _, _, _, _, _, hbal⟩ := id ha
  rw [hς] at hlo hhi
  have hl : ((2 ^ A.kc : ℕ) : ℝ) ≤ (1/32) * A.par.ζc * A.R := by exact_mod_cast hlo
  have hh : (1/32) * A.par.ζc * A.R < ((2 ^ (A.kc+1) : ℕ) : ℝ) := by exact_mod_cast hhi
  obtain ⟨v, hv⟩ := he hr hq A.G.grid.divides h2q hd hl hh A.W hstop hbal hρ
    A.K hk hk₀ O π hπ p
  have hi := collar_insideBound ha hw h40 W hm hstep herr s ω.r p
  have hy := collar_nearMean ha hw h40 (by rw [hς]; norm_num) hζ
    (by rw [hς]; exact hstop.trans hτ) hcap s ω.r p
  have hu : 0 ≤ u := interiorHotConst_nonneg d W.α M (by norm_num)
  have hout : ∀ i I, 0 < π.weight I →
      ExteriorDraw A.W A.K A.μ A.par.η A.par.ς A.par.ζc A.kc A.G.q O p c b v i Iᶜ := by
    rw [hς]
    exact hv
  have H := E.collarFamily_mean ha hw hwR c b s ω h40 hn hs rfl rfl hu hc hb hi hy hout
  dsimp only at H
  rw [(interiorLaw_volume ha s.val ω.r).1] at H
  exact H

#print axioms collarFamily_mean_at_scales

#print axioms interiorLaw_volume
#print axioms collar_nearMean
#print axioms collar_insideBound

#print axioms collar_surfaceLaw
#print axioms collarFamily_mean

#print axioms selectedDraws_spec
#print axioms collarFamily_spec
#print axioms positive_collarFamily
#print axioms collarFamily_excess
#print axioms collarFamily_price

#print axioms retained_support
#print axioms collar_support
#print axioms collar_support_near
#print axioms collar_support_subset
#print axioms collar_volume_le
#print axioms positive_collar_volume_le

#print axioms assembleCollar_spec
#print axioms sea_of_isCollar
#print axioms patchDraws_cutoff
#print axioms exists_collar_sea

end OneDrop.Pairs.Experiment
