-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.Nonnegative
public import OneDrop.LiftEnergy
public import OneDrop.MeanMask

@[expose] public section
noncomputable section

namespace OneDrop.Pairs.Windows

open Filter Topology HubbardCoexistence HubbardFerro
open OneDrop.Transfer
open OneDrop.Windows (Chosen exists_chosen threshold_eq defect_nonneg)
open WeakExchange (Window balanced latticeEnergy integratedDefect)
open WeakExchange.Balanced (balancedMu)

variable {d : Dim} {w : Scales d} {α' δ τ : ℝ} {H : Windows}

/-- A selected scale has a positive first step even at nonpositive radii,
where the balance equation is not required. -/
def atCoefficient (hw : Chosen w)
    (hα : α' ∈ Set.Ico (alpha₀ d) (HubbardRegion.alpha d)) (R : ℝ) : Window where
  n := w.n
  s := w.s R
  blocks := w.blocks
  first := by
    obtain ⟨k, hk⟩ := hw.1 R
    rw [hk]
    exact Nat.one_le_two_pow
  α := α'
  elliptic := by
    have ht : thetaVal d < 1 := by cases d <;> norm_num [thetaVal]
    exact (sub_pos.mpr ht).trans_le (sub_le_comm.mp (Nonnegative.coefficient_bounds hα).2.2)
  upper := (Nonnegative.coefficient_bounds hα).2.1.2
  δ := 1 / 16
  threshold := by norm_num
  small := by norm_num

/-- Only the kinetic coefficient changes. The reading parameters δ, τ
are separate from the fixed bond cutoff in each window. -/
def ofChosen (hw : Chosen w)
    (hα : α' ∈ Set.Ico (alpha₀ d) (HubbardRegion.alpha d)) (δ τ : ℝ) : Windows where
  base := atCoefficient hw (α' := alpha₀ d) ⟨le_rfl, hα.1.trans_lt hα.2⟩
  test := atCoefficient hw hα
  δ := δ
  τ := τ

theorem ofChosen_valid (hw : Chosen w)
    (hα : α' ∈ Set.Ico (alpha₀ d) (HubbardRegion.alpha d))
    (hδ : δ ∈ Set.Ioc (0 : ℝ) (1 / 2)) (hτ : 0 < τ) :
    (ofChosen hw hα δ τ).valid d α' :=
  ⟨hδ, hτ, w.n, w.blocks, fun R => ⟨rfl, rfl, rfl, hw.1 R, rfl, rfl, rfl, rfl⟩,
    hw.2.1, hw.first_tendsto, w.shrinking, w, hw, rfl, rfl⟩

/-- The base window itself satisfies the entire selection clause of
validity, with the very same witness as the test window. -/
theorem valid.base_valid (hH : H.valid d α') :
    ({ H with test := H.base } : Windows).valid d (alpha₀ d) := by
  obtain ⟨hδ, hτ, n, hn, h, slow, top, shrink, w, hw, hwn, hws⟩ := hH
  have hs : (fun R => (H.base R).s) = (fun R => (H.test R).s) :=
    funext fun R => (h R).2.2.1
  have stop (R : ℝ) : (H.base R).stop = (H.test R).stop := by
    rw [Window.stop, Window.stop, (h R).1, (h R).2.1, (h R).2.2.1]
  refine ⟨hδ, hτ, n, hn, ?_, hs.symm ▸ slow, hs.symm ▸ top, ?_,
    w, hw, hwn, hws.trans hs.symm⟩
  · intro R
    obtain ⟨h₀, _, he, hd, ha, _, hc, _⟩ := h R
    exact ⟨h₀, h₀, rfl, he.symm ▸ hd, ha, ha, hc, hc⟩
  · simpa only [stop] using shrink

/-- Equality of the actual block index sets and their weights. Every
endpoint, including the last one, has the same dyadic exponent on both sides. -/
theorem valid.shared_blocks (hH : H.valid d α') (R : ℝ) :
    let W₀ := H.base R
    let W := H.test R
    W₀.stop = W.stop ∧
    HubbardTexture.scaleSet W₀.n W₀.s = HubbardTexture.scaleSet W.n W.s ∧
    HubbardTexture.scaleC W₀.n W₀.s = HubbardTexture.scaleC W.n W.s ∧
    ∃ k : ℕ, ∀ i : ℕ, 2 ^ i * W₀.s = 2 ^ (i + k) ∧ 2 ^ i * W.s = 2 ^ (i + k) := by
  obtain ⟨_, _, n, _, h, _⟩ := hH
  obtain ⟨h₀, h₁, hs, ⟨k, hk⟩, _⟩ := h R
  dsimp only
  rw [Window.stop, Window.stop, h₀, h₁, hs, hk]
  exact ⟨rfl, rfl, rfl, k, fun i => ⟨(pow_add 2 i k).symm, (pow_add 2 i k).symm⟩⟩

/-- The caller prescribes the number of blocks and both reading parameters. -/
theorem exists_valid (d : Dim) {n : ℕ} (hn : 1 ≤ n)
    (hα : α' ∈ Set.Ico (alpha₀ d) (HubbardRegion.alpha d))
    (hδ : δ ∈ Set.Ioc (0 : ℝ) (1 / 2)) (hτ : 0 < τ) :
    ∃ H : Windows, H.valid d α' ∧ H.δ = δ ∧ H.τ = τ ∧
      ∃ w : Scales d, w.n = n ∧ Chosen w ∧
        (∀ R, (H.base R).n = n ∧ (H.test R).n = n) ∧
        w.s = (fun R => (H.base R).s) ∧ w.s = (fun R => (H.test R).s) := by
  obtain ⟨w, hw, hc, _⟩ := exists_chosen d n hn
  exact ⟨ofChosen hc hα δ τ, ofChosen_valid hc hα hδ hτ, rfl, rfl, w, hw, hc,
    fun _ => ⟨hw, hw⟩, rfl, rfl⟩

/-! ### Simultaneous bounds on the infinite lattice -/

/-- The threshold and all lattice quantities use the actual block data of W.
The scale family in the integral one-body form is common to both windows. -/
structure Estimates (w : Scales d) (R c : ℝ) (W : Window) : Prop where
  one_le : 1 ≤ R
  kappa_le : R ^ 2 * w.μ R ≤ kappaConst d + 1
  n_eq : W.n = w.n
  s_eq : W.s = w.s R
  mu_eq : balancedMu d R W.n W.s = w.μ R
  balance : balanced d R (w.μ R) W.n W.s
  stop_le : (W.stop : ℝ) ≤ R / 4
  defect_nonneg : ∀ (P : Lines d) (g : LatticePair P),
    0 ≤ integratedDefect d R (w.μ R) W.n W.s P.Ω P.χ g.Γ
  defect_le : ∀ (P : Lines d) (g : LatticePair P),
    c * integratedDefect d R (w.μ R) W.n W.s P.Ω P.χ g.Γ ≤
      latticeEnergy d R (w.μ R) (1 - W.α) W.n W.s P.Ω P.χ g.Γ
  lattice_le : ∀ (P : Lines d) (g : LatticePair P),
    latticeEnergy d R (w.μ R) (1 - W.α) W.n W.s P.Ω P.χ g.Γ ≤
      g.oneBodyEnergy w R W.α W.δ

variable {R c : ℝ} {W : Window}

theorem Estimates.lattice_nonneg (h : Estimates w R c W) (hc : 0 < c)
    (P : Lines d) (g : LatticePair P) :
    0 ≤ latticeEnergy d R (w.μ R) (1 - W.α) W.n W.s P.Ω P.χ g.Γ :=
  (mul_nonneg hc.le (h.defect_nonneg P g)).trans (h.defect_le P g)

theorem Estimates.oneBody_nonneg (h : Estimates w R c W) (hc : 0 < c)
    (P : Lines d) (g : LatticePair P) : 0 ≤ g.oneBodyEnergy w R W.α W.δ :=
  (h.lattice_nonneg hc P g).trans (h.lattice_le P g)

theorem Estimates.defect_le_oneBody (h : Estimates w R c W)
    (P : Lines d) (g : LatticePair P) :
    c * integratedDefect d R (w.μ R) W.n W.s P.Ω P.χ g.Γ ≤
      g.oneBodyEnergy w R W.α W.δ :=
  (h.defect_le P g).trans (h.lattice_le P g)

/-- One constant and one radius work for every admissible coefficient,
every bond cutoff in a Window, and all finite-support pairs at once. -/
theorem eventually_estimates (hw : Chosen w) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ R : ℝ in atTop,
      ∀ W : Window, W.n = w.n → W.s = w.s R →
        W.α ∈ Set.Ico (alpha₀ d) (HubbardRegion.alpha d) → Estimates w R c W := by
  obtain ⟨c, hc, he⟩ := hw.2.2
  refine ⟨c, hc, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ), he,
    w.thresholdLimit.eventually_le_const (lt_add_one (kappaConst d)),
    w.shrinking.eventually_le_const (show (0 : ℝ) < 1 / 4 by norm_num)] with R h₁ hb hk hs
  have hR := zero_lt_one.trans_le h₁
  intro W hn hstep ha
  have hθ := (Nonnegative.coefficient_bounds ha).2.2
  have hδ : W.δ ^ 2 ≤ 1 / 2 := by nlinarith [W.threshold, W.small]
  have hstop : (W.stop : ℝ) ≤ R / 4 := by
    rw [Window.stop, hn, hstep]
    exact ((div_le_iff₀ hR).mp hs).trans_eq (by ring)
  refine ⟨h₁, hk, hn, hstep, ?_, ?_, hstop, ?_, ?_, ?_⟩ <;> rw [hn, hstep]
  · exact (threshold_eq w hR).symm
  · exact w.balance R hR
  · exact defect_nonneg w R
  · exact hb (1 - W.α) hθ
  · exact fun _ g => SeaBridge.latticeEnergy_le_oneBodyEnergy g w hR W.upper hδ

/-- The order of the two full one-body energies holds at every positive
radius, independently of the threshold for the defect estimate. -/
theorem valid.oneBody_mono (hH : H.valid d α')
    (hα : α' ∈ Set.Ico (alpha₀ d) (HubbardRegion.alpha d))
    (w : Scales d) (hR : 0 < R) (P : Lines d) (g : LatticePair P) :
    g.oneBodyEnergy w R (H.base R).α (H.base R).δ ≤
      g.oneBodyEnergy w R (H.test R).α (H.test R).δ := by
  obtain ⟨_, _, _, _, h, _⟩ := hH
  obtain ⟨_, _, _, _, h₀, h₁, hδ₀, hδ₁⟩ := h R
  rw [h₀, h₁, hδ₀, hδ₁]
  exact SeaCost.oneBodyEnergy_mono g w hR hα.1 _

/-- Recover the common witness and estimates from an arbitrary valid H,
including a choice already made by a trial construction. -/
theorem valid.eventually_both (hH : H.valid d α')
    (hα : α' ∈ Set.Ico (alpha₀ d) (HubbardRegion.alpha d)) :
    ∃ w : Scales d, Chosen w ∧
      (∀ R, w.n = (H.base R).n ∧ w.n = (H.test R).n) ∧
      w.s = (fun R => (H.base R).s) ∧ w.s = (fun R => (H.test R).s) ∧
      ∃ c : ℝ, 0 < c ∧ ∀ᶠ R : ℝ in atTop,
        Estimates w R c (H.base R) ∧ Estimates w R c (H.test R) := by
  obtain ⟨_, _, n, _, h, _, _, _, w, hw, hn, hs⟩ := hH
  have hs₀ : w.s = (fun R => (H.base R).s) :=
    funext fun R => (congrFun hs R).trans (h R).2.2.1.symm
  obtain ⟨c, hc, he⟩ := eventually_estimates hw
  refine ⟨w, hw, fun R => ⟨hn.trans (h R).1.symm, hn.trans (h R).2.1.symm⟩,
    hs₀, hs, c, hc, ?_⟩
  filter_upwards [he] with R hR
  obtain ⟨hn₀, hn₁, _, _, ha₀, ha₁, _⟩ := h R
  exact ⟨hR _ (hn₀.trans hn.symm) (congrFun hs₀ R).symm
      ⟨ha₀.ge, ha₀.trans_lt (hα.1.trans_lt hα.2)⟩,
    hR _ (hn₁.trans hn.symm) (congrFun hs R).symm (ha₁.symm ▸ hα)⟩

/-- The inequality preceding Proposition 3.4, retaining the common
defect term on the left and the full planar bond test on the right. -/
theorem valid.oneBody_bounds (hH : H.valid d α')
    (hα : α' ∈ Set.Ico (alpha₀ d) (HubbardRegion.alpha d)) :
    ∃ w : Scales d, Chosen w ∧
      (∀ R, w.n = (H.base R).n ∧ w.n = (H.test R).n) ∧
      w.s = (fun R => (H.base R).s) ∧ w.s = (fun R => (H.test R).s) ∧
      ∃ c : ℝ, 0 < c ∧ ∀ᶠ R : ℝ in atTop, ∀ (P : Lines d) (g : LatticePair P),
        let D := integratedDefect d R (w.μ R) w.n (w.s R) P.Ω P.χ g.Γ
        0 ≤ c * D ∧ c * D ≤ g.oneBodyEnergy w R (alpha₀ d) (1 / 16) ∧
          g.oneBodyEnergy w R (alpha₀ d) (1 / 16) ≤ g.oneBodyEnergy w R α' (1 / 16) := by
  obtain ⟨w, hw, hn, hs₀, hs, c, hc, he⟩ := hH.eventually_both hα
  obtain ⟨_, _, _, _, h, _⟩ := hH
  refine ⟨w, hw, hn, hs₀, hs, c, hc, ?_⟩
  filter_upwards [he] with R hR
  intro P g
  obtain ⟨_, _, _, _, ha, _, hd, _⟩ := h R
  have hb := hR.1.defect_le_oneBody P g
  rw [hR.1.n_eq, hR.1.s_eq, ha, hd] at hb
  exact ⟨mul_nonneg hc.le (defect_nonneg w R P g), hb,
    SeaCost.oneBodyEnergy_mono g w (zero_lt_one.trans_le hR.1.one_le) hα.1 _⟩

/-- Proposition 3.4, simultaneous selection. With the block count fixed,
the common scales, defect constant and radius can even precede α', δ and τ. -/
theorem exists_both (d : Dim) {n : ℕ} (hn : 1 ≤ n) :
    ∃ w : Scales d, w.n = n ∧ Chosen w ∧
    ∃ c : ℝ, 0 < c ∧ ∃ R₀ : ℝ, 2 ≤ R₀ ∧
    ∀ α' ∈ Set.Ico (alpha₀ d) (HubbardRegion.alpha d),
    ∀ δ ∈ Set.Ioc (0 : ℝ) (1 / 2), ∀ τ : ℝ, 0 < τ →
    ∃ H : Windows, H.valid d α' ∧ H.δ = δ ∧ H.τ = τ ∧
      (∀ R, (H.base R).n = n ∧ (H.test R).n = n) ∧
      w.s = (fun R => (H.base R).s) ∧ w.s = (fun R => (H.test R).s) ∧
      ∀ R : ℝ, R₀ ≤ R → Estimates w R c (H.base R) ∧ Estimates w R c (H.test R) := by
  obtain ⟨w, hw, hc, _⟩ := exists_chosen d n hn
  obtain ⟨c, hpos, he⟩ := eventually_estimates hc
  obtain ⟨r, hr⟩ := eventually_atTop.mp he
  refine ⟨w, hw, hc, c, hpos, max 2 r, le_max_left _ _, ?_⟩
  intro α' hα δ hδ τ hτ
  let H := ofChosen hc hα δ τ
  refine ⟨H, ofChosen_valid hc hα hδ hτ, rfl, rfl, fun _ => ⟨hw, hw⟩, rfl, rfl, ?_⟩
  intro R hR
  have h := hr R ((le_max_right _ _).trans hR)
  exact ⟨h (H.base R) rfl rfl ⟨le_rfl, hα.1.trans_lt hα.2⟩, h (H.test R) rfl rfl hα⟩

/-! ### Common data on the torus -/

open WeakExchange (Pair Sites Spinor Law)
open WeakExchange.Outside (unifSiteLaw)
open OneDrop.MeanMask (mask mask_mem)

/-- In particular the rescaled threshold κ_R in Proposition 3.4 is
independent of the kinetic coefficient. -/
theorem valid.mu_eq (hH : H.valid d α') (R : ℝ) :
    balancedMu d R (H.base R).n (H.base R).s =
      balancedMu d R (H.test R).n (H.test R).s := by
  obtain ⟨_, _, _, _, h, _⟩ := hH
  rw [(h R).1, (h R).2.1, (h R).2.2.1]

/-- The filled modes and all matrix entries agree, including at ties
in the dispersion and for arbitrary common μ. -/
theorem valid.shared_sea (hH : H.valid d α') (R μ : ℝ) (L : ℕ) [NeZero L] :
    WeakExchange.fermiModes d L (H.base R) μ = WeakExchange.fermiModes d L (H.test R) μ ∧
    ∀ χ : Spinor, Pair.periodicSea d L (H.base R) μ χ =
      Pair.periodicSea d L (H.test R) μ χ := by
  obtain ⟨_, _, _, _, h, _⟩ := hH
  obtain ⟨hn₀, hn₁, hs, _⟩ := h R
  constructor
  · rw [WeakExchange.fermiModes, WeakExchange.fermiModes, hn₀, hn₁, hs]
  · intro χ
    simp only [Pair.periodicSea, hn₀, hn₁, hs]

variable {L : ℕ} [NeZero L]

/-- The same collar draw gives the same patched operator, before any
energy comparison or averaging over auxiliary outcomes. -/
theorem valid.newDensity_eq (hH : H.valid d α') {a ς : ℝ} {kc : ℕ}
    {p : Pair d L} {I : WeakExchange.Region d L}
    (C : WeakExchange.TruncatedPair.SmoothDraw a ς kc R p I) (μ : ℝ) :
    C.newDensity (H.base R) μ = C.newDensity (H.test R) μ := by
  unfold WeakExchange.TruncatedPair.CollarDatum.newDensity
    WeakExchange.TruncatedPair.CollarDatum.seaDensity
  rw [(hH.shared_sea R μ L).1]

/-! ### A common cut on the torus -/

/-- The lifted pair, its support and its integrated defect do not involve
either kinetic coefficient. The average below is over the cut alone. -/
def cutDefect (w : Scales d) (R : ℝ) (p : Pair d L) (t : Sites d L) : ℝ :=
  let P := OpenPair.lines p t (mask R t)
  let g := OpenPair.liftPair p t (mask R t) (mask_mem R t)
  integratedDefect d R (w.μ R) w.n (w.s R) P.Ω P.χ g.Γ

theorem Estimates.cut_bound (h : Estimates w R c W) (p : Pair d L) (t : Sites d L) :
    0 ≤ cutDefect w R p t ∧
    c * cutDefect w R p t ≤
      (p.truncate (mask R t) (mask_mem R t)).excess W R (w.μ R) Finset.univ := by
  have hR := zero_lt_one.trans_le h.one_le
  let P := OpenPair.lines p t (mask R t)
  let g := OpenPair.liftPair p t (mask R t) (mask_mem R t)
  have hd := h.defect_le_oneBody P g
  rw [h.n_eq, h.s_eq] at hd
  exact ⟨OneDrop.Windows.defect_nonneg w R P g, hd.trans_eq
    (OpenPair.oneBodyEnergy_eq_excess p t (mask R t) (mask_mem R t) w W hR
      (MeanMask.away hR t) h.n_eq h.s_eq h.stop_le)⟩

/-- The same mean defect is controlled by either torus excess, with
the explicit seam error and no lower bound on the period. -/
theorem Estimates.torus_bound (h : Estimates w R c W) (hc : 0 < c) (p : Pair d L) :
    let D := (unifSiteLaw d L).mean (cutDefect w R p)
    0 ≤ c * D ∧ c * D ≤ p.excess W R (w.μ R) Finset.univ +
      MeanMask.cost d * (R / L) * p.localTrace Finset.univ := by
  have hR := zero_lt_one.trans_le h.one_le
  dsimp only
  rw [← Law.mean_scale]
  constructor
  · exact ((unifSiteLaw d L).mean_const 0).symm.le.trans
      (Law.mean_le _ fun t _ => mul_nonneg hc.le (h.cut_bound p t).1)
  · exact le_trans (Law.mean_le _ fun t _ => (h.cut_bound p t).2)
      (MeanMask.mean_excess_le p W h.one_le (w.positive R hR).le h.kappa_le)

/-- On an arbitrary subset of a finite torus the ordering also holds
before the cut. Both forms test the very same spin lines. -/
theorem valid.torus_mono (hH : H.valid d α')
    (hα : α' ∈ Set.Ico (alpha₀ d) (HubbardRegion.alpha d))
    (R μ : ℝ) (p : Pair d L) (Y : Finset (Sites d L)) :
    p.excess (H.base R) R μ Y ≤ p.excess (H.test R) R μ Y := by
  obtain ⟨_, _, _, _, h, _⟩ := hH
  obtain ⟨hn₀, hn₁, hs, _, ha₀, ha₁, hd₀, hd₁⟩ := h R
  have hb (x y : Sites d L) (v : Spinor) :
      1 * p.bondForm (H.base R) x y v ≤ p.bondForm (H.test R) x y v := by
    rw [one_mul, Pair.bondForm, Pair.bondForm, ha₀, ha₁, hd₀, hd₁]
    split
    · exact le_rfl
    · linarith only [mul_le_mul_of_nonneg_left
        (add_le_add (p.line_contracts x v) (p.line_contracts y v)) (sub_nonneg.mpr hα.1)]
  refine add_le_add (sub_le_sub ?_ le_rfl) le_rfl
  rw [Pair.qbar, Pair.qbar, hn₀.trans hn₁.symm, hs]
  simpa only [one_mul] using p.energy_mono Y R (H.test R) 1 hb

/-- Specialization to the actual windows and chemical potential of any
trial. The seam loss is paid once. No size or divisibility of L is used. -/
theorem valid.trial_bounds (hH : H.valid d α')
    (hα : α' ∈ Set.Ico (alpha₀ d) (HubbardRegion.alpha d)) :
    ∃ w : Scales d, Chosen w ∧ ∃ c : ℝ, 0 < c ∧ ∃ R₀ : ℝ, 2 ≤ R₀ ∧
    ∀ {L : ℕ} [NeZero L] (A : Trial d L), A.windows = H → R₀ ≤ A.R →
      A.μ = w.μ A.R ∧ Estimates w A.R c A.W₀ ∧ Estimates w A.R c A.W ∧
      ∀ p : Pair d L,
        let D := (unifSiteLaw d L).mean (cutDefect w A.R p)
        let loss := MeanMask.cost d * (A.R / L) * p.localTrace Finset.univ
        0 ≤ c * D ∧ c * D ≤ p.excess A.W₀ A.R A.μ Finset.univ + loss ∧
        p.excess A.W₀ A.R A.μ Finset.univ ≤ p.excess A.W A.R A.μ Finset.univ := by
  obtain ⟨w, hw, _, _, _, c, hc, he⟩ := hH.eventually_both hα
  obtain ⟨r, hr⟩ := eventually_atTop.mp he
  refine ⟨w, hw, c, hc, max 2 r, le_max_left _ _, ?_⟩
  intro L inst A hA hR
  have hb := hr A.R ((le_max_right _ _).trans hR)
  have h₀ : Estimates w A.R c A.W₀ := by rw [Trial.W₀, hA]; exact hb.1
  have h₁ : Estimates w A.R c A.W := by rw [Trial.W, hA]; exact hb.2
  have hμ : A.μ = w.μ A.R := h₁.mu_eq
  refine ⟨hμ, h₀, h₁, ?_⟩
  intro p
  have ht := h₀.torus_bound hc p
  rw [hμ]
  refine ⟨ht.1, ht.2, ?_⟩
  rw [Trial.W₀, Trial.W, hA]
  exact hH.torus_mono hα A.R _ p _

#print axioms atCoefficient
#print axioms ofChosen
#print axioms ofChosen_valid
#print axioms valid.base_valid
#print axioms valid.shared_blocks
#print axioms exists_valid
#print axioms Estimates
#print axioms Estimates.lattice_nonneg
#print axioms Estimates.oneBody_nonneg
#print axioms Estimates.defect_le_oneBody
#print axioms eventually_estimates
#print axioms valid.oneBody_mono
#print axioms valid.eventually_both
#print axioms valid.oneBody_bounds
#print axioms exists_both
#print axioms valid.mu_eq
#print axioms valid.shared_sea
#print axioms valid.newDensity_eq
#print axioms cutDefect
#print axioms Estimates.cut_bound
#print axioms Estimates.torus_bound
#print axioms valid.torus_mono
#print axioms valid.trial_bounds

end OneDrop.Pairs.Windows
