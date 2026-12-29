-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.CutTrace
public import OneDrop.OpenPair
public import OneDrop.SeaEstimate

/-! # Proposition 5.2, the trace after opening and replacing the sea

The upper bound uses the entire periodic sea in the interior. The lower
bound keeps just the part on which the cut is identically one. Thus the
seam is charged at the target density, even when the torus density is
larger. The change of the trace under sea replacement is kept explicit.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OneDrop

open Filter Topology HubbardCoexistence HubbardFerro FixedU
open WeakExchange (Pair Region Window away fermiModes torusDist1D)
open Transfer (Scales LatticePair)
open scoped Classical ComplexOrder

variable {d : Dim} {L : ℕ} [NeZero L]

namespace TraceDrift

/-- Periodic density per lattice site, with the normalization of Trial.seaDensity. -/
def seaDensity (d : Dim) (L : ℕ) [NeZero L] (W : Window) (μ : ℝ) : ℝ :=
  ((fermiModes d L W μ).card : ℝ) / (torusSites d L : ℝ)

/-- Sites of I strictly within 2R lattice steps of at least one cut plane. -/
def seam (R : ℝ) (t : V d L) (I : Region d L) : Region d L :=
  I.filter fun x => ∃ a : Fin d.toNat, (torusDist1D (x a) (t a) : ℝ) < 2 * R

variable {W : Window} {R μ w : ℝ} {Q : Pair d L} {I F : Region d L}

/-- The periodic trace identity also holds on a subset left after deleting
the seam. Both spin components together give one copy of the scalar sea. -/
private theorem sea_trace_on (hsea : Pair.joinsSea W R μ w Q Iᶜ)
    {T : Region d L} (ht : T ⊆ away d (5 * w * R) Iᶜ) :
    Q.localTrace T = (T.card : ℝ) * seaDensity d L W μ := by
  obtain ⟨χ,hχ,_,hΓ⟩ := hsea
  have hdiag (i : Fin 2) : (rankOneProj χ i i).re = ‖χ i‖ ^ 2 := by
    rw [rankOneProj, Matrix.of_apply, mul_comm, RCLike.star_def, Complex.conj_mul',
      ← Complex.ofReal_pow, Complex.ofReal_re]
  rw [Pair.localTrace, ← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_congr rfl fun x hx => ?_
  calc
    _ = ∑ i, ‖χ i‖ ^ 2 * seaDensity d L W μ := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hΓ x (ht hx) x (ht hx) i i, WeakExchange.periodicSea_eq_torusSeaR, Matrix.of_apply]
      change (rankOneProj χ i i *
        (WeakExchange.torusSeaR d L (fermiModes d L W μ) x x : ℂ)).re = _
      simp only [WeakExchange.torusSeaR_diag, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, mul_zero, sub_zero, hdiag, seaDensity]
    _ = seaDensity d L W μ := by rw [← Finset.sum_mul, hχ, one_mul]

omit [NeZero L] in
private theorem vol_mono (hR : 0 < R) {S T : Region d L} (hst : S ⊆ T) :
    WeakExchange.vol d R S ≤ WeakExchange.vol d R T :=
  div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hst)) (pow_pos hR _).le

omit [NeZero L] in
private theorem vol_diff {S T : Region d L} (hst : S ⊆ T) :
    WeakExchange.vol d R (T \ S) + WeakExchange.vol d R S = WeakExchange.vol d R T := by
  unfold WeakExchange.vol
  rw [← add_div, ← Nat.cast_add, Finset.card_sdiff_add_card_eq_card hst]

private theorem diagonal_nonneg (Q : Pair d L) (x : V d L) :
    0 ≤ ∑ i, (Q.Γ (x,i) (x,i)).re :=
  Finset.sum_nonneg fun i _ =>
    (Complex.nonneg_iff.mp (Q.positive.diag_nonneg (i := (x,i)))).1

private theorem trace_lower (Q : Pair d L) (t : V d L) (ξ : V d L → ℝ)
    (hξ : ∀ x, ξ x ∈ Set.Icc (0 : ℝ) 1) {T : Region d L}
    (ht : ∀ x ∈ T, ξ x = 1) :
    Q.localTrace T ≤ (OpenPair.liftPair Q t ξ hξ).trace := by
  rw [OpenPair.trace_weighted, Pair.localTrace]
  calc
    _ = ∑ x ∈ T, ξ x ^ 2 * ∑ i, (Q.Γ (x,i) (x,i)).re := by
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [ht x hx, one_pow, one_mul]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ T)
      fun x _ _ => mul_nonneg (sq_nonneg _) (diagonal_nonneg Q x)

private theorem drift_of_bounds {x y a ρ u v b z : ℝ} (hρ : 0 ≤ ρ) (hz : 0 ≤ z)
    (hu : 0 ≤ u) (huv : u ≤ v) (hmiss : v ≤ u + b)
    (hl : a * u ≤ x) (hh : x ≤ a * v + z) :
    |y - ρ * v| ≤ |y - x| + z + |a - ρ| * v + ρ * b := by
  have hd := mul_le_mul_of_nonneg_left hmiss hρ
  have he := mul_le_mul_of_nonneg_left huv (abs_nonneg (a - ρ))
  apply abs_le.mpr
  constructor
  · linarith only [neg_le_abs (y - x), hz, hl, hd, he,
      mul_le_mul_of_nonneg_right (neg_le_abs (a - ρ)) hu]
  · linarith only [le_abs_self (y - x), hh, hd, mul_le_mul_of_nonneg_left huv hρ,
      mul_le_mul_of_nonneg_right (le_abs_self (a - ρ)) (hu.trans huv)]

private theorem drift_of_sea_trace (hR : 0 < R) (hi : I ⊆ F)
    (hsea : Pair.joinsSea W R μ w Q Iᶜ)
    (hs : Q.localTrace (I ∩ away d (5 * w * R) Iᶜ) =
      ((I ∩ away d (5 * w * R) Iᶜ).card : ℝ) * seaDensity d L W μ)
    (t : V d L) (ξ : V d L → ℝ) (hξ : ∀ x, ξ x ∈ Set.Icc (0 : ℝ) 1)
    (hone : ∀ x : V d L, (∀ a : Fin d.toNat, 2 * R ≤ (torusDist1D (x a) (t a) : ℝ)) →
      ξ x = 1) (g' : LatticePair (OpenPair.lines Q t ξ)) :
    |g'.trace - rhoStarConst d * WeakExchange.vol d R F| ≤
      |g'.trace - (OpenPair.liftPair Q t ξ hξ).trace| +
      Q.localTrace (I ∩ away d (5 * w * R) Iᶜ)ᶜ +
      |R ^ d.toNat * seaDensity d L W μ - rhoStarConst d| * WeakExchange.vol d R F +
      rhoStarConst d * (WeakExchange.vol d R (F \ I) +
        WeakExchange.vol d R (I \ (I ∩ away d (5 * w * R) Iᶜ)) +
        WeakExchange.vol d R (seam R t I)) := by
  let S := I ∩ away d (5 * w * R) Iᶜ
  let T := S \ seam R t I
  have hts : T ⊆ S := Finset.sdiff_subset
  have hsi : S ⊆ I := Finset.inter_subset_left
  have hsm : S \ T ⊆ seam R t I := by
    intro x hx
    obtain ⟨hxs,hxt⟩ := Finset.mem_sdiff.mp hx
    by_contra h
    exact hxt (Finset.mem_sdiff.mpr ⟨hxs,h⟩)
  have hfull : ∀ x ∈ T, ξ x = 1 := by
    intro x hx
    apply hone
    intro a
    exact le_of_not_gt fun ha => (Finset.mem_sdiff.mp hx).2
      (Finset.mem_filter.mpr ⟨hsi (hts hx),a,ha⟩)
  have hscale (B : Region d L) : (B.card : ℝ) * seaDensity d L W μ =
      R ^ d.toNat * seaDensity d L W μ * WeakExchange.vol d R B := by
    unfold WeakExchange.vol
    field_simp
  have hz : 0 ≤ Q.localTrace Sᶜ :=
    Finset.sum_nonneg fun x _ => diagonal_nonneg Q x
  have hu : 0 ≤ WeakExchange.vol d R T := div_nonneg (Nat.cast_nonneg _) (pow_pos hR _).le
  refine drift_of_bounds (HubbardSurface.Sec1.rhoStarConst_pos d).le hz hu
    (vol_mono hR (hts.trans (hsi.trans hi))) ?_ ?_ ?_
  · linarith only [vol_diff (R := R) hi, vol_diff (R := R) hsi, vol_diff (R := R) hts,
      vol_mono hR hsm]
  · have he := sea_trace_on hsea (hts.trans Finset.inter_subset_right)
    rw [← hscale, ← he]
    exact trace_lower Q t ξ hξ hfull
  · have hsplit : Q.localTrace S + Q.localTrace Sᶜ = Q.localTrace Finset.univ :=
      Finset.sum_add_sum_compl _ _
    have ha : 0 ≤ R ^ d.toNat * seaDensity d L W μ := by unfold seaDensity; positivity
    refine (OpenPair.trace_le Q t ξ hξ).trans ?_
    rw [← hsplit]
    refine add_le_add ?_ le_rfl
    exact (hs.trans (hscale S)).le.trans (mul_le_mul_of_nonneg_left
      (vol_mono hR (hsi.trans hi)) ha)

/-- Proposition 5.2, the pointwise estimate for the numbers. The second
pair can in particular be the output of a sea replacement on the same lines.
No assumptions on its construction are needed once the trace change is paid. -/
theorem trace_drift (hR : 0 < R) (hi : I ⊆ F) (hsea : Pair.joinsSea W R μ w Q Iᶜ)
    (t : V d L) (ξ : V d L → ℝ) (hξ : ∀ x, ξ x ∈ Set.Icc (0 : ℝ) 1)
    (hone : ∀ x : V d L, (∀ a : Fin d.toNat, 2 * R ≤ (torusDist1D (x a) (t a) : ℝ)) →
      ξ x = 1) (g' : LatticePair (OpenPair.lines Q t ξ)) :
    |g'.trace - rhoStarConst d * WeakExchange.vol d R F| ≤
      |g'.trace - (OpenPair.liftPair Q t ξ hξ).trace| +
      Q.localTrace (I ∩ away d (5 * w * R) Iᶜ)ᶜ +
      |R ^ d.toNat * seaDensity d L W μ - rhoStarConst d| * WeakExchange.vol d R F +
      rhoStarConst d * (WeakExchange.vol d R (F \ I) +
        WeakExchange.vol d R (I \ (I ∩ away d (5 * w * R) Iᶜ)) +
        WeakExchange.vol d R (seam R t I)) :=
  drift_of_sea_trace hR hi hsea (sea_trace_on hsea Finset.inter_subset_right) t ξ hξ hone g'

/-! ## Density of the periodic sea -/

/-- The mode count in the trace bound is the Fourier sum at the origin. -/
theorem seaDensity_eq (b : Scales d) (hn : b.n = W.n) (hs : b.s R = W.s)
    (hμ : b.μ R = μ) :
    seaDensity d L W μ = Windows.torusDensity b R L := by
  simp only [seaDensity, Windows.torusDensity, fermiInd, hn, hs, hμ, Finset.sum_boole]
  rfl

/-- The two thresholds are simultaneous and work on every admissible
side. Only the zero displacement in the sea approximation is used. -/
theorem torusDensity_close (b : Scales d) {ε : ℝ} (hε : 0 < ε) :
    ∃ R₀ ℓ₀ : ℝ, 0 < R₀ ∧ 1 < ℓ₀ ∧ ∀ R : ℝ, R₀ ≤ R → ∀ L : ℕ, ∀ [NeZero L],
      admissibleSide L → ℓ₀ ≤ (L : ℝ) / R →
      |R ^ d.toNat * Windows.torusDensity b R L - rhoStarConst d| < ε := by
  obtain ⟨C,_,ha⟩ := sea_approximation d
  obtain ⟨r,ℓ,he⟩ := ha b
  have hlim : Tendsto (fun l : ℝ => C / l) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  obtain ⟨l',hl'⟩ := eventually_atTop.mp (hlim.eventually_lt_const (half_pos hε))
  obtain ⟨r',hr'⟩ := eventually_atTop.mp
    (Metric.tendsto_nhds.mp (Windows.rho_limit b) (ε/2) (half_pos hε))
  refine ⟨max 1 (max r r'), max 2 (max ℓ l'), zero_lt_one.trans_le (le_max_left _ _),
    lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2) (le_max_left _ _), ?_⟩
  intro R hR L inst hL hℓ
  obtain ⟨hr,hr₂⟩ := max_le_iff.mp (max_le_iff.mp hR).2
  obtain ⟨hl,hl₂⟩ := max_le_iff.mp (max_le_iff.mp hℓ).2
  have hdiag := (he R hr L hL hl).at_zero
  rw [SeaCost.infinite_zero, SeaCost.kernel, Windows.torusSea_zero, Complex.ofReal_re] at hdiag
  have hρ := hr' R hr₂
  rw [Real.dist_eq] at hρ
  exact (abs_sub_le _ (b.rho R) _).trans_lt
    ((add_lt_add (hdiag.trans_lt (hl' _ hl₂)) hρ).trans_eq (add_halves ε))

end TraceDrift

namespace Pairs

variable {A : Trial d L} {f : Vec d L}

/-- The same bound in the variables of the pair experiment, using its
full-interior trace identity from CutTrace. -/
theorem Experiment.trace_drift (E : Experiment A f) {s : A.Leaf f} {ω : E.Outcome s}
    {Q : Pair d L} (hR : 0 < A.R) (hi : ω.I ⊆ A.full s.val) (hsea : E.sea s ω Q)
    (t : V d L) (ξ : V d L → ℝ) (hξ : ∀ x, ξ x ∈ Set.Icc (0 : ℝ) 1)
    (hone : ∀ x : V d L, (∀ a : Fin d.toNat, 2 * A.R ≤ (torusDist1D (x a) (t a) : ℝ)) →
      ξ x = 1) (g' : LatticePair (OpenPair.lines Q t ξ)) :
    |g'.trace - rhoStarConst d * WeakExchange.vol d A.R (A.full s.val)| ≤
      |g'.trace - (OpenPair.liftPair Q t ξ hξ).trace| + Q.localTrace (A.seaSet ω.I)ᶜ +
      |A.R ^ d.toNat * A.seaDensity - rhoStarConst d| * WeakExchange.vol d A.R (A.full s.val) +
      rhoStarConst d * (WeakExchange.vol d A.R (A.full s.val \ ω.I) +
        WeakExchange.vol d A.R (ω.I \ A.seaSet ω.I) +
        WeakExchange.vol d A.R (TraceDrift.seam A.R t ω.I)) :=
  TraceDrift.drift_of_sea_trace (W := A.W) (μ := A.μ) (w := A.par.w) (Q := Q)
    hR hi hsea (E.sea_trace_eq hsea) t ξ hξ hone g'

/-- The trial thresholds depend on the fixed windows and tolerance.
All subsequent trials with those windows use the same transfer scales. -/
theorem Windows.seaDensity_close {H : Windows} {α' : ℝ} (hw : H.valid d α')
    {ε : ℝ} (hε : 0 < ε) :
    ∃ R₀ ℓ₀ : ℝ, 0 < R₀ ∧ 1 < ℓ₀ ∧ ∀ {L : ℕ} [NeZero L] (A : Trial d L),
      A.windows = H → admissibleSide L → R₀ ≤ A.R → ℓ₀ ≤ (L : ℝ) / A.R →
      |A.R ^ d.toNat * A.seaDensity - rhoStarConst d| < ε := by
  obtain ⟨_,_,n,_,hall,_,_,_,b,_,hbn,hbs⟩ := hw
  obtain ⟨R₀,ℓ₀,hr,hl,h⟩ := TraceDrift.torusDensity_close b hε
  refine ⟨R₀,ℓ₀,hr,hl,?_⟩
  intro L inst A hwin hL hR hℓ
  have hn : b.n = A.W.n := by
    rw [Trial.W, hwin]
    exact hbn.trans (hall A.R).2.1.symm
  have hs : b.s A.R = A.W.s := by
    rw [Trial.W, hwin]
    exact congrFun hbs A.R
  have hμ : b.μ A.R = A.μ := by
    rw [OneDrop.Windows.threshold_eq b (hr.trans_le hR), hn, hs]
    rfl
  have heq : A.seaDensity = OneDrop.Windows.torusDensity b A.R L :=
    TraceDrift.seaDensity_eq b hn hs hμ
  rw [heq]
  exact h A.R hR L hL hℓ

/-- Joint convergence along any family of trials in the selected windows. -/
theorem Windows.seaDensity_limit {H : Windows} {α' : ℝ} (hw : H.valid d α')
    {ι : Type*} {l : Filter ι} {N : ι → ℕ} [∀ i, NeZero (N i)]
    (B : ∀ i, Trial d (N i)) (hwin : ∀ᶠ i in l, (B i).windows = H)
    (hadm : ∀ᶠ i in l, admissibleSide (N i))
    (hr : Tendsto (fun i => (B i).R) l atTop)
    (hl : Tendsto (fun i => (N i : ℝ) / (B i).R) l atTop) :
    Tendsto (fun i => (B i).R ^ d.toNat * (B i).seaDensity) l (𝓝 (rhoStarConst d)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨R₀,ℓ₀,_,_,h⟩ := Windows.seaDensity_close hw hε
  filter_upwards [hwin, hadm, hr.eventually_ge_atTop R₀, hl.eventually_ge_atTop ℓ₀]
    with i hi ha hR hℓ
  rw [Real.dist_eq]
  exact h (B i) hi ha hR hℓ

end Pairs
end OneDrop

#print axioms OneDrop.TraceDrift.trace_drift
#print axioms OneDrop.Pairs.Experiment.trace_drift
#print axioms OneDrop.TraceDrift.seaDensity_eq
#print axioms OneDrop.TraceDrift.torusDensity_close
#print axioms OneDrop.Pairs.Windows.seaDensity_close
#print axioms OneDrop.Pairs.Windows.seaDensity_limit
