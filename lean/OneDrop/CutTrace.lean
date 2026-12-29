-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.Pairs
public import WeakExchange.GluePriceSea

/-! # Proposition 5.2, the mean trace before cutting the torus -/

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OneDrop.Pairs

open Filter Topology HubbardCoexistence HubbardFerro FixedU
open WeakExchange (Law Pair fermiModes nnFermiModes)
open HubbardSurface.Sec1 (rhoStarConst_pos kappaConst_pos)
open RoundDrop (surfaceScale)
open scoped Classical

variable {d : Dim} {L : ℕ} [NeZero L] {A : Trial d L} {f : Vec d L}

/-- Trace at one site of the periodic sea, in lattice units. -/
def Trial.seaDensity (A : Trial d L) : ℝ :=
  ((fermiModes d L A.W A.μ).card : ℝ) / (torusSites d L : ℝ)

namespace Experiment

variable (E : Experiment A f)

/-- A unit branch has a nonzero configuration. Its bare matching gives
both inequalities on the same full-cube mark count, on every leaf. -/
theorem full_volume_le (he : E.valid) (hb : A.par.b ∈ Set.Ioo (0 : ℝ) (1/8))
    (hu : 0 < A.U) (s : A.Leaf f) :
    WeakExchange.vol d A.R (A.full s.val) ≤ 2 * A.h / rhoStarConst d := by
  obtain ⟨X,hX⟩ : ∃ X : OneDrop.Config d L, A.vector f s X ≠ 0 := by
    by_contra! hz
    have hzero : A.vector f s = 0 := by ext X; exact hz X
    have hn := E.unit s
    rw [hzero,norm_zero] at hn
    exact zero_ne_one hn
  obtain ⟨_,_,hl,hr⟩ := he.2.1 s X hX
  have hρ := rhoStarConst_pos d
  have hR : 0 < A.R := HubbardSurface.polaronR_pos d hu
  have hpos : 0 ≤ rhoStarConst d * WeakExchange.vol d A.R (A.full s.val) := by
    unfold WeakExchange.vol
    positivity
  rw [mul_assoc] at hl
  have hhalf := (mul_le_mul_of_nonneg_right
    (show (1:ℝ)/2 ≤ 1 - 2*A.par.b by linarith only [hb.2]) hpos).trans (hl.trans hr)
  rw [le_div_iff₀ hρ, mul_comm]
  linarith only [hhalf]

/-- On the deep interior, summing the two diagonal spin entries counts
the periodic scalar density exactly once. -/
theorem sea_trace_eq {s : A.Leaf f} {ω : E.Outcome s} {Q : Pair d L}
    (hsea : E.sea s ω Q) :
    Q.localTrace (A.seaSet ω.I) = ((A.seaSet ω.I).card : ℝ) * A.seaDensity := by
  obtain ⟨χ,hχ,_,hΓ⟩ := hsea
  have hdiag (i : Fin 2) : (rankOneProj χ i i).re = ‖χ i‖ ^ 2 := by
    rw [rankOneProj, Matrix.of_apply, mul_comm, RCLike.star_def, Complex.conj_mul',
      ← Complex.ofReal_pow, Complex.ofReal_re]
  rw [Pair.localTrace, ← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_congr rfl fun x hx => ?_
  have ha := (Finset.mem_inter.mp hx).2
  calc
    _ = ∑ i, ‖χ i‖ ^ 2 * A.seaDensity := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hΓ x ha x ha i i, WeakExchange.periodicSea_eq_torusSeaR, Matrix.of_apply]
      change (rankOneProj χ i i *
        (WeakExchange.torusSeaR d L (fermiModes d L A.W A.μ) x x : ℂ)).re = _
      simp only [WeakExchange.torusSeaR_diag, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, mul_zero, sub_zero, hdiag, Trial.seaDensity]
    _ = A.seaDensity := by rw [← Finset.sum_mul, hχ, one_mul]

/-- The only part charged at the bulk rate is the deep interior of I. -/
theorem trace_le_outside (he : E.valid) (hb : A.par.b ∈ Set.Ioo (0 : ℝ) (1/8))
    (hu : 0 < A.U) {B : ℝ} (hρ : A.seaDensity ≤ B / A.R ^ d.toNat)
    {s : A.Leaf f} {ω : E.Outcome s} {Q : Pair d L}
    (hi : ω.I ⊆ A.full s.val) (hsea : E.sea s ω Q) :
    Q.localTrace Finset.univ ≤ 2 * B / rhoStarConst d * A.h +
      Q.localTrace (A.seaSet ω.I)ᶜ := by
  have hR : 0 < A.R := HubbardSurface.polaronR_pos d hu
  have hnonneg : 0 ≤ A.seaDensity := by unfold Trial.seaDensity; positivity
  have hB : 0 ≤ B := (mul_nonneg hnonneg (pow_pos hR d.toNat).le).trans
    ((le_div_iff₀ (pow_pos hR _)).mp hρ)
  have hsub : A.seaSet ω.I ⊆ A.full s.val := Finset.inter_subset_left.trans hi
  have hsplit : Q.localTrace (A.seaSet ω.I) + Q.localTrace (A.seaSet ω.I)ᶜ =
      Q.localTrace Finset.univ := by
    unfold Pair.localTrace
    exact Finset.sum_add_sum_compl _ _
  rw [← hsplit, E.sea_trace_eq hsea]
  refine add_le_add ?_ le_rfl
  calc
    _ ≤ ((A.full s.val).card : ℝ) * (B / A.R ^ d.toNat) :=
      mul_le_mul (Nat.cast_le.mpr (Finset.card_le_card hsub)) hρ hnonneg (Nat.cast_nonneg _)
    _ = B * WeakExchange.vol d A.R (A.full s.val) := by unfold WeakExchange.vol; ring
    _ ≤ B * (2 * A.h / rhoStarConst d) :=
      mul_le_mul_of_nonneg_left (E.full_volume_le he hb hu s) hB
    _ = _ := by ring

/-- Proposition 5.2, first trace estimate, for the very same family Q
as in Proposition 3.4. No conditions are needed on null draws. -/
theorem mean_trace_le (he : E.valid) (hb : A.par.b ∈ Set.Ioo (0 : ℝ) (1/8))
    (hu : 0 < A.U) {B Cstar : ℝ} (hρ : A.seaDensity ≤ B / A.R ^ d.toNat)
    (Q : E.PairFamily) (Z : A.Leaf f → ℝ)
    (hsea : ∀ s ω, E.positive s ω → ω.I ⊆ A.full s.val ∧ E.sea s ω (Q s ω))
    (hout : ∀ s, E.conditional s (fun ω => (Q s ω).localTrace (A.seaSet ω.I)ᶜ) ≤ Z s)
    (hZ : E.leaves.mean Z ≤ Cstar * surfaceScale d A.h) :
    E.mean (fun s ω => (Q s ω).localTrace Finset.univ) ≤
      2 * B / rhoStarConst d * A.h + Cstar * surfaceScale d A.h := by
  let c := 2 * B / rhoStarConst d * A.h
  calc
    _ ≤ E.leaves.mean (fun s => c + Z s) := by
      apply Law.mean_le
      intro s _
      calc
        _ ≤ E.conditional s (fun ω => c + (Q s ω).localTrace (A.seaSet ω.I)ᶜ) := by
          unfold conditional
          apply Law.mean_le
          intro t ht
          apply Law.mean_le
          intro r hr
          apply Law.mean_le
          intro I hI
          apply Law.mean_le
          intro i hi
          obtain ⟨hsub,hs⟩ := hsea s ⟨t,r,I,i⟩ ⟨ht,hr,hI,hi⟩
          exact E.trace_le_outside he hb hu hρ hsub hs
        _ = c + E.conditional s (fun ω => (Q s ω).localTrace (A.seaSet ω.I)ᶜ) := by
          simp only [conditional, Law.mean_add, Law.mean_const]
        _ ≤ c + Z s := add_le_add le_rfl (hout s)
    _ = c + E.leaves.mean Z := by rw [Law.mean_add, Law.mean_const]
    _ ≤ _ := add_le_add le_rfl hZ

end Experiment

/-! ## A uniform choice of the bulk constant -/

/-- A nearest-neighbor count at four times the upper bound on the
rescaled chemical potential. This constant precedes the windows. -/
def seaDensityCap (d : Dim) : ℝ :=
  ((Real.sqrt (4 * (kappaConst d + 1)) + 2) / 2) ^ d.toNat

theorem seaDensityCap_pos (d : Dim) : 0 < seaDensityCap d := by
  unfold seaDensityCap
  positivity

open WeakExchange.Balanced

/-- Uniformity in the side starts at L = R. The shrinking endpoint of
the window confines the occupied frequencies to a fixed rescaled ball.
On this ball we can count with the nearest-neighbor dispersion. -/
theorem Windows.seaDensity_le {H : Windows} {α' : ℝ} (hw : H.valid d α') :
    ∃ R₀ : ℝ, 1 ≤ R₀ ∧ ∀ {L : ℕ} [NeZero L] (A : Trial d L),
      A.windows = H → R₀ ≤ A.R → A.R ≤ (L : ℝ) →
      A.seaDensity ≤ seaDensityCap d / A.R ^ d.toNat := by
  obtain ⟨_,_,_,_,_,_,_,hstop,_⟩ := hw
  have hκ : 0 < kappaConst d + 1 := add_pos (kappaConst_pos d) one_pos
  obtain ⟨r,u,hr,hu,hbal⟩ := balanced_rescaled_approx d zero_lt_one
  obtain ⟨v,hv,hball⟩ := multiW_sublevel_subset_ball d hκ
  obtain ⟨r',hr'⟩ := eventually_atTop.mp (hstop.eventually (gt_mem_nhds (lt_min hu hv)))
  refine ⟨max r r', hr.trans (le_max_left _ _), ?_⟩
  intro L inst A hwin hR₀ hL
  have hrR := (le_max_left _ _).trans hR₀
  have hR : 0 < A.R := zero_lt_one.trans_le (hr.trans hrR)
  have hs : (A.W.stop : ℝ) / A.R ≤ min u v := by
    simpa only [Trial.W, hwin] using (hr' A.R ((le_max_right _ _).trans hR₀)).le
  have hμ : A.R ^ 2 * A.μ ≤ kappaConst d + 1 := by
    have h := hbal A.R A.μ A.W.n A.W.s hrR A.W.blocks A.W.first
      (hs.trans (min_le_left _ _)) (balanced_balancedMu d hR A.W.n A.W.s)
    linarith only [(abs_lt.mp h).2]
  have hsub : fermiModes d L A.W A.μ ⊆
      nnFermiModes d L A.R (4 * (kappaConst d + 1)) := by
    intro k hk
    let p := Pair.frequency d L k
    have hp : multiW d A.W.n A.W.s p < A.μ := (Finset.mem_filter.mp hk).2
    have hb := hball A.R A.W.n A.W.s hR A.W.blocks A.W.first
      (hs.trans (min_le_right _ _)) p
      ((mul_le_mul_of_nonneg_left hp.le (sq_nonneg A.R)).trans hμ)
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    calc
      A.R ^ 2 * multiW d 1 1 p ≤ A.R ^ 2 * torMomNormSq p :=
        mul_le_mul_of_nonneg_left (multiW_le_torMomNormSq d le_rfl le_rfl p) (sq_nonneg _)
      _ = ‖rescaledMom d A.R p‖ ^ 2 := (rescaledMom_norm_sq d hR p).symm
      _ < (2 * Real.sqrt (kappaConst d + 1)) ^ 2 :=
        pow_lt_pow_left₀ hb (norm_nonneg _) (by norm_num)
      _ = 4 * (kappaConst d + 1) := by rw [mul_pow, Real.sq_sqrt hκ.le]; ring
  exact (div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hsub))
    (Nat.cast_nonneg (torusSites d L))).trans
    (WeakExchange.GluePrice.seaModeDensity_le d L hR hL
      (show 0 ≤ 4 * (kappaConst d + 1) by positivity))

/-- The cell lower bound and divisibility already ensure the required
torus size for every valid choice of the localization parameters. -/
theorem Trial.radius_le_side (A : Trial d L) {ζ : ℝ} (hp : A.par.valid d ζ)
    (hu : 0 < A.U) : A.R ≤ (L : ℝ) := by
  have hw : 8 ≤ A.par.w := by
    refine le_trans ?_ hp.2.1
    rw [le_div_iff₀ hp.1.1]
    linarith only [hp.1.2]
  have hR : 0 < A.R := HubbardSurface.polaronR_pos d hu
  have hk : A.par.w * A.R / 8 ≤ (A.K.k : ℝ) := A.K.size.1
  have hL : (A.K.k : ℝ) ≤ L :=
    Nat.cast_le.mpr (Nat.le_of_dvd (NeZero.pos _) A.K.divides)
  linarith only [hk,hL,mul_le_mul_of_nonneg_right hw hR.le]

/-- Proposition 3.4 supplies one family realizing the original excess
estimate and the new trace estimate simultaneously. No additional
asymptotic assumption on L or density input is needed here. -/
theorem Windows.pairs_mean_trace {H : Windows} {α' : ℝ} (hw : H.valid d α') :
    ∃ R₀ : ℝ, 1 ≤ R₀ ∧ ∀ {L : ℕ} [NeZero L] {A : Trial d L} {f : Vec d L}
      (E : Experiment A f) {X ζ Cstar Carea Cpay : ℝ},
      A.windows = H → R₀ ≤ A.R → 0 < A.U → A.par.valid d ζ →
      E.valid → E.pairBounds X ζ Cstar Carea Cpay →
      ∃ Q : E.PairFamily,
        E.mean (fun s ω => (Q s ω).excess A.W A.R A.μ Finset.univ) ≤
          X + ζ * surfaceScale d A.h ∧
        E.mean (fun s ω => (Q s ω).localTrace Finset.univ) ≤
          2 * seaDensityCap d / rhoStarConst d * A.h + Cstar * surfaceScale d A.h := by
  obtain ⟨R₀,hR₀,hρ⟩ := Windows.seaDensity_le hw
  refine ⟨R₀,hR₀,?_⟩
  intro L inst A f E X ζ Cstar Carea Cpay hwin hr hu hp he hpair
  obtain ⟨Q,Z,_,hZ,hX,hlive,hout,_⟩ := hpair
  refine ⟨Q,hX,E.mean_trace_le he hp.1 hu (hρ A hwin hr (A.radius_le_side hp hu))
    Q Z ?_ (fun s => (hout s).2) hZ⟩
  intro s ω hω
  obtain ⟨_,hi,_,_,_,_,hs,_⟩ := hlive s ω hω
  exact ⟨hi,hs⟩

end OneDrop.Pairs

#print axioms OneDrop.Pairs.Experiment.full_volume_le
#print axioms OneDrop.Pairs.Experiment.sea_trace_eq
#print axioms OneDrop.Pairs.Experiment.trace_le_outside
#print axioms OneDrop.Pairs.Experiment.mean_trace_le
#print axioms OneDrop.Pairs.seaDensityCap_pos
#print axioms OneDrop.Pairs.Windows.seaDensity_le
#print axioms OneDrop.Pairs.Trial.radius_le_side
#print axioms OneDrop.Pairs.Windows.pairs_mean_trace
