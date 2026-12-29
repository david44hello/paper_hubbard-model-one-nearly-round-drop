-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.Continuum
public import OneDrop.ActualSea
public import OneDrop.LiftEnergy
public import OneDrop.MeanMask

/-!
# Proposition 5.2, the pair at a fixed cut

The same window determines the periodic kernel, the infinite replacement
and the two energy forms. The estimates below concern one collar and one
translate of the mask.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OneDrop.CutWitness

open HubbardCoexistence OneDrop.Transfer OneDrop.OpenPair OneDrop.ActualSea
open FixedU (V)
open HubbardRegion (Direction Spinor)
open WeakExchange (Pair)
open scoped Classical Matrix

variable {d : Dim} {L : ℕ} [NeZero L]

/-- The conclusion of `Transfer.seaEstimate` after supplying the radius,
side, admissibility and the two threshold inequalities. -/
def SeaEstimateAt (w : Scales d) (R : ℝ) (L : ℕ) [NeZero L] (K : ℝ) : Prop :=
  ∀ α' ∈ Set.Ico (alpha0 d) (HubbardRegion.alpha d),
  ∀ δ ∈ Set.Ioo (0 : ℝ) (1 / 8),
  ∀ (P : Lines d) (g g' : LatticePair P) (H : P.Kernel)
    (m : ℕ) (v : Fin m → SiteZ d → Spinor),
    cubeSupported d R ((L : ℝ) / R) v →
    seaReplacement w R L g g' H v →
    |g'.oneBodyEnergy w R α' δ - g.oneBodyEnergy w R α' δ| +
      |g'.trace - g.trace| ≤
      K / ((L : ℝ) / R) * (g.oneBodyEnergy w R α' δ + g.trace)

/-- Both analytic inputs to the fixed cut follow at common thresholds
from the window and constant supplied in `Pairs.Opening`. -/
theorem thresholds {w : Scales d} {K : ℝ} (hw : Windows.Chosen w)
    (hs : seaEstimate d K w) :
    ∃ R₀ ℓ₀ : ℝ, 0 < R₀ ∧ 1 < ℓ₀ ∧
    ∀ R : ℝ, R₀ ≤ R → ∀ L : ℕ, ∀ [NeZero L], admissibleSide L →
      ℓ₀ ≤ (L : ℝ) / R →
      SeaEstimateAt w R L K ∧
      ∀ α' ∈ Set.Ico (alpha0 d) (HubbardRegion.alpha d),
        ∀ (P : Lines d) (g : LatticePair P), 0 ≤ g.oneBodyEnergy w R α' (1 / 16) := by
  obtain ⟨r, l, hr, hl, h⟩ := hs
  obtain ⟨r', hp⟩ := Filter.eventually_atTop.mp
    (SeaBridge.eventually_midpointPositive w hw.eventually_nonneg)
  refine ⟨max r r', l, hr.trans_le (le_max_left _ _), hl, ?_⟩
  intro R hR L _ hL hℓ
  obtain ⟨hr₁, hr₂⟩ := max_le_iff.mp hR
  refine ⟨h R hr₁ L hL hℓ, ?_⟩
  intro α' hα P g
  exact (hp R hr₂ (1 / 16) (by norm_num) P g).trans
    (SeaCost.oneBodyEnergy_mono g w (hr.trans_le hr₁) hα.1 _)

variable {A : Pairs.Trial d L} {B : Pairs.GridPlan d} {a : ℝ}
  {f : FixedU.Vec d L} {E : Pairs.Experiment A f} {s : A.Leaf f}
  {ω : E.Outcome s} {Q : Pair d L}

/-- Identify the collar's periodic matrix using the given window. The
same draw supplies the replacement and both identities on the interior. -/
private theorem replacement (ha : A.compatible B a) (w : Scales d)
    (hn : w.n = A.W.n) (hs : w.s A.R = A.W.s) (hwμ : w.μ A.R = A.μ)
    (hQ : E.isCollar s ω Q) (t : V d L) (ξ : V d L → ℝ)
    (hξ : ∀ x, ξ x ∈ Set.Icc (0 : ℝ) 1) (haway : Away t ξ A.R) :
    ∃ (p : Direction) (g' : LatticePair (lines Q t ξ)),
      g'.seaOn w A.R (interior A ω.I t ξ) p ∧
      ∃ (H : (lines Q t ξ).Kernel) (m : ℕ) (v : Fin m → SiteZ d → Spinor),
        cubeSupported d A.R ((L : ℝ) / A.R) v ∧
        seaReplacement w A.R L (liftPair Q t ξ hξ) g' H v := by
  obtain ⟨C, hΩ, hχ, _, D⟩ := CollarSea.compatible_decomposition ha hQ
  obtain ⟨g', hcube, hsea, hk⟩ := open_decomposition D w (radius_pos ha) t ξ hξ haway
    (fun x y => CollarSea.periodic_eq_torusSea A.W A.μ A.R w hn hs hwμ x y _ (rep_sub t x y))
  obtain ⟨hu, hp⟩ := spinor_direction C.hχ₀_unit
  have hline (z : SiteZ d) (hz : z ∈ interior A ω.I t ξ) :
      z ∈ (lines Q t ξ).Ω ∧ (lines Q t ξ).siteP z = directionP (direction C.χ₀) := by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hxS, hxξ⟩ := Finset.mem_filter.mp hx
    have hsite := CollarSea.siteP_away C hΩ hχ (Finset.mem_inter.mp hxS).2
    have hnz : ξ x ≠ 0 := by simp [hxξ]
    refine ⟨(mem_lines Q t ξ x).mpr ⟨hsite.1, hnz⟩, ?_⟩
    rw [siteP_rep, ite_eq_left hnz, hsite.2, hp]
  refine ⟨direction C.χ₀, g', ⟨fun _ hz => (hline _ hz).1, hu, fun z hz => (hline z hz).2, ?_⟩,
    _, _, _, hcube, hsea⟩
  intro z hz u hu'
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hu'
  obtain ⟨hxS, hxξ⟩ := Finset.mem_filter.mp hx
  obtain ⟨hyS, hyξ⟩ := Finset.mem_filter.mp hy
  ext i j
  rw [hk, CollarSea.replace_away C _ (Finset.mem_inter.mp hxS).2
    (Finset.mem_inter.mp hyS).2, hxξ, hyξ, Complex.ofReal_one, one_mul, mul_one, hp]
  rfl

/-- Proposition 5.2 at one cut of a collar. The energy on the right is
the actual truncated torus excess. Both estimates use the same pair on
the prescribed masked spin lines and the same constant from Lemma 5.1. -/
theorem fixed_cut {α' K : ℝ} (ha : A.compatible B a) (hw : A.windows.valid d α')
    (w : Scales d) (hn : w.n = A.W.n) (hs : w.s A.R = A.W.s) (hwμ : w.μ A.R = A.μ)
    (hR : 1 ≤ A.R) (hstop : (A.W.stop : ℝ) ≤ A.R / 4)
    (hα : α' ∈ Set.Ico (alpha0 d) (HubbardRegion.alpha d))
    (hK : 0 < K) (hsea : SeaEstimateAt w A.R L K)
    (hpos : ∀ (P : Lines d) (g : LatticePair P), 0 ≤ g.oneBodyEnergy w A.R α' (1 / 16))
    (hQ : E.isCollar s ω Q) (t : V d L) :
    let ξ := MeanMask.mask A.R t
    let hξ := MeanMask.mask_mem A.R t
    let g := liftPair Q t ξ hξ
    let c := (Q.truncate ξ hξ).excess A.W A.R A.μ Finset.univ
    let ℓ := (L : ℝ) / A.R
    ∃ (p : Direction) (g' : LatticePair (lines Q t ξ)),
      g'.seaOn w A.R (interior A ω.I t ξ) p ∧
      max (g'.transferEnergy w A.R α') 0 ≤ c + K / ℓ * (c + Q.localTrace Finset.univ) ∧
      |g'.trace - g.trace| ≤ K / ℓ * (c + Q.localTrace Finset.univ) := by
  intro ξ hξ g c ℓ
  have hR' : 0 < A.R := zero_lt_one.trans_le hR
  have haway : Away t ξ A.R := MeanMask.away hR' t
  obtain ⟨p, g', hon, H, m, v, hcube, hrep⟩ := replacement ha w hn hs hwμ hQ t ξ hξ haway
  have he : g.oneBodyEnergy w A.R α' (1 / 16) = c := by
    obtain ⟨_, _, _, _, hall, _⟩ := hw
    obtain ⟨_, _, _, _, _, htest, _, hδ⟩ := hall A.R
    change A.W.α = α' at htest
    change A.W.δ = 1 / 16 at hδ
    have e := oneBodyEnergy_eq_excess Q t ξ hξ w A.W hR' haway hn.symm hs.symm hstop
    rw [htest, hδ, hwμ] at e
    exact e
  have hδ : (1 / 16 : ℝ) ∈ Set.Ioo 0 (1 / 8) := by norm_num
  have hdiff := hsea α' hα _ hδ _ g g' H m v hcube hrep
  rw [he] at hdiff
  have hKℓ : 0 ≤ K / ℓ := div_nonneg hK.le (div_nonneg (Nat.cast_nonneg _) hR'.le)
  have hbound := hdiff.trans (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (OpenPair.trace_le Q t ξ hξ)) hKℓ)
  refine ⟨p, g', hon, (g'.max_transferEnergy_le_oneBodyEnergy w hR'
    (SeaCost.alpha_range hα) hδ (hpos _ g')).trans ?_, ?_⟩
  · rw [add_comm, ← sub_le_iff_le_add]
    exact (le_abs_self _).trans ((le_add_of_nonneg_right (abs_nonneg _)).trans hbound)
  · exact (le_add_of_nonneg_left (abs_nonneg _)).trans hbound

#print axioms thresholds
#print axioms replacement
#print axioms fixed_cut

end OneDrop.CutWitness
