-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.OpenPair
public import OneDrop.SeaBridge
import WeakExchange.PeriodColumns
import WeakExchange.TruncatedPairMatrix

/-! # Proposition 5.2, the energy of one opened period

The two square factors may have different index sets. Compare their kernel
increments on each bond, keeping the window coefficient and the full planar
test. The buffer allows summation over a single period for every active step.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OneDrop.OpenPair

open HubbardCoexistence OneDrop.Transfer OneDrop.SeaCost OneDrop.SeaBridge
open FixedU (V)
open WeakExchange (Pair Window torusDist1D)
open WeakExchange.TruncatedPair (diffGram gramBondCost kernelQbar pair_qbar_eq_kernelQbar)
open WeakExchange.Period (buffered liftSite liftSet along_step fold_step folded_mem bond_sum)
open scoped Classical Matrix

variable {d : Dim} {L : ℕ} [NeZero L] {R : ℝ}

/-! ## Reversal of a lattice bond -/

private lemma bond_swap (P : Lines d) (α δ : ℝ) (x y : SiteZ d) :
    P.bond α δ y x = P.bond α δ x y := by
  unfold Lines.bond
  dsimp only
  rw [Matrix.trace_mul_comm (P.line y) (P.line x), add_comm (P.line y) (P.line x)]

private lemma pairSum_forward {P : Lines d} (g : LatticePair P) (α δ : ℝ) (z : SiteZ d) :
    pairSum g (P.bond α δ) z = ∑' x, cost g (P.bond α δ) z x := by
  have he : (∑' x, cost g (P.bond α δ) (-z) x) = ∑' x, cost g (P.bond α δ) z x := by
    rw [← (Equiv.addRight z).tsum_eq]
    refine tsum_congr fun x => ?_
    change cost g _ (-z) (x + z) = _
    rw [cost, cost, add_neg_cancel_right, bond_swap P α δ x (x + z), inc_swap g (x + z) x]
  rw [pairSum, he]
  ring

/-! ## The full two-site density matrix -/

private lemma weight_one (X : SpinMatrix) : weight 1 X = ∑ i, (X i i).re := by
  rw [weight, Matrix.one_mul, Matrix.trace, Complex.re_sum]
  rfl

private lemma weight_line (q : Pair d L) (x : V d L) (X : SpinMatrix) :
    weight (q.line x) X = ∑ i, ((q.line x * X * (q.line x)ᴴ) i i).re := by
  have he : (q.line x * X * (q.line x)ᴴ).trace = (q.line x * X).trace := by
    rw [Matrix.trace_mul_comm, (q.line_isProj x).1, ← Matrix.mul_assoc, (q.line_isProj x).2]
  rw [weight, ← he, Matrix.trace, Complex.re_sum]
  rfl

variable (p : Pair d L) (t : V d L) (ξ : V d L → ℝ) (hξ : ∀ x, ξ x ∈ Set.Icc (0 : ℝ) 1)

private lemma line_rep (x : V d L) :
    (lines p t ξ).line (rep t x) = (p.truncate ξ hξ).line x := by
  simp only [Lines.line, Pair.line, Lines.siteP, mem_lines, Pair.siteP,
    Pair.truncate, Finset.mem_filter]
  simp [lines, fold_rep]

private lemma inc_rep (x y : V d L) :
    inc (liftPair p t ξ hξ).kernel (rep t x) (rep t y) =
      diffGram (p.truncate ξ hξ).Γ x y := by
  ext i j
  simp only [inc, Matrix.sub_apply, kernel_rep, diffGram, Matrix.of_apply, Pair.truncate_kernel]
  abel

private lemma bond_rep (W : Window) (x y : V d L) :
    weight ((lines p t ξ).bond W.α W.δ (rep t x) (rep t y))
      (inc (liftPair p t ξ hξ).kernel (rep t x) (rep t y)) =
      gramBondCost (p.truncate ξ hξ) W (p.truncate ξ hξ).Γ x y := by
  simp only [inc_rep, Lines.bond, gramBondCost, line_rep p t ξ hξ]
  -- The periodic test abbreviates the trace expression by projDist.
  split <;> split
  · exact weight_one _
  · rename_i h hn
    exact (hn h).elim
  · rename_i hn h
    exact (hn h).elim
  · rw [weight_add_left, weight_mul_left, weight_mul_left, weight_add_left,
      weight_one, weight_line, weight_line]

/-! ## Bonds meeting the support stay inside the period -/

private lemma buffered_truncate (W : Window) (hR : 0 < R) (ha : Away t ξ R)
    (hstop : (W.stop : ℝ) ≤ R / 4) : buffered (p.truncate ξ hξ) t W.stop := by
  intro x hx i
  have h := ha x (Finset.mem_filter.mp hx).2 i
  rw [torusDist1D, Nat.cast_min, Nat.cast_sub (ZMod.val_lt _).le, le_min_iff] at h
  simp only [liftSite, Int.cast_natCast]
  constructor <;> linarith only [h.1, h.2, hstop, hR]

private lemma inc_off {P : Lines d} (g : LatticePair P) {x y : SiteZ d}
    (hx : x ∉ P.Ω) (hy : y ∉ P.Ω) : inc g.kernel x y = 0 := by
  simp [inc, LatticePair.kernel, Lines.block, hx, hy]

private lemma step_sum (W : Window) (hb : buffered (p.truncate ξ hξ) t W.stop)
    (a : Fin d.toNat) {k : ℕ} (hk : (k : ℝ) ≤ W.stop) :
    pairSum (liftPair p t ξ hξ) ((lines p t ξ).bond W.α W.δ) (step a k) =
      ∑ x : V d L, gramBondCost (p.truncate ξ hξ) W (p.truncate ξ hξ).Γ x
        (x + Pi.single a (k : ZMod L)) := by
  let q := p.truncate ξ hξ
  let P := lines p t ξ
  let g := liftPair p t ξ hξ
  let f := cost g (P.bond W.α W.δ) (step a k)
  rw [pairSum_forward]
  have hsum : (∑' z, f z) = ∑ x, f (rep t x) := by
    apply bond_sum hb a hk f
    intro z hz hy
    change z ∉ P.Ω at hz
    change z + step a k ∉ P.Ω at hy
    simp [f, cost, inc_off g hz hy, weight]
  refine hsum.trans (Finset.sum_congr rfl fun x _ => ?_)
  let y := x + Pi.single a (k : ZMod L)
  change weight (P.bond W.α W.δ (rep t x) (rep t x + step a k))
    (inc g.kernel (rep t x) (rep t x + step a k)) = gramBondCost q W q.Γ x y
  refine Eq.trans ?_ (bond_rep p t ξ hξ W x y)
  by_cases hm : x ∈ q.Ω ∨ y ∈ q.Ω
  · have he : rep t x + step a k = rep t y := along_step hb x a hk hm
    rw [he]
  · have hx : rep t x ∉ P.Ω := fun h => hm (Or.inl (WeakExchange.Period.mem_lift.mp h))
    have hy : rep t y ∉ P.Ω := fun h => hm (Or.inr (WeakExchange.Period.mem_lift.mp h))
    have hz : rep t x + step a k ∉ P.Ω := by
      intro h
      change liftSite t x + Pi.single a (k : ℤ) ∈ liftSet t q.Ω at h
      have hf := folded_mem h
      rw [fold_step] at hf
      exact hm (Or.inr hf)
    rw [inc_off g hx hz, inc_off g hx hy]
    simp [weight]

private lemma average_eq_qbar (w : Scales d) (W : Window) (hR : 0 < R) (ha : Away t ξ R)
    (hn : W.n = w.n) (hs : W.s = w.s R) (hstop : (W.stop : ℝ) ≤ R / 4) :
    R ^ 2 * avg w R (pairSum (liftPair p t ξ hξ) ((lines p t ξ).bond W.α W.δ)) =
      (p.truncate ξ hξ).qbar W R Finset.univ := by
  have hb := buffered_truncate p t ξ hξ W hR ha hstop
  rw [pair_qbar_eq_kernelQbar, kernelQbar, avg, ← hn, ← hs, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [avg_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u hu => ?_
  have hk : (u.2 : ℝ) ≤ W.stop := Nat.cast_le.mpr (HubbardTexture.mem_scaleSet W.first hu).2
  rw [step_sum p t ξ hξ W hb a hk]
  simp only [Finset.mem_univ, ↓reduceIte, div_pow]
  ring

/-- Opening a buffered mask preserves the full one-body energy. This holds
for every window threshold, including δ = 1/16, in both dimensions. -/
theorem oneBodyEnergy_eq_excess (w : Scales d) (W : Window) (hR : 0 < R) (ha : Away t ξ R)
    (hn : W.n = w.n) (hs : W.s = w.s R) (hstop : (W.stop : ℝ) ≤ R / 4) :
    (liftPair p t ξ hξ).oneBodyEnergy w R W.α W.δ =
      (p.truncate ξ hξ).excess W R (w.μ R) Finset.univ := by
  have hc : (lines p t ξ).Ω.card = (p.truncate ξ hξ).Ω.card :=
    Finset.card_image_of_injective _ (rep_injective t)
  rw [LatticePair.oneBodyEnergy, form_average _ w hR, average_eq_qbar p t ξ hξ w W hR ha hn hs hstop,
    hc, Pair.excess, Finset.inter_univ]
  have ht := trace_eq p t ξ hξ
  unfold LatticePair.trace at ht
  rw [ht]

/-- Proposition 5.2, the fixed-cut comparison before replacing the torus sea.
The coefficient bounds are built into the window. -/
theorem oneBodyEnergy_le_excess (w : Scales d) (W : Window) (hR : 0 < R) (ha : Away t ξ R)
    (hn : W.n = w.n) (hs : W.s = w.s R) (_hδ : W.δ = 1 / 16)
    (hstop : (W.stop : ℝ) ≤ R / 4) (_hL : 4 * R ≤ L) :
    (liftPair p t ξ hξ).oneBodyEnergy w R W.α W.δ ≤
      (p.truncate ξ hξ).excess W R (w.μ R) Finset.univ :=
  (oneBodyEnergy_eq_excess p t ξ hξ w W hR ha hn hs hstop).le

#print axioms oneBodyEnergy_eq_excess
#print axioms oneBodyEnergy_le_excess

end OneDrop.OpenPair
