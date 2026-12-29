-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.LiftDensity
public import FromZero.LayerCost
import ExactHubbard.ProjectedGraph
import HubbardCoexistence.Phys.PinnedLocal.Expect
import HubbardSurface.Sec7TypicalBase
import Mathlib

@[expose] public section
noncomputable section

namespace OneDrop.Shell

open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro
open ExactHubbard
open FromZero (Potential)
open FromZero.Patch (box background termPrice localRate)
open scoped Classical InnerProductSpace

variable {d : Dim} {L : ℕ} [NeZero L] {Z : Potential d L} {r : ℕ}
    {U C ε : ℝ} {V : Type} [Fintype V] [DecidableEq V]
    {j : V → FixedU.V d L} {Φ : ElectronOp V} {f : Ensemble d L}

namespace ShellOperator

/-! ### The projected bond -/

/-- A full gauge gives the singlet formula for every distinct pair. The auxiliary
graph can be empty, so the ambient torus need not be bipartite. -/
lemma avg_singlet_nonneg (hf : ∀ i, f.v i ∈ projectedSpace (FixedU.V d L))
    {x y : FixedU.V d L} (hxy : x ≠ y) : 0 ≤ f.avg (singletOp x y) := by
  obtain ⟨g, hg⟩ := Pinned.exists_fullGauge (⊥ : SimpleGraph (FixedU.V d L))
    ⟨fun _ => false, fun _ _ h => False.elim h⟩
  refine Finset.sum_nonneg fun i _ => ?_
  rw [Pinned.expect_singlet hg (hf i) hxy]
  exact Crossover.singletIn_nonneg _ _ _ _

/-- The projected range removes both projections in the kinetic expectation.
Only eigenvectors with nonzero weight have to be in this range. -/
private lemma state_compress (hstate : IsState Φ) (hp : LinearMap.range Φ ≤ projectedSpace V)
    (T : ElectronOp V) :
    stateExpect (projectionOp V * T * projectionOp V) Φ = stateExpect T Φ := by
  obtain ⟨_, w, ψ, _, _, hw, h⟩ := HubbardSurface.Sec7.stateExpect_spectral_decomp Φ hstate.1
  rw [h, h]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hz : w i = 0
  · simp [hz]
  have hv : ψ i ∈ projectedSpace V := by
    have hm := (projectedSpace V).smul_mem (w i : ℂ)⁻¹
      (hp (LinearMap.mem_range_self Φ (ψ i)))
    rwa [hw i, inv_smul_smul₀ (Complex.ofReal_ne_zero.mpr hz)] at hm
  refine congrArg (w i * ·) ?_
  change expect (projectionOp V * T * projectionOp V) (ψ i) = expect T (ψ i)
  rw [Pinned.expect_emb _ hv, Pinned.expect_emb T hv]
  exact Finset.sum_congr rfl fun η _ => by rw [projected_apply T hv]

/-- On the projected ensemble the two directed hops have the same
combined expectation before and after doublon pinching. -/
private lemma avg_rawHop (hf : ∀ i, f.v i ∈ projectedSpace (FixedU.V d L))
    (x y : FixedU.V d L) :
    f.avg (FixedU.bondHopD x y) = f.avg (FixedU.BeforeCut.rawHop x y) := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Coherent.unpinch (hf i), FixedU.BeforeCut.rawHop, Finset.sum_add_distrib,
    neg_add, Pinned.expect_add]
  rfl

lemma avg_kineticBond (hj : Function.Injective j) (hstate : IsState Φ)
    (hp : LinearMap.range Φ ≤ projectedSpace V)
    (hf : ∀ i, f.v i ∈ projectedSpace (FixedU.V d L))
    (havg : ∀ T : FixedU.Op d L, f.avg T = stateExpect (pullOp (spinMap j) T) Φ)
    (x y : V) :
    f.avg (FixedU.bondHopD (j x) (j y)) + f.avg (emptyOp (j x)) + f.avg (emptyOp (j y)) =
      stateExpect (kineticBond x y) Φ := by
  rw [avg_rawHop hf, havg, LiftDensity.avg_emptyOp hj havg, LiftDensity.avg_emptyOp hj havg]
  simp only [FixedU.BeforeCut.rawHop, pullOp_neg, pullOp_sum, pullOp_add, pullOp_bilinear j hj]
  have hsub (A B : ElectronOp V) : stateExpect (A - B) Φ = stateExpect A Φ - stateExpect B Φ := by
    simp only [stateExpect, sub_mul, map_sub, Complex.sub_re]
  unfold kineticBond
  dsimp only
  rw [hsub, state_compress hstate hp]
  simp only [stateExpect, neg_mul, add_mul, map_neg, map_add, Complex.neg_re, Complex.add_re]
  ring

/-- Internal links count both orientations, with the factor one half in
`Join.link`. Discarding the exchange term gives an upper bound. -/
lemma links_le (hu : 0 < U) (hj : Function.Injective j) (hstate : IsState Φ)
    (hp : LinearMap.range Φ ≤ projectedSpace V)
    (hf : ∀ i, f.v i ∈ projectedSpace (FixedU.V d L))
    (havg : ∀ T : FixedU.Op d L, f.avg T = stateExpect (pullOp (spinMap j) T) Φ)
    (B : Finset V) :
    (∑ x ∈ B.image j, ∑ y ∈ B.image j, Join.link f U x y) ≤
      polaronR d U ^ 2 * ((∑ x ∈ B, ∑ y ∈ B, if (torusGraph d.toNat L).Adj (j x) (j y)
        then stateExpect (kineticBond x y) Φ else 0) / 2) := by
  have hJ : 0 ≤ exchangeJ U := div_nonneg (by norm_num) hu.le
  rw [← mul_div_assoc, mul_div_right_comm, Finset.mul_sum, Finset.sum_image hj.injOn]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [Finset.mul_sum, Finset.sum_image hj.injOn]
  refine Finset.sum_le_sum fun y _ => ?_
  by_cases h : (torusGraph d.toNat L).Adj (j x) (j y)
  · rw [Join.link_eq f U h, ite_eq_left h, avg_kineticBond hj hstate hp hf havg]
    exact mul_le_mul_of_nonneg_left (sub_le_self _
      (mul_nonneg hJ (avg_singlet_nonneg hf h.ne))) (by positivity)
  · simp [Join.link, h]

/-! ### Interactions supported inside the box -/

open FixedU (SetOfSites onorm onorm_nonneg)
open FromZero.Patch (count count_nn short_avg short_at avg_abs)

/-- Each site in a support contained in A already belongs to A. Sum its
charge there before using the per-site bound on the full family. -/
private lemma internal_avg_le (f : Ensemble d L) (A : SetOfSites d L)
    (F : FixedU.BeforeCut.Family d L) (p : FixedU.V d L → ℝ) (M : ℝ)
    (hp : ∀ x, 0 ≤ p x)
    (hw : ∀ x, (∑ S : SetOfSites d L, if x ∈ S then onorm (d := d) (F S) else 0) ≤ M)
    (ha : ∀ S, |f.avg (F S)| ≤ onorm (d := d) (F S) * ∑ x ∈ S, p x) :
    (∑ S ∈ A.powerset, |f.avg (F S)|) ≤ M * ∑ x ∈ A, p x := by
  calc
    _ ≤ ∑ S ∈ A.powerset, ∑ x ∈ A, (if x ∈ S then onorm (d := d) (F S) else 0) * p x := by
      refine Finset.sum_le_sum fun S hS => (ha S).trans_eq ?_
      have hfil : A.filter (· ∈ S) = S := by
        ext x
        exact Finset.mem_filter.trans (and_iff_right_of_imp fun hx => Finset.mem_powerset.mp hS hx)
      simp only [ite_mul, zero_mul, ← Finset.sum_filter, hfil, Finset.mul_sum]
    _ ≤ _ := by
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_le_sum fun x _ => ?_
      rw [← Finset.sum_mul]
      refine mul_le_mul_of_nonneg_right (le_trans ?_ (hw x)) (hp x)
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun S _ _ => ?_
      split
      · exact onorm_nonneg _
      · exact le_rfl

/-- The internal short terms cost only defects inside the region. The
per-site bound in `Z.good` already includes the tail coefficient ε,
so the volume estimate needs no separate use of its sign. -/
lemma internal_bound (hz : Z.good U C ε r) (hu : 0 < U) (hc : 0 < C) (_he : 0 ≤ ε)
    (f : Ensemble d L) (A : SetOfSites d L) :
    |∑ S ∈ A.powerset, termPrice Z U f S| ≤
      localRate d C / polaronR d U ^ d.toNat * (∑ x ∈ A, count f x) +
        ε * regionVol (d := d) U A := by
  have hs := internal_avg_le f A Z.short (count f) (localRate d C * exchangeJ U)
    (count_nn f) (short_at hz hu hc) (short_avg hz f)
  have ht := internal_avg_le f A Z.tail (fun _ => 1) (ε * exchangeJ U)
    (fun _ => zero_le_one) hz.2.2.2.2.2.2.2.2 (by
      intro S
      rcases S.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
      · simp [hz.2.2.2.1.zero, FromZero.Patch.avg_zero]
      exact (avg_abs f _).trans (le_mul_of_one_le_right (onorm_nonneg _)
        (Finset.single_le_sum (f := fun _ => (1 : ℝ)) (fun _ _ => zero_le_one) hx)))
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at ht
  have h := mul_le_mul_of_nonneg_left (add_le_add hs ht) (sq_nonneg (polaronR d U))
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans ?_ (h.trans_eq ?_))
  · rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun S _ => ?_
    rw [termPrice, abs_mul, abs_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (sq_nonneg _)
  rw [regionVol, ← Join.scaled_volume d hu (localRate d C), ← Join.scaled_volume d hu (A.card : ℝ)]
  ring

end ShellOperator

/-- Upper cost of the projected state on a finite part of the torus.
The charge term is an equality for every real chemical potential. -/
theorem projected_box_le (hz : Z.good U C ε r) (hu : 0 < U) (hc : 0 < C) (he : 0 ≤ ε)
    (hj : Function.Injective j) (hstate : IsState Φ)
    (hp : LinearMap.range Φ ≤ projectedSpace V)
    (hf : ∀ i, f.v i ∈ projectedSpace (FixedU.V d L))
    (havg : ∀ T : FixedU.Op d L, f.avg T = stateExpect (pullOp (spinMap j) T) Φ)
    (μ : ℝ) (B : Finset V) :
    box Z U μ f (B.image j) ≤
      polaronR d U ^ 2 * ((∑ x ∈ B, ∑ y ∈ B, if (torusGraph d.toNat L).Adj (j x) (j y)
        then stateExpect (kineticBond x y) Φ else 0) / 2) -
      μ * (∑ x ∈ B, stateExpect (emptyOp x) Φ) +
      (background d U + ε) * regionVol (d := d) U (B.image j) +
      localRate d C / polaronR d U ^ d.toNat * (∑ x ∈ B, stateExpect (emptyOp x) Φ) := by
  have hb := ShellOperator.links_le hu hj hstate hp hf havg B
  have ht := (abs_le.mp (ShellOperator.internal_bound hz hu hc he f (B.image j))).2
  rw [Finset.sum_image hj.injOn] at ht
  simp only [FromZero.Patch.count, LiftDensity.avg_double_zero hf, add_zero,
    LiftDensity.avg_emptyOp hj havg] at ht
  have hv : f.avg (FixedU.localVacancies (B.image j)) = ∑ x ∈ B, stateExpect (emptyOp x) Φ := by
    rw [FixedU.localVacancies, Join.avg_sum, Finset.sum_image hj.injOn]
    exact Finset.sum_congr rfl fun x _ => LiftDensity.avg_emptyOp hj havg x
  rw [box, Coherent.atom_layer U (background d U) μ (B.image j)
    (fun x _ => LiftDensity.avg_double_zero hf x), hv]
  exact (add_le_add (add_le_add le_rfl hb) ht).trans_eq (by ring)

#print axioms ShellOperator.avg_singlet_nonneg
#print axioms ShellOperator.avg_kineticBond
#print axioms ShellOperator.links_le
#print axioms ShellOperator.internal_bound
#print axioms projected_box_le

end OneDrop.Shell
