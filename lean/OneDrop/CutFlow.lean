-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.CutMetrics
public import FromZero.FourAverage
public import FromZero.PairMotion

@[expose] public section
noncomputable section

namespace OneDrop.Cut
open HubbardCoexistence HubbardFerro FixedU
open FromZero.Match (distance)
open scoped Classical

/-! Lemma 2.7(a), Step c. Count translations of a single pair before
dividing by the number of sites. The cut can be an arbitrary set. -/

variable {d : Dim} {L : ℕ} [NeZero L]

omit [NeZero L] in
private lemma mem_moved_iff (B : SetOfSites d L) (t x : V d L) :
    x ∈ moved (d := d) t B ↔ x - 4 • t ∈ B := by
  rw [moved, FromZero.Circuit.mem_shiftS_iff (d := d)]
  constructor
  · rintro ⟨z, hz, rfl⟩
    rwa [add_sub_cancel_left]
  · exact fun h => ⟨_, h, add_sub_cancel _ _⟩

private lemma flow_singleton_eq (B : SetOfSites d L) (x y : V d L) :
    flow (d := d) {B} x y =
      ∑ t : V d L, edge (d := d) B (x - 4 • t) (y - 4 • t) := by
  simp only [flow, Finset.sum_singleton, edge, mem_moved_iff (d := d)]

/-- Complementation preserves separation for each translation. -/
theorem flow_compl (B : SetOfSites d L) (x y : V d L) :
    flow (d := d) {Bᶜ} x y = flow (d := d) {B} x y := by
  rw [flow_singleton_eq, flow_singleton_eq]
  refine Finset.sum_congr rfl fun t _ => ?_
  by_cases hx : x - 4 • t ∈ B <;> by_cases hy : y - 4 • t ∈ B <;>
    simp only [edge, Finset.mem_compl, hx, hy] <;> norm_num

/-- The preimage of any site under the fourfold shift has size at most
`4^d`, including when the side is divisible by four. -/
private lemma shifted_count_le (S : SetOfSites d L) (x : V d L) :
    (∑ t : V d L, if x - 4 • t ∈ S then (1 : ℝ) else 0) ≤
      (4 : ℝ) ^ d.toNat * S.card := by
  have h := FromZero.four_average (d := d) (fun z => if z ∈ S then (1 : ℝ) else 0)
    (fun _ => by split <;> norm_num) x
  simpa only [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter] using h

/-- Charge a separated pair to the endpoint that lies in the shifted set. -/
theorem flow_le_card (B : SetOfSites d L) (x y : V d L) :
    flow (d := d) {B} x y ≤ 2 * (4 : ℝ) ^ d.toNat * B.card := by
  rw [flow_singleton_eq, mul_assoc, two_mul]
  refine le_trans ?_ (add_le_add (shifted_count_le (d := d) B x)
    (shifted_count_le (d := d) B y))
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun t _ => ?_
  by_cases hx : x - 4 • t ∈ B <;> by_cases hy : y - 4 • t ∈ B <;>
    simp only [edge, hx, hy] <;> norm_num

private lemma card_cutEnds_le (B : SetOfSites d L) :
    (cutEnds (d := d) B).card ≤ 2 * (cutBonds (d := d) B).card := by
  unfold cutEnds
  refine Finset.card_biUnion_le.trans ?_
  calc
    _ ≤ ∑ _e ∈ cutBonds (d := d) B, 2 :=
      Finset.sum_le_sum fun _ _ => Finset.card_le_two
    _ = _ := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-- A change across an adjacent pair puts its first site in the cut ends.
Orient the witness from the inside to the outside in both cases. -/
private lemma edge_le_cutEnds (B : SetOfSites d L) {u v : V d L}
    (h : (torusGraph d.toNat L).Adj u v) :
    edge (d := d) B u v ≤ if u ∈ cutEnds (d := d) B then (1 : ℝ) else 0 := by
  by_cases hu : u ∈ B <;> by_cases hv : v ∈ B
  · simp [edge, hu, hv]
    split <;> norm_num
  · have he : u ∈ cutEnds (d := d) B := Finset.mem_biUnion.mpr
      ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu, hv, h⟩, by simp⟩
    simp [edge, hu, hv, he]
  · have he : u ∈ cutEnds (d := d) B := Finset.mem_biUnion.mpr
      ⟨(v, u), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv, hu, h.symm⟩, by simp⟩
    simp [edge, hu, hv, he]
  · simp [edge, hu, hv]
    split <;> norm_num

/-- At one nearest-neighbor step, sum over shifts by counting the preimages
of the cut ends under translation of the first endpoint. -/
private lemma flow_adj_le (B : SetOfSites d L) {u v : V d L}
    (h : (torusGraph d.toNat L).Adj u v) :
    flow (d := d) {B} u v ≤ (4 : ℝ) ^ d.toNat * (cutEnds (d := d) B).card := by
  rw [flow_singleton_eq]
  refine le_trans ?_ (shifted_count_le (d := d) (cutEnds (d := d) B) u)
  refine Finset.sum_le_sum fun t _ => edge_le_cutEnds (d := d) B ?_
  simp only [sub_eq_add_neg]
  rw [add_comm u, add_comm v]
  exact Phys.Plaquette.adj_add_left h

/-- Telescope the translated indicators along the canonical coordinate
path. Its number of steps is at most `d * distance x y`. -/
theorem flow_le_cutBonds (B : SetOfSites d L) (x y : V d L) :
    flow (d := d) {B} x y ≤ 2 * (4 : ℝ) ^ d.toNat * d.toNat *
      (distance (d := d) x y * (cutBonds (d := d) B).card) := by
  have hdist := FromZero.Match.distance_nonneg (d := d) x y
  have hc : ((cutEnds (d := d) B).card : ℝ) ≤ 2 * (cutBonds (d := d) B).card := by
    exact_mod_cast card_cutEnds_le (d := d) B
  calc
    _ ≤ (d.toNat : ℝ) * distance (d := d) x y *
        ((4 : ℝ) ^ d.toNat * (cutEnds (d := d) B).card) := by
      simp only [flow, Finset.sum_singleton, edge]
      refine FromZero.Match.sum_abs_sub_le_distance_mul_of_adj (d := d)
        (fun u t : V d L => if u ∈ moved (d := d) t B then (1 : ℝ) else 0)
        (by positivity) ?_ x y
      intro u v huv
      simpa only [flow, Finset.sum_singleton, edge] using flow_adj_le (d := d) B huv
    _ ≤ (d.toNat : ℝ) * distance (d := d) x y *
        ((4 : ℝ) ^ d.toNat * (2 * (cutBonds (d := d) B).card)) := by gcongr
    _ = _ := by ring

/-- The sharper minimum, also valid for coincident sites and empty cuts. -/
theorem flow_le_min (B : SetOfSites d L) (x y : V d L) :
    flow (d := d) {B} x y ≤ 2 * (4 : ℝ) ^ d.toNat * d.toNat *
      min (B.card : ℝ) (distance (d := d) x y * (cutBonds (d := d) B).card) := by
  have hd : 1 ≤ (d.toNat : ℝ) := by cases d <;> norm_num [Dim.toNat]
  rw [mul_min_of_nonneg _ _ (by positivity)]
  exact le_min ((flow_le_card (d := d) B x y).trans
    (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) hd)
      (Nat.cast_nonneg _))) (flow_le_cutBonds (d := d) B x y)

/-- Lemma 2.7(a), Step c, in the normalization of `flow`. Both sides
use the volume and boundary of the original set B. -/
theorem exists_flow_bound (d : Dim) :
    ∃ C : ℝ, 0 < C ∧ ∀ (L : ℕ) [NeZero L], upperSide L →
      ∀ (B : SetOfSites d L) (x y : V d L),
        flow (d := d) {B} x y ≤ C * min (B.card : ℝ)
          ((1 + distance (d := d) x y) * (cutBonds (d := d) B).card) ∧
        flow (d := d) {Bᶜ} x y ≤ C * min (B.card : ℝ)
          ((1 + distance (d := d) x y) * (cutBonds (d := d) B).card) := by
  have hd : 0 < d.toNat := by cases d <;> decide
  refine ⟨2 * (4 : ℝ) ^ d.toNat * d.toNat, by positivity, ?_⟩
  intro L _ _ B x y
  rw [flow_compl, and_self]
  refine (flow_le_min (d := d) B x y).trans ?_
  gcongr
  exact le_add_of_nonneg_left zero_le_one

#print axioms flow_compl
#print axioms flow_le_card
#print axioms flow_le_cutBonds
#print axioms flow_le_min
#print axioms exists_flow_bound

end OneDrop.Cut
