-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.MarkCharge
public import FromZero.Signed
public import FromZero.PairCut
import WeakExchange.DyadicPathsWalk

@[expose] public section
noncomputable section

namespace OneDrop.Crossing
open HubbardCoexistence HubbardFerro FixedU
open HubbardRegion (Space)
open FromZero (defects charge_allowed bare_bounded)
open FromZero.Match
open scoped Classical

/-! Theorem 5.6, Step 3. The matching law here always has flag false.
The only average is conditional on the given electron configuration. -/

variable {ι A : Type}

/-- The hole is the first coordinate. Only pairs with exactly one endpoint
in the cell contribute, with opposite signs for the two orientations. -/
def flux [DecidableEq A] (S : Finset A) (π : Pairs A) : ℝ :=
  ((π.filter fun p => p.1 ∈ S ∧ p.2 ∉ S).card : ℝ) -
    ((π.filter fun p => p.1 ∉ S ∧ p.2 ∈ S).card : ℝ)

def Crosses (Z : Finset ι) (B : ι → Finset A) (x y : A) : Prop :=
  ∃ i ∈ Z, ¬ (x ∈ B i ↔ y ∈ B i)

/-- Filter once over the pairs, even when several cells separate the endpoints. -/
def crossingPairs (Z : Finset ι) (B : ι → Finset A) (π : Pairs A) : Pairs A :=
  π.filter fun p => Crosses Z B p.1 p.2

theorem flux_le [DecidableEq A] {Z : Finset ι} (B : ι → Finset A)
    {i : ι} (hi : i ∈ Z) (π : Pairs A) :
    |flux (B i) π| ≤ ((crossingPairs Z B π).card : ℝ) := by
  rw [flux, abs_sub_le_iff]
  constructor
  · refine (sub_le_self _ (Nat.cast_nonneg _)).trans (Nat.cast_le.mpr (Finset.card_le_card ?_))
    intro p hp
    obtain ⟨hp, hx, hy⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨hp, i, hi, fun h => hy (h.mp hx)⟩
  · refine (sub_le_self _ (Nat.cast_nonneg _)).trans (Nat.cast_le.mpr (Finset.card_le_card ?_))
    intro p hp
    obtain ⟨hp, hx, hy⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨hp, i, hi, fun h => hx (h.mpr hy)⟩

variable {d : Dim} {L h : ℕ} [NeZero L] {X : OneDrop.Config d L}

/-- Signed electron charge equals the actual number of marks plus the net
number of pairs crossing the cell, for each valid matching separately. -/
theorem matching_identity (S : SetOfSites d L) {π : Pairs (V d L)}
    (hv : Valid (defects (d := d) X) π) :
    missing (d := d) S X = ((marks (defects (d := d) X) π ∩ S).card : ℝ) + flux S π := by
  have he := FromZero.decomposed hv (fun x => if x ∈ S then (1 : ℝ) else 0)
  rw [FromZero.extract_holes, FromZero.extract_doubles] at he
  rw [FromZero.sharp_signed, FromZero.signedCount, he, Finset.sum_boole,
    Finset.filter_mem_eq_inter]
  congr 1
  rw [flux, ← Finset.sum_boole, ← Finset.sum_boole, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases hx : p.1 ∈ S <;> by_cases hy : p.2 ∈ S <;> simp [hx, hy]

/-- The manuscript's N on a set of sites. -/
def markMass (S : SetOfSites d L) (X : OneDrop.Config d L) : ℝ :=
  ∑ x ∈ S, markProb (bare (d := d)) (defects (d := d) X) x

theorem markMass_eq_mean (S : SetOfSites d L) (X : OneDrop.Config d L) :
    markMass S X = mean (bare (d := d)) (defects (d := d) X) false
      (fun π => ((marks (defects (d := d) X) π ∩ S).card : ℝ)) := by
  have he := count_eq_mean (bare (d := d)) (defects (d := d) X)
    (fun x => if x ∈ S then (1 : ℝ) else 0)
  simpa only [FromZero.Match.count, ite_mul, one_mul, zero_mul, ← Finset.sum_filter,
    Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
    mul_one, markMass] using he

/-- The exact signed discrepancy before taking absolute values. -/
theorem mean_identity (ha : allowed (defects (d := d) X)) (S : SetOfSites d L) :
    missing (d := d) S X - markMass S X =
      mean (bare (d := d)) (defects (d := d) X) false (flux S) := by
  have hp : 0 < partition (bare (d := d)) (defects (d := d) X) false :=
    positive_law (d := d) (bare_bounded d L) ha false
  rw [markMass_eq_mean, ← mean_const _ hp (missing (d := d) S X), ← mean_sub]
  unfold mean
  refine congrArg (· / _) (Finset.sum_congr rfl fun π hπ => ?_)
  dsimp only
  rw [matching_identity (X := X) S (Finset.mem_filter.mp hπ).2, add_sub_cancel_left]

/-- The manuscript's Y, common to all the cells indexed by Z. -/
def crossingMean (Z : Finset ι) (B : ι → SetOfSites d L) (X : OneDrop.Config d L) : ℝ :=
  mean (bare (d := d)) (defects (d := d) X) false
    (fun π => ((crossingPairs Z B π).card : ℝ))

theorem crossingMean_nonneg (Z : Finset ι) (B : ι → SetOfSites d L)
    (X : OneDrop.Config d L) : 0 ≤ crossingMean Z B X :=
  FromZero.bare_mean_nonnegative (d := d) _ _ fun _ => Nat.cast_nonneg _

private lemma bare_pos (x y : V d L) : 0 < (bare (d := d)).w x y :=
  kernel_pos (n := d.toNat) (dist := distance (d := d)) (distance_nonneg (d := d)) x y

/-- The finite family can overlap and need not even cover the torus. -/
theorem charge_bound (ha : allowed (defects (d := d) X))
    (Z : Finset ι) (B : ι → SetOfSites d L) :
    ∀ i ∈ Z, |missing (d := d) (B i) X - markMass (B i) X| ≤ crossingMean Z B X := by
  intro i hi
  have hp : 0 < partition (bare (d := d)) (defects (d := d) X) false :=
    positive_law (d := d) (bare_bounded d L) ha false
  rw [mean_identity ha, crossingMean, mean, mean, abs_div, abs_of_pos hp]
  refine div_le_div_of_nonneg_right ?_ hp.le
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun π _ => ?_)
  have hw := weight_pos _ (bare_pos (d := d)) (bare_bounded d L)
    (defects (d := d) X) false π
  rw [abs_mul, abs_of_pos hw]
  exact mul_le_mul_of_nonneg_left (flux_le B hi π) hw.le

def cellSites (L q : ℕ) [NeZero L] (z : Space d) : SetOfSites d L :=
  sitesIn (d := d) (L := L) (cell L z q)

/-- All half-open cells in lattice units. The sector supplies nonemptiness
of the matching space and strict positivity of the normalizing constant. -/
theorem cell_bound (hh : h ≤ torusSites d L) (hx : X.card = torusSites d L - h)
    (q : ℕ) (Z : Finset (Space d)) :
    ∀ z ∈ Z, |MarkCharge.charge d L q z X -
      ∑ x ∈ cellSites L q z, markProb (bare (d := d)) (defects (d := d) X) x| ≤
        crossingMean Z (cellSites L q) X :=
  charge_bound (charge_allowed (d := d) hh hx).1 Z (cellSites L q)

/-! Boundary sites and the pair seeds from [N, (3.3)]. -/

/-- Both endpoints of each nearest-neighbor edge changing cell membership. -/
def boundary (Z : Finset ι) (B : ι → SetOfSites d L) : SetOfSites d L :=
  Z.biUnion fun i => MarkCharge.changing (B i)

variable {Z : Finset ι} {B : ι → SetOfSites d L} {I : SetOfSites d L}
    {x y : V d L}

section Paths
open WeakExchange.Paths

private lemma constant_on_walk (S : Finset A) {γ : List A} (hne : γ ≠ [])
    (hc : ∀ e ∈ walkBonds γ, e.1 ∈ S ↔ e.2 ∈ S) :
    γ.head hne ∈ S ↔ γ.getLast hne ∈ S := by
  induction γ with
  | nil => exact (hne rfl).elim
  | cons a rest ih =>
    cases rest with
    | nil => exact Iff.rfl
    | cons b tail =>
      have hab : a ∈ S ↔ b ∈ S := hc (a,b) List.mem_cons_self
      have ht := ih (List.cons_ne_nil b tail)
        (fun e he => hc e (List.mem_cons_of_mem _ he))
      rw [List.head_cons, List.getLast_cons_cons]
      exact hab.trans ht

/-- Along a coordinate geodesic, each cyclic coordinate distance from the
initial point is at most the corresponding distance to the final point. -/
private lemma path_distance {v : V d L} (hv : v ∈ torusPath x y) :
    distance (d := d) x v ≤ distance (d := d) x y := by
  rw [distance_comm (d := d) x v, distance_comm (d := d) x y]
  apply Real.sqrt_le_sqrt
  refine Finset.sum_le_sum fun i _ => ?_
  change (torusDist1D (x i) (v i) : ℝ) ^ 2 ≤ (torusDist1D (x i) (y i) : ℝ) ^ 2
  refine pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr ?_) _
  rcases (mem_torusPath x y).mp hv with rfl | ⟨j, t, ht, rfl⟩
  · exact le_rfl
  · by_cases hij : i = j
    · subst i
      simpa only [torusSegPt, lt_self_iff_false, ↓reduceIte] using
        (torusDist1D_step1D_left (x j) (y j) t).trans ht.le
    · by_cases hlt : i.val < j.val
      · simp [torusSegPt, hlt]
      · simp [torusSegPt, hlt, hij]

/-- A separated pair passes a site next to the separating face at most
one pair length from the hole, including across the periodic seam. -/
theorem boundary_witness (hxy : Crosses Z B x y) :
    ∃ z ∈ boundary Z B, distance (d := d) x z ≤ distance (d := d) x y := by
  obtain ⟨i, hi, hsep⟩ := hxy
  have hL : 2 ≤ L := by
    by_contra hlt
    have h1 : L = 1 := by have := NeZero.pos L; omega
    subst L
    exact hsep (by rw [Subsingleton.elim x y])
  have hc : ∃ e ∈ walkBonds (torusPath x y), ¬ (e.1 ∈ B i ↔ e.2 ∈ B i) := by
    by_contra hn
    apply hsep
    have ht := constant_on_walk (B i) (torusPath_ne_nil x y) (fun e he => by
      by_contra h
      exact hn ⟨e, he, h⟩)
    simpa only [torusPath_head, torusPath_getLast] using ht
  obtain ⟨e, he, hdiff⟩ := hc
  refine ⟨e.1, Finset.mem_biUnion.mpr ⟨i, hi, ?_⟩,
    path_distance (d := d) (walkBonds_mem_endpoints he).1⟩
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.2, torusPath_adj hL x y e he, ?_⟩
  by_cases ha : e.1 ∈ B i
  · have hb : e.2 ∉ B i := fun hb => hdiff (iff_of_true ha hb)
    simp [ha, hb]
  · have hb : e.2 ∈ B i := by
      by_contra hn
      exact hdiff (iff_of_false ha hn)
    simp [ha, hb]

end Paths

/-- The distance and seeds below unfold to the formulas for
`FromZero.Leaf.separation` and `FromZero.Leaf.surfaceSeeds I (fun _ => 0)`.
This keeps the leaf construction out of the imports. -/
def separation (I : SetOfSites d L) (x : V d L) : ℝ :=
  if h : I.Nonempty then I.inf' h (distance (d := d) x) else 0

def planeSeeds (I : SetOfSites d L) : Seeds (V d L) where
  single := fun _ => 0
  pair := fun x y => if I.Nonempty then (pairCut d L (separation I x)).pair x y else 0

lemma separation_nonneg (I : SetOfSites d L) (x : V d L) : 0 ≤ separation I x := by
  unfold separation
  split
  · exact Finset.le_inf' _ _ fun z _ => distance_nonneg (d := d) x z
  · exact le_rfl

theorem planeSeeds_bounded (I : SetOfSites d L) : (planeSeeds I).bounded := by
  constructor
  · intro x
    norm_num [planeSeeds]
  · intro x y
    by_cases hi : I.Nonempty
    · simpa only [planeSeeds, hi, ite_true] using
        (pairCut_bounded (d := d) (L := L) (separation_nonneg I x)).2 x y
    · norm_num [planeSeeds, hi]

/-- In fact the variable cutoff is attained on every crossing pair. -/
theorem crossing_seed (hI : boundary Z B ⊆ I) (hxy : Crosses Z B x y) :
    (planeSeeds I).pair x y = 1/2 := by
  obtain ⟨z, hz, hdist⟩ := boundary_witness hxy
  have hi : I.Nonempty := ⟨z, hI hz⟩
  have hle : separation I x ≤ distance (d := d) x y := by
    rw [separation, dite_eq_left hi]
    exact (Finset.inf'_le _ (hI hz)).trans hdist
  exact (ite_eq_left hi).trans (pairCut_pair_of_le (separation_nonneg I x) hle)

theorem crossing_count_le (hI : boundary Z B ⊆ I) (π : Pairs (V d L)) :
    ((crossingPairs Z B π).card : ℝ) ≤
      2 * ∑ p ∈ π, (planeSeeds I).pair p.1 p.2 := by
  rw [crossingPairs, ← Finset.sum_boole, Finset.mul_sum]
  refine Finset.sum_le_sum fun p _ => ?_
  split
  · rename_i hp
    rw [crossing_seed hI hp]
    norm_num
  · exact mul_nonneg (by norm_num) ((planeSeeds_bounded I).2 p.1 p.2).1

/-- Same conditional pair price as `FromZero.Leaf.selected I X`. -/
def selected (I : SetOfSites d L) (X : OneDrop.Config d L) : ℝ :=
  mean (bare (d := d)) (defects (d := d) X) false fun π =>
    ∑ p ∈ π, (planeSeeds I).pair p.1 p.2

theorem crossingMean_le_selected (ha : allowed (defects (d := d) X))
    (hI : boundary Z B ⊆ I) : crossingMean Z B X ≤ 2 * selected I X := by
  rw [selected, ← mean_mul]
  refine mean_mono_valid _ (bare_pos (d := d)) (bare_bounded d L) ha false ?_
  exact fun π _ => crossing_count_le hI π

/-- Comparison with the stopped doublon price in `FromZero.cleaning`.
The equality of the unseeded matching laws is used before the seed gain. -/
theorem crossingMean_le_stopped (ha : allowed (defects (d := d) X))
    (hI : boundary Z B ⊆ I) :
    crossingMean Z B X ≤ 2 * stopped (law (d := d) (planeSeeds I)) (defects (d := d) X) := by
  refine (crossingMean_le_selected ha hI).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  rw [selected, ← mean_law_false_eq_bare (d := d) (planeSeeds I)]
  exact torus_pair_seed_gain (d := d) (planeSeeds_bounded I) ha

/-- Step 3 on the prescribed sector, with a single random-matching error
for the entire grid and the union of its sites next to the planes. -/
theorem step_three (hh : h ≤ torusSites d L) (hx : X.card = torusSites d L - h)
    (q : ℕ) (Z : Finset (Space d)) :
    let B := cellSites (d := d) L q
    let Y := crossingMean Z B X
    (∀ z ∈ Z, |MarkCharge.charge d L q z X - markMass (B z) X| ≤ Y) ∧
      Y ≤ 2 * stopped (law (d := d) (planeSeeds (boundary Z B))) (defects (d := d) X) :=
  ⟨cell_bound hh hx q Z, crossingMean_le_stopped (charge_allowed hh hx).1 (Finset.Subset.refl _)⟩

#print axioms flux_le
#print axioms matching_identity
#print axioms markMass_eq_mean
#print axioms mean_identity
#print axioms crossingMean_nonneg
#print axioms charge_bound
#print axioms cell_bound
#print axioms boundary_witness
#print axioms planeSeeds_bounded
#print axioms crossing_seed
#print axioms crossing_count_le
#print axioms crossingMean_le_selected
#print axioms crossingMean_le_stopped
#print axioms step_three

end OneDrop.Crossing
