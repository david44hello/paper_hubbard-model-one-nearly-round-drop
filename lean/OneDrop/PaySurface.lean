-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.ChargeSplit
public import OneDrop.MainClaims
import Mathlib

/-!
## Proposition 3.3, Step 1, the large full-volume case

We average translations by a box of at least twice the cardinality of
the full set. A translation by at most k grid steps in each coordinate
can be realized in k simultaneous steps, since the payment uses the
maximum distance. At any one step the exiting points inject into the
ordered boundary pairs, even if the path wraps around the torus.
-/

@[expose] public section
noncomputable section
namespace OneDrop.PaySurface
open HubbardCoexistence HubbardFerro HubbardSurface WeakExchange FixedU ExactHubbard
open FromZero FromZero.Labels
open RoundDrop (power surfaceScale)
open scoped Classical

variable {d : Dim} {L q : ℕ} [NeZero L]

/-- Ordered neighboring pairs from A to B, counted without multiplicity. -/
def pairs (d : Dim) {L : ℕ} [NeZero L] (q : ℕ) (A B : Finset (Sites d L)) :=
  (A ×ˢ B).filter fun e => torusMaxDist e.1 e.2 ≤ q

/-- Each edge has its first endpoint inside A and its second outside A. -/
def crossingPairs (d : Dim) {L : ℕ} [NeZero L] (q : ℕ) (A : Finset (Sites d L)) :=
  pairs d q A (corners d L q \ A)

private lemma translated_exits (hL : q ∣ L) {A : Finset (Sites d L)}
    (hA : A ⊆ corners d L q) (k : ℕ) (v : Fin d.toNat → ℤ)
    (hv : ∀ i, 0 ≤ v i ∧ v i ≤ (k : ℤ)) :
    (A.filter fun x => stepBy q x v ∉ A).card ≤ k * (crossingPairs d q A).card := by
  induction k generalizing v with
  | zero =>
    have he : v = 0 := by
      funext i
      have := hv i
      simp only [Pi.zero_apply]
      omega
    have hz (x : Sites d L) : stepBy q x v = x := by
      funext i
      simp [he,stepBy]
    have hempty : (A.filter fun x => stepBy q x v ∉ A) = ∅ := by
      refine Finset.eq_empty_of_forall_notMem fun x hx => ?_
      obtain ⟨ha,hno⟩ := Finset.mem_filter.mp hx
      exact hno (by rwa [hz])
    rw [hempty,Finset.card_empty]
    exact Nat.zero_le _
  | succ k ih =>
    let w : Fin d.toNat → ℤ := fun i => min (v i) (k : ℤ)
    have hw (i) : 0 ≤ w i ∧ w i ≤ (k : ℤ) := by
      have := hv i
      unfold w
      omega
    have hstep (x : Sites d L) : torusMaxDist (stepBy q x w) (stepBy q x v) ≤ q := by
      have hΔ (i) : -((1:ℕ):ℤ) ≤ (v - w) i ∧ (v - w) i ≤ (1:ℕ) := by
        have := hv i
        simp only [Pi.sub_apply,w]
        omega
      have ht := step_distance (q := q) (r := 1) (stepBy q x w) hΔ
      rw [near,← stepBy_add,add_sub_cancel,one_mul,Whitney.torusMaxDist_comm] at ht
      exact ht
    let last := A.filter fun x => stepBy q x w ∈ A ∧ stepBy q x v ∉ A
    have hlast : last.card ≤ (crossingPairs d q A).card := by
      refine Finset.card_le_card_of_injOn
        (fun x => (stepBy q x w, stepBy q x v)) ?_ ?_
      · intro x hx
        obtain ⟨hx,hwx,hvx⟩ := Finset.mem_filter.mp hx
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨hwx,Finset.mem_sdiff.mpr ⟨step_corner hL (hA hx) v,hvx⟩⟩,hstep x⟩
      · intro x _ y _ he
        funext i
        have hi := congrArg (fun p : Sites d L × Sites d L => p.1 i) he
        change x i + (q : ZMod L) * (w i : ZMod L) = y i + (q : ZMod L) * (w i : ZMod L) at hi
        exact add_right_cancel hi
    have hsub : (A.filter fun x => stepBy q x v ∉ A) ⊆
        (A.filter fun x => stepBy q x w ∉ A) ∪ last := by
      intro x hx
      obtain ⟨hx,hv'⟩ := Finset.mem_filter.mp hx
      by_cases hxw : stepBy q x w ∈ A
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx,hxw,hv'⟩)
      exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx,hxw⟩)
    rw [Nat.succ_mul]
    exact (Finset.card_le_card hsub).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add (ih w hw) hlast))

/-- For each origin in A at least half of the displacements leave A.
Summing instead by displacement gives the boundary estimate. -/
theorem box_exits (hq : 0 < q) (hL : q ∣ L) {A : Finset (Sites d L)}
    (hA : A ⊆ corners d L q) {k : ℕ} (hfit : (k+1)*q ≤ L)
    (hsize : 2*A.card ≤ (k+1)^d.toNat) :
    A.card ≤ 2 * (k * (crossingPairs d q A).card) := by
  let Q := HubbardCoexistence.Phys.latBox (0 : Fin d.toNat → ℤ) (fun _ => k+1)
  have hQ : Q.card = (k+1)^d.toNat := card_latBox_zero d (k+1)
  have hpos : 0 < Q.card := by rw [hQ]; positivity
  have hout (x : Sites d L) :
      Q.card ≤ 2 * ∑ v ∈ Q, if stepBy q x v ∉ A then (1:ℕ) else 0 := by
    have hin : (Q.filter fun v => stepBy q x v ∈ A).card ≤ A.card := by
      refine Finset.card_le_card_of_injOn (stepBy q x) (fun v hv =>
        (Finset.mem_filter.mp hv).2) ?_
      intro v hv w hw he
      exact stepBy_injOn_latBox hq hfit x (Finset.mem_filter.mp hv).1
        (Finset.mem_filter.mp hw).1 he
    have hsplit := Finset.card_filter_add_card_filter_not (s := Q) (fun v => stepBy q x v ∈ A)
    rw [← Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_one]
    omega
  have hexit (v) (hv : v ∈ Q) :
      (∑ x ∈ A, if stepBy q x v ∉ A then (1:ℕ) else 0) ≤ k * (crossingPairs d q A).card := by
    rw [← Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_one]
    apply translated_exits hL hA
    intro i
    have := mem_latBox_zero.mp hv i
    omega
  refine Nat.le_of_mul_le_mul_left ?_ hpos
  calc
    Q.card * A.card = ∑ _x ∈ A, Q.card := by rw [Finset.sum_const,smul_eq_mul,mul_comm]
    _ ≤ ∑ x ∈ A, 2 * ∑ v ∈ Q, if stepBy q x v ∉ A then (1:ℕ) else 0 :=
      Finset.sum_le_sum fun x _ => hout x
    _ = 2 * ∑ v ∈ Q, ∑ x ∈ A, if stepBy q x v ∉ A then (1:ℕ) else 0 := by
      rw [← Finset.mul_sum,Finset.sum_comm]
    _ ≤ 2 * ∑ _v ∈ Q, k * (crossingPairs d q A).card :=
      Nat.mul_le_mul_left _ (Finset.sum_le_sum hexit)
    _ = Q.card * (2 * (k * (crossingPairs d q A).card)) := by
      rw [Finset.sum_const,smul_eq_mul,mul_left_comm]

private lemma exponent_pos (d : Dim) : 0 < power d := by
  cases d <;> norm_num [power,Dim.toReal]

/-- A finite torus isoperimetric inequality for the actual crossing
pairs of the base grid. It includes the empty set and arbitrarily small tori. -/
theorem grid_isoperimetric (hq : 0 < q) (hL : q ∣ L) {A : Finset (Sites d L)}
    (hA : A ⊆ corners d L q) (hhalf : 2*A.card ≤ (corners d L q).card) :
    surfaceScale d A.card ≤ 4 * ((crossingPairs d q A).card : ℝ) := by
  by_cases hzero : A.card = 0
  · rw [surfaceScale,hzero,Nat.cast_zero,Real.zero_rpow (exponent_pos d).ne']
    positivity
  have hn : 0 < (A.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hzero)
  have hd : 0 < d.toReal := by cases d <;> norm_num [Dim.toReal]
  have hd' : d.toNat ≠ 0 := by cases d <;> norm_num [Dim.toNat]
  have hdcast : (d.toNat:ℝ) = d.toReal := by cases d <;> norm_num [Dim.toNat,Dim.toReal]
  let r := (2 * (A.card : ℝ)) ^ (1 / d.toReal)
  have hr : 0 < r := Real.rpow_pos_of_pos (by positivity) _
  have hrpow : r ^ d.toNat = 2 * (A.card : ℝ) := by
    unfold r
    rw [← Real.rpow_mul_natCast (by positivity : 0 < 2 * (A.card : ℝ)).le,
      hdcast,one_div,inv_mul_cancel₀ hd.ne',Real.rpow_one]
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ceil_pos.mpr hr).ne'
  have hfit : (k+1)*q ≤ L := by
    refine (Nat.le_div_iff_mul_le hq).mp ?_
    change k.succ ≤ L/q
    rw [← hk]
    refine Nat.ceil_le.mpr (le_of_pow_le_pow_left₀ hd' (by positivity) ?_)
    rw [hrpow]
    rw [card_corners d hL] at hhalf
    exact_mod_cast hhalf
  have hsize : 2*A.card ≤ (k+1)^d.toNat := by
    have h := pow_le_pow_left₀ hr.le (Nat.le_ceil r) d.toNat
    rw [hrpow,hk] at h
    exact_mod_cast h
  have hkr : (k:ℝ) ≤ r := by
    have h := Nat.ceil_lt_add_one hr.le
    rw [hk,Nat.cast_succ] at h
    linarith only [h]
  have hbound : (A.card : ℝ) ≤ 2 * ((k:ℝ) * ((crossingPairs d q A).card : ℝ)) := by
    exact_mod_cast box_exits hq hL hA hfit hsize
  refine (Real.rpow_le_rpow hn.le (show (A.card:ℝ) ≤ 2 * A.card by linarith only [hn])
    (exponent_pos d).le).trans ?_
  apply (mul_le_mul_iff_right₀ hr).mp
  calc
    r * (2 * (A.card : ℝ)) ^ power d = 2 * (A.card : ℝ) := by
      unfold r power
      rw [← Real.rpow_add (by positivity : 0 < 2 * (A.card : ℝ)),add_sub_cancel,Real.rpow_one]
    _ ≤ 2 * (2 * ((k:ℝ) * ((crossingPairs d q A).card : ℝ))) :=
      mul_le_mul_of_nonneg_left hbound (by norm_num)
    _ = (k:ℝ) * (4 * ((crossingPairs d q A).card : ℝ)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hkr (by positivity)

private lemma pairs_sum (q : ℕ) (A B : Finset (Sites d L)) :
    ((pairs d q A B).card : ℝ) =
      ∑ x ∈ A, ∑ y ∈ B, Match.ind (torusMaxDist x y ≤ q) := by
  rw [pairs,← Finset.sum_boole,Finset.sum_product]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  by_cases h : torusMaxDist x y ≤ q <;> simp [Match.ind,h]

private lemma pairs_bound (hq : 0 < q) (hL : q ∣ L) {A B : Finset (Sites d L)}
    (hA : A ⊆ corners d L q) (hB : B ⊆ corners d L q) :
    ((pairs d q A B).card : ℝ) ≤ (3:ℝ)^d.toNat * B.card := by
  rw [pairs,← Finset.sum_boole,Finset.sum_product,Finset.sum_comm]
  calc
    _ ≤ ∑ _y ∈ B, (3:ℝ)^d.toNat := by
      refine Finset.sum_le_sum fun y hy => ?_
      rw [Finset.sum_boole]
      have hsub : (A.filter fun x => torusMaxDist x y ≤ q) ⊆ neighborhood d q 1 y := by
        intro x hx
        obtain ⟨hx,hd⟩ := Finset.mem_filter.mp hx
        obtain ⟨v,hv,rfl⟩ := near_offset (r := 1) hq hL (hA hx) (hB hy)
          (by simpa [near] using hd)
        exact Finset.mem_image.mpr ⟨v,Fintype.mem_piFinset.mpr fun i =>
          Finset.mem_Icc.mpr (hv i),rfl⟩
      exact_mod_cast (Finset.card_le_card hsub).trans (neighborhood_card y)
    _ = _ := by rw [Finset.sum_const,nsmul_eq_mul,mul_comm]

variable (G : Layout d L) {U S : ℝ} {h : ℕ}

/-- The few endpoint pays the pair directly. A mixed endpoint pays
at least one, and is incident to at most three to the power d pairs.
No amplitude or particle-sector restriction is needed here. -/
theorem crossing_payment (hu : 0 < U) (s : G.Record) (X : Occupation d L) :
    ((crossingPairs d G.q (F G s)).card : ℝ) ≤ 3^d.toNat * P G U s X := by
  let A := F G s
  let B := G.centers 0 ∩ few G s
  let M := G.centers 0 ∩ mixed G s
  have ha : A ⊆ G.centers 0 := Finset.sdiff_subset
  have hsub : crossingPairs d G.q A ⊆ pairs d G.q A M ∪ pairs d G.q A B := by
    rintro ⟨x,y⟩ he
    obtain ⟨hxy,hd⟩ := Finset.mem_filter.mp he
    obtain ⟨hx,hy⟩ := Finset.mem_product.mp hxy
    obtain ⟨hc,hn⟩ := Finset.mem_sdiff.mp hy
    rw [← base_corners G] at hc
    rcases (in_some_class G s hc).resolve_left hn with hm | hf
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨hx,Finset.mem_inter.mpr ⟨hc,hm⟩⟩,hd⟩)
    exact Finset.mem_union_right _ (Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨hx,Finset.mem_inter.mpr ⟨hc,Finset.mem_union.mpr hf⟩⟩,hd⟩)
  have hcount : ((crossingPairs d G.q A).card : ℝ) ≤
      ((pairs d G.q A M).card : ℝ) + ((pairs d G.q A B).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hs := unit_volume_pos G hu 0
  have hr := Sec1.rhoStarConst_pos d
  have hmix : (M.card:ℝ) ≤ ∑ y ∈ M, (1 + u G U X 0 y) := by
    simpa using (Finset.sum_le_sum (s := M) fun y _ =>
      (show (1:ℝ) ≤ 1 + u G U X 0 y from le_add_of_nonneg_right
        (div_nonneg (n_nonnegative G X 0 y) (by positivity))))
  have hA : A ⊆ corners d L G.q := by rw [← base_corners G]; exact ha
  have hM : M ⊆ corners d L G.q := by rw [← base_corners G]; exact Finset.inter_subset_left
  have hm := (pairs_bound G.grid.positive G.grid.divides hA hM).trans
    (mul_le_mul_of_nonneg_left hmix (by positivity))
  have hf : ((pairs d G.q A B).card : ℝ) ≤
      (3:ℝ)^d.toNat * ((pairs d G.q A B).card : ℝ) :=
    le_mul_of_one_le_left (Nat.cast_nonneg _) (one_le_pow₀ (by norm_num))
  refine (hcount.trans (add_le_add hm hf)).trans ?_
  rw [← mul_add,pairs_sum,P,pay,Finset.inter_eq_right.mpr ha]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)

/-- The full volume in units of the polaron radius. -/
def fullVolume (U : ℝ) (s : G.Record) : ℝ :=
  G.scale U 0 ^ d.toNat * ((F G s).card : ℝ)

theorem grid_volume (U : ℝ) :
    ExactHubbard.volume d U L = G.scale U 0 ^ d.toNat * ((G.centers 0).card:ℝ) := by
  have hd := level_dvd G (Nat.zero_le G.k)
  rw [ExactHubbard.volume,Layout.scale,Layout.centers,card_corners d hd,
    div_pow,div_mul_eq_mul_div,Nat.cast_pow,← mul_pow,mul_comm (G.sideAt 0:ℝ),
    ← Nat.cast_mul,Nat.div_mul_cancel hd,torusSites,Nat.cast_pow]

/-- The edge lower bound with the paper's physical half-volume condition. -/
theorem full_edges (hu : 0 < U) (s : G.Record)
    (hhalf : fullVolume G U s ≤ ExactHubbard.volume d U L / 2) :
    surfaceScale d (F G s).card ≤ 4 * ((crossingPairs d G.q (F G s)).card:ℝ) := by
  apply grid_isoperimetric G.grid.positive G.grid.divides
  · rw [← base_corners G]
    exact Finset.sdiff_subset
  rw [← base_corners G]
  have hp := pow_pos (unit_volume_pos G hu 0) d.toNat
  rw [fullVolume,grid_volume G] at hhalf
  have hcard : 2 * ((F G s).card:ℝ) ≤ ((G.centers 0).card:ℝ) := by
    apply (mul_le_mul_iff_right₀ hp).mp
    linarith only [hhalf]
  exact_mod_cast hcard

/-- Uniform over all base sides at most 2S in scaled units. -/
def surfaceConstant (d : Dim) (S : ℝ) : ℝ :=
  ((48 * rhoStarConst d * (2*S)^d.toNat) ^ power d * (4 * 3^d.toNat))⁻¹

theorem surfaceConstant_pos (d : Dim) (hS : 0 < S) : 0 < surfaceConstant d S := by
  have hr := Sec1.rhoStarConst_pos d
  unfold surfaceConstant
  positivity

/-- Proposition 3.3, Step 1, large full-volume case. In particular this
holds on every supported leaf in the h-hole sector. The threshold
accounts for the factor eight in FromZero.split_total. Only the upper
bound on the base side is used. -/
theorem pay_surface (hu : 0 < U) (hside : G.scale U 0 ≤ 2*S)
    (s : G.Record) (X : Occupation d L)
    (hlo : (h:ℝ) / (48 * rhoStarConst d) ≤ fullVolume G U s)
    (hhalf : fullVolume G U s ≤ ExactHubbard.volume d U L / 2) :
    surfaceConstant d S * surfaceScale d h ≤ P G U s X := by
  have hs := unit_volume_pos G hu 0
  have hS := hs.trans_le hside
  have hr := Sec1.rhoStarConst_pos d
  let K := 48 * rhoStarConst d * (2*S)^d.toNat
  have hK : 0 < K := by unfold K; positivity
  have hh : (h:ℝ) ≤ K * ((F G s).card:ℝ) := by
    refine ((div_le_iff₀ (by positivity : 0 < 48 * rhoStarConst d)).mp hlo).trans ?_
    rw [fullVolume,mul_comm _ (48 * rhoStarConst d)]
    unfold K
    rw [mul_assoc (48 * rhoStarConst d)]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs.le hside _) (by positivity)) (by positivity)
  have hc : surfaceScale d (F G s).card ≤ 4 * (3:ℝ)^d.toNat * P G U s X := by
    rw [mul_assoc]
    exact (full_edges G hu s hhalf).trans
      (mul_le_mul_of_nonneg_left (crossing_payment G hu s X) (by norm_num))
  change (K ^ power d * (4 * 3^d.toNat))⁻¹ * surfaceScale d h ≤ _
  rw [inv_mul_le_iff₀ (by positivity : 0 < K ^ power d * (4 * 3^d.toNat)),mul_assoc]
  refine (Real.rpow_le_rpow (Nat.cast_nonneg h) hh (exponent_pos d).le).trans ?_
  rw [Real.mul_rpow hK.le (Nat.cast_nonneg _)]
  exact mul_le_mul_of_nonneg_left hc (by positivity)

#print axioms box_exits
#print axioms grid_isoperimetric
#print axioms crossing_payment
#print axioms grid_volume
#print axioms full_edges
#print axioms surfaceConstant_pos
#print axioms pay_surface

end OneDrop.PaySurface
