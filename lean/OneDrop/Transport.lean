-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.MarkCharge

/-!
# Theorem 5.6, Step 2. Transport of the real marks

All lengths here are lattice lengths. The physical coefficient per site is
`MarkCharge.density d U`. The inputs apply to a single configuration in a
leaf. No matching law or choice of ball is used. The two one-sided losses
are charged separately, including blocks outside the cell whose weights
extend inside it. At a nonintegral grid corner one must also compare the
sampled sites with the half-open unit boxes representing the full region.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OneDrop.Transport
open HubbardCoexistence HubbardFerro FixedU MeasureTheory
open HubbardSurface (torusMaxDist)
open HubbardRegion (Space Torus periodic)
open WeakExchange (cube)
open MarkCharge (density valid target corner)
open scoped Classical ENNReal

variable {d : Dim} {L : ℕ} [NeZero L] {ι : Type*}
  {I : Finset ι} {B : ι → SetOfSites d L} {w : ι → V d L → ℝ}
  {F : SetOfSites d L} {p : V d L → ℝ} {a : ℝ} {m s q r : ℕ}

/-- Only selected full blocks enter. Their weights are the squared cutoffs.
The count argument works even for a cover with overlaps, so disjointness of
the given partition need not be supplied. The support thickness is measured
from the block, and `m` bounds its diameter. -/
structure Blocks (I : Finset ι) (B : ι → SetOfSites d L) (w : ι → V d L → ℝ)
    (F : SetOfSites d L) (p : V d L → ℝ) (a : ℝ) (m s : ℕ) : Prop where
  cover : F = I.biUnion B
  diameter : ∀ i ∈ I, ∀ x ∈ B i, ∀ y ∈ B i, torusMaxDist x y ≤ m
  support : ∀ i ∈ I, ∀ y, w i y ≠ 0 → ∃ x ∈ B i, torusMaxDist y x ≤ s
  nonneg : ∀ i ∈ I, ∀ y, 0 ≤ w i y
  partition : ∀ y, ∑ i ∈ I, w i y ≤ 1
  marks : ∀ y, 0 ≤ p y
  rate : 0 ≤ a
  lower : ∀ i ∈ I, a * (B i).card ≤ ∑ y, w i y * p y

/-- Sites on the specified side within reach of the opposite side. -/
def rim (r : ℕ) (S : SetOfSites d L) : SetOfSites d L :=
  S.filter fun x => ∃ y, y ∉ S ∧ torusMaxDist y x ≤ r

omit [NeZero L] in
private lemma coord_le (x y : V d L) (j : Fin d.toNat) :
    min (x j - y j).val (L - (x j - y j).val) ≤ torusMaxDist x y :=
  Finset.le_sup (f := fun i => min (x i - y i).val (L - (x i - y i).val))
    (Finset.mem_univ j)

private lemma dist_comm (x y : V d L) : torusMaxDist x y = torusMaxDist y x := by
  unfold torusMaxDist
  refine Finset.sup_congr rfl fun j _ => ?_
  rw [show y j - x j = -(x j - y j) by abel]
  by_cases he : x j - y j = 0
  · simp [he]
  · let _ : NeZero (x j - y j) := ⟨he⟩
    rw [ZMod.val_neg_of_ne_zero]
    have := ZMod.val_lt (x j - y j)
    omega

private lemma dist_triangle (x y z : V d L) :
    torusMaxDist x z ≤ torusMaxDist x y + torusMaxDist y z := by
  unfold torusMaxDist at *
  refine Finset.sup_le fun j _ =>
    le_trans ?_ (Nat.add_le_add (coord_le (d := d) x y j) (coord_le (d := d) y z j))
  have hx := ZMod.val_lt (x j - y j)
  have hy := ZMod.val_lt (y j - z j)
  rw [show x j - z j = x j - y j + (y j - z j) by abel, ZMod.val_add]
  by_cases h : (x j - y j).val + (y j - z j).val < L
  · rw [Nat.mod_eq_of_lt h]
    omega
  · rw [Nat.mod_eq_sub_mod (le_of_not_gt h), Nat.mod_eq_of_lt (by omega)]
    omega

/-- Translate the weighted data by a single torus displacement, retaining
the original reference blocks. The support buffer grows by at most the
length of the displacement. Neither the labels nor the total mass change. -/
theorem Blocks.translate (H : Blocks I B w F p a m s) (t : V d L) :
    Blocks I B (fun i y => w i (y - t)) F (fun y => p (y - t)) a m
      (s + torusMaxDist t 0) ∧ (∑ y, p (y - t)) = ∑ y, p y := by
  refine ⟨⟨H.cover, H.diameter, ?_, fun i hi y => H.nonneg i hi (y - t),
    fun y => H.partition (y - t), fun y => H.marks (y - t), H.rate, ?_⟩,
    (Equiv.subRight t).sum_comp p⟩
  · intro i hi y hy
    obtain ⟨x, hx, hxy⟩ := H.support i hi (y - t) hy
    have he : torusMaxDist y (y - t) = torusMaxDist t 0 := by
      simp only [torusMaxDist, Pi.sub_apply, Pi.zero_apply, sub_sub_cancel, sub_zero]
    refine ⟨x, hx, (dist_triangle (d := d) y (y - t) x).trans ?_⟩
    rw [he, add_comm s]
    exact Nat.add_le_add_left hxy _
  · intro i hi
    exact (H.lower i hi).trans_eq ((Equiv.subRight t).sum_comp (fun y => w i y * p y)).symm

/-- A witness site outside the buffer protects the entire weighted block.
Count every such block once, even when several witnesses lie in it. -/
theorem Blocks.protected_marks (H : Blocks I B w F p a m s)
    (S K : SetOfSites d L) (hK : K ⊆ F)
    (guard : ∀ x ∈ K, ∀ y, torusMaxDist y x ≤ m + s → y ∈ S) :
    a * K.card ≤ ∑ y ∈ S, p y := by
  let J := I.filter fun i => ∃ x ∈ K, x ∈ B i
  have sub : J ⊆ I := Finset.filter_subset _ _
  have hc : K ⊆ J.biUnion B := by
    intro x hx
    have hx' := hK hx
    rw [H.cover] at hx'
    obtain ⟨i, hi, hb⟩ := Finset.mem_biUnion.mp hx'
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_filter.mpr ⟨hi, x, hx, hb⟩, hb⟩
  have hz (i) (hi : i ∈ J) (y) (hy : y ∉ S) : w i y = 0 := by
    by_contra h
    obtain ⟨x, hx, hx'⟩ := (Finset.mem_filter.mp hi).2
    obtain ⟨z, hz, hdist⟩ := H.support i (sub hi) y h
    apply hy
    apply guard x hx y
    exact (dist_triangle (d := d) y z x).trans
      ((Nat.add_le_add hdist (H.diameter i (sub hi) z hz x hx')).trans_eq (add_comm _ _))
  have hcard : (K.card : ℝ) ≤ ∑ i ∈ J, ((B i).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hc).trans Finset.card_biUnion_le
  calc
    a * K.card ≤ a * ∑ i ∈ J, ((B i).card : ℝ) :=
      mul_le_mul_of_nonneg_left hcard H.rate
    _ ≤ ∑ i ∈ J, ∑ y, w i y * p y := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i hi => H.lower i (sub hi)
    _ = ∑ i ∈ J, ∑ y ∈ S, w i y * p y := by
      refine Finset.sum_congr rfl fun i hi => (Finset.sum_subset (Finset.subset_univ S) ?_).symm
      intro y _ hy
      rw [hz i hi y hy, zero_mul]
    _ ≤ ∑ y ∈ S, p y := by
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun y _ => ?_
      rw [← Finset.sum_mul]
      have hJ : ∑ i ∈ J, w i y ≤ 1 :=
        (Finset.sum_le_sum_of_subset_of_nonneg sub
          (fun i hi _ => H.nonneg i hi y)).trans (H.partition y)
      exact mul_le_of_le_one_left (H.marks y) hJ

theorem Blocks.lower_rim (H : Blocks I B w F p a m s) (S : SetOfSites d L) :
    a * (F ∩ S).card - a * (F ∩ rim (m + s) S).card ≤ ∑ y ∈ S, p y := by
  let K := (F ∩ S) \ rim (m + s) S
  have h := H.protected_marks S K (fun _ hx => (Finset.mem_inter.mp
    (Finset.mem_sdiff.mp hx).1).1) (by
      intro x hx y hdist
      obtain ⟨hxS, hxr⟩ := Finset.mem_sdiff.mp hx
      by_contra hy
      exact hxr (Finset.mem_filter.mpr ⟨(Finset.mem_inter.mp hxS).2, y, hy, hdist⟩))
  have he : (F ∩ S) ∩ rim (m + s) S = F ∩ rim (m + s) S := by
    ext x
    simp only [Finset.mem_inter, rim, Finset.mem_filter]
    tauto
  have hcount : (K.card : ℝ) + (F ∩ rim (m + s) S).card = (F ∩ S).card := by
    have hc := Finset.card_sdiff_add_card_inter (F ∩ S) (rim (m + s) S)
    rw [he] at hc
    exact_mod_cast hc
  rw [← hcount, mul_add, add_sub_cancel_right]
  exact h

/-- Sharp finite form of Step 2. Only the full sites in the respective
one-sided buffers are discarded. The upper bound uses the exact total. -/
theorem Blocks.two_sided (H : Blocks I B w F p a m s) {h : ℝ} (ht : ∑ x, p x = h)
    (S : SetOfSites d L) :
    a * (F ∩ S).card - a * (F ∩ rim (m + s) S).card ≤ ∑ x ∈ S, p x ∧
    a * (F \ S).card - a * (F ∩ rim (m + s) Sᶜ).card ≤ ∑ x ∈ Sᶜ, p x ∧
    (∑ x ∈ S, p x) ≤ h - a * (F \ S).card + a * (F ∩ rim (m + s) Sᶜ).card := by
  have ho := H.lower_rim Sᶜ
  rw [show F ∩ Sᶜ = F \ S by ext; simp] at ho
  refine ⟨H.lower_rim S, ho, ?_⟩
  linarith only [ho, (Finset.sum_add_sum_compl S p).trans ht]

/-! ### Periodic surface buffers -/

/-- Apply the diameter hypothesis to translated lattice cubes, with no
alignment assumption on their corners. -/
theorem cube_diameter {x y z : V d L} (hx : x ∈ cube q z) (hy : y ∈ cube q z) :
    torusMaxDist x y ≤ q - 1 := by
  refine Finset.sup_le fun j _ => ?_
  have hx' := (Finset.mem_filter.mp hx).2 j
  have hy' := (Finset.mem_filter.mp hy).2 j
  rw [show x j - y j = (x j - z j) - (y j - z j) by abel]
  rcases le_total (y j - z j).val (x j - z j).val with h|h
  · rw [ZMod.val_sub h]
    omega
  · rw [show (x j - z j) - (y j - z j) = -((y j - z j) - (x j - z j)) by abel,
      ZMod.neg_val]
    split
    · simp
    · rw [ZMod.val_sub h]
      have := ZMod.val_lt (y j - z j)
      omega

private lemma cube_count (z : V d L) (q : ℕ) :
    (cube q z).card = (min q L) ^ d.toNat := by
  let T := Fin d.toNat → Fin (min q L)
  have hc : (Finset.univ : Finset T).card = (min q L) ^ d.toNat := by
    simp [T]
  rw [← hc]
  refine Finset.card_bij (fun x hx j =>
    (⟨(x j - z j).val, lt_min ((Finset.mem_filter.mp hx).2 j) (ZMod.val_lt _)⟩ :
      Fin (min q L))) (fun _ _ => Finset.mem_univ _) ?_ ?_
  · intro x hx y hy h
    funext j
    exact sub_left_inj.mp (ZMod.val_injective L (congrArg Fin.val (congrFun h j)))
  · intro f _
    have hf (j) := lt_min_iff.mp (f j).isLt
    refine ⟨fun j => z j + ((f j).val : ZMod L), Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, fun j => ?_⟩, ?_⟩
    · rw [add_sub_cancel_left, ZMod.val_natCast_of_lt (hf j).2]
      exact (hf j).1
    · funext j
      apply Fin.ext
      simp only [add_sub_cancel_left, ZMod.val_natCast_of_lt (hf j).2]

private lemma shifted_val (u : ZMod L) (hr : min u.val (L - u.val) ≤ r) :
    (u + (r : ZMod L)).val ≤ 2 * r := by
  have he : (u + (r : ZMod L)).val = (u.val + r) % L := by
    rw [← ZMod.val_natCast, Nat.cast_add, ZMod.natCast_zmod_val]
  rw [he]
  have hu := ZMod.val_lt u
  by_cases h : u.val ≤ r
  · exact (Nat.mod_le _ _).trans (by omega)
  · rw [Nat.mod_eq_sub_mod (show L ≤ u.val + r by omega)]
    exact (Nat.mod_le _ _).trans (by omega)

/-- Expansion across a seam works even if the larger cube wraps all
the way round the torus. -/
theorem mem_expanded {x y z : V d L} (hx : x ∈ cube q z)
    (hxy : torusMaxDist y x ≤ r) :
    y ∈ cube (q + 2 * r) (fun j => z j - (r : ZMod L)) := by
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j => ?_⟩
  have h := shifted_val (y j - x j) ((coord_le (d := d) y x j).trans hxy)
  rw [show y j - (z j - (r : ZMod L)) = x j - z j + (y j - x j + r) by abel,
    ZMod.val_add]
  exact lt_of_le_of_lt (Nat.mod_le _ _)
    (add_lt_add_of_lt_of_le ((Finset.mem_filter.mp hx).2 j) h)

/-- The inside and outside losses are bounded by the *respective*
volume increments. No factor for the number of blocks is needed. -/
theorem rim_card (z : V d L) (hq : q ≤ L) (r : ℕ) :
    (rim r (cube q z)).card + (q - 2 * r) ^ d.toNat ≤ q ^ d.toNat ∧
    (rim r (cube q z)ᶜ).card + q ^ d.toNat ≤ (min (q + 2 * r) L) ^ d.toNat := by
  let C := cube q z
  let K := cube (q - 2 * r) (fun j => z j + (r : ZMod L))
  let E := cube (q + 2 * r) (fun j => z j - (r : ZMod L))
  have hC : C.card = q ^ d.toNat := (cube_count (d := d) z q).trans
    (by rw [min_eq_left hq])
  have hK : K.card = (q - 2 * r) ^ d.toNat := (cube_count (d := d) _ _).trans
    (by rw [min_eq_left (show q - 2 * r ≤ L by omega)])
  have hE : E.card = (min (q + 2 * r) L) ^ d.toNat := cube_count (d := d) _ _
  have self (x : V d L) : torusMaxDist x x ≤ r := by simp [torusMaxDist]
  have inside (x) (hx : x ∈ K) (y) (hy : torusMaxDist y x ≤ r) : y ∈ C := by
    have h := mem_expanded (d := d) hx hy
    have hpos : 0 < q - 2 * r := by
      have hj : Nonempty (Fin d.toNat) := Fin.pos_iff_nonempty.mp (by cases d <;> decide)
      exact Nat.zero_lt_of_lt ((Finset.mem_filter.mp hx).2 (Classical.choice hj))
    simpa only [add_sub_cancel_right, Nat.sub_add_cancel (show 2 * r ≤ q by omega)] using h
  constructor
  · have hd : Disjoint (rim r C) K := by
      refine Finset.disjoint_left.mpr fun x hx hk => ?_
      obtain ⟨y, hy, hxy⟩ := (Finset.mem_filter.mp hx).2
      exact hy (inside x hk y hxy)
    have hs : rim r C ∪ K ⊆ C :=
      Finset.union_subset (Finset.filter_subset _ _) (fun x hx => inside x hx x (self x))
    have hc := Finset.card_le_card hs
    rw [Finset.card_union_of_disjoint hd, hK, hC] at hc
    exact hc
  · have hd : Disjoint (rim r Cᶜ) C := Finset.disjoint_left.mpr fun _ hx =>
      Finset.mem_compl.mp (Finset.mem_filter.mp hx).1
    have hs : rim r Cᶜ ∪ C ⊆ E := by
      refine Finset.union_subset ?_ (fun x hx => mem_expanded (d := d) hx (self x))
      intro x hx
      obtain ⟨y, hy, hxy⟩ := (Finset.mem_filter.mp hx).2
      have hyC : y ∈ C := by simpa using hy
      rw [dist_comm (d := d)] at hxy
      exact mem_expanded (d := d) hyC hxy
    have hc := Finset.card_le_card hs
    rw [Finset.card_union_of_disjoint hd, hC, hE] at hc
    exact hc

/-- A common surface cost in site units for either side of the cut. -/
def surface (d : Dim) (q r : ℕ) : ℝ :=
  d.toNat * (2 * (r : ℝ)) * ((q : ℝ) + 2 * r) ^ (d.toNat - 1)

private lemma power_gap (d : Dim) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    y ^ d.toNat - x ^ d.toNat ≤ d.toNat * (y - x) * y ^ (d.toNat - 1) := by
  cases d with
  | d2 =>
    change y ^ 2 - x ^ 2 ≤ (2 : ℝ) * (y - x) * y ^ 1
    linarith only [sq_nonneg (y - x)]
  | d3 =>
    change y ^ 3 - x ^ 3 ≤ (3 : ℝ) * (y - x) * y ^ 2
    linarith only [mul_nonneg (sq_nonneg (y - x)) (show 0 ≤ 2 * y + x by linarith)]

theorem rim_surface (z : V d L) (hq : q ≤ L) (r : ℕ) :
    ((rim r (cube q z)).card : ℝ) ≤ surface d q r ∧
    ((rim r (cube q z)ᶜ).card : ℝ) ≤ surface d q r := by
  obtain ⟨hi, ho⟩ := rim_card (d := d) z hq r
  have hci : ((rim r (cube q z)).card : ℝ) + ((q - 2 * r : ℕ) : ℝ) ^ d.toNat ≤
      (q : ℝ) ^ d.toNat := by exact_mod_cast hi
  have hco : ((rim r (cube q z)ᶜ).card : ℝ) + (q : ℝ) ^ d.toNat ≤
      ((q : ℝ) + 2 * r) ^ d.toNat := by
    exact_mod_cast ho.trans (Nat.pow_le_pow_left (min_le_left _ _) _)
  have hq' : (q : ℝ) ≤ (q : ℝ) + 2 * r := le_add_of_nonneg_right (by positivity)
  constructor
  · have hle : ((q - 2 * r : ℕ) : ℝ) ≤ q := Nat.cast_le.mpr (Nat.sub_le _ _)
    have hgap : (q : ℝ) - ((q - 2 * r : ℕ) : ℝ) ≤ 2 * r := by
      rw [sub_le_iff_le_add]
      exact_mod_cast (show q ≤ 2 * r + (q - 2 * r) by omega)
    refine (le_sub_iff_add_le.mpr hci).trans ((power_gap d (Nat.cast_nonneg _) hle).trans ?_)
    exact mul_le_mul (mul_le_mul_of_nonneg_left hgap (Nat.cast_nonneg _))
      (pow_le_pow_left₀ (Nat.cast_nonneg _) hq' _) (by positivity) (by positivity)
  · refine (le_sub_iff_add_le.mpr hco).trans ?_
    simpa only [surface, add_sub_cancel_left] using power_gap d (Nat.cast_nonneg _) hq'

/-- The two lower bounds of Theorem 5.6, Step 2, and the resulting upper bound.
They hold at every translated corner simultaneously. -/
theorem Blocks.cell_bounds (H : Blocks I B w F p a m s) {h : ℝ} (ht : ∑ x, p x = h)
    (hq : q ≤ L) (z : Space d) :
    let S := sitesIn (d := d) (L := L) (cell L z q)
    let e := a * surface d q (m + s)
    a * (F ∩ S).card - e ≤ ∑ x ∈ S, p x ∧
    a * (F \ S).card - e ≤ ∑ x ∈ Sᶜ, p x ∧
    (∑ x ∈ S, p x) ≤ h - a * (F \ S).card + e := by
  let S := sitesIn (d := d) (L := L) (cell L z q)
  have hr : ((rim (m + s) S).card : ℝ) ≤ surface d q (m + s) ∧
      ((rim (m + s) Sᶜ).card : ℝ) ≤ surface d q (m + s) := by
    unfold S
    rw [MarkCharge.sites_eq_cube z hq]
    exact rim_surface (d := d) _ hq _
  have cut (T : SetOfSites d L) (hT : (T.card : ℝ) ≤ surface d q (m + s)) :
      a * (F ∩ T).card ≤ a * surface d q (m + s) :=
    mul_le_mul_of_nonneg_left
      ((Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_right)).trans hT) H.rate
  obtain ⟨hi, ho, hu⟩ := H.two_sided ht S
  exact ⟨(sub_le_sub_left (cut _ hr.1) _).trans hi,
    (sub_le_sub_left (cut _ hr.2) _).trans ho, hu.trans (add_le_add le_rfl (cut _ hr.2))⟩

/-! ### Unit boxes and real translations of the grid -/

/-- The standard representative used for a site before projection. -/
def base (x : V d L) : Space d := WithLp.toLp 2 fun j => ((x j).val : ℝ)

/-- Full region in lattice units, using the same half-open convention as
the cut full set. -/
def tiles (F : SetOfSites d L) : Set (Torus d (period L)) :=
  ⋃ x ∈ F, cell L (base (d := d) x) 1

def aligned (z : Space d) : Space d := WithLp.toLp 2 fun j => (⌈z j⌉ : ℝ)

private lemma arc_lift (u a : ℝ) (q : ℕ) :
    (u : AddCircle (period L).val) ∈
        ((↑) : ℝ → AddCircle (period L).val) '' Set.Ico a (a + q) ↔
      ∃ k : ℤ, u + (k : ℝ) * L ∈ Set.Ico a (a + q) := by
  constructor
  · rintro ⟨v, hv, h⟩
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp (QuotientAddGroup.eq.mp h.symm)
    rw [zsmul_eq_mul] at hk
    change (k : ℝ) * L = -u + v at hk
    exact ⟨k, by rwa [hk, add_neg_cancel_left]⟩
  · rintro ⟨k, hk⟩
    refine ⟨_, hk, Eq.symm ?_⟩
    apply QuotientAddGroup.eq.mpr
    apply AddSubgroup.mem_zmultiples_iff.mpr
    refine ⟨k, ?_⟩
    rw [zsmul_eq_mul]
    change (k : ℝ) * L = -u + (u + k * L)
    abel

private lemma ceil_cut (a : ℝ) (n : ℤ) {t : ℝ} (ht : t ∈ Set.Ico (0 : ℝ) 1) :
    (⌈a⌉ : ℝ) ≤ (n : ℝ) + t ↔ a ≤ n := by
  rw [← Int.ceil_le]
  constructor
  · intro h
    have h' : (⌈a⌉ : ℝ) < (n : ℝ) + 1 := by linarith [ht.2]
    have : ⌈a⌉ < n + 1 := by exact_mod_cast h'
    omega
  · intro h
    exact (Int.cast_le.mpr h).trans (le_add_of_nonneg_right ht.1)

private lemma arc_sample (u a : ℝ) (n q : ℕ)
    (hu : u ∈ Set.Ico (n : ℝ) ((n : ℝ) + 1)) :
    (u : AddCircle (period L).val) ∈ ((↑) : ℝ → AddCircle (period L).val) ''
      Set.Ico (⌈a⌉ : ℝ) ((⌈a⌉ : ℝ) + q) ↔
    ((n : ℝ) : AddCircle (period L).val) ∈ ((↑) : ℝ → AddCircle (period L).val) ''
      Set.Ico a (a + q) := by
  rw [arc_lift, arc_lift]
  apply exists_congr
  intro k
  have ht : u - n ∈ Set.Ico (0 : ℝ) 1 := ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have h₁ := ceil_cut a ((n : ℤ) + k * L) ht
  have h₂ := ceil_cut a ((n : ℤ) + k * L - q) ht
  push_cast at h₁ h₂
  rw [Set.mem_Ico, Set.mem_Ico, lt_iff_not_ge, lt_iff_not_ge]
  refine and_congr ?_ (not_congr ?_)
  · rw [show u + k * L = ((n : ℝ) + k * L) + (u - n) by ring]
    exact h₁
  · rw [← le_sub_iff_add_le, ← le_sub_iff_add_le,
      show u + k * L - q = ((n : ℝ) + k * L - q) + (u - n) by ring]
    exact h₂

/-- Every point of a site's unit box makes the same decision for the
ceiling-aligned cell as the site does for the original cell. -/
theorem tile_test {x : V d L} {t : Torus d (period L)}
    (ht : t ∈ cell L (base (d := d) x) 1) (z : Space d) (q : ℕ) :
    t ∈ cell L (aligned z) q ↔ x ∈ sitesIn (d := d) (L := L) (cell L z q) := by
  obtain ⟨u, hu, rfl⟩ := ht
  change _ ∈ MarkCharge.box L (aligned z) q ↔
    x ∈ sitesIn (d := d) (L := L) (MarkCharge.box L z q)
  rw [sitesIn, Finset.mem_filter, MarkCharge.box_pi, MarkCharge.box_pi]
  simp only [Finset.mem_univ, true_and, Set.mem_pi, Set.mem_univ, forall_const]
  apply forall_congr'
  intro j
  have hj : u j ∈ Set.Ico ((x j).val : ℝ) (((x j).val : ℝ) + 1) := by
    have hu' := hu j
    rw [Nat.cast_one] at hu'
    exact hu'
  exact arc_sample (L := L) (u j) (z j) (x j).val q hj

private lemma tile_disjoint (F : SetOfSites d L) :
    (F : Set (V d L)).PairwiseDisjoint (fun x => cell L (base (d := d) x) 1) := by
  intro x _ y _ hxy
  refine Set.disjoint_left.mpr fun t hx hy => hxy ?_
  have ceilVal (n : ℕ) : ⌈(n : ℝ)⌉ = (n : ℤ) := by simp
  have he : aligned (base (d := d) y) = base (d := d) y := by
    ext j
    change (⌈((y j).val : ℝ)⌉ : ℝ) = ((y j).val : ℝ)
    rw [ceilVal, Int.cast_natCast]
  have hm := (tile_test hx (base (d := d) y) 1).mp (by rwa [he])
  have hc : corner L (base (d := d) y) = y := by
    funext j
    change (⌈((y j).val : ℝ)⌉ : ZMod L) = y j
    rw [ceilVal, Int.cast_natCast, ZMod.natCast_zmod_val]
  rw [MarkCharge.sites_eq_cube _ (NeZero.pos L), hc] at hm
  funext j
  apply sub_eq_zero.mp
  apply (ZMod.val_eq_zero _).mp
  have := (Finset.mem_filter.mp hm).2 j
  omega

private lemma meas_cell (z : Space d) (hq : q ≤ L) : MeasurableSet (cell L z q) :=
  MarkCharge.box_measurable z (Nat.cast_le.mpr hq)

theorem measurable_tiles (F : SetOfSites d L) : MeasurableSet (tiles (d := d) F) :=
  MeasurableSet.biUnion (Finset.countable_toSet _) fun _ _ => meas_cell _ (NeZero.pos L)

private theorem finite_volume (d : Dim) (L : ℕ) [NeZero L] :
    IsFiniteMeasure (periodic d (period L)).vol := by
  constructor
  rw [HubbardRegion.volume_periodic]
  finiteness

theorem vol_tiles (F : SetOfSites d L) :
    vol (d := d) (L := L) (tiles (d := d) F) = F.card := by
  let μ := (periodic d (period L)).vol
  let _ : IsFiniteMeasure μ := finite_volume d L
  have hv (x : V d L) : μ.real (cell L (base (d := d) x) 1) = 1 := by
    change vol (d := d) (L := L) (cell L (base (d := d) x) 1) = 1
    rw [MarkCharge.cell_vol _ (one_dvd L)]
    simp
  have h := measureReal_biUnion_finset (μ := μ) (tile_disjoint (d := d) F)
    (fun _ _ => meas_cell _ (NeZero.pos L)) (fun _ _ => measure_ne_top μ _)
  simp only [hv, Finset.sum_const, nsmul_eq_mul, mul_one] at h
  exact h

theorem tiles_inter (F : SetOfSites d L) (z : Space d) (q : ℕ) :
    tiles (d := d) F ∩ cell L (aligned z) q =
      tiles (d := d) (F ∩ sitesIn (d := d) (L := L) (cell L z q)) := by
  ext t
  simp only [tiles, Set.mem_inter_iff, Set.mem_iUnion, Finset.mem_inter]
  constructor
  · rintro ⟨⟨x, hx, ht⟩, hz⟩
    exact ⟨x, ⟨hx, (tile_test ht z q).mp hz⟩, ht⟩
  · rintro ⟨x, ⟨hx, hz⟩, ht⟩
    exact ⟨⟨x, hx, ht⟩, (tile_test ht z q).mpr hz⟩

/-- Loss in moving the corner by less than one site in each coordinate. -/
def rounding (d : Dim) (q : ℕ) : ℝ :=
  (q : ℝ) ^ d.toNat - ((q : ℝ) - 1) ^ d.toNat

theorem rounding_le (d : Dim) (hq : 0 < q) :
    rounding d q ≤ d.toNat * (q : ℝ) ^ (d.toNat - 1) := by
  have h : (1 : ℝ) ≤ q := by exact_mod_cast hq
  simpa only [rounding, sub_sub_cancel, mul_one] using
    power_gap d (sub_nonneg.mpr h) (sub_le_self (q : ℝ) zero_le_one)

/-- The error in replacing the volume by the sampled site count is a
surface term even for real corners and seam-crossing cells. -/
theorem sample_error (F : SetOfSites d L) (hq : q ∣ L) (z : Space d) :
    |vol (d := d) (L := L) (tiles (d := d) F ∩ cell L z q) -
      ((F ∩ sitesIn (d := d) (L := L) (cell L z q)).card : ℝ)| ≤ rounding d q := by
  have h : (1 : ℝ) ≤ q := by exact_mod_cast Nat.pos_of_dvd_of_pos hq (NeZero.pos L)
  have ht : ∀ j, (aligned z - z) j ∈ Set.Icc 0 ((q : ℝ) - ((q : ℝ) - 1)) := by
    intro j
    change (⌈z j⌉ : ℝ) - z j ∈ Set.Icc _ _
    constructor <;> linarith [Int.le_ceil (z j), Int.ceil_lt_add_one (z j)]
  have ha := MarkCharge.overlap_shift (aligned z) (aligned z - z) hq (sub_nonneg.mpr h)
    (sub_le_self (q : ℝ) zero_le_one) ht (tiles (d := d) F)
  rw [sub_sub_cancel, tiles_inter, vol_tiles] at ha
  exact ha

/-! ### Conversion to the common ball -/

private lemma deficit {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] (A T C : Set X) :
    μ.real (A ∩ C) ≤ μ.real (T ∩ C) + μ.real (A \ T) := by
  have hs : A ∩ C ⊆ (T ∩ C) ∪ (A \ T) := by
    intro x hx
    by_cases hx' : x ∈ T
    · exact Or.inl ⟨hx', hx.2⟩
    · exact Or.inr ⟨hx.1, hx'⟩
  exact (measureReal_mono hs).trans (measureReal_union_le _ _)

/-- Using the corrected total, the deficit in *either* test region is
at most half the sum of the symmetric difference and the volume error.
Only the union of unit boxes needs to be measurable. -/
private lemma half_deficit {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] {A T : Set X} (hT : MeasurableSet T)
    {ρ h ε δ : ℝ} (hρ : 0 ≤ ρ) (hA : ρ * μ.real A = h)
    (hd : ρ * μ.real (symmDiff T A) ≤ ε) (hv : |ρ * μ.real T - h| ≤ δ) :
    ρ * μ.real (A \ T) ≤ (ε + δ) / 2 := by
  have hs := measureReal_inter_add_sdiff (μ := μ) (s := symmDiff T A)
    hT (measure_ne_top μ _)
  rw [show symmDiff T A ∩ T = T \ A by
        ext x; simp only [Set.mem_symmDiff, Set.mem_inter_iff, Set.mem_sdiff]; tauto,
      show symmDiff T A \ T = A \ T by
        ext x; simp only [Set.mem_symmDiff, Set.mem_sdiff]; tauto] at hs
  have ha := measureReal_inter_add_sdiff (μ := μ) (s := A) hT (measure_ne_top μ _)
  have ht : μ.real T ≤ μ.real (A ∩ T) + μ.real (T \ A) := by
    have sub : T ⊆ A ∩ T ∪ (T \ A) := by
      intro x hx
      by_cases h : x ∈ A
      · exact Or.inl ⟨h, hx⟩
      · exact Or.inr ⟨hx, h⟩
    exact (measureReal_mono sub).trans (measureReal_union_le _ _)
  linarith only [hd, (abs_le.mp hv).1, hA, congrArg (ρ * ·) hs, congrArg (ρ * ·) ha,
    mul_le_mul_of_nonneg_left ht hρ]

/-- Compare the test region and its complement using the *same* deficit.
The complement is essential for the upper bound. -/
theorem volume_bounds (F : SetOfSites d L) (A : Set (Torus d (period L)))
    (hq : q ∣ L) (z : Space d) :
    let S := sitesIn (d := d) (L := L) (cell L z q)
    let e := vol (d := d) (L := L) (A \ tiles (d := d) F) + rounding d q
    vol (d := d) (L := L) (A ∩ cell L z q) ≤ (F ∩ S).card + e ∧
    vol (d := d) (L := L) (A \ cell L z q) ≤ (F \ S).card + e := by
  let μ := (periodic d (period L)).vol
  let _ : IsFiniteMeasure μ := finite_volume d L
  let T := tiles (d := d) F
  let C := cell L z q
  let S := sitesIn (d := d) (L := L) C
  have hf : μ.real T = F.card := vol_tiles (d := d) F
  have hsum : ((F \ S).card : ℝ) + (F ∩ S).card = F.card := by
    exact_mod_cast Finset.card_sdiff_add_card_inter F S
  have he : |μ.real (T ∩ C) - ((F ∩ S).card : ℝ)| ≤ rounding d q :=
    sample_error (d := d) F hq z
  have hc : MeasurableSet C := meas_cell _ (Nat.le_of_dvd (NeZero.pos L) hq)
  have hp := measureReal_inter_add_sdiff (μ := μ) (s := T) hc (measure_ne_top μ _)
  have ho : μ.real (A \ C) ≤ μ.real (T \ C) + μ.real (A \ T) := deficit μ A T Cᶜ
  change μ.real (A ∩ C) ≤ ((F ∩ S).card : ℝ) + (μ.real (A \ T) + rounding d q) ∧
    μ.real (A \ C) ≤ ((F \ S).card : ℝ) + (μ.real (A \ T) + rounding d q)
  constructor
  · linarith only [deficit μ A T C, (abs_le.mp he).2]
  · linarith only [ho, hp, hf, hsum, (abs_le.mp he).1]

private lemma balance {x y N h ρ b e : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hρ : 0 ≤ ρ)
    (hb : 0 ≤ b) (ht : ρ * (x + y) = h)
    (hi : (1 - 2 * b) * ρ * x ≤ N + e)
    (ho : (1 - 2 * b) * ρ * y ≤ h - N + e) :
    |N - ρ * x| ≤ 2 * b * h + e := by
  rw [← ht] at ho ⊢
  apply abs_le.mpr
  constructor
  · linarith only [hi, mul_nonneg hb (mul_nonneg hρ hy)]
  · linarith only [ho, mul_nonneg hb (mul_nonneg hρ hx)]

/-- Step 2 in site units. The reference region may be any set with the
correct mass. Both input errors are in units of marks, including the density
factor. The factor one half uses the volume correction. -/
theorem Blocks.to_region {ρ b h ε δ : ℝ}
    (H : Blocks I B w F p ((1 - 2 * b) * ρ) m s)
    (ht : ∑ x, p x = h) (hρ : 0 ≤ ρ) (hb : b ∈ Set.Icc (0 : ℝ) (1 / 2))
    (A : Set (Torus d (period L))) (hA : ρ * vol (d := d) (L := L) A = h)
    (hd : ρ * vol (d := d) (L := L) (symmDiff (tiles (d := d) F) A) ≤ ε)
    (hv : |ρ * F.card - h| ≤ δ) (hq : q ∣ L) (z : Space d) :
    |(∑ x ∈ sitesIn (d := d) (L := L) (cell L z q), p x) -
      ρ * vol (d := d) (L := L) (A ∩ cell L z q)| ≤
        2 * b * h + (1 - 2 * b) * ((ε + δ) / 2 +
          ρ * (surface d q (m + s) + rounding d q)) := by
  let μ := (periodic d (period L)).vol
  let _ : IsFiniteMeasure μ := finite_volume d L
  let T := tiles (d := d) F
  let C := cell L z q
  let S := sitesIn (d := d) (L := L) C
  let N := ∑ x ∈ S, p x
  have hqL := Nat.le_of_dvd (NeZero.pos L) hq
  have hc : MeasurableSet C := meas_cell _ hqL
  have hsum : ρ * (μ.real (A ∩ C) + μ.real (A \ C)) = h := by
    rw [measureReal_inter_add_sdiff hc (measure_ne_top μ _)]
    exact hA
  have hv' : |ρ * μ.real T - h| ≤ δ := by
    rwa [show μ.real T = F.card from vol_tiles (d := d) F]
  have hD : ρ * μ.real (A \ T) ≤ (ε + δ) / 2 :=
    half_deficit μ (measurable_tiles (d := d) F) hρ hA hd hv'
  have charge (x n k : ℝ)
      (hx : x ≤ k + (μ.real (A \ T) + rounding d q))
      (hn : (1 - 2 * b) * ρ * k - (1 - 2 * b) * ρ * surface d q (m + s) ≤ n) :
      (1 - 2 * b) * ρ * x ≤ n + (1 - 2 * b) * ((ε + δ) / 2 +
        ρ * (surface d q (m + s) + rounding d q)) := by
    have hc' : 0 ≤ 1 - 2 * b := by linarith [hb.2]
    linarith only [hn, mul_le_mul_of_nonneg_left hx H.rate, mul_le_mul_of_nonneg_left hD hc']
  obtain ⟨hi, _, hu⟩ := H.cell_bounds ht hqL z
  obtain ⟨vi, vo⟩ := volume_bounds (d := d) F A hq z
  have ho : (1 - 2 * b) * ρ * (F \ S).card -
      (1 - 2 * b) * ρ * surface d q (m + s) ≤ h - N := by
    change N ≤ h - (1 - 2 * b) * ρ * (F \ S).card +
      (1 - 2 * b) * ρ * surface d q (m + s) at hu
    linarith only [hu]
  exact balance measureReal_nonneg measureReal_nonneg hρ hb.1 hsum
    (charge _ N _ vi hi) (charge _ (h - N) _ vo ho)

/-- Theorem 5.6, Step 2, for the actual grid and the corrected ball of
Step 1. One choice of center works for all cells. The ambient side need
not be bounded from above. -/
theorem step_two {U ζ b ε δ : ℝ} {h : ℕ} {Z : Finset (Space d)} {y : Space d}
    (hg : OneDrop.Grid d U h L ζ q Z) (hU : 0 < U) (hρ : 0 < rhoStarConst d)
    (hb : b ∈ Set.Icc (0 : ℝ) (1 / 2))
    (H : Blocks I B w F p ((1 - 2 * b) * density d U) m s)
    (ht : ∑ x, p x = (h : ℝ)) (hy : valid d U h L y)
    (hd : density d U * vol (d := d) (L := L)
      (symmDiff (tiles (d := d) F) (ball L y (radius d U h))) ≤ ε)
    (hv : |density d U * F.card - h| ≤ δ) :
    ∀ z ∈ Z, |(∑ x ∈ sitesIn (d := d) (L := L) (cell L z q), p x) - target d U h L q y z| ≤
      2 * b * h + (1 - 2 * b) * ((ε + δ) / 2 +
        density d U * (surface d q (m + s) + rounding d q)) := by
  have hr := HubbardSurface.polaronR_pos d hU
  have hden : 0 ≤ density d U := div_nonneg hρ.le (pow_pos hr _).le
  have hmass : density d U * vol (d := d) (L := L) (ball L y (radius d U h)) = h := by
    rw [hy.2.2, density]
    field_simp
  exact fun z _ => H.to_region ht hden hb _ hmass hd hv hg.2.1 z

/-! ### Absorbing the surface cost for the manuscript scales -/

open Filter Topology
open RoundDrop (stretch)

private theorem surface_bound (d : Dim) {u θ : ℝ} (hu : 0 ≤ u)
    (hθ : θ ≤ 1) (hq : (q : ℝ) ≤ 2 * u) (hq0 : 0 < q)
    (hr : (r : ℝ) + 1 ≤ θ * u) :
    surface d q r + rounding d q ≤ 96 * θ * u ^ d.toNat := by
  have hr' : (r : ℝ) + 1 ≤ u := hr.trans (mul_le_of_le_one_left hu hθ)
  have hw : (q : ℝ) + 2 * r ≤ 4 * u := by linarith
  have hq' : (q : ℝ) ≤ 4 * u := by linarith
  calc
    _ ≤ (d.toNat : ℝ) * (2 * (r : ℝ)) * (4 * u) ^ (d.toNat - 1) +
        d.toNat * (4 * u) ^ (d.toNat - 1) :=
      add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hw _)
        (by positivity)) ((rounding_le d hq0).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hq' _) (by positivity)))
    _ = (d.toNat : ℝ) * (2 * (r : ℝ) + 1) * (4 * u) ^ (d.toNat - 1) := by ring
    _ ≤ (d.toNat : ℝ) * (2 * (θ * u)) * (4 * u) ^ (d.toNat - 1) := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
        (by positivity)
    _ ≤ 96 * θ * u ^ d.toNat := by
      have hθu : 0 ≤ θ * u := (by positivity : (0 : ℝ) ≤ (r : ℝ) + 1).trans hr
      cases d with
      | d2 =>
        norm_num [Dim.toNat]
        linarith only [mul_nonneg hθu hu]
      | d3 => norm_num [Dim.toNat]; exact le_of_eq (by ring)

/-- Relative width control gives a surface estimate uniform in the
translation, repulsion and torus side. -/
theorem grid_surface {U ζ θ : ℝ} {h : ℕ} {Z : Finset (Space d)}
    (hg : OneDrop.Grid d U h L ζ q Z) (hU : 0 < U) (hρ : 0 < rhoStarConst d)
    (hζ : ζ ≤ 1) (hθ : θ ≤ 1) (hr : (r : ℝ) + 1 ≤ θ * length d U h) :
    density d U * (surface d q r + rounding d q) ≤ 96 * θ * rhoStarConst d * h := by
  have hR := HubbardSurface.polaronR_pos d hU
  have hden : 0 ≤ density d U := div_nonneg hρ.le (pow_pos hR _).le
  have hl : 0 ≤ length d U h := by unfold length stretch; positivity
  have hq : (q : ℝ) ≤ 2 * length d U h :=
    hg.2.2.1.2.trans (mul_le_mul_of_nonneg_right (by linarith) hl)
  have hq0 := Nat.pos_of_dvd_of_pos hg.2.1 (NeZero.pos L)
  refine (mul_le_mul_of_nonneg_left (surface_bound d hl hθ hq hq0 hr) hden).trans_eq ?_
  rw [density, length, mul_pow, MarkCharge.stretch_volume]
  field_simp

private lemma log_width_limit (d : Dim) (K : ℝ) :
    Tendsto (fun h : ℕ => K * (1 + Real.log h) ^ 100 / stretch d h) atTop (𝓝 0) := by
  let e := 1 / d.toReal / 100
  have he : 0 < e := by cases d <;> norm_num [e, Dim.toReal]
  have hi : Tendsto (fun x : ℝ => 1 / x ^ e) atTop (𝓝 0) := by
    exact (tendsto_rpow_atTop he).inv_tendsto_atTop.congr fun x => by simp [one_div]
  have hl : Tendsto (fun x : ℝ => Real.log x / x ^ e) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop he).tendsto_div_nhds_zero
  have ht := (((hi.add hl).pow 100).const_mul K).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  rw [add_zero, zero_pow (by decide : 100 ≠ 0), mul_zero] at ht
  refine ht.congr' (Eventually.of_forall fun h => ?_)
  simp only [Function.comp_apply, ← add_div, div_pow, ← Real.rpow_mul_natCast
    (Nat.cast_nonneg (α := ℝ) h), stretch]
  rw [show e * ((100 : ℕ) : ℝ) = 1 / d.toReal by unfold e; push_cast; ring,
    mul_div_assoc]

/-- Once the block diameter plus support thickness is polylogarithmic
in rescaled units, the surface and sampling costs are at most τ h.
The threshold depends only on the dimension, K and τ. -/
theorem surface_eventually (d : Dim) (hρ : 0 < rhoStarConst d) (K : ℝ)
    {τ : ℝ} (hτ : 0 < τ) :
    ∀ᶠ h : ℕ in atTop, ∀ {U ζ : ℝ} {L q r : ℕ} [NeZero L] {Z : Finset (Space d)},
      OneDrop.Grid d U h L ζ q Z → 0 < U → ζ ≤ 1 →
      ((r : ℝ) + 1) / polaronR d U ≤ K * (1 + Real.log h) ^ 100 →
      density d U * (surface d q r + rounding d q) ≤ τ * h := by
  let θ := min 1 (τ / (96 * rhoStarConst d))
  have hθ : 0 < θ := lt_min one_pos (by positivity)
  have he := (log_width_limit d K).eventually (gt_mem_nhds hθ)
  filter_upwards [he, eventually_gt_atTop 0] with h hh hpos
  intro U ζ L q r inst Z hg hU hζ hr
  have hs : 0 < stretch d h := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hpos) _
  have hw := (div_lt_iff₀ hs).mp hh
  have hr' : (r : ℝ) + 1 ≤ θ * length d U h := by
    rw [length, ← mul_assoc]
    exact (div_le_iff₀ (HubbardSurface.polaronR_pos d hU)).mp (hr.trans hw.le)
  refine (grid_surface hg hU hρ hζ (min_le_left _ _) hr').trans ?_
  have hb : θ * (96 * rhoStarConst d) ≤ τ :=
    (le_div_iff₀ (by positivity : 0 < 96 * rhoStarConst d)).mp (min_le_right _ _)
  exact mul_le_mul_of_nonneg_right (by linarith only [hb]) (Nat.cast_nonneg _)

/-- The manuscript estimate with explicit constants. The error τ is ζ₅.
The block index type, configuration data, grid and ball can all vary
after the uniform threshold has been fixed. -/
theorem step_two_eventually (d : Dim) (hρ : 0 < rhoStarConst d) (K : ℝ)
    {τ : ℝ} (hτ : 0 < τ) :
    ∀ᶠ h : ℕ in atTop, ∀ {U ζ b C : ℝ} {L q m s : ℕ} [NeZero L]
      {Z : Finset (Space d)} {y : Space d}
      {ι : Type*} {I : Finset ι} {B : ι → SetOfSites d L} {w : ι → V d L → ℝ}
      {F : SetOfSites d L} {p : V d L → ℝ},
      OneDrop.Grid d U h L ζ q Z → 0 < U → ζ ≤ 1 → b ∈ Set.Icc (0 : ℝ) (1 / 2) →
      (((m + s : ℕ) : ℝ) + 1) / polaronR d U ≤ K * (1 + Real.log h) ^ 100 →
      Blocks I B w F p ((1 - 2 * b) * density d U) m s → (∑ x, p x) = (h : ℝ) →
      valid d U h L y → 0 ≤ C →
      density d U * vol (d := d) (L := L)
        (symmDiff (tiles (d := d) F) (ball L y (radius d U h))) ≤ C * τ * h →
      |density d U * F.card - h| ≤ τ * h →
      ∀ z ∈ Z, |(∑ x ∈ sitesIn (d := d) (L := L) (cell L z q), p x) - target d U h L q y z| ≤
        (2 * b + (C + 3) / 2 * τ) * h := by
  filter_upwards [surface_eventually d hρ K hτ] with h he
  intro U ζ b C L q m s inst Z y ι I B w F p hg hU hζ hb hr H ht hy hC hd hv z hz
  refine (step_two hg hU hρ hb H ht hy hd hv z hz).trans ?_
  have hs := he hg hU hζ hr
  have hh : 0 ≤ 1 - 2 * b := by linarith [hb.2]
  have he' : (1 - 2 * b) * ((C * τ * h + τ * h) / 2 + τ * h) ≤
      (C * τ * h + τ * h) / 2 + τ * h :=
    mul_le_of_le_one_left (by positivity) (by linarith [hb.1])
  linarith only [he', mul_le_mul_of_nonneg_left hs hh]

#print axioms Blocks.protected_marks
#print axioms Blocks.translate
#print axioms Blocks.two_sided
#print axioms cube_diameter
#print axioms mem_expanded
#print axioms rim_card
#print axioms rim_surface
#print axioms Blocks.cell_bounds
#print axioms vol_tiles
#print axioms sample_error
#print axioms volume_bounds
#print axioms Blocks.to_region
#print axioms step_two
#print axioms grid_surface
#print axioms surface_eventually
#print axioms step_two_eventually

end OneDrop.Transport
