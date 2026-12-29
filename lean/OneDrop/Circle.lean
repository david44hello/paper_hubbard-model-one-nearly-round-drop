-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.MainClaims
public import OneDrop.Quadrature

@[expose] public section
noncomputable section

namespace OneDrop.Circle

open OneDrop.Quadrature
open scoped Classical

variable {L : ℕ} [NeZero L]

private theorem tick_add (i j : ZMod L) : tick (i + j) = tick i + tick j := by
  have hL : (0 : ℝ) < L := Nat.cast_pos.mpr (NeZero.pos L)
  unfold tick
  by_cases h : i.val + j.val < L
  · rw [ZMod.val_add_of_lt h, Nat.cast_add, add_div, AddCircle.coe_add]
  · have h' := le_of_not_gt h
    rw [ZMod.val_add_of_le h', Nat.cast_sub h', Nat.cast_add, sub_div,
      div_self hL.ne', AddCircle.coe_sub, AddCircle.coe_period, sub_zero,
      add_div, AddCircle.coe_add]

/-- Remove the integer part of the shift in mesh units, keeping track of
the permutation on the original grid. -/
private theorem shift (L : ℕ) [NeZero L] (t : UnitAddCircle) :
    ∃ (m : ZMod L) (a : ℝ), a ∈ Set.Ico (0 : ℝ) 1 ∧
      ∀ j : ZMod L, t + tick j = (((((m + j).val : ℝ) + a) / L : ℝ) : UnitAddCircle) := by
  have hL : (0 : ℝ) < L := Nat.cast_pos.mpr (NeZero.pos L)
  obtain ⟨s, hs, he⟩ : ∃ s : ℝ, s ∈ Set.Ico (0 : ℝ) 1 ∧ (s : UnitAddCircle) = t := by
    refine ⟨(AddCircle.equivIco (1 : ℝ) 0 t).val, ?_, ?_⟩
    · simpa using (AddCircle.equivIco (1 : ℝ) 0 t).property
    · exact AddCircle.coe_equivIco (p := (1 : ℝ)) (a := 0)
  let n := ⌊s * L⌋₊
  have hn : (n : ℝ) ≤ s * L := Nat.floor_le (mul_nonneg hs.1 hL.le)
  have hn' : n < L := by
    apply Nat.cast_lt (α := ℝ) |>.mp
    exact hn.trans_lt (by simpa using mul_lt_mul_of_pos_right hs.2 hL)
  let a := s * L - n
  have ha : a ∈ Set.Ico (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr hn, sub_lt_iff_lt_add'.mpr (Nat.lt_floor_add_one _)⟩
  refine ⟨n, a, ha, ?_⟩
  have ht : t = tick (n : ZMod L) + ((a / L : ℝ) : UnitAddCircle) := by
    rw [← he, tick, ZMod.val_natCast_of_lt hn', ← AddCircle.coe_add, ← add_div,
      show (n : ℝ) + a = s * L by dsimp [a]; ring, mul_div_cancel_right₀ _ hL.ne']
  intro j
  rw [ht, add_right_comm, ← tick_add, add_div, AddCircle.coe_add]
  rfl

private theorem shifted_sum (L : ℕ) [NeZero L] (t : UnitAddCircle) :
    ∃ a ∈ Set.Ico (0 : ℝ) 1, ∀ g : UnitAddCircle → ℝ,
      (∑ j : ZMod L, g (t + tick j)) =
      ∑ i ∈ Finset.range L, g (((((i : ℝ) + a) / L : ℝ) : UnitAddCircle)) := by
  obtain ⟨m, a, ha, h⟩ := shift L t
  refine ⟨a, ha, fun g => ?_⟩
  refine Finset.sum_nbij' (fun j : ZMod L => (m + j).val)
    (fun i : ℕ => (i : ZMod L) - m) ?_ ?_ ?_ ?_ ?_
  · exact fun j _ => Finset.mem_range.mpr (ZMod.val_lt _)
  · exact fun _ _ => Finset.mem_univ _
  · intro j _
    rw [ZMod.natCast_zmod_val, add_sub_cancel_left]
  · intro i hi
    rw [add_sub_cancel, ZMod.val_natCast_of_lt (Finset.mem_range.mp hi)]
  · intro j _
    rw [h]

private theorem norm_left {x : ℝ} (hx : 0 ≤ x) (h : x ≤ 1 / 2) :
    ‖(x : UnitAddCircle)‖ = x := by
  have e := (AddCircle.norm_coe_eq_abs_iff (1 : ℝ) one_ne_zero (x := x)).mpr
  rw [abs_one, abs_of_nonneg hx] at e
  exact e h

private theorem norm_right {x : ℝ} (hx : x ≤ 1) (h : 1 / 2 ≤ x) :
    ‖(x : UnitAddCircle)‖ = 1 - x := by
  have e := norm_left (sub_nonneg.mpr hx) (by linarith : 1 - x ≤ 1 / 2)
  rwa [AddCircle.coe_sub, AddCircle.coe_period, zero_sub, norm_neg] at e

private theorem cell_mem {i : ℕ} {a : ℝ} (hi : i < L) (ha : a ∈ Set.Ico (0 : ℝ) 1) :
    ((i : ℝ) + a) / L ∈ Set.Icc (0 : ℝ) 1 := by
  have hL : (0 : ℝ) < L := Nat.cast_pos.mpr (NeZero.pos L)
  refine ⟨div_nonneg (add_nonneg (Nat.cast_nonneg _) ha.1) hL.le, ?_⟩
  have hi' : (i : ℝ) + 1 ≤ L := by exact_mod_cast (Nat.succ_le_of_lt hi)
  rw [div_le_iff₀ hL, one_mul]
  linarith only [ha.2, hi']

private theorem card_interval {u v : ℝ} (h : u ≤ v) :
    ((Finset.Icc ⌈u⌉ ⌊v⌋).card : ℝ) ≤ v - u + 1 := by
  have he : ⌈u⌉ ≤ ⌊v⌋ + 1 := Int.ceil_le.mpr (by
    push_cast
    exact h.trans (Int.lt_floor_add_one v).le)
  rw [Int.card_Icc, ← Int.cast_natCast, Int.toNat_of_nonneg (sub_nonneg.mpr he)]
  push_cast
  linarith only [Int.le_ceil u, Int.floor_le v]

/-- Lift the contributing points to distinct integer indices in a single
closed interval of length `2 * b * L`, even when the ball covers the circle. -/
theorem count (L : ℕ) [NeZero L] (b : ℝ) (hb : 0 ≤ b) :
    Count L b (2 * b * L + 1) := by
  intro t
  obtain ⟨m, a, ha, ht⟩ := shift L t
  have hL : (0 : ℝ) < L := Nat.cast_pos.mpr (NeZero.pos L)
  let q (j : ZMod L) := (m + j).val
  let x (j : ZMod L) : ℝ := ((q j : ℝ) + a) / L
  let k (j : ZMod L) : ℤ := if x j ≤ 1 / 2 then q j else (q j : ℤ) - L
  have hq (j : ZMod L) : q j < L := ZMod.val_lt _
  have hk : Function.Injective k := by
    intro i j hij
    suffices m + i = m + j from add_left_cancel this
    apply ZMod.val_injective
    change q i = q j
    have hi := hq i
    have hj := hq j
    unfold k at hij
    split_ifs at hij <;> omega
  have hc : ((Finset.univ : Finset (ZMod L)).filter fun j => ‖t + tick j‖ ≤ b).card ≤
      (Finset.Icc ⌈-b * L - a⌉ ⌊b * L - a⌋).card := by
    refine Finset.card_le_card_of_injOn k ?_ hk.injOn
    intro j hj
    have hj' := (Finset.mem_filter.mp hj).2
    rw [ht j] at hj'
    change ‖(x j : UnitAddCircle)‖ ≤ b at hj'
    have hx : x j ∈ Set.Icc (0 : ℝ) 1 := cell_mem (hq j) ha
    have he : x j * L = (q j : ℝ) + a := div_mul_cancel₀ _ hL.ne'
    rw [Finset.mem_coe, Finset.mem_Icc, Int.ceil_le, Int.le_floor]
    unfold k
    split
    · next h =>
        rw [norm_left hx.1 h] at hj'
        push_cast
        constructor <;> linarith only [he, mul_le_mul_of_nonneg_right hj' hL.le,
          mul_nonneg hx.1 hL.le, mul_nonneg hb hL.le]
    · next h =>
        rw [norm_right hx.2 (le_of_not_ge h)] at hj'
        push_cast
        constructor <;> linarith only [he, mul_le_mul_of_nonneg_right hj' hL.le,
          mul_le_mul_of_nonneg_right hx.2 hL.le, mul_nonneg hb hL.le]
  have hu : -b * L - a ≤ b * L - a := by linarith [mul_nonneg hb hL.le]
  exact (Nat.cast_le.mpr hc).trans ((card_interval hu).trans (by linarith))

private def gridSum (L : ℕ) (f : ℝ → ℝ) (a : ℝ) : ℝ :=
  ∑ i ∈ Finset.range L, f (((i : ℝ) + a) / L)

/-- Moving the point in every cell to the right increases a monotone sum
by at most the sum of the endpoint differences, which telescopes. -/
private theorem interlace (L : ℕ) [NeZero L] {f : ℝ → ℝ} (hf : Monotone f)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    gridSum L f b - gridSum L f a ∈ Set.Icc (0 : ℝ) (f 1 - f 0) := by
  have hL : (0 : ℝ) < L := Nat.cast_pos.mpr (NeZero.pos L)
  unfold gridSum
  rw [← Finset.sum_sub_distrib]
  constructor
  · refine Finset.sum_nonneg fun i _ => sub_nonneg.mpr (hf ?_)
    exact div_le_div_of_nonneg_right (by linarith only [hab]) hL.le
  · let p (i : ℕ) := f ((i : ℝ) / L)
    calc
      _ ≤ ∑ i ∈ Finset.range L, (p (i + 1) - p i) := by
        refine Finset.sum_le_sum fun i _ => sub_le_sub (hf ?_) (hf ?_)
        · rw [Nat.cast_add, Nat.cast_one]
          exact div_le_div_of_nonneg_right (by linarith only [hb]) hL.le
        · exact div_le_div_of_nonneg_right (by linarith only [ha]) hL.le
      _ = f 1 - f 0 := by
        rw [Finset.sum_range_sub]
        simp [p, hL.ne']

/-- The two monotone sums move in the same direction. Their difference
therefore changes by at most the larger of their two oscillations. -/
private theorem grid_diff (L : ℕ) [NeZero L] {p q : ℝ → ℝ} {M : ℝ}
    (hp : Monotone p) (hq : Monotone q) (hp' : p 1 - p 0 ≤ M) (hq' : q 1 - q 0 ≤ M)
    {a b : ℝ} (ha : a ∈ Set.Ico (0 : ℝ) 1) (hb : b ∈ Set.Ico (0 : ℝ) 1) :
    |(gridSum L p a - gridSum L q a) - (gridSum L p b - gridSum L q b)| ≤ M := by
  wlog hab : a ≤ b generalizing a b
  · rw [abs_sub_comm]
    exact this hb ha (le_of_not_ge hab)
  obtain ⟨h₁, h₂⟩ := interlace L hp ha.1 hab hb.2.le
  obtain ⟨h₃, h₄⟩ := interlace L hq ha.1 hab hb.2.le
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- On one full period the two monotone terms each have oscillation at most `M`. -/
private def MonotoneDiff (g : UnitAddCircle → ℝ) (M : ℝ) : Prop :=
  ∃ p q : ℝ → ℝ, Monotone p ∧ Monotone q ∧ p 1 - p 0 ≤ M ∧ q 1 - q 0 ≤ M ∧
    ∀ x ∈ Set.Icc (0 : ℝ) 1, g (x : UnitAddCircle) = p x - q x

private theorem monotone_diff {f : ℝ → ℝ} {M : ℝ}
    (hf : Monotone f) (hb : ∀ r, f r ∈ Set.Icc (0 : ℝ) M) :
    MonotoneDiff (fun x => f ‖x‖) M := by
  let p (x : ℝ) := f (min x (1 / 2))
  let q (x : ℝ) := f (1 / 2) - p (1 - x)
  have hp : Monotone p := fun _ _ h => hf (min_le_min h le_rfl)
  have hq : Monotone q := fun _ _ h => sub_le_sub_left (hp (sub_le_sub_left h 1)) _
  have hp' : p 1 - p 0 ≤ M := by
    exact (sub_le_self _ (hb _).1).trans (hb _).2
  have hq' : q 1 - q 0 ≤ M := by
    simp only [q, sub_self, sub_zero]
    linarith only [hp']
  have hpoint (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
      f ‖(x : UnitAddCircle)‖ = p x - q x := by
    dsimp only [q, p]
    rcases le_total x (1 / 2) with h | h
    · rw [norm_left hx.1 h, min_eq_left h, min_eq_right (show 1 / 2 ≤ 1 - x by linarith)]
      ring
    · rw [norm_right hx.2 h, min_eq_right h, min_eq_left (show 1 - x ≤ 1 / 2 by linarith)]
      ring
  exact ⟨p, q, hp, hq, hp', hq', hpoint⟩

private theorem slice_of_diff (L : ℕ) [NeZero L] {g : UnitAddCircle → ℝ} {M : ℝ}
    (h : MonotoneDiff g M) : Slice L g M := by
  obtain ⟨p, q, hp, hq, hp', hq', hpoint⟩ := h
  have hsum (a : ℝ) (ha : a ∈ Set.Ico (0 : ℝ) 1) :
      (∑ i ∈ Finset.range L, g ((((i : ℝ) + a) / L : ℝ) : UnitAddCircle)) =
        gridSum L p a - gridSum L q a := by
    unfold gridSum
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i hi => hpoint _ (cell_mem (Finset.mem_range.mp hi) ha)
  intro u v
  obtain ⟨a, ha, hu⟩ := shifted_sum L u
  obtain ⟨b, hb', hv⟩ := shifted_sum L v
  rw [hu g, hv g, hsum a ha, hsum b hb']
  exact grid_diff L hp hq hp' hq' ha hb'

/-- A bounded monotone function of the radius contributes at most `M`
to the difference of the two unnormalized sums. -/
theorem monotone_slice (L : ℕ) [NeZero L] {f : ℝ → ℝ} {M : ℝ}
    (hf : Monotone f) (hb : ∀ r, f r ∈ Set.Icc (0 : ℝ) M) :
    Slice L (fun x => f ‖x‖) M :=
  slice_of_diff L (monotone_diff hf hb)

/-- A radial cutoff is the difference of two increasing functions of
the radius. Extend both to `M` outside the cutoff, using the same test for
membership so that either choice at the endpoint is allowed. -/
private theorem radial_diff {g : UnitAddCircle → ℝ} {M : ℝ}
    (hM : 0 ≤ M) (hg : Radial g M) : MonotoneDiff g (2 * M) := by
  obtain ⟨S, h, hS, hb, hm, he⟩ := hg
  let E (f : ℝ → ℝ) (r : ℝ) := if max 0 r ∈ S then f (max 0 r) else M
  have extend (f : ℝ → ℝ) (hf : MonotoneOn f S)
      (hf' : ∀ r ∈ S, 0 ≤ f r ∧ f r ≤ M) : MonotoneDiff (fun x => E f ‖x‖) M := by
    have hbound (r : ℝ) : E f r ∈ Set.Icc (0 : ℝ) M := by
      unfold E
      split
      · next hr => exact hf' _ hr
      · exact ⟨hM, le_rfl⟩
    refine monotone_diff ?_ hbound
    intro r s hrs
    have hr' : max 0 r ≤ max 0 s := max_le_max le_rfl hrs
    by_cases hs : max 0 s ∈ S
    · have hr := hS _ hs _ ⟨le_max_left _ _, hr'⟩
      simp [E, hr, hs]
      exact hf hr hs hr'
    · exact (hbound r).2.trans (by simp [E, hs])
  have hzero := extend (fun _ => 0) (fun _ _ _ _ _ => le_rfl) (fun _ _ => ⟨le_rfl, hM⟩)
  have hpoint (x : UnitAddCircle) : g x = E h ‖x‖ - E (fun _ => 0) ‖x‖ := by
    rw [he x]
    simp only [E, max_eq_right (norm_nonneg x)]
    split <;> simp
  obtain ⟨p, q, hp, hq, hp', hq', e⟩ := extend h hm hb
  obtain ⟨r, s, hr, hs, hr', hs', e'⟩ := hzero
  refine ⟨fun x => p x + s x, fun x => q x + r x, hp.add hs, hq.add hr,
    by linarith only [hp', hs'], by linarith only [hq', hr'], ?_⟩
  intro x hx
  dsimp only at e e'
  rw [hpoint, e x hx, e' x hx]
  ring

/-- Interlacing bounds the error for arbitrary shifts, uniformly in the grid size. -/
theorem slice (L : ℕ) [NeZero L] (g : UnitAddCircle → ℝ) (M : ℝ)
    (hM : 0 ≤ M) (hg : Radial g M) : Slice L g (2 * M) :=
  slice_of_diff L (radial_diff hM hg)

/-- Total variation over one complete period, including any jumps at the cutoff. -/
theorem variation (g : UnitAddCircle → ℝ) (M : ℝ) (hM : 0 ≤ M) (hg : Radial g M) :
    eVariationOn (fun x : ℝ => g (x : UnitAddCircle)) (Set.Icc 0 1) ≤
      ENNReal.ofReal (4 * M) := by
  obtain ⟨p, q, hp, hq, hp', hq', he⟩ := radial_diff hM hg
  unfold eVariationOn
  refine iSup_le ?_
  rintro ⟨n, u, hu, hmem⟩
  simp only [edist_dist, Real.dist_eq]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => abs_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  let w (i : ℕ) := p (u i) + q (u i)
  calc
    _ ≤ ∑ i ∈ Finset.range n, (w (i + 1) - w i) := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [he _ (hmem (i + 1)), he _ (hmem i)]
      have hi := hu (Nat.le_succ i)
      unfold w
      exact abs_le.mpr ⟨by linarith only [hp hi], by linarith only [hq hi]⟩
    _ = w n - w 0 := Finset.sum_range_sub w n
    _ ≤ 4 * M := by
      unfold w
      linarith only [hp', hq', hp (hmem 0).1, hq (hmem 0).1, hp (hmem n).2, hq (hmem n).2]

/-- Both one-dimensional estimates hold with the common constant 2. -/
theorem circle : OneDrop.Quadrature.CircleEstimate := by
  refine ⟨2, by norm_num, fun L _ => ⟨?_, slice L⟩⟩
  intro b hb t
  exact (count L b hb t).trans (by linarith)

#print axioms count
#print axioms monotone_slice
#print axioms slice
#print axioms variation
#print axioms circle

end OneDrop.Circle
