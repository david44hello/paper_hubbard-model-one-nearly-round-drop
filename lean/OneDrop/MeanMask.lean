-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.OpenPair
public import WeakExchange.Outside
public import WeakExchange.Transfer
public import WeakExchange.DyadicPathsWalk
import Mathlib

/-! # Proposition 5.2, averaging the torus cut

The mask rises linearly between distances R and 2R from the nearest cutting
plane. A common random translate gives all sites the same second moment.
We use this cancellation before estimating the energy of each shifted bond.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OneDrop.MeanMask

open HubbardCoexistence HubbardFerro
open WeakExchange (Sites Pair Window Orb Spinor Law torusDist1D)
open WeakExchange.Outside (unifSiteLaw)
open HubbardTexture (sq2 sq2_nonneg)
open scoped Classical Matrix ComplexOrder

variable {d : Dim} {L : ℕ} [NeZero L] {R μ : ℝ}

theorem axes (d : Dim) : (Finset.univ : Finset (Fin d.toNat)).Nonempty :=
  ⟨⟨0, by cases d <;> norm_num [Dim.toNat]⟩, Finset.mem_univ _⟩

/-- Lattice distance to the nearest coordinate plane of the seam. -/
def gap (t x : Sites d L) : ℕ :=
  Finset.univ.inf' (axes d) fun a => torusDist1D (x a) (t a)

/-- The scalar multiplier for the seam through t. -/
def mask (R : ℝ) (t x : Sites d L) : ℝ :=
  min 1 (max 0 ((gap t x : ℝ) / R - 1))

omit [NeZero L] in
theorem mask_mem (R : ℝ) (t x : Sites d L) : mask R t x ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩

omit [NeZero L] in
theorem away (hR : 0 < R) (t : Sites d L) : OpenPair.Away t (mask R t) R := by
  intro x hx a
  have hd : R < (gap t x : ℝ) := by
    by_contra! h
    have hdiv := sub_nonpos.mpr ((div_le_one hR).mpr h)
    exact hx (by rw [mask, max_eq_left hdiv, min_eq_right zero_le_one])
  have hle : gap t x ≤ torusDist1D (x a) (t a) :=
    Finset.inf'_le _ (Finset.mem_univ a)
  exact le_trans (by linarith : R / 2 ≤ (gap t x : ℝ)) (Nat.cast_le.mpr hle)

omit [NeZero L] in
theorem mask_one (hR : 0 < R) {t x : Sites d L}
    (h : ∀ a, 2 * R ≤ (torusDist1D (x a) (t a) : ℝ)) : mask R t x = 1 := by
  obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_inf' (axes d) fun a => torusDist1D (x a) (t a)
  have hgap : 2 * R ≤ (gap t x : ℝ) := by unfold gap; rw [ha]; exact h a
  have hdiv := (le_div_iff₀ hR).mpr hgap
  exact min_eq_left (le_max_of_le_right (by linarith))

private theorem gap_le (t x y : Sites d L) {k : ℕ}
    (h : ∀ a, torusDist1D (x a) (y a) ≤ k) : gap t x ≤ gap t y + k := by
  obtain ⟨a, ha, he⟩ := Finset.exists_mem_eq_inf' (axes d) fun a => torusDist1D (y a) (t a)
  unfold gap
  rw [he]
  refine (Finset.inf'_le _ ha).trans ?_
  exact (WeakExchange.Paths.torusDist1D_triangle (t a) (y a) (x a)).trans
    (Nat.add_le_add_left (h a) _)

theorem mask_lipschitz (hR : 0 < R) (t x : Sites d L) (a : Fin d.toNat) (k : ℕ) :
    |mask R t (x + Pi.single a (k : ZMod L)) - mask R t x| ≤ (k : ℝ) / R := by
  let y := x + Pi.single a (k : ZMod L)
  have h (i : Fin d.toNat) : torusDist1D (y i) (x i) ≤ k := by
    by_cases hi : i = a
    · subst i
      simp only [torusDist1D, y, Pi.add_apply, Pi.single_eq_same, add_sub_cancel_left]
      exact (min_le_left _ _).trans (by rw [ZMod.val_natCast]; exact Nat.mod_le _ _)
    · simp [torusDist1D, y, Pi.single_eq_of_ne hi]
  have h' (i : Fin d.toNat) : torusDist1D (x i) (y i) ≤ k :=
    (WeakExchange.Paths.torusDist1D_comm (y i) (x i)).le.trans (h i)
  have hxy : (gap t x : ℝ) ≤ (gap t y : ℝ) + k := by exact_mod_cast gap_le t x y h'
  have hyx : (gap t y : ℝ) ≤ (gap t x : ℝ) + k := by exact_mod_cast gap_le t y x h
  have hn : (0 : ℝ) ≤ k / R := by positivity
  unfold mask
  refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le (by simpa using hn) ?_)
  refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le (by simpa using hn) ?_)
  rw [sub_sub_sub_cancel_right, ← sub_div, abs_div, abs_of_pos hR]
  apply div_le_div_of_nonneg_right _ hR.le
  change |(gap t y : ℝ) - gap t x| ≤ k
  rw [abs_le]
  constructor <;> linarith

private theorem translate_mean (x : Sites d L) (f : Sites d L → ℝ) :
    (unifSiteLaw d L).mean (fun t => f (x - t)) = (unifSiteLaw d L).mean f := by
  unfold Law.mean
  exact Fintype.sum_equiv (Equiv.subLeft x) _ _ fun _ => rfl

/-- Common second moment of the mask at every site. -/
def mass (d : Dim) (L : ℕ) [NeZero L] (R : ℝ) : ℝ :=
  (unifSiteLaw d L).mean (fun x => mask R 0 x ^ 2)

theorem mean_sq (R : ℝ) (x : Sites d L) :
    (unifSiteLaw d L).mean (fun t => mask R t x ^ 2) = mass d L R := by
  unfold mass
  rw [← translate_mean x (fun z => mask R 0 z ^ 2)]
  simp only [mask, gap, torusDist1D, Pi.sub_apply, Pi.zero_apply, sub_zero]

private def near (R : ℝ) (t x : Sites d L) : ℝ :=
  if x - t ∈ Pair.strip d L ⌈2 * R⌉₊ then 1 else 0

private theorem near_nonneg (R : ℝ) (t x : Sites d L) : 0 ≤ near R t x := by
  unfold near
  split <;> norm_num

private theorem one_outside (hR : 0 < R) (t x : Sites d L)
    (h : x - t ∉ Pair.strip d L ⌈2 * R⌉₊) : mask R t x = 1 := by
  apply mask_one hR
  intro a
  have hh : ¬ ((x a - t a).val < ⌈2 * R⌉₊ ∨ L ≤ (x a - t a).val + ⌈2 * R⌉₊) :=
    fun ha => h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, a, ha⟩)
  refine (Nat.le_ceil (2 * R)).trans (Nat.cast_le.mpr ?_)
  unfold torusDist1D
  omega

private theorem near_mean (hR : 1 ≤ R) (x : Sites d L) :
    (unifSiteLaw d L).mean (fun t => near R t x) ≤ 6 * d.toNat * (R / L) := by
  let S := Pair.strip d L ⌈2 * R⌉₊
  have hl : (0 : ℝ) < L := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne L))
  have hn : 0 < (torusSites d L : ℝ) := by unfold torusSites; push_cast; positivity
  have hc : (⌈2 * R⌉₊ : ℝ) ≤ 3 * R := by
    linarith [Nat.ceil_lt_add_one (show 0 ≤ 2 * R by linarith)]
  change (unifSiteLaw d L).mean (fun t => if x - t ∈ S then (1 : ℝ) else 0) ≤ _
  rw [translate_mean x (fun z => if z ∈ S then (1 : ℝ) else 0)]
  simp only [Law.mean, unifSiteLaw, ← Finset.mul_sum]
  rw [show (∑ z : Sites d L, if z ∈ S then (1 : ℝ) else 0) = S.card by simp]
  refine (mul_le_mul_of_nonneg_left
    (Nat.cast_le (α := ℝ) |>.mpr (Pair.strip_card d L ⌈2 * R⌉₊)) (by positivity)).trans ?_
  push_cast
  calc
    _ ≤ 1 / (torusSites d L : ℝ) *
        (d.toNat * (2 * (3 * R) * (L : ℝ) ^ (d.toNat - 1))) := by gcongr
    _ = _ := by
      unfold torusSites
      push_cast
      cases d <;> norm_num [Dim.toNat] <;> field_simp <;> ring

theorem mass_loss (d : Dim) (L : ℕ) [NeZero L] (hR : 1 ≤ R) :
    1 - mass d L R ≤ 6 * d.toNat * (R / L) := by
  let x : Sites d L := 0
  have hp : 0 < R := zero_lt_one.trans_le hR
  have h : (unifSiteLaw d L).mean (fun _ => 1) ≤
      (unifSiteLaw d L).mean (fun t => mask R t x ^ 2 + near R t x) := by
    apply Law.mean_le
    intro t _
    unfold near
    split
    · exact le_add_of_nonneg_left (sq_nonneg _)
    · next ht => simp [one_outside hp t x ht]
  rw [Law.mean_const, Law.mean_add, mean_sq] at h
  linarith only [h, near_mean hR x]

/-- Only translations close to a seam at one of the endpoints can contribute. -/
theorem mean_sq_diff (hR : 1 ≤ R) (x : Sites d L) (a : Fin d.toNat) (k : ℕ) :
    (unifSiteLaw d L).mean (fun t =>
      (mask R t (x + Pi.single a (k : ZMod L)) - mask R t x) ^ 2) ≤
        ((k : ℝ) / R) ^ 2 * (12 * d.toNat * (R / L)) := by
  let y := x + Pi.single a (k : ZMod L)
  have hp : 0 < R := zero_lt_one.trans_le hR
  calc
    _ ≤ (unifSiteLaw d L).mean (fun t => ((k : ℝ) / R) ^ 2 *
        (near R t y + near R t x)) := by
      apply Law.mean_le
      intro t _
      by_cases h : mask R t y = mask R t x
      · change (mask R t y - mask R t x) ^ 2 ≤ _
        rw [h, sub_self, sq, zero_mul]
        exact mul_nonneg (sq_nonneg _) (add_nonneg (near_nonneg _ _ _) (near_nonneg _ _ _))
      have hs : 1 ≤ near R t y + near R t x := by
        unfold near
        by_cases hy : y - t ∈ Pair.strip d L ⌈2 * R⌉₊
        · rw [ite_eq_left hy]
          exact le_add_of_nonneg_right (near_nonneg R t x)
        by_cases hx : x - t ∈ Pair.strip d L ⌈2 * R⌉₊
        · rw [ite_eq_left hx]
          exact le_add_of_nonneg_left (near_nonneg R t y)
        exact (h ((one_outside hp t y hy).trans (one_outside hp t x hx).symm)).elim
      exact (sq_le_sq' (abs_le.mp (mask_lipschitz hp t x a k)).1
        (abs_le.mp (mask_lipschitz hp t x a k)).2).trans
        (le_mul_of_one_le_right (sq_nonneg _) hs)
    _ ≤ _ := by
      rw [Law.mean_scale, Law.mean_add]
      exact mul_le_mul_of_nonneg_left (by linarith only [near_mean hR y, near_mean hR x])
        (sq_nonneg _)

/-- The same estimate in lattice units, with the seam probability and
the squared Lipschitz constant combined. -/
theorem mean_sq_diff_le (hR : 1 ≤ R) (x : Sites d L) (a : Fin d.toNat) (k : ℕ) :
    (unifSiteLaw d L).mean (fun t =>
      (mask R t (x + Pi.single a (k : ZMod L)) - mask R t x) ^ 2) ≤
        12 * d.toNat * ((k : ℝ) ^ 2 / (L * R)) := by
  have hp : 0 < R := zero_lt_one.trans_le hR
  refine (mean_sq_diff hR x a k).trans (le_of_eq ?_)
  calc
    _ = 12 * d.toNat * ((k : ℝ) ^ 2 / (L * R)) * (R * R⁻¹) := by
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    _ = _ := by rw [mul_inv_cancel₀ hp.ne', mul_one]

/-! ## Comparison on a single bond -/

/-- The planar threshold sees the original lines. In dimension three
deleting a line can only lower the projected part of the form. -/
theorem truncate_form_le (p : Pair d L) (W : Window) (u : Sites d L → ℝ)
    (hu : ∀ x, u x ∈ Set.Icc (0 : ℝ) 1) (x y : Sites d L) (v : Spinor) :
    (p.truncate u hu).bondForm W x y v ≤ p.bondForm W x y v := by
  by_cases hd : d = .d2
  · have he (z : Sites d L) : (p.truncate u hu).line z = p.line z := by
      simp [Pair.line, hd, Pair.truncate]
    simp only [Pair.bondForm, he, le_refl]
  have hl (z : Sites d L) :
      sq2 ((p.truncate u hu).line z *ᵥ v) ≤ sq2 (p.line z *ᵥ v) := by
    by_cases hz : u z = 0
    · have he : (p.truncate u hu).line z = 0 := by
        simp [Pair.line, hd, Pair.siteP, Pair.truncate, hz]
      rw [he, Matrix.zero_mulVec, show sq2 0 = 0 by simp [sq2]]
      exact sq2_nonneg _
    · have he : (p.truncate u hu).line z = p.line z := by
        simp [Pair.line, hd, Pair.siteP, Pair.truncate, hz]
      rw [he]
  simp only [Pair.bondForm, hd, false_and, ↓reduceIte]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add (hl x) (hl y))
    (div_nonneg (sub_nonneg.mpr W.upper) (by norm_num)))

private theorem sq2_identity (a b : ℝ) (v u : Spinor) :
    sq2 ((a : ℂ) • v - (b : ℂ) • u) =
      sq2 (v - u) * (a * b) + (sq2 v + sq2 u) / 2 * (a - b) ^ 2 +
      (sq2 v - sq2 u) / 2 * (a ^ 2 - b ^ 2) := by
  have h (z w : ℂ) :
      ‖(a : ℂ) * z - (b : ℂ) * w‖ ^ 2 =
        ‖z - w‖ ^ 2 * (a * b) + (‖z‖ ^ 2 + ‖w‖ ^ 2) / 2 * (a - b) ^ 2 +
        (‖z‖ ^ 2 - ‖w‖ ^ 2) / 2 * (a ^ 2 - b ^ 2) := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  simp only [sq2, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, h, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_div]

private theorem form_identity (p : Pair d L) (W : Window) (x y : Sites d L)
    (a b : ℝ) (v u : Spinor) :
    p.bondForm W x y ((a : ℂ) • v - (b : ℂ) • u) =
      p.bondForm W x y (v - u) * (a * b) +
      (p.bondForm W x y v + p.bondForm W x y u) / 2 * (a - b) ^ 2 +
      (p.bondForm W x y v - p.bondForm W x y u) / 2 * (a ^ 2 - b ^ 2) := by
  unfold Pair.bondForm
  split
  · exact sq2_identity a b v u
  · simp only [Matrix.mulVec_sub, Matrix.mulVec_smul, sq2_identity]
    ring

private theorem mean_sub {ι : Type} [Fintype ι] (π : Law ι) (f g : ι → ℝ) :
    π.mean (fun t => f t - g t) = π.mean f - π.mean g := by
  simp only [Law.mean, mul_sub, Finset.sum_sub_distrib]

/-- Polarization after averaging. The coefficient of the difference of the
two endpoint energies cancels because the squared masks have equal means. -/
theorem mean_form (p : Pair d L) (W : Window) (R : ℝ) (x y : Sites d L)
    (v u : Spinor) :
    (unifSiteLaw d L).mean (fun t =>
      p.bondForm W x y ((mask R t y : ℂ) • v - (mask R t x : ℂ) • u)) =
    p.bondForm W x y (v - u) *
      (unifSiteLaw d L).mean (fun t => mask R t y * mask R t x) +
    (p.bondForm W x y v + p.bondForm W x y u) / 2 *
      (unifSiteLaw d L).mean (fun t => (mask R t y - mask R t x) ^ 2) := by
  simp_rw [form_identity]
  rw [Law.mean_add, Law.mean_add, Law.mean_scale, Law.mean_scale, Law.mean_scale,
    mean_sub, mean_sq, mean_sq, sub_self, mul_zero, add_zero]

/-- The translated cutoff, with the physical support reduced at its zeros. -/
abbrev cut (p : Pair d L) (R : ℝ) (t : Sites d L) : Pair d L :=
  p.truncate (mask R t) (mask_mem R t)

private theorem mean_column_le (p : Pair d L) (W : Window) (R : ℝ) (x y : Sites d L)
    (j : Orb d L) :
    (unifSiteLaw d L).mean (fun t =>
      (cut p R t).bondForm W x y ((cut p R t).deltaColumn x y j)) ≤
    p.bondForm W x y (p.deltaColumn x y j) +
      (sq2 (fun i => p.F (y,i) j) + sq2 (fun i => p.F (x,i) j)) / 2 *
        (unifSiteLaw d L).mean (fun t => (mask R t y - mask R t x) ^ 2) := by
  let v : Spinor := fun i => p.F (y,i) j
  let u : Spinor := fun i => p.F (x,i) j
  have hδ (t : Sites d L) : (cut p R t).deltaColumn x y j =
      (mask R t y : ℂ) • v - (mask R t x : ℂ) • u := by
    funext i
    simp [v, u, Pair.deltaColumn, cut, Pair.truncate, Pair.multiplier, Matrix.diagonal_mul]
  have hprod : (unifSiteLaw d L).mean (fun t => mask R t y * mask R t x) ≤ 1 := by
    refine le_trans ?_ ((unifSiteLaw d L).mean_const 1).le
    apply Law.mean_le
    intro t _
    exact (mul_le_of_le_one_right (mask_mem R t y).1 (mask_mem R t x).2).trans
      (mask_mem R t y).2
  have hpos : 0 ≤ p.bondForm W x y (v - u) :=
    (mul_nonneg W.elliptic.le (sq2_nonneg _)).trans (p.bond_bounds W x y _).1
  calc
    _ ≤ (unifSiteLaw d L).mean (fun t =>
        p.bondForm W x y ((mask R t y : ℂ) • v - (mask R t x : ℂ) • u)) := by
      apply Law.mean_le
      intro t _
      rw [hδ]
      exact truncate_form_le p W _ (mask_mem R t) x y _
    _ ≤ _ := by
      rw [mean_form]
      refine add_le_add (mul_le_of_le_one_right hpos hprod)
        (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
          (add_le_add (p.bond_bounds W x y v).2 (p.bond_bounds W x y u).2) (by norm_num)) ?_)
      exact Finset.sum_nonneg fun t _ =>
        mul_nonneg ((unifSiteLaw d L).nonnegative t) (sq_nonneg _)

private def density (p : Pair d L) (x : Sites d L) : ℝ :=
  ∑ i, (p.Γ (x,i) (x,i)).re

private theorem density_nonneg (p : Pair d L) (x : Sites d L) : 0 ≤ density p x :=
  Finset.sum_nonneg fun i _ =>
    (Complex.nonneg_iff.mp (p.positive.diag_nonneg (i := (x,i)))).1

private theorem mean_link_le (p : Pair d L) (W : Window) (hR : 1 ≤ R)
    (x : Sites d L) (a : Fin d.toNat) (k : ℕ) :
    let y := x + Pi.single a (k : ZMod L)
    (unifSiteLaw d L).mean (fun t => (cut p R t).linkCost W x y) ≤
      p.linkCost W x y + (density p y + density p x) / 2 *
        (((k : ℝ) / R) ^ 2 * (12 * d.toNat * (R / L))) := by
  intro y
  unfold Pair.linkCost
  rw [Law.mean_sum]
  refine (Finset.sum_le_sum fun j _ => mean_column_le p W R x y j).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_div, Finset.sum_add_distrib,
    p.row_identity, p.row_identity]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (mean_sq_diff hR x a k)
    (div_nonneg (add_nonneg (density_nonneg p y) (density_nonneg p x)) (by norm_num)))

/-- The squared scale factor in a shift cancels the squared step size. -/
theorem mean_shifted_le (p : Pair d L) (W : Window) (hR : 1 ≤ R)
    (a : Fin d.toNat) (k : ℕ) (hk : 1 ≤ k) :
    (unifSiteLaw d L).mean (fun t =>
      (cut p R t).shifted Finset.univ R ((cut p R t).bondForm W) a k) ≤
    p.shifted Finset.univ R (p.bondForm W) a k +
      12 * d.toNat * (R / L) * p.localTrace Finset.univ := by
  let z : Sites d L := Pi.single a (k : ZMod L)
  have hshift : ∑ x, density p (x + z) = ∑ x, density p x :=
    Equiv.sum_comp (Equiv.addRight z) (density p)
  have hp : 0 < R := zero_lt_one.trans_le hR
  have hk' : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  simp only [Pair.shifted, Finset.mem_univ, ite_true]
  change (unifSiteLaw d L).mean (fun t =>
      (R / k) ^ 2 * ∑ x, (cut p R t).linkCost W x (x + z)) ≤
    (R / k) ^ 2 * (∑ x, p.linkCost W x (x + z)) + _
  rw [Law.mean_scale, Law.mean_sum]
  have hs := Finset.sum_le_sum (s := Finset.univ) fun x _ => mean_link_le p W hR x a k
  refine (mul_le_mul_of_nonneg_left hs (sq_nonneg _)).trans (le_of_eq ?_)
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_div, Finset.sum_add_distrib,
    hshift, mul_add]
  congr 1
  change (R / k) ^ 2 * (((∑ x, density p x) + ∑ x, density p x) / 2 * _) =
    12 * d.toNat * (R / L) * ∑ x, density p x
  field_simp
  ring

/-- Averaged kinetic energy, uniformly over all windows and step sizes. -/
theorem mean_qbar_le (p : Pair d L) (W : Window) (hR : 1 ≤ R) :
    (unifSiteLaw d L).mean (fun t => (cut p R t).qbar W R Finset.univ) ≤
      p.qbar W R Finset.univ +
        12 * (d.toNat : ℝ) ^ 2 * (R / L) * p.localTrace Finset.univ := by
  let A := 12 * d.toNat * (R / L) * p.localTrace Finset.univ
  have ha (a : Fin d.toNat) :
      (unifSiteLaw d L).mean (fun t => scaleAvg W.n W.s
        ((cut p R t).shifted Finset.univ R ((cut p R t).bondForm W) a)) ≤
      scaleAvg W.n W.s (p.shifted Finset.univ R (p.bondForm W) a) + A := by
    let f := fun t : Sites d L => (cut p R t).shifted Finset.univ R ((cut p R t).bondForm W) a
    have hm : (unifSiteLaw d L).mean (fun t => scaleAvg W.n W.s (f t)) =
        scaleAvg W.n W.s (fun k => (unifSiteLaw d L).mean (fun t => f t k)) := by
      unfold scaleAvg
      rw [Law.mean_scale, Law.mean_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Law.mean_scale, Law.mean_sum]
    rw [hm]
    have h := HubbardTexture.scaleAvg_affine W.n W.s W.blocks W.first
      (p.shifted Finset.univ R (p.bondForm W) a) 1 A
    simp only [one_mul] at h
    refine le_trans ?_ h.le
    exact HubbardTexture.scaleAvg_mono W.n W.s fun k hk _ =>
      mean_shifted_le p W hR a k (W.first.trans hk)
  unfold Pair.qbar
  rw [Law.mean_sum]
  refine (Finset.sum_le_sum fun a _ => ha a).trans (le_of_eq ?_)
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  unfold A
  ring

/-! ## The mean torus energy -/

/-- The same common factor multiplies the whole trace. -/
theorem mean_trace_eq (p : Pair d L) (R : ℝ) :
    (unifSiteLaw d L).mean (fun t => (cut p R t).localTrace Finset.univ) =
      mass d L R * p.localTrace Finset.univ := by
  have he (t : Sites d L) :
      (cut p R t).localTrace Finset.univ = ∑ x, density p x * mask R t x ^ 2 := by
    rw [cut, ← OpenPair.trace_eq p t, OpenPair.trace_weighted]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  simp_rw [he]
  rw [Law.mean_sum, Pair.localTrace, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Law.mean_scale, mean_sq]
  exact mul_comm _ _

private theorem trace_nonneg (p : Pair d L) :
    0 ≤ p.localTrace Finset.univ :=
  Finset.sum_nonneg fun x _ => density_nonneg p x

private theorem chemical_le (p : Pair d L) (hR : 1 ≤ R) (hμ : 0 ≤ μ)
    (hκ : R ^ 2 * μ ≤ kappaConst d + 1) :
    R ^ 2 * μ * p.localTrace Finset.univ -
      R ^ 2 * μ * (mass d L R * p.localTrace Finset.univ) ≤
    (kappaConst d + 1) * (6 * d.toNat * (R / L)) * p.localTrace Finset.univ := by
  have hr : 0 < R := zero_lt_one.trans_le hR
  calc
    _ = R ^ 2 * μ * (1 - mass d L R) * p.localTrace Finset.univ := by ring
    _ ≤ R ^ 2 * μ * (6 * d.toNat * (R / L)) * p.localTrace Finset.univ :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (mass_loss d L hR) (by positivity)) (trace_nonneg p)
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hκ (by positivity))
      (trace_nonneg p)

private theorem support_le (p : Pair d L) (hR : 0 < R) (t : Sites d L) :
    exchangeDensity d.toNat * ((cut p R t).Ω.card : ℝ) / R ^ d.toNat ≤
      exchangeDensity d.toNat * (p.Ω.card : ℝ) / R ^ d.toNat := by
  have hsub : (cut p R t).Ω ⊆ p.Ω := Finset.filter_subset _ _
  have ha := HubbardSurface.Sec1.exchangeDensity_pos d
  gcongr

/-- One explicit dimension-only constant in the seam estimate. -/
def cost (d : Dim) : ℝ :=
  12 * (d.toNat : ℝ) ^ 2 + (kappaConst d + 1) * (6 * d.toNat)

theorem cost_pos (d : Dim) : 0 < cost d := by
  have hk := HubbardSurface.Sec1.kappaConst_pos d
  have hd : 0 < d.toNat := by cases d <;> norm_num [Dim.toNat]
  unfold cost
  positivity

/-- The torus part of the cut estimate used in Proposition 5.2.
The support charge decreases for each translation separately. -/
theorem mean_excess_le (p : Pair d L) (W : Window) (hR : 1 ≤ R)
    (hμ : 0 ≤ μ) (hκ : R ^ 2 * μ ≤ kappaConst d + 1) :
    (unifSiteLaw d L).mean (fun t =>
      (p.truncate (mask R t) (mask_mem R t)).excess W R μ Finset.univ) ≤
    p.excess W R μ Finset.univ + cost d * (R / L) * p.localTrace Finset.univ := by
  have hp : 0 < R := zero_lt_one.trans_le hR
  have hs : (unifSiteLaw d L).mean (fun t =>
      exchangeDensity d.toNat * ((cut p R t).Ω.card : ℝ) / R ^ d.toNat) ≤
      exchangeDensity d.toNat * (p.Ω.card : ℝ) / R ^ d.toNat := by
    refine le_trans ?_ ((unifSiteLaw d L).mean_const _).le
    exact Law.mean_le _ fun t _ => support_le p hp t
  change (unifSiteLaw d L).mean (fun t => (cut p R t).excess W R μ Finset.univ) ≤ _
  simp only [Pair.excess, Finset.inter_univ]
  rw [Law.mean_add, mean_sub, Law.mean_scale, mean_trace_eq]
  unfold cost
  linarith only [mean_qbar_le p W hR, chemical_le p hR hμ hκ, hs]

/-- One mask family works simultaneously for all pairs and all windows.
The torus comparison itself needs no upper bound on the window range. -/
theorem exists_mask (d : Dim) (L : ℕ) [NeZero L] (hR : 1 ≤ R) :
    ∃ ξ : Sites d L → Sites d L → ℝ, ∃ hξ : ∀ t x, ξ t x ∈ Set.Icc (0 : ℝ) 1,
      (∀ t, OpenPair.Away t (ξ t) R) ∧
      (∀ t x, (∀ a, 2 * R ≤ (torusDist1D (x a) (t a) : ℝ)) → ξ t x = 1) ∧
      ∀ (p : Pair d L) (W : Window) (μ : ℝ), 0 ≤ μ → R ^ 2 * μ ≤ kappaConst d + 1 →
        (unifSiteLaw d L).mean (fun t =>
          (p.truncate (ξ t) (hξ t)).excess W R μ Finset.univ) ≤
        p.excess W R μ Finset.univ + cost d * (R / L) * p.localTrace Finset.univ := by
  have hp : 0 < R := zero_lt_one.trans_le hR
  exact ⟨mask R, mask_mem R, away hp, fun _ _ => mask_one hp,
    fun p W _ hμ hκ => mean_excess_le p W hR hμ hκ⟩

#print axioms mask_mem
#print axioms away
#print axioms mask_one
#print axioms mask_lipschitz
#print axioms mean_sq
#print axioms mass_loss
#print axioms mean_sq_diff
#print axioms mean_sq_diff_le
#print axioms truncate_form_le
#print axioms mean_form
#print axioms mean_shifted_le
#print axioms mean_qbar_le
#print axioms mean_trace_eq
#print axioms cost_pos
#print axioms mean_excess_le
#print axioms exists_mask

end OneDrop.MeanMask
