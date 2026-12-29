-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.CollarMass
public import OneDrop.OpenPair
public import OneDrop.Pairs
import WeakExchange.SurfaceGeometryProb
import Mathlib

/-!
# Proposition 5.2, the two discrete volume estimates

Keep the region fixed while drawing the origin of the opened period.
The corner of a site is the lower endpoint in `Pairs.Trial.cutFull`.
All sets below are finite sets of torus sites, with volume in rescaled units.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OneDrop.SeamVolume

open HubbardCoexistence HubbardFerro
open FixedU (V)
open WeakExchange (Law Region ThickBoxes boundary thicken torusDist1D)
open WeakExchange.Outside (unifSiteLaw)
open WeakExchange.Geometry (uniformProb uniformProb_pi_coord)
open scoped Classical

variable {d : Dim} {L q : ℕ} {I : Region d L} {R D w : ℝ}

/-- A corner is within m lattice steps of either end in at least one coordinate. -/
def CornerNear (m : ℕ) (t x : V d L) : Prop :=
  ∃ j : Fin d.toNat, ((x - t) j).val ≤ m ∨ L - m ≤ ((x - t) j).val

theorem cornerNear_iff_rep (m : ℕ) (t x : V d L) :
    CornerNear m t x ↔ ∃ j, OpenPair.rep t x j ≤ (m : ℤ) ∨
      (L : ℤ) - m ≤ OpenPair.rep t x j := by
  unfold CornerNear
  apply exists_congr
  intro j
  simp only [OpenPair.rep, Pi.sub_apply]
  omega

theorem cornerNear_iff_dist (m : ℕ) (t x : V d L) :
    CornerNear m t x ↔ ∃ j, torusDist1D (x j) (t j) ≤ m := by
  unfold CornerNear
  apply exists_congr
  intro j
  simp only [torusDist1D, Pi.sub_apply]
  omega

/-- The contribution from the cutting planes, including both endpoints. -/
def seam (I : Region d L) (m : ℕ) (t : V d L) : Region d L :=
  I.filter (CornerNear m t)

@[simp] theorem mem_seam {m : ℕ} {t x : V d L} :
    x ∈ seam I m t ↔ x ∈ I ∧ CornerNear m t x :=
  Finset.mem_filter

variable [NeZero L]

/- The two intervals can overlap, including when m is larger than L. -/
private lemma coord_prob_le (m : ℕ) (z : ZMod L) :
    uniformProb (ZMod L) (fun a => (z - a).val ≤ m ∨ L - m ≤ (z - a).val) ≤
      2 * ((m : ℝ) + 1) / L := by
  let S := Finset.univ.filter fun a : ZMod L => (z - a).val ≤ m ∨ L - m ≤ (z - a).val
  let f := fun a : ZMod L => (z - a).val
  have hf : Function.Injective f := by
    intro a b h
    exact sub_right_injective (ZMod.val_injective L h)
  have hs : S.image f ⊆ Finset.range (m + 1) ∪ Finset.Ico (L - m) L := by
    intro k hk
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hk
    apply Finset.mem_union.mpr
    rcases (Finset.mem_filter.mp ha).2 with hlo | hhi
    · exact Or.inl (Finset.mem_range.mpr (Nat.lt_succ_of_le hlo))
    · exact Or.inr (Finset.mem_Ico.mpr ⟨hhi, ZMod.val_lt _⟩)
  have hc : S.card ≤ 2 * (m + 1) := by
    rw [← Finset.card_image_of_injective S hf]
    refine (Finset.card_le_card hs).trans ((Finset.card_union_le _ _).trans ?_)
    rw [Finset.card_range, Nat.card_Ico]
    omega
  unfold uniformProb
  rw [ZMod.card]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hc) (Nat.cast_nonneg L)

private lemma mean_indicator_eq (P : V d L → Prop) [DecidablePred P] :
    (unifSiteLaw d L).mean (fun t => if P t then (1 : ℝ) else 0) =
      uniformProb (V d L) P := by
  rw [WeakExchange.Geometry.uniformProb_eq_expect_ite]
  unfold Law.mean unifSiteLaw WeakExchange.Geometry.uniformExpect
  dsimp only
  rw [← Finset.mul_sum, Phys.card_site, torusSites, one_div, div_eq_inv_mul]

private lemma mean_some_coord_le (P : Fin d.toNat → ZMod L → Prop)
    [∀ j, DecidablePred (P j)] (H : V d L → Prop) [DecidablePred H]
    (h : ∀ t, H t → ∃ j, P j (t j)) :
    (unifSiteLaw d L).mean (fun t => if H t then (1 : ℝ) else 0) ≤
      ∑ j, uniformProb (ZMod L) (P j) := by
  let f (j : Fin d.toNat) (t : V d L) := if P j (t j) then (1 : ℝ) else 0
  have hp (t : V d L) (i : Fin d.toNat) : 0 ≤ f i t := by
    unfold f
    split <;> norm_num
  calc
    _ ≤ (unifSiteLaw d L).mean (fun t => ∑ j, f j t) := by
      refine Law.mean_le _ fun t _ => ?_
      split
      · rename_i ht
        obtain ⟨j, hj⟩ := h t ht
        have he : (1 : ℝ) = f j t := (ite_eq_left hj).symm
        exact he.trans_le (Finset.single_le_sum (fun i _ => hp t i) (Finset.mem_univ j))
      · exact Finset.sum_nonneg (fun i _ => hp t i)
    _ = _ := by
      rw [Law.mean_sum _ Finset.univ f]
      refine Finset.sum_congr rfl fun j _ => ?_
      exact (mean_indicator_eq (fun t : V d L => P j (t j))).trans (uniformProb_pi_coord j (P j))

/-- A fixed site under the actual uniform cut law. -/
theorem mean_cornerNear_le (m : ℕ) (x : V d L) :
    (unifSiteLaw d L).mean (fun t => if CornerNear m t x then (1 : ℝ) else 0) ≤
      2 * (d.toNat : ℝ) * (m + 1 : ℝ) / L := by
  refine (mean_some_coord_le (d := d) (L := L)
    (fun (j : Fin d.toNat) (a : ZMod L) => (x j - a).val ≤ m ∨ L - m ≤ (x j - a).val)
    (fun t => CornerNear m t x) (fun _ h => h)).trans ?_
  calc
    _ ≤ ∑ _j : Fin d.toNat, 2 * ((m : ℝ) + 1) / L :=
      Finset.sum_le_sum fun j _ => coord_prob_le m (x j)
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring

/-- Mean rescaled volume of the seam for any width and any fixed region. -/
theorem mean_seam_le (I : Region d L) (m : ℕ) (hR : 0 < R) :
    (unifSiteLaw d L).mean (fun t => WeakExchange.vol d R (seam I m t)) ≤
      2 * (d.toNat : ℝ) * (m + 1 : ℝ) / L * WeakExchange.vol d R I := by
  let f (x t : V d L) : ℝ := if CornerNear m t x then 1 else 0
  have he : (fun t => WeakExchange.vol d R (seam I m t)) =
      fun t => (R ^ d.toNat)⁻¹ * ∑ x ∈ I, f x t := by
    funext t
    unfold WeakExchange.vol seam f
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, div_eq_inv_mul]
  rw [he, Law.mean_scale, Law.mean_sum _ I f]
  calc
    _ ≤ (R ^ d.toNat)⁻¹ * ∑ _x ∈ I, 2 * (d.toNat : ℝ) * (m + 1 : ℝ) / L :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => mean_cornerNear_le m x)
        (by positivity)
    _ = _ := by
      rw [Finset.sum_const, nsmul_eq_mul, WeakExchange.vol]
      ring

/-- At the width used in Proposition 5.2 the two rounding errors cost
at most two lattice spacings. -/
theorem mean_seam_ceil_le (I : Region d L) (hD : 10 ≤ D) (hR : 1 ≤ R) :
    (unifSiteLaw d L).mean (fun t =>
      WeakExchange.vol d R (seam I ⌈(7 * D + 5) * R⌉₊ t)) ≤
      16 * (d.toNat : ℝ) * D * (WeakExchange.vol d R I / (L / R)) := by
  have hRp : 0 < R := by linarith
  have hDp : 0 < D := by linarith
  have hm : (⌈(7 * D + 5) * R⌉₊ : ℝ) + 1 ≤ 8 * D * R := by
    have h := Nat.ceil_lt_add_one (show 0 ≤ (7 * D + 5) * R by positivity)
    linarith only [h, hR, mul_le_mul_of_nonneg_right hD hRp.le]
  refine (mean_seam_le I _ hRp).trans ?_
  have hv : 0 ≤ WeakExchange.vol d R I := by unfold WeakExchange.vol; positivity
  calc
    _ ≤ 2 * (d.toNat : ℝ) * (8 * D * R) / L * WeakExchange.vol d R I := by
      gcongr
    _ = _ := by rw [div_div_eq_mul_div]; ring

/-- Closed inner layer of rescaled depth a. An exterior site must witness
membership, so the layer vanishes when the whole torus belongs to I. -/
def layer (I : Region d L) (R a : ℝ) : Region d L :=
  I ∩ thicken d (a * R) Iᶜ

/-- Only the thickness of the complement is needed to count the inner layer. -/
theorem vol_layer_le (hIc : ThickBoxes d q Iᶜ) (hD : 10 ≤ D) (hw : w ≤ D)
    (hR : 1 ≤ R) (hs : 100 * (7 * D + 5 * w) ≤ (q : ℝ) / R) :
    WeakExchange.vol d R (layer I R (7 * D + 5 * w)) ≤
      24 * (5 : ℝ) ^ d.toNat * D * ((boundary d L I).card / R ^ (d.toNat - 1)) := by
  have hRp : 0 < R := by linarith
  have hDp : 0 < D := by linarith
  rcases (layer I R (7 * D + 5 * w)).eq_empty_or_nonempty with he | ⟨x, hx⟩
  · rw [he, WeakExchange.vol, Finset.card_empty, Nat.cast_zero, zero_div]
    positivity
  obtain ⟨y, _, hxy⟩ := (Finset.mem_filter.mp (Finset.mem_inter.mp hx).2).2
  have ht : 0 ≤ (7 * D + 5 * w) * R := (Nat.cast_nonneg _).trans hxy
  have hf := Nat.floor_le ht
  have hq : 4 * ⌊(7 * D + 5 * w) * R⌋₊ ≤ q := by
    have h : 4 * (⌊(7 * D + 5 * w) * R⌋₊ : ℝ) ≤ q := by
      linarith only [hf, ht, (le_div_iff₀ hRp).mp hs]
    exact_mod_cast h
  have hm : (⌊(7 * D + 5 * w) * R⌋₊ : ℝ) ≤ 12 * D * R :=
    hf.trans (mul_le_mul_of_nonneg_right (by linarith only [hw]) hRp.le)
  have hc := CollarMass.card_inner_thicken hIc ht hq
  have hp : R ^ d.toNat = R ^ (d.toNat - 1) * R := by
    rw [← pow_succ, Nat.sub_add_cancel (WeakExchange.Whitney.dim_toNat_pos d)]
  unfold WeakExchange.vol layer
  calc
    _ ≤ 2 * (5 : ℝ) ^ d.toNat * (⌊(7 * D + 5 * w) * R⌋₊ : ℝ) *
        (boundary d L I).card / R ^ d.toNat :=
      div_le_div_of_nonneg_right (by exact_mod_cast hc) (by positivity)
    _ ≤ 2 * (5 : ℝ) ^ d.toNat * (12 * D * R) * (boundary d L I).card / R ^ d.toNat := by
      gcongr
    _ = _ := by
      rw [hp]
      field_simp
      ring

/-- The sum used in the transfer estimate, before removing any double counting. -/
theorem mean_layer_add_seam_le (hIc : ThickBoxes d q Iᶜ) (hD : 10 ≤ D) (hw : w ≤ D)
    (hR : 1 ≤ R) (hs : 100 * (7 * D + 5 * w) ≤ (q : ℝ) / R) :
    (unifSiteLaw d L).mean (fun t =>
      WeakExchange.vol d R (layer I R (7 * D + 5 * w)) +
      WeakExchange.vol d R (seam I ⌈(7 * D + 5) * R⌉₊ t)) ≤
      24 * (5 : ℝ) ^ d.toNat * D * ((boundary d L I).card / R ^ (d.toNat - 1) +
        WeakExchange.vol d R I / (L / R)) := by
  rw [Law.mean_add, Law.mean_const, mul_add]
  refine add_le_add (vol_layer_le hIc hD hw hR hs) ((mean_seam_ceil_le I hD hR).trans ?_)
  have hc : 16 * (d.toNat : ℝ) ≤ 24 * (5 : ℝ) ^ d.toNat := by
    cases d <;> norm_num [Dim.toNat]
  have hRp : 0 < R := by linarith
  have hDp : 0 < D := by linarith
  unfold WeakExchange.vol
  gcongr

/-- The volume of sites in either layer, averaged at fixed I. -/
theorem mean_union_le (hIc : ThickBoxes d q Iᶜ) (hD : 10 ≤ D) (hw : w ≤ D)
    (hR : 1 ≤ R) (hs : 100 * (7 * D + 5 * w) ≤ (q : ℝ) / R) :
    (unifSiteLaw d L).mean (fun t => WeakExchange.vol d R
      (layer I R (7 * D + 5 * w) ∪ seam I ⌈(7 * D + 5) * R⌉₊ t)) ≤
      24 * (5 : ℝ) ^ d.toNat * D * ((boundary d L I).card / R ^ (d.toNat - 1) +
        WeakExchange.vol d R I / (L / R)) := by
  refine le_trans ((unifSiteLaw d L).mean_le ?_) (mean_layer_add_seam_le hIc hD hw hR hs)
  intro t _
  have hRp : 0 < R := by linarith
  unfold WeakExchange.vol
  rw [← add_div, ← Nat.cast_add]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_union_le _ _)) (by positivity)

/-- At level zero the multiplier is one. The two thickness hypotheses
are those of Proposition 3.4(b), of which only the second is needed. -/
theorem mean_union_le_of_scale (G : ExactHubbard.Layout d L) {U : ℝ}
    (_hI : ThickBoxes d G.q I) (hIc : ThickBoxes d G.q Iᶜ)
    (hD : 10 ≤ D) (hw : w ≤ D) (hR : 1 ≤ polaronR d U)
    (hs : 100 * (7 * D + 5 * w) ≤ G.scale U 0) :
    let R := polaronR d U
    (unifSiteLaw d L).mean (fun t => WeakExchange.vol d R
      (layer I R (7 * D + 5 * w) ∪ seam I ⌈(7 * D + 5) * R⌉₊ t)) ≤
      24 * (5 : ℝ) ^ d.toNat * D * ((boundary d L I).card / R ^ (d.toNat - 1) +
        WeakExchange.vol d R I / (L / R)) := by
  simp only [ExactHubbard.Layout.scale, ExactHubbard.Layout.sideAt, G.base, one_mul] at hs
  exact mean_union_le hIc hD hw hR hs

/-- The uniform-cut estimate with the base scale and boundary area from
`Pairs.Trial` and the two thickness hypotheses from `Pairs.Experiment.pairBounds`. -/
theorem trial_mean_union_le (A : Pairs.Trial d L) (hI : ThickBoxes d A.G.q I)
    (hIc : ThickBoxes d A.G.q Iᶜ) (hD : 10 ≤ D) (hw : A.par.w ≤ D)
    (hR : 1 ≤ A.R) (hs : 100 * (7 * D + 5 * A.par.w) ≤ A.s₁) :
    (unifSiteLaw d L).mean (fun t => WeakExchange.vol d A.R
      (layer I A.R (7 * D + 5 * A.par.w) ∪ seam I ⌈(7 * D + 5) * A.R⌉₊ t)) ≤
      24 * (5 : ℝ) ^ d.toNat * D * (A.area I + WeakExchange.vol d A.R I / (L / A.R)) := by
  exact mean_union_le_of_scale A.G (U := A.U) hI hIc hD hw hR hs

#print axioms cornerNear_iff_rep
#print axioms cornerNear_iff_dist
#print axioms mem_seam
#print axioms mean_cornerNear_le
#print axioms mean_seam_le
#print axioms mean_seam_ceil_le
#print axioms vol_layer_le
#print axioms mean_layer_add_seam_le
#print axioms mean_union_le
#print axioms mean_union_le_of_scale
#print axioms trial_mean_union_le

end OneDrop.SeamVolume
