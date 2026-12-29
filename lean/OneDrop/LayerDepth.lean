-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.OpenPair
public import OneDrop.ScaleTransfer

/-!
# Proposition 5.2, depth after opening the torus

The metric defining depth is Euclidean in rescaled coordinates. A ball
controls each coordinate separately, so passing to the torus maximum
distance costs only the rounding error of the half-open cells.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OneDrop.LayerDepth

open MeasureTheory HubbardCoexistence OneDrop.Transfer OneDrop.ScaleTransfer
open FixedU (V)
open HubbardRegion (Space)
open HubbardSurface (torusMaxDist)
open WeakExchange (Region away thicken torusDist1D)
open WeakExchange.ShiftBounds (coordDist_intCast_le torusMaxDist_triangle_le torusMaxDist_self_eq)
open OneDrop.OpenPair (rep fold rep_injective)
open scoped Classical ENNReal

variable {d : Dim} {L : ℕ} [NeZero L] {R D w : ℝ}
  {I : Region d L} {t : V d L} {ξ : V d L → ℝ}

/-- Representatives of the interior sites retained with mask exactly one. -/
def seaSites (R w : ℝ) (I : Region d L) (t : V d L) (ξ : V d L → ℝ) :
    Finset (SiteZ d) :=
  ((I ∩ away d (5 * w * R) Iᶜ).filter fun x => ξ x = 1).image (rep t)

/-- Sites of I near at least one cutting plane, with radius in lattice units. -/
def cutSites (r : ℝ) (I : Region d L) (t : V d L) : Region d L :=
  I.filter fun x => ∃ a, (torusDist1D (x a) (t a) : ℝ) ≤ r

omit [NeZero L] in
private lemma compl_nonempty (hR : 0 < R) (A : Region d L) (t : V d L) :
    (cells d R (A.image (rep t)))ᶜ.Nonempty := by
  let u : Space d := WithLp.toLp 2 fun _ => (-1 : ℝ)
  refine ⟨u, fun (hu : siteAt d R u ∈ A.image (rep t)) => ?_⟩
  obtain ⟨x, _, he⟩ := Finset.mem_image.mp hu
  let a := RoundDrop.firstAxis d
  have hn : 0 ≤ (rep t x a : ℝ) := by unfold rep; positivity
  rw [he] at hn
  change 0 ≤ (⌊R * (-1)⌋ : ℝ) at hn
  linarith only [hR, hn, Int.floor_le (R * (-1))]

private lemma floor_bound (hR : 1 ≤ R) {u v : Space d}
    (huv : dist u v < 7 * D + 1) (a : Fin d.toNat) :
    |(siteAt d R u a : ℝ) - (siteAt d R v a : ℝ)| ≤ (7 * D + 2) * R := by
  have hpos : 0 < R := lt_of_lt_of_le zero_lt_one hR
  rw [dist_eq_norm] at huv
  have ha := (PiLp.norm_apply_le (u - v) a).trans_lt huv
  rw [PiLp.sub_apply, Real.norm_eq_abs] at ha
  have hb : |R * (u a - v a)| < R * (7 * D + 1) := by
    rw [abs_mul, abs_of_pos hpos]
    exact mul_lt_mul_of_pos_left ha hpos
  unfold siteAt
  rw [abs_le]
  constructor
  · linarith only [hR, (abs_lt.mp hb).1, Int.lt_floor_add_one (R * u a), Int.floor_le (R * v a)]
  · linarith only [hR, (abs_lt.mp hb).2, Int.lt_floor_add_one (R * v a), Int.floor_le (R * u a)]

private lemma torus_bound {x y : V d L} {r : ℝ} (t : V d L)
    (h : ∀ a, |(rep t x a : ℝ) - (rep t y a : ℝ)| ≤ r) :
    (torusMaxDist x y : ℝ) ≤ r := by
  obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_sup Finset.univ
    ⟨RoundDrop.firstAxis d, Finset.mem_univ _⟩
    (fun i => min (x i - y i).val (L - (x i - y i).val))
  have he : ((rep t x a - rep t y a : ℤ) : ZMod L) = x a - y a := by
    simp [rep]
  have hm := coordDist_intCast_le (L := L) (rep t x a - rep t y a)
  rw [he] at hm
  rw [torusMaxDist, ha]
  refine (Nat.cast_le.mpr hm).trans ?_
  rw [← Int.cast_natCast, ← Int.abs_eq_natAbs, Int.cast_abs, Int.cast_sub]
  exact h a

/-- A nearby lattice site stays in the fundamental cube, with a buffer
of at least 2R at both ends of every coordinate. -/
private lemma inside_cut (hR : 1 ≤ R) {x : V d L} {z : SiteZ d}
    (hcut : ∀ a, (7 * D + 5) * R < (torusDist1D (x a) (t a) : ℝ))
    (hnear : ∀ a, |(rep t x a : ℝ) - (z a : ℝ)| ≤ (7 * D + 2) * R) :
    rep t (fold t z) = z ∧ ∀ a, 2 * R ≤ (torusDist1D (fold t z a) (t a) : ℝ) := by
  have hz (a : Fin d.toNat) : 2 * R ≤ (z a : ℝ) ∧ 2 * R ≤ (L : ℝ) - (z a : ℝ) := by
    have hc := hcut a
    rw [torusDist1D, Nat.cast_min, Nat.cast_sub (ZMod.val_lt _).le, lt_min_iff] at hc
    have ha := hnear a
    rw [rep, Int.cast_natCast, abs_le] at ha
    constructor <;> linarith only [hR, hc.1, hc.2, ha.1, ha.2]
  have he : rep t (fold t z) = z := by
    funext a
    have hl : 0 ≤ z a := by
      exact_mod_cast (show 0 ≤ (z a : ℝ) by linarith only [hR, (hz a).1])
    have hu : z a < (L : ℤ) := by
      exact_mod_cast (show (z a : ℝ) < L by linarith only [hR, (hz a).2])
    rw [rep, fold, add_sub_cancel_right, ZMod.val_intCast, Int.emod_eq_of_lt hl hu]
  refine ⟨he, fun a => ?_⟩
  rw [torusDist1D, Nat.cast_min, Nat.cast_sub (ZMod.val_lt _).le, le_min_iff]
  have ha := hz a
  rw [← he] at ha
  simpa only [rep, Int.cast_natCast] using ha

private lemma near_mem_sea (hR : 1 ≤ R) (hw : 1 ≤ w)
    (hξ : ∀ x, (∀ a, 2 * R ≤ (torusDist1D (x a) (t a) : ℝ)) → ξ x = 1)
    {x : V d L} {z : SiteZ d}
    (hb : ∀ y ∈ Iᶜ, (7 * D + 5 * w + 4) * R < (torusMaxDist x y : ℝ))
    (hc : ∀ a, (7 * D + 5) * R < (torusDist1D (x a) (t a) : ℝ))
    (hn : ∀ a, |(rep t x a : ℝ) - (z a : ℝ)| ≤ (7 * D + 2) * R) :
    z ∈ seaSites R w I t ξ := by
  obtain ⟨he, hcut⟩ := inside_cut hR hc hn
  have hd : (torusMaxDist x (fold t z) : ℝ) ≤ (7 * D + 2) * R := by
    apply torus_bound t
    rw [he]
    exact hn
  have hfar : ∀ y ∈ Iᶜ, 5 * w * R ≤ (torusMaxDist (fold t z) y : ℝ) := by
    intro y hy
    have ht := Nat.cast_le (α := ℝ) |>.mpr
      (torusMaxDist_triangle_le (d := d) x (fold t z) y)
    rw [Nat.cast_add] at ht
    linarith only [ht, hd, hb y hy, hR]
  have hi : fold t z ∈ I := by
    by_contra h
    have hf := hfar _ (Finset.mem_compl.mpr h)
    rw [torusMaxDist_self_eq (d := d), Nat.cast_zero] at hf
    exact (by positivity : 0 < 5 * w * R).not_ge hf
  exact Finset.mem_image.mpr ⟨fold t z, Finset.mem_filter.mpr
    ⟨Finset.mem_inter.mpr ⟨hi, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfar⟩⟩,
      hξ _ hcut⟩, he⟩

/-- The two possible causes of small continuum depth in the lifted region.
The extra unit of ball radius handles the closed threshold at 7D without
assuming that the infimum on the complement is attained. -/
theorem shallow_site (hR : 1 ≤ R) (hw : 1 ≤ w)
    (hξ : ∀ x, (∀ a, 2 * R ≤ (torusDist1D (x a) (t a) : ℝ)) → ξ x = 1)
    {u : Space d} (hu : u ∈ cells d R (I.image (rep t)))
    (hd : depth R (seaSites R w I t ξ) u ≤ 7 * D) :
    ∃ x ∈ I, rep t x = siteAt d R u ∧
      ((∃ y ∈ Iᶜ, (torusMaxDist x y : ℝ) ≤ (7 * D + 5 * w + 4) * R) ∨
       ∃ a, (torusDist1D (x a) (t a) : ℝ) ≤ (7 * D + 5) * R) := by
  change siteAt d R u ∈ I.image (rep t) at hu
  obtain ⟨x, hx, he⟩ := Finset.mem_image.mp hu
  refine ⟨x, hx, he, ?_⟩
  by_contra! hn
  have hbig : 7 * D + 1 ≤ depth R (seaSites R w I t ξ) u := by
    have hout : (cells d R (seaSites R w I t ξ))ᶜ.Nonempty :=
      compl_nonempty (zero_lt_one.trans_le hR) _ t
    apply (Metric.le_infDist hout).mpr
    intro v hv
    by_contra! huv
    apply hv
    apply near_mem_sea hR hw hξ hn.1 hn.2
    rw [he]
    exact floor_bound hR huv
  linarith only [hd, hbig]

private lemma image_volume (hR : 0 < R) (A : Region d L) (t : V d L) :
    volume.real (cells d R (A.image (rep t))) = WeakExchange.vol d R A := by
  rw [Measure.real, cells_volume hR, Finset.card_image_of_injective _ (rep_injective t),
    ENNReal.toReal_ofReal (by positivity)]
  rfl

/-- Split the shallow part of the opened region between the inner
boundary layer and the layer at the cut. The bounds use site volumes. -/
theorem shallow_volume_le (hR : 1 ≤ R) (hw : 1 ≤ w)
    (hξ : ∀ x : V d L, (∀ a, 2 * R ≤ (torusDist1D (x a) (t a) : ℝ)) → ξ x = 1) :
    volume.real {u ∈ cells d R (I.image (rep t)) | depth R (seaSites R w I t ξ) u ≤ 7 * D} ≤
      WeakExchange.vol d R (I ∩ thicken d ((7 * D + 5 * w + 4) * R) Iᶜ) +
      WeakExchange.vol d R (cutSites ((7 * D + 5) * R) I t) := by
  let B := I ∩ thicken d ((7 * D + 5 * w + 4) * R) Iᶜ
  let C := cutSites ((7 * D + 5) * R) I t
  have hsub : {u ∈ cells d R (I.image (rep t)) | depth R (seaSites R w I t ξ) u ≤ 7 * D} ⊆
      cells d R (B.image (rep t)) ∪ cells d R (C.image (rep t)) := by
    intro u hu
    obtain ⟨x, hx, he, hb | hc⟩ := shallow_site hR hw hξ hu.1 hu.2
    · exact Or.inl (Finset.mem_image.mpr ⟨x, Finset.mem_inter.mpr
        ⟨hx, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩⟩, he⟩)
    · exact Or.inr (Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, hc⟩, he⟩)
  have hr : 0 < R := zero_lt_one.trans_le hR
  have hfin := (measure_union_lt_top (cells_finite hr (B.image (rep t))).lt_top
    (cells_finite hr (C.image (rep t))).lt_top).ne
  refine (measureReal_mono hsub hfin).trans ((measureReal_union_le _ _).trans_eq ?_)
  rw [image_volume hr, image_volume hr]

/-- Positive depth forces membership in a sea cell, hence in lifted I.
There is no contribution from the exterior of I or from the energy. -/
theorem V₁_le (hR : 1 ≤ R) (hD : 0 < D) (hw : 1 ≤ w)
    (hξ : ∀ x : V d L, (∀ a, 2 * R ≤ (torusDist1D (x a) (t a) : ℝ)) → ξ x = 1) :
    V₁ R D (seaSites R w I t ξ) ≤
      WeakExchange.vol d R (I ∩ thicken d ((7 * D + 5 * w + 4) * R) Iᶜ) +
      WeakExchange.vol d R (cutSites ((7 * D + 5) * R) I t) := by
  unfold V₁
  refine (measureReal_mono ?_ ?_).trans (shallow_volume_le (I := I) (D := D) hR hw hξ)
  · intro u hu
    have hs : u ∈ cells d R (seaSites R w I t ξ) := by
      by_contra hn
      have hd : D ≤ Metric.infDist u (cells d R (seaSites R w I t ξ))ᶜ := hu.1
      rw [Metric.infDist_zero_of_mem (show u ∈ (cells d R (seaSites R w I t ξ))ᶜ from hn)] at hd
      exact hD.not_ge hd
    change siteAt d R u ∈ seaSites R w I t ξ at hs
    obtain ⟨x, hx, he⟩ := Finset.mem_image.mp hs
    exact ⟨Finset.mem_image.mpr ⟨x, (Finset.mem_inter.mp (Finset.mem_filter.mp hx).1).1, he⟩,
      hu.2⟩
  · exact measure_ne_top_of_subset (fun _ hu => hu.1)
      (cells_finite (zero_lt_one.trans_le hR) (I.image (rep t)))

/-- For the shallow part of Ω, only the portion outside the lifted I
has to be added to the two layers. No inclusion between Ω and I is needed. -/
theorem V₀_le (hR : 1 ≤ R) (hw : 1 ≤ w)
    (hξ : ∀ x : V d L, (∀ a, 2 * R ≤ (torusDist1D (x a) (t a) : ℝ)) → ξ x = 1)
    (Ω : Finset (SiteZ d)) (T : ℝ) :
    V₀ R D T Ω (seaSites R w I t ξ) ≤
      WeakExchange.vol d R (I ∩ thicken d ((7 * D + 5 * w + 4) * R) Iᶜ) +
      WeakExchange.vol d R (cutSites ((7 * D + 5) * R) I t) +
      volume.real (cells d R Ω \ cells d R (I.image (rep t))) + max T 0 := by
  let A := {u ∈ cells d R (I.image (rep t)) | depth R (seaSites R w I t ξ) u ≤ 7 * D}
  let E := cells d R Ω \ cells d R (I.image (rep t))
  have hs : {u ∈ cells d R Ω | depth R (seaSites R w I t ξ) u ≤ 7 * D} ⊆ A ∪ E := by
    intro u hu
    by_cases hi : u ∈ cells d R (I.image (rep t))
    · exact Or.inl ⟨hi, hu.2⟩
    · exact Or.inr ⟨hu.1, hi⟩
  have hr : 0 < R := zero_lt_one.trans_le hR
  have ha : volume A ≠ ⊤ :=
    measure_ne_top_of_subset (fun _ h => h.1) (cells_finite hr (I.image (rep t)))
  have he : volume E ≠ ⊤ := measure_ne_top_of_subset (fun _ h => h.1) (cells_finite hr Ω)
  have hf := (measure_union_lt_top ha.lt_top he.lt_top).ne
  exact add_le_add ((measureReal_mono hs hf).trans ((measureReal_union_le _ _).trans
    (add_le_add (shallow_volume_le (I := I) (D := D) hR hw hξ) le_rfl))) le_rfl

/-- The same bound with the exterior volume written as a rescaled site count. -/
theorem V₀_le_card (hR : 1 ≤ R) (hw : 1 ≤ w)
    (hξ : ∀ x : V d L, (∀ a, 2 * R ≤ (torusDist1D (x a) (t a) : ℝ)) → ξ x = 1)
    (Ω : Finset (SiteZ d)) (T : ℝ) :
    V₀ R D T Ω (seaSites R w I t ξ) ≤
      WeakExchange.vol d R (I ∩ thicken d ((7 * D + 5 * w + 4) * R) Iᶜ) +
      WeakExchange.vol d R (cutSites ((7 * D + 5) * R) I t) +
      ((Ω \ I.image (rep t)).card : ℝ) / R ^ d.toNat + max T 0 := by
  have he : cells d R Ω \ cells d R (I.image (rep t)) =
      cells d R (Ω \ I.image (rep t)) := by
    ext u
    simp [cells]
  have hr : 0 < R := zero_lt_one.trans_le hR
  have h := V₀_le (I := I) (D := D) hR hw hξ Ω T
  rw [he, Measure.real, cells_volume hr, ENNReal.toReal_ofReal (by positivity)] at h
  exact h

/-- Both radii fit the common 20DR scale for counting sites. -/
theorem radii_le (hR : 1 ≤ R) (hD : 10 ≤ D) (hwD : w ≤ D) :
    (7 * D + 5 * w + 4) * R ≤ 20 * D * R ∧ (7 * D + 5) * R ≤ 20 * D * R := by
  constructor <;> apply mul_le_mul_of_nonneg_right _ (zero_le_one.trans hR) <;> linarith


end OneDrop.LayerDepth

#print axioms OneDrop.LayerDepth.shallow_site
#print axioms OneDrop.LayerDepth.shallow_volume_le
#print axioms OneDrop.LayerDepth.V₁_le
#print axioms OneDrop.LayerDepth.V₀_le
#print axioms OneDrop.LayerDepth.V₀_le_card
#print axioms OneDrop.LayerDepth.radii_le
