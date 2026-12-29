-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.ActualSea
public import OneDrop.LayerDepth
public import OneDrop.SeamVolume

/-!
# Proposition 5.2(b), the opened pair and the full cubes

Outside the interior the mask can only discard sites. Inside the interior,
the collar fills every site away from the boundary, and the mask preserves
each such site away from the cut. These comparisons hold for each cut.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OneDrop.SetDeficit

open MeasureTheory HubbardCoexistence OneDrop.Transfer OneDrop.ScaleTransfer
open FixedU (V)
open HubbardSurface (torusMaxDist)
open WeakExchange (Pair Region away thicken torusDist1D)
open OneDrop.OpenPair (lines mem_lines rep)
open OneDrop.LayerDepth (cutSites)
open scoped Classical ENNReal

variable {d : Dim} {L : ℕ} [NeZero L]

/-- Removing the zero mask and opening the period cannot create an exterior site. -/
theorem lines_sdiff_card_le (Q : Pair d L) (I : Region d L) (t : V d L) (ξ : V d L → ℝ) :
    ((lines Q t ξ).Ω \ I.image (rep t)).card ≤ (Q.Ω \ I).card := by
  have hs : (lines Q t ξ).Ω \ I.image (rep t) ⊆ (Q.Ω \ I).image (rep t) := by
    intro z hz
    obtain ⟨hz, hn⟩ := Finset.mem_sdiff.mp hz
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
    exact Finset.mem_image.mpr ⟨x, Finset.mem_sdiff.mpr
      ⟨(Finset.mem_filter.mp hx).1, fun hi => hn (Finset.mem_image_of_mem _ hi)⟩, rfl⟩
  exact (Finset.card_le_card hs).trans Finset.card_image_le

/-- Exact equality on the half-open faces, including the faces of the cut. -/
theorem cutFull_eq_cells (A : Pairs.Trial d L) (s : A.G.Record) (t : V d L) :
    A.cutFull s t = cells d A.R ((A.full s).image (rep t)) := by
  ext y
  have he (x : V d L) : rep t x = siteAt d A.R y ↔
      ∀ j, A.R * y j ∈ Set.Ico (((x - t) j).val : ℝ) ((((x - t) j).val : ℝ) + 1) := by
    rw [eq_comm]
    simp only [siteAt, rep, funext_iff, Int.floor_eq_iff, Int.cast_natCast,
      Pi.sub_apply, Set.mem_Ico]
  simp only [Pairs.Trial.cutFull, cells, Set.mem_ofPred_eq, Finset.mem_image, he]

variable {A : Pairs.Trial d L} {f : FixedU.Vec d L} {E : Pairs.Experiment A f}
  {s : A.Leaf f} {ω : E.Outcome s} {Q : Pair d L} {t : V d L} {ξ : V d L → ℝ}

/-- A lost interior site belongs to the inner layer or to a strip at the cut. -/
private theorem missing_site {b c : ℝ} (hR : 0 < A.R) (hQ : E.isCollar s ω Q)
    (hb : 5 * A.par.w ≤ b) (hc : 2 ≤ c)
    (hξ : ∀ x, (∀ j, 2 * A.R ≤ (torusDist1D (x j) (t j) : ℝ)) → ξ x = 1)
    {x : V d L} (hx : x ∈ ω.I) (hn : rep t x ∉ (lines Q t ξ).Ω) :
    x ∈ SeamVolume.layer ω.I A.R b ∨ x ∈ cutSites (c * A.R) ω.I t := by
  by_cases hb' : ∃ y ∈ ω.Iᶜ, (torusMaxDist x y : ℝ) ≤ b * A.R
  · exact Or.inl (Finset.mem_inter.mpr ⟨hx, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb'⟩⟩)
  have hfar : x ∈ away d (5 * A.par.w * A.R) ω.Iᶜ := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun y hy => ?_⟩
    exact (mul_le_mul_of_nonneg_right hb hR.le).trans
      (le_of_not_ge fun h => hb' ⟨y, hy, h⟩)
  obtain ⟨C, hΩ, hχ, _⟩ := hQ
  have hxQ := (CollarSea.siteP_away C hΩ hχ hfar).1
  right
  refine Finset.mem_filter.mpr ⟨hx, ?_⟩
  by_contra! hcut
  have hone := hξ x fun j => (mul_le_mul_of_nonneg_right hc hR.le).trans (hcut j).le
  exact hn ((mem_lines Q t ξ x).mpr ⟨hxQ, hone ▸ one_ne_zero⟩)

/-- The site comparison allows any two rescaled widths covering the collar
and the mask. In particular it also applies at the widths of SeamVolume. -/
theorem symmDiff_le_of_radii {b c : ℝ} (hR : 0 < A.R) (hQ : E.isCollar s ω Q)
    (hI : ω.I ⊆ A.full s.val) (hb : 5 * A.par.w ≤ b) (hc : 2 ≤ c)
    (hξ : ∀ x, (∀ j, 2 * A.R ≤ (torusDist1D (x j) (t j) : ℝ)) → ξ x = 1) :
    volume.real (symmDiff (cells d A.R (lines Q t ξ).Ω) (A.cutFull s.val t)) ≤
      WeakExchange.vol d A.R (Q.Ω \ ω.I) + WeakExchange.vol d A.R (A.full s.val \ ω.I) +
      WeakExchange.vol d A.R (SeamVolume.layer ω.I A.R b) +
      WeakExchange.vol d A.R (cutSites (c * A.R) ω.I t) := by
  let P := (lines Q t ξ).Ω \ ω.I.image (rep t)
  let F := A.full s.val \ ω.I
  let B := SeamVolume.layer ω.I A.R b
  let C := cutSites (c * A.R) ω.I t
  let U := P ∪ F.image (rep t) ∪ B.image (rep t) ∪ C.image (rep t)
  rw [cutFull_eq_cells]
  have hs : symmDiff (cells d A.R (lines Q t ξ).Ω)
      (cells d A.R ((A.full s.val).image (rep t))) ⊆ cells d A.R U := by
    intro u hu
    change siteAt d A.R u ∈ U
    simp only [U, Finset.mem_union]
    rcases Set.mem_symmDiff.mp hu with ⟨hu, hn⟩ | ⟨hu, hn⟩
    · exact Or.inl (Or.inl (Or.inl (Finset.mem_sdiff.mpr
        ⟨hu, fun h => hn (Finset.image_mono (rep t) hI h)⟩)))
    · change siteAt d A.R u ∈ (A.full s.val).image (rep t) at hu
      obtain ⟨x, hx, he⟩ := Finset.mem_image.mp hu
      by_cases hi : x ∈ ω.I
      · have hn' : rep t x ∉ (lines Q t ξ).Ω := by rw [he]; exact hn
        rcases missing_site hR hQ hb hc hξ hi hn' with h | h
        · exact Or.inl (Or.inr (Finset.mem_image.mpr ⟨x, h, he⟩))
        · exact Or.inr (Finset.mem_image.mpr ⟨x, h, he⟩)
      · exact Or.inl (Or.inl (Or.inr (Finset.mem_image.mpr
          ⟨x, Finset.mem_sdiff.mpr ⟨hx, hi⟩, he⟩)))
  have hu : U.card ≤ (Q.Ω \ ω.I).card + F.card + B.card + C.card := by
    refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ Finset.card_image_le)
    refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ Finset.card_image_le)
    exact (Finset.card_union_le _ _).trans
      (Nat.add_le_add (lines_sdiff_card_le Q ω.I t ξ) Finset.card_image_le)
  refine (measureReal_mono hs (cells_finite hR U)).trans ?_
  rw [Measure.real, cells_volume hR, ENNReal.toReal_ofReal (by positivity)]
  simp only [WeakExchange.vol, ← add_div, ← Nat.cast_add]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hu) (by positivity)

/-- Proposition 5.2(b) at the two radii used in LayerDepth. -/
theorem symmDiff_le {B : Pairs.GridPlan d} {a D : ℝ}
    (ha : A.compatible B a) (hQ : E.isCollar s ω Q) (hI : ω.I ⊆ A.full s.val)
    (hD : 10 ≤ D)
    (hξ : ∀ x, (∀ j, 2 * A.R ≤ (torusDist1D (x j) (t j) : ℝ)) → ξ x = 1) :
    volume.real (symmDiff (cells d A.R (lines Q t ξ).Ω) (A.cutFull s.val t)) ≤
      WeakExchange.vol d A.R (Q.Ω \ ω.I) + WeakExchange.vol d A.R (A.full s.val \ ω.I) +
      WeakExchange.vol d A.R (ω.I ∩ thicken d ((7 * D + 5 * A.par.w + 4) * A.R) ω.Iᶜ) +
      WeakExchange.vol d A.R (cutSites ((7 * D + 5) * A.R) ω.I t) :=
  symmDiff_le_of_radii (b := 7 * D + 5 * A.par.w + 4) (c := 7 * D + 5)
    (ActualSea.radius_pos ha) hQ hI (by linarith only [hD]) (by linarith only [hD]) hξ

#print axioms lines_sdiff_card_le
#print axioms cutFull_eq_cells
#print axioms symmDiff_le_of_radii
#print axioms symmDiff_le

end OneDrop.SetDeficit
