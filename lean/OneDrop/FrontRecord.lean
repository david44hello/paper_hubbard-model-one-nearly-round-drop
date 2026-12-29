-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.FrontPhysical
public import OneDrop.FrontRows
public import OneDrop.WindowSame
public import ExactHubbard.PinNumber
import Mathlib

@[expose] public section
noncomputable section
namespace OneDrop.Shell.Front

open HubbardCoexistence HubbardCoexistence.Phys HubbardSurface HubbardFerro
open WeakExchange WeakExchange.JointState FixedU
open ExactHubbard ExactHubbard.Coherent
open scoped Classical InnerProductSpace

variable {d : Dim} {L : ℕ} [NeZero L] {W : Region d L}
  {X Y : Ensemble d L} {g : TJConf (V d L) → ℝ}
  {κ κ' : Type} [Fintype κ] [Fintype κ']
  {F : TJConf (V d L) → EuclideanSpace ℂ κ}
  {G : TJConf (V d L) → EuclideanSpace ℂ κ'}

/-- The recorded Gram matrix is independent of the enumeration of the
branches and doublon sets, and of the auxiliary space realizing it. -/
theorem records_inner (hF : Records g Y F) (hG : Records g Y G)
    (a b : TJConf (V d L)) : ⟪F a, F b⟫_ℂ = ⟪G a, G b⟫_ℂ := by
  obtain ⟨_, r, hr, hf⟩ := hF
  obtain ⟨_, s, hs, hg⟩ := hG
  rw [hf, hg, byNumber_inner, byNumber_inner]
  split
  · rw [PiLp.inner_apply, PiLp.inner_apply]
    change (∑ i, pairEntry g a b (r.ψ i)) = ∑ i, pairEntry g a b (s.ψ i)
    rw [sum_record hr (pairEntry g a b), sum_record hs (pairEntry g a b)]
  rfl

/-- Trace out the same interior configuration on both sides of each entry. -/
theorem row_of_records (W : Region d L) (hF : Records g Y F) (hG : Records g Y G) :
    SameForm (row W F) (row W G) := by
  apply form_of_entries
  intro a b
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [row_entry_sum, row_entry_sum, records_inner hF hG]

/-- Physical agreement on the exterior and the rim suffices for any
realizations of the recorded densities of the two ensembles. -/
theorem matches_of_same_records (hL : 4 ∣ L) (hg : IsLocalGauge (torusGraph d.toNat L) g)
    (hpX : ∀ i, X.v i ∈ projectedSpace (V d L))
    (hpY : ∀ i, Y.v i ∈ projectedSpace (V d L))
    (hdX : ∀ i, FromZero.Patch.Definite (d := d) (X.v i))
    (hdY : ∀ i, FromZero.Patch.Definite (d := d) (Y.v i))
    (hs : Join.Same (Wᶜ ∪ rim d W) X Y) (hF : Records g X F) (hG : Records g Y G) :
    Matches W F G := by
  obtain ⟨_, r, hr, hrecX⟩ := LiftDensity.records hdX
  obtain ⟨_, s, hs', hrecY⟩ := LiftDensity.records hdY
  have he (A : Region d L) (ha : Aᶜ ⊆ Wᶜ ∪ rim d W) :
      SameForm (row A F) (row A G) := by
    have h := outside_of_same (W := A) hL hg hpX hpY hdX hdY hr hs'
      (fun S hS => hs S (hS.trans ha))
    intro f k
    exact (row_of_records A hF (hrecX g).2 f k).trans
      ((h f k).trans (row_of_records A (hrecY g).2 hG f k))
  refine ⟨he W Finset.subset_union_left, fun x hx => edge_match W x (he _ ?_)⟩
  intro y hy
  by_cases h : y = x.val
  · exact Finset.mem_union_right _ (h.symm ▸ hx)
  exact Finset.mem_union_left _ (Finset.mem_compl.mpr fun hm =>
    Finset.mem_compl.mp hy (Finset.mem_erase.mpr ⟨h, hm⟩))

variable {n m : ℕ} {ψ : Recorded d L n} {φ : Recorded d L m}
  {t : V d L} {u : FixedU.Occupation d L → ℝ}

/-- Removing the recorded doublons leaves a definite number in each
coordinate. Translation with any valid signs preserves that number. -/
theorem movedRecord_sectors (hd : ∀ i, FromZero.Patch.Definite (d := d) (Y.v i))
    (hr : Y.RecordedBy φ) (hu : Spin.shiftSigns (d := d) t u) (g : TJConf (V d L) → ℝ) :
    SectorMixture (projectedFamily (movedRecord φ hu) g) := by
  obtain ⟨e, he⟩ := hr
  intro i
  obtain ⟨k, hk⟩ := FromZero.Patch.erase_definite (d := d) (hd (e i).1) (e i).2
  refine ⟨Fintype.card (V d L) - k, fun ζ hζ => ?_⟩
  have hne : (emb ζ).card ≠ k := by
    have hc := card_emb ζ
    omega
  change (g ζ : ℂ) * Spin.pull (Spin.shiftO (d := d) t) u (φ.ψ i) (emb ζ) = 0
  rw [he, Spin.pull_apply, hk _ (by rw [Finset.card_map]; exact hne), mul_zero, mul_zero]

/-- The extra hole count in `record_shift` is redundant on definite branches. -/
theorem movedRecord_records (hd : ∀ i, FromZero.Patch.Definite (d := d) (Y.v i))
    (hr : Y.RecordedBy φ) (hu : Spin.shiftSigns (d := d) t u) (g : TJConf (V d L) → ℝ) :
    Records g (moved Y t) (projectedFamily (movedRecord φ hu) g) := by
  obtain ⟨k, r, hr', h⟩ := record_shift t hu hr g
  refine ⟨k, r, hr', fun a b => Eq.trans ?_ (h a b)⟩
  rw [byNumber_inner]
  split
  · rfl
  exact (movedRecord_sectors hd hr hu g).inner (by assumption)

/-- The same exterior and boundary rows match for both translated records. -/
theorem matches_moved (hL : 4 ∣ L) (hg : IsLocalGauge (torusGraph d.toNat L) g)
    (hpX : ∀ i, X.v i ∈ projectedSpace (V d L))
    (hpY : ∀ i, Y.v i ∈ projectedSpace (V d L))
    (hdX : ∀ i, FromZero.Patch.Definite (d := d) (X.v i))
    (hdY : ∀ i, FromZero.Patch.Definite (d := d) (Y.v i))
    (hψ : X.RecordedBy ψ) (hφ : Y.RecordedBy φ)
    (hs : Join.Same (Wᶜ ∪ rim d W) X (moved Y t)) (hu : Spin.shiftSigns (d := d) t u) :
    Matches W (projectedFamily ψ g) (projectedFamily (movedRecord φ hu) g) ∧
    Matches W (projectedFamily ψ g) (projectedFamily (movedRecord (numbered φ) hu) g) := by
  have hF := records_fixed hψ (LiftDensity.sectorMixture hdX hψ g)
  have hp := moved_projected t hpY
  have hd := moved_definite t hdY
  exact ⟨matches_of_same_records hL hg hpX hp hdX hd hs hF (movedRecord_records hdY hφ hu g),
    matches_of_same_records hL hg hpX hp hdX hd hs hF (numbered_shift hu hφ g)⟩

#print axioms records_inner
#print axioms row_of_records
#print axioms matches_of_same_records
#print axioms movedRecord_sectors
#print axioms movedRecord_records
#print axioms matches_moved

end OneDrop.Shell.Front
