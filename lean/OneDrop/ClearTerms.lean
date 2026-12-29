-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.Clearing
import Mathlib

@[expose] public section
noncomputable section
namespace OneDrop.Clearing

open HubbardCoexistence HubbardFerro FixedU ExactHubbard
open WeakExchange (Law)
open WeakExchange.Outside (unifSiteLaw)
open FromZero.Patch (termPrice localRate)
open scoped Classical

variable {d : Dim} {L : ℕ} [NeZero L] {U R C ε : ℝ}
    {Z : FromZero.Potential d L} {r : ℕ}

private lemma mean_strip_sites (hr : 1 ≤ R) (S : SetOfSites d L) :
    (unifSiteLaw d L).mean (fun t =>
      ∑ x ∈ S, if x ∈ strip (d := d) R t then (1 : ℝ) else 0) ≤
      S.card * ratio d R L := by
  rw [Law.mean_sum]
  simpa only [Finset.sum_const, nsmul_eq_mul] using
    (Finset.sum_le_sum (s := S) fun x _ => strip_prob (d := d) hr x)

private lemma short_hit_prob (hr : 1 ≤ R) (S : SetOfSites d L) (hs : S.card ≤ 3) :
    (unifSiteLaw d L).mean (fun t =>
      if Disjoint S (strip (d := d) R t) then (0 : ℝ) else 1) ≤ 3 * ratio d R L := by
  have hp : 0 < R := zero_lt_one.trans_le hr
  refine le_trans ?_ ((mean_strip_sites hr S).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hs) (by unfold ratio; positivity)))
  refine Law.mean_le _ fun t _ => ?_
  have hn (x : V d L) (_ : x ∈ S) :
      0 ≤ if x ∈ strip (d := d) R t then (1 : ℝ) else 0 := by split <;> norm_num
  split
  · exact Finset.sum_nonneg hn
  · rename_i hd
    obtain ⟨x,hx,ht⟩ := Finset.not_disjoint_iff.mp hd
    simpa only [ite_eq_left ht] using Finset.single_le_sum hn hx

private lemma short_bound (hz : Z.good U C ε r) (f : Ensemble d L) (S : SetOfSites d L) :
    |f.avg (Z.short S)| ≤ onorm (d := d) (Z.short S) * ∑ x ∈ S, Join.count f x := by
  simpa only [Join.count_eq, FromZero.Patch.count] using FromZero.Patch.short_avg hz f S

/-- A short interaction is unchanged off the strip. On a hit both expectations
are controlled by the defect count before clearing. -/
private lemma mean_short_term (hz : Z.good U C ε r) (hr : 1 ≤ R) (f : Ensemble d L)
    (S : SetOfSites d L) :
    (unifSiteLaw d L).mean (fun t => (clear R t f).avg (Z.short S)) ≤
      f.avg (Z.short S) + 6 * ratio d R L *
        (onorm (d := d) (Z.short S) * ∑ x ∈ S, Join.count f x) := by
  by_cases hs : S.card ≤ 3
  · let b := onorm (d := d) (Z.short S) * ∑ x ∈ S, Join.count f x
    have hb : 0 ≤ b := (abs_nonneg _).trans (short_bound hz f S)
    calc
      _ ≤ (unifSiteLaw d L).mean (fun t => f.avg (Z.short S) +
          2 * b * (if Disjoint S (strip (d := d) R t) then (0 : ℝ) else 1)) := by
        refine Law.mean_le _ fun t _ => ?_
        split
        · rename_i hd
          rw [clear, Join.run_outside _ _ _ (hz.1 S).2.1 (fun _ hx hy =>
            Finset.disjoint_left.mp hd hy (Finset.mem_toList.mp hx)), mul_zero, add_zero]
        · have hc : (∑ x ∈ S, Join.count (clear R t f) x) ≤ ∑ x ∈ S, Join.count f x :=
            Finset.sum_le_sum fun x _ =>
              Join.count_le _ _ x _ (strip (d := d) R t).nodup_toList
          have hu : (clear R t f).avg (Z.short S) ≤ b :=
            (abs_le.mp (short_bound hz (clear R t f) S)).2.trans
              (mul_le_mul_of_nonneg_left hc (onorm_nonneg _))
          have hl : -b ≤ f.avg (Z.short S) := (abs_le.mp (short_bound hz f S)).1
          linarith only [hu,hl]
      _ ≤ _ := by
        rw [Law.mean_add, Law.mean_const, Law.mean_scale]
        refine add_le_add le_rfl ((mul_le_mul_of_nonneg_left (short_hit_prob hr S hs)
          (by positivity : 0 ≤ 2 * b)).trans_eq ?_)
        unfold b
        ring
  · have hzero := (hz.2.2.2.2.2.2.1 S).1 (lt_of_not_ge hs)
    simp [hzero, FromZero.Patch.avg_zero, onorm]

private lemma mean_short (hz : Z.good U C ε r) (hc : 0 < C) (hu : 0 < U) (hr : 1 ≤ R)
    (f : Ensemble d L) :
    (unifSiteLaw d L).mean (fun t => ∑ S, (clear R t f).avg (Z.short S)) ≤
      (∑ S, f.avg (Z.short S)) +
        6 * ratio d R L * (localRate d C * exchangeJ U * defects f) := by
  have hp : 0 < R := zero_lt_one.trans_le hr
  have h := FixedU.short_sum Finset.univ Finset.univ (fun S => onorm (d := d) (Z.short S))
    (Join.count f) (localRate d C * exchangeJ U) (fun _ => onorm_nonneg _)
    (Join.count_nonneg f) (fun _ _ _ => Finset.subset_univ _)
    (fun x _ => FromZero.Patch.short_at hz hu hc x)
  rw [Law.mean_sum]
  refine (Finset.sum_le_sum fun S _ => mean_short_term hz hr f S).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left (le_trans ?_ h)
    (by unfold ratio; positivity))
  refine Finset.sum_le_sum fun S _ => ?_
  split
  · rename_i hd
    have he : S = ∅ := Finset.eq_empty_of_forall_notMem fun x hx =>
      Finset.disjoint_left.mp hd hx (Finset.mem_univ x)
    simp [he]
  · exact le_rfl

private lemma mean_tail (hz : Z.good U C ε r) (hε : 0 ≤ ε) (hu : 0 < U) (hr : 1 ≤ R)
    (f : Ensemble d L) :
    (unifSiteLaw d L).mean (fun t => ∑ S, (clear R t f).avg (Z.tail S)) ≤
      (∑ S, f.avg (Z.tail S)) +
        2 * (ε * exchangeJ U) * ((torusSites d L : ℝ) * ratio d R L) := by
  have hm : (unifSiteLaw d L).mean (fun t => ((strip (d := d) R t).card : ℝ)) ≤
      (torusSites d L : ℝ) * ratio d R L := by
    have h := mean_strip_sites hr (Finset.univ : SetOfSites d L)
    rw [sites_card] at h
    simpa using h
  calc
    _ ≤ (unifSiteLaw d L).mean (fun t => (∑ S, f.avg (Z.tail S)) +
        2 * (ε * exchangeJ U) * ((strip (d := d) R t).card : ℝ)) := by
      refine Law.mean_le _ fun t _ => ?_
      have h := FromZero.Patch.change_family hz.2.2.2.1 (C := ε * exchangeJ U)
        hz.2.2.2.2.2.2.2.2 (angle (d := d) R t) Finset.univ (strip (d := d) R t) f
      rw [show (Finset.univ : SetOfSites d L).powerset = Finset.univ by ext; simp,
        ← mul_assoc] at h
      exact sub_le_iff_le_add'.mp h
    _ ≤ _ := by
      rw [Law.mean_add, Law.mean_const, Law.mean_scale]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hm (by unfold exchangeJ; positivity))

/-- Mean interaction price of clearing the translated strip. Only the tail
contributes a volume error, with its original small coefficient. -/
theorem mean_terms (hz : Z.good U C ε r) (hc : 0 < C) (hε : 0 ≤ ε) (hu : 0 < U)
    (hR : R = polaronR d U) (hr : 1 ≤ R) (f : Ensemble d L) :
    (unifSiteLaw d L).mean (fun t => ∑ S, termPrice Z U (clear R t f) S) ≤
      (∑ S, termPrice Z U f S) + 6 * localRate d C * ratio d R L * defects f +
        2 * ε * ratio d R L * ExactHubbard.volume d U L := by
  have h := mul_le_mul_of_nonneg_left
    (add_le_add (mean_short hz hc hu hr f) (mean_tail hz hε hu hr f)) (sq_nonneg (polaronR d U))
  have hn : 0 ≤ 6 * localRate d C * ratio d R L * defects f := by
    have hp : 0 < R := zero_lt_one.trans_le hr
    have hf : 0 ≤ defects f := Finset.sum_nonneg fun x _ => Join.count_nonneg f x
    unfold localRate ratio
    positivity
  have hs := mul_le_mul_of_nonneg_right (Join.exchange_scale d hu (hR ▸ hr)) hn
  simp only [termPrice, ← Finset.mul_sum, Finset.sum_add_distrib, Law.mean_scale, Law.mean_add]
  rw [ExactHubbard.volume, ← Join.scaled_volume d hu]
  linarith only [h,hs]

end OneDrop.Clearing

#print axioms OneDrop.Clearing.mean_terms
