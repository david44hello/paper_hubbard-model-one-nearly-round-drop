-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.TileMask

@[expose] public section
noncomputable section
namespace OneDrop.Patchwork
open Filter Topology HubbardCoexistence HubbardFerro FixedU
open ExactHubbard (Ensemble volume chargeOp smoothCharge variationSet)
open OneDrop.Torus
open FromZero (Potential Realization RotationAt Setup Applies)
open scoped Classical


open OneDrop.Clearing (ratio defects doubles site site_nn site_total)
open WeakExchange (Law Region)
open WeakExchange.Outside (unifSiteLaw)
variable {d : Dim} {L q : ℕ} [NeZero L] [NeZero q] (period : q ∣ L) {U R C ε : ℝ}

open ExactHubbard
open FromZero.Patch (termPrice localRate Definite)
variable {Z : FromZero.Potential d L} {r : ℕ} {μ : ℝ}

private lemma mean_strip_sites (hr : 1 ≤ R) (S : SetOfSites d L) :
    (unifSiteLaw d q).mean (fun t =>
      ∑ x ∈ S, if x ∈ strip (d := d) period R t then (1 : ℝ) else 0) ≤
      S.card * ratio d R q := by
  rw [Law.mean_sum]
  simpa only [Finset.sum_const, nsmul_eq_mul] using
    (Finset.sum_le_sum (s := S) fun x _ => strip_prob (d := d) period hr x)

private lemma short_hit_prob (hr : 1 ≤ R) (S : SetOfSites d L) (hs : S.card ≤ 3) :
    (unifSiteLaw d q).mean (fun t =>
      if Disjoint S (strip (d := d) period R t) then (0 : ℝ) else 1) ≤ 3 * ratio d R q := by
  have hp : 0 < R := zero_lt_one.trans_le hr
  refine le_trans ?_ ((mean_strip_sites period hr S).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hs) (by unfold ratio; positivity)))
  refine Law.mean_le _ fun t _ => ?_
  have hn (x : V d L) (_ : x ∈ S) :
      0 ≤ if x ∈ strip (d := d) period R t then (1 : ℝ) else 0 := by split <;> norm_num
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
    (unifSiteLaw d q).mean (fun t => (clear period R t f).avg (Z.short S)) ≤
      f.avg (Z.short S) + 6 * ratio d R q *
        (onorm (d := d) (Z.short S) * ∑ x ∈ S, Join.count f x) := by
  by_cases hs : S.card ≤ 3
  · let b := onorm (d := d) (Z.short S) * ∑ x ∈ S, Join.count f x
    have hb : 0 ≤ b := (abs_nonneg _).trans (short_bound hz f S)
    calc
      _ ≤ (unifSiteLaw d q).mean (fun t => f.avg (Z.short S) +
          2 * b * (if Disjoint S (strip (d := d) period R t) then (0 : ℝ) else 1)) := by
        refine Law.mean_le _ fun t _ => ?_
        split
        · rename_i hd
          rw [clear, Join.run_outside _ _ _ (hz.1 S).2.1 (fun _ hx hy =>
            Finset.disjoint_left.mp hd hy (Finset.mem_toList.mp hx)), mul_zero, add_zero]
        · have hc : (∑ x ∈ S, Join.count (clear period R t f) x) ≤ ∑ x ∈ S, Join.count f x :=
            Finset.sum_le_sum fun x _ =>
              Join.count_le _ _ x _ (strip (d := d) period R t).nodup_toList
          have hu : (clear period R t f).avg (Z.short S) ≤ b :=
            (abs_le.mp (short_bound hz (clear period R t f) S)).2.trans
              (mul_le_mul_of_nonneg_left hc (onorm_nonneg _))
          have hl : -b ≤ f.avg (Z.short S) := (abs_le.mp (short_bound hz f S)).1
          linarith only [hu,hl]
      _ ≤ _ := by
        rw [Law.mean_add, Law.mean_const, Law.mean_scale]
        refine add_le_add le_rfl ((mul_le_mul_of_nonneg_left (short_hit_prob period hr S hs)
          (by positivity : 0 ≤ 2 * b)).trans_eq ?_)
        unfold b
        ring
  · have hzero := (hz.2.2.2.2.2.2.1 S).1 (lt_of_not_ge hs)
    simp [hzero, FromZero.Patch.avg_zero, onorm]

private lemma mean_short (hz : Z.good U C ε r) (hc : 0 < C) (hu : 0 < U) (hr : 1 ≤ R)
    (f : Ensemble d L) :
    (unifSiteLaw d q).mean (fun t => ∑ S, (clear period R t f).avg (Z.short S)) ≤
      (∑ S, f.avg (Z.short S)) +
        6 * ratio d R q * (localRate d C * exchangeJ U * defects f) := by
  have hp : 0 < R := zero_lt_one.trans_le hr
  have h := FixedU.short_sum Finset.univ Finset.univ (fun S => onorm (d := d) (Z.short S))
    (Join.count f) (localRate d C * exchangeJ U) (fun _ => onorm_nonneg _)
    (Join.count_nonneg f) (fun _ _ _ => Finset.subset_univ _)
    (fun x _ => FromZero.Patch.short_at hz hu hc x)
  rw [Law.mean_sum]
  refine (Finset.sum_le_sum fun S _ => mean_short_term period hz hr f S).trans ?_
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
    (unifSiteLaw d q).mean (fun t => ∑ S, (clear period R t f).avg (Z.tail S)) ≤
      (∑ S, f.avg (Z.tail S)) +
        2 * (ε * exchangeJ U) * ((torusSites d L : ℝ) * ratio d R q) := by
  have hm : (unifSiteLaw d q).mean (fun t => ((strip (d := d) period R t).card : ℝ)) ≤
      (torusSites d L : ℝ) * ratio d R q := by
    have h := mean_strip_sites period hr (Finset.univ : SetOfSites d L)
    rw [sites_card] at h
    simpa using h
  calc
    _ ≤ (unifSiteLaw d q).mean (fun t => (∑ S, f.avg (Z.tail S)) +
        2 * (ε * exchangeJ U) * ((strip (d := d) period R t).card : ℝ)) := by
      refine Law.mean_le _ fun t _ => ?_
      have h := FromZero.Patch.change_family hz.2.2.2.1 (C := ε * exchangeJ U)
        hz.2.2.2.2.2.2.2.2 (angle (d := d) period R t) Finset.univ (strip (d := d) period R t) f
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
    (unifSiteLaw d q).mean (fun t => ∑ S, termPrice Z U (clear period R t f) S) ≤
      (∑ S, termPrice Z U f S) + 6 * localRate d C * ratio d R q * defects f +
        2 * ε * ratio d R q * ExactHubbard.volume d U L := by
  have h := mul_le_mul_of_nonneg_left
    (add_le_add (mean_short period hz hc hu hr f) (mean_tail period hz hε hu hr f)) (sq_nonneg (polaronR d U))
  have hn : 0 ≤ 6 * localRate d C * ratio d R q * defects f := by
    have hp : 0 < R := zero_lt_one.trans_le hr
    have hf : 0 ≤ defects f := Finset.sum_nonneg fun x _ => Join.count_nonneg f x
    unfold localRate ratio
    positivity
  have hs := mul_le_mul_of_nonneg_right (Join.exchange_scale d hu (hR ▸ hr)) hn
  simp only [termPrice, ← Finset.mul_sum, Finset.sum_add_distrib, Law.mean_scale, Law.mean_add]
  rw [ExactHubbard.volume, ← Join.scaled_volume d hu]
  linarith only [h,hs]

theorem clear_empty_factor (R : ℝ) (t : V d q) (f : Ensemble d L) (x : V d L) :
    (clear period R t f).avg (emptyOp x) = MeanMask.mask R t (project (d := d) period x) ^ 2 * f.avg (emptyOp x) := by
  rw [clear, Join.run_empty _ _ _ _ (Finset.nodup_toList _), factor_eq]

theorem clear_double_factor (R : ℝ) (t : V d q) (f : Ensemble d L) (x : V d L) :
    (clear period R t f).avg (doubleOp x) = MeanMask.mask R t (project (d := d) period x) ^ 2 * f.avg (doubleOp x) := by
  rw [clear, Join.run_double _ _ _ _ (Finset.nodup_toList _), factor_eq]

private lemma mask_sq_le_one (R : ℝ) (t : V d q) (x : V d L) : MeanMask.mask R t (project (d := d) period x) ^ 2 ≤ 1 := by
  have h := MeanMask.mask_mem R t (project (d := d) period x)
  rw [sq]
  exact (mul_le_of_le_one_left h.1 h.2).trans h.2

private def siteCharge (f : Ensemble d L) (x : V d L) :=
  f.avg (emptyOp x) - f.avg (doubleOp x)

/-- Both contributions to the charge have the same attenuation. The lost
fraction vanishes off the strip and is at most one everywhere. -/
private theorem mean_siteCharge_le (hR : 1 ≤ R) (f : Ensemble d L) (x : V d L) :
    (unifSiteLaw d q).mean (fun t => |siteCharge (clear period R t f) x - siteCharge f x|) ≤
      ratio d R q * Join.count f x := by
  have hq : |siteCharge f x| ≤ Join.count f x := by
    rw [siteCharge, Join.count_eq]
    exact (abs_sub _ _).trans_eq (by
      rw [abs_of_nonneg (Join.avg_empty f x), abs_of_nonneg (Join.avg_double f x)])
  calc
    _ ≤ (unifSiteLaw d q).mean (fun t =>
        Join.count f x * (if x ∈ strip (d := d) period R t then (1 : ℝ) else 0)) := by
      apply Law.mean_le
      intro t _
      have he : siteCharge (clear period R t f) x = MeanMask.mask R t (project (d := d) period x) ^ 2 * siteCharge f x := by
        rw [siteCharge, siteCharge, clear_empty_factor, clear_double_factor, mul_sub]
      have hl : 1 - MeanMask.mask R t (project (d := d) period x) ^ 2 ≤
          if x ∈ strip (d := d) period R t then (1 : ℝ) else 0 := by
        split
        · exact sub_le_self _ (sq_nonneg _)
        · rename_i hx
          have h : MeanMask.mask R t (project (d := d) period x) = 1 := by
            by_contra hn
            exact hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩)
          rw [h, one_pow, sub_self]
      have hn := sub_nonneg.mpr (mask_sq_le_one period R t x)
      rw [he, abs_sub_comm, ← one_sub_mul, abs_mul, abs_of_nonneg hn, mul_comm]
      exact mul_le_mul hq hl hn (Join.count_nonneg f x)
    _ ≤ _ := by
      rw [Law.mean_scale, mul_comm]
      exact mul_le_mul_of_nonneg_right (strip_prob period hR x) (Join.count_nonneg f x)

/-- Clearing can only decrease the doublon energy, so the chemical potential
times the absolute charge change bounds any increase in the local term. -/
theorem mean_atom_le (hR : 1 ≤ R) (hU : 2 * d.toReal ≤ U) (hμ : μ ∈ Set.Icc 0 C)
    (f : Ensemble d L) (a₀ : ℝ) (x : V d L) :
    (unifSiteLaw d q).mean (fun t => Join.atom (clear period R t f) U a₀ μ 0 x) ≤
      Join.atom f U a₀ μ 0 x + C * ratio d R q * Join.count f x := by
  calc
    _ ≤ (unifSiteLaw d q).mean (fun t =>
        Join.atom f U a₀ μ 0 x + C * |siteCharge (clear period R t f) x - siteCharge f x|) := by
      apply Law.mean_le
      intro t _
      have hd : (clear period R t f).avg (doubleOp x) ≤ f.avg (doubleOp x) := by
        rw [clear_double_factor]
        exact mul_le_of_le_one_left (Join.avg_double f x) (mask_sq_le_one period R t x)
      have he := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hd (sub_nonneg.mpr hU)) (sq_nonneg (polaronR d U))
      have hq : μ * (siteCharge f x - siteCharge (clear period R t f) x) ≤
          C * |siteCharge (clear period R t f) x - siteCharge f x| := by
        rw [abs_sub_comm]
        exact (mul_le_mul_of_nonneg_left (le_abs_self _) hμ.1).trans
          (mul_le_mul_of_nonneg_right hμ.2 (abs_nonneg _))
      simp only [Join.atom, Pi.zero_apply, sub_zero, siteCharge] at hq ⊢
      linarith only [he, hq]
    _ ≤ _ := by
      rw [Law.mean_add, Law.mean_const, Law.mean_scale, mul_assoc C]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (mean_siteCharge_le period hR f x)
        (hμ.1.trans hμ.2))

theorem sum_mean_atom_le (hR : 1 ≤ R) (hU : 2 * d.toReal ≤ U) (hμ : μ ∈ Set.Icc 0 C)
    (f : Ensemble d L) (a₀ : ℝ) :
    (∑ x, (unifSiteLaw d q).mean (fun t => Join.atom (clear period R t f) U a₀ μ 0 x)) ≤
      (∑ x, Join.atom f U a₀ μ 0 x) + C * ratio d R q * defects f := by
  rw [defects, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun x _ => mean_atom_le period hR hU hμ f a₀ x

theorem mean_atom_sum_le (hR : 1 ≤ R) (hU : 2 * d.toReal ≤ U) (hμ : μ ∈ Set.Icc 0 C)
    (f : Ensemble d L) (a₀ : ℝ) :
    (unifSiteLaw d q).mean (fun t => ∑ x, Join.atom (clear period R t f) U a₀ μ 0 x) ≤
      (∑ x, Join.atom f U a₀ μ 0 x) + C * ratio d R q * defects f := by
  rw [Law.mean_sum _ _ (fun x t => Join.atom (clear period R t f) U a₀ μ 0 x)]
  exact sum_mean_atom_le period hR hU hμ f a₀

variable {t : V d q} {x : V d L}
theorem clear_empty (f : Ensemble d L) (hR : 0 < R) (hx : (MeanMask.gap t (project (d := d) period x) : ℝ) ≤ R) :
    (clear period R t f).avg (emptyOp x) = 0 := by
  rw [clear, Join.run_empty _ _ _ _ (strip (d := d) period R t).nodup_toList,
    factor_eq, Clearing.mask_zero hR hx, zero_pow (by decide : 2 ≠ 0), zero_mul]

theorem clear_double (f : Ensemble d L) (hR : 0 < R) (hx : (MeanMask.gap t (project (d := d) period x) : ℝ) ≤ R) :
    (clear period R t f).avg (doubleOp x) = 0 := by
  rw [clear, Join.run_double _ _ _ _ (strip (d := d) period R t).nodup_toList,
    factor_eq, Clearing.mask_zero hR hx, zero_pow (by decide : 2 ≠ 0), zero_mul]

/-- Each summand is a squared norm, including for branches of zero mass. -/
theorem clear_defect (f : Ensemble d L) (hR : 0 < R) (hx : (MeanMask.gap t (project (d := d) period x) : ℝ) ≤ R)
    (i : Fin (clear period R t f).n) :
    Join.defect (d := d) x ((clear period R t f).v i) = 0 := by
  have hz : Join.count (clear period R t f) x = 0 := by
    rw [Join.count_eq, clear_empty period f hR hx, clear_double period f hR hx, add_zero]
  simp only [Join.count, Ensemble.avg, ← Join.defect_norm] at hz
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp
    ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hz i (Finset.mem_univ i)))

/-- Every configuration in the support of any output vector has one
electron at every site of the inner band. -/
theorem clear_occupancy (f : Ensemble d L) (hR : 0 < R) (hx : (MeanMask.gap t (project (d := d) period x) : ℝ) ≤ R)
    (i : Fin (clear period R t f).n) {X : Occupation d L} (hX : (clear period R t f).v i X ≠ 0) :
    occupancy (d := d) X x = 1 := by
  by_contra hn
  have hz : Join.defect (d := d) x ((clear period R t f).v i) X = 0 := by
    rw [clear_defect period f hR hx]
    rfl
  rw [Join.defect_apply, ite_eq_right hn] at hz
  exact hX hz

theorem clear_site (f : Ensemble d L) (hR : 0 < R) (hx : (MeanMask.gap t (project (d := d) period x) : ℝ) ≤ R)
    (i : Fin (clear period R t f).n) :
    emptyOp x ((clear period R t f).v i) = 0 ∧ doubleOp x ((clear period R t f).v i) = 0 := by
  constructor <;> ext X
  · rw [empty_apply (d := d)]
    split
    · rename_i h
      by_contra hX
      have ho := clear_occupancy period f hR hx i (X := X) hX
      simp [occupancy_pair, h.1, h.2] at ho
    rfl
  · rw [double_apply (d := d)]
    split
    · rename_i h
      by_contra hX
      have ho := clear_occupancy period f hR hx i (X := X) hX
      simp [occupancy_pair, h.1, h.2] at ho
    rfl

end OneDrop.Patchwork
