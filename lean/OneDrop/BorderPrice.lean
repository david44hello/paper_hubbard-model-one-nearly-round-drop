-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.Starts
public import FromZero.SharedMean

@[expose] public section
noncomputable section

namespace OneDrop.Patchwork

open HubbardCoexistence HubbardFerro FixedU ExactHubbard
open HubbardSurface (torusMaxDist)
open WeakExchange (boundary cube)
open FromZero.Patch (box localShare bondReserve box_share_le faceFactor faceFactor_pos)
open scoped Classical

variable {d : Dim} {L q : ℕ} [NeZero L] [NeZero q]
variable {t : V d q} {z x y : V d L} {U ε : ℝ} {r : ℕ}

/-- At a crossing one endpoint has offset zero or q in the crossing coordinate.
Both offsets project to the cutting plane. -/
private lemma crossing_gaps (p : q ∣ L) (hq : 4 ≤ q) (hz : z ∈ starts p t)
    (hx : x ∈ cube q z) (hy : y ∉ cube q z) (ha : (torusGraph d.toNat L).Adj x y) :
    MeanMask.gap t (project p x) ≤ 1 ∧ MeanMask.gap t (project p y) ≤ 1 := by
  obtain ⟨j, hj⟩ : ∃ j, q ≤ (y j - z j).val := by
    by_contra! h
    exact hy (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  have hi : (x j - z j).val < q := (Finset.mem_filter.mp hx).2 j
  have hd := WeakExchange.Whitney.coordDist_le_torusMaxDist (d := d) (y - z) (x - z) j
  rw [WeakExchange.Whitney.torusMaxDist_sub_right,
    WeakExchange.Whitney.torusMaxDist_of_adj ha.symm, WeakExchange.Whitney.coordDist,
    Pi.sub_apply, Pi.sub_apply, ZMod.val_sub (hi.le.trans hj)] at hd
  have hface : (x j - z j).val = 0 ∨ (y j - z j).val = q := by
    have := (y j - z j).val_lt
    omega
  have hplane : project p x j = t j ∨ project p y j = t j := by
    rw [← (Finset.mem_filter.mp hz).2]
    unfold project
    rcases hface with h | h
    · left
      rw [sub_eq_zero.mp ((ZMod.val_eq_zero _).mp h)]
    · right
      apply sub_eq_zero.mp
      rw [← map_sub, ← ZMod.natCast_zmod_val (y j - z j), map_natCast, h, ZMod.natCast_self]
  have near (a b : V d q) (hb : b j = t j) (hab : torusMaxDist a b ≤ 1) :
      MeanMask.gap t a ≤ 1 := by
    have h : MeanMask.gap t a ≤ WeakExchange.torusDist1D (a j) (t j) :=
      Finset.inf'_le _ (Finset.mem_univ j)
    rw [← hb] at h
    exact h.trans ((WeakExchange.Whitney.coordDist_le_torusMaxDist a b j).trans hab)
  have same (a : V d q) : torusMaxDist a a ≤ 1 := by
    rw [WeakExchange.Whitney.torusMaxDist_self]
    exact Nat.zero_le _
  have hp := project_adj p hq ha
  rcases hplane with h | h
  · exact ⟨near _ _ h (same _), near _ _ h (WeakExchange.Whitney.torusMaxDist_of_adj hp.symm).le⟩
  · exact ⟨near _ _ h (WeakExchange.Whitney.torusMaxDist_of_adj hp).le, near _ _ h (same _)⟩

/-- The inner and outer rims of a tile are both in the unit band. -/
theorem gap_le_one_of_mem_cube_border (p : q ∣ L) (hq : 4 ≤ q) (hz : z ∈ starts p t)
    (hx : x ∈ Join.border (d := d) (cube q z)) :
    MeanMask.gap t (project p x) ≤ 1 := by
  rcases Finset.mem_union.mp hx with h | h
  · obtain ⟨⟨u, v⟩, he, rfl⟩ := Finset.mem_image.mp h
    obtain ⟨huv, ha⟩ := Finset.mem_filter.mp he
    obtain ⟨hu, hv⟩ := Finset.mem_product.mp huv
    exact (crossing_gaps p hq hz hu (Finset.mem_compl.mp hv) ha).1
  · obtain ⟨⟨u, v⟩, he, rfl⟩ := Finset.mem_image.mp h
    obtain ⟨huv, ha⟩ := Finset.mem_filter.mp he
    obtain ⟨hu, hv⟩ := Finset.mem_product.mp huv
    rw [compl_compl] at hv
    exact (crossing_gaps p hq hz hv (Finset.mem_compl.mp hu) ha.symm).2

/-- Each crossing is counted once, starting at the endpoint in the cube. -/
theorem boundary_cube_card_le (q : ℕ) (z : V d L) :
    (boundary d L (cube q z)).card ≤ 2 * d.toNat * q ^ (d.toNat - 1) := by
  refine le_trans (Finset.card_le_card ?_) (Cut.cutBonds_cube_card_le (d := d) q z)
  intro e he
  obtain ⟨hxy, ha⟩ := Finset.mem_filter.mp he
  obtain ⟨hx, hy⟩ := Finset.mem_product.mp hxy
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx, Finset.mem_compl.mp hy, ha⟩

private lemma cube_border_vol_le (hqL : q ≤ L) (hu : 0 < U) (z : V d L) :
    regionVol (d := d) U (Join.border (d := d) (cube q z)) ≤
      4 * (d.toNat : ℝ) / q * regionVol (d := d) U (cube q z) := by
  have hc : (Join.border (d := d) (cube q z)).card ≤ 4 * d.toNat * q ^ (d.toNat - 1) :=
    ((Coherent.border_card (d := d) (cube q z)).trans
      (Nat.mul_le_mul_left 2 (boundary_cube_card_le (d := d) q z))).trans_eq (by ring)
  have hb := Nat.mul_le_mul_right q hc
  rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel (WeakExchange.Whitney.dim_toNat_pos d),
    ← WeakExchange.Whitney.cube_card (d := d) hqL z] at hb
  rw [regionVol, regionVol, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (pow_nonneg (HubbardSurface.polaronR_pos d hu).le _)
  rw [div_mul_eq_mul_div, le_div_iff₀ (Nat.cast_pos.mpr (NeZero.pos q) : (0 : ℝ) < q)]
  exact_mod_cast hb

/-- A single zero of the mask kills every hop from x. The two vacancy
terms have the favorable sign, leaving at most half the singlet bound per link. -/
private lemma reserve_clear_le (p : q ∣ L) (hl : 3 ≤ L) (hu : 0 < U)
    (f : Ensemble d L) (hx : (MeanMask.gap t (project p x) : ℝ) ≤ polaronR d U) :
    bondReserve U (clear p (polaronR d U) t f) x ≤
      13 * (d.toNat : ℝ) / polaronR d U ^ d.toNat := by
  let g := clear p (polaronR d U) t f
  have hr := HubbardSurface.polaronR_pos d hu
  have hj : 0 ≤ exchangeJ U := by unfold exchangeJ; positivity
  have hhop (y : V d L) (hne : x ≠ y) : g.avg (bondHopD x y) = 0 := by
    unfold g
    rw [clear, Join.run_hop _ _ hne _ (strip p (polaronR d U) t).nodup_toList,
      factor_eq, Clearing.mask_zero hr hx, zero_mul, zero_mul]
  calc
    bondReserve U g x ≤ ∑ y, if (torusGraph d.toNat L).Adj x y then
        (13 / 2 : ℝ) / polaronR d U ^ d.toNat else 0 := by
      refine Finset.sum_le_sum fun y _ => ?_
      split
      · rename_i ha
        refine max_le ?_ (by positivity)
        rw [Join.link_eq _ _ ha, hhop y ha.ne, ← Join.scaled_volume d hu]
        have hs := mul_le_mul_of_nonneg_left (abs_le.mp (Join.singlet_bound g x y)).2 hj
        have he := add_nonneg (Join.avg_empty g x) (Join.avg_empty g y)
        linarith only [mul_nonneg (sq_nonneg (polaronR d U)) (add_nonneg he (sub_nonneg.mpr hs))]
      · rename_i ha
        rw [Join.link_off _ _ _ _ ha, neg_zero, max_self]
    _ = _ := by
      rw [← Finset.sum_filter, Finset.sum_const, HubbardCoexistence.Phys.torus_degree _ _ hl,
        nsmul_eq_mul]
      push_cast
      ring

/-- The two rims cost at most four faces per axis. -/
def borderPrice (d : Dim) : ℝ :=
  4 * (d.toNat : ℝ) * (13 * (d.toNat : ℝ) + faceFactor d 8300)

theorem borderPrice_nonneg (d : Dim) : 0 ≤ borderPrice d := by
  have := faceFactor_pos d (by norm_num : (0 : ℝ) < 8300)
  unfold borderPrice
  positivity

/-- The energy in one cleared tile is bounded by its local shares and a
surface correction, uniformly in the input ensemble and chemical potential. -/
theorem box_clear_cube_le (p : q ∣ L) (hq : 4 ≤ q) (hqL : q + 2 ≤ L)
    (hz : z ∈ starts p t) {Z : FromZero.Potential d L} (hZ : Z.good U 8300 ε r)
    (he : ε ≤ 1) (hU : 160 ≤ U) (hr : 1 ≤ polaronR d U) (μ : ℝ) (f : Ensemble d L) :
    let Q := cube q z
    let g := clear p (polaronR d U) t f
    box Z U μ g Q ≤ (∑ x ∈ Q, localShare Z U μ g x) +
      borderPrice d / (q : ℝ) * regionVol (d := d) U Q := by
  intro Q g
  have hu : 0 < U := lt_of_lt_of_le (by norm_num) hU
  have hc : (0 : ℝ) < 8300 := by norm_num
  have hb : (∑ x ∈ Join.border (d := d) Q, bondReserve U g x) ≤
      13 * (d.toNat : ℝ) * regionVol (d := d) U (Join.border (d := d) Q) := by
    calc
      _ ≤ ∑ _x ∈ Join.border (d := d) Q, 13 * (d.toNat : ℝ) / polaronR d U ^ d.toNat := by
        refine Finset.sum_le_sum fun x hx => reserve_clear_le p (by omega) hu f ?_
        exact le_trans (by exact_mod_cast gap_le_one_of_mem_cube_border p hq hz hx :
          (MeanMask.gap t (project p x) : ℝ) ≤ 1) hr
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, regionVol]; ring
  refine (box_share_le hZ hu hc he g μ Q).trans ?_
  rw [add_assoc]
  refine add_le_add le_rfl ((add_le_add hb le_rfl).trans ?_)
  rw [← add_mul]
  have hf := faceFactor_pos d hc
  refine (mul_le_mul_of_nonneg_left (cube_border_vol_le (q := q) (by omega) hu z)
    (by positivity)).trans_eq ?_
  unfold borderPrice Q
  ring

#print axioms gap_le_one_of_mem_cube_border
#print axioms boundary_cube_card_le
#print axioms borderPrice_nonneg
#print axioms box_clear_cube_le

end OneDrop.Patchwork
