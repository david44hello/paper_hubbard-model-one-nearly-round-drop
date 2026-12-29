-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.StartsMean
import all OneDrop.ChooseTile

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OneDrop.Patchwork

open HubbardCoexistence HubbardFerro FixedU
open ExactHubbard (Ensemble volume regionVol)
open FromZero.Patch (box localShare share_total)
open OneDrop.Clearing (defects doubles ratio)
open WeakExchange (Law cube)
open WeakExchange.Outside (unifSiteLaw)
open scoped Classical

/-- The mass rate in the tile estimate, including the scaled doublons and tail. -/
def M (d : Dim) : ℝ :=
  2 * rhoStarConst d + 2 +
    Clearing.doublesConst d (kappaConst d + 1) 8300 * (1 + 2 * rhoStarConst d)

theorem M_nonneg (d : Dim) : 0 ≤ M d := by
  have := HubbardSurface.Sec1.rhoStarConst_pos d
  have := Clearing.doublesConst_pos d (kappaConst d + 1) 8300
  unfold M
  positivity

/-- The clearing cost and the cost of restoring the original charges both
multiply the same strip ratio and mass bound. -/
def K (d : Dim) (c : ℝ) : ℝ :=
  (Clearing.constant d (kappaConst d + 1) 8300 + |c|) * M d

private lemma clearing_constant_nonneg (d : Dim) :
    0 ≤ Clearing.constant d (kappaConst d + 1) 8300 := by
  have := HubbardSurface.Sec1.kappaConst_pos d
  unfold Clearing.constant FromZero.Patch.localRate
  positivity

theorem K_nonneg (d : Dim) (c : ℝ) : 0 ≤ K d c :=
  mul_nonneg (add_nonneg (clearing_constant_nonneg d) (abs_nonneg c)) (M_nonneg d)

variable {d : Dim} {L q h r : ℕ} [NeZero L] {Z : FromZero.Potential d L}
    {f : Ensemble d L} {U ε δ b c P : ℝ}

section Mass

variable (h4 : 4 ∣ L) (hu : 160 ≤ U) (hr : 1 ≤ polaronR d U)
    (hz : Z.good U 8300 ε r) (he : ε ∈ Set.Icc (0 : ℝ) 1)
    (hm : Cut.m₀ d U ∈ Set.Icc (0 : ℝ) (kappaConst d + 1))
    (hh : h ≤ torusSites d L) (hρ : (h : ℝ) ≤ 2 * rhoStarConst d * volume d U L)
    (hf : ∀ i, f.v i ∈ sectorH d L h) (hδ : δ ≤ 1)
    (hbox : box Z U (Cut.m₀ d U) f Finset.univ ≤ δ * volume d U L)

include h4 hu hr hz he hm hh hρ hf hδ hbox

private lemma pay_mass_bounds :
    defects f ≤ M d * volume d U L ∧
    defects f + polaronR d U ^ 2 * doubles f + ε * volume d U L ≤
      M d * volume d U L := by
  have hp : 0 < U := by linarith only [hu]
  have hL : 3 ≤ L := (by decide : 3 ≤ 4).trans (Nat.le_of_dvd (NeZero.pos L) h4)
  have hv := (FromZero.volume_pos d L hp).le
  have hen : Cut.torusEnergy Z U f ≤ volume d U L := by
    rw [← Clearing.box_identity hz hp hL]
    exact hbox.trans (mul_le_of_le_one_left hv hδ)
  have hmass := tile_mass_le hz (by linarith only [hu]) hr hL he.2 hm.2 hh hρ hf hen
  have hd : 0 ≤ doubles f := Finset.sum_nonneg fun x _ => ExactHubbard.Join.avg_double f x
  refine ⟨le_trans ?_ hmass, hmass⟩
  exact (le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) hd)).trans
    (le_add_of_nonneg_right (mul_nonneg he.1 hv))

/-- In a fixed sector of the prescribed density, the full-box energy bound
controls the total number of defects on the scale of the volume. -/
theorem defects_le_volume : defects f ≤ M d * volume d U L :=
  (pay_mass_bounds h4 hu hr hz he hm hh hρ hf hδ hbox).1

end Mass

variable [NeZero q]

/-- Sum one translated division. The shares and the volumes are both additive,
so the volume term retains its coefficient even for signed P. -/
private lemma sum_pay_starts (p : q ∣ L) (t : V d q) (g : Ensemble d L)
    {μ : ℝ} (hz : Z.good U 8300 ε r)
    (hpay : ∀ z ∈ starts (d := d) p t, c * overPay g (cube q z) b ≤
      (∑ x ∈ cube q z, localShare Z U μ g x) + P * regionVol (d := d) U (cube q z)) :
    c * (∑ z ∈ starts (d := d) p t, overPay g (cube q z) b) ≤
      box Z U μ g Finset.univ + P * volume d U L := by
  have hdiv := starts_boxDivision (d := d) p t
  have hv : (∑ z ∈ starts (d := d) p t, regionVol (d := d) U (cube q z)) =
      volume d U L := by
    unfold regionVol volume
    rw [← Finset.sum_div, ← Nat.cast_sum, ← Finset.card_biUnion hdiv.2.2.1,
      hdiv.2.2.2, ExactHubbard.sites_card]
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum hpay).trans_eq ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, hv, ← Finset.sum_biUnion hdiv.2.2.1,
    hdiv.2.2.2, share_total hz]

private lemma normalize_pay {A B : ℝ}
    (ha : c * (A / (q : ℝ) ^ d.toNat) ≤ B * volume d U L) :
    c * (A / (torusSites d L : ℝ)) ≤ B * ((q : ℝ) / polaronR d U) ^ d.toNat := by
  have hq : 0 < (q : ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  rw [← mul_div_assoc, div_le_iff₀ (pow_pos hq _), volume] at ha
  rw [← mul_div_assoc, div_le_iff₀ (torusSites_pos_real d), div_pow]
  exact ha.trans_eq (by ring)

set_option maxHeartbeats 800000 in
/-- Average the cleared cube estimate over all grid residues, then restore
the charges. Each possible cube origin occurs once in the residue sum. -/
theorem mean_overPay_cube_le (p : q ∣ L) (hq : 4 ≤ q) (h4 : 4 ∣ L)
    (hu : 160 ≤ U) (hr : 1 ≤ polaronR d U)
    (hz : Z.good U 8300 ε r) (he : ε ∈ Set.Icc (0 : ℝ) 1)
    (hm : Cut.m₀ d U ∈ Set.Icc (0 : ℝ) (kappaConst d + 1))
    (hh : h ≤ torusSites d L) (hρ : (h : ℝ) ≤ 2 * rhoStarConst d * volume d U L)
    (hf : ∀ i, f.v i ∈ sectorH d L h) (hδ : δ ≤ 1)
    (hbox : box Z U (Cut.m₀ d U) f Finset.univ ≤ δ * volume d U L)
    (hc : 0 < c)
    (hpay : ∀ t : V d q, ∀ z ∈ starts (d := d) p t,
      let g := clear p (polaronR d U) t f
      let Q := cube q z
      c * overPay g Q b ≤ (∑ x ∈ Q, localShare Z U (Cut.m₀ d U) g x) +
        P * regionVol (d := d) U Q)
    (hrestore : (unifSiteLaw d q).mean (fun t =>
        ∑ z ∈ starts (d := d) p t, overPay f (cube q z) b) ≤
      (unifSiteLaw d q).mean (fun t =>
        ∑ z ∈ starts (d := d) p t, overPay (clear p (polaronR d U) t f) (cube q z) b) +
      ratio d (polaronR d U) q * defects f) :
    c * ((∑ z : V d L, overPay f (cube q z) b) / (torusSites d L : ℝ)) ≤
      (δ + P + K d c * ratio d (polaronR d U) q) * ((q : ℝ) / polaronR d U) ^ d.toNat := by
  have hp : 0 < U := by linarith only [hu]
  have hdim : 2 * d.toReal ≤ U := by
    cases d <;> norm_num [Dim.toReal] <;> linarith only [hu]
  have hrat : 0 ≤ ratio d (polaronR d U) q := by
    have := zero_lt_one.trans_le hr
    unfold ratio
    positivity
  obtain ⟨hd, hmass⟩ := pay_mass_bounds h4 hu hr hz he hm hh hρ hf hδ hbox
  have hcost := (mean_box p hq hz (by norm_num) he.1 hp hdim hr hm f).trans
    (add_le_add hbox (mul_le_mul_of_nonneg_left hmass
      (mul_nonneg (clearing_constant_nonneg d) hrat)))
  have hcleared : c * (unifSiteLaw d q).mean (fun t =>
        ∑ z ∈ starts (d := d) p t, overPay (clear p (polaronR d U) t f) (cube q z) b) ≤
      (unifSiteLaw d q).mean (fun t =>
        box Z U (Cut.m₀ d U) (clear p (polaronR d U) t f) Finset.univ) + P * volume d U L := by
    rw [← Law.mean_scale, ← Law.mean_const (unifSiteLaw d q) (P * volume d U L),
      ← Law.mean_add]
    exact Law.mean_le _ fun t _ => sum_pay_starts p t _ hz (hpay t)
  have hs := mul_le_mul_of_nonneg_left hrestore hc.le
  rw [mean_sum_starts p (fun z => overPay f (cube q z) b), mul_add] at hs
  apply normalize_pay
  refine hs.trans ((add_le_add (hcleared.trans (add_le_add hcost le_rfl))
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd hrat) hc.le)).trans_eq ?_)
  rw [K, abs_of_pos hc]
  ring

end OneDrop.Patchwork

#print axioms OneDrop.Patchwork.M_nonneg
#print axioms OneDrop.Patchwork.K_nonneg
#print axioms OneDrop.Patchwork.defects_le_volume
#print axioms OneDrop.Patchwork.mean_overPay_cube_le
