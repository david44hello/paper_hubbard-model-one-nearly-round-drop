-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.Rewire
public import OneDrop.TileMean

@[expose] public section
noncomputable section
namespace OneDrop.Patchwork

open Filter HubbardCoexistence HubbardFerro FixedU
open ExactHubbard (Ensemble volume)
open OneDrop.Torus
open OneDrop.Clearing (ratio defects doubles)
open WeakExchange (Law)
open WeakExchange.Outside (unifSiteLaw)
open scoped Classical

variable {d : Dim} {L q : ℕ} [NeZero L] [NeZero q] {U C ε : ℝ}

private def massRate (d : Dim) : ℝ :=
  2 * rhoStarConst d + 2 +
    Clearing.doublesConst d (kappaConst d + 1) 8300 * (1 + 2 * rhoStarConst d)

/-- The energy at the exact slope pays for both occurrences of the doublons
in the clearing estimate, uniformly in the test chemical potential. -/
private lemma tile_mass_le {Z : FromZero.Potential d L} {r h : ℕ} {f : Ensemble d L}
    (hz : Z.good U 8300 ε r) (hu : 36 ≤ U) (hr : 1 ≤ polaronR d U) (hL : 3 ≤ L)
    (he : ε ≤ 1) (hm : Cut.m₀ d U ≤ kappaConst d + 1)
    (hh : h ≤ torusSites d L) (hρ : (h : ℝ) ≤ 2 * rhoStarConst d * volume d U L)
    (hf : ∀ i, f.v i ∈ sectorH d L h) (hen : Cut.torusEnergy Z U f ≤ volume d U L) :
    defects f + polaronR d U ^ 2 * doubles f + ε * volume d U L ≤
      massRate d * volume d U L := by
  have hp : 0 < U := by linarith only [hu]
  have hd := Clearing.doubles_le_torusEnergy hz hu hL he hm hh hf
  have hd₀ : 0 ≤ doubles f := Finset.sum_nonneg fun x _ => ExactHubbard.Join.avg_double f x
  have hd₁ : doubles f ≤ polaronR d U ^ 2 * doubles f :=
    le_mul_of_one_le_left hd₀ (one_le_pow₀ hr)
  have hd₂ := mul_le_mul_of_nonneg_right (show (6 : ℝ) ≤ U by linarith only [hu])
    (mul_nonneg (sq_nonneg (polaronR d U)) hd₀)
  have ha := mul_le_mul_of_nonneg_left hρ
    (Clearing.doublesConst_pos d (kappaConst d + 1) 8300).le
  have hv := mul_le_mul_of_nonneg_right he (FromZero.volume_pos d L hp).le
  rw [Clearing.defects_eq hh hf, massRate]
  linarith only [hd, hd₁, hd₂, ha, hv, hρ, hen]

/-- Each large-torus site meets the strip with the small-torus probability.
The rescaled cost per site contributes a factor of one quarter. -/
private lemma mean_edge_le (period : q ∣ L) (hu : 0 < U) (hr : 1 ≤ polaronR d U)
    (hc : 0 < C) :
    (unifSiteLaw d q).mean (fun t => polaronR d U ^ 2 * edgeLoss d period U C t) ≤
      switchRate d C / 4 * ratio d (polaronR d U) q * volume d U L := by
  have hs : (unifSiteLaw d q).mean (fun t => ∑ x : V d L,
      if x ∈ strip (d := d) period (polaronR d U) t then (1 : ℝ) else 0) ≤
      (torusSites d L : ℝ) * ratio d (polaronR d U) q := by
    rw [Law.mean_sum]
    simpa only [Finset.sum_const, nsmul_eq_mul, ExactHubbard.sites_card] using
      (Finset.sum_le_sum (s := (Finset.univ : SetOfSites d L)) fun x _ =>
        strip_prob (d := d) period hr x)
  have hscale : polaronR d U ^ 2 / U * (torusSites d L : ℝ) = volume d U L / 4 := by
    have hp := HubbardSurface.polaronR_pos d hu
    conv_lhs =>
      lhs
      rhs
      rw [FromZero.energy_scale_eq d hu, pow_add]
    rw [volume]
    field_simp
  have hs₀ : 0 ≤ switchRate d C / U := by unfold switchRate Clearing.seamCost; positivity
  unfold edgeLoss
  rw [Law.mean_scale, Law.mean_scale]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs hs₀)
    (sq_nonneg _)).trans_eq ?_
  rw [← (eq_div_iff (by norm_num : (4 : ℝ) ≠ 0)).mp hscale]
  ring

set_option maxHeartbeats 800000 in
/-- Choose a single periodic shift for the clearing and the change of bonds. -/
theorem choose_tile (d : Dim) {M C : ℝ} (hm : 0 < M) (hc : 0 < C) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ U : ℝ in atTop,
      ∀ (L q : ℕ) [NeZero L] [NeZero q] (hl : OneDrop.upperSide L)
        (hq : OneDrop.upperSide q) (period : q ∣ L),
      ∀ μ ∈ Set.Icc (0 : ℝ) M, ∀ h ≤ torusSites d L,
      (h : ℝ) ≤ 2 * rhoStarConst d * volume d U L →
      ∀ f : Ensemble d L, (∀ i, f.v i ∈ sectorH d L h) →
      let Z := OneDrop.Cut.potential d U hl.2
      OneDrop.Cut.torusEnergy Z U f ≤ volume d U L →
      ∃ t : V d q, Clearing.testCost Z U μ (clear period (polaronR d U) t f) +
        polaronR d U ^ 2 * edgeLoss d period U C t ≤
        Clearing.testCost Z U μ f + K / ell d U q * volume d U L := by
  obtain ⟨_, hav⟩ := Cut.applies_at d
  have hA : 0 < Clearing.constant d M 8300 := by
    unfold Clearing.constant FromZero.Patch.localRate
    positivity
  have hB : 0 < massRate d := by
    have := HubbardSurface.Sec1.rhoStarConst_pos d
    have := Clearing.doublesConst_pos d (kappaConst d + 1) 8300
    unfold massRate
    positivity
  have hs : 0 ≤ switchRate d C := by unfold switchRate Clearing.seamCost; positivity
  have hd : 0 < d.toNat := by cases d <;> decide
  refine ⟨8 * d.toNat * (Clearing.constant d M 8300 * massRate d + switchRate d C / 4),
    by positivity, ?_⟩
  filter_upwards [hav, FromZero.Leaf.initial_bounds d, FromZero.radius_large d,
    eventually_ge_atTop (36 : ℝ)] with U ha hm₀ hr hu
  intro L q _ _ hl hq period μ hμ h hh hρ f hf Z hen
  have hp : 0 < U := by linarith only [hu]
  have hU : 2 * d.toReal ≤ U := by
    cases d <;> norm_num [Dim.toReal] <;> linarith only [hu]
  have hL : 3 ≤ L := (by decide : 3 ≤ 4).trans hl.1
  have hz := (ha.2 L hl.2).2
  have hb := tile_mass_le hz hu hr hL ha.1.2 hm₀.1.2 hh hρ hf hen
  have hrat : 0 ≤ ratio d (polaronR d U) q := by
    have := HubbardSurface.polaronR_pos d hp
    unfold ratio
    positivity
  have hbox := (mean_box period hq.1 hz (by norm_num) ha.1.1 hp hU hr hμ f).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hb (mul_nonneg hA.le hrat)))
  let bill := fun t : V d q => Clearing.testCost Z U μ (clear period (polaronR d U) t f) +
    polaronR d U ^ 2 * edgeLoss d period U C t
  have hmean := add_le_add hbox (mean_edge_le period hp hr hc)
  obtain ⟨t, _, ht⟩ := WeakExchange.TruncatedPair.Law.exists_le_mean (unifSiteLaw d q) bill
  refine ⟨t, ht.trans ?_⟩
  simp only [bill, Z, Clearing.testCost_eq hz hp hL, Law.mean_add]
  refine hmean.trans_eq ?_
  rw [ratio, ell, div_div_eq_mul_div]
  ring

end OneDrop.Patchwork

#print axioms OneDrop.Patchwork.choose_tile
