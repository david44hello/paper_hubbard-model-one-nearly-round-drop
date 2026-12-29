-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.NeutralPrice
public import OneDrop.SpinFlip
public import OneDrop.SpinForms
public import OneDrop.SpinSplit
public import OneDrop.HalfSeam
public import OneDrop.NeutralEnergy
public import OneDrop.BulkTiles
public import OneDrop.StrongSlope

@[expose] public section
noncomputable section
namespace OneDrop.Neutral
open Filter Topology HubbardCoexistence HubbardFerro FixedU
open HubbardCoexistence.Phys
open OneDrop.Torus
open scoped Classical
variable {d : Dim} {L q : ℕ} [NeZero L] {C U ε : ℝ}

open WeakExchange (cube)

theorem free_invariant : SpinSplit.EFreeIso := by
  intro V W iv iw dv dw G H ig ih e U
  exact free_iso e U

set_option maxHeartbeats 1200000 in
/-- Compare a box on any two even tori that it divides. Each
per-site minimum is bracketed by the same two quantities. -/
theorem raw_comparison (d : Dim) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ U : ℝ in atTop,
      ∀ (L : ℕ) [NeZero L], upperSide L → ∀ q : ℕ, 2*q = L →
        |rawHub d U L 0 - rawE d U 0| ≤ unitFee d C U q := by
  obtain ⟨C,hC,partition⟩ := SpinSplit.eFree_partition free_invariant (2*d.toNat)
  refine ⟨C,hC,?_⟩
  filter_upwards [eventually_neutral_energy d,eventually_gt_atTop (0:ℝ)] with U hf hu
  intro L inst hL q hq
  have hq₂ : 2 ≤ q := by have := hL.1; omega
  let X := eFree (subGraph (torusGraph d.toNat L)
    (fun x => x ∈ cube q (0 : V d L))) U
  have hbound (M : ℕ) [NeZero M] (hm : L ∣ M) :
      rawHub d U M 0 ∈ Set.Icc (X/(q:ℝ)^d.toNat - unitFee d C U q) (X/(q:ℝ)^d.toNat) := by
    have h4 : 4 ∣ M := hL.2.trans hm
    have hev : IsEvenTorusSize M := ⟨Nat.le_of_dvd (NeZero.pos _) h4,
      even_iff_two_dvd.mpr ((by decide : 2 ∣ 4).trans h4)⟩
    have hfit : 2*q ≤ M := hq.trans_le (Nat.le_of_dvd (NeZero.pos M) hm)
    have hdiv : q ∣ M := (dvd_mul_left q 2).trans (hq.symm ▸ hm)
    obtain ⟨F,hcube,hd,hall,hcard,hcut⟩ := HalfSeam.exists_cube_partition d M q hq₂ hdiv hfit
    have hsum : (∑ A ∈ F, eFree (subGraph (torusGraph d.toNat M) (· ∈ A)) U) =
        (F.card:ℝ) * X := by
      rw [← nsmul_eq_mul,← Finset.sum_const]
      refine Finset.sum_congr rfl fun A ha => ?_
      obtain ⟨z,rfl⟩ := hcube A ha
      obtain ⟨e⟩ := SpinForms.cube_subGraph_iso d M L q hq₂ hfit hq.le z 0
      exact free_iso e U
    have h := partition _ (torusGraph d.toNat M) U (torus_degLe d.toNat M) hu F id hd hall
    simp only [id_eq] at h
    rw [hsum] at h
    rw [← (hf M hev).2]
    exact divide_partition hu hC.le (by omega : 0 < q) hcard hcut h.1 h.2
  apply BulkTiles.abs_sub_rawE_le (d := d) (P := fun M => rawHub d U M 0) hu
    (fun _ _ _ => rfl) hL.2
  intro j
  letI : NeZero ((j+1)*L) := ⟨(Nat.mul_pos (Nat.succ_pos j) (NeZero.pos L)).ne'⟩
  exact interval_gap (hbound L (dvd_refl _)) (hbound _ (dvd_mul_left L (j+1)))

theorem finite_rate (d : Dim) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ U : ℝ in atTop,
      ∀ (L : ℕ) [NeZero L], upperSide L →
        |undopedValue d U L| ≤ K / polaronR d U * ell d U L ^ (d.toNat-1) := by
  obtain ⟨C,hC,h⟩ := raw_comparison d
  have hd : 0 < d.toNat := by cases d <;> decide
  refine ⟨2*C*d.toNat,by positivity,?_⟩
  filter_upwards [h,eventually_neutral_energy d,eventually_gt_atTop (0:ℝ)] with U hc hf hu
  intro L inst hL
  have h₂ := (by decide : 2 ∣ 4).trans hL.2
  have hq := Nat.mul_div_cancel' h₂
  have hw := hf L ⟨hL.1,even_iff_two_dvd.mpr h₂⟩
  have he := hw.2
  rw [hw.1] at he
  exact surface_cost hu hq he (hc L hL _ hq)

/-- Both sides at charge zero, without using the estimate on cut pairs. -/
theorem undoped_surface (d : Dim) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ U : ℝ in atTop,
      ∀ (L : ℕ) [NeZero L], upperSide L →
        |undopedValue d U L| ≤ ε * ell d U L ^ (d.toNat-1) := by
  obtain ⟨K,_,h⟩ := finite_rate d
  have hR : Tendsto (polaronR d) atTop atTop := by
    have hd : -(1 : ℝ) / (d.toReal + 2) < 0 := by cases d <;> norm_num [Dim.toReal]
    exact (tendsto_rpow_neg_nhdsGT_zero hd).comp FixedU.small_exchange
  have ht : Tendsto (fun U => K / polaronR d U) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hR
  intro ε hε
  filter_upwards [h,ht.eventually_le_const hε,eventually_gt_atTop (0:ℝ)] with U hu hk hp
  intro L inst hL
  exact (hu L hL).trans (mul_le_mul_of_nonneg_right hk (pow_nonneg (div_nonneg
    (Nat.cast_nonneg _) (HubbardSurface.polaronR_pos d hp).le) _))

theorem upper (d : Dim) : Dense.UpperZero d := by
  intro ε hε
  filter_upwards [undoped_surface d ε hε] with U hu
  exact fun L _ hL _ => (le_abs_self _).trans (hu L hL)

end OneDrop.Neutral
#print axioms OneDrop.Neutral.raw_comparison
#print axioms OneDrop.Neutral.finite_rate
#print axioms OneDrop.Neutral.undoped_surface
#print axioms OneDrop.Neutral.upper
