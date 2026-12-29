-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.TorusEnsemble
public import OneDrop.SectorComplete
public import FromZero.SpatialScale

@[expose] public section
noncomputable section
namespace OneDrop.Torus

open Filter Topology HubbardCoexistence HubbardFerro FixedU
open scoped Classical

variable {d : Dim} {U C ε : ℝ} {L : ℕ} [NeZero L]

/-- Package a bound at each fixed tolerance into a single vanishing
error function of the radius. The predicate may quantify over all L.
No monotonicity in the tolerance is needed. -/
theorem radius_error (d : Dim) (P : ℝ → ℝ → Prop)
    (hp : ∀ ε : ℝ, 0 < ε → ∀ᶠ U : ℝ in atTop, P U ε) :
    ∃ e : ℝ → ℝ, Cut.vanishes e ∧ ∀ᶠ U : ℝ in atTop, P U (e (polaronR d U)) := by
  let q (i : ℕ) := 1 / ((i:ℝ)+1)
  have hq (i) : 0 < q i := by unfold q; positivity
  choose r hr using fun i => eventually_atTop.mp (hp _ (hq i))
  let index (R : ℝ) := Nat.findGreatest (fun i => r i ≤ R) ⌊R⌋₊
  have hi : Tendsto index atTop atTop := by
    refine tendsto_atTop.2 fun n => ?_
    filter_upwards [eventually_ge_atTop (n:ℝ),eventually_ge_atTop (r n)] with R hR h
    exact Nat.le_findGreatest (Nat.le_floor hR) h
  have hlim : Tendsto (polaronR d) atTop atTop := by
    have hd : -(1 : ℝ) / (d.toReal + 2) < 0 := by cases d <;> norm_num [Dim.toReal]
    exact (tendsto_rpow_neg_nhdsGT_zero hd).comp FixedU.small_exchange
  refine ⟨fun R => q (index R),⟨fun R => (hq _).le,
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hi⟩,?_⟩
  filter_upwards [hlim.eventually_ge_atTop (r 0),hlim.eventually_ge_atTop 1,
    eventually_gt_atTop (0:ℝ)] with U h₀ h₁ hu
  apply hr
  have h : r (index (polaronR d U)) ≤ polaronR d U :=
    Nat.findGreatest_spec (P := fun i => r i ≤ polaronR d U) (Nat.zero_le _) h₀
  exact h.trans ((le_self_pow₀ h₁ (by cases d <;> decide : d.toNat ≠ 0)).trans
    (FromZero.scale_le_U hu h₁))

/-- The remaining physical bounds. Only hole sectors enter the lower
bound. Only the undoped sector needs an upper bound. -/
def HoleBounds (d : Dim) (U C ε : ℝ) : Prop :=
  ∀ L : ℕ, ∀ [NeZero L], upperSide L → 1 ≤ ell d U L →
    (∀ h ≤ torusSites d L, -(ε * ell d U L ^ (d.toNat-1)) -
        C / ell d U L * h ≤ sectorValue d U L (torusSites d L-h)) ∧
    undopedValue d U L ≤ ε * ell d U L ^ (d.toNat-1)

def HoleLaw (d : Dim) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ U : ℝ in atTop, HoleBounds d U C ε

theorem all_sectors (hC : 0 < C) (hU : 4*d.toReal + C ≤ U)
    (hR : 1 ≤ polaronR d U) (hm : 0 ≤ scaledSlope d U)
    (hbound : HoleBounds d U C ε) (hL : upperSide L) (hl : 1 ≤ ell d U L) :
    (∀ n : ℕ, n ≤ 2 * torusSites d L →
      -(ε * ell d U L ^ (d.toNat - 1)) - C / ell d U L * max (signedCharge d L n) 0 ≤
        sectorValue d U L n) ∧
    |undopedValue d U L| ≤ ε * ell d U L ^ (d.toNat-1) := by
  have hv : IsEvenTorusSize L :=
    ⟨hL.1,even_iff_two_dvd.mpr ((by decide : 2 ∣ 4).trans hL.2)⟩
  obtain ⟨h,h₀⟩ := hbound L hL hl
  have ha : Admissible d U L (C/2) (-(ε * ell d U L ^ (d.toNat-1))) := by
    apply (admissible_iff_sectors _ _ _ _ _).mpr
    intro i hi
    constructor
    · rw [show 2 * (C/2/ell d U L) = C / ell d U L by ring]
      exact h i hi
    · rw [sectorValue_particle_hole U hv hi]
      have hcost : C / ell d U L ≤ 2 * scaledSlope d U +
          polaronR d U ^ 2 * (U - 4 * d.toReal) := by
        have hlow : C ≤ U - 4*d.toReal := by linarith only [hU]
        exact (div_le_self hC.le hl).trans (hlow.trans
          ((le_mul_of_one_le_left (hC.le.trans hlow) (one_le_pow₀ hR)).trans
            (le_add_of_nonneg_left (by positivity))))
      linarith only [h i hi,mul_le_mul_of_nonneg_right hcost (Nat.cast_nonneg (α := ℝ) i)]
  constructor
  · intro n hn
    have q := ha n hn
    rw [show 2 * (C/2) = C by ring] at q
    exact q
  · have hz := h 0 (Nat.zero_le _)
    simp only [Nat.sub_zero,Nat.cast_zero,mul_zero,sub_zero] at hz
    exact abs_le.mpr ⟨hz,h₀⟩

theorem lemma_2_6_of_holes (hh : ∀ d, HoleLaw d) : Cut.lemma_2_6 := by
  intro d
  obtain ⟨C,hC,h⟩ := hh d
  obtain ⟨e,he,hbound⟩ := radius_error d (fun U ε => HoleBounds d U C ε) h
  obtain ⟨_,_,hr⟩ := cut_potential_realization d
  refine ⟨C,hC,e,he,?_⟩
  filter_upwards [hbound,hr,scaledSlope_eventually_nonneg d,FromZero.radius_large d,
    eventually_ge_atTop (4*d.toReal+C),eventually_gt_atTop (0:ℝ)]
    with U hU hy hm hR hu hp
  intro L inst hL R l Z hl
  obtain ⟨Y,hY⟩ := hy L hL.2
  obtain ⟨hlo,hhi⟩ := all_sectors hC hu hR hm hU hL hl
  exact lemma_2_6_at_of_sector_bounds hp hY hlo hhi

end OneDrop.Torus
#print axioms OneDrop.Torus.radius_error
#print axioms OneDrop.Torus.all_sectors
#print axioms OneDrop.Torus.lemma_2_6_of_holes
