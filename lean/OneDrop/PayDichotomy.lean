-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Version 0.10. The two volume alternatives and the uniform interface cost in Proposition 3.3.
module

public import OneDrop.PaySmall
public import OneDrop.PaySurface
public import OneDrop.NLeaf

@[expose] public section
noncomputable section
namespace OneDrop.Torus

open HubbardCoexistence HubbardFerro HubbardSurface WeakExchange FixedU ExactHubbard
open FromZero FromZero.Labels WeakExchange.Whitney
open RoundDrop (surfaceScale)
open PaySurface (fullVolume)
open scoped Classical

variable {d : Dim} {L : ℕ} [NeZero L] (G : Layout d L)
  {U S b c₅ : ℝ} {h : ℕ} {s : G.Record} {X : Occupation d L}

/-- Disjointness is needed only for the unit count of the base cubes. -/
theorem actual_volume (U : ℝ) (s : G.Record) :
    MarkCharge.density d U * ((F G s).biUnion (cube G.q)).card =
      rhoStarConst d * fullVolume G U s := by
  have hsub : F G s ⊆ corners d L G.q := Finset.sdiff_subset.trans (base_corners G).subset
  have hd : Set.PairwiseDisjoint (↑(F G s) : Set (V d L)) (cube G.q) := by
    intro x hx y hy hxy
    exact disjoint_cube_of_ne_corners G.grid.divides (hsub hx) (hsub hy) hxy
  have hq := Nat.le_of_dvd (NeZero.pos _) G.grid.divides
  rw [Finset.card_biUnion hd]
  simp_rw [cube_card (d := d) hq]
  rw [Finset.sum_const,smul_eq_mul,Nat.cast_mul,Nat.cast_pow,fullVolume,
    MarkCharge.density,Layout.scale,Layout.sideAt,G.base,one_mul,div_pow]
  ring

theorem full_volume_upper (hu : 0 < U) (hb : b ∈ Set.Ioo (0:ℝ) (1/8))
    (hx : amp G U b c₅ s X ≠ 0) (hs : s ∈ leaves G)
    (hh : h ≤ torusSites d L) (hX : X.card = torusSites d L - h) :
    rhoStarConst d * fullVolume G U s ≤ 2 * h := by
  have ht := real_hole_total (d := d) hh hX
  have he := ((NLeaf.blocks G hu hb hs hx).two_sided ht Finset.univ).1
  rw [ht] at he
  simp only [Transport.rim,Finset.mem_univ,not_true_eq_false,false_and,exists_false,
    Finset.filter_false,Finset.inter_empty,Finset.card_empty,Nat.cast_zero,mul_zero,
    sub_zero,Finset.inter_univ] at he
  rw [mul_assoc,actual_volume] at he
  have hr := Sec1.rhoStarConst_pos d
  have hl := unit_volume_pos G hu 0
  have hp : 0 ≤ rhoStarConst d * fullVolume G U s := by unfold fullVolume; positivity
  linarith only [he,mul_le_mul_of_nonneg_right (show 1/2 ≤ 1-2*b by linarith [hb.2]) hp]

def gainFactor (d : Dim) (S : ℝ) :=
  min (2 * PaySmall.cost d S)⁻¹ (PaySurface.surfaceConstant d S)

theorem gainFactor_pos (d : Dim) (hS : 0 < S) : 0 < gainFactor d S :=
  lt_min (inv_pos.mpr (mul_pos (by norm_num) (PaySmall.cost_pos d hS)))
    (PaySurface.surfaceConstant_pos d hS)

/-- The interface gain is uniform in the depth, repulsion and side.
The small-density cutoff is independent of the chosen scale. -/
theorem surface_payment (hu : 0 < U) (hb : b ∈ Set.Ioo (0:ℝ) (1/8))
    (hx : amp G U b c₅ s X ≠ 0) (hs : s ∈ leaves G) (hscale : G.scale U 0 ≤ 2*S)
    (hh : h ≤ torusSites d L) (hX : X.card = torusSites d L - h)
    (hpos : 1 ≤ h) (hlight : (h:ℝ) ≤ rhoStarConst d / 4 * ExactHubbard.volume d U L) :
    gainFactor d S * surfaceScale d h ≤ P G U s X + Jcost G U b c₅ s X := by
  have hpow := (RoundDrop.scale_pos d hpos).le
  rcases le_total (fullVolume G U s) ((h:ℝ)/(48*rhoStarConst d)) with hv|hv
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hpow).trans
      (PaySmall.pay_small G hu hb hx hs hscale hh hX hpos hv)
  have hhalf : fullVolume G U s ≤ ExactHubbard.volume d U L / 2 := by
    apply le_of_mul_le_mul_left _ (Sec1.rhoStarConst_pos d)
    linarith only [full_volume_upper G hu hb hx hs hh hX,hlight]
  exact (mul_le_mul_of_nonneg_right (min_le_right _ _) hpow).trans
    ((PaySurface.pay_surface G hu hscale s X hv hhalf).trans
      (le_add_of_nonneg_right (J_nonnegative G hu b c₅ s X)))

end OneDrop.Torus
#print axioms OneDrop.Torus.surface_payment
