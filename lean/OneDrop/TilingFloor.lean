-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.SteepEnd
public import OneDrop.StrongSlope
public import OneDrop.CutTheorem
public import OneDrop.Energy

@[expose] public section
noncomputable section
namespace OneDrop.Dense

open Filter Topology HubbardCoexistence HubbardFerro FixedU
open OneDrop.Torus
open ExactHubbard (Ensemble volume)
open FromZero (Potential Applies RotationAt Realization setupFor)
open scoped Classical

variable {d : Dim} {L : ℕ} [NeZero L] {Z : Potential d L} {U ν c C a ε : ℝ}

/-- The finite-tiling comparison alone implies the energy lower bound
on every signed sector. This step precedes the undoped upper trial. -/
theorem tilted_sectors (hC : 0 < C) (hU : 4*d.toReal + C ≤ U)
    (hu : 0 < U) (hR : 1 ≤ polaronR d U) (hm : 0 ≤ scaledSlope d U)
    (ht : tiling d U C ε)
    (hmin : ∀ x ∈ Steep.domain d U, 0 ≤ Steep.physical d U x - scaledSlope d U * x)
    (hL : upperSide L) (hl : 1 ≤ ell d U L) :
    ∀ n : ℕ, n ≤ 2 * torusSites d L →
      -(ε * ell d U L ^ (d.toNat - 1)) - C / ell d U L * max (signedCharge d L n) 0 ≤
        sectorValue d U L n := by
  have hv : IsEvenTorusSize L :=
    ⟨hL.1,even_iff_two_dvd.mpr ((by decide : 2 ∣ 4).trans hL.2)⟩
  have h (i : ℕ) (hi : i ≤ torusSites d L) := hole_floor hu hl ht hL hi hmin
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
  intro n hn
  have q := ha n hn
  rw [show 2 * (C/2) = C by ring] at q
  exact q

theorem lower_of_tiling (h : ∀ d, TilingLaw d) : Cut.LowerLaw := by
  intro d
  obtain ⟨C,hC,ht⟩ := h d
  obtain ⟨e,he,hbound⟩ := radius_error d (fun U ε => tiling d U C ε) ht
  obtain ⟨_,_,hr⟩ := cut_potential_realization d
  refine ⟨C,hC,e,he,?_⟩
  filter_upwards [hbound,hr,scaledSlope_eventually_nonneg d,FromZero.radius_large d,
    eventually_ge_atTop (4*d.toReal+C),eventually_gt_atTop (0:ℝ),physical_min d]
    with U hU hy hm hR hu hp hmin
  intro L inst hL hl
  obtain ⟨Y,hY⟩ := hy L hL.2
  exact torusLower_of_sectorValue hp hY (tilted_sectors hC hu hp hR hm hU hmin hL hl)

theorem cut_of_tiling (h : ∀ d, TilingLaw d) : Cut.lemma_2_7 :=
  Cut.lemma_2_7_of_lower (lower_of_tiling h)

end OneDrop.Dense
#print axioms OneDrop.Dense.lower_of_tiling
#print axioms OneDrop.Dense.cut_of_tiling
