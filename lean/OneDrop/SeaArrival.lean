-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.MakeRecord
public import OneDrop.SeaMotion
import Mathlib

@[expose] public section
noncomputable section

namespace OneDrop.Shell.Joining

open Filter Topology HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardRegion (Direction Lattice)
open ExactHubbard ExactHubbard.Coherent
open FixedU (V Op Recorded SetOfSites)
open WeakExchange (Region kinetic occupation)
open scoped Classical

set_option autoImplicit false

/-- One window sea supplies both kinetic estimates and agrees on every deep
region for at least half the translations. The cutoff in the torus side is
uniform over all local gauges and all choices of translation signs. -/
theorem eventually_sea_arrival (d : Dim) (U : ℝ) (hU : 0 < U)
    (hR : seaSamplingThreshold d ≤ polaronR d U)
    (ν : ℝ) (hν : 0 < ν) (ε : ℝ) (hε : 0 < ε)
    (p : Direction) (hp : ‖p‖ = 1) (A : Finset (Lattice d)) :
    ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], 4 ∣ L →
    ∀ v : TJConf (V d L) → ℝ, IsLocalGauge (torusGraph d.toNat L) v →
    ∀ (u : V d L → FixedU.Occupation d L → ℝ)
      (hu : ∀ t, FixedU.Spin.shiftSigns (d := d) t (u t)),
    ∃ F : Ensemble d L, ∃ k : ℕ, ∃ χ : Recorded d L k, ∃ T : SetOfSites d L,
      torusSites d L ≤ 2 * T.card ∧ LowRecord U ν ε F χ v ∧
      (∀ i, F.v i ∈ projectedSpace (V d L)) ∧
      (∀ t ∈ T, ∀ E : Region d L, E ⊆ placed A L →
        polaronR d U ^ 2 * kinetic d E (projectedFamily (movedRecord χ (hu t)) v) ≤
          (kappaConst d * rhoStarConst d - RoundDrop.aCost d) * regionVol (d := d) U E ∧
        polaronR d U ^ 2 * kinetic d E (projectedFamily (movedRecord (numbered χ) (hu t)) v) ≤
          (kappaConst d * rhoStarConst d - RoundDrop.aCost d) * regionVol (d := d) U E) ∧
      ∀ t ∈ T, ∀ (a : Parameters d) (r : ℝ) (Φ : ElectronOp ↥A),
        SameSea a r (polaronR d U) p A Φ →
        ∀ X : Ensemble d L,
          (∀ B : Op d L, X.avg B = stateExpect (pullOp (spinMap (wrapSite A L)) B) Φ) →
        ∀ Y : Region d L, (∀ y ∈ Y, ∃ x : ↥A, wrapSite A L x = y ∧
          scaledPoint (polaronR d U) x.val ∈ deep a r (a.D + 1)) →
          Join.Same Y X (moved F t) := by
  have hlim : Tendsto (fun L : ℕ =>
      100 * (d.toNat : ℝ) ^ 2 * polaronR d U ^ 2 / L) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [eventually_many_translates A,
    eventually_gt_atTop (2 * padding A + Cut.s₀ d),
    hlim.eventually (ge_mem_nhds (lt_min zero_lt_one hε))] with L hT hsize hsmall
  intro inst hL v hv u hu
  have heven : IsEvenTorusSize L :=
    ⟨Nat.le_of_dvd (NeZero.pos L) hL, even_iff_two_dvd.mpr ((by decide : 2 ∣ 4).trans hL)⟩
  obtain ⟨T, hhalf, hgood⟩ := @hT inst
  obtain ⟨B, hB, hadj⟩ := exists_window_boundary d L
  have hinv (x : ↥(window d L)) : reprWindow (windowEquiv d L x) = x :=
    (windowEquiv d L).symm_apply_apply x
  obtain ⟨Ψ, hs, hproj, hholes, hmom, hbond⟩ :=
    exists_lattice_sea p hp (polaronR d U) hR (window d L)
  obtain ⟨F, hF, hdef, havg, _, _, _, _, k, χ, hχ, _⟩ :=
    lift_density_with_records (windowEquiv d L).injective hs hproj
  have hedge := fun x y => (hbond x y).2
  obtain ⟨hocc, hcost⟩ := sea_torus_cost heven.1 hU (windowEquiv d L) hB
    (fun x y hx hxy => by
      simpa only [hinv] using hadj (windowEquiv d L x) hx (windowEquiv d L y) hxy)
    hs hproj hholes hedge hF havg hχ hv
  change occupation d Finset.univ (projectedFamily χ v) = rhoStarConst d * volume d U L at hocc
  have hvol := (FromZero.volume_pos d L hU).le
  have hlow : LowRecord U ν (min 1 ε) F χ v := by
    refine LowRecord.of_bounds hχ hdef hU heven hv ?_ ?_ ?_ (min_le_left _ _)
    · rw [hocc]
      exact mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_left (Sec1.rhoStarConst_pos d).le (sub_le_self 1 hν.le)) hvol
    · rw [hocc]
      exact mul_le_of_le_one_left hvol (Sec1.rhoStar_lt_one d).le
    · exact hcost.trans (mul_le_mul_of_nonneg_right hsmall hvol)
  refine ⟨F, k, χ, T, hhalf, ?_, hF, ?_, ?_⟩
  · have hle := mul_le_mul_of_nonneg_right (min_le_right (1 : ℝ) ε) hvol
    exact { hlow with energy := hlow.energy.trans hle, surface := hlow.surface.trans hle }
  · intro t ht
    exact sea_subset_kinetic_moved heven.1 hU hs hproj hedge hF havg t hdef hχ (hu t) hv
      hsize (hgood t ht)
  · intro t ht a r Φ hΦ X hX
    exact hΦ.same_moved_window hsize t (hgood t ht) hX havg hmom

#print axioms eventually_sea_arrival

end OneDrop.Shell.Joining
