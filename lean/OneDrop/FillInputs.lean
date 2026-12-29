-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.SeamInputs
public import OneDrop.FrontRecord
public import OneDrop.DrawZones
public import OneDrop.GuardFit
import HubbardSurface.Sec1Constants
import Mathlib

@[expose] public section
noncomputable section
namespace OneDrop.Shell.Joining

open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open WeakExchange WeakExchange.CellSurface WeakExchange.GlueAverage
open ExactHubbard ExactHubbard.Coherent
open FixedU (V SetOfSites Recorded)
open scoped Classical

variable {d : Dim} {L q p l n k j : ℕ} [NeZero L] {U ν ε : ℝ}
    {O Y₀ : Region d L} {X Y F : Ensemble d L}
    {ψ : Recorded d L n} {φ : Recorded d L k} {χ : Recorded d L j}
    {v : TJConf (V d L) → ℝ} {u : V d L → FixedU.Occupation d L → ℝ}
    {T : SetOfSites d L}

/-- Physical agreement for each draw supplies both recorded fronts. The enlarged
cube uses the original record and the five-cube uses the numbered record. -/
theorem SeamInputs.of_draws (hu : ∀ t, FixedU.Spin.shiftSigns (d := d) t (u t))
    (hL : 4 ∣ L) (hg : IsLocalGauge (torusGraph d.toNat L) v)
    (hψ : X.RecordedBy ψ) (hpX : ∀ i, X.v i ∈ projectedSpace (V d L))
    (hdX : ∀ i, FromZero.Patch.Definite (d := d) (X.v i))
    (hpF : ∀ i, F.v i ∈ projectedSpace (V d L))
    (hY : LowRecord U ν ε Y φ v) (hF : LowRecord U ν ε F χ v)
    (hT : torusSites d L ≤ 2*T.card)
    (hs : ∀ t ∈ T, ∀ z : GlueAverage.Draw d L q p l,
      let I := left O z
      Join.Same (Iᶜ ∪ rim d I) X (moved F t))
    (hb : ∀ t ∈ T, ∀ z ∈ surfaceCubes d q O, ∀ E : Region d L,
      (E = WeakExchange.enlarged d L q z ∨ E = Absorb.fiveCube d L q z) →
      polaronR d U ^ 2 * kinetic d E (projectedFamily (movedRecord χ (hu t)) v) ≤
        seaLimit d * ((q:ℝ)/polaronR d U)^d.toNat ∧
      polaronR d U ^ 2 * kinetic d E (projectedFamily (movedRecord (numbered χ) (hu t)) v) ≤
        seaLimit d * ((q:ℝ)/polaronR d U)^d.toNat) :
    SeamInputs U ν ε q p l O v hu X Y F ψ φ χ T := by
  have hm (t : V d L) (ht : t ∈ T) (z : GlueAverage.Draw d L q p l) :=
    Front.matches_moved (W := left O z) hL hg hpX hpF hdX hF.definite hψ hF.record
      (hs t ht z) (hu t)
  exact {
    gauge := hg
    shell := hψ
    sectors := LiftDensity.sectorMixture hdX hψ v
    dense := hY
    sea := hF
    half := hT
    fronts := fun t ht z => (hm t ht z).1
    numberedFronts := fun t ht z => (hm t ht z).2
    enlarged := fun t ht z hz => (hb t ht z hz _ (Or.inl rfl)).1
    five := fun t ht z hz => (hb t ht z hz _ (Or.inr rfl)).2 }

/-- The snapped exterior lies within 4q of the omitted region. One outgoing
bond suffices to include the inner rim in the same 20q guard. -/
private lemma left_boundary_subset_guard (hp : CellParams L p l) (hl : 2*l ≤ q)
    (Y₀ : Region d L) (z : GlueAverage.Draw d L q p l) :
    (left (shellBase q Y₀) z)ᶜ ∪ rim d (left (shellBase q Y₀) z) ⊆
      thicken d (20*q) Y₀ := by
  have hq : (1:ℝ) ≤ q := by
    have := hp.l_pos
    exact_mod_cast (show 1 ≤ q by omega)
  have hi := compl_left_shellBase_subset hp hl Y₀ z
  have hr := (rim_subset_thicken_compl (left (shellBase q Y₀) z)).trans
    ((Crude.thicken_mono le_rfl hi).trans (Crude.thicken_thicken_subset Y₀))
  apply Finset.union_subset
  · exact hi.trans (Crude.thicken_mono (by linarith only [hq]) (Finset.Subset.refl Y₀))
  · exact hr.trans (Crude.thicken_mono (by linarith only [hq]) (Finset.Subset.refl Y₀))

private lemma sea_coeff_nonneg (d : Dim) :
    0 ≤ kappaConst d * rhoStarConst d - RoundDrop.aCost d := by
  have hρ := Sec1.rhoStarConst_pos d
  have hK := Sec1.kinConstK_pos d
  rw [RoundDrop.aCost, sub_nonneg, ← div_le_iff₀ hρ, Sec1.kappa_eq_formula]
  exact le_add_of_nonneg_left (by positivity)

/-- Agreement and the two volume bounds on the fixed guard suffice for every
draw of the shell and all surface cubes, with the same translations and signs. -/
theorem SeamInputs.of_guard (hu : ∀ t, FixedU.Spin.shiftSigns (d := d) t (u t))
    (hL : 4 ∣ L) (hg : IsLocalGauge (torusGraph d.toNat L) v)
    (hψ : X.RecordedBy ψ) (hpX : ∀ i, X.v i ∈ projectedSpace (V d L))
    (hdX : ∀ i, FromZero.Patch.Definite (d := d) (X.v i))
    (hpF : ∀ i, F.v i ∈ projectedSpace (V d L))
    (hY : LowRecord U ν ε Y φ v) (hF : LowRecord U ν ε F χ v)
    (hT : torusSites d L ≤ 2*T.card)
    (hU : 0 < U) (hd : q ∣ L) (hp : CellParams L p l) (hl : 2*l ≤ q)
    (hs : ∀ t ∈ T, Join.Same (thicken d (20*q) Y₀) X (moved F t))
    (hb : ∀ t ∈ T, ∀ E ⊆ thicken d (20*q) Y₀,
      polaronR d U ^ 2 * kinetic d E (projectedFamily (movedRecord χ (hu t)) v) ≤
        (kappaConst d * rhoStarConst d - RoundDrop.aCost d) * WeakExchange.vol d (polaronR d U) E ∧
      polaronR d U ^ 2 * kinetic d E (projectedFamily (movedRecord (numbered χ) (hu t)) v) ≤
        (kappaConst d * rhoStarConst d - RoundDrop.aCost d) * WeakExchange.vol d (polaronR d U) E) :
    SeamInputs U ν ε q p l (shellBase q Y₀) v hu X Y F ψ φ χ T := by
  refine SeamInputs.of_draws hu hL hg hψ hpX hdX hpF hY hF hT ?_ ?_
  · intro t ht z I S hS
    exact hs t ht S (hS.trans (left_boundary_subset_guard hp hl Y₀ z))
  intro t ht z hz E hE
  have hR := HubbardSurface.polaronR_pos d hU
  have hzone : E ⊆ thicken d (20*q) Y₀ ∧
      WeakExchange.vol d (polaronR d U) E ≤ 125 * ((q:ℝ)/polaronR d U)^d.toNat := by
    rcases hE with rfl | rfl
    · exact ⟨enlarged_shellBase_subset hd Y₀ hz,
        vol_enlarged_le hR hd (Finset.mem_filter.mp hz).1⟩
    · exact ⟨fiveCube_shellBase_subset hd Y₀ hz, vol_fiveCube_le hR hd z⟩
  have hprice : (kappaConst d * rhoStarConst d - RoundDrop.aCost d) *
      WeakExchange.vol d (polaronR d U) E ≤
      seaLimit d * ((q:ℝ)/polaronR d U)^d.toNat := by
    rw [seaLimit, mul_comm 125, mul_assoc]
    exact mul_le_mul_of_nonneg_left hzone.2 (sea_coeff_nonneg d)
  obtain ⟨hχ, hn⟩ := hb t ht E hzone.1
  exact ⟨hχ.trans hprice, hn.trans hprice⟩

end OneDrop.Shell.Joining

#print axioms OneDrop.Shell.Joining.SeamInputs.of_draws
#print axioms OneDrop.Shell.Joining.SeamInputs.of_guard
