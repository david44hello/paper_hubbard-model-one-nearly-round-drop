-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.DenseCharge
public import FromZero.BandMass
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero.Leaf
open HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open Labels Match Contours Whitney HubbardCoexistence.Phys
open scoped Classical

variable {d : Dim} {L : ℕ} [NeZero L] {U b c : ℝ} {G : Layout d L}
    {t : G.Record} {X : Occupation d L} {I : SetOfSites d L} {r h : ℕ} {ψ : Vec d L}

private lemma dense_compl_near (hi : NearDense G t r I) (hm : r+10 ≤ G.M) :
    Iᶜ ⊆ zone (N G t) ((G.M+4)*G.q) := by
  intro x hx
  obtain ⟨_,y,hy,hxy⟩ := Finset.mem_filter.mp (outside_thick hi (Finset.mem_compl.mp hx))
  have hd := torusMaxDist_lt_of_mem_cube G.grid.positive
    (Nat.le_of_dvd (NeZero.pos L) G.grid.divides) (foot_mem G x)
    (self_mem_cube G.grid.positive (foot G x))
  refine in_zone.mpr ⟨y,hy,(Whitney.torusMaxDist_triangle x (foot G x) y).trans ?_⟩
  have hle := Nat.mul_le_mul_right G.q (show r+2 ≤ G.M by omega)
  rw [add_mul]
  omega

private lemma dense_compl_mass (hu : 0 < U) (hg : standard G U)
    (hb : b ∈ Set.Ioo (0:ℝ) (1/8)) (ht : t ∈ leaves G)
    (hX : amp G U b c t X ≠ 0) (ha : allowed (defects (d := d) X))
    (hi : NearDense G t r I) (hm : r+10 ≤ G.M) :
    ∑ z ∈ Iᶜ, realProb d X z ≤
      bandCost d G.M (G.scale U 0) * P G U t X +
      2 * G.scale U 0 ^ (d.toNat+2) * Jcost G U b c t X := by
  let w := 3*(G.M+6)
  have hn : N G t ⊆ zone (N G t) 0 := fun z hz => in_zone.mpr ⟨z,hz,by simp⟩
  have hh := near_mass G hu hb ht hX (dense_compl_near hi hm) hn
    (R := w*1*G.q) (by unfold w; exact le_of_eq (by ring))
  have hf := zone_bound G hu t X (w := w) (r := 1)
    (B := zone (N G t) (w*1*G.q)) (Finset.Subset.refl _) le_rfl
  have hw : (w:ℝ) = 3*((G.M:ℝ)+6) := by simp [w]
  rw [Nat.cast_one,one_pow,hw] at hf
  have hc := mul_le_mul_of_nonneg_right hf (densityCap_pos G hu).le
  have hs := sparse_total G hu hb hg.2.2.2.1 hX ha
  unfold densityCap at hc
  unfold sparseMass at hs
  unfold bandCost
  linarith only [hs,hc,hh]

/-- Charge inside the displaced dense region accounts for all holes up to
the crossing cost and the mass of marks in the exterior band. -/
theorem dense_short (hu : 0 < U) (hg : standard G U) (hb : b ∈ Set.Ioo (0:ℝ) (1/8))
    (ht : t ∈ leaves G) (hh : h ≤ torusSites d L)
    (hψ : ψ ∈ sectorH d L h) (hn : ‖ψ‖ = 1) (hs : Supported G U b c t ψ)
    (hi : NearDense G t r I) (hr : 10 ≤ r) (hm : r+10 ≤ G.M) :
    (h:ℝ) ≤ expect (chargeOp (d := d) I) ψ +
      crossFactor d * avg (d := d) ψ (selected (collar G t)) +
      bandCost d G.M (G.scale U 0) * avg (d := d) ψ (P G U t) +
      2 * G.scale U 0 ^ (d.toNat+2) * avg (d := d) ψ (Jcost G U b c t) := by
  rw [expect_charge,← Clean.avg_times,← Clean.avg_times,← Clean.avg_times,
    ← Clean.avg_plus,← Clean.avg_plus,← Clean.avg_plus]
  refine (avg_constant hn _).symm.le.trans (Clean.avg_mono_on fun X hx => ?_)
  have hcard : X.card = torusSites d L - h := by_contra fun he => hx (hψ X he)
  have ha := (charge_allowed (d := d) hh hcard).1
  have htotal := (Finset.sum_add_sum_compl I (realProb d X)).trans
    (real_hole_total (d := d) hh hcard)
  have hin := (abs_le.mp (cut_charge (dense_cut hi hr hm) ha)).1
  have hout := dense_compl_mass hu hg hb ht (fun he => hx (hs X he)) ha hi hm
  linarith only [htotal,hin,hout]

end FromZero.Leaf

#print axioms FromZero.Leaf.dense_short
