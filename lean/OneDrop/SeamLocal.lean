-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.SeamWitness
public import OneDrop.BoxValue
public import OneDrop.RegionLaw
public import OneDrop.JoinCollapse
public import OneDrop.JoinUpper
public import FromZero.ClipEnergy
public import WeakExchange.JointHotCutBridge
import Mathlib

@[expose] public section
noncomputable section
namespace OneDrop.Shell.Joining
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface ExactHubbard ExactHubbard.Coherent
open WeakExchange.JointState
open scoped Matrix ComplexConjugate

open MeasureTheory Join Leaf Restore Reading
open scoped ComplexOrder


open FromZero (Potential Setup Applies)
open FromZero.Patch (box box_slope box_same adjusted background localRate)

variable {d : Dim} {L : ℕ} [NeZero L] {U μ R c η : ℝ} {D₀ : Setup}
    {Z : Potential d L} {I J Ω S : SetOfSites d L} {f g Ξ : Ensemble d L}

def layerFee (D₀ : Setup) (U : ℝ) (I J : SetOfSites d L) :=
  localRate d D₀.C₀ / polaronR d U ^ d.toNat * edgeSize (d := d) I J +
    2 * (D₀.C / U) * regionVol (d := d) U (I ∪ J)ᶜ

def excessCharge (Ω J : SetOfSites d L) (Ξ : Ensemble d L) :=
  Ξ.avg (ExactHubbard.chargeOp (d := d) Ω) - Ξ.avg (ExactHubbard.chargeOp (d := d) J)

/-- Preserve the shell away from the locally modified cells. -/
lemma clipped_no_double (hd : ∀ x ∈ I ∩ Ω, f.avg (doubleOp x) = 0)
    (hi : Join.Same I Ξ (clip R S I f)) (hj : ∀ x ∉ I ∪ J, Ξ.avg (doubleOp x) = 0) :
    ∀ x ∈ Ω, x ∉ J → Ξ.avg (doubleOp x) = 0 := by
  intro x hx hn
  by_cases hm : x ∈ I
  · rw [hi I (Finset.Subset.refl _) _ (Join.local_double hm),clip,
      run_double _ _ _ _ (Finset.nodup_toList _),hd x (Finset.mem_inter.mpr ⟨hm,hx⟩),mul_zero]
  exact hj x (fun hh => (Finset.mem_union.mp hh).elim hm hn)

lemma same_inter {A B : SetOfSites d L} (h : Join.Same A f g) (hb : B ⊆ A) :
    FromZero.Patch.Same B f g :=
  fun _ hs => h _ (Finset.Subset.trans hs hb)

/- Reducing the chemical potential by η charges signed vacancies outside
the dense region. The dense box itself is priced at the exact slope. -/
set_option maxHeartbeats 1300000 in
theorem Seam.regional
    (ha : Applies D₀ U Z) (hclose : |background d U - exchangeDensity d.toNat| ≤ D₀.C / U)
    (hg : Gap (d := d) I J)
    (hΩ : ∀ x ∉ I ∪ J, ∀ y ∉ Ω, (D₀.s₀ : ℝ) < torusDist (x - y))
    (hJ : J ⊆ Ω)
    (hd : ∀ x ∈ I ∩ Ω, f.avg (doubleOp x) = 0)
    (hclip : box Z U (μ-η) (clip R S I f) I - box Z U (μ-η) f I =
      box Z U (μ-η) (clip R S I f) (I ∩ Ω) - box Z U (μ-η) f (I ∩ Ω))
    (h : Seam Z U (μ-η) (adjusted d D₀ U (μ-η)) R I J S f g c) :
    ∃ Ξ : Ensemble d L, Join.Same I Ξ (clip R S I f) ∧ Join.Same J Ξ g ∧
      (∀ x ∈ Ω, x ∉ J → Ξ.avg (doubleOp x) = 0) ∧
      box Z U μ Ξ Ω + η * excessCharge Ω J Ξ ≤
        box Z U (μ-η) f (I ∩ Ω) + chargeEdge U f I +
        (box Z U μ g J + chargeEdge U g J) + c + layerFee D₀ U I J := by
  obtain ⟨Ξ,hI,hJ',hn,hprice⟩ := h
  refine ⟨Ξ,hI,hJ',clipped_no_double hd hI hn,?_⟩
  rw [layer_avg] at hprice
  have hb := trial_upper_local (m := μ-η) ha hclose hg hn hΩ
  have hz := ha.2.2.1
  have hq := hJ' J (Finset.Subset.refl _) _ (chargeOp_local J)
  rw [Finset.inter_eq_left.mpr hJ,box_same hz (same_inter hI Finset.inter_subset_left),
    box_same hz (same_inter hJ' (Finset.Subset.refl _)),
    box_slope Z U μ (μ-η) Ξ Ω,box_slope Z U μ (μ-η) g J] at hb
  unfold excessCharge layerFee
  rw [hq]
  linarith only [hb,hprice,hclip]

end OneDrop.Shell.Joining
#print axioms OneDrop.Shell.Joining.Seam.regional
