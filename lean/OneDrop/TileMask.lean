-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.Tiles

@[expose] public section
noncomputable section
namespace OneDrop.Patchwork
open Filter Topology HubbardCoexistence HubbardFerro FixedU
open ExactHubbard (Ensemble volume chargeOp smoothCharge variationSet)
open OneDrop.Torus
open FromZero (Potential Realization RotationAt Setup Applies)
open scoped Classical


open OneDrop.Clearing (ratio defects doubles site site_nn site_total)
open WeakExchange (Law Region)
open WeakExchange.Outside (unifSiteLaw)
variable {d : Dim} {L q : ℕ} [NeZero L] [NeZero q] (period : q ∣ L) {U R C ε : ℝ}

/-- Use one family of small-torus shifts simultaneously on every tile. -/
def strip (R : ℝ) (t : V d q) : Region d L :=
  Finset.univ.filter fun x => MeanMask.mask R t (project (d := d) period x) ≠ 1

def angle (R : ℝ) (t : V d q) (x : V d L) :=
  Real.arccos (MeanMask.mask R t (project (d := d) period x))

def clear (R : ℝ) (t : V d q) (f : Ensemble d L) :=
  ExactHubbard.Join.run (angle (d := d) period R t) f (strip (d := d) period R t).toList

theorem factor_eq (R : ℝ) (t : V d q) (x : V d L) :
    ExactHubbard.Join.factor (angle (d := d) period R t) (strip (d := d) period R t).toList x =
      MeanMask.mask R t (project (d := d) period x) := by
  have h := MeanMask.mask_mem R t (project (d := d) period x)
  unfold ExactHubbard.Join.factor
  by_cases hx : MeanMask.mask R t (project (d := d) period x) = 1
  · simp [strip,hx]
  · simp only [strip, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ,
      true_and,ite_eq_left hx,angle,Real.cos_arccos ((by norm_num : (-1:ℝ) ≤ 0).trans h.1) h.2]

theorem strip_prob (hr : 1 ≤ R) (x : V d L) :
    (unifSiteLaw d q).mean (fun t => if x ∈ strip (d := d) period R t then (1:ℝ) else 0)
      ≤ ratio d R q := by
  simpa only [strip,Clearing.strip,Finset.mem_filter,Finset.mem_univ,true_and] using
    Clearing.strip_prob hr (project (d := d) period x)

lemma project_adj {x y : V d L} (hq : 4 ≤ q) (h : (torusGraph d.toNat L).Adj x y) :
    (torusGraph d.toNat q).Adj (project (d := d) period x) (project (d := d) period y) := by
  have _ : Fact (1 < q) := ⟨by omega⟩
  have hi (z : V d q) (i : Fin d.toNat) : z ≠ z + Pi.single i 1 := by
    intro he
    have ha := congrFun he i
    simp at ha
  obtain ⟨i,ha|ha⟩ := h.2
  · rw [ha,project_step]
    exact ⟨hi _ _,i,Or.inl rfl⟩
  rw [ha,project_step]
  exact ⟨(hi _ _).symm,i,Or.inr rfl⟩

end OneDrop.Patchwork
#print axioms OneDrop.Patchwork.factor_eq
#print axioms OneDrop.Patchwork.project_adj
