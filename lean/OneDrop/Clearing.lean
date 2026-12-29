-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.MeanMask
public import OneDrop.SeamVolume
public import OneDrop.CutPotential
public import FromZero.ClipTerms
public import FromZero.FilledSector
public import ExactHubbard.ChannelEffect

@[expose] public section
noncomputable section
namespace OneDrop.Clearing

open Filter Topology HubbardCoexistence HubbardFerro FixedU
open ExactHubbard (Ensemble)
open WeakExchange (Law Region)
open WeakExchange.Outside (unifSiteLaw)
open FromZero (Potential)
open scoped Classical

variable {d : Dim} {L : ℕ} [NeZero L] {U R C ε : ℝ}

def strip (R : ℝ) (t : V d L) : Region d L :=
  Finset.univ.filter fun x => MeanMask.mask R t x ≠ 1

def angle (R : ℝ) (t x : V d L) := Real.arccos (MeanMask.mask R t x)

def clear (R : ℝ) (t : V d L) (f : Ensemble d L) :=
  ExactHubbard.Join.run (angle (d := d) R t) f (strip (d := d) R t).toList

def ratio (d : Dim) (R : ℝ) (L : ℕ) := 8 * d.toNat * (R / L)

def defects (f : Ensemble d L) := ∑ x, ExactHubbard.Join.count f x

def doubles (f : Ensemble d L) := ∑ x, f.avg (doubleOp x)

theorem factor_eq (R : ℝ) (t x : V d L) :
    ExactHubbard.Join.factor (angle (d := d) R t) (strip (d := d) R t).toList x =
      MeanMask.mask R t x := by
  have h := MeanMask.mask_mem (d := d) R t x
  unfold ExactHubbard.Join.factor
  by_cases hx : MeanMask.mask R t x = 1
  · simp [strip,hx]
  · simp only [strip, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ,
      true_and,ite_eq_left hx,angle,Real.cos_arccos (by linarith only [h.1] : -1 ≤ MeanMask.mask R t x) h.2]

open ExactHubbard.Join in
theorem strip_prob (hr : 1 ≤ R) (x : V d L) :
    (unifSiteLaw d L).mean (fun t => if x ∈ strip (d := d) R t then (1:ℝ) else 0)
      ≤ ratio d R L := by
  let m := ⌈2*R⌉₊
  have hp := zero_lt_one.trans_le hr
  have h : ∀ t : V d L, x ∈ strip (d := d) R t →
      OneDrop.SeamVolume.CornerNear m t x := by
    intro t ht
    apply (OneDrop.SeamVolume.cornerNear_iff_dist _ _ _).mpr
    by_contra! hn
    exact (Finset.mem_filter.mp ht).2 (MeanMask.mask_one hp
      (fun j => (Nat.le_ceil _).trans (Nat.cast_le.mpr (hn j).le)))
  have hm : (m:ℝ) < 2*R+1 := Nat.ceil_lt_add_one (by positivity)
  refine le_trans ?_ ((OneDrop.SeamVolume.mean_cornerNear_le m x).trans ?_)
  · exact Law.mean_le _ fun t _ => by
      by_cases ht : x ∈ strip (d := d) R t
      · simp [ht,h t ht]
      · simp [ht]; split <;> norm_num
  · unfold ratio
    have hL : (0:ℝ) < L := Nat.cast_pos.mpr (NeZero.pos L)
    rw [← mul_div_assoc,div_le_div_iff_of_pos_right hL]
    have h' : (m:ℝ)+1 ≤ 4*R := by linarith
    exact (mul_le_mul_of_nonneg_left h' (by positivity : (0:ℝ) ≤ 2*d.toNat)).trans_eq (by ring)

end OneDrop.Clearing
#print axioms OneDrop.Clearing.factor_eq
#print axioms OneDrop.Clearing.strip_prob
