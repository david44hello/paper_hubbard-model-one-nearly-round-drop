-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.MeasuredCost
public import OneDrop.ExtraRead
public import OneDrop.JointGrid
public import OneDrop.FixedSpinBill


@[expose] public section
noncomputable section
namespace OneDrop.Pairs
open Filter HubbardCoexistence HubbardFerro FixedU WeakExchange
open WeakExchange.TruncatedPair WeakExchange.HotCubes
open FromZero FromZero.Patch FromZero.Leaf
open ExactHubbard (Draw)
open OneDrop.Torus OneDrop.Boundary
open scoped Classical

variable {d : Dim} {L : ℕ} [NeZero L] {A : Trial d L} {f : Vec d L}
    {B : GridPlan d} {S c b ε D F : ℝ}


open OneDrop.Uniform (cubeFee)
variable {W : Window} {x α η cT cp c₀ C₁ Cw : ℝ} {Y : Pair d L → ℝ}

theorem Trial.actual_shift (hR : 0 < A.R) (hw : 0 < A.par.w) (hF : 0 < F) :
    A.shiftCost A.W (fun Q => Q.excess A.W A.R A.μ Finset.univ) F := by
  intro p Q I _ _ X h
  have h₀ : 0 < ell d A.U L := div_pos (Nat.cast_pos.mpr (NeZero.pos L)) hR
  have hfee : 0 < Uniform.fee d A.par.w := mul_pos (MeanMask.cost_pos d) (by positivity)
  unfold shift
  rw [Uniform.shift_on p I _ hR]
  refine h.trans (le_trans (add_le_add (le_add_of_nonneg_right ?_) le_rfl)
    (le_add_of_nonneg_right ?_))
  · exact mul_nonneg (div_pos hfee h₀).le (p.localTrace_nonneg _)
  · unfold WeakExchange.vol; positivity

namespace Experiment

variable (E : Experiment A f) (Q : E.PairFamily)

def Paid (W : Window) (Y : Pair d L → ℝ) (C₁ Cw ε x : ℝ) : Prop :=
  (∀ s ω, E.isCollar s ω (Q s ω)) ∧
  E.measuredCost Q W Y C₁ Cw ε x ∧
  E.measuredCost Q A.W (fun J => J.excess A.W A.R A.μ Finset.univ) C₁ Cw ε x

/-- The two comparisons use exactly the same shifted threshold and
exactly the same realizations on every label. -/
theorem exists_paid (ha : A.compatible B S) (h : A.CollarReady c b ε D)
    (hW : A.InnerReady W ε) (hA : A.InnerReady A.W ε)
    (hshift : A.shiftCost W Y F) (hx : 0 < D) (hF : 0 < F)
    (hu : 0 < A.U) (hb : A.par.b ∈ Set.Ioo (0:ℝ) (1/8))
    (hh : A.h ≤ torusSites d L) (hf : f ∈ sectorH d L A.h) :
    ∃ Q : E.PairFamily, E.Paid Q W Y (headCost d c)
      (sideCost d c b A.par.w A.par.ζc) ε (rate d (D+F)) :=
  ⟨E.collarFamily ha h.width h.grow c b, fun s ω =>
    (E.collarFamily_spec ha h.width h.grow c b s ω).1,
    E.collar_measured ha h hW hshift (add_pos hx hF) hu hb hh hf,
    E.collar_measured ha h hA (Trial.actual_shift (ActualSea.radius_pos ha)
      (lt_of_lt_of_le (by norm_num) h.width) hF) (add_pos hx hF) hu hb hh hf⟩

variable {E : Experiment A f} {Q : E.PairFamily}

theorem Paid.fixed (h : E.Paid Q W Y C₁ Cw ε x) (s : A.Leaf f)
    (u : Draw d A.G.q) (r : Absorb.Radii A.G.M) (i : Fin (E.read s u).table.n) :
    Uniform.FeeReplacement Y W A.K A.shift A.par.η C₁ A.par.C₂ Cw ε
      (x*A.h/ell d A.U L) A.G.q (inside A.G s.val r.val) (A.interiorLaw s.val r).complRegion
      (E.retained s ⟨u,r,∅,i⟩) := by
  refine ⟨fun I => Q s ⟨u,r,Iᶜ,i⟩,fun I _ => ?_,?_⟩
  · obtain ⟨_,_,_,_,hp⟩ := h.1 s ⟨u,r,Iᶜ,i⟩
    dsimp only at hp
    rw [compl_compl] at hp
    exact hp
  · simp only [Law.mean_complRegion,compl_compl]
    exact h.2.1 s u r i

end Experiment
end OneDrop.Pairs

#print axioms OneDrop.Pairs.Experiment.exists_paid
#print axioms OneDrop.Pairs.Experiment.Paid.fixed
