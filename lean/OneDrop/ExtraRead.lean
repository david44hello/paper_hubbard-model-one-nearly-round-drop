-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.FourPlane
public import OneDrop.FourCube
public import OneDrop.TableReduce
public import OneDrop.DualReading
public import OneDrop.PlanarBoth
public import OneDrop.CubicBoth
public import OneDrop.Energy
public import FromZero.JointSample
public import FromZero.DirectRegister
public import ExactHubbard.EraseAll

@[expose] public section
noncomputable section
namespace OneDrop.Pairs

open HubbardCoexistence HubbardFerro FixedU HubbardCoexistence.Phys
open ExactHubbard.Coherent FromZero.Patch
open WeakExchange WeakExchange.Absorb FixedU.Marginal FixedU.BeforeCut
open scoped Classical
variable {d : Dim} {L : ℕ} [NeZero L]

set_option maxHeartbeats 900000 in
/-- The mixing in dimension two is done after including the two
price functions in each partition's list of observables. -/
theorem four_samples {p p₁ q n : ℕ} [NeZero p] [NeZero p₁]
    {R w μ μ' δ τ η : ℝ} (hp : CellSurface.CellParams L p (Exterior.side R))
    (hτ : 0 < τ) (Z : Region d L) (F : Heat.Family (Fin n) d L)
    (hf : nsq F = 1) (K : Cells d L R w) (W₀ W W₁ : Window) :
    ∃ T : SpinTable d L, sampled (n := n) (R := R) (w := w)
      p p₁ q hp W₀ W μ δ τ η d Z F K T ∧
      sampled (n := n) (R := R) (w := w) p p₁ q hp W₁ W μ' δ τ η d Z F K T ∧
      ∀ u, T.avg (fun e => e.post.mean u) = ∑ k, ∑ a, u (holes a) * ‖coord F k a‖^2 := by
  cases d with
  | d3 => exact cubic_both_twice hp hτ Z F hf K W₀ W W₁ q μ μ' δ η
  | d2 =>
    obtain ⟨A,hA⟩ := PlanarCost.planar_both_twice p (Exterior.side R) q hf Z K W₀ W W₁ μ μ' δ τ η
    obtain ⟨B,hB⟩ := PlanarCost.planar_both_twice p₁
      (SquareTJ.Statements2D.largeCellSide2D R (1/100) w) q hf Z K W₀ W W₁ μ μ' δ τ η
    refine ⟨PlanarCost.halfTable A B,⟨A,B,hA.1,hB.1,rfl⟩,⟨A,B,hA.2,hB.2,rfl⟩,?_⟩
    intro u
    rw [PlanarCost.halves,hA.1.1.positions,hB.1.1.positions]
    ring

def Reading.extra (B : Reading d L) (A : Trial d L) (V₀ : Region d L) (W₁ : Window) (μ' : ℝ) :=
  letI : NeZero A.p := A.nz
  letI : NeZero A.p₁ := A.nz₁
  sampled (n := B.n) (R := A.R) (w := A.par.w) A.p A.p₁ A.G.q A.small W₁ A.W μ'
    A.windows.δ A.windows.τ A.par.η d V₀ᶜ B.waves A.K B.table

theorem Reading.with_extra (A : Trial d L) (hL : admissibleSide L)
    (hτ : 0 < A.windows.τ) (ψ : Vec d L) (hn : ‖ψ‖ = 1) (V₀ : Region d L) (W₁ : Window) (μ' : ℝ) :
    ∃ B : Reading d L, B.valid A ψ hn V₀ ∧ B.extra A V₀ W₁ μ' := by
  letI : NeZero A.p := A.nz
  letI : NeZero A.p₁ := A.nz₁
  have heven := even_iff_two_dvd.mpr ((by decide : 2 ∣ 4).trans (dyadic_four hL).2)
  obtain ⟨g,hg⟩ := exists_localGauge (torusGraph d.toNat L) (torus_bipartite d.toNat L heven)
  obtain ⟨n,P,hP⟩ := ExactHubbard.Leaf.recorded_exists
    (filled V₀ (pureState (d := d) ψ hn))
  obtain ⟨T,hT,hT',hpos⟩ := four_samples (μ' := μ') (p₁ := A.p₁) (q := A.G.q) (R := A.R)
    (μ := A.μ) (δ := A.windows.δ) (η := A.par.η) A.small hτ V₀ᶜ
    (family P g) (register_unit P hg) A.K A.W₀ A.W W₁
  exact ⟨⟨n,P,g,hg,T⟩,⟨hP,original_matches (S := T) hn hP hg hpos,hT⟩,hT'⟩


namespace Experiment
variable {A : Trial d L} {f : Vec d L}

def extra (E : Experiment A f) (W₁ : Window) (μ' : ℝ) :=
  ∀ s t, (E.read s t).extra A (A.voidSet s.val t) W₁ μ'

/-- Keep the leaf law unchanged while prescribing the additional
moments on the same positive samples. -/
theorem with_extra (E : Experiment A f) (he : E.valid) (hL : admissibleSide L)
    (hτ : 0 < A.windows.τ) (W₁ : Window) (μ' : ℝ) :
    ∃ F : Experiment A f, F.valid ∧ F.extra W₁ μ' := by
  choose B hb he' using fun (s : A.Leaf f) (t : ExactHubbard.Draw d A.G.q) =>
    Reading.with_extra A hL hτ (A.vector f s) (E.unit s) (A.voidSet s.val t) W₁ μ'
  exact ⟨⟨E.leaves,E.weight,E.unit,B⟩,⟨he.1,he.2.1,hb⟩,he'⟩

end Experiment
end OneDrop.Pairs
#print axioms OneDrop.Pairs.Experiment.with_extra
