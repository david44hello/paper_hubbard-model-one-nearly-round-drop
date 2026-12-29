-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Version 0.10. Make one physical register and measurement for both coefficients in Proposition 3.4.
module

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
theorem both_samples {p p₁ q n : ℕ} [NeZero p] [NeZero p₁]
    {R w μ δ τ η : ℝ} (hp : CellSurface.CellParams L p (Exterior.side R))
    (hτ : 0 < τ) (Z : Region d L) (F : Heat.Family (Fin n) d L)
    (hf : nsq F = 1) (K : Cells d L R w) (W₀ W : Window) :
    ∃ T : SpinTable d L, sampled (n := n) (R := R) (w := w)
      p p₁ q hp W₀ W μ δ τ η d Z F K T ∧
      ∀ u, T.avg (fun e => e.post.mean u) = ∑ k, ∑ a, u (holes a) * ‖coord F k a‖^2 := by
  cases d with
  | d3 => exact cubic_both hp hτ Z F hf K W₀ W q μ δ η
  | d2 =>
    obtain ⟨A,hA⟩ := PlanarCost.planar_both p (Exterior.side R) q hf Z K W₀ W μ δ τ η
    obtain ⟨B,hB⟩ := PlanarCost.planar_both p₁
      (SquareTJ.Statements2D.largeCellSide2D R (1/100) w) q hf Z K W₀ W μ δ τ η
    refine ⟨PlanarCost.halfTable A B,⟨A,B,hA,hB,rfl⟩,?_⟩
    intro u
    rw [PlanarCost.halves,hA.1.positions,hB.1.positions]
    ring

theorem Reading.exists_valid (A : Trial d L) (hL : admissibleSide L)
    (hτ : 0 < A.windows.τ) (ψ : Vec d L) (hn : ‖ψ‖ = 1) (V₀ : Region d L) :
    ∃ B : Reading d L, B.valid A ψ hn V₀ := by
  letI : NeZero A.p := A.nz
  letI : NeZero A.p₁ := A.nz₁
  have heven := even_iff_two_dvd.mpr ((by decide : 2 ∣ 4).trans (dyadic_four hL).2)
  obtain ⟨g,hg⟩ := exists_localGauge (torusGraph d.toNat L) (torus_bipartite d.toNat L heven)
  obtain ⟨n,P,hP⟩ := ExactHubbard.Leaf.recorded_exists
    (filled V₀ (pureState (d := d) ψ hn))
  obtain ⟨T,hT,hpos⟩ := both_samples (p₁ := A.p₁) (q := A.G.q) (R := A.R)
    (μ := A.μ) (δ := A.windows.δ) (η := A.par.η) A.small hτ V₀ᶜ
    (family P g) (register_unit P hg) A.K A.W₀ A.W
  exact ⟨⟨n,P,g,hg,T⟩,hP,original_matches (S := T) hn hP hg hpos,hT⟩

end OneDrop.Pairs
#print axioms OneDrop.Pairs.both_samples
#print axioms OneDrop.Pairs.Reading.exists_valid
