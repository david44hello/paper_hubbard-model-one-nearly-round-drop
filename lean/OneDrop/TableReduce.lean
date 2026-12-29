-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.Pairs
public import ExactHubbard.PlanarSample
public import FromZero.SpinRealization
import Mathlib

@[expose] public section
noncomputable section

namespace OneDrop.Pairs

open HubbardCoexistence HubbardFerro FixedU
open HubbardCoexistence.Phys (holes)
open ExactHubbard (Layout)
open ExactHubbard.Coherent
open WeakExchange WeakExchange.Absorb WeakExchange.CellSurface
open SquareTJ.Statements2D (largeCellSide2D)
open scoped Classical

variable {L n p p₁ : ℕ} [NeZero L] {R w μ δ τ η : ℝ} {W₀ W : Window}

section Planar

open PlanarCost

variable [NeZero p] [NeZero p₁] {q : ℕ} {F : Heat.Family (Fin n) .d2 L}
  {Z : Region .d2 L} {K : Cells .d2 L R w}

/-- The small-cell bad and empty charges are bounded by twice the mixed
averages because the large-cell contributions are nonnegative. -/
private theorem mix_planar {l l₁ : ℕ} {A B : SpinTable .d2 L}
    (hA : SingleSample A p l q F Z K W μ δ τ η)
    (hB : SingleSample B p₁ l₁ q F Z K W μ δ τ η) :
    Sample (halfTable A B) p p₁ l l₁ q F Z K W μ δ τ η := by
  constructor
  · intro u
    rw [halves, hA.positions, hB.positions]
    ring
  · intro Y
    rw [halves, hA.loss, hB.loss]
  · intro z
    rw [halves, hA.bad, hB.bad]
    linarith only [labelBad_nonneg p₁ l₁ q K τ η F z]
  · intro z
    rw [halves, hA.empty, hB.empty]
    linarith only [labelEmpty_nonneg p₁ l₁ q K τ η F z]
  · intro U I
    rw [halves, hA.layer, hB.layer]
    rfl

/-- Both planar prices use the given equal mixture of the same two tables. -/
theorem sampled_planar {hp : CellParams L p (Exterior.side R)} {T : SpinTable .d2 L}
    (h : sampled (n := n) (R := R) (w := w) p p₁ q hp W₀ W μ δ τ η .d2 Z F K T) :
    Sample T p p₁ (Exterior.side R) (largeCellSide2D R (1/100) w) q F Z K W μ δ τ η ∧
    Sample T p p₁ (Exterior.side R) (largeCellSide2D R (1/100) w) q F Z K W₀ μ δ τ η := by
  rw [sampled] at h
  obtain ⟨A, B, hA, hB, rfl⟩ := h
  exact ⟨mix_planar hA.2.1 hB.2.1, mix_planar hA.1 hB.1⟩

end Planar

section Cubic

open WeakExchange.Geometry WeakExchange.Flex

variable {F : Heat.Family (Fin n) .d3 L} {Z : Region .d3 L}
  {K : Cells .d3 L R w} {T : SpinTable .d3 L}

set_option maxHeartbeats 1500000 in
/-- Recover the two cubic prices from one family of mesh samples. The law
of the interior region may be chosen independently for each price. -/
theorem cubicTable.realizes {l : ℕ} (G : Layout .d3 L) {hp : CellParams L p l}
    (hτ : 0 < τ) (hR : 0 < R) (h : cubicTable hp G.q F Z K W₀ W μ δ τ η T) :
    T.Realizes G hp hτ Z F K W μ δ η ∧ T.Realizes G hp hτ Z F K W₀ μ δ η := by
  obtain ⟨D, rfl, hD⟩ := h
  let A := PartSample Dim.d3.toNat L p l
  let m : A → Mesh := jitterMesh (validCellParams_iff_cellParams.mpr hp)
  let X (ω : A) := Classical.choose (hD ω)
  have hX (ω : A) := Classical.choose_spec (hD ω)
  let V : A → SpinTable .d3 L := fun ω =>
    letI : Mesh := m ω
    (X ω).table
  have hV : D = V := funext fun ω => (hX ω).2.2
  rw [hV]
  let ρ := meshLaw .d3 L p l
  suffices one : ∀ U : Window, (∀ ω : A,
      letI : Mesh := m ω
      (X ω).Complete K U G.q μ δ η) →
      (SpinTable.combine ρ V).Realizes G hp hτ Z F K U μ δ η from
    ⟨one W (fun ω => (hX ω).2.1), one W₀ (fun ω => (hX ω).1)⟩
  intro U hU
  constructor
  · intro u
    rw [SpinTable.avg_combine, ← ρ.mean_const (∑ k, ∑ a, u (holes a) * ‖coord F k a‖^2)]
    exact congrArg ρ.mean (funext fun ω => let _ : Mesh := m ω; (hU ω).holes u)
  · intro Y
    rw [SpinTable.avg_combine]
    exact congrArg ρ.mean (funext fun ω => let _ : Mesh := m ω; (hU ω).loss Y)
  · intro z
    rw [SpinTable.avg_combine, mesh_beta]
    unfold ρ
    rw [mesh_mean]
    refine congrArg (fun y : ℝ => y / (Fintype.card A : ℝ))
      (Finset.sum_congr rfl fun ω _ => ?_)
    let _ : Mesh := m ω
    exact ((X ω).table_bad K η _).trans ((hU ω).bad _)
  · intro z
    rw [SpinTable.avg_combine, mesh_empty _ _ hR]
    unfold ρ
    rw [mesh_mean]
    refine congrArg (fun y : ℝ => y / (Fintype.card A : ℝ))
      (Finset.sum_congr rfl fun ω _ => ?_)
    let _ : Mesh := m ω
    exact ((X ω).table_empty K η _).trans ((hU ω).empty _)
  · intro B π
    let c := fun I (e : SpinRow .d3 L) => e.bill U G.q R μ δ Z B I
    rw [SpinTable.avg_switch _ π c, SpinTable.avg_combine]
    unfold meshBill
    refine congrArg ρ.mean (funext fun ω => ?_)
    rw [← SpinTable.avg_switch _ π c]
    let _ : Mesh := m ω
    refine congrArg π.mean (funext fun I => ?_)
    change (X ω).table.avg (c I) = FromZero.Patch.layerBill G U l R μ δ τ Zᶜ F B I
    unfold FromZero.Patch.layerBill
    rw [compl_compl]
    exact (hU ω).layer B I

/-- The layout here supplies the very side used in the sampled bills. -/
theorem sampled_cubic [NeZero p] [NeZero p₁] (G : Layout .d3 L)
    {hp : CellParams L p (Exterior.side R)} (hτ : 0 < τ) (hR : 0 < R)
    (h : sampled (n := n) (R := R) (w := w) p p₁ G.q hp W₀ W μ δ τ η .d3 Z F K T) :
    T.Realizes G hp hτ Z F K W μ δ η ∧ T.Realizes G hp hτ Z F K W₀ μ δ η := by
  rw [sampled] at h
  exact cubicTable.realizes G hτ hR h

end Cubic

/-- Apply the planar reduction to the recorded family off the filled void. -/
theorem Reading.valid.planar {A : Trial .d2 L} {B : Reading .d2 L}
    {ψ : Vec .d2 L} {hn : ‖ψ‖ = 1} {V₀ : Region .d2 L} (h : B.valid A ψ hn V₀) :
    letI : NeZero A.p := A.nz
    letI : NeZero A.p₁ := A.nz₁
    PlanarCost.Sample B.table A.p A.p₁ (Exterior.side A.R) (largeCellSide2D A.R (1/100) A.par.w)
      A.G.q B.waves V₀ᶜ A.K A.W A.μ A.windows.δ A.windows.τ A.par.η ∧
    PlanarCost.Sample B.table A.p A.p₁ (Exterior.side A.R) (largeCellSide2D A.R (1/100) A.par.w)
      A.G.q B.waves V₀ᶜ A.K A.W₀ A.μ A.windows.δ A.windows.τ A.par.η := by
  let _ : NeZero A.p := A.nz
  let _ : NeZero A.p₁ := A.nz₁
  exact sampled_planar h.2.2

/-- Apply the cubic reduction with the trial's own layout and cell parameters. -/
theorem Reading.valid.cubic {A : Trial .d3 L} {B : Reading .d3 L}
    {ψ : Vec .d3 L} {hn : ‖ψ‖ = 1} {V₀ : Region .d3 L} (h : B.valid A ψ hn V₀)
    (hτ : 0 < A.windows.τ) (hR : 0 < A.R) :
    B.table.Realizes A.G A.small hτ V₀ᶜ B.waves A.K A.W A.μ A.windows.δ A.par.η ∧
    B.table.Realizes A.G A.small hτ V₀ᶜ B.waves A.K A.W₀ A.μ A.windows.δ A.par.η := by
  let _ : NeZero A.p := A.nz
  let _ : NeZero A.p₁ := A.nz₁
  exact sampled_cubic A.G hτ hR h.2.2

end OneDrop.Pairs

#print axioms OneDrop.Pairs.sampled_planar
#print axioms OneDrop.Pairs.cubicTable.realizes
#print axioms OneDrop.Pairs.sampled_cubic
#print axioms OneDrop.Pairs.Reading.valid.planar
#print axioms OneDrop.Pairs.Reading.valid.cubic
