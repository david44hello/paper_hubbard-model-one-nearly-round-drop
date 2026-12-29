-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.StatementCopy
public import OneDrop.JoinedEnd
public import OneDrop.BallDiameter
public import OneDrop.NodalProof
public import OneDrop.DenseEnd
public import OneDrop.EveryGrid
public import OneDrop.LeafCut
public import FromZero.Slope
public import OneDrop.EqualVolume
public import OneDrop.SeaProof

/-! The numbered results use the same dimension throughout.
The two Euclidean inputs are explicit wherever they are needed. -/

@[expose] public section
noncomputable section

namespace OneDrop.Results
open HubbardCoexistence

open Filter in
/-- The right derivative used in Theorem 1.1 exists for all sufficiently
large U. The cell coefficient is a positive infimum over a nonempty
bounded-below set. These facts require neither geometric hypothesis. -/
theorem coefficient_facts (d : Dim) :
    (∀ᶠ U : ℝ in atTop, HasDerivWithinAt (FixedU.hubEnergy d U)
      (DropStatement.Lattice.slope d U) (Set.Ici 0) 0) ∧
    (DropStatement.cellPrices d).Nonempty ∧ BddBelow (DropStatement.cellPrices d) ∧
      0 < DropStatement.sigma d := by
  have harea : 0 ≤ RoundDrop.area d := ENNReal.toReal_nonneg
  have hσ : 0 < DropStatement.sigma d := by
    rw [DropStatement.sigma_eq]
    exact pos_of_mul_pos_left (surface_positive d) harea
  refine ⟨FromZero.initial_exists d, ?_, ?_, hσ⟩
  · by_contra he
    rw [DropStatement.sigma, Set.not_nonempty_iff_eq_empty.mp he, Real.sInf_empty] at hσ
    exact lt_irrefl _ hσ
  · by_contra hb
    exact hσ.ne' (Real.sInf_of_not_bddBelow hb)

/-- The upper-bound proof uses the joined dense-state trial. -/
theorem theorem_2_1 (d : Dim) : UpperLaw d := upper_of_shell lemma_2_4 d

theorem lemma_4_2 : Nodal.lemma_4_2 := nodal

variable (d : Dim) (hf : FMP d) (hg : RoundDrop.DeGiorgi d)

include hf hg

theorem lemma_5_3 : TraceLaw d := FromG.lemma_5_3 hf hg

theorem proposition_5_5 : BallLaw d := FromG.proposition_5_5 hf hg

theorem theorem_5_6 : PlaceLaw d :=
  Pairs.theorem_5_6 (theorem_2_1 d) zero_from_contours proposition_5_2
    (lemma_5_3 d hf hg) (surface_positive d)
    (fun _ h => trace_nonnegative (RoundDrop.continuum_order d) h)
    (proposition_5_5 d hf hg)

/-- The common upper and lower surface coefficient. -/
theorem theorem_1_1_core : EnergyLaw d :=
  energy_of_bounds (theorem_2_1 d) (theorem_5_4 d hf hg)

/-- For each fixed allowed grid, one ball fits all cells with probability at least 1 − ζ. -/
theorem theorem_1_2_core : DropLaw d :=
  drop_of_place (theorem_5_6 d hf hg)

/-- Growing dyadic tori at sufficiently small positive limiting density. -/
theorem corollary_1_3_core : ThermoLaw d :=
  thermo_of_drop (HubbardSurface.Sec1.rhoStarConst_pos d) (theorem_1_2_core d hf hg)

/-- Eventually twice the radius is the Euclidean quotient diameter for every center. -/
theorem corollary_1_3_diameter : ThermoDiameterLaw d :=
  thermo_diameter_of_thermo (corollary_1_3_core d hf hg)

end OneDrop.Results

namespace OneDrop.Results
open HubbardCoexistence

variable (d : Dim) (hf : DropStatement.Lattice.FMP d) (hg : DropStatement.DeGiorgi d)

include hf hg

/-- Given quantitative isoperimetry and De Giorgi tangency and density in d = 2 or 3.
For each ζ > 0 choose thresholds for U and h and a constant C. For U and h above
threshold, h ≤ L^d and dyadic L ≥ 4 with L ≥ C h^(1/d) R, the upper and lower
energy estimates have a common surface coefficient. -/
theorem theorem_1_1 : DropStatement.Lattice.EnergyLaw d := DropStatement.energy_iff.mpr
    (theorem_1_1_core d (DropStatement.toFMP hf) (DropStatement.toDeGiorgi hg))

/-- Given quantitative isoperimetry and De Giorgi tangency and density in d = 2 or 3.
For 0 < ζ ≤ 1 take sufficiently large U and h ≤ L^d, dyadic L ≥ 4,
L ≥ C h^(1/d) R and (L/R)^d ≤ h^(1+1/(4d)). For each prescribed division,
a positive trace-one state on the sector within ε h^(1−1/d)/R² of its minimum
has probability at least 1 − ζ of one ball fitting the signed charges in all cells. -/
theorem theorem_1_2 : DropStatement.Lattice.DropLaw d := DropStatement.drop_iff.mpr
    (theorem_1_2_core d (DropStatement.toFMP hf) (DropStatement.toDeGiorgi hg))

/-- Given quantitative isoperimetry and De Giorgi tangency and density in d = 2 or 3.
For 0 < ζ ≤ 1 fix sufficiently large U. On growing dyadic tori with L ≥ 4, h ≤ L^d
and density tending to 0 < δ ≤ c U^(−d/(d+2)), the diameter-to-side ratio has a
positive limit. Eventually every ground state has the joint ball event with
probability at least 1 − ζ for each prescribed division. -/
theorem corollary_1_3 : DropStatement.Lattice.ThermoLaw d := DropStatement.thermo_iff.mpr
    (corollary_1_3_core d (DropStatement.toFMP hf) (DropStatement.toDeGiorgi hg))

end OneDrop.Results

#print axioms OneDrop.Results.theorem_1_1
#print axioms OneDrop.Results.theorem_1_2
#print axioms OneDrop.Results.corollary_1_3
#print axioms OneDrop.Results.corollary_1_3_diameter
#print axioms OneDrop.Results.theorem_2_1
#print axioms OneDrop.Results.lemma_2_2
#print axioms OneDrop.Results.lemma_2_3
#print axioms OneDrop.Results.lemma_2_4
#print axioms OneDrop.Cut.drop_floor
#print axioms OneDrop.Clearing.finite_torus
#print axioms OneDrop.Clearing.pairs_cut
#print axioms OneDrop.Results.lemma_3_1
#print axioms OneDrop.Results.proposition_3_2
#print axioms OneDrop.Results.zero_from_contours
#print axioms OneDrop.Results.proposition_3_4
#print axioms OneDrop.Results.proposition_4_1
#print axioms OneDrop.Results.lemma_4_2
#print axioms OneDrop.Results.lemma_5_1
#print axioms OneDrop.Results.proposition_5_2
#print axioms OneDrop.Results.lemma_5_3
#print axioms OneDrop.Results.theorem_5_4
#print axioms OneDrop.Results.proposition_5_5
#print axioms OneDrop.Results.theorem_5_6
#print axioms OneDrop.Results.proposition_5_2_leaf_cut
#print axioms OneDrop.realizable_all
#print axioms OneDrop.Results.coefficient_facts
