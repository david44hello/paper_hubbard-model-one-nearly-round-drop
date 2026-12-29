-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.DenseReduction
public import OneDrop.DenseLaws

@[expose] public section
noncomputable section
namespace OneDrop.Dense

open Filter Topology HubbardCoexistence HubbardFerro FixedU
open OneDrop.Torus
open ExactHubbard (Ensemble volume)
open FromZero (Potential Applies RotationAt Realization setupFor)
open scoped Classical

variable {d : Dim} {L : ℕ} [NeZero L] {Z : Potential d L} {U ν c C a : ℝ}

/-- Only the two dimension-specific readout arguments remain here.
The charge interval, translated reference estimate, doublon bound and
small projected energy are available together for the same ensemble. -/
def PhysicalReads (d : Dim) : Prop :=
  ∃ w₀ : ℝ, 1 ≤ w₀ ∧
  ∀ ν ∈ Set.Ioc (0 : ℝ) (1/16), ∀ w ≥ w₀,
  ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η ∈ Set.Ioc (0:ℝ) η₀,
  ∀ ω : ℝ, 0 < ω → ∃ S₀ : ℝ, 1000*w ≤ S₀ ∧ ∀ S ≥ S₀,
  ∃ nMin : ℕ, 1 ≤ nMin ∧ ∀ n₀ ≥ nMin,
  ∃ τMax : ℝ, 0 < τMax ∧ ∀ τ : ℝ, ∀ hτ : 0 < τ, τ ≤ τMax →
  ∃ σ : OneDrop.Transfer.Scales d, σ.n = n₀ ∧ OneDrop.Windows.Chosen σ ∧
  ∃ δ : ℝ, 0 < δ ∧ ∃ u l : ℝ, ∀ U ≥ u, ∀ L : ℕ, ∀ [NeZero L],
    admissibleSide L → l ≤ ell d U L →
  ∀ Z : Potential d L, ∀ μ : ℝ, ∀ n : ℕ, n ≤ 2 * torusSites d L → ∀ f : Ensemble d L,
    Ground Z U μ n f → Physical Z U μ ν ν δ f →
    (1-ν)*rhoStarConst d*volume d U L ≤ signedCharge d L n →
  ∀ q : ℕ, ∀ hq : 2 ≤ q, dyadic q → q ∣ L →
    (q:ℝ) / polaronR d U ∈ Set.Icc S (2*S) →
    ∀ r : ℕ, ∀ φ : Recorded d L r, f.RecordedBy φ →
      CellBounds L r q n₀ (σ.s (polaronR d U)) hq (polaronR d U) ν w η ω τ hτ d φ

set_option maxHeartbeats 1000000 in
theorem measurements_of_physical
    (h : ∀ ν ∈ Set.Ioc (0:ℝ) (1/16), TrialAndSlope d ν)
    (hread : PhysicalReads d) : Measurements d := by
  obtain ⟨w₀,hw,go⟩ := hread
  refine ⟨w₀,hw,?_⟩
  intro ν hν A B hA hB w hwide
  obtain ⟨η₀,hη₀,pick⟩ := go ν hν w hwide
  refine ⟨η₀,hη₀,?_⟩
  intro η hη ω hω
  obtain ⟨S₀,hS,select⟩ := pick η hη ω hω
  refine ⟨S₀,hS,?_⟩
  intro S hs
  obtain ⟨k,hk,choose⟩ := select S hs
  refine ⟨k,hk,?_⟩
  intro n₀ hn
  obtain ⟨b,hb,act⟩ := choose n₀ hn
  refine ⟨b,hb,?_⟩
  intro τ hτ hτ'
  obtain ⟨σ,hσ,hchosen,δ,hδ,u,l,read⟩ := act τ hτ hτ'
  obtain ⟨_,c,D,_,hc,_,steepAt⟩ := h ν hν
  have hp := HubbardSurface.Sec1.rhoStarConst_pos d
  have hv := hν.1
  obtain ⟨v,r,hot⟩ := steepAt (c*ν*rhoStarConst d/8) (by positivity)
  obtain ⟨m,_,test⟩ := steep_physical d hν hc D hA hδ
  obtain ⟨v₀,phys⟩ := eventually_atTop.mp test
  refine ⟨σ,hσ,hchosen,max 1 (max u (max v v₀)),max l (max r m),?_⟩
  intro U hu L inst hL hl Z hz μ n hn' f hf hpres _ hden
  simp only [max_le_iff] at hu hl
  have hslope := (hot U hu.2.2.1 L hL hl.2.1).1
  have hd := ((density_iff (zero_lt_one.trans_le hu.1)).mp hden).1
  have ph := phys U hu.2.2.2 L hl.2.2 Z hz hpres.le n f hf hd _ le_rfl hslope
  refine read U hu.2.1 L hL hl.1 Z μ n hn' f hf ph ?_
  unfold density at hd
  exact (le_div_iff₀ (FromZero.volume_pos d L (zero_lt_one.trans_le hu.1))).mp hd

theorem dense_of_reads (ht : ∀ d, ∃ C₁, TorusConstant d C₁)
    (h : ∀ d, ∀ ν ∈ Set.Ioc (0:ℝ) (1/16), TrialAndSlope d ν)
    (hr : ∀ d, PhysicalReads d) : Torus.lemma_3_1 :=
  lemma_3_1_of_estimates ht h (fun d => measurements_of_physical (h d) (hr d))

end OneDrop.Dense
#print axioms OneDrop.Dense.dense_of_reads
