-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.CutTrace
public import OneDrop.CollarSea
public import WeakExchange.LabelTrace

@[expose] public section
noncomputable section
namespace OneDrop.Pairs

open Filter Topology HubbardCoexistence HubbardFerro FixedU
open ExactHubbard (Layout)
open RoundDrop (surfaceTerm surfaceScale stretch power)
open scoped Classical

variable {d : Dim} {L : ℕ} [NeZero L] {P : Parameters} {U S η : ℝ}

open WeakExchange WeakExchange.TruncatedPair HubbardSurface
open scoped Matrix ComplexConjugate ComplexOrder
variable {A : Trial d L} {f : Vec d L}

/-- Decompose exactly into the exterior support and the inner rim.
In the exterior region zero rows are discarded without paying for all
the sites in the torus. -/
lemma trace_split (A : Trial d L) (Q : Pair d L) (I : Region d L) :
    Q.localTrace (A.seaSet I)ᶜ = Q.localTrace (I \ A.seaSet I) + Q.localTrace (Q.Ω \ I) := by
  have h₁ : (A.seaSet I)ᶜ ∩ I = I \ A.seaSet I := by
    ext x
    simp [and_comm]
  have h₂ : (A.seaSet I)ᶜ \ I = Iᶜ := by
    ext x
    by_cases hx : x ∈ I <;> simp [Trial.seaSet,hx]
  rw [← Q.localTrace_add_sdiff (A.seaSet I)ᶜ I,h₁,h₂]
  congr 1
  symm
  refine Finset.sum_subset (fun x hx => Finset.mem_compl.mpr (Finset.mem_sdiff.mp hx).2) ?_
  intro x hx hn
  have hx' : x ∉ Q.Ω := fun hz => hn (Finset.mem_sdiff.mpr ⟨hz,Finset.mem_compl.mp hx⟩)
  simp [Pair.Γ,Matrix.mul_apply,row_eq_zero_of_notMem Q hx']

/-- At most the unweighted sea density per rim site survives patching. -/
theorem rim_sea_le {p : Pair d L} {I X : Region d L}
    (C : SmoothDraw A.par.w A.par.ς A.kc A.R p Iᶜ) (hi : X ⊆ I)
    (_hR : 0 < A.R) (hr : A.seaDensity ≤ seaDensityCap d / A.R ^ d.toNat) :
    kernelTrace (C.seaDensity A.W A.μ) X ≤ seaDensityCap d * WeakExchange.vol d A.R X := by
  let M := fermiModes d L A.W A.μ
  let G := torusSeaR d L M
  have hdiag : ∀ z : Sites d L, G z z = A.seaDensity := torusSeaR_diag d L M
  have hρ : 0 ≤ A.seaDensity := by unfold Trial.seaDensity; positivity
  unfold kernelTrace CollarDatum.seaDensity
  refine le_trans (b := ∑ _x ∈ X, seaDensityCap d / A.R ^ d.toNat) ?_ ?_
  · refine Finset.sum_le_sum fun x hx => ?_
    change (∑ i, (patchedSeaKernel C.K_patch G (seaModVec C.ψ C.θ C.χ_patch) (x,i) (x,i)).re) ≤ _
    rw [patchedSeaKernel_siteTrace C.K_patch G C.ψ C.θ C.χ_patch x
      (C.hθ_part x) (fun k hk => C.hχ_patch_unit k hk x),hdiag]
    have h := C.hpart_le x (by simpa only [compl_compl] using hi hx)
    exact (mul_le_of_le_one_left hρ ((le_add_of_nonneg_left (sq_nonneg _)).trans h)).trans hr
  · rw [Finset.sum_const,nsmul_eq_mul,WeakExchange.vol]
    exact le_of_eq (by ring)

theorem rim_trace_le {p Q : Pair d L} {I X : Region d L}
    (C : SmoothDraw A.par.w A.par.ς A.kc A.R p Iᶜ) (hi : X ⊆ I)
    (he : Q.Γ = C.newDensity A.W A.μ)
    (hR : 0 < A.R) (hr : A.seaDensity ≤ seaDensityCap d / A.R ^ d.toNat) :
    Q.localTrace X ≤ factorTrace C.factorTilde X + seaDensityCap d * WeakExchange.vol d A.R X := by
  rw [localTrace_eq_kernelTrace,he,CollarDatum.newDensity,kernelTrace_add,← factorTrace_eq_kernelTrace]
  exact add_le_add le_rfl (rim_sea_le C hi hR hr)

end OneDrop.Pairs

#print axioms OneDrop.Pairs.trace_split
#print axioms OneDrop.Pairs.rim_trace_le
