-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.DeepSpinKernel
public import OneDrop.DeepSpinTrace
public import OneDrop.ExactSeaFrame

@[expose] public section
noncomputable section

namespace OneDrop.Shell

open Filter Topology MeasureTheory HubbardCoexistence HubbardFerro HubbardRegion
open RoundDrop RoundDrop.Splice HubbardSurface.Sec1
open scoped Classical InnerProductSpace ENNReal FourierTransform ContDiff

variable {d : Dim} {ζ r : ℝ} {a : Parameters d} {s : Drop d}

namespace DeepSpin

/-- A fixed linear constraint on an open set passes to weak derivatives. -/
private lemma fixed_partial {U : Set (Space d)} (hU : IsOpen U) (P : SpinOp)
    {f g : Space d → Spinor} {v : Space d} (hw : WeakPartial v f g)
    (hf : ∀ᵐ x ∂volume, x ∈ U → P (f x) = f x) :
    ∀ᵐ x ∂volume, x ∈ U → P (g x) = g x := by
  let Q := P - ContinuousLinearMap.id ℂ Spinor
  have hQ := Touch.weak_map Q hw
  have hz : ∀ᵐ x ∂volume, x ∈ U → (Q ∘ g) x = 0 := by
    apply hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero (hQ.2.1.locallyIntegrableOn U)
    intro φ hφ hc hs
    rw [hQ.2.2 φ hφ hc,neg_eq_zero]
    apply integral_eq_zero_of_ae
    filter_upwards [hf] with x hx
    by_cases hm : x ∈ tsupport φ
    · simp [Q,hx (hs hm)]
    · simp [fderiv_of_notMem_tsupport ℝ hm]
  filter_upwards [hz] with x hx hu
  exact sub_eq_zero.mp (hx hu)

private lemma response_toLp (A : Space d → Row Coeff) {v : Space d → Spinor}
    (hv : MemLp v 2 volume) : response A v = response A (hv.toLp v) := by
  apply integral_congr_ae
  filter_upwards [hv.coeFn_toLp] with x hx
  rw [hx]

/-- Compare to a compact sea with its cutoff identically one throughout U.
The auxiliary cutoff is only used to put both frames in global H¹. -/
theorem sea_traces {u : Orbitals d} (hu : u.IsState) {p : Direction} (hp : ‖p‖ = 1)
    {U : Set (Space d)} (hU : IsOpen U) (hB : Bornology.IsBounded U)
    (he : ∀ v : Wave d, (∀ᵐ x ∂volume, x ∉ U → v x = 0) → u.gammaForm v = seaForm p v) :
    ∀ᵐ x ∂volume, x ∈ U → u.rho x = rhoStarConst d ∧
      (∑' i, u.ν i * ∑ b, ‖u.grad i b x‖^2) = kappaConst d * rhoStarConst d - aCost d := by
  obtain ⟨R,hR⟩ := hB.subset_closedBall 0
  let ψ : ContDiffBump (0 : Space d) :=
    ⟨max 1 R,max 1 R + 1,lt_max_of_lt_left one_pos,lt_add_one _⟩
  have hψ (x) (hx : x ∈ U) : ψ x = 1 :=
    ψ.one_of_mem_closedBall (Metric.closedBall_subset_closedBall (le_max_right 1 R) (hR hx))
  obtain ⟨L,hl⟩ := (show ContDiff ℝ ∞ ψ from ψ.contDiff).lipschitzWith_of_hasCompactSupport
    ψ.hasCompactSupport (by simp)
  obtain ⟨G,hn,_,hg,hr,_,hzero⟩ := OneDrop.Transfer.exactSeaFrame_cutoff hp hl
    ψ.hasCompactSupport (fun _ => ⟨ψ.nonneg,ψ.le_one⟩)
  let F := source hu u.spin
  have heq : ∀ v : Space d → Spinor, MemLp v 2 volume → (∀ x ∉ U, v x = 0) →
      ‖response F.A v‖^2 = ‖response G.A v‖^2 := by
    intro v hv hs
    have hv' : ∀ᵐ x ∂volume, x ∉ U → hv.toLp v x = 0 := by
      filter_upwards [hv.coeFn_toLp] with x hx h
      exact hx.trans (hs x h)
    rw [response_toLp F.A hv,response_toLp G.A hv,source_form hu u.spin (Lp.memLp _),
      he _ hv']
    symm
    apply hr
    filter_upwards [hv'] with x hx
    by_cases hm : x ∈ U
    · rw [hψ x hm,one_smul]
    · rw [hx hm,smul_zero]
  have ht := local_traces hU (source_sobolev hu u.spin) hg.sobr heq
  filter_upwards [ht,source_rho hu u.spin,source_cost hu u.spin,hg.density,hg.grad]
    with x hx hρ hc hd hk hxu
  obtain ⟨hval,hgrad⟩ := hx hxu
  rw [hn,hψ x hxu,one_pow,mul_one] at hd
  rw [hzero U hU 1 hψ x hxu,hn,hψ x hxu,one_pow,mul_one,mul_zero,zero_add] at hk
  refine ⟨hρ.symm.trans (hval.trans hd),?_⟩
  have hi := hc (ContinuousLinearMap.id ℂ Spinor)
  have hcId (A : Row Coeff) : costSq d (ContinuousLinearMap.id ℂ Spinor) A = Splice.sq A := by
    simp [costSq,Splice.sq]
  have htId (w : Spinor) : term d (ContinuousLinearMap.id ℂ Spinor) w = ‖w‖^2 := by
    simp [term]
  simp only [hcId,htId,hgrad] at hi
  exact hi.symm.trans hk

end DeepSpin

/-- Agreement of the two projections where the orbital density is positive. -/
lemma SmoothAt.P_deep (h : SmoothAt ζ a r s) {x : Space d} (hx : x ∈ deep a r a.D)
    (ho : x ∈ s.u.occupied) (v : Spinor) : s.u.P x v = line s.p v := by
  rw [Orbitals.P,ite_eq_left ho,← h.projection x (h.neighborhood.2 (h.interior hx)) v]
  exact h.interiorP x hx v

/-- Each positive-weight orbital has zero transverse derivative in the interior. -/
theorem SmoothAt.grad_deep (h : SmoothAt ζ a r s) :
    ∀ᵐ x ∂volume, x ∈ deep a r a.D → ∀ i, 0 < s.u.ν i → ∀ b,
      s.u.P x (s.u.grad i b x) = s.u.grad i b x := by
  have aux (i : ℕ) (b : Fin d.toNat) :
      ∀ᵐ x ∂volume, x ∈ deep a r a.D → 0 < s.u.ν i →
        s.u.P x (s.u.grad i b x) = s.u.grad i b x := by
    by_cases hi : 0 < s.u.ν i
    · have ha : ∀ᵐ x ∂volume, x ∈ deep a r a.D → line s.p (s.u.G i x) = s.u.G i x := by
        filter_upwards [h.state.aligned i hi] with x hx hxu
        by_cases ho : x ∈ s.u.occupied
        · exact (h.P_deep hxu ho _).symm.trans hx
        · rw [Orbitals.P,ite_eq_right ho] at hx
          rw [← hx,map_zero]
      have hw : WeakPartial (axis b) (s.u.G i) (s.u.grad i b) := ((h.state.h1 i).2 b).2
      have ht := DeepSpin.fixed_partial (deep_isOpen a r a.D) (line s.p) hw ha
      filter_upwards [ht,TiltCost.grad_off h.state hi b] with x hx hz hxu _
      by_cases ho : x ∈ s.u.occupied
      · exact (h.P_deep hxu ho _).trans (hx hxu)
      · simp [hz ho,Orbitals.P,ho]
    · exact Eventually.of_forall fun _ _ hh => (hi hh).elim
  filter_upwards [ae_all_iff.mpr fun i => ae_all_iff.mpr (aux i)] with x hx hxu i hi b
  exact hx i b hxu hi

/-- The spectral representatives in the shell data determine the three
local densities up to a single common null set. -/
theorem SmoothAt.deep_identities (h : SmoothAt ζ a r s) :
    ∀ᵐ x ∂volume, x ∈ deep a r a.D →
      s.u.rho x = rhoStarConst d ∧
      s.u.kineticAt x = kappaConst d * rhoStarConst d - aCost d ∧
      s.u.D₂ x = 0 := by
  have ht := DeepSpin.sea_traces h.state h.unit (deep_isOpen a r a.D)
    (deep_bounded a r a.D) h.gammaForm_deep
  filter_upwards [ht,h.grad_deep] with x hx hg hxu
  obtain ⟨hρ,hk⟩ := hx hxu
  refine ⟨hρ,Eq.trans ?_ hk,?_⟩
  · unfold Orbitals.kineticAt
    refine tsum_congr fun i => ?_
    rcases (h.state.weights i).1.eq_or_lt with hz|hi
    · simp [← hz]
    · simp [hg hxu i hi]
  · unfold Orbitals.D₂
    trans ∑' _i : ℕ, (0 : ℝ)
    · refine tsum_congr fun i => ?_
      rcases (h.state.weights i).1.eq_or_lt with hz|hi
      · simp [← hz]
      · simp [hg hxu i hi]
    · simp

#print axioms DeepSpin.sea_traces
#print axioms SmoothAt.grad_deep
#print axioms SmoothAt.deep_identities

end OneDrop.Shell
