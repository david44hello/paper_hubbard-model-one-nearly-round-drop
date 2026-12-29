-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.ScaleTransfer
public import OneDrop.WindowsSea
public import RoundDrop.SpliceBuild
public import RoundDrop.SpliceQuadratic
import Mathlib

@[expose] public section
noncomputable section
namespace OneDrop.Transfer

open HubbardCoexistence HubbardFerro HubbardSurface HubbardRegion MeasureTheory Filter Topology
open RoundDrop RoundDrop.Splice
open OneDrop.ScaleTransfer
open scoped Classical ENNReal InnerProductSpace

variable {d : Dim}
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {F : Frame d E} {G : Frame d Coeff}
    {p : Direction} {ψ : Space d → ℝ} {b : Space d → Spinor} {L : NNReal}
    {V : Set (Space d)} {C : ℝ}

/-- The direction on the empty region can be chosen freely. In the
transition region the two frames have the same direction. -/
structure ExteriorFrame (F : Frame d E) (C : ℝ) (p : Direction) (ψ : Space d → ℝ) : Prop where
  sobolev : F.Sobolev
  compact : ∃ R : ℝ, ∀ᵐ x ∂volume, x ∈ F.occupied → ‖x‖ ≤ R
  measurable : AEStronglyMeasurable F.n volume
  unit : ∀ᵐ x ∂volume, ‖F.n x‖ = 1
  aligned : ∀ᵐ x ∂volume, ∀ c, line (F.n x) (F.A x c) = F.A x c
  overlap : ∀ᵐ x ∂volume, ψ x ≠ 0 → F.n x = p
  bounded : ∀ᵐ x ∂volume, F.rho x + ∑ a, costSq d (line (F.n x)) (F.D a x) ≤ C
  bound : ∀ v : Space d → Spinor, MemLp v 2 volume →
    ‖response F.A v‖^2 ≤ ∫ x, (1-ψ x^2) * ‖v x‖^2

def shellCost (F : Frame d E) (x : Space d) :=
  ∑ a, costSq d (line (F.n x)) (F.D a x)

lemma shellCost_nn (F : Frame d E) (x : Space d) : 0 ≤ shellCost F x :=
  Finset.sum_nonneg fun _ _ => add_nonneg (sq_pos _) (mul_nonneg (alpha_pos d).le (sq_pos _))

namespace ExteriorFrame

theorem prepared (h : ExteriorFrame F C p ψ) (hG : Sea b G)
    (he : ∀ x, ‖b x‖ = ψ x) (hb : ∀ x, pauliProject p (b x) = b x)
    (hm : ∀ x, ψ x ≤ 1) (hc : HasCompactSupport ψ) :
    (F.combine G F.n).Prepared := by
  have hS := h.sobolev.combine hG.sobr F.n
  refine ⟨hS,?_,?_,h.measurable.indicator₀ (Frame.region_meas hS),
    h.unit.mono (fun _ hx _ => hx),Frame.projected hS ?_⟩
  · refine ⟨C+rhoStarConst d,?_⟩
    filter_upwards [h.bounded,hG.density] with x hx hg
    rw [Frame.combine_rho,hg]
    exact add_le_add ((le_add_of_nonneg_right (shellCost_nn F x)).trans hx)
      (mul_le_of_le_one_right (Sec1.rhoStarConst_pos d).le
        (pow_le_one₀ (norm_nonneg _) ((he x).trans_le (hm x))))
  · obtain ⟨R,hR⟩ := h.compact
    obtain ⟨T,hT⟩ := hc.exists_bound_of_continuousOn continuousOn_id
    refine ⟨max R T,?_⟩
    filter_upwards [hR,hG.density] with x hx hg ho
    by_cases hψ : ψ x = 0
    · change 0 < (F.combine G F.n).rho x at ho
      rw [Frame.combine_rho,hg,he,hψ] at ho
      exact (hx (by simpa [Frame.occupied] using ho)).trans (le_max_left _ _)
    exact (hT x (subset_tsupport _ hψ)).trans (le_max_right _ _)
  · have hfix : ∀ᵐ x ∂volume, line (F.n x) (b x) = b x := by
      filter_upwards [h.overlap] with x hx
      by_cases hψ : ψ x = 0
      · rw [norm_eq_zero.mp ((he x).trans hψ),map_zero]
      rw [hx hψ]
      exact hb x
    filter_upwards [h.aligned,hG.fixes (fun x => line (F.n x)) hfix] with x hx hy c
    change line (F.n x) (F.A x c.fst + G.A x c.snd) = _
    rw [map_add,hx,hy]
    rfl

lemma square_int (hl : LipschitzWith L ψ) (hm : ∀ x, ψ x ≤ 1) (hn : ∀ x, 0 ≤ ψ x)
    {v : Space d → Spinor} (hv : MemLp v 2 volume) :
    Integrable (fun x => ψ x ^ 2 * ‖v x‖^2) volume := by
  refine (hv.integrable_norm_pow (p := 2) (by decide)).bdd_mul (c := 1)
    (hl.continuous.pow 2).aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_one₀ (hn x) (hm x)

theorem contractive (h : ExteriorFrame F C p ψ) (hG : Sea b G)
    (he : ∀ x, ‖b x‖ = ψ x) (hl : LipschitzWith L ψ) (hm : ∀ x, ψ x ≤ 1) :
    (F.combine G F.n).contractive := by
  intro v hv
  have hi := square_int hl hm (fun x => (norm_nonneg _).trans_eq (he x)) hv
  have hs := hG.test v hv
  simp_rw [he] at hs
  refine (response_join h.sobolev.val hG.sobr.val hv).trans_le
    ((add_le_add (h.bound v hv) hs).trans_eq ?_)
  simp only [sub_mul,one_mul]
  rw [integral_sub (hv.integrable_norm_pow (p := 2) (by decide)) hi,sub_add_cancel]

theorem compression (h : ExteriorFrame F C p ψ) (hG : Sea b G)
    (ho : ∀ᵐ x ∂volume, x ∈ V → F.rho x = 0)
    (hv : ∀ x ∈ V, ψ x = 1)
    (hg : ∀ v : Wave d, (∀ᵐ x ∂volume, ψ x ≠ 1 → v x = 0) →
      ‖response G.A v‖^2 = seaForm p v)
    {u : Orbitals d} (hu : (F.combine G F.n).Expansion u) :
    continuumSeaOn u p V := by
  intro v hV
  have hz : response F.A v = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hV,ho] with x hx hzero
    by_cases hx' : x ∈ V
    · have hy : F.A x = 0 := ContinuousLinearMap.ext (row_null (A := F.A x)
        (not_lt_of_ge (hzero hx').le))
      simp [hy]
    simp [hx hx']
  rw [hu.form v (Lp.memLp v)]
  refine (response_join h.sobolev.val hG.sobr.val (Lp.memLp v)).trans ?_
  rw [hz,norm_zero,zero_pow (by decide : 2 ≠ 0),zero_add]
  apply hg
  filter_upwards [hV] with x hx hh
  exact hx (fun hx' => hh (hv x hx'))

end ExteriorFrame
end OneDrop.Transfer
#print axioms OneDrop.Transfer.ExteriorFrame.prepared
#print axioms OneDrop.Transfer.ExteriorFrame.contractive
#print axioms OneDrop.Transfer.ExteriorFrame.compression
