-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.PairAssembly
public import OneDrop.TraceRows
public import OneDrop.RetainedTrace
public import OneDrop.RimSea
public import OneDrop.WhitneyTrace
public import OneDrop.TraceRim

@[expose] public section
noncomputable section
namespace OneDrop.Pairs.Experiment
open HubbardCoexistence HubbardFerro FixedU
open WeakExchange (Pair Law Region)
open FromZero.Leaf (collar collarFactor)
open scoped Classical

variable {d : Dim} {L : ℕ} [NeZero L] {A : Trial d L} {f : Vec d L}
    {B : GridPlan d} {a : ℝ} (E : Experiment A f)

def vacancies (A : Trial d L) (f : Vec d L) (s : A.Leaf f) :=
  expect (FixedU.localVacancies (d := d) (collar A.G s.val)) (A.vector f s)

/-- Both the original exterior rows and the smoothed interior rows
come from the same fixed fringe. The remaining part of the inner rim
is filled at most at the periodic sea density. -/
theorem trace_at (ha : A.compatible B a) (hu : 0 < A.U)
    (hw : 1 ≤ A.par.w) (hwa : 100 * A.par.w ≤ a)
    (hr : A.seaDensity ≤ seaDensityCap d / A.R ^ d.toNat)
    (s : A.Leaf f) (ω : E.Outcome s) (hω : E.positive s ω)
    (Q : Pair d L) (hQ : E.isCollar s ω Q) :
    Q.localTrace (A.seaSet ω.I)ᶜ ≤
      2 * ((E.read s ω.t).table.row ω.i).raw.localTrace (collar A.G s.val) +
      seaDensityCap d * (collarFactor d A.par.M (2*a) * A.pay f s) := by
  let X := ω.I \ A.seaSet ω.I
  let Y := collar A.G s.val
  let r := ((E.read s ω.t).table.row ω.i).raw
  have hR := ActualSea.radius_pos ha
  have hout : Q.localTrace (Q.Ω \ ω.I) ≤ r.localTrace Y :=
    (E.collar_localTrace_le_raw hQ (fun _ h => Finset.mem_compl.mpr (Finset.mem_sdiff.mp h).2)).trans
      (WeakExchange.NearSurface.localTrace_mono r (E.collar_support_subset ha hω hQ))
  obtain ⟨C,_,_,he,_⟩ := hQ
  have hi : X ⊆ ω.I := Finset.sdiff_subset
  have h₁ := rim_trace_le (A := A) (Q := Q) C hi he hR hr
  have h₂ : WeakExchange.TruncatedPair.factorTrace C.factorTilde X ≤ r.localTrace Y := by
    apply le_trans _ (E.retained_localTrace_le_raw s ω Y)
    apply WhitneyTrace.factorTrace_le_localTrace C (CollarSea.compatible_dvd ha)
      (by simpa only [compl_compl] using hi)
    rintro y _ ⟨x,hx,hxy⟩
    apply E.trace_rim_whitney_mem_collar ha hu hw hwa s ω hω hx
    simpa only [WeakExchange.TruncatedPair.kernel,compl_compl] using hxy
  have h₃ : WeakExchange.vol d A.R X ≤ collarFactor d A.par.M (2*a) * A.pay f s :=
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card
      (E.trace_rim_subset_collar ha hu hw hwa s ω hω))) (pow_pos hR _).le).trans
      (E.collar_volume_le ha s)
  rw [trace_split]
  refine (add_le_add (h₁.trans (add_le_add h₂
    (mul_le_mul_of_nonneg_left h₃ (seaDensityCap_pos d).le))) hout).trans_eq ?_
  unfold r Y
  ring

/-- The mean trace is bounded by the mean number of actual vacancies
in the fringe and the mean original payment. -/
theorem trace_outside (ha : A.compatible B a) (hu : 0 < A.U)
    (hw : 1 ≤ A.par.w) (hwa : 100 * A.par.w ≤ a)
    (hr : A.seaDensity ≤ seaDensityCap d / A.R ^ d.toNat)
    (he : E.valid) (Q : E.PairFamily) (hc : ∀ s ω, E.positive s ω → E.isCollar s ω (Q s ω)) :
    E.mean (E.outsideTrace Q) ≤
      2 * E.leaves.mean (vacancies A f) +
        seaDensityCap d * (collarFactor d A.par.M (2*a) * E.leaves.mean (A.pay f)) := by
  simp only [← Law.mean_scale,← Law.mean_add]
  refine E.leaves.mean_le fun s _ => ?_
  let raw (ω : E.Outcome s) :=
    ((E.read s ω.t).table.row ω.i).raw.localTrace (collar A.G s.val)
  let cost := seaDensityCap d * (collarFactor d A.par.M (2*a) * A.pay f s)
  have h : E.conditional s (E.outsideTrace Q s) ≤
      E.conditional s (fun ω => 2 * raw ω + cost) := by
    unfold conditional
    refine Law.mean_le _ fun t ht => Law.mean_le _ fun r hr' =>
      Law.mean_le _ fun I hi => Law.mean_le _ fun i h => ?_
    let ω : E.Outcome s := ⟨t,r,I,i⟩
    have ho : E.positive s ω := ⟨ht,hr',hi,h⟩
    exact E.trace_at ha hu hw hwa hr s ω ho _ (hc s ω ho)
  refine h.trans ?_
  have heq : E.conditional s (fun ω => 2 * raw ω + cost) =
      2 * E.conditional s raw + cost := by
    simp only [conditional,Law.mean_add,Law.mean_scale,Law.mean_const]
  rw [heq]
  exact add_le_add (mul_le_mul_of_nonneg_left (E.conditional_raw_localTrace_le he s _)
    (by norm_num : (0:ℝ) ≤ 2)) le_rfl

end OneDrop.Pairs.Experiment
#print axioms OneDrop.Pairs.Experiment.trace_at
#print axioms OneDrop.Pairs.Experiment.trace_outside
