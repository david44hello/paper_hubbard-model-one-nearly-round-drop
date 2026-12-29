-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Version 0.10 - Proposition 5.5, Step 3. Scalar localization of countable orbital frames.
module

public import OneDrop.MainClaims
public import OneDrop.CutLimit
public import OneDrop.LocalCutSource
public import RoundDrop.Tail
public import RoundDrop.Local
public import HubbardRegion.Pieces.SobolevProduct
import all HubbardRegion.Pieces.SobolevProduct
public import Mathlib

@[expose] public section
noncomputable section

namespace OneDrop.LocalCut

open Filter Topology MeasureTheory HubbardCoexistence HubbardFerro HubbardRegion
open RoundDrop (Orbitals dAxis)
open RoundDrop.Splice
open OneDrop.Concentration
open scoped Classical InnerProductSpace ENNReal ContDiff

variable {d : Dim} {u v w : Orbitals d} {φ ψ : Space d → ℝ}

/-!
The columns of `source hu u.spin` are the original orbitals with their
square-root occupation weights. We multiply the entire frame by a scalar
before diagonalizing. The product and contraction arguments below specialize
G's Multiplier, SpliceProduct, SpliceCut, SpliceHilbert and RigidityAnalysis.
-/

open HubbardRegion.Pieces

/-- A scalar localization multiplier. Both members of our partition have
Lipschitz constant at most two. -/
structure Mask (φ : Space d → ℝ) : Prop where
  lip : LipschitzWith 2 φ
  range : ∀ x, φ x ∈ Set.Icc (0 : ℝ) 1

lemma Mask.bound (h : Mask φ) (x : Space d) : ‖φ x‖ ≤ 1 := by
  rw [Real.norm_of_nonneg (h.range x).1]
  exact (h.range x).2

lemma Mask.mem (h : Mask φ) : MemLp φ ⊤ volume :=
  memLp_top_of_bound h.lip.continuous.aestronglyMeasurable 1 (Eventually.of_forall h.bound)

lemma Mask.d_bound (h : Mask φ) (a : Fin d.toNat) (x : Space d) :
    ‖dAxis a φ x‖ ≤ 2 := by
  refine ((fderiv ℝ φ x).le_opNorm (axis a)).trans ?_
  simpa [axis] using norm_fderiv_le_of_lipschitz ℝ (x₀ := x) h.lip

lemma Mask.d_mem (h : Mask φ) (a : Fin d.toNat) : MemLp (dAxis a φ) ⊤ volume :=
  memLp_top_of_bound (measurable_fderiv_apply_const ℝ φ (axis a)).aestronglyMeasurable
    2 (Eventually.of_forall (h.d_bound a))

lemma Mask.weak_mul (h : Mask φ) {f : Space d → Spinor}
    {g : Fin d.toNat → Space d → Spinor} (hf : H1 (whole d) f g) (a : Fin d.toNat) :
    WeakPartial (axis a) (fun x => φ x • f x)
      (fun x => φ x • g a x + dAxis a φ x • f x) := by
  have h₁ : MemLp f 2 volume := hf.1
  have h₂ : MemLp (g a) 2 volume := (hf.2 a).1
  have h₃ : MemLp (fun x => φ x • f x) 2 volume := h.mem.smul h₁
  have h₄ : MemLp (fun x => φ x • g a x + dAxis a φ x • f x) 2 volume :=
    (show MemLp (φ • g a) 2 volume from h.mem.smul h₂).add ((h.d_mem a).smul h₁)
  refine ⟨h₃.locallyIntegrable one_le_two, h₄.locallyIntegrable one_le_two, ?_⟩
  have hm : CoverVecH1 (d := d) φ (fun b => dAxis b φ) := by
    refine ⟨fun R => (OAI.Bernoulli.LipschitzSobolev.h1_ball h.lip 0 R).1,
      fun b => ⟨?_, ?_⟩⟩
    · intro R
      have : IsFiniteMeasure (volume.restrict (Metric.ball (0 : Space d) R)) :=
        isFiniteMeasure_restrict.mpr measure_ball_ne_top
      exact ((h.d_mem b).restrict _).mono_exponent le_top
    · intro η hη hc
      have ht := OAI.Bernoulli.LipschitzSobolev.weakGradient h.lip Set.univ η
        ⟨hη, hc, Set.subset_univ _⟩ (axis (d := d) b)
      simpa only [setIntegral_univ, inner_gradient_left, smul_eq_mul, dAxis, mul_comm, neg_neg]
        using congrArg Neg.neg ht.symm
  have hv : CoverVecH1 (d := d) f g :=
    ⟨fun _ => h₁.restrict _, fun b =>
      ⟨fun _ => (show MemLp (g b) 2 volume from (hf.2 b).1).restrict _, (hf.2 b).2.2.2⟩⟩
  exact coverVecH1_weak_smul hm hv a

/-- The weak gradient is given by the product rule, including the new
term proportional to the original orbital. -/
def cut (F : Frame d Coeff) (φ : Space d → ℝ) : Frame d Coeff where
  A x := φ x • F.A x
  D a x := φ x • F.D a x + dAxis a φ x • F.A x
  n := F.n

variable {F : Frame d Coeff}

private lemma scalar_mem {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : Space d → V} (h : MemLp φ ⊤ volume) (hf : MemLp f 2 volume) :
    MemLp (fun x => φ x • f x) 2 volume := h.smul hf

lemma Mask.cut_weak (h : Mask φ) (hf : F.Sobolev) (c : Coeff) (a : Fin d.toNat) :
    WeakPartial (axis a) (fun x => (cut F φ).A x c) (fun x => (cut F φ).D a x c) := by
  simp only [cut, smul_apply, add_apply]
  exact h.weak_mul (hf.weak c) a

set_option maxHeartbeats 500000 in
theorem Mask.sobolev (h : Mask φ) (hf : F.Sobolev) : (cut F φ).Sobolev := by
  have ha : MemLp (cut F φ).A 2 volume := scalar_mem h.mem hf.val
  have hd (a) : MemLp ((cut F φ).D a) 2 volume :=
    (scalar_mem h.mem (hf.grad a)).add (scalar_mem (h.d_mem a) hf.val)
  exact ⟨ha, hd, fun c => ⟨row_eval ha c, fun a => ⟨row_eval (hd a) c, h.cut_weak hf c a⟩⟩⟩

lemma cut_rho (F : Frame d Coeff) (φ : Space d → ℝ) (x : Space d) :
    (cut F φ).rho x = φ x ^ 2 * F.rho x := by
  have he := (row_sq standard (F.A x)).mul_left (φ x ^ 2)
  unfold Frame.rho
  rw [← (row_sq standard ((cut F φ).A x)).tsum_eq, ← he.tsum_eq]
  refine tsum_congr fun i => ?_
  change ‖φ x • F.A x (standard.vec i)‖ ^ 2 = _
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]

lemma cut_occupied (F : Frame d Coeff) (φ : Space d → ℝ) (x : Space d) :
    x ∈ (cut F φ).occupied ↔ x ∈ F.occupied ∧ φ x ≠ 0 := by
  change 0 < (cut F φ).rho x ↔ 0 < F.rho x ∧ φ x ≠ 0
  rw [cut_rho]
  by_cases he : φ x = 0
  · simp [he]
  simp [he, mul_pos_iff_of_pos_left (sq_pos_of_ne_zero he)]

/-- The Pauli constraint is stable under multiplication by a contraction. -/
lemma gamma_le (hu : u.IsState) {f : Space d → Spinor} (hf : MemLp f 2 volume) :
    u.gammaForm f ≤ ∫ x, ‖f x‖ ^ 2 := by
  rw [← RoundDrop.wave_norm hf.coeFn_toLp]
  refine hu.sum_bound (sq_nonneg _) (fun i => sq_nonneg _) fun S hs => ?_
  have hc := hu.trial.competitor hs
  refine le_trans (le_of_eq ?_)
    ((RoundDrop.tupleOrtho hc).sum_inner_products_le (x := hf.toLp f) (s := Finset.univ))
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [L2.inner_def]
  congr 2
  apply integral_congr_ae
  filter_upwards [(RoundDrop.tupleL2 hc i).coeFn_toLp, hf.coeFn_toLp] with x hx hfx
  rw [hx, hfx]
  rfl

lemma Mask.response_eq (h : Mask φ) (hu : u.IsState)
    {f : Space d → Spinor} (hf : MemLp f 2 volume) :
    ‖response (cut (source hu u.spin) φ).A f‖ ^ 2 =
      u.gammaForm (fun x => φ x • f x) := by
  have hi : MemLp (fun x => φ x • f x) 2 volume := h.mem.smul hf
  rw [← source_form hu u.spin hi]
  congr 2
  apply ext_inner_left ℂ
  intro c
  have hs := source_sobolev hu u.spin
  rw [response_pair (h.sobolev hs).val hf, response_pair hs.val hi]
  apply integral_congr_ae
  filter_upwards with x
  change ⟪φ x • (source hu u.spin).A x c, f x⟫_ℂ = _
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ), RCLike.real_smul_eq_coe_smul (K := ℂ),
    inner_smul_left, inner_smul_right, RCLike.conj_ofReal]

theorem Mask.contractive (h : Mask φ) (hu : u.IsState) :
    (cut (source hu u.spin) φ).contractive := by
  intro f hf
  have hi : MemLp (fun x => φ x • f x) 2 volume := h.mem.smul hf
  rw [h.response_eq hu hf]
  refine (gamma_le hu hi).trans (integral_mono (hi.integrable_norm_pow (p := 2) (by decide))
    (hf.integrable_norm_pow (p := 2) (by decide)) ?_)
  intro x
  apply pow_le_pow_left₀ (norm_nonneg _)
  rw [norm_smul]
  exact mul_le_of_le_one_left (norm_nonneg _) (h.bound x)

#print axioms Mask.sobolev
#print axioms Mask.contractive


lemma source_region (hu : u.IsState) :
    ∀ᵐ x ∂volume, x ∈ (source hu u.spin).occupied ↔ x ∈ u.occupied := by
  filter_upwards [source_rho hu u.spin] with x hx
  exact Iff.of_eq (congrArg (fun t => 0 < t) hx)

lemma source_projection (hu : u.IsState) :
    ∀ᵐ x ∂volume, ∀ z, (source hu u.spin).P x z = u.P x z := by
  filter_upwards [source_region hu] with x hx z
  unfold Frame.P Orbitals.P
  rw [hx]
  split <;> rfl

lemma source_prepared (hu : u.IsState) : (source hu u.spin).Prepared := by
  refine ⟨source_sobolev hu u.spin, ?_, ?_, ?_, ?_,
    source_range hu u.spin _ (source_projection hu)⟩
  · obtain ⟨C,hC⟩ := hu.bounded
    exact ⟨C, (source_rho hu u.spin).le.trans hC⟩
  · obtain ⟨R,hR⟩ := hu.compact
    refine ⟨R, ?_⟩
    filter_upwards [source_region hu, hR] with x hx hr
    exact hr ∘ hx.mp
  · refine hu.measurable.congr ?_
    filter_upwards [source_region hu] with x hx
    rw [Orbitals.magnet, Set.indicator_apply, Set.indicator_apply, hx]
    rfl
  filter_upwards [source_region hu, hu.unit] with x hx h
  exact h ∘ hx.mp

lemma source_energy (hu : u.IsState) :
    (source hu u.spin).kinetic =ᵐ[volume] u.kineticAt := by
  filter_upwards [source_cost hu u.spin, source_projection hu] with x hx hp
  rw [Frame.kinetic, hx, Orbitals.kineticAt]
  simp only [term, hp]

lemma cut_P (F : Frame d Coeff) {x : Space d} (hx : φ x ≠ 0) :
    (cut F φ).P x = F.P x := by
  unfold Frame.P
  rw [cut_occupied, and_iff_left hx]
  rfl

lemma map_real (P : Line) (r : ℝ) (z : Spinor) : P (r • z) = r • P z :=
  map_smul (P.restrictScalars ℝ) _ _

theorem Mask.prepared (h : Mask φ) (hf : F.Prepared) : (cut F φ).Prepared := by
  refine ⟨h.sobolev hf.toSobolev, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨C,hC⟩ := hf.bounded
    refine ⟨C, ?_⟩
    filter_upwards [hC] with x hx
    rw [cut_rho]
    have hn : 0 ≤ F.rho x := by
      unfold Frame.rho RoundDrop.Splice.sq
      exact Finset.sum_nonneg fun _ _ => sq_nonneg _
    exact (mul_le_of_le_one_left hn (pow_le_one₀ (h.range x).1 (h.range x).2)).trans hx
  · obtain ⟨R,hR⟩ := hf.compact
    refine ⟨R, ?_⟩
    filter_upwards [hR] with x hx hmem
    exact hx ((cut_occupied _ _ _).mp hmem).1
  · have hm : MeasurableSet {x | φ x ≠ 0} :=
      (measurableSet_eq_fun h.lip.continuous.measurable measurable_const).compl
    refine (hf.measurable.indicator hm).congr (Eventually.of_forall fun x => ?_)
    by_cases hz : φ x = 0
    · simp [cut_occupied, hz]
    rw [Set.indicator_of_mem (show x ∈ {x | φ x ≠ 0} from hz),
      Set.indicator_apply, Set.indicator_apply, cut_occupied, and_iff_left hz]
    rfl
  · filter_upwards [hf.unit] with x hx hmem
    exact hx ((cut_occupied _ _ _).mp hmem).1
  filter_upwards [hf.aligned] with x hx c
  change (cut F φ).P x (φ x • F.A x c) = φ x • F.A x c
  by_cases hz : φ x = 0
  · simp [hz]
  rw [cut_P F hz, map_real, hx]

/-- A state representing the actual operator φ Γ φ. The expansion records
the local energy and density as well as its action on all L² tests. -/
structure Realizes (hu : u.IsState) (φ : Space d → ℝ) (v : Orbitals d) : Prop where
  state : v.IsState
  expansion : (cut (source hu u.spin) φ).Expansion v

open TopologicalSpace in
private theorem coeff_separable : SeparableSpace Coeff := by
  let S := Submodule.span ℂ (Set.range axisC)
  have h : IsSeparable (S : Set Coeff) := (Set.countable_range axisC).isSeparable.span
  apply isSeparable_univ_iff.mp
  refine h.closure.mono fun v _ => ?_
  refine isClosed_closure.mem_of_tendsto
    (lp.hasSum_single (by norm_num : (2:ℝ≥0∞) ≠ ⊤) v)
    (Eventually.of_forall fun I => subset_closure (Submodule.sum_mem S ?_))
  intro i _
  rw [show lp.single 2 i (v i) = v i • axisC i by
    rw [axisC, ← lp.single_smul]; simp]
  exact S.smul_mem _ (Submodule.subset_span (Set.mem_range_self i))

theorem Mask.realize (h : Mask φ) (hu : u.IsState) :
    ∃ v : Orbitals d, Realizes hu φ v := by
  have : TopologicalSpace.SeparableSpace Coeff := coeff_separable
  obtain ⟨v,he,hs⟩ := Frame.diagonalize (h.sobolev (source_sobolev hu u.spin))
  exact ⟨v, hs (h.prepared (source_prepared hu)) (h.contractive hu), he⟩

variable {hu : u.IsState}

theorem Realizes.spin (hv : Realizes hu φ v) : v.spin = u.spin :=
  hv.expansion.spin

theorem Realizes.resolution (hv : Realizes hu φ v) (h : Mask φ)
    {f : Space d → Spinor} (hf : MemLp f 2 volume) :
    HasSum (fun i => v.ν i * ‖∫ x, ⟪v.G i x, f x⟫_ℂ‖ ^ 2)
      (u.gammaForm (fun x => φ x • f x)) := by
  rw [← h.response_eq hu hf]
  exact hv.expansion.resolution f hf

theorem Realizes.form (hv : Realizes hu φ v) (h : Mask φ)
    {f : Space d → Spinor} (hf : MemLp f 2 volume) :
    v.gammaForm f = u.gammaForm (fun x => φ x • f x) :=
  (hv.resolution h hf).tsum_eq

theorem Realizes.density (hv : Realizes hu φ v) :
    ∀ᵐ x ∂volume, v.rho x = φ x ^ 2 * u.rho x := by
  filter_upwards [hv.expansion.density, source_rho hu u.spin] with x hx hρ
  rw [hx, cut_rho, hρ]

theorem Realizes.trace (hv : Realizes hu φ v) :
    v.trace = ∫ x, φ x ^ 2 * u.rho x :=
  hv.state.trial.density_integral.2.symm.trans (integral_congr_ae hv.density)

theorem Realizes.region (hv : Realizes hu φ v) :
    ∀ᵐ x ∂volume, x ∈ v.occupied ↔ x ∈ u.occupied ∧ φ x ≠ 0 := by
  filter_upwards [hv.expansion.region, source_region hu] with x hx hr
  rw [hx, cut_occupied, hr]

#print axioms Mask.realize
#print axioms Realizes.form
#print axioms Realizes.trace

/-! ## Pointwise IMS formula for the projected kinetic energy -/

/-- The two real scalar weights on the same Sobolev frame. -/
structure Partition (φ ψ : Space d → ℝ) : Prop where
  left : Mask φ
  right : Mask ψ
  squares : ∀ x, φ x ^ 2 + ψ x ^ 2 = 1

lemma Mask.d_zero (h : Mask φ) {x : Space d} (hx : φ x = 0) (a : Fin d.toNat) :
    dAxis a φ x = 0 := by
  have hm : IsLocalMin φ x :=
    Eventually.of_forall fun z => hx.le.trans (h.range z).1
  simp [dAxis, hm.fderiv_eq_zero]

lemma Mask.d_one (h : Mask φ) {x : Space d} (hx : φ x = 1) (a : Fin d.toNat) :
    dAxis a φ x = 0 := by
  have hm : IsLocalMax φ x :=
    Eventually.of_forall fun z => (h.range z).2.trans hx.ge
  simp [dAxis, hm.fderiv_eq_zero]

/-- The cut projection can be replaced by the original one even on the
zero set of the mask. There the entire product derivative vanishes. -/
lemma Mask.cut_cost (h : Mask φ) (F : Frame d Coeff) (a : Fin d.toNat) (x : Space d) :
    costSq d ((cut F φ).P x) ((cut F φ).D a x) =
      costSq d (F.P x) ((cut F φ).D a x) := by
  by_cases hz : φ x = 0
  · have he : (cut F φ).D a x = 0 := by
      apply ContinuousLinearMap.ext
      intro c
      simp only [cut, add_apply, smul_apply, hz, h.d_zero hz a, zero_smul, zero_add,
        zero_apply]
    rw [he]
    simp [costSq]
  rw [cut_P F hz]

/-- The gradient of each multiplied column before spectral normalization. -/
lemma cut_columns (hu : u.IsState) (φ : Space d → ℝ) :
    ∀ᵐ x ∂volume, ∀ a i, (cut (source hu u.spin) φ).D a x (standard.vec i) =
      amp u i • (dAxis a φ x • u.G i x + φ x • u.grad i a x) := by
  filter_upwards [(old hu).val.single, ae_all_iff.mpr (fun a => ((old hu).grad a).single)]
    with x hx hg a i
  change φ x • rows ((old hu).g a) x (axisC i) +
    dAxis a φ x • rows (old hu).f x (axisC i) = _
  rw [hx, hg]
  simp only [old, smul_add]
  rw [smul_comm (amp u i) (dAxis a φ x), smul_comm (amp u i) (φ x), add_comm]

/-- Kinetic density of one *normalized* piece as a convergent series over
the *original* modes. This is the kinetic integrand of G's cutoffEnergy,
including at points where the new occupied set is smaller. -/
theorem Realizes.kinetic_sum (hv : Realizes hu φ v) (h : Mask φ) :
    ∀ᵐ x ∂volume, HasSum (fun i => u.ν i * ∑ a,
      let z := dAxis a φ x • u.G i x + φ x • u.grad i a x
      let p := u.P x z
      ‖p‖ ^ 2 + alpha d * ‖z - p‖ ^ 2) (v.kineticAt x) := by
  filter_upwards [hv.expansion.energy, cut_columns hu φ, source_projection hu]
    with x hx hd hp
  rw [hx, Frame.kinetic]
  simp_rw [h.cut_cost]
  have hs := hasSum_sum (s := Finset.univ) (fun a _ =>
    row_terms d standard ((source hu u.spin).P x) ((cut (source hu u.spin) φ).D a x))
  convert hs using 1
  funext i
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [hd, amp_term hu]
  simp only [term, hp]

#print axioms Realizes.kinetic_sum

theorem Partition.cross (h : Partition φ ψ) :
    ∀ᵐ x ∂volume, ∀ a : Fin d.toNat,
      φ x * dAxis a φ x + ψ x * dAxis a ψ x = 0 := by
  filter_upwards [h.left.lip.ae_differentiableAt, h.right.lip.ae_differentiableAt]
    with x hx hy a
  have he := ((hx.hasFDerivAt.mul hx.hasFDerivAt).add
    (hy.hasFDerivAt.mul hy.hasFDerivAt)).fderiv
  have hf : φ * φ + ψ * ψ = fun _ => 1 := by
    funext z
    simpa only [Pi.add_apply, Pi.mul_apply, pow_two] using h.squares z
  rw [hf, fderiv_const_apply] at he
  have ha := congrArg (fun D : Space d →L[ℝ] ℝ => D (axis a)) he
  simp only [zero_apply, add_apply, smul_apply, smul_eq_mul] at ha
  unfold dAxis
  linarith only [ha]

lemma term_mul (d : Dim) (P : Line) (A B : Spinor) (hA : P A = A) (p s : ℝ) :
    term d P (p • B + s • A) =
      p ^ 2 * term d P B + s ^ 2 * ‖A‖ ^ 2 + 2 * (p * s) * ⟪P B, A⟫_ℝ := by
  unfold term
  rw [map_add, map_real, map_real, hA, add_sub_add_right_eq_sub, ← smul_sub,
    norm_add_sq_real, real_inner_smul_left, real_inner_smul_right]
  simp only [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  ring

/-- Parseval sums the identity column by column, avoiding all interchanges
of conditionally convergent cross terms. -/
lemma row_ims (d : Dim) (P : Line) (A B : Row Coeff) (hA : ∀ c, P (A c) = A c)
    {p q s t : ℝ} (hs : p ^ 2 + q ^ 2 = 1) (hc : p * s + q * t = 0) :
    costSq d P (p • B + s • A) + costSq d P (q • B + t • A) =
      costSq d P B + (s ^ 2 + t ^ 2) * RoundDrop.Splice.sq A := by
  have hl := (row_terms d standard P (p • B + s • A)).add
    (row_terms d standard P (q • B + t • A))
  have hr := (row_terms d standard P B).add ((row_sq standard A).mul_left (s ^ 2 + t ^ 2))
  rw [← hl.tsum_eq, ← hr.tsum_eq]
  refine tsum_congr fun i => ?_
  simp only [add_apply, smul_apply, term_mul d P _ _ (hA _)]
  linear_combination (term d P (B (standard.vec i))) * hs +
    (2 * ⟪P (B (standard.vec i)), A (standard.vec i)⟫_ℝ) * hc

def penalty (φ ψ : Space d → ℝ) (x : Space d) : ℝ :=
  ∑ a : Fin d.toNat, ((dAxis a φ x) ^ 2 + (dAxis a ψ x) ^ 2)

theorem Partition.frame_ims (h : Partition φ ψ) (hf : F.Prepared) :
    ∀ᵐ x ∂volume, (cut F φ).kinetic x + (cut F ψ).kinetic x =
      F.kinetic x + penalty φ ψ x * F.rho x := by
  filter_upwards [hf.aligned, h.cross] with x hx hc
  unfold Frame.kinetic penalty
  rw [Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [h.left.cut_cost, h.right.cut_cost]
  exact row_ims d (F.P x) (F.A x) (F.D a x) hx (h.squares x) (hc a)

/-- Exact diagonal IMS identity for the two *spectrally normalized*
orbital states, valid for countably many occupied modes. -/
theorem Partition.ims (h : Partition φ ψ) (hv : Realizes hu φ v) (hw : Realizes hu ψ w) :
    ∀ᵐ x ∂volume, v.kineticAt x + w.kineticAt x =
      u.kineticAt x + penalty φ ψ x * u.rho x := by
  filter_upwards [hv.expansion.energy, hw.expansion.energy,
    h.frame_ims (source_prepared hu), source_rho hu u.spin, source_energy hu]
    with x h₁ h₂ hi hr hk
  rw [h₁, h₂, hi, hr, hk]

#print axioms Partition.ims

/-! ## Local estimates, uniform in the radius and centre -/

def slopeBound (d : Dim) : ℝ := (d.toNat : ℝ) * 8

lemma slopeBound_nonneg (d : Dim) : 0 ≤ slopeBound d := by
  unfold slopeBound
  positivity

lemma Partition.penalty_le (h : Partition φ ψ) (x : Space d) :
    penalty φ ψ x ≤ slopeBound d := by
  have aux {g : Space d → ℝ} (hg : Mask g) (a : Fin d.toNat) :
      (dAxis a g x) ^ 2 ≤ 2 ^ 2 := by
    simpa only [Real.norm_eq_abs, sq_abs] using
      pow_le_pow_left₀ (norm_nonneg _) (hg.d_bound a x) 2
  calc
    _ ≤ ∑ _ : Fin d.toNat, (8 : ℝ) := by
      refine Finset.sum_le_sum fun a _ => ?_
      linarith only [aux h.left a, aux h.right a]
    _ = _ := by simp [slopeBound]

lemma kinetic_nonneg (hu : u.IsState) (x : Space d) : 0 ≤ u.kineticAt x :=
  tsum_nonneg fun i => mul_nonneg (hu.weights i).1 (u.orbital_nonneg i x)

/-- A single bound for the sum on every unit ball. -/
def localBound (d : Dim) (C : ℝ) : ℝ :=
  C + volume.real (Metric.ball (0 : Space d) 1) * (slopeBound d * C)

lemma le_localBound (d : Dim) {C : ℝ} (hC : 0 ≤ C) : C ≤ localBound d C :=
  le_add_of_nonneg_right (mul_nonneg measureReal_nonneg (mul_nonneg (slopeBound_nonneg d) hC))

theorem Partition.unit_ball (h : Partition φ ψ) (hv : Realizes hu φ v)
    (hw : Realizes hu ψ w) {C : ℝ} (hc : Controlled u C) (z : Space d) :
    (∫ x in Metric.ball z 1, v.kineticAt x) + (∫ x in Metric.ball z 1, w.kineticAt x) ≤
      localBound d C := by
  let B := Metric.ball z 1
  have hk : IntegrableOn (fun _ : Space d => slopeBound d * C) B volume :=
    integrableOn_const measure_ball_ne_top
  have hi : ∀ᵐ x ∂volume, v.kineticAt x + w.kineticAt x ≤
      u.kineticAt x + slopeBound d * C := by
    filter_upwards [h.ims hv hw, hc.1] with x he hr
    rw [he]
    exact add_le_add le_rfl (mul_le_mul (h.penalty_le x) hr (hu.density_nonneg x)
      (slopeBound_nonneg d))
  have he : volume.real B = volume.real (Metric.ball (0 : Space d) 1) := by
    simpa only [one_pow, one_mul] using RoundDrop.ball_volume_formula z zero_lt_one
  rw [← integral_add hv.state.trial.kinetic_integral.1.integrableOn
    hw.state.trial.kinetic_integral.1.integrableOn]
  refine (integral_mono_ae
    (hv.state.trial.kinetic_integral.1.integrableOn.add
      hw.state.trial.kinetic_integral.1.integrableOn)
    (hu.trial.kinetic_integral.1.integrableOn.add hk) (ae_restrict_of_ae hi)).trans ?_
  change (∫ x in B, u.kineticAt x + slopeBound d * C) ≤ localBound d C
  rw [integral_add hu.trial.kinetic_integral.1.integrableOn hk, setIntegral_const,
    smul_eq_mul, he]
  exact add_le_add (hc.2 z) le_rfl

lemma Realizes.density_le (hv : Realizes hu φ v) (h : Mask φ) :
    ∀ᵐ x ∂volume, v.rho x ≤ u.rho x := by
  filter_upwards [hv.density] with x hx
  rw [hx]
  exact mul_le_of_le_one_left (hu.density_nonneg x)
    (pow_le_one₀ (h.range x).1 (h.range x).2)

theorem Partition.controlled (h : Partition φ ψ) (hv : Realizes hu φ v)
    (hw : Realizes hu ψ w) {C D : ℝ} (hC : 0 ≤ C) (hc : Controlled u C)
    (hD : localBound d C ≤ D) : Controlled v D ∧ Controlled w D := by
  have hr : ∀ᵐ x ∂volume, u.rho x ≤ D :=
    hc.1.mono fun _ hx => hx.trans ((le_localBound d hC).trans hD)
  have hb (z) := (h.unit_ball hv hw hc z).trans hD
  refine ⟨⟨?_, fun z => ?_⟩, ⟨?_, fun z => ?_⟩⟩
  · filter_upwards [hv.density_le h.left, hr] with x hx hh using hx.trans hh
  · exact (le_add_of_nonneg_right (integral_nonneg (kinetic_nonneg hw.state))).trans (hb z)
  · filter_upwards [hw.density_le h.right, hr] with x hx hh using hx.trans hh
  · exact (le_add_of_nonneg_left (integral_nonneg (kinetic_nonneg hv.state))).trans (hb z)

#print axioms Partition.controlled

/-! ## Unit-width radial cut and the occupied layer -/

variable {y : Space d} {r : ℝ}

/-- The strict inequalities in the open transition region ensure that
both occupied sets count every occupied point of the layer. -/
structure Radial (y : Space d) (r : ℝ) (φ ψ : Space d → ℝ) : Prop
    extends Partition φ ψ where
  core : ∀ x, dist x y ≤ r → φ x = 1 ∧ ψ x = 0
  exterior : ∀ x, r + 1 ≤ dist x y → φ x = 0 ∧ ψ x = 1
  inner_pos : ∀ x, dist x y < r + 1 → 0 < φ x
  outer_pos : ∀ x, r < dist x y → 0 < ψ x

/-- The trigonometric pair used in Concentration.radial_cutoffs, with
range and the strict support of *both* members recorded. -/
theorem exists_radial (y : Space d) (r : ℝ) :
    ∃ φ ψ : Space d → ℝ, Radial y r φ ψ := by
  let t (x : Space d) := min (max (dist x y - r) 0) 1
  let θ (x : Space d) := Real.pi / 2 * t x
  have hπ : 0 < Real.pi / 2 := by positivity
  have ht : LipschitzWith 1 t := by
    have hdist : LipschitzWith 1 (fun x : Space d => dist x y - r) := by
      refine lipschitzWith_iff_dist_le_mul.mpr fun x z => ?_
      rw [Real.dist_eq, sub_sub_sub_cancel_right, NNReal.coe_one, one_mul]
      exact abs_dist_sub_le x z y
    exact (hdist.max_const 0).min_const 1
  have hθ : LipschitzWith 2 θ := by
    refine lipschitzWith_iff_dist_le_mul.mpr fun x z => ?_
    have h := ht.dist_le_mul x z
    rw [Real.dist_eq, NNReal.coe_one, one_mul] at h
    dsimp only [θ]
    rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos hπ]
    exact mul_le_mul (by norm_num; linarith [Real.pi_lt_four]) h (abs_nonneg _)
      (by positivity)
  have h₀ (x) : 0 ≤ θ x := mul_nonneg hπ.le (le_min (le_max_right _ _) zero_le_one)
  have h₁ (x) : θ x ≤ Real.pi / 2 := mul_le_of_le_one_right hπ.le (min_le_right _ _)
  have h₂ (x) : θ x < Real.pi := (h₁ x).trans_lt (by linarith [Real.pi_pos])
  refine ⟨fun x => Real.cos (θ x), fun x => Real.sin (θ x),
    ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩, ?_, ?_, ?_, ?_⟩⟩
  · simpa only [one_mul, Function.comp_def] using Real.lipschitzWith_cos.comp hθ
  · exact fun x => ⟨Real.cos_nonneg_of_mem_Icc ⟨by linarith [h₀ x], h₁ x⟩, Real.cos_le_one _⟩
  · simpa only [one_mul, Function.comp_def] using Real.lipschitzWith_sin.comp hθ
  · exact fun x => ⟨Real.sin_nonneg_of_nonneg_of_le_pi (h₀ x) (h₂ x).le, Real.sin_le_one _⟩
  · intro x
    rw [add_comm, Real.sin_sq_add_cos_sq]
  · intro x hx
    have h : t x = 0 := by
      dsimp only [t]
      rw [max_eq_right (sub_nonpos.mpr hx), min_eq_left zero_le_one]
    simp [θ, h]
  · intro x hx
    have h : t x = 1 :=
      min_eq_right (le_trans (by linarith : 1 ≤ dist x y - r) (le_max_left _ _))
    simp [θ, h]
  · intro x hx
    have h : t x < 1 := lt_of_le_of_lt (min_le_left _ _) (max_lt (by linarith) zero_lt_one)
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith [h₀ x], mul_lt_of_lt_one_right hπ h⟩
  · intro x hx
    have h : 0 < t x := lt_min ((sub_pos.mpr hx).trans_le (le_max_left _ _)) zero_lt_one
    exact Real.sin_pos_of_pos_of_lt_pi (mul_pos hπ h) (h₂ x)

theorem Radial.cutAt (h : Radial y r φ ψ) (hv : Realizes hu φ v) (hw : Realizes hu ψ w) :
    CutAt u v w y r :=
  CutAt.of_cutoffs h.squares (fun x hx => (h.core x hx).1)
    (fun x hx => (h.exterior x hx).1) hv.density hw.density

theorem Radial.regions (h : Radial y r φ ψ) (hv : Realizes hu φ v) (hw : Realizes hu ψ w) :
    v.occupied =ᵐ[volume] u.occupied ∩ Metric.ball y (r + 1) ∧
    w.occupied =ᵐ[volume] u.occupied ∩ {x | r < dist x y} := by
  refine ⟨(h.cutAt hv hw).occupied_eq hw.state h.inner_pos hv.density, ?_⟩
  filter_upwards [hw.region] with x hx
  have he : ψ x ≠ 0 ↔ r < dist x y :=
    ⟨fun hn => lt_of_not_ge (fun hb => hn (h.core x hb).2),
      fun hb => (h.outer_pos x hb).ne'⟩
  exact propext (hx.trans (and_congr_right fun _ => he))

lemma Radial.penalty_zero (h : Radial y r φ ψ) (x : Space d)
    (hx : x ∉ {z | r < dist z y ∧ dist z y < r + 1}) : penalty φ ψ x = 0 := by
  by_cases hb : dist x y ≤ r
  · obtain ⟨h₁,h₂⟩ := h.core x hb
    simp [penalty, h.left.d_one h₁, h.right.d_zero h₂]
  have he : r + 1 ≤ dist x y := le_of_not_gt fun hh => hx ⟨lt_of_not_ge hb, hh⟩
  obtain ⟨h₁,h₂⟩ := h.exterior x he
  simp [penalty, h.left.d_zero h₁, h.right.d_one h₂]

/-- The precise kinetic hypothesis of CutAt.localizes_of_ims. The right
hand side only involves the original density in the open annulus. -/
theorem Radial.kinetic (h : Radial y r φ ψ) (hv : Realizes hu φ v) (hw : Realizes hu ψ w) :
    (∫ x, v.kineticAt x) + (∫ x, w.kineticAt x) ≤ (∫ x, u.kineticAt x) +
      slopeBound d * (∫ x in {x | r < dist x y ∧ dist x y < r + 1}, u.rho x) := by
  let B := {x | r < dist x y ∧ dist x y < r + 1}
  have hm : MeasurableSet B :=
    (measurableSet_lt measurable_const (measurable_id.dist measurable_const)).inter
      (measurableSet_lt (measurable_id.dist measurable_const) measurable_const)
  have hi := hv.state.trial.kinetic_integral.1
  have hj := hw.state.trial.kinetic_integral.1
  have hk := hu.trial.kinetic_integral.1
  have hl := (hu.trial.density_integral.1.indicator hm).const_mul (slopeBound d)
  rw [← integral_add hi hj, ← integral_indicator hm, ← integral_const_mul, ← integral_add hk hl]
  refine integral_mono_ae (hi.add hj) (hk.add hl) ?_
  filter_upwards [h.toPartition.ims hv hw] with x hx
  rw [hx]
  by_cases hb : x ∈ B
  · rw [Set.indicator_of_mem hb]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (h.toPartition.penalty_le x)
      (hu.density_nonneg x))
  rw [Set.indicator_of_notMem hb, h.penalty_zero x hb, zero_mul, mul_zero]

#print axioms exists_radial
#print axioms Radial.kinetic

/-- A common constant for the localization loss and both unit-ball
estimates. Neither the trace nor the cut geometry enters this constant. -/
def budget (d : Dim) (C : ℝ) : ℝ :=
  max (localBound d C) (slopeBound d * C + RoundDrop.aCost d)

theorem Radial.localizes (h : Radial y r φ ψ) (hv : Realizes hu φ v)
    (hw : Realizes hu ψ w) {C : ℝ} (hρ : ∀ᵐ x ∂volume, u.rho x ≤ C) :
    Localizes u v w y r (budget d C) := by
  have he := (h.cutAt hv hw).localizes_of_ims hu hv.state hw.state hρ
    (slopeBound_nonneg d) (h.kinetic hv hw)
  refine ⟨hv.state, hw.state, h.cutAt hv hw, he.2.2.2.trans ?_⟩
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (le_max_right _ _) measureReal_nonneg)

/-- Actual spectral realizations of φ Γ φ and ψ Γ ψ. Includes both local
bounds and both exact occupied sets. There is no lower bound on the radius
or positive trace requirement in this construction. -/
theorem realized_cut (hu : u.IsState) {C : ℝ} (hC : 0 ≤ C) (hc : Controlled u C)
    (y : Space d) (r : ℝ) :
    ∃ (φ ψ : Space d → ℝ) (v w : Orbitals d),
      Radial y r φ ψ ∧ Realizes hu φ v ∧ Realizes hu ψ w ∧
      Localizes u v w y r (budget d C) ∧
      Controlled v (budget d C) ∧ Controlled w (budget d C) ∧
      v.occupied =ᵐ[volume] u.occupied ∩ Metric.ball y (r + 1) ∧
      w.occupied =ᵐ[volume] u.occupied ∩ {x | r < dist x y} := by
  obtain ⟨φ,ψ,h⟩ := exists_radial y r
  obtain ⟨v,hv⟩ := h.left.realize hu
  obtain ⟨w,hw⟩ := h.right.realize hu
  obtain ⟨cv,cw⟩ := h.toPartition.controlled hv hw hC hc
    (show localBound d C ≤ budget d C from le_max_left _ _)
  exact ⟨φ, ψ, v, w, h, hv, hw, h.localizes hv hw hc.1, cv, cw, h.regions hv hw⟩

/-- Proposition 5.5, Step 3, in the exact form used by Step 4. -/
theorem controlledCut (d : Dim) : OneDrop.CutLimit.ControlledCut d := by
  intro C hC
  have hc := zero_le_one.trans hC
  refine ⟨budget d C, (hC.trans (le_localBound d hc)).trans (le_max_left _ _), ?_⟩
  intro u hu _ h y r _
  obtain ⟨_, _, v, w, _, _, _, hl, hv, _⟩ := realized_cut hu hc h y r
  exact ⟨v, w, hl, hv⟩

#print axioms Radial.localizes
#print axioms realized_cut
#print axioms controlledCut

/-! ## Exact accounting of the two losses -/

theorem Partition.kinetic_eq (h : Partition φ ψ) (hv : Realizes hu φ v)
    (hw : Realizes hu ψ w) :
    Integrable (fun x => penalty φ ψ x * u.rho x) volume ∧
    (∫ x, v.kineticAt x) + (∫ x, w.kineticAt x) =
      (∫ x, u.kineticAt x) + ∫ x, penalty φ ψ x * u.rho x := by
  have hi := hv.state.trial.kinetic_integral.1
  have hj := hw.state.trial.kinetic_integral.1
  have hk := hu.trial.kinetic_integral.1
  have he : Integrable (fun x => penalty φ ψ x * u.rho x) volume := by
    refine ((hi.add hj).sub hk).congr ?_
    filter_upwards [h.ims hv hw] with x hx
    change v.kineticAt x + w.kineticAt x - u.kineticAt x = _
    rw [hx, add_sub_cancel_left]
  refine ⟨he, ?_⟩
  rw [← integral_add hi hj, ← integral_add hk he]
  exact integral_congr_ae (h.ims hv hw)

theorem Radial.volume_eq (h : Radial y r φ ψ) (hv : Realizes hu φ v)
    (hw : Realizes hu ψ w) :
    volume.real v.occupied + volume.real w.occupied =
      volume.real u.occupied + volume.real (layer u y r) := by
  obtain ⟨h₁, h₂⟩ := h.regions hv hw
  have hs : v.occupied ∪ w.occupied =ᵐ[volume] u.occupied := by
    filter_upwards [h₁, h₂] with x hx hy
    have hi : x ∈ v.occupied ↔ x ∈ u.occupied ∧ dist x y < r + 1 := Iff.of_eq hx
    have ho : x ∈ w.occupied ↔ x ∈ u.occupied ∧ r < dist x y := Iff.of_eq hy
    apply propext
    rw [Set.mem_union, hi, ho]
    refine ⟨fun h => h.elim And.left And.left, fun hu' => ?_⟩
    rcases le_or_gt (dist x y) r with hl | hl
    · exact Or.inl ⟨hu', by linarith⟩
    exact Or.inr ⟨hu', hl⟩
  have ht : v.occupied ∩ w.occupied =ᵐ[volume] layer u y r := by
    filter_upwards [h₁, h₂] with x hx hy
    have hi : x ∈ v.occupied ↔ x ∈ u.occupied ∧ dist x y < r + 1 := Iff.of_eq hx
    have ho : x ∈ w.occupied ↔ x ∈ u.occupied ∧ r < dist x y := Iff.of_eq hy
    apply propext
    rw [Set.mem_inter_iff, hi, ho]
    exact ⟨fun h => ⟨h.1.1, h.2.2, h.1.2⟩,
      fun h => ⟨⟨h.1, h.2.2⟩, h.1, h.2.1⟩⟩
  rw [← measureReal_union_add_inter₀ hw.state.occ hv.state.measure hw.state.measure,
    measureReal_congr hs, measureReal_congr ht]

private lemma excess_eq (hu : u.IsState) :
    u.excess = (∫ x, u.kineticAt x) + RoundDrop.aCost d * volume.real u.occupied -
      kappaConst d * u.trace := by
  rw [hu.trial.kinetic_integral.2]
  exact hu.trial.price_integral.2

/-- The gradient error and precisely one extra copy of the occupied layer.
The linear trace terms cancel identically. -/
theorem Radial.excess_eq (h : Radial y r φ ψ) (hv : Realizes hu φ v)
    (hw : Realizes hu ψ w) :
    v.excess + w.excess = u.excess + (∫ x, penalty φ ψ x * u.rho x) +
      RoundDrop.aCost d * volume.real (layer u y r) := by
  have ht := (h.cutAt hv hw).split.trace_add hu hv.state hw.state
  have hk := (h.toPartition.kinetic_eq hv hw).2
  have ha := h.volume_eq hv hw
  rw [LocalCut.excess_eq hv.state, LocalCut.excess_eq hw.state, LocalCut.excess_eq hu]
  linear_combination hk + RoundDrop.aCost d * ha - kappaConst d * ht

#print axioms Radial.excess_eq
end OneDrop.LocalCut
