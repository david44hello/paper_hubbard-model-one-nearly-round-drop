-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Version 0.10. Common subsequence for the occupied region, positive defect measures and localized energy.
module

public import OneDrop.FractionalProfile
public import OneDrop.FractionalCell
public import RoundDrop.Vague

@[expose] public section
noncomputable section
namespace OneDrop.Fractional

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff
open Metric RoundDrop RoundDrop.Blowup

variable {d : Dim}

/- We use G's integral identities for weighted states and its vague
compactness lemma, now with the rescaling independent of the state. -/
section
variable {j : ℕ} {b : Space d} {g : Space d → ℝ}

lemma mass (hj : 1 ≤ j) (b : Space d) (hi : Integrable g volume) (hn : 0 ≤ᵐ[volume] g) :
    pushed g b j Set.univ = ENNReal.ofReal ((∫ x, g x) / surfaceScale d j) := by
  have hm : Measurable (fun x : Space d => (stretch d j)⁻¹ • (x-b)) := by fun_prop
  rw [pushed,Measure.smul_apply,smul_eq_mul,Measure.map_apply hm MeasurableSet.univ,
    Set.preimage_univ,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hi hn,
    ← ENNReal.ofReal_mul (inv_pos.mpr (scale_pos d hj)).le,inv_mul_eq_div]

lemma test (hj : 1 ≤ j) (b : Space d) (hi : Integrable g volume) (hn : 0 ≤ᵐ[volume] g)
    {f : Space d → ℝ} (hf : Continuous f) :
    (∫ x, f x ∂pushed g b j) =
      (∫ x, f ((stretch d j)⁻¹ • (x-b)) * g x) / surfaceScale d j := by
  have hm : Measurable (fun x : Space d => (stretch d j)⁻¹ • (x-b)) := by fun_prop
  rw [pushed,integral_smul_measure,ENNReal.toReal_ofReal (inv_pos.mpr (scale_pos d hj)).le,
    smul_eq_mul,inv_mul_eq_div,integral_map hm.aemeasurable hf.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul₀ hi.aemeasurable.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  congr 1
  apply integral_congr_ae
  filter_upwards [hn] with x hx
  rw [ENNReal.toReal_ofReal hx,smul_eq_mul,mul_comm]

lemma bounded_mass (hj : 1 ≤ j) (b : Space d) (hi : Integrable g volume) (hn : 0 ≤ᵐ[volume] g)
    {M : ℝ} (hM : (∫ x, g x) ≤ M * surfaceScale d j) :
    IsFiniteMeasure (pushed g b j) ∧ (pushed g b j).real Set.univ ≤ M := by
  have he := mass hj b hi hn
  refine ⟨⟨he.trans_lt ENNReal.ofReal_lt_top⟩,?_⟩
  rw [measureReal_def,he, ENNReal.toReal_ofReal (div_nonneg (integral_nonneg_of_ae hn)
    (scale_pos d hj).le)]
  exact (div_le_iff₀ (scale_pos d hj)).mpr hM

lemma component_mass {u : Orbitals d} (h : u.IsState) (hj : 1 ≤ j) (b : Space d)
    {M : ℝ} (hM : u.defect Set.univ ≤ M * surfaceScale d j) :
    (IsFiniteMeasure (pushed u.D₁ b j) ∧ (pushed u.D₁ b j).real Set.univ ≤ M) ∧
    (IsFiniteMeasure (pushed u.D₂ b j) ∧ (pushed u.D₂ b j).real Set.univ ≤ M) ∧
    (IsFiniteMeasure (pushed u.D₃ b j) ∧ (pushed u.D₃ b j).real Set.univ ≤ M) := by
  have h₂ : 0 ≤ᵐ[volume] u.D₂ := Eventually.of_forall fun _ =>
    tsum_nonneg fun i => mul_nonneg (h.weights i).1 (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have h₃ : 0 ≤ᵐ[volume] u.D₃ := Eventually.of_forall fun _ =>
    integral_nonneg fun _ => sq_nonneg _
  have h1 := integral_nonneg_of_ae h.defect_positive
  have h2 := integral_nonneg_of_ae h₂
  have h3 := integral_nonneg_of_ae h₃
  rw [((sum_rule d) u h).2] at hM
  exact ⟨bounded_mass hj b h.band_integral.1 h.defect_positive (by linarith),
    bounded_mass hj b h.normal_integral.1 h₂ (by linarith),
    bounded_mass hj b h.translate_integrable h₃ (by linarith)⟩


end

def bulkSize (u : Orbitals d) := volume.real u.occupied + ∫ x, u.rho x + u.kineticAt x

def formError (u : Orbitals d) (f : Space d → ℝ) :=
  u.localEnergy f - ∫ x, f x * (u.D₁ x - (1-alpha d) * u.D₂ x)

/-- The translated, compactly supported single-test form of Lemma 5.1. -/
def FixedTest (d : Dim) : Prop :=
  ∀ f : Space d → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f → ∃ K : ℝ, 0 < K ∧
    ∀ L : ℝ, 2 ≤ L → ∀ b : Space d, ∀ u : Orbitals d, u.IsState →
      |formError u (fun x => f (L⁻¹ • (x-b)))| ≤ K * bulkSize u * ((L^2)⁻¹ * Real.log L)


variable {u : Orbitals d} {R D C A M : ℝ}
lemma energy_identity (h : u.IsState) {j : ℕ} (hj : 1 ≤ j) (y : Space d)
    {f : Space d → ℝ} (hc : Continuous f) (hs : HasCompactSupport f) :
    let g := fun x => f ((stretch d j)⁻¹ • (x-y))
    u.localEnergy g / surfaceScale d j =
      (∫ x, f x ∂pushed u.D₁ y j) - (1-alpha d) * (∫ x, f x ∂pushed u.D₂ y j) +
        formError u g / surfaceScale d j := by
  intro g
  obtain ⟨B,hB⟩ := hc.norm.bddAbove_range_of_hasCompactSupport hs.norm
  have hg : Continuous g := hc.comp (by fun_prop)
  have hi {a : Space d → ℝ} (ha : Integrable a volume) : Integrable (fun x => g x * a x) volume :=
    ha.bdd_mul (c := B) hg.aestronglyMeasurable (Eventually.of_forall fun x => hB ⟨_,rfl⟩)
  have h₂ : 0 ≤ᵐ[volume] u.D₂ := Eventually.of_forall fun _ =>
    tsum_nonneg fun i => mul_nonneg (h.weights i).1 (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  rw [test hj y h.band_integral.1 h.defect_positive hc,test hj y h.normal_integral.1 h₂ hc]
  have he (x) : g x * (u.D₁ x - (1-alpha d) * u.D₂ x) =
      g x * u.D₁ x - (1-alpha d) * (g x * u.D₂ x) := by ring
  unfold formError
  simp_rw [he]
  rw [integral_sub (hi h.band_integral.1) ((hi h.normal_integral.1).const_mul _),integral_const_mul]
  unfold g
  ring


variable {N : ℕ → ℕ} {V : ℕ → Orbitals d} {y : ℕ → Space d}

theorem error_vanishes (hL : FixedTest d) (ht : Tendsto N atTop atTop)
    (hv : ∀ i, Confined R D C (N i) (V i) (y i))
    (hA : ∀ i, bulkSize (V i) ≤ A * N i)
    {f : Space d → ℝ} (hc : ContDiff ℝ ∞ f) (hs : HasCompactSupport f) :
    Tendsto (fun i => formError (V i)
      (fun x => f ((stretch d (N i))⁻¹ • (x-y i))) / surfaceScale d (N i)) atTop (𝓝 0) := by
  obtain ⟨K,hK,h⟩ := hL f hc hs
  have hr := (stretch_large d).comp ht
  have hl : Tendsto (fun i => K*A * (Real.log (stretch d (N i)) / stretch d (N i))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, id_eq, mul_zero] using
      (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hr).const_mul (K*A)
  apply squeeze_zero_norm' _ hl
  filter_upwards [hr.eventually (eventually_ge_atTop 2)] with i hi
  let L := stretch d (N i)
  have h₂ : 2 ≤ L := hi
  have hp : 0 < L := stretch_pos d (hv i).pos
  have hlog := Real.log_nonneg (show 1 ≤ L by linarith)
  have hx := h L hi (y i) _ (hv i).state
  rw [Real.norm_eq_abs,abs_div,abs_of_pos (scale_pos d (hv i).pos),div_le_iff₀ (scale_pos d (hv i).pos)]
  refine hx.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (hA i) hK.le) (by positivity)).trans_eq ?_)
  have he : (N i : ℝ) = surfaceScale d (N i) * L := by
    rw [← stretch_power]
    unfold L
    rw [← pow_succ,Nat.sub_add_cancel (show 1 ≤ d.toNat by cases d <;> decide)]
    exact (scale_pow (Nat.cast_nonneg _) d).symm
  change K * (A * (N i : ℝ)) * ((L^2)⁻¹ * Real.log L) = K*A * (Real.log L / L) * surfaceScale d (N i)
  rw [he]
  field_simp


/-- The signed action comes from two nonnegative measures. The test
error is controlled on the original sequence, with no PDE for the states. -/
theorem action_limit (hL : FixedTest d) (ht : Tendsto N atTop atTop)
    (hv : ∀ i, Confined R D C (N i) (V i) (y i))
    (hA : ∀ i, bulkSize (V i) ≤ A * N i)
    {p : LimitData d}
    (hvol : Tendsto (fun i => volume (symmDiff (phaseAt (N i) (V i) (y i)) p.E)) atTop (𝓝 0))
    (h₁ : vague (fun i => pushed (V i).D₁ (y i) (N i)) p.μ₁)
    (h₂ : vague (fun i => pushed (V i).D₂ (y i) (N i)) p.μ₂) :
    Convergence p N V y := by
  refine ⟨hvol,h₁,h₂,fun f hc hs => ?_⟩
  have he := error_vanishes hL ht hv hA hc hs
  have ha := ((h₁.2 f hc.continuous hs).sub
    ((h₂.2 f hc.continuous hs).const_mul (1-alpha d))).add he
  rw [add_zero] at ha
  exact ha.congr fun i =>
    (energy_identity (hv i).state (hv i).pos (y i) hc.continuous hs).symm

theorem extract (hx : ExcessBound d) (hl : LocalRigidity d) (hL : FixedTest d)
    (hβ : ∀ E, Profile d E → ∃ β, PerimeterMeasure E β)
    (hD : 1 ≤ D) (hC : 0 < C) (ht : Tendsto N atTop atTop)
    (hv : ∀ i, Confined R D C (N i) (V i) (y i))
    (hA : ∀ i, bulkSize (V i) ≤ A * N i) :
    ∃ (k : ℕ → ℕ) (p : LimitData d), StrictMono k ∧ Profile d p.E ∧
      PerimeterMeasure p.E p.β ∧ Convergence p (N ∘ k) (V ∘ k) (y ∘ k) := by
  obtain ⟨k,E,hk,hE,h⟩ := compact_profile hx hl hD hC ht hv
  obtain ⟨β,hper⟩ := hβ E hE
  obtain ⟨M,_,hM⟩ := defect_control hx hC
  have ha (i) := component_mass (hv i).state (hv i).pos (y i) (hM (hv i))
  obtain ⟨l,μ₁,hl',h₁⟩ := Compact.vague_subseq _ (fun i => (ha (k i)).1.1)
    (fun i => (ha (k i)).1.2)
  obtain ⟨m,μ₂,hm,h₂⟩ := Compact.vague_subseq _ (fun i => (ha (k (l i))).2.1.1)
    (fun i => (ha (k (l i))).2.1.2)
  let a := k ∘ l ∘ m
  have ham : StrictMono a := hk.comp (hl'.comp hm)
  refine ⟨a,⟨E,β,μ₁,μ₂,0⟩,ham,hE,hper,?_⟩
  refine action_limit (p := ⟨E,β,μ₁,μ₂,0⟩) hL (ht.comp ham.tendsto_atTop)
    (fun i => hv (a i)) (fun i => hA (a i)) ?_ ?_ h₂
  · unfold LimitBall.Converges at h
    exact h.comp (hl'.comp hm).tendsto_atTop
  · exact ⟨h₁.1,fun f hc hs => (h₁.2 f hc hs).comp hm.tendsto_atTop⟩

end OneDrop.Fractional
#print axioms OneDrop.Fractional.extract
