-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Version 0.20. The set lemmas of G's RescaledSet and ExtractSet with only their geometric imports.
module

public import OneDrop.CoarseMass
public import OneDrop.ShapeReduction
public import OptimalBalls.Perimeter
public import OptimalBalls.Extract

@[expose] public section
noncomputable section

namespace OneDrop.FractionalSet
open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff
open OptimalBalls (dilate volume_dilate volume_translate vExc)
open Metric
variable {d : Dim} {L R : ℝ} {A : Set (Space d)}

def physical (L : ℝ) (b : Space d) (A : Set (Space d)) :=
  OptimalBalls.translate (dilate L A) b

lemma measurable_physical (hm : MeasurableSet A) (L : ℝ) (b : Space d) :
    MeasurableSet (physical L b A) :=
  (show Measurable (fun x => L⁻¹ • (x-b)) by fun_prop) hm

lemma physical_volume (hL : 0 < L) (b : Space d) (A : Set (Space d)) :
    volume.real (physical L b A) = L^d.toNat * volume.real A := by
  rw [measureReal_def,physical,volume_translate,volume_dilate hL,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg hL.le _)]
  rfl

lemma translation_cost_eq (A : Set (Space d)) (L : ℝ) (b : Space d) :
    OptimalBalls.vExc (physical L b A) = OptimalBalls.vExc (dilate L A) := by
  have he (z : Space d) :
      symmDiff (physical L b A) (OptimalBalls.translate (physical L b A) z) =
        OptimalBalls.translate (symmDiff (dilate L A) (OptimalBalls.translate (dilate L A) z)) b := by
    ext x
    simp only [physical,OptimalBalls.translate,Set.mem_symmDiff,Set.mem_ofPred_eq,
      show x - z - b = x - b - z by abel]
  unfold OptimalBalls.vExc
  simp_rw [he,measureReal_def,volume_translate]

lemma shift_scale (hL : 0 < L) (A : Set (Space d)) (z : Space d) :
    volume.real (symmDiff (dilate L A) (OptimalBalls.translate (dilate L A) (L • z))) =
      L^d.toNat * volume.real (symmDiff A (OptimalBalls.translate A z)) := by
  have he : symmDiff (dilate L A) (OptimalBalls.translate (dilate L A) (L • z)) =
      dilate L (symmDiff A (OptimalBalls.translate A z)) := by
    ext x
    simp only [dilate,OptimalBalls.translate,Set.mem_symmDiff,Set.mem_ofPred_eq,smul_sub,
      inv_smul_smul₀ hL.ne']
  rw [he,measureReal_def,volume_dilate hL,ENNReal.toReal_mul,ENNReal.toReal_ofReal (pow_nonneg hL.le _)]
  rfl

lemma scaled_modulus (d : Dim) :
    ∃ C : ℝ, 0 < C ∧ ∀ (L : ℝ) (A : Set (Space d)) (M : ℝ), 0 < L →
      MeasurableSet A → volume A ≠ ⊤ → vExc (dilate L A) ≤ M * L ^ (d.toNat - 1) →
      ∀ z, volume.real (symmDiff A (OptimalBalls.translate A z)) ≤ C * M * (‖z‖ + L⁻¹) := by
  have hd : 1 ≤ d.toNat := by cases d <;> decide
  obtain ⟨C,hC,h⟩ := OptimalBalls.symmDiff_translate_le hd
  refine ⟨C,hC,fun L A M hL hm hv he z => ?_⟩
  have hm' : MeasurableSet (dilate L A) :=
    (show Measurable (fun x : Space d => L⁻¹ • x) by fun_prop) hm
  have hv' : volume (dilate L A) ≠ ⊤ := by
    rw [volume_dilate hL]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hv
  have hh := h _ hm' hv' (L • z)
  rw [shift_scale hL,norm_smul,Real.norm_of_nonneg hL.le] at hh
  apply le_of_mul_le_mul_left _ (pow_pos hL d.toNat)
  refine hh.trans ((mul_le_mul_of_nonneg_left he (by positivity)).trans_eq ?_)
  rw [show L^d.toNat = L^(d.toNat-1)*L by rw [← pow_succ,Nat.sub_add_cancel hd]]
  field_simp
  ring

variable {A' : ℕ → Set (Space d)} {E : Set (Space d)} {T : ℕ → ℝ}

lemma volume_convergence (hv : ∀ n, volume (A' n) ≠ ⊤) (he : volume E ≠ ⊤)
    (hc : Tendsto (fun n => volume (symmDiff (A' n) E)) atTop (𝓝 0)) :
    Tendsto (fun n => volume.real (A' n)) atTop (𝓝 (volume.real E)) := by
  have ht : Tendsto (fun n => volume.real (symmDiff (A' n) E)) atTop (𝓝 0) := by
    simpa only [measureReal_def,Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hc
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) ht)
  rw [Real.norm_eq_abs,abs_sub_le_iff]
  have h1 := measureReal_symmDiff_le (μ := volume) ∅ (hv n) he
  have h2 := measureReal_symmDiff_le (μ := volume) ∅ he (hv n)
  have he' (B : Set (Space d)) : symmDiff B ∅ = B := by ext x; simp [Set.mem_symmDiff]
  rw [he',he'] at h1 h2
  rw [symmDiff_comm E] at h2
  exact ⟨by linarith,by linarith⟩

/-- A uniform confining ball rules out loss of volume at infinity. -/
theorem compact_sets (hm : ∀ n, MeasurableSet (A' n))
    (hb : ∀ n, A' n ⊆ Metric.ball 0 R) (hp : ∀ n, 0 < T n)
    (ht : Tendsto T atTop atTop) (M : ℝ) (he : ∀ n, vExc (dilate (T n) (A' n)) ≤ M * T n^(d.toNat-1)) :
    ∃ (k : ℕ → ℕ) (E : Set (Space d)), StrictMono k ∧ MeasurableSet E ∧ volume E ≠ ⊤ ∧
      OptimalBalls.perimeter E ≠ ⊤ ∧ Tendsto (fun i => volume (symmDiff (A' (k i)) E)) atTop (𝓝 0) := by
  have hv (i) : volume (A' i) ≠ ⊤ := measure_ne_top_of_subset (hb i) measure_ball_ne_top
  have hv' (i) : volume (A' i) ≤ ENNReal.ofReal (volume.real (Metric.ball (0 : Space d) R)) := by
    rw [measureReal_def,ENNReal.ofReal_toReal measure_ball_ne_top]
    exact measure_mono (hb i)
  obtain ⟨C,_,hC⟩ := scaled_modulus d
  obtain ⟨k,B,hk,hB,h⟩ := OptimalBalls.exists_subseq_tendstoL1loc hm hv'
    (tendsto_inv_atTop_zero.comp ht) (C := C * M) (fun n => hC _ _ M (hp n) (hm n) (hv n) (he n))
  let E := B ∩ Metric.ball (0 : Space d) R
  have hE : MeasurableSet E := hB.inter measurableSet_ball
  have hvE : volume E ≠ ⊤ := measure_ne_top_of_subset Set.inter_subset_right measure_ball_ne_top
  have hc : Tendsto (fun i => volume (symmDiff (A' (k i)) E)) atTop (𝓝 0) := by
    refine (h R).congr (fun i => congrArg volume ?_)
    ext x
    simp only [E, Set.mem_inter_iff,Set.mem_symmDiff]
    have hx : x ∈ A' (k i) → x ∈ Metric.ball 0 R := fun h => hb (k i) h
    tauto
  have hl : OptimalBalls.TendstoL1loc (fun i => A' (k i)) E := fun r =>
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hc (fun _ => zero_le)
      (fun _ => measure_mono Set.inter_subset_left)
  obtain ⟨D,_,hD⟩ := OptimalBalls.perimeter_le_of_vExc (d := d.toNat) (by cases d <;> decide)
  have hd := hD (T ∘ k) _ _ M (ht.comp hk.tendsto_atTop) (fun i => hm (k i)) (fun i => hv (k i))
    hE hl (Eventually.of_forall fun i => he (k i))
  exact ⟨k,E,hk,hE,hvE,ne_top_of_le_ne_top ENNReal.ofReal_ne_top hd,hc⟩

end OneDrop.FractionalSet
#print axioms OneDrop.FractionalSet.compact_sets
