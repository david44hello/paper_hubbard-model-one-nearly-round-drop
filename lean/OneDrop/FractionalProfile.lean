-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.Confined
public import OneDrop.FractionalSet
public import Mathlib

@[expose] public section
noncomputable section

namespace OneDrop.Fractional
open Filter Topology MeasureTheory HubbardCoexistence HubbardFerro
open HubbardRegion (Space)
open RoundDrop (Orbitals stretch surfaceTerm surfaceScale power sigma)
open HubbardSurface.Sec1 (rhoStarConst_pos)
open OneDrop.LimitBall
open scoped Classical ENNReal ContDiff InnerProductSpace

variable {d : Dim} {u v : Orbitals d} {b : Space d} {j : ℕ}

open OneDrop.FractionalSet
open RoundDrop (ExcessBound LocalRigidity)
variable {R D C M : ℝ}

/-- A genuine bounded measurable representative in scaled coordinates.
We only know confinement of the occupied set up to null sets. -/
theorem representative (h : Confined R D C j v b) :
    ∃ A : Set (Space d), MeasurableSet A ∧ A ⊆ Metric.ball 0 R ∧
      A =ᵐ[volume] rescale (j : ℝ) b v.occupied ∧
      physical (stretch d j) b A =ᵐ[volume] v.occupied := by
  let L := stretch d j
  have hL : 0 < L := RoundDrop.stretch_pos d h.pos
  let B := toMeasurable volume v.occupied
  have he : B =ᵐ[volume] v.occupied := h.state.occ.toMeasurable_ae_eq
  let A := (fun x => L • x + b) ⁻¹' B ∩ Metric.ball 0 R
  have hm : MeasurableSet A :=
    ((show Measurable (fun x : Space d => L • x + b) by fun_prop)
      (measurableSet_toMeasurable _ _)).inter measurableSet_ball
  have hP : physical L b A =ᵐ[volume] v.occupied := by
    filter_upwards [he,h.radius] with x hx hr
    change ((L⁻¹ • (x-b) : Space d) ∈ A) = (x ∈ v.occupied)
    simp only [A,Set.mem_inter_iff,Set.mem_preimage,smul_inv_smul₀ hL.ne',sub_add_cancel,
      hx, Metric.mem_ball,dist_zero_right]
    refine propext (and_iff_left_of_imp fun hp => ?_)
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hL).le,inv_mul_lt_iff₀ hL,
      mul_comm, ← dist_eq_norm]
    exact hr hp
  refine ⟨A,hm,Set.inter_subset_right,?_,hP⟩
  have hq := (measurePreserving_add_right (volume : Measure (Space d)) b).quasiMeasurePreserving
  have hr := Measure.quasiMeasurePreserving_smul (volume : Measure (Space d)) hL.ne'
  filter_upwards [hr.ae (hq.ae hP)] with x hx
  change (L⁻¹ • (L • x + b - b) ∈ A) = (L • x + b ∈ v.occupied) at hx
  rw [add_sub_cancel_right,inv_smul_smul₀ hL.ne'] at hx
  exact hx

theorem defect_control (hx : ExcessBound d) (hC : 0 < C) :
    ∃ M : ℝ, 0 < M ∧ ∀ {R D : ℝ} {j : ℕ} {v : Orbitals d} {b : Space d},
      Confined R D C j v b → v.defect Set.univ ≤ M * surfaceScale d j := by
  obtain ⟨c,hc,h⟩ := hx
  refine ⟨C/c, div_pos hC hc, fun {_ _ _ v _} hv => ?_⟩
  rw [div_mul_eq_mul_div,le_div_iff₀' hc]
  exact (h v hv.state).trans hv.cost

variable {N : ℕ → ℕ} {V : ℕ → Orbitals d} {z : ℕ → Space d}
  {A : ℕ → Set (Space d)}

theorem scaled_volume (hl : LocalRigidity d) (hD : 1 ≤ D) (hM : 0 < M)
    (ht : Tendsto N atTop atTop) (hv : ∀ i, Confined R D C (N i) (V i) (z i))
    (hm : ∀ i, (V i).defect Set.univ ≤ M * surfaceScale d (N i))
    (ha : ∀ i, physical (stretch d (N i)) (z i) (A i) =ᵐ[volume] (V i).occupied) :
    Tendsto (fun i => rhoStarConst d * volume.real (A i)) atTop (𝓝 1) := by
  have ht' : Tendsto (fun i => (N i : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp ht
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨n₀,_,hden⟩ := CompactDensity.density_from_defect hl M
    (show 0 < ε/4 by positivity) D hD
  filter_upwards [ht'.eventually (eventually_ge_atTop n₀),
    ht'.eventually (eventually_gt_atTop (2/ε))] with i h₁ h₂
  have hi := hv i
  have hn : (1 : ℝ) ≤ N i := by exact_mod_cast hi.pos
  have hj : (0 : ℝ) < N i := zero_lt_one.trans_le hn
  have hd := hden (V i) hi.state (h₁.trans hi.lower) hi.bounds.rho hi.bounds.kinetic
    ((hm i).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hj.le hi.lower (RoundDrop.power_pos d).le) hM.le))
  have hmass := (CompactDensity.mass_difference hi.state).trans hd
  have hvol := physical_volume (RoundDrop.stretch_pos d hi.pos) (z i) (A i)
  rw [show stretch d (N i) ^ d.toNat = N i from RoundDrop.scale_pow hj.le d,
    measureReal_def,measure_congr (ha i)] at hvol
  change volume.real (V i).occupied = _ at hvol
  rw [hvol,abs_le] at hmass
  have small := (div_lt_iff₀ he).mp h₂
  rw [Real.dist_eq,abs_lt]
  have hd' := mul_le_mul_of_nonneg_left
    (show (V i).trace ≤ 2 * (N i : ℝ) by linarith only [hi.upper,hn]) he.le
  constructor <;> apply lt_of_mul_lt_mul_right _ hj.le <;>
    linarith only [hmass.1,hmass.2,hd',hi.lower,hi.upper,small]

/-- The scaled sets have exact limiting volume even for a nonintegral
trace and no minimization hypothesis. -/
theorem compact_profile (hx : ExcessBound d) (hl : LocalRigidity d)
    (hD : 1 ≤ D) (hC : 0 < C) (ht : Tendsto N atTop atTop)
    (hv : ∀ i, Confined R D C (N i) (V i) (z i)) :
    ∃ (k : ℕ → ℕ) (E : Set (Space d)), StrictMono k ∧ RoundDrop.Profile d E ∧
      Converges (fun i => (N i : ℝ)) V z k E := by
  choose A hm hA hr hp using fun i => representative (hv i)
  obtain ⟨M,hM,hcontrol⟩ := defect_control hx hC
  have he (i) : OptimalBalls.vExc (OptimalBalls.dilate (stretch d (N i)) (A i)) ≤
      M * stretch d (N i) ^ (d.toNat-1) := by
    rw [RoundDrop.stretch_power, ← translation_cost_eq _ _ (z i)]
    exact (CoarseMass.translation_cost_le_defect (hv i).state
      (measurable_physical (hm i) _ _) (hp i)).trans (hcontrol (hv i))
  obtain ⟨k,E,hk,hE,hf,hper,hconv⟩ := compact_sets hm hA (T := stretch d ∘ N)
    (fun i => RoundDrop.stretch_pos d (hv i).pos) ((RoundDrop.stretch_large d).comp ht) M he
  have hvol := volume_convergence (fun i =>
    measure_ne_top_of_subset (hA (k i)) measure_ball_ne_top) hf hconv
  have hscale := scaled_volume hl hD hM ht hv (fun i => hcontrol (hv i)) hp
  have heq : rhoStarConst d * volume.real E = 1 :=
    tendsto_nhds_unique (hvol.const_mul _) (hscale.comp hk.tendsto_atTop)
  have hsize : volume.real E = (rhoStarConst d)⁻¹ := by
    apply mul_left_cancel₀ (rhoStarConst_pos d).ne'
    rw [heq, mul_inv_cancel₀ (rhoStarConst_pos d).ne']
  refine ⟨k,E,hk,⟨hE,?_,hper⟩,hconv.congr fun i => ?_⟩
  · rw [← hsize,measureReal_def,ENNReal.ofReal_toReal hf]
  apply measure_congr
  filter_upwards [hr (k i)] with x h
  exact propext (by simp only [Set.mem_symmDiff,h])

end OneDrop.Fractional
#print axioms OneDrop.Fractional.compact_profile
