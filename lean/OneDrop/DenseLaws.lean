-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.DenseDefs
public import FromZero.HighWitness
public import FromZero.ReferenceDraw
public import ExactHubbard.TorusTranslation
public import FromZero.NegativeSector
import Mathlib

@[expose] public section
noncomputable section
namespace OneDrop.Dense

open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard HubbardCoexistence.Phys FixedU.BeforeCut
open OneDrop.Torus FromZero FromZero.Patch
open Coherent Restore FixedU.Marginal
open scoped Classical InnerProductSpace

set_option autoImplicit false

variable {d : Dim} {L n r : ℕ} [NeZero L] {Z : Potential d L} {D₀ : Setup}
    {U μ ν C δ : ℝ} {f : Ensemble d L} {v : Recorded d L r}
    {g : TJConf (V d L) → ℝ}

/-- The extensive finite-volume reference, with no pressure slack. -/
theorem press_identity (hu : 0 < U) (Z : Potential d L) (μ : ℝ) :
    -press Z U μ * volume d U L =
      polaronR d U ^ 2 * (groundEnergy (FromZero.tilted Z U μ) ⊤ -
        rawE d U 0 * (torusSites d L : ℝ)) := by
  rw [press, ← neg_div, neg_neg, div_mul_cancel₀ _ (volume_pos d L hu).ne']

theorem box_identity (hz : Applies D₀ U Z) (μ : ℝ) (f : Ensemble d L) :
    box Z U μ f Finset.univ = polaronR d U ^ 2 *
      (f.avg (FromZero.tilted Z U μ) - rawE d U 0 * (torusSites d L : ℝ)) := by
  have hu : 0 < U := by linarith only [D₀.hu,hz.1]
  have hl := Nat.le_of_dvd (NeZero.pos L) hz.2.1
  rw [box_total hz.2.2.1 hu (by omega),energy_total hz.2.2.1]

theorem Ground.box_eq (hf : Ground Z U μ n f) (hz : Applies D₀ U Z) :
    box Z U μ f Finset.univ = -press Z U μ * volume d U L := by
  rw [box_identity hz, hf.2, press_identity (by linarith only [D₀.hu,hz.1] : 0 < U)]

/-- The floor is variational on the entire Fock space, for every slope. -/
theorem press_floor (hz : Applies D₀ U Z) (μ : ℝ) (f : Ensemble d L) :
    -press Z U μ * volume d U L ≤ box Z U μ f Finset.univ := by
  have hu : 0 < U := by linarith only [D₀.hu,hz.1]
  rw [press_identity hu, box_identity hz]
  exact mul_le_mul_of_nonneg_left (sub_le_sub (avg_min f _) le_rfl) (sq_nonneg _)

/-- No thermodynamic supporting line or side threshold is used here. -/
theorem press_trial_data (d : Dim) :
    ∀ᶠ U : ℝ in atTop, ∀ L : ℕ, ∀ [NeZero L], ∀ Z : Potential d L,
      Applies (setupFor d) U Z → ∀ μ : ℝ, TrialData (setupFor d) Z U μ (press Z U μ) := by
  filter_upwards [setup_available d, eventually_gt_atTop (0:ℝ),
    eventually_ge_atTop (4 * ExactHubbard.Leaf.pairConst d),
    eventually_ge_atTop (4 * localRate d (setupFor d).C₀)] with U ha hu hb hs
  intro L inst Z hz μ
  exact ⟨hz, exchange_close hu ha hb hs, press_floor hz μ⟩

theorem Ground.charge (hf : Ground Z U μ n f) :
    f.avg (chargeOp (d := d) Finset.univ) = signedCharge d L n := by
  have he (i : Fin f.n) :
      expect (chargeOp (d := d) Finset.univ) (f.v i) =
        signedCharge d L n * ‖f.v i‖ ^ 2 := by
    have hq : chargeOp (d := d) Finset.univ (f.v i) =
        (signedCharge d L n : ℂ) • f.v i := by
      rw [FromZero.chargeOp_univ_electronSector (d := d) (hf.1 i), signedCharge,
        Complex.ofReal_sub, Complex.ofReal_natCast, Complex.ofReal_natCast]
    rw [expect, hq, inner_smul_right, inner_self_eq_norm_sq_to_K, Complex.re_ofReal_mul]
    simp [← Complex.ofReal_pow]
  simp only [Ensemble.avg, he, ← Finset.mul_sum, f.unit, mul_one]

theorem Ground.vacancies (hf : Ground Z U μ n f) :
    f.avg (localVacancies Finset.univ) = signedCharge d L n + f.avg (D d L) := by
  have h := hf.charge
  rw [chargeOp,avg_sub] at h
  exact sub_eq_iff_eq_add.mp h

theorem wave_vacancy (hr : f.RecordedBy v) (hg : IsLocalGauge (torusGraph d.toNat L) g) :
    occupation d Finset.univ (amplitudes g v.ψ) = f.avg (localVacancies Finset.univ) := by
  rw [count_measured hg]
  simp only [localVacancies,ExactHubbard.Join.avg_sum,vacancy_eq hr]

/-- Number pinning in the upstream reference construction preserves the
whole-torus surface energy of the original record in the cell statement. -/
theorem wave_surface (hl : 4 ≤ L) (hu : 0 < U) (hr : f.RecordedBy v)
    (hg : IsLocalGauge (torusGraph d.toNat L) g) (m : ℝ) :
    surfaceEnergy d (polaronR d U) m Finset.univ (amplitudes g v.ψ) =
      surfaceEnergy d (polaronR d U) m Finset.univ (amplitudes g (numbered v).ψ) := by
  change surfaceEnergy d _ _ _ (projectedFamily v g) =
    surfaceEnergy d _ _ _ (projectedFamily (numbered v) g)
  rw [recorded_surface hl hu hg,records_surface hg hl hu (numbered_records hr g) hr]
  simp only [localVacancies,ExactHubbard.Join.avg_sum,vacancy_eq hr]

/-- The price allowance here permits twice the critical charge. The
upstream high-state allowance only covers charges below critical. -/
def denseMoment (d : Dim) (D₀ : Setup) :=
  momentRate d D₀.C₀ (2 * highPrice d)

def denseWall (d : Dim) (D₀ : Setup) :=
  referenceCoeff d D₀.C₀ (denseMoment d D₀)

theorem denseWall_nonneg (d : Dim) (D₀ : Setup) : 0 ≤ denseWall d D₀ :=
  reference_coeff_nn d D₀.hc
    (moment_rate_pos d D₀.hc (mul_nonneg (by norm_num) (high_price_pos d).le)).le

theorem Ground.reference (hf : Ground Z U μ n f) (hz : Applies D₀ U Z)
    (hu : 160 ≤ U) (hm : μ ∈ Set.Icc (0 : ℝ) (kappaConst d + 1))
    (hs : μ ≤ polaronR d U ^ 2) (hp : 0 ≤ press Z U μ)
    (hq : signedCharge d L n ≤ 2 * rhoStarConst d * volume d U L) :
    ReferenceBound Z U μ (press Z U μ) 0 (denseWall d D₀) f ∧
      (∑ x, doublePrice U f x) ≤ 4 * denseMoment d D₀ / U * volume d U L := by
  have hu' : 0 < U := by linarith only [hu]
  have hv := volume_pos d L hu'
  have hl := Nat.le_of_dvd (NeZero.pos L) hz.2.1
  have hr := Sec1.rhoStarConst_pos d
  have hK : 0 ≤ 2 * highPrice d := mul_nonneg (by norm_num) (high_price_pos d).le
  have hmc : μ * f.avg (chargeOp Finset.univ) ≤ 2 * highPrice d * volume d U L := by
    rw [hf.charge, highPrice]
    apply (mul_le_mul_of_nonneg_left hq hm.1).trans
    convert mul_le_mul_of_nonneg_right hm.2
      (by positivity : 0 ≤ 2 * rhoStarConst d * volume d U L) using 1
    ring
  have he : box Z U μ f Finset.univ ≤ (-press Z U μ + 0) * volume d U L := by
    rw [add_zero,hf.box_eq hz]
  have h₁ : -press Z U μ + 0 ≤ 1 := by linarith only [hp]
  have h₂ := (div_le_one hu').mpr hz.1
  refine ⟨periodic_reference hz.2.2.1 hu (by omega) D₀.hc h₂ ⟨hm.1,hs⟩ hK hmc h₁ he, ?_⟩
  have ht := moment_total hz.2.2.1 hu (by omega) D₀.hc h₂ ⟨hm.1,hs⟩
    (he.trans (mul_le_of_le_one_left hv.le h₁)) hmc
  rw [div_mul_eq_mul_div,le_div_iff₀ hu',denseMoment]
  linarith only [ht,Finset.sum_nonneg (s := Finset.univ)
    (fun x _ => abs_nonneg (localShare Z U μ f x))]

/-- No assumption that the mean vacancy count is below the critical value. -/
theorem projected_estimate (h : TrialData D₀ Z U μ (press Z U μ))
    (hu : 160 ≤ U) (hm : 0 ≤ μ) (hp : 0 ≤ press Z U μ)
    (hf : Ground Z U μ n f) (hr : f.RecordedBy v)
    (hg : IsLocalGauge (torusGraph d.toNat L) g)
    (ho : f.avg (localVacancies Finset.univ) ≤ 3 * volume d U L)
    (hD : f.avg (D d L) ≤ volume d U L)
    {t : ℝ} (hd : (∑ x, doublePrice U f x) ≤ t * volume d U L)
    (ht : D₀.C / U ≤ t) (he : localRate d D₀.C₀ / polaronR d U ^ d.toNat ≤ t)
    (hn : |μ - kappaConst d| ≤ 2*t) :
    surfaceEnergy d (polaronR d U) (kappaConst d) Finset.univ
      (amplitudes g (numbered v).ψ) ≤ (12 + 272 * (d.toNat : ℝ)) * t * volume d U L := by
  have hl := Nat.le_of_dvd (NeZero.pos L) h.applies.2.1
  have hu' : 0 < U := by linarith only [hu]
  have hv := volume_pos d L hu'
  have hvac : 0 ≤ f.avg (localVacancies Finset.univ) := by
    rw [localVacancies,avg_sum]
    exact Finset.sum_nonneg fun _ _ => Join.avg_empty _ _
  have hpos := div_nonneg (rate_nn d D₀)
    (pow_pos (HubbardSurface.polaronR_pos d hu') d.toNat).le
  have hs := mul_le_mul_of_nonneg_left (add_le_add ho hD) hpos
  have ht' := mul_le_mul (le_abs_self (μ-kappaConst d)) ho hvac (abs_nonneg _)
  have hb := projected_whole h (by linarith only [hu]) hm hr hg
  rw [hf.box_eq h.applies] at hb
  rw [torus_reprice hl hu' hr hg μ]
  linarith only [hb, hs, ht', mul_nonneg hp hv.le, mul_le_mul_of_nonneg_right ht hv.le,
    mul_le_mul_of_nonneg_right he hv.le, mul_le_mul_of_nonneg_right hn hv.le,
    mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ 272 * (d.toNat:ℝ))]

def denseLoad (d : Dim) := 1 + d.toReal + (kappaConst d + 1) * 3

theorem denseLoad_pos (d : Dim) : 0 < denseLoad d := by
  have := Sec1.dim_toReal_pos d
  have := Sec1.kappaConst_pos d
  unfold denseLoad
  positivity

theorem load_bound (hu : 0 < U) (ht : IsEvenTorusSize L)
    (hg : IsLocalGauge (torusGraph d.toNat L) g) (v : Recorded d L r)
    (ho : occupation d Finset.univ (amplitudes g v.ψ) ≤ 3 * volume d U L)
    (he : surfaceEnergy d (polaronR d U) (kappaConst d) Finset.univ
      (amplitudes g v.ψ) ≤ volume d U L) :
    Reference.load (polaronR d U) Finset.univ g v ≤
      denseLoad d * WeakExchange.vol d (polaronR d U) (Finset.univ : Region d L) := by
  have hR := HubbardSurface.polaronR_pos d hu
  have hs := div_le_div_of_nonneg_right (high_singlets ht hg v) (pow_pos hR d.toNat).le
  have hd := Sec1.dim_toReal_pos d
  have hK := Sec1.kappaConst_pos d
  have hx := Sec1.exchangeDensity_pos d
  have hq : 0 ≤ exchangeDensity d.toNat / d.toReal *
      ((bonds d L Finset.univ).card / (2:ℝ)) / polaronR d U^d.toNat := by positivity
  have h₁ := mul_le_mul_of_nonneg_left ho (by positivity : 0 ≤ kappaConst d+1)
  rw [surfaceEnergy,amplitudes_unit (g := g) (d := d) (L := L) hg.sq_one v,mul_one,sub_div] at he
  rw [Reference.load,denseLoad,GlueAverage.vol_univ]
  simp only [volume,div_eq_mul_inv] at hs he hq h₁ ⊢
  linarith only [hs,he,hq,h₁]

/-- Common input for the two cell arguments. Both estimates refer to
the given record, which need not have been chosen by an existence proof. -/
structure Waves (U δ : ℝ) (f : Ensemble d L) (v : Recorded d L r)
    (g : TJConf (V d L) → ℝ) : Prop where
  occupation_eq : occupation d Finset.univ (amplitudes g v.ψ) =
    f.avg (localVacancies Finset.univ)
  energy : surfaceEnergy d (polaronR d U) (kappaConst d) Finset.univ
    (amplitudes g v.ψ) ≤ δ * volume d U L
  occupation_cap : occupation d Finset.univ (amplitudes g v.ψ) ≤ 3 * volume d U L
  energy_cap : surfaceEnergy d (polaronR d U) (kappaConst d) Finset.univ
    (amplitudes g v.ψ) ≤ volume d U L
  load : Reference.load (polaronR d U) Finset.univ g v ≤
    denseLoad d * WeakExchange.vol d (polaronR d U) (Finset.univ : Region d L)

/-- The lower vacancy tolerance is ν and the upper tolerance is a.
Keeping them separate also permits using the full closed charge interval
with an arbitrarily small additional tolerance on the upper side. -/
structure Physical (Z : Potential d L) (U μ ν a δ : ℝ) (f : Ensemble d L) : Prop where
  trial : TrialData (setupFor d) Z U μ (press Z U μ)
  minimum : box Z U μ f Finset.univ = -press Z U μ * volume d U L
  bound : ReferenceBound Z U μ (press Z U μ) 0 (denseWall d (setupFor d)) f
  large : 300000 ≤ U
  radius : 1 ≤ polaronR d U
  near : |μ - kappaConst d| ≤ δ
  adjusted_near : |adjusted d (setupFor d) U μ - kappaConst d| ≤ δ
  double : polaronR d U ^ 2 * f.avg (D d L) ≤ δ * volume d U L
  lower : (1-ν) * rhoStarConst d ≤ vacancyDensity U f
  upper : f.avg (localVacancies Finset.univ) ≤ (1+a) * rhoStarConst d * volume d U L
  waves : ∀ {r : ℕ} {v : Recorded d L r}, f.RecordedBy v →
    ∀ {g : TJConf (V d L) → ℝ}, IsLocalGauge (torusGraph d.toNat L) g →
      Waves U δ f v g
  pinned : ∀ {r : ℕ} {v : Recorded d L r}, f.RecordedBy v →
    ∀ {g : TJConf (V d L) → ℝ}, IsLocalGauge (torusGraph d.toNat L) g →
      Waves U δ f (numbered v) g

theorem Waves.interval {a : ℝ} (hw : Waves U δ f v g) (h : Physical Z U μ ν a δ f) :
    occupation d Finset.univ (amplitudes g v.ψ) ∈
      Set.Icc ((1-ν) * rhoStarConst d * volume d U L) ((1+a) * rhoStarConst d * volume d U L) := by
  have hu : 0 < U := by linarith only [h.large]
  rw [hw.occupation_eq]
  exact ⟨(le_div_iff₀ (volume_pos d L hu)).mp h.lower,h.upper⟩

private structure Scales (d : Dim) (U μ t : ℝ) : Prop where
  large : 300000 ≤ U
  radius : 1 ≤ polaronR d U
  slope : μ ∈ Set.Icc (0:ℝ) (kappaConst d + 1)
  small : μ ≤ polaronR d U ^ 2
  near : |μ - kappaConst d| ≤ 2*t
  tail : (setupFor d).C / U ≤ t
  local_bound : localRate d (setupFor d).C₀ / polaronR d U ^ d.toNat ≤ t
  double : 4 * denseMoment d (setupFor d) / U ≤ t

private theorem scales (d : Dim) (hC : 0 < C) {t : ℝ} (ht : 0 < t) (ht₁ : t ≤ 1/2) :
    ∀ᶠ U : ℝ in atTop, ∀ l : ℝ, C/t ≤ l →
      Scales d U (scaledSlope d U + C/l) t := by
  have hr := radius_tends d
  have hr₂ := (tendsto_pow_atTop (n := 2) (by decide)).comp hr
  have hrd := (tendsto_pow_atTop (n := d.toNat) (by cases d <;> decide)).comp hr
  have hl : Tendsto (fun U : ℝ => localRate d (setupFor d).C₀ / polaronR d U ^ d.toNat)
      atTop (𝓝 0) := tendsto_const_nhds.div_atTop hrd
  have hD : Tendsto (fun U : ℝ => 4 * denseMoment d (setupFor d) / U) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hT : Tendsto (fun U : ℝ => (setupFor d).C / U) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hm : Tendsto (scaledSlope d) atTop (𝓝 (kappaConst d)) := FromZero.Leaf.initial_limit d
  filter_upwards [eventually_ge_atTop (300000:ℝ),radius_large d,
    hr₂.eventually_ge_atTop (kappaConst d+1), scaledSlope_eventually_nonneg d,
    Metric.tendsto_nhds.mp hm t ht, hT.eventually (ge_mem_nhds ht),
    hl.eventually (ge_mem_nhds ht), hD.eventually (ge_mem_nhds ht)]
    with U hu hR hR₂ h₀ h₁ h₂ h₃ h₄
  intro l hl'
  have hpos := (div_pos hC ht).trans_le hl'
  have hs : C/l ≤ t := (div_le_iff₀ hpos).mpr
    ((div_le_iff₀ ht).mp hl' |>.trans_eq (mul_comm _ _))
  have hx := (div_pos hC hpos).le
  rw [Real.dist_eq,abs_lt] at h₁
  have hk : scaledSlope d U + C/l ≤ kappaConst d + 1 := by linarith only [h₁.2,hs,ht₁]
  refine ⟨hu,hR,⟨add_nonneg h₀ hx,hk⟩,hk.trans hR₂,?_,h₂,h₃,h₄⟩
  rw [abs_le]
  constructor <;> linarith only [h₁.1,h₁.2,hs,hx,ht]

set_option maxHeartbeats 1200000 in
private theorem physical_of_scales {t a : ℝ} (h : TrialData (setupFor d) Z U μ (press Z U μ))
    (hs : Scales d U μ t) (ht : 0 < t) (ht₁ : t ≤ 1/2)
    (hδ : (12 + 272 * (d.toNat : ℝ)) * t ≤ min 1 δ)
    (ha : a ≤ 1) (hp : 0 ≤ press Z U μ) (hf : Ground Z U μ n f)
    (hq : density d U L n ∈
      Set.Icc ((1-ν) * rhoStarConst d) ((1+a) * rhoStarConst d - t)) :
    Physical Z U μ ν a δ f := by
  have hu : 160 ≤ U := by linarith only [hs.large]
  have hu' : 0 < U := by linarith only [hu]
  have hv := volume_pos d L hu'
  have hr := Sec1.rhoStarConst_pos d
  have htL : IsEvenTorusSize L :=
    ⟨Nat.le_of_dvd (NeZero.pos L) h.applies.2.1,
      even_iff_two_dvd.mpr ((by decide : 2 ∣ 4).trans h.applies.2.1)⟩
  have hl := (le_div_iff₀ hv).mp hq.1
  have hh := (div_le_iff₀ hv).mp hq.2
  have hcap : (1+a) * rhoStarConst d * volume d U L ≤ 2 * rhoStarConst d * volume d U L :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith only [ha]) hr.le) hv.le
  have hq' : signedCharge d L n ≤ 2 * rhoStarConst d * volume d U L := by
    linarith only [hh,hcap,mul_pos ht hv]
  obtain ⟨hb,hd⟩ := hf.reference h.applies hu hs.slope hs.small hp hq'
  have hd' := hd.trans (mul_le_mul_of_nonneg_right hs.double hv.le)
  have hD : 0 ≤ f.avg (D d L) := by
    rw [D,avg_sum]
    exact Finset.sum_nonneg fun _ _ => Join.avg_double _ _
  have hR : 1 ≤ polaronR d U ^ 2 := one_le_pow₀ hs.radius
  have hscaled := hd'
  rw [double_total] at hscaled
  have hDb := (le_mul_of_one_le_left hD hR).trans hscaled
  have hD₁ := hDb.trans (mul_le_of_le_one_left hv.le (by linarith only [ht₁]))
  have hup : f.avg (localVacancies Finset.univ) ≤ (1+a) * rhoStarConst d * volume d U L := by
    rw [hf.vacancies]
    linarith only [hh,hDb]
  have ho : f.avg (localVacancies Finset.univ) ≤ 3 * volume d U L :=
    (hup.trans hcap).trans (mul_le_mul_of_nonneg_right
      (by linarith only [Sec1.rhoStar_lt_one d]) hv.le)
  have h₁ := hδ.trans (min_le_left _ _)
  have h₂ := hδ.trans (min_le_right _ _)
  have h₃ : 3*t ≤ δ := by
    linarith only [h₂,ht,mul_nonneg (Nat.cast_nonneg (α := ℝ) d.toNat) ht.le]
  have hloc := div_nonneg (rate_nn d (setupFor d))
    (pow_pos (HubbardSurface.polaronR_pos d hu') d.toNat).le
  have hw {j : ℕ} {w : Recorded d L j} {g : TJConf (V d L) → ℝ}
      (hg : IsLocalGauge (torusGraph d.toNat L) g)
      (heq : occupation d Finset.univ (amplitudes g w.ψ) = f.avg (localVacancies Finset.univ))
      (he : surfaceEnergy d (polaronR d U) (kappaConst d) Finset.univ
        (amplitudes g w.ψ) ≤ (12 + 272 * (d.toNat : ℝ)) * t * volume d U L) :
      Waves U δ f w g :=
    ⟨heq, he.trans (mul_le_mul_of_nonneg_right h₂ hv.le),
      heq.trans_le ho, he.trans (mul_le_of_le_one_left hv.le h₁),
      load_bound hu' htL hg w (heq.trans_le ho) (he.trans (mul_le_of_le_one_left hv.le h₁))⟩
  have hE {j : ℕ} {w : Recorded d L j} (hw : f.RecordedBy w)
      {g : TJConf (V d L) → ℝ} (hg : IsLocalGauge (torusGraph d.toNat L) g) :=
    projected_estimate h hu hs.slope.1 hp hf hw hg ho hD₁ hd' hs.tail hs.local_bound hs.near
  refine ⟨h,hf.box_eq h.applies,hb,hs.large,hs.radius,hs.near.trans (by linarith only [ht,h₃]),
    ?_,hscaled.trans (mul_le_mul_of_nonneg_right (by linarith only [ht,h₃]) hv.le),?_,hup,?_,?_⟩
  · rw [adjusted,abs_le]
    constructor <;> linarith only [h₃,ht,hloc,hs.local_bound,(abs_le.mp hs.near).1,
      (abs_le.mp hs.near).2]
  · rw [vacancyDensity,le_div_iff₀ hv,hf.vacancies]
    exact hl.trans (le_add_of_nonneg_right hD)
  · intro j w hr hgauge hg
    exact hw hg (wave_vacancy hr hg) ((wave_surface htL.1 hu' hr hg _).trans_le (hE hr hg))
  · intro j w hr hgauge hg
    exact hw hg (numbered_vacancy htL.1 hu' hr hg) (hE hr hg)

/-- Uniform in L, in the realization, in the electron sector and in
every minimizing mixture. The two tolerances b < a reserve room for
the doublons when converting charge to vacancy count. -/
theorem uniform_physical (d : Dim) (ν : ℝ) {a b : ℝ} (hba : b < a) (ha : a ≤ 1)
    (hC : 0 < C) (hδ : 0 < δ) :
    ∃ l₀ : ℝ, 1 ≤ l₀ ∧ ∀ᶠ U : ℝ in atTop,
      ∀ L : ℕ, ∀ [NeZero L], l₀ ≤ ell d U L → ∀ Z : Potential d L, Applies (setupFor d) U Z →
        let m := scaledSlope d U + C / ell d U L
        0 ≤ press Z U m → ∀ n : ℕ, ∀ f : Ensemble d L, Ground Z U m n f →
          density d U L n ∈ Set.Icc ((1-ν) * rhoStarConst d) ((1+b) * rhoStarConst d) →
          Physical Z U m ν a δ f := by
  have hr := Sec1.rhoStarConst_pos d
  let t := min (1/2 : ℝ) (min ((a-b)*rhoStarConst d) (min 1 δ / (12 + 272 * (d.toNat:ℝ))))
  have ht : 0 < t := by have := sub_pos.mpr hba; unfold t; positivity
  have ht₁ : t ≤ 1/2 := min_le_left _ _
  have ht₂ : t ≤ (a-b)*rhoStarConst d := (min_le_right _ _).trans (min_le_left _ _)
  have ht₃ : t ≤ min 1 δ / (12 + 272 * (d.toNat:ℝ)) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have ht₄ := (le_div_iff₀ (by positivity : 0 < 12 + 272 * (d.toNat:ℝ))).mp ht₃
  rw [mul_comm] at ht₄
  refine ⟨max 1 (C/t),le_max_left _ _,?_⟩
  filter_upwards [scales d hC ht ht₁,press_trial_data d] with U hs h
  intro L inst hl Z hz m hp n f hf hq
  exact physical_of_scales (h L Z hz m) (hs _ ((le_max_right _ _).trans hl)) ht ht₁ ht₄
    ha hp hf ⟨hq.1,hq.2.trans (by linarith only [ht₂])⟩

/-- Apply an eventual estimate with a fixed lower bound on the scaled
side using the exact order of parameters of Lemma 3.1. -/
theorem physical_on_tori (d : Dim) (ν S : ℝ) {a b : ℝ} (hba : b < a) (ha : a ≤ 1)
    (hC : 0 < C) (hδ : 0 < δ) :
    ∃ R₀ l₀ : ℝ, 1 ≤ R₀ ∧ 16 * S ≤ l₀ ∧
      OnTori d (setupFor d) R₀ l₀ fun U L [NeZero L] Z =>
        let m := scaledSlope d U + C / ell d U L
        0 ≤ press Z U m → ∀ n : ℕ, ∀ f : Ensemble d L, Ground Z U m n f →
          density d U L n ∈ Set.Icc ((1-ν) * rhoStarConst d) ((1+b) * rhoStarConst d) →
          Physical Z U m ν a δ f := by
  obtain ⟨l,_,h⟩ := uniform_physical d ν hba ha hC hδ
  obtain ⟨u,hu⟩ := eventually_atTop.mp ((setup_available d).and h)
  refine ⟨max 1 u,max (16*S) l,le_max_left _ _,le_max_left _ _,?_⟩
  intro U hU hR
  have hR₁ := (le_max_left _ _).trans hR
  have hu' := ((le_max_right _ _).trans hR).trans
    ((le_self_pow₀ hR₁ (by cases d <;> decide : d.toNat ≠ 0)).trans
      (FromZero.scale_le_U hU hR₁))
  refine ⟨(hu U hu').1,?_⟩
  intro L inst _ hl Z hz
  exact (hu U hu').2 L ((le_max_right _ _).trans hl) Z hz

theorem density_iff (hu : 0 < U) :
    |signedCharge d L n - rhoStarConst d * volume d U L| ≤
        ν * rhoStarConst d * volume d U L ↔
      density d U L n ∈ Set.Icc ((1-ν) * rhoStarConst d) ((1+ν) * rhoStarConst d) := by
  have hv := volume_pos d L hu
  rw [abs_le, Set.mem_Icc, density, le_div_iff₀ hv, div_le_iff₀ hv]
  constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith only [h₁,h₂]

/-- The full closed charge window of DenseAt, with arbitrary extra
upper vacancy tolerance. No margin is needed on the lower side. -/
theorem full_interval_physical (d : Dim) (hν : ν ∈ Set.Ioc (0:ℝ) (1/16))
    (hC : 0 < C) (hδ : 0 < δ) :
    ∃ l₀ : ℝ, 1 ≤ l₀ ∧ ∀ᶠ U : ℝ in atTop,
      ∀ L : ℕ, ∀ [NeZero L], l₀ ≤ ell d U L → ∀ Z : Potential d L, Applies (setupFor d) U Z →
        let m := scaledSlope d U + C / ell d U L
        0 ≤ press Z U m → ∀ n : ℕ, ∀ f : Ensemble d L, Ground Z U m n f →
          |signedCharge d L n - rhoStarConst d * volume d U L| ≤
            ν * rhoStarConst d * volume d U L →
          Physical Z U m ν (ν + min ν δ) δ f := by
  have ha : ν + min ν δ ≤ 1 := by linarith only [hν.2,min_le_left ν δ]
  obtain ⟨l,hl,h⟩ := uniform_physical d ν (lt_add_of_pos_right ν (lt_min hν.1 hδ)) ha hC hδ
  refine ⟨l,hl,?_⟩
  filter_upwards [h,eventually_gt_atTop (0:ℝ)] with U hU hu
  intro L inst hl Z hz m hp n f hf hq
  exact hU L hl Z hz hp n f hf ((density_iff hu).mp hq)

/-- In particular the charge upper cut 1+3ν/4 gives the exact vacancy
cut 1+ν. The charge lower cut remains 1-ν. -/
theorem margin_physical (d : Dim) (hν : ν ∈ Set.Ioc (0:ℝ) (1/16))
    (hC : 0 < C) (hδ : 0 < δ) :
    ∃ l₀ : ℝ, 1 ≤ l₀ ∧ ∀ᶠ U : ℝ in atTop,
      ∀ L : ℕ, ∀ [NeZero L], l₀ ≤ ell d U L → ∀ Z : Potential d L, Applies (setupFor d) U Z →
        let m := scaledSlope d U + C / ell d U L
        0 ≤ press Z U m → ∀ n : ℕ, ∀ f : Ensemble d L, Ground Z U m n f →
          density d U L n ∈ Set.Icc ((1-ν) * rhoStarConst d) ((1+3*ν/4) * rhoStarConst d) →
          Physical Z U m ν ν δ f :=
  uniform_physical d ν (by linarith only [hν.1] : 3*ν/4 < ν)
    (by linarith only [hν.2]) hC hδ

/-- Reprice the actual minimizer at the initial slope. -/
theorem Ground.torus_energy (hf : Ground Z U μ n f) (hz : Applies D₀ U Z) :
    Cut.torusEnergy Z U f =
      -press Z U μ * volume d U L + (μ - scaledSlope d U) * signedCharge d L n := by
  have hu : 0 < U := by linarith only [hz.1,D₀.hu]
  have hR := HubbardSurface.polaronR_pos d hu
  rw [← hf.box_eq hz,box_identity hz,Cut.torusEnergy,
    show Cut.m₀ d U = scaledSlope d U from rfl,FromZero.tilted,FromZero.tilted,
    Join.avg_add,Join.avg_add,Join.avg_real,Join.avg_real,hf.charge]
  field_simp
  ring

/-- The steepness estimate of Lemma 3.1 leaves room before 1+ν even
without a prior upper bound on the charge. -/
theorem steep_margin {c B ε : ℝ} (hν : ν ∈ Set.Ioc (0:ℝ) (1/16)) (hc : 0 < c)
    (hz : Applies D₀ U Z) (hsteep : steep d U L ν c B ε)
    (he : ε ≤ c*ν*rhoStarConst d/8) (hl : (C+B) / ell d U L ≤ c*ν/16)
    (hf : Ground Z U (scaledSlope d U + C / ell d U L) n f)
    (hp : 0 ≤ press Z U (scaledSlope d U + C / ell d U L))
    (hq : 0 ≤ signedCharge d L n) :
    density d U L n ≤ (1+3*ν/4) * rhoStarConst d := by
  have hu : 0 < U := by linarith only [hz.1,D₀.hu]
  have hv := volume_pos d L hu
  have hr := Sec1.rhoStarConst_pos d
  have hn : n ≤ torusSites d L := by
    unfold signedCharge at hq
    exact_mod_cast (sub_nonneg.mp hq)
  obtain ⟨Y,hY⟩ := hz.2.2.2
  have hs := (hsteep n hn).trans (sectorValue_le_torusEnergy hu hY (by omega) hf.1)
  rw [hf.torus_energy hz,add_sub_cancel_left] at hs
  have h₀ := mul_le_mul_of_nonneg_left (le_max_left
    (signedCharge d L n - (1+ν/2) * rhoStarConst d * volume d U L) 0) hc.le
  rw [add_div] at hl
  have h₁ := mul_le_mul_of_nonneg_right hl hq
  have h₂ := mul_le_mul_of_nonneg_right he hv.le
  have h₃ := mul_nonneg hp hv.le
  have hν' := hν.1
  have h₄ : 0 < c - c*ν/16 := by
    linarith only [hc,mul_le_mul_of_nonneg_left hν.2 hc.le]
  have h₅ : (1+3*ν/4) * rhoStarConst d * volume d U L ≤ 2 * rhoStarConst d * volume d U L :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith only [hν.2]) hr.le) hv.le
  rw [density,div_le_iff₀ hv]
  apply le_of_mul_le_mul_left _ h₄
  linarith only [hs,h₀,h₁,h₂,h₃,mul_le_mul_of_nonneg_left h₅
    (by positivity : 0 ≤ c*ν/16)]

/-- Direct input from the scalar part of Lemma 3.1. Only the charge
lower cut is needed when the finite-volume steepness bound is available. -/
theorem steep_physical (d : Dim) (hν : ν ∈ Set.Ioc (0:ℝ) (1/16))
    {c : ℝ} (hc : 0 < c) (B : ℝ) (hC : 0 < C) (hδ : 0 < δ) :
    ∃ l₀ : ℝ, 1 ≤ l₀ ∧ ∀ᶠ U : ℝ in atTop,
      ∀ L : ℕ, ∀ [NeZero L], l₀ ≤ ell d U L → ∀ Z : Potential d L, Applies (setupFor d) U Z →
        let m := scaledSlope d U + C / ell d U L
        0 ≤ press Z U m → ∀ n : ℕ, ∀ f : Ensemble d L, Ground Z U m n f →
          (1-ν) * rhoStarConst d ≤ density d U L n →
          ∀ ε ≤ c*ν*rhoStarConst d/8, steep d U L ν c B ε → Physical Z U m ν ν δ f := by
  obtain ⟨l,hl,h⟩ := margin_physical d hν hC hδ
  have hν' := hν.1
  have hp₀ : 0 < c*ν/16 := by positivity
  refine ⟨max l ((C+B)/(c*ν/16)),hl.trans (le_max_left _ _),?_⟩
  filter_upwards [h,eventually_gt_atTop (0:ℝ)] with U hU hu
  intro L inst hL Z hz m hp n f hf hq ε he hs
  have hv := volume_pos d L hu
  have hL' := (le_max_left _ _).trans hL
  have hp' := zero_lt_one.trans_le (hl.trans hL')
  have ht : (C+B) / ell d U L ≤ c*ν/16 :=
    (div_le_iff₀ hp').mpr (((div_le_iff₀ hp₀).mp ((le_max_right _ _).trans hL)).trans_eq
      (mul_comm _ _))
  have hq' : 0 ≤ signedCharge d L n := le_trans
    (mul_nonneg (mul_nonneg (by linarith only [hν.2]) (Sec1.rhoStarConst_pos d).le) hv.le)
    ((le_div_iff₀ hv).mp hq)
  exact hU L hL' Z hz hp n f hf ⟨hq,steep_margin hν hc hz hs he ht hf hp hq'⟩

private theorem remove_sector {ψ : Vec d L}
    (hψ : ψ ∈ electronSector (V d L × Fin 2) n) (l : List (V d L)) :
    removeList (d := d) l ψ ∈ electronSector (V d L × Fin 2) (n-l.length) := by
  induction l with
  | nil => simpa [removeList] using hψ
  | cons x l ih =>
    have he : removeList (d := d) (x::l) = annihilate (x,1) * removeList (d := d) l :=
      by simp [removeList]
    intro X hx
    rw [he,Module.End.mul_apply,annihilate_apply]
    split
    · rfl
    rename_i hn
    have hne : (insert (x,(1:Fin 2)) X).card ≠ n-l.length := by
      rw [Finset.card_insert_of_notMem hn]
      simp only [List.length_cons] at hx
      omega
    rw [ih _ hne,mul_zero]

/-- Each recorded coordinate has a definite hole number. This is
needed for applying sector estimates directly to the record in DenseAt. -/
theorem Ground.sectors (hf : Ground Z U μ n f) (hr : f.RecordedBy v)
    (g : TJConf (V d L) → ℝ) :
    JointState.SectorMixture (amplitudes g v.ψ) := by
  obtain ⟨e,he⟩ := hr
  intro i
  let S := (e i).2
  have hv : v.ψ i ∈ electronSector (V d L × Fin 2) (n-S.toList.length) := by
    rw [he,Ensemble.eraseBranch]
    apply remove_sector (d := d) (n := n) _ S.toList
    intro X hx
    simp [ExactHubbard.weighted,hf.1 (e i).1 X hx]
  refine ⟨Fintype.card (V d L) - (n-S.toList.length),?_⟩
  intro ζ hζ
  have hne : (emb ζ).card ≠ n-S.toList.length := by
    have := card_emb ζ
    omega
  change (g ζ:ℂ) * v.ψ i (emb ζ) = 0
  rw [hv _ hne,mul_zero]

theorem Ground.records (hf : Ground Z U μ n f) (hr : f.RecordedBy v)
    (g : TJConf (V d L) → ℝ) :
    Records g f (amplitudes g v.ψ) :=
  records_fixed hr (hf.sectors hr g)

/-- The translated records used for the cubic measurements satisfy
the same whole-torus estimates, with no change of constants. -/
theorem Physical.shift {a : ℝ} (h : Physical Z U μ ν a δ f)
    (hr : f.RecordedBy v) (hg : IsLocalGauge (torusGraph d.toNat L) g)
    {t : V d L} {u : Occupation d L → ℝ} (hu : Spin.shiftSigns (d := d) t u) :
    Waves U δ f (movedRecord v hu) g := by
  have hU : 0 < U := by linarith only [h.large]
  have hL := Nat.le_of_dvd (NeZero.pos L) h.trial.applies.2.1
  have hw := h.waves hr hg
  have ho : occupation d Finset.univ (amplitudes g (movedRecord v hu).ψ) =
      occupation d Finset.univ (amplitudes g v.ψ) := by
    rw [count_measured hg,pull_count,count_measured hg]
  have he := pull_energy hL hU hg hu v (kappaConst d)
  have hev : IsEvenTorusSize L :=
    ⟨hL,even_iff_two_dvd.mpr ((by decide : 2 ∣ 4).trans h.trial.applies.2.1)⟩
  have h₁ := ho.trans_le hw.occupation_cap
  have h₂ := he.trans_le hw.energy_cap
  exact ⟨ho.trans hw.occupation_eq,he.trans_le hw.energy,h₁,h₂,
    load_bound hU hev hg _ h₁ h₂⟩

/-- The mean vacancy density on every translated region for the
original record. This avoids an identification of the measurements of
a record with those of its number-pinned refinement. -/
theorem Physical.translated_density {a : ℝ} (h : Physical Z U μ ν a δ f)
    (hr : f.RecordedBy v) (hg : IsLocalGauge (torusGraph d.toNat L) g)
    {u : V d L → Occupation d L → ℝ} (hu : ∀ t, Spin.shiftSigns (d := d) t (u t))
    (Y : Region d L) :
    (Outside.unifSiteLaw d L).mean (fun t =>
      occupation d Y (RefCells.ensemble g hu v t)) =
      WeakExchange.vol d (polaronR d U) Y * vacancyDensity U f := by
  let F := fun t => amplitudes g (v.shift hu t).ψ
  change (Outside.unifSiteLaw d L).mean (fun t => occupation d Y (F t)) = _
  have hc : ∀ t, occupation d Y (F t) = ∑ i, occupation d Y ((v.shift hu t).waves g i) :=
    fun t => (occupation_register Y (F t)).symm
  have hb : (∑ i, occupation d Finset.univ (v.waves g i)) = f.avg (localVacancies Finset.univ) :=
    (occupation_register Finset.univ (amplitudes g v.ψ)).trans (wave_vacancy hr hg)
  have hm (i) : (Outside.unifSiteLaw d L).mean (fun t => occupation d Y ((v.shift hu t).waves g i)) =
      Y.card / (torusSites d L:ℝ) * occupation d Finset.univ (v.waves g i) :=
    Spin.mean_occupation hg hu (v.projected i) Y
  have hv := volume_pos d L (by linarith only [h.large] : 0 < U)
  have he := Spin.fraction_vol Y (polaronR d U)
  rw [GlueAverage.vol_univ] at he
  simp_rw [hc,Law.mean_sum,hm]
  rw [← Finset.mul_sum,hb,← he,mul_assoc,vacancyDensity]
  exact congrArg (fun y : ℝ => (Y.card:ℝ) / torusSites d L * y)
    (mul_div_cancel₀ (f.avg (localVacancies Finset.univ)) hv.ne').symm

end OneDrop.Dense

#print axioms OneDrop.Dense.press_trial_data
#print axioms OneDrop.Dense.Ground.box_eq
#print axioms OneDrop.Dense.Ground.vacancies
#print axioms OneDrop.Dense.wave_vacancy
#print axioms OneDrop.Dense.wave_surface
#print axioms OneDrop.Dense.Ground.reference
#print axioms OneDrop.Dense.projected_estimate
#print axioms OneDrop.Dense.Waves.interval
#print axioms OneDrop.Dense.uniform_physical
#print axioms OneDrop.Dense.physical_on_tori
#print axioms OneDrop.Dense.full_interval_physical
#print axioms OneDrop.Dense.margin_physical
#print axioms OneDrop.Dense.Ground.torus_energy
#print axioms OneDrop.Dense.steep_margin
#print axioms OneDrop.Dense.steep_physical
#print axioms OneDrop.Dense.Ground.sectors
#print axioms OneDrop.Dense.Ground.records
#print axioms OneDrop.Dense.Physical.shift
#print axioms OneDrop.Dense.Physical.translated_density
