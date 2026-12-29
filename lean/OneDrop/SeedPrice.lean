-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.Shell
public import OneDrop.DenseSeed
public import OneDrop.TorusInput
public import OneDrop.CutPotential
public import OneDrop.DenseLaws
public import FromZero.ReferenceEstimate
public import ExactHubbard.EraseAll

@[expose] public section
noncomputable section
namespace OneDrop.SeedPrice

open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard HubbardCoexistence.Phys FixedU.BeforeCut
open OneDrop.Torus FromZero FromZero.Patch
open ExactHubbard.Coherent ExactHubbard.Restore FixedU.Marginal
open scoped Classical

set_option autoImplicit false

variable {d : Dim} {L h : ℕ} [NeZero L] {D₀ : Setup} {Z : Potential d L}
    {U μ ν δ ε t : ℝ} {f : Ensemble d L}

/-- All three finite-volume descriptions use the very same circuit and
the right derivative in the same scaled units. -/
theorem shell_identities (d : Dim) (U : ℝ) (hL : 4 ∣ L) :
    Shell.potential d U hL = Cut.potential d U hL ∧
    Shell.m₀ d U = Cut.m₀ d U ∧ Shell.m₀ d U = scaledSlope d U ∧
    Shell.m₀ d U = mZero d U :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Obtain the constants from the explicit circuit. The availability
needed for exchange comparison is witnessed by that same potential. -/
theorem shell_trial (d : Dim) :
    ∃ D₀ : Setup, ∀ᶠ U : ℝ in atTop, ∀ L : ℕ, ∀ [NeZero L], ∀ hL : 4 ∣ L,
      let Z := Shell.potential d U hL
      ∀ μ : ℝ, TrialData D₀ Z U μ (Dense.press Z U μ) := by
  obtain ⟨D₀, ha⟩ := Cut.applies_at d
  refine ⟨D₀, ?_⟩
  filter_upwards [ha, eventually_gt_atTop (0:ℝ),
    eventually_ge_atTop (4 * ExactHubbard.Leaf.pairConst d),
    eventually_ge_atTop (4 * localRate d D₀.C₀)] with U hU hu hp hs
  have hav : available d D₀ U := fun L _ hL => ⟨Shell.potential d U hL, (hU.2 L hL).1⟩
  intro L inst hL Z μ
  have hz : Applies D₀ U Z := (hU.2 L hL).1
  exact ⟨hz, exchange_close hu hav hp hs, Dense.press_floor hz μ⟩

private lemma even_side (hL : 4 ∣ L) : IsEvenTorusSize L :=
  ⟨Nat.le_of_dvd (NeZero.pos L) hL, even_iff_two_dvd.mpr ((by decide : 2 ∣ 4).trans hL)⟩

private lemma sector_charge (hh : h ≤ torusSites d L) (hf : ∀ i, f.v i ∈ sectorH d L h) :
    f.avg (chargeOp (d := d) Finset.univ) = (h:ℝ) := by
  rw [Dense.avg_charge_eq_signedCharge (n := torusSites d L - h) hf, signedCharge,
    Nat.cast_sub hh, sub_sub_cancel]

/-- The reference estimate and the doublon estimate only need an upper
bound for the energy of the chosen sector. -/
theorem sector_estimates (hz : Applies D₀ U Z) (hu : 160 ≤ U)
    (hm : μ ∈ Set.Icc (0:ℝ) (kappaConst d + 1)) (hs : μ ≤ polaronR d U ^ 2)
    (hh : h ≤ torusSites d L) (hf : ∀ i, f.v i ∈ sectorH d L h)
    (hq : (h:ℝ) ≤ 2 * rhoStarConst d * volume d U L)
    (hδ : δ ≤ 1) (he : box Z U μ f Finset.univ ≤ δ * volume d U L) :
    (∀ B, periodicMean d (fun t => box Z U μ (moved f t) B + chargeEdge U (moved f t) B) ≤
      δ * regionVol (d := d) U B + (Dense.denseWall d D₀ + 1) * boundaryVolume (d := d) U B) ∧
    (∑ x, doublePrice U f x) ≤ 4 * Dense.denseMoment d D₀ / U * volume d U L := by
  have hp : 0 < U := by linarith only [hu]
  have hv := volume_pos d L hp
  have hl : 3 ≤ L := (by decide : 3 ≤ 4).trans (even_side hz.2.1).1
  have herr := (div_le_one hp).mpr hz.1
  have hK : 0 ≤ 2 * highPrice d := mul_nonneg (by norm_num) (high_price_pos d).le
  have hprice : μ * f.avg (chargeOp Finset.univ) ≤ 2 * highPrice d * volume d U L := by
    rw [sector_charge hh hf, highPrice]
    have hr := Sec1.rhoStarConst_pos d
    apply (mul_le_mul_of_nonneg_left hq hm.1).trans
    convert mul_le_mul_of_nonneg_right hm.2
      (by positivity : 0 ≤ 2 * rhoStarConst d * volume d U L) using 1
    ring
  constructor
  · intro B
    have hB : 0 ≤ boundaryVolume (d := d) U B :=
      div_nonneg (Nat.cast_nonneg _) (pow_pos (HubbardSurface.polaronR_pos d hp) _).le
    exact (periodic_reference hz.2.2.1 hu hl D₀.hc herr ⟨hm.1, hs⟩ hK hprice hδ he B).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hB))
  · have ht := moment_total hz.2.2.1 hu hl D₀.hc herr ⟨hm.1, hs⟩
      (he.trans (mul_le_of_le_one_left hv.le hδ)) hprice
    rw [div_mul_eq_mul_div, le_div_iff₀ hp, Dense.denseMoment]
    linarith only [ht, Finset.sum_nonneg (s := Finset.univ)
      (fun x _ => abs_nonneg (localShare Z U μ f x))]

/-- Tighten the upper charge cutoff for the very sector furnished by
`dense_seed`. At fixed U the finite volume error can be made smaller
than both the requested accuracy and the cost of crossing the cutoff. -/
theorem tight_seed (d : Dim) (hν : ν ∈ Set.Ioc (0:ℝ) (1/16)) :
    ∀ᶠ U : ℝ in atTop, ∀ δ : ℝ, 0 < δ → ∀ᶠ L : ℕ in atTop,
      ∀ [NeZero L], IsEvenTorusSize L →
      ∃ h ≤ torusSites d L, (1-ν/4) * rhoStarConst d * volume d U L ≤ (h:ℝ) ∧
        (h:ℝ) ≤ (1+3*ν/4) * rhoStarConst d * volume d U L ∧
        |sectorValue d U L (torusSites d L - h)| ≤ δ * volume d U L := by
  obtain ⟨c, hc, hs⟩ := Dense.physical_steep d
    (show ν ∈ Set.Ioo (0:ℝ) 1 from ⟨hν.1, by linarith only [hν.2]⟩)
  have hr := Sec1.rhoStarConst_pos d
  have hn := hν.1
  filter_upwards [Patchwork.dense_seed d hν, hs, eventually_gt_atTop (0:ℝ)]
    with U hseed hsteep hu
  intro δ hδ
  let a := min δ (c * ν * rhoStarConst d / 8)
  have ha : 0 < a := by unfold a; positivity
  filter_upwards [hseed a ha, Clearing.sectorValue_uniform d hu ha] with L hL happrox
  intro inst hev
  obtain ⟨h, hh, hlo, _, he⟩ := hL hev
  have hv := volume_pos d L hu
  have hN : torusSites d L - h ≤ 2 * torusSites d L := by omega
  have hcost : Dense.cost d U L (torusSites d L - h) ≤ a := (div_le_iff₀ hv).mpr he
  have hlim := abs_le.mp (happrox hev _ hN)
  have hb := hsteep _ (Clearing.signed_density_mem hu hN)
  rw [sub_zero] at hb
  have hx := (mul_le_mul_of_nonneg_left (le_max_left _ _) hc.le).trans hb
  have hy : Dense.density d U L (torusSites d L - h) ≤ (1+3*ν/4) * rhoStarConst d := by
    apply le_of_mul_le_mul_left _ hc
    rw [Steep.edge] at hx
    linarith only [hx, hlim.1, hcost, show a ≤ c * ν * rhoStarConst d / 8 from min_le_right _ _]
  rw [Dense.density, signedCharge, Nat.cast_sub hh, sub_sub_cancel, div_le_iff₀ hv] at hy
  refine ⟨h, hh, hlo, hy, ?_⟩
  have hnonneg := (mul_nonneg hc.le (le_max_right _ _)).trans hb
  have hval : |Dense.cost d U L (torusSites d L - h)| ≤ a :=
    abs_le.mpr ⟨by linarith only [hlim.1, hnonneg], hcost⟩
  rw [Dense.cost, abs_div, abs_of_pos hv, div_le_iff₀ hv] at hval
  exact hval.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hv.le)

/-- Both the original record and its number-pinned refinement witness
the projected energy bound for the same vacancy count. -/
structure Projected (U ν ε : ℝ) (f : Ensemble d L) : Prop where
  large : 160 ≤ U
  even : IsEvenTorusSize L
  vacancy : vacancyDensity U f ∈
    Set.Icc ((1-ν/4) * rhoStarConst d) ((1+ν) * rhoStarConst d)
  double : polaronR d U ^ 2 * f.avg (D d L) ≤ ε * volume d U L
  waves : ∀ {r : ℕ} {v : Recorded d L r}, f.RecordedBy v →
    ∀ {g : TJConf (V d L) → ℝ}, IsLocalGauge (torusGraph d.toNat L) g →
      Dense.Waves U ε f v g
  pinned : ∀ {r : ℕ} {v : Recorded d L r}, f.RecordedBy v →
    ∀ {g : TJConf (V d L) → ℝ}, IsLocalGauge (torusGraph d.toNat L) g →
      Dense.Waves U ε f (numbered v) g

/-- The vacancy interval applies to either form of the record. -/
theorem Projected.interval (hP : Projected U ν ε f)
    {r : ℕ} {v : Recorded d L r} {g : TJConf (V d L) → ℝ} (hw : Dense.Waves U ε f v g) :
    occupation d Finset.univ (amplitudes g v.ψ) ∈
      Set.Icc ((1-ν/4) * rhoStarConst d * volume d U L)
        ((1+ν) * rhoStarConst d * volume d U L) := by
  have hv := volume_pos d L (by linarith only [hP.large] : 0 < U)
  rw [hw.occupation_eq]
  exact ⟨(le_div_iff₀ hv).mp hP.vacancy.1, (div_le_iff₀ hv).mp hP.vacancy.2⟩

theorem Projected.exists_waves (hP : Projected U ν ε f) :
    ∃ r : ℕ, ∃ v : Recorded d L r, f.RecordedBy v ∧
      ∃ g : TJConf (V d L) → ℝ, IsLocalGauge (torusGraph d.toNat L) g ∧
        Dense.Waves U ε f v g ∧ Dense.Waves U ε f (numbered v) g := by
  obtain ⟨r, v, hr⟩ := ExactHubbard.Leaf.recorded_exists f
  obtain ⟨g, hg⟩ := exists_localGauge (torusGraph d.toNat L) (torus_bipartite d.toNat L hP.even.2)
  exact ⟨r, v, hr, g, hg, hP.waves hr hg, hP.pinned hr hg⟩

private structure Bounds (d : Dim) (D₀ : Setup) (U t : ℝ) : Prop where
  large : 160 ≤ U
  radius : 1 ≤ polaronR d U
  slope : Shell.m₀ d U ∈ Set.Icc (0:ℝ) (kappaConst d + 1)
  small : Shell.m₀ d U ≤ polaronR d U ^ 2
  near : |Shell.m₀ d U - kappaConst d| ≤ t
  tail : D₀.C / U ≤ t
  local_bound : localRate d D₀.C₀ / polaronR d U ^ d.toNat ≤ t
  double : 4 * Dense.denseMoment d D₀ / U ≤ t

private theorem bounds (d : Dim) (D₀ : Setup) (ht : 0 < t) :
    ∀ᶠ U : ℝ in atTop, Bounds d D₀ U t := by
  have hr := radius_tends d
  have hr₂ := (tendsto_pow_atTop (n := 2) (by decide)).comp hr
  have hrd := (tendsto_pow_atTop (n := d.toNat) (by cases d <;> decide)).comp hr
  have hl : Tendsto (fun U : ℝ => localRate d D₀.C₀ / polaronR d U ^ d.toNat)
      atTop (𝓝 0) := tendsto_const_nhds.div_atTop hrd
  have hD : Tendsto (fun U : ℝ => 4 * Dense.denseMoment d D₀ / U) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hT : Tendsto (fun U : ℝ => D₀.C / U) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hm : Tendsto (Shell.m₀ d) atTop (𝓝 (kappaConst d)) := FromZero.Leaf.initial_limit d
  filter_upwards [eventually_ge_atTop (160:ℝ), radius_large d, FromZero.Leaf.initial_bounds d,
    hr₂.eventually_ge_atTop (kappaConst d + 1), Metric.tendsto_nhds.mp hm t ht,
    hT.eventually (ge_mem_nhds ht), hl.eventually (ge_mem_nhds ht),
    hD.eventually (ge_mem_nhds ht)] with U hu hR hμ hR₂ h₁ h₂ h₃ h₄
  rw [Real.dist_eq] at h₁
  exact ⟨hu, hR, hμ.1, hμ.1.2.trans hR₂, h₁.le, h₂, h₃, h₄⟩

set_option maxHeartbeats 1000000 in
private theorem project_sector (hν : ν ∈ Set.Ioc (0:ℝ) (1/16))
    (ht : 0 < t) (htρ : t ≤ ν * rhoStarConst d / 4)
    (htε : (10 + 272 * (d.toNat:ℝ)) * t ≤ min 1 ε) (hb : Bounds d D₀ U t)
    (hz : TrialData D₀ Z U (Shell.m₀ d U) (Dense.press Z U (Shell.m₀ d U)))
    (hh : h ≤ torusSites d L) (hf : ∀ i, f.v i ∈ sectorH d L h)
    (hlo : (1-ν/4) * rhoStarConst d * volume d U L ≤ (h:ℝ))
    (hhi : (h:ℝ) ≤ (1+3*ν/4) * rhoStarConst d * volume d U L)
    (he : box Z U (Shell.m₀ d U) f Finset.univ ≤ t * volume d U L)
    (hd : (∑ x, doublePrice U f x) ≤ 4 * Dense.denseMoment d D₀ / U * volume d U L) :
    Projected U ν ε f := by
  have hu : 0 < U := by linarith only [hb.large]
  have hv := volume_pos d L hu
  have hev := even_side hz.applies.2.1
  have hr := Sec1.rhoStarConst_pos d
  have ht' : t ≤ min 1 ε := (le_mul_of_one_le_left ht.le
    (by linarith only [Nat.cast_nonneg (α := ℝ) d.toNat] : 1 ≤ 10 + 272 * (d.toNat:ℝ))).trans htε
  have hd' := hd.trans (mul_le_mul_of_nonneg_right hb.double hv.le)
  have hscaled := hd'
  rw [double_total] at hscaled
  have hD : 0 ≤ f.avg (D d L) := by
    rw [D, avg_sum]
    exact Finset.sum_nonneg fun _ _ => Join.avg_double _ _
  have hDb := (le_mul_of_one_le_left hD (one_le_pow₀ hb.radius (n := 2))).trans hscaled
  have hD₁ := hDb.trans (mul_le_of_le_one_left hv.le (ht'.trans (min_le_left _ _)))
  have hq := sector_charge hh hf
  rw [chargeOp, avg_sub] at hq
  have hvac : f.avg (localVacancies Finset.univ) = (h:ℝ) + f.avg (D d L) :=
    sub_eq_iff_eq_add.mp hq
  have hupper : f.avg (localVacancies Finset.univ) ≤ (1+ν) * rhoStarConst d * volume d U L := by
    rw [hvac]
    linarith only [hhi, hDb, mul_le_mul_of_nonneg_right htρ hv.le]
  have ho : f.avg (localVacancies Finset.univ) ≤ 3 * volume d U L := by
    apply hupper.trans
    apply mul_le_mul_of_nonneg_right _ hv.le
    have h₁ : 1+ν ≤ 2 := by linarith only [hν.2]
    linarith only [mul_le_mul_of_nonneg_right h₁ hr.le, Sec1.rhoStar_lt_one d]
  have both {r : ℕ} {v : Recorded d L r} (hr : f.RecordedBy v)
      {g : TJConf (V d L) → ℝ} (hg : IsLocalGauge (torusGraph d.toNat L) g) :
      Dense.Waves U ε f v g ∧ Dense.Waves U ε f (numbered v) g := by
    have heq := Dense.wave_vacancy hr hg
    have hnum := numbered_vacancy hev.1 hu hr hg
    have hpos := div_nonneg (rate_nn d D₀)
      (pow_pos (HubbardSurface.polaronR_pos d hu) d.toNat).le
    have hs := mul_le_mul_of_nonneg_left (add_le_add ho hD₁) hpos
    have hocc : 0 ≤ f.avg (localVacancies Finset.univ) := hvac.symm ▸
      add_nonneg (Nat.cast_nonneg h) hD
    have hm := mul_le_mul (le_abs_self (Shell.m₀ d U - kappaConst d)) ho hocc (abs_nonneg _)
    have hp := projected_whole hz (by linarith only [hb.large]) hb.slope.1 hr hg
    have henergy : surfaceEnergy d (polaronR d U) (kappaConst d) Finset.univ
        (amplitudes g (numbered v).ψ) ≤ min 1 ε * volume d U L := by
      rw [torus_reprice hev.1 hu hr hg (Shell.m₀ d U)]
      linarith only [hp, he, hs, hm, mul_le_mul_of_nonneg_right hb.tail hv.le,
        mul_le_mul_of_nonneg_right hb.local_bound hv.le, mul_le_mul_of_nonneg_right hb.near hv.le,
        mul_le_mul_of_nonneg_left hd' (by positivity : 0 ≤ 272 * (d.toNat:ℝ)),
        mul_le_mul_of_nonneg_right htε hv.le]
    have hw {j : ℕ} {w : Recorded d L j}
        (hq : occupation d Finset.univ (amplitudes g w.ψ) = f.avg (localVacancies Finset.univ))
        (hew : surfaceEnergy d (polaronR d U) (kappaConst d) Finset.univ
          (amplitudes g w.ψ) ≤ min 1 ε * volume d U L) : Dense.Waves U ε f w g := by
      have hcap := hew.trans (mul_le_of_le_one_left hv.le (min_le_left _ _))
      exact ⟨hq, hew.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hv.le),
        hq.trans_le ho, hcap, Dense.load_bound hu hev hg w (hq.trans_le ho) hcap⟩
    exact ⟨hw heq ((Dense.wave_surface hev.1 hu hr hg _).trans_le henergy), hw hnum henergy⟩
  refine ⟨hb.large, hev, ⟨(le_div_iff₀ hv).mpr ?_, (div_le_iff₀ hv).mpr hupper⟩,
    hscaled.trans (mul_le_mul_of_nonneg_right (ht'.trans (min_le_right _ _)) hv.le),
    fun {_ _} hr {_} hg => (both hr hg).1, fun {_ _} hr {_} hg => (both hr hg).2⟩
  rw [hvac]
  exact hlo.trans (le_add_of_nonneg_right hD)

/-- The projection accuracy ε is chosen before U. After fixing U, the
accuracy δ of the unprojected energy can still be made arbitrarily small
by increasing just the torus side. The ensemble minimizes in its sector. -/
theorem dense_reference_waves (d : Dim) :
    ∃ D₀ : Setup, ∃ C : ℝ, 0 < C ∧
    ∀ ν ∈ Set.Ioc (0:ℝ) (1/16), ∀ ε : ℝ, 0 < ε →
    ∀ᶠ U : ℝ in atTop, ∀ δ ∈ Set.Ioc (0:ℝ) 1, ∀ᶠ L : ℕ in atTop,
    ∀ [NeZero L], ∀ hL : 4 ∣ L,
      let Z := Shell.potential d U hL
      let μ := Shell.m₀ d U
      let V := volume d U L
      TrialData D₀ Z U μ (Dense.press Z U μ) ∧
      ∃ h ≤ torusSites d L, ∃ f : Ensemble d L,
        (∀ i, f.v i ∈ sectorH d L h) ∧
        (1-ν/4) * rhoStarConst d * V ≤ (h:ℝ) ∧ (h:ℝ) ≤ 2 * rhoStarConst d * V ∧
        f.avg (Z.ham U) = groundEnergy (Z.ham U) (sectorH d L h) ∧
        |box Z U μ f Finset.univ| ≤ δ * V ∧
        Projected U (min ν ε) ε f ∧
        ∀ B, periodicMean d (fun t => box Z U μ (moved f t) B + chargeEdge U (moved f t) B) ≤
          δ * regionVol (d := d) U B + C * boundaryVolume (d := d) U B := by
  obtain ⟨D₀, trial⟩ := shell_trial d
  refine ⟨D₀, Dense.denseWall d D₀ + 1, add_pos_of_nonneg_of_pos
    (Dense.denseWall_nonneg d D₀) one_pos, ?_⟩
  intro ν hν ε hε
  let η := min ν ε
  have hην : η ≤ ν := min_le_left _ _
  have hη : η ∈ Set.Ioc (0:ℝ) (1/16) := ⟨lt_min hν.1 hε, hην.trans hν.2⟩
  have hr := Sec1.rhoStarConst_pos d
  let t := min (η * rhoStarConst d / 4) (min 1 ε / (10 + 272 * (d.toNat:ℝ)))
  have ht : 0 < t := by have := hη.1; unfold t; positivity
  have htρ : t ≤ η * rhoStarConst d / 4 := min_le_left _ _
  have htε : (10 + 272 * (d.toNat:ℝ)) * t ≤ min 1 ε := by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  filter_upwards [trial, tight_seed d hη, bounds d D₀ ht] with U htrial hseed hb
  have hu : 0 < U := by linarith only [hb.large]
  intro δ hδ
  filter_upwards [hseed (min δ t) (lt_min hδ.1 ht)] with L hL'
  intro inst hL Z μ V
  have hz : TrialData D₀ Z U μ (Dense.press Z U μ) := htrial L hL μ
  have hv := volume_pos d L hu
  obtain ⟨h, hh, hlo, hhi, hc⟩ := hL' (even_side hL)
  obtain ⟨Y, hy⟩ := hz.applies.2.2.2
  obtain ⟨f, hf, _, hmin, he⟩ := sectorValue_realized hu hy
    (by omega : torusSites d L - h ≤ 2 * torusSites d L)
  have hbox : |box Z U μ f Finset.univ| ≤ min δ t * V := by
    rw [Dense.box_identity hz.applies]
    change |Cut.torusEnergy Z U f| ≤ _
    rwa [he]
  have hδbox := hbox.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hv.le)
  have htbox := (abs_le.mp hbox).2.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hv.le)
  have hlower : (1-ν/4) * rhoStarConst d * V ≤ (h:ℝ) :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by linarith only [hην]) hr.le) hv.le).trans hlo
  have hupper : (h:ℝ) ≤ 2 * rhoStarConst d * V :=
    hhi.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by linarith only [hη.2]) hr.le) hv.le)
  obtain ⟨hmean, hd⟩ := sector_estimates hz.applies hb.large hb.slope hb.small hh hf hupper
    hδ.2 (abs_le.mp hδbox).2
  exact ⟨hz, h, hh, f, hf, hlower, hupper, hmin, hδbox,
    project_sector hη ht htρ htε hb hz hh hf hlo hhi htbox hd, hmean⟩

/-- Dense reference of Section 2.4 for the actual shell Hamiltonian.
The boundary constant and the circuit setup are fixed before ν. -/
theorem dense_reference (d : Dim) :
    ∃ D₀ : Setup, ∃ C : ℝ, 0 < C ∧
    ∀ ν ∈ Set.Ioc (0:ℝ) (1/16), ∀ᶠ U : ℝ in atTop,
    ∀ δ ∈ Set.Ioc (0:ℝ) 1, ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], ∀ hL : 4 ∣ L,
      let Z := Shell.potential d U hL
      let μ := Shell.m₀ d U
      let V := volume d U L
      TrialData D₀ Z U μ (Dense.press Z U μ) ∧
      ∃ h ≤ torusSites d L, ∃ f : Ensemble d L,
        (∀ i, f.v i ∈ sectorH d L h) ∧
        (1-ν/4) * rhoStarConst d * V ≤ (h:ℝ) ∧ (h:ℝ) ≤ 2 * rhoStarConst d * V ∧
        box Z U μ f Finset.univ ≤ δ * V ∧
        ∀ B, periodicMean d (fun t => box Z U μ (moved f t) B + chargeEdge U (moved f t) B) ≤
          δ * regionVol (d := d) U B + C * boundaryVolume (d := d) U B := by
  obtain ⟨D₀, C, hC, hs⟩ := dense_reference_waves d
  refine ⟨D₀, C, hC, ?_⟩
  intro ν hν
  filter_upwards [hs ν hν ν hν.1] with U hU
  intro δ hδ
  filter_upwards [hU δ hδ] with L hL'
  intro inst hL Z μ V
  obtain ⟨hz, h, hh, f, hf, hlo, hhi, _, he, _, hmean⟩ := hL' hL
  exact ⟨hz, h, hh, f, hf, hlo, hhi, (abs_le.mp he).2, hmean⟩

end OneDrop.SeedPrice

#print axioms OneDrop.SeedPrice.shell_identities
#print axioms OneDrop.SeedPrice.shell_trial
#print axioms OneDrop.SeedPrice.sector_estimates
#print axioms OneDrop.SeedPrice.tight_seed
#print axioms OneDrop.SeedPrice.Projected.interval
#print axioms OneDrop.SeedPrice.Projected.exists_waves
#print axioms OneDrop.SeedPrice.dense_reference_waves
#print axioms OneDrop.SeedPrice.dense_reference
