-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.Torus
public import FromZero.PlaneWindows
public import ExactHubbard.PlanarLengths
public import WeakExchange.AbsorbBudget
import Mathlib

@[expose] public section
noncomputable section

namespace OneDrop.DenseCell2

open Filter Topology MeasureTheory HubbardCoexistence HubbardCoexistence.Phys
open HubbardFerro HubbardSurface WeakExchange WeakExchange.CellSurface FixedU
open ExactHubbard.Coherent ExactHubbard.Coherent.PlanarCost
open SquareTJ SquareTJ.Statements2D SquareTJ.NoReadLaw2D SquareTJ.PlanarZ
open scoped Classical

set_option autoImplicit false
set_option maxHeartbeats 2200000

variable {L n p l q : ℕ} [NeZero L] [NeZero p] {R w τ η u : ℝ}
    {K : Cells .d2 L R w} {W : Window} {f : Family (Fin n) L}

/-- Keep all auxiliary amplitudes coherent within the label measurement.
Linearity of the scaled form in the weighted kernel gives an exact sum. -/
theorem form_split (p l : ℕ) [NeZero p] (W : Window) (R : ℝ)
    (f : Family (Fin n) L) (χ : Sites .d2 L → ℝ) (hχ : ∀ x, χ x ∈ Set.Icc (0:ℝ) 1) :
    Planar.labelMean p l (fun i x => f x i) (fun _ _ Γ =>
      (Absorb.scalePair Γ χ hχ).qbar W R Finset.univ) =
    ∑ i, partSingleMean2DC p l (fun x => f x i) (fun P ω =>
      (Absorb.scalePair (partRawPair P (fun x => f x i) ω) χ hχ).qbar W R Finset.univ) := by
  unfold Planar.labelMean partSingleMean2DC
  rw [← Law.mean_sum]
  refine congrArg (uniformLaw (PartDraw .d2 L p l)).mean (funext fun P => ?_)
  erw [← integral_finsetSum _ (fun i _ =>
    (integrable_part_scalePair_rawPair_all P (fun x => f x i) χ hχ W R 0 Finset.univ).2.2.1)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  exact ((raw_weighted P f ω).scale χ hχ).qbar W R Finset.univ

/-- The positive part in O is taken after summing the register. -/
theorem excess_le_family (p l q : ℕ) [NeZero p] (W : Window) (R : ℝ)
    (f : Family (Fin n) L) (Q : Sites .d2 L) :
    Planar.excess p l q W R (fun i x => f x i) Q ≤ familyExcess p l q W R f Q := by
  unfold Planar.excess
  rw [form_split, ← Finset.sum_sub_distrib]
  exact max_le (familyExcess_nonneg ..) (Finset.sum_le_sum fun i _ => le_max_right _ _)

/-- Translate each wave exactly as in the statement of CellBounds. -/
def shifted (f : Family (Fin n) L) (t : Sites .d2 L) : Family (Fin n) L :=
  fun x => WithLp.toLp 2 fun i => translateWaveC t (fun y => f y i) x

lemma moves_shifted (f : Family (Fin n) L) (t : Sites .d2 L) :
    Moves t f (shifted f t) := by
  intro i
  refine ⟨1, one_mul _, ?_⟩
  funext x
  simp only [Complex.ofReal_one, one_mul]
  rfl

lemma zero_corner (L q : ℕ) [NeZero L] : 0 ∈ corners .d2 L q := by
  simp [corners]

theorem reference_excess (hr : 0 < R) (hq : 0 < q) (hd : q ∣ L)
    (hp : CellParams L p l) (hl : 2*l ≤ L)
    (ht : ∀ t, (∑ Q ∈ corners .d2 L q, familyExcess p l q W R (shifted f t) Q) ≤
      u * WeakExchange.vol .d2 R (Finset.univ : Region .d2 L)) :
    Planar.refExcess p l q W R (fun i x => f x i) ≤ u := by
  refine le_trans ?_ (mean_discrepancy hr hq hd hp hl (moves_shifted f) ht (zero_corner L q))
  exact Law.mean_le _ fun t _ => div_le_div_of_nonneg_right
    (excess_le_family p l q W R (shifted f t) 0) (sq_nonneg _)

/-- An arbitrary union of aligned cubes has the same bound per unit volume.
Counting exactly the cubes used also covers coincidences on small tori. -/
theorem mean_union (hr : 0 < R) (hq : 0 < q) (hd : q ∣ L)
    (hp : CellParams L p l) (hl : 2*l ≤ L) (hk : K.k ∣ q) (ho : K.offset = 0)
    (j : Bool) (ht : ∀ t, measureOn p l K τ η j (shifted f t) Finset.univ ≤
      u * WeakExchange.vol .d2 R (Finset.univ : Region .d2 L))
    {X : Region .d2 L} (hs : X ⊆ corners .d2 L q) :
    (Outside.unifSiteLaw .d2 L).mean (fun t =>
      measureOn p l K τ η j (shifted f t) (X.biUnion (cube q))) ≤
        WeakExchange.vol .d2 R (X.biUnion (cube q)) * u := by
  let F := fun t z => measureOn p l K τ η j (shifted f t) (cube q z)
  have h1 (t z) (hz : z ∈ corners .d2 L q) : F (t+z) 0 = F t z := by
    have h := Moves.shift_corner hp hl hd K hk ho τ η
      ((moves_shifted f t).difference (moves_shifted f (t+z))) hz
    cases j
    · exact h.2
    · exact h.1
  have h2 (t) : (∑ z ∈ corners .d2 L q, F t z) ≤ u * WeakExchange.vol .d2 R (Finset.univ : Region .d2 L) := by
    have h := measured_tile K hk ho hd (Finset.Subset.refl _) p l τ η j (shifted f t)
    rw [GluePrice.corners_biUnion_cube hq] at h
    exact h.trans_le (ht t)
  have hdis : (X : Set (Sites .d2 L)).PairwiseDisjoint (cube q) :=
    fun _ ha _ hb hne => ShiftBounds.disjoint_cube_of_corners hd (hs ha) (hs hb) hne
  simp_rw [← measured_tile K hk ho hd hs p l τ η j]
  rw [Law.mean_sum, ShiftBounds.vol_biUnion R X (cube q) hdis, Finset.sum_mul]
  refine Finset.sum_le_sum fun z hz => ?_
  have hzv : WeakExchange.vol .d2 R (cube q z) = ((q:ℝ)/R)^2 := by
    rw [WeakExchange.vol, Whitney.cube_card (Nat.le_of_dvd (NeZero.pos L) hd), Nat.cast_pow, div_pow]
    rfl
  rw [hzv]
  exact price_per_corner hr hq hd F h1 h2 (hs hz)

/-- The small-cell observable with precisely the Q⁺ denominator of O. -/
def obs (p l q : ℕ) [NeZero p] (K : Cells .d2 L R w) (τ η : ℝ)
    (f : Family (Fin n) L) (j : Bool) :=
  let Y := enlarged .d2 L q 0
  (Outside.unifSiteLaw .d2 L).mean fun t =>
    measureOn p l K τ (η/2) j (shifted f t) Y / WeakExchange.vol .d2 R Y

theorem reference_enlarged (hr : 0 < R) (hq : 0 < q) (hd : q ∣ L)
    (hp : CellParams L p l) (hl : 2*l ≤ L) (hk : K.k ∣ q) (ho : K.offset = 0)
    (hu : 0 ≤ u) (j : Bool) (ht : ∀ t, measureOn p l K τ (η/2) j (shifted f t) Finset.univ ≤
      u * WeakExchange.vol .d2 R (Finset.univ : Region .d2 L)) :
    obs p l q K τ η f j ≤ u := by
  let Y := enlarged .d2 L q 0
  have h : (Outside.unifSiteLaw .d2 L).mean (fun t =>
      measureOn p l K τ (η/2) j (shifted f t) Y) ≤ WeakExchange.vol .d2 R Y * u :=
    mean_union hr hq hd hp hl hk ho j ht (Finset.filter_subset _ _)
  have hv : 0 ≤ WeakExchange.vol .d2 R Y := by unfold WeakExchange.vol; positivity
  change (Outside.unifSiteLaw .d2 L).mean (fun t =>
    measureOn p l K τ (η/2) j (shifted f t) Y / WeakExchange.vol .d2 R Y) ≤ u
  simp only [show ∀ z : ℝ, z / WeakExchange.vol .d2 R Y = (WeakExchange.vol .d2 R Y)⁻¹ * z from
    fun z => div_eq_inv_mul .., Law.mean_scale]
  refine (mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hv)).trans ?_
  rw [← mul_assoc]
  exact mul_le_of_le_one_left hu inv_mul_le_one

lemma shift_unit (f : Family (Fin n) L) (t : Sites .d2 L) :
    nsq (shifted f t) = nsq f := by
  rw [← family_nsq, ← family_nsq f]
  exact Finset.sum_congr rfl fun i _ => nsq_translateWaveC t (fun x => f x i)

lemma shift_count (f : Family (Fin n) L) (t : Sites .d2 L) :
    occupation .d2 Finset.univ (shifted f t) = occupation .d2 Finset.univ f := by
  rw [← occupation_register, ← occupation_register _ f]
  refine Finset.sum_congr rfl fun i _ => ?_
  let φ := fun x => f x i
  change occupation .d2 Finset.univ (translateWaveC t φ) = occupation .d2 Finset.univ φ
  rw [← Absorb.ZCase.sum_siteOccupation_eq, ← Absorb.ZCase.sum_siteOccupation_eq]
  exact (Finset.sum_congr rfl fun x _ => siteOccupation_translateWaveC t x φ).trans
    (Equiv.sum_comp (Equiv.addRight t) (fun x : Sites .d2 L => Absorb.ZCase.siteOccupation x φ))

lemma shift_energy (hL : 4 ≤ L) (R m : ℝ) (f : Family (Fin n) L) (t : Sites .d2 L) :
    surfaceEnergy .d2 R m Finset.univ (shifted f t) = surfaceEnergy .d2 R m Finset.univ f := by
  rw [← surface_register, ← surface_register _ f]
  exact Finset.sum_congr rfl fun i _ =>
    surfaceEnergy_univ_translateWaveC hL R m t (fun x => f x i)

variable {D : WeakExchange.Grid .d2 L q} {μ C₂ b cT cp c₀ ξ e B v ν : ℝ}
    {T : WeakExchange.Pair .d2 L → Sites .d2 L → ℝ}

/-- Whole-torus inputs at the physical slope. -/
structure Energy (R B e : ℝ) (f : Family (Fin n) L) : Prop where
  unit : nsq f = 1
  load : R^2 * kinetic .d2 Finset.univ f + 2 * occupation .d2 Finset.univ f ≤
    B * WeakExchange.vol .d2 R (Finset.univ : Region .d2 L)
  cost : surfaceEnergy .d2 R (kappaConst .d2) Finset.univ f ≤
    e * WeakExchange.vol .d2 R (Finset.univ : Region .d2 L)

/-- Apply the two-dimensional reference estimate to every literal translation.
No restriction on the charge of individual register components is used. -/
theorem measurements
    (H : RefSetup D W K (kappaConst .d2) μ τ (η/2) cT c₀ (e/2) e e ξ B v)
    (M : RefMesh L p l q W R μ τ w (η/2) cT c₀ (e/2) e e)
    (hcb : Absorb.CubeBudget D W (fun _ : Unit => K) μ (η/2) C₂ b cT cp c₀ ξ T)
    (hv : 0 ≤ v) (hf : Energy R B e f) :
    obs p l q K τ η f false ≤ v ∧
    Planar.refExcess p l q W R (fun i x => f x i) ≤ v ∧
    ∀ ν : ℝ, 0 ≤ ν → η ≤ ν*rhoStarConst .d2 → v ≤ ν*rhoStarConst .d2 →
      (1-ν)*rhoStarConst .d2 * WeakExchange.vol .d2 R (Finset.univ : Region .d2 L) ≤
        occupation .d2 Finset.univ f →
      obs p l q K τ η f true ≤ 3*ν := by
  let J := (Finset.univ : Region .d2 L)
  let V := WeakExchange.vol .d2 R J
  have hr := zero_lt_one.trans_le H.radius
  have hl := M.fine.trans (Nat.le_of_dvd (NeZero.pos L) D.divides)
  have hunit (t) : nsq (shifted f t) = 1 := (shift_unit f t).trans hf.unit
  have hload (t) : R^2 * kinetic .d2 J (shifted f t) + 2*occupation .d2 J (shifted f t) ≤ B*V := by
    rw [(moves_shifted f t).kinetic, shift_count]
    exact hf.load
  have he (t) : surfaceEnergy .d2 R (kappaConst .d2) J (shifted f t) ≤ e*V :=
    (shift_energy H.even.1 _ _ f t).trans_le hf.cost
  have hc (t) := reference_charges H M hcb (hunit t) (hload t) (he t)
  refine ⟨reference_enlarged hr D.positive D.divides M.cells hl H.grid H.offset hv false
    (fun t => (hc t).1), reference_excess hr D.positive D.divides M.cells hl (fun t => (hc t).2), ?_⟩
  intro ν hν hη hv' hn
  refine reference_enlarged hr D.positive D.divides M.cells hl H.grid H.offset
    (by positivity) true (fun t => ?_)
  have h := empty_bound hr H.width H.thresh.le K τ p l (hunit t)
  dsimp only at h
  rw [shift_count] at h
  have hV : 0 ≤ V := by unfold V WeakExchange.vol; positivity
  apply le_of_mul_le_mul_left _ (Sec1.rhoStarConst_pos .d2)
  linarith only [h,hn,(hc t).1,mul_le_mul_of_nonneg_right hη hV,mul_le_mul_of_nonneg_right hv' hV]

#print axioms measurements

open HubbardDoping.Body HubbardDoping.Spin

/-- The K estimate at 0.466 suffices for the larger coefficient in O. -/
lemma qbar_mono {A W : Window} (hn : A.n = W.n) (hs : A.s = W.s)
    (hδ : A.δ = W.δ) (hα : A.α ≤ W.α) (r : WeakExchange.Pair .d2 L) (R : ℝ) :
    r.qbar A R Finset.univ ≤ r.qbar W R Finset.univ := by
  have hb (x y v) : r.bondForm A x y v ≤ r.bondForm W x y v := by
    rw [WeakExchange.Pair.bondForm, WeakExchange.Pair.bondForm, hδ]
    split
    · exact le_rfl
    exact WeakExchange.Period.raise_alpha r x y v hα
  rw [WeakExchange.Pair.qbar, WeakExchange.Pair.qbar, hn, hs]
  refine Finset.sum_le_sum fun a _ => HubbardTexture.scaleAvg_mono W.n W.s fun t _ _ => ?_
  simp only [WeakExchange.Pair.shifted, Finset.mem_univ, ite_true]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ =>
    Finset.sum_le_sum fun i _ => hb _ _ _) (sq_nonneg _)

theorem refExcess_mono {A W : Window} (hn : A.n = W.n) (hs : A.s = W.s)
    (hδ : A.δ = W.δ) (hα : A.α ≤ W.α) (p l q : ℕ) [NeZero p] (R : ℝ)
    (f : Family (Fin n) L) :
    Planar.refExcess p l q W R (fun i x => f x i) ≤
      Planar.refExcess p l q A R (fun i x => f x i) := by
  have h (y : Family (Fin n) L) : Planar.excess p l q W R (fun i x => y x i) 0 ≤
      Planar.excess p l q A R (fun i x => y x i) 0 := by
    unfold Planar.excess
    rw [form_split, form_split]
    refine max_le_max le_rfl (sub_le_sub_left (Finset.sum_le_sum fun i _ => ?_) _)
    unfold partSingleMean2DC
    refine Law.mean_le _ fun P _ => ?_
    have hi (Z : Window) := (integrable_part_scalePair_rawPair_all P
      (fun x => y x i) (chiHatQ q 0) (chiHatQ_mem_Icc q 0) Z R 0 Finset.univ).2.2.1
    exact integral_mono (hi A) (hi W) fun ω =>
      mul_le_mul_of_nonneg_left (qbar_mono hn hs hδ hα _ R) (partSpinLabelWeight_nonneg ..)
  exact Law.mean_le _ fun t _ => div_le_div_of_nonneg_right (h (shifted f t)) (sq_nonneg _)

lemma coefficient : alphaMin2D ≤ (0.466 + HubbardRegion.alpha .d2) / 2 := by
  have h : (0.466:ℝ) ≤ HubbardRegion.alpha .d2 := by
    rw [HubbardRegion.alpha_two, le_div_iff₀ (by linarith [Real.pi_gt_three])]
    linarith [Real.pi_lt_d4]
  unfold alphaMin2D
  linarith only [h]

open ExactHubbard ExactHubbard.Join ExactHubbard.Restore
variable {U : ℝ} {φ : Recorded .d2 L n} {Φ : Ensemble .d2 L}
    {g : TJConf (V .d2 L) → ℝ}

/-- The unnumbered recorded state in O has the same energy and charge
as the register obtained by pinching in the number of vacancies. -/
lemma read_record (hL : 4 ≤ L) (hu : 0 < U) (hφ : Φ.RecordedBy φ)
    (hg : IsLocalGauge (torusGraph 2 L) g) (m : ℝ) :
    occupation .d2 Finset.univ (projectedFamily φ g) = Φ.avg (localVacancies Finset.univ) ∧
    surfaceEnergy .d2 (polaronR .d2 U) m Finset.univ (projectedFamily φ g) =
      projectedEnergy φ U (exchangeDensity Dim.d2.toNat) m Finset.univ := by
  have hc : (projectedEnsemble φ).avg (localVacancies Finset.univ) =
      Φ.avg (localVacancies Finset.univ) := by
    simp only [localVacancies, avg_sum, vacancy_eq hφ]
  refine ⟨(count_measured (d := .d2) hg φ).trans hc, ?_⟩
  rw [recorded_surface hL hu (d := .d2) hg, hc, ← torus_read hL hu hφ hg m]
  change _ = surfaceEnergy .d2 _ _ _ (projectedFamily (numbered φ) g)
  exact (records_surface (d := .d2) hg hL hu (numbered_records hφ g) hφ _ m).symm

/-- Absorb the occupation term using the one-cube estimate on the entire
torus. Thus no upper density assumption is needed on the projected state. -/
theorem load_from_cost :
    ∃ B R₀ : ℝ, 0 < B ∧ 1 ≤ R₀ ∧
    ∀ {L n : ℕ} [NeZero L], IsEvenTorusSize L →
    ∀ {R e : ℝ}, R₀ ≤ R → 1 ≤ (L:ℝ)/R → e ≤ 1 →
    ∀ {φ : Recorded .d2 L n} {g : TJConf (V .d2 L) → ℝ},
      IsLocalGauge (torusGraph 2 L) g →
      surfaceEnergy .d2 R (kappaConst .d2) Finset.univ (projectedFamily φ g) ≤
        e * WeakExchange.vol .d2 R (Finset.univ : Region .d2 L) →
      Energy R B e (projectedFamily φ g) := by
  let a := kappaConst .d2 + 2
  have ha : 0 < a := by unfold a; have := Sec1.kappaConst_pos .d2; positivity
  obtain ⟨C,R₀,hC,hR₀,ho⟩ := complex_cube_occupation .d2 (show 0 < 1/(2*a) by positivity)
  refine ⟨2 * (1 + Dim.d2.toReal + a*C),R₀,?_,hR₀,?_⟩
  · have := Sec1.dim_toReal_pos .d2
    positivity
  intro L n inst ht R e hR hLR he φ g hg hcost
  let F := projectedFamily φ g
  let J := (Finset.univ : Region .d2 L)
  let V := WeakExchange.vol .d2 R J
  have hunit : nsq F = 1 := projected_unit (d := .d2) hg.sq_one φ
  refine ⟨hunit,?_,hcost⟩
  have hr := zero_lt_one.trans_le (hR₀.trans hR)
  have hV : 0 ≤ V := by unfold V WeakExchange.vol; positivity
  have hv : V = ((L:ℝ)/R)^Dim.d2.toNat := by
    rw [show V = _ from GlueAverage.vol_univ .d2 L R, torusSites, Nat.cast_pow, div_pow]
  have hcube : cube L (0 : Sites .d2 L) = J := by
    ext x
    simp [cube,J,ZMod.val_lt]
  have hocc := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    ho ((by decide : 3 ≤ 4).trans ht.1) (le_refl L) hR hLR 0 (fun x => F x i)
  rw [hcube, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
    occupation_register, kinetic_register, family_nsq, hunit, mul_one, ← hv] at hocc
  have ha' := mul_le_mul_of_nonneg_left hocc ha.le
  rw [mul_add, ← mul_assoc a (1 / _), show a*(1/(2*a)) = 1/2 by field_simp] at ha'
  have hs : singlets .d2 J F / R^Dim.d2.toNat ≤ Dim.d2.toReal * V := by
    unfold V J
    rw [GlueAverage.vol_univ, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (FromZero.Patch.high_singlets (d := .d2) ht hg φ) (by positivity)
  have hd := Sec1.dim_toReal_pos .d2
  have hx := Sec1.exchangeDensity_pos .d2
  have hp : 0 ≤ exchangeDensity Dim.d2.toNat / Dim.d2.toReal *
      ((bonds .d2 L J).card / (2:ℝ)) / R^Dim.d2.toNat := by positivity
  change surfaceEnergy .d2 R (kappaConst .d2) J F ≤ e * V at hcost
  rw [surfaceEnergy,hunit,mul_one,sub_div] at hcost
  change R^2*kinetic .d2 J F + 2*occupation .d2 J F ≤ 2 * (1 + Dim.d2.toReal + a*C) * V
  unfold a at ha' ⊢
  linarith only [ha',hs,hp,hcost,mul_le_mul_of_nonneg_right he hV,
    Crude.occupation_nonneg .d2 J F]

#print axioms refExcess_mono
#print axioms read_record
#print axioms load_from_cost

open SquareTJ.ReductionStep1_2D

/-- Remove the nested eventual quantifier in the rate estimate. Only
8/L depends on L, so it suffices to put 16/e in the radius threshold. -/
lemma uniform_rates {F : ℝ} (he : 0 < e) (ht : 0 < τ) (hτ : step1ExConst2D*τ ≤ (e/2)/4) :
    ∀ᶠ R : ℝ in atTop, ∀ (l q : ℕ) (W : Window), Fits R l → R ≤ (q:ℝ) →
      R ^ (1-(1:ℝ)/10/2) ≤ (W.s:ℝ) → (W.s:ℝ) ≤ R →
      ∀ μ : ℝ, |R^2*μ| ≤ kappaConst .d2+1 →
      ∀ L : ℕ, q ≤ L → RateConditions L q l W R μ τ (e/2) e F := by
  filter_upwards [rates_eventually (F := F) he ht (by linarith only [hτ,he]),
    rates_eventually (F := F) (half_pos he) ht hτ, eventually_ge_atTop (16/e)]
    with R h₁ h₂ hr
  intro l q W hfit hq hs hs' μ hμ L hL
  obtain ⟨M,hm,hm'⟩ := ((h₁ l q W hfit hq hs hs' μ hμ).and
    (h₂ l q W hfit hq hs hs' μ hμ)).exists
  refine ⟨hm.1,hm.2.1,?_⟩
  have hl : 16/e ≤ (L:ℝ) := hr.trans (hq.trans (Nat.cast_le.mpr hL))
  have hl' : 0 < (L:ℝ) := lt_of_lt_of_le (by positivity) hl
  have hw : 8/(L:ℝ) ≤ e/2 := (div_le_iff₀ hl').mpr (by
    linarith only [(div_le_iff₀' he).mp hl])
  have hw' : 0 ≤ 8/(M:ℝ) := by positivity
  have h := hm'.2.2
  unfold volRate at h ⊢
  linarith only [h,hw,hw']

#print axioms uniform_rates

variable {ω S : ℝ} {n₀ : ℕ}

/-- Both clauses of the planar branch for a given first shift s.
Only the discrepancy clause uses the window. -/
def AtShift (L r q n₀ s : ℕ) [NeZero L] (R ν w η ω τ : ℝ)
    (φ : Recorded .d2 L r) : Prop :=
  let l := smallCellSide2D R
  let l₁ := largeCellSide2D R (1/100) w
  ∀ K : Cells .d2 L R w, OneDrop.dyadic K.k → K.k ∣ q → K.offset = 0 →
  ∀ p : ℕ, ∀ [NeZero p], CellParams L p l → 2*l ≤ L →
  ∀ g : TJConf (V .d2 L) → ℝ, IsLocalGauge (torusGraph 2 L) g →
    let f := projectedFamily φ g
    obs p l q K τ η f true ≤ 3*ν ∧ obs p l q K τ η f false ≤ ω/2 ∧
      ∀ p₁ : ℕ, ∀ [NeZero p₁], CellParams L p₁ l₁ → 2*l₁ ≤ L →
      ∀ W : Window, W.n = n₀ → W.s = s →
        W.α = (0.466 + HubbardRegion.alpha .d2)/2 → W.δ = 1/16 →
        Eq31Pointwise (1/10) R n₀ W.s L →
          obs p l q K τ η f false + Planar.refExcess p₁ l₁ q W R (φ.waves g) ≤ ω

/-- Produce the two measurements for every register size, gauge, and
partition from the finite reference mesh and a one-body cube budget. -/
theorem atShift_of_mesh {A : Window} (hν : 0 < ν) (hη : η ≤ ν*rhoStarConst .d2)
    (hv : 0 < v) (hvν : v ≤ ν*rhoStarConst .d2) (hvω : v ≤ ω/2)
    (hα : A.α = alphaMin2D) (hδ : A.δ = 1/16)
    (hr : R = polaronR .d2 U) (hu : 0 < U) (hL : IsEvenTorusSize L)
    (hφ : Φ.RecordedBy φ)
    (hn : (1-ν)*rhoStarConst .d2*ExactHubbard.volume .d2 U L ≤ Φ.avg (localVacancies Finset.univ))
    (he : projectedEnergy φ U (exchangeDensity 2) (kappaConst .d2) Finset.univ ≤
      e * ExactHubbard.volume .d2 U L)
    (hload : ∀ {g : TJConf (V .d2 L) → ℝ}, IsLocalGauge (torusGraph 2 L) g →
      surfaceEnergy .d2 R (kappaConst .d2) Finset.univ (projectedFamily φ g) ≤
        e * WeakExchange.vol .d2 R (Finset.univ : Region .d2 L) →
      Energy R B e (projectedFamily φ g))
    (hsetup : ∀ K : Cells .d2 L R w, OneDrop.dyadic K.k → K.k ∣ q → K.offset = 0 →
      RefSetup D A K (kappaConst .d2) μ τ (η/2) cT c₀ (e/2) e e e B v ∧
      ∃ T, Absorb.CubeBudget D A (fun _ : Unit => K) μ (η/2) C₂ b cT cp c₀ e T)
    (hmesh : ∀ {p l : ℕ} [NeZero p], CellParams L p l →
      l = smallCellSide2D R ∨ l = largeCellSide2D R (1/100) w →
      RefMesh L p l q A R μ τ w (η/2) cT c₀ (e/2) e e) :
    AtShift L n q A.n A.s R ν w η ω τ φ := by
  unfold AtShift
  intro l l₁ K hk hd ho p ip hp _ g hg f
  have hV : WeakExchange.vol .d2 R (Finset.univ : Region .d2 L) = ExactHubbard.volume .d2 U L := by
    rw [GlueAverage.vol_univ,hr]; rfl
  obtain ⟨hc,hs⟩ := read_record hL.1 hu hφ hg (kappaConst .d2)
  have hf : Energy R B e f := hload hg (by rw [hV,hr,hs]; exact he)
  obtain ⟨H,T,hT⟩ := hsetup K hk hd ho
  obtain ⟨hb,_,hem⟩ := measurements H (hmesh hp (.inl rfl)) hT hv.le hf
  refine ⟨hem ν hν.le hη hvν (by unfold f; rw [hV,hc]; exact hn),hb.trans hvω,?_⟩
  intro p₁ ip₁ hp₁ _ W hn' hs' hα' hδ' _
  have hx := (measurements H (hmesh hp₁ (.inr rfl)) hT hv.le hf).2.1
  have hW : A.α ≤ W.α := by rw [hα,hα']; exact coefficient
  have h := (refExcess_mono hn'.symm hs'.symm (hδ.trans hδ'.symm) hW p₁ l₁ q R f).trans hx
  exact (add_le_add (hb.trans hvω) (h.trans hvω)).trans_eq (add_halves ω)

#print axioms atShift_of_mesh

def Readout (L q n₀ s : ℕ) [NeZero L] (R ν w η ω τ e : ℝ) : Prop :=
  ∀ U : ℝ, 0 < U → R = polaronR .d2 U →
  ∀ (Φ : ExactHubbard.Ensemble .d2 L) (r : ℕ) (φ : Recorded .d2 L r), Φ.RecordedBy φ →
    (1-ν)*rhoStarConst .d2*ExactHubbard.volume .d2 U L ≤ Φ.avg (localVacancies Finset.univ) →
    projectedEnergy φ U (exchangeDensity 2) (kappaConst .d2) Finset.univ ≤
      e * ExactHubbard.volume .d2 U L →
    AtShift L r q n₀ s R ν w η ω τ φ

/-- The one-body input contains no measured state or partition draw. -/
def Budget (L q : ℕ) [NeZero L] (R w η C₂ b cT cp c₀ e μ : ℝ) (A : Window) : Prop :=
  ∀ D : WeakExchange.Grid .d2 L q,
  ∀ K : Cells .d2 L R w, OneDrop.dyadic K.k → K.k ∣ q → K.offset = 0 →
    ∃ T, Absorb.CubeBudget D A (fun _ : Unit => K) μ (η/2) C₂ b cT cp c₀ e T

/-- All size quantifiers precede the choice of the torus. The scale and
charge conditions below are exactly the inputs used by reference_charges. -/
def Reduction (ν w η ω C₂ b cT cp c₀ e S₀ : ℝ) (N : ℕ) (τMax : ℝ) : Prop :=
  ∀ S ≥ S₀, ∀ n₀ ≥ N, ∀ τ : ℝ, 0 < τ → τ ≤ τMax →
  ∃ R₀ l₀ : ℝ, 1 ≤ R₀ ∧ 16*S ≤ l₀ ∧
  ∀ R ≥ R₀, ∀ (L : ℕ) [NeZero L], OneDrop.admissibleSide L → l₀ ≤ (L:ℝ)/R →
  ∀ q : ℕ, 2 ≤ q → OneDrop.dyadic q → q ∣ L → (q:ℝ)/R ∈ Set.Icc S (2*S) →
  ∀ A : Window, A.n = n₀ → A.α = alphaMin2D → A.δ = 1/16 →
    Eq31Pointwise (1/10) R n₀ A.s L → A.stop ≤ q →
  ∀ μ : ℝ, |kappaConst .d2 - R^2*μ| ≤ e →
    Budget L q R w η C₂ b cT cp c₀ e μ A → Readout L q n₀ A.s R ν w η ω τ e

private lemma even_side (hL : OneDrop.admissibleSide L) : IsEvenTorusSize L := by
  rcases hL with ⟨hl, k, rfl⟩
  refine ⟨hl, even_iff_two_dvd.mpr ?_⟩
  cases k with
  | zero => norm_num at hl
  | succ k => rw [pow_succ]; exact dvd_mul_left _ _

set_option maxHeartbeats 4500000 in
theorem reduction (hν : 0 < ν) (hw : 8 ≤ w) (hη : 0 < η) (hην : η ≤ ν*rhoStarConst .d2)
    (hω : 0 < ω) (C₂ b cp : ℝ) (hT : 0 < cT) (hc : 0 < c₀) :
    ∃ (e S₀ : ℝ) (N : ℕ) (τMax : ℝ), e ∈ Set.Ioc (0:ℝ) 1 ∧ 1000*w ≤ S₀ ∧
      1 ≤ N ∧ 0 < τMax ∧ Reduction ν w η ω C₂ b cT cp c₀ e S₀ N τMax := by
  obtain ⟨B,Rb,hB,hRb,hload⟩ := load_from_cost
  let v := min (ν*rhoStarConst .d2) (ω/2)
  have hρ := Sec1.rhoStarConst_pos .d2
  have hv : 0 < v := by unfold v; positivity
  obtain ⟨e,he,hbad,hgain⟩ := ref_small hv (half_pos hB) hT hc
  rw [show 2*(B/2) = B by ring] at hbad hgain
  have he0 := he.1
  obtain ⟨N,hN,htest⟩ := test_schedule he0
  let S₀ := max (1000*w) (352/e)
  have hw0 : 0 < w := by linarith only [hw]
  refine ⟨e,S₀,N,((e/2)/4)/step1ExConst2D,he,le_max_left _ _,hN,
    div_pos (by positivity) step1ExConst2D_pos,?_⟩
  intro S hS n₀ hn τ ht ht'
  have hτ := (le_div_iff₀' step1ExConst2D_pos).mp ht'
  have hS' : 1000*w ≤ S := (le_max_left _ _).trans hS
  have hS1 : 1 ≤ S := by linarith only [hS',hw]
  obtain ⟨R₀,hR₀⟩ := eventually_atTop.mp
    ((eventually_ge_atTop Rb).and (htest.and
      ((cellSides_rpow_eventually (by norm_num : (0:ℝ) < 1/100) hw0).and
        (uniform_rates (F := cT*c₀*lossCoeff w (η/2)) he0 ht hτ))))
  refine ⟨max 1 R₀,28*S,le_max_left _ _,by linarith only [hS1],?_⟩
  intro R hR L inst hL hLR q hq _ hd hqR A ha hα hδ heq hstop μ hμ hbud
  obtain ⟨hr1,hr₀⟩ := max_le_iff.mp hR
  obtain ⟨hrb,htestR,hfit,hrates⟩ := hR₀ R hr₀
  have hr := zero_lt_one.trans_le hr1
  have htL := even_side hL
  have h14 : 14*q ≤ L := by
    have h : 14*(q:ℝ) ≤ L := by
      linarith only [(div_le_iff₀ hr).mp hqR.2,(le_div_iff₀ hr).mp hLR]
    exact_mod_cast h
  have hq1 := hS1.trans hqR.1
  have hRq : R ≤ (q:ℝ) := by simpa using (le_div_iff₀ hr).mp hq1
  have hscale : 352 / ((q:ℝ)/R)^2 ≤ e := by
    have hq2 : (q:ℝ)/R ≤ ((q:ℝ)/R)^2 := by nlinarith only [hq1]
    rw [div_le_iff₀ (by positivity : 0 < ((q:ℝ)/R)^2)]
    exact (div_le_iff₀' he0).mp ((le_max_right _ _).trans (hS.trans (hqR.1.trans hq2)))
  have hμ' : |R^2*μ| ≤ kappaConst .d2 + 1 := by
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp hμ,Sec1.kappaConst_pos .d2,he.2]
  obtain ⟨D⟩ := grid_nonempty_of_dvd .d2 L q hd
  intro U hu hru Φ r φ hφ hcount hcost
  rw [← ha]
  refine atShift_of_mesh (D := D) (C₂ := C₂) (b := b) (cp := cp) (μ := μ) (cT := cT)
    (c₀ := c₀) (B := B) hν hην hv (min_le_left _ _) (min_le_right _ _) hα hδ hru hu
    htL hφ hcount hcost (fun hg => hload htL hrb (by linarith only [hLR,hS1]) he.2 hg) ?_ ?_
  · intro K hk hkq ho
    refine ⟨⟨htL,h14,hkq,ho,hr1,hw,half_pos hη,ht,hq1,hscale,A.elliptic.le,A.upper,
      hstop,hT,hc,hB.le,he,hμ,le_rfl,⟨half_pos he0,half_le_self he0.le⟩,
      ⟨he0.le,le_rfl⟩,hbad,hgain⟩,hbud D K hk hkq ho⟩
  intro p l ip hp hside
  have hf : Fits R l := by
    rcases hside with rfl | rfl
    · exact ⟨hfit.1,hfit.2.1⟩
    · exact hfit.2.2
  obtain ⟨hl,_,hlR,_⟩ := fits_bounds hr1 hf heq.lower heq.upper
  have h2 : 2*l ≤ q := by
    have h : 2*(l:ℝ) ≤ q := by
      have h2s : 2 ≤ (q:ℝ)/R := by linarith only [hS',hw,hqR.1]
      linarith only [hlR,(le_div_iff₀ hr).mp h2s]
    exact_mod_cast h
  have hbig : 100*l+6 < L := by
    have h100 : 100*(l:ℝ) ≤ q := by
      have hh : 100 ≤ (q:ℝ)/R := by linarith only [hS',hw,hqR.1]
      linarith only [hlR,(le_div_iff₀ hr).mp hh]
    have h : 100*l ≤ q := by exact_mod_cast h100
    omega
  have hrate := hrates l q A hf hRq heq.lower heq.upper μ hμ' L (by omega)
  exact ⟨hp,h2,hbig,hrate.1,hrate.2.1,hrate.2.2,
    htestR n₀ A.s l q hn hl (by omega) hf.1 hf.2 hRq A ha rfl hα hδ L htL heq p hp⟩

#print axioms reduction

def Selected (ν w η ω C₂ b cT cp c₀ e S : ℝ) (n₀ : ℕ) (τ : ℝ) : Prop :=
  ∃ R₀ l₀ : ℝ, 1 ≤ R₀ ∧ 16*S ≤ l₀ ∧
  ∀ R ≥ R₀, ∃ A : Window, A.n = n₀ ∧ A.α = alphaMin2D ∧ A.δ = 1/16 ∧
    let μ := Balanced.balancedMu .d2 R n₀ A.s
    ∀ q : ℕ, 2 ≤ q → OneDrop.dyadic q → (q:ℝ)/R ∈ Set.Icc S (2*S) →
      (∀ L : ℕ, ∀ [NeZero L], OneDrop.admissibleSide L → l₀ ≤ (L:ℝ)/R → q ∣ L →
        Eq31Pointwise (1/10) R n₀ A.s L ∧
        (Budget L q R w η C₂ b cT cp c₀ e μ A → Readout L q n₀ A.s R ν w η ω τ e)) ∧
      (∀ᶠ L : ℕ in atTop, ∀ [NeZero L], OneDrop.admissibleSide L → q ∣ L →
        Readout L q n₀ A.s R ν w η ω τ e)

set_option maxHeartbeats 4700000 in
/-- At the first shift supplied by the balanced torus construction, the
only size-dependent input left is the periodic one-body budget. Its
existing iterated-limit version gives an unconditional second conclusion. -/
theorem selected_schedule (hν : ν ∈ Set.Ioc (0:ℝ) (1/16)) (hw : 8 ≤ w) :
    ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η ∈ Set.Ioc (0:ℝ) η₀, ∀ ω : ℝ, 0 < ω →
    ∃ C₂ b cT cp c₀ e S₀ : ℝ, 0 < cT ∧ 0 < c₀ ∧ e ∈ Set.Ioc (0:ℝ) 1 ∧
      1000*w ≤ S₀ ∧ ∀ S ≥ S₀, ∃ N : ℕ, 1 ≤ N ∧ ∀ n₀ ≥ N,
      ∃ τMax : ℝ, 0 < τMax ∧ ∀ τ : ℝ, 0 < τ → τ ≤ τMax →
        Selected ν w η ω C₂ b cT cp c₀ e S n₀ τ := by
  obtain ⟨H,cT,b,cp,_,hT,hb,_,_,s,hs,hbudget⟩ := Absorb.torus_cube_budgets .d2
  obtain ⟨η₁,hη₁,hbud⟩ := hbudget b hb le_rfl
  have hρ := Sec1.rhoStarConst_pos .d2
  have hν0 := hν.1
  refine ⟨min (2*η₁) (ν*rhoStarConst .d2), by positivity,?_⟩
  intro η hη ω hω
  have hw1 : 1 ≤ w := by linarith only [hw]
  have hη' : η/2 ≤ η₁ := by linarith only [hη.2.trans (min_le_left _ _)]
  obtain ⟨c₀,Sb,hc,hSb,hb'⟩ := hbud (η/2) w (half_pos hη.1) hη' hw1
  let C₂ := (3:ℝ)^Dim.d2.toNat * H
  obtain ⟨e,Sr,N,τMax,he,hSr,hN,hτMax,hred⟩ :=
    reduction hν0 hw hη.1 (hη.2.trans (min_le_right _ _)) hω C₂ b cp hT hc
  refine ⟨C₂,b,cT,cp,c₀,e,max Sr Sb,hT,hc,he,hSr.trans (le_max_left _ _),?_⟩
  intro S hS
  obtain ⟨hSr',hSb'⟩ := max_le_iff.mp hS
  refine ⟨N,hN,?_⟩
  intro n₀ hn
  refine ⟨τMax,hτMax,?_⟩
  intro τ ht ht'
  obtain ⟨Rr,lr,hRr,hlr,hr⟩ := hred S hSr' n₀ hn τ ht ht'
  have hn1 := hN.trans hn
  obtain ⟨hslow,hgrow,hstop,_,hμ,_⟩ := hs n₀ hn1
  obtain ⟨R₀,hR₀⟩ := eventually_atTop.mp
    ((eventually_ge_atTop Rr).and ((hslow.2 (1/10) (by norm_num)).and
      ((hgrow.eventually_ge_atTop 1).and ((hstop.eventually (gt_mem_nhds one_pos)).and
        ((Metric.tendsto_nhds.mp hμ e he.1).and (hb' n₀ hn1))))))
  refine ⟨max 1 R₀,max lr ((2:ℝ)^(n₀+3)),le_max_left _ _,hlr.trans (le_max_left _ _),?_⟩
  intro R hR
  obtain ⟨hrR,hside,hfirst,hstopR,hμR,hbR⟩ := hR₀ R ((le_max_right _ _).trans hR)
  have hpos := zero_lt_one.trans_le (hRr.trans hrR)
  let A : Window := ⟨n₀,s n₀ R,hn1,hfirst,alphaMin2D,by norm_num [alphaMin2D],
    by norm_num [alphaMin2D],1/16,by norm_num,by norm_num⟩
  refine ⟨A,rfl,rfl,rfl,?_⟩
  intro μ q hq hdy hqR
  have hqS := hSb'.trans hqR.1
  have hstopq : A.stop ≤ q := by
    have hstop' : (A.stop:ℝ)/R ≤ (q:ℝ)/R := (le_of_lt hstopR).trans (hSb.trans hqS)
    exact_mod_cast (div_le_div_iff_of_pos_right hpos).mp hstop'
  have hα : 1 - thetaVal .d2 ≤ A.α := by change 1 - thetaVal .d2 ≤ alphaMin2D; norm_num [thetaVal,alphaMin2D]
  have hbal : balanced .d2 R μ A.n A.s := Balanced.balanced_balancedMu .d2 hpos n₀ _
  have hμ' : |kappaConst .d2 - R^2*μ| ≤ e := by
    rw [Real.dist_eq] at hμR
    rw [abs_sub_comm]
    exact hμR.le
  have applyAt (L : ℕ) [NeZero L] (hL : OneDrop.admissibleSide L)
      (hl : max lr ((2:ℝ)^(n₀+3)) ≤ (L:ℝ)/R) (hd : q ∣ L) :
      Eq31Pointwise (1/10) R n₀ A.s L ∧
      (Budget L q R w η C₂ b cT cp c₀ e μ A → Readout L q n₀ A.s R ν w η ω τ e) := by
    have hsize : 2^(n₀+3)*A.s ≤ L := by
      have hh := (le_div_iff₀ hpos).mp ((le_max_right _ _).trans hl)
      have h : (2:ℝ)^(n₀+3) * (A.s:ℝ) ≤ L :=
        (mul_le_mul_of_nonneg_left hside.2 (by positivity)).trans hh
      exact_mod_cast h
    have eq : Eq31Pointwise (1/10) R n₀ A.s L := ⟨hn1,hfirst,hside.1,hside.2,hsize⟩
    exact ⟨eq,hr R hrR L hL ((le_max_left _ _).trans hl) q hq hdy hd hqR A rfl rfl rfl
      eq hstopq μ hμ'⟩
  refine ⟨applyAt,?_⟩
  filter_upwards [hbR μ A rfl rfl hα hbal q (by omega) hqS e he.1,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (max lr ((2:ℝ)^(n₀+3))*R)]
    with L hbudL hlarge
  intro inst hL hd
  apply (applyAt L hL ((le_div_iff₀ hpos).mpr hlarge) hd).2
  intro D K _ _ ho
  exact ⟨_,hbudL K D ho C₂ le_rfl Unit⟩

#print axioms selected_schedule

/-- Eq31Pointwise does not impose the stopping condition of Tests.total_positive.
Even the prescribed order of the thresholds and dyadic divisibility do not
enforce it. This only concerns the hypotheses of the estimate. -/
theorem long_window (S₀ : ℝ) :
    ∃ S ≥ S₀, ∀ N : ℕ, ∃ n₀ ≥ N, ∀ R₀ l₀ : ℝ,
    ∃ U : ℝ, 0 < U ∧ R₀ ≤ polaronR .d2 U ∧
    ∃ L q : ℕ, OneDrop.admissibleSide L ∧ l₀ ≤ Torus.ell .d2 U L ∧
      2 ≤ q ∧ OneDrop.dyadic q ∧ q ∣ L ∧
      (q:ℝ)/polaronR .d2 U ∈ Set.Icc S (2*S) ∧
    ∃ W : Window, W.n = n₀ ∧ W.α = (0.466 + HubbardRegion.alpha .d2)/2 ∧ W.δ = 1/16 ∧
      Eq31Pointwise (1/10) (polaronR .d2 U) n₀ W.s L ∧ q < W.stop := by
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt S₀ (by norm_num : (1:ℝ) < 2)
  refine ⟨(2:ℝ)^k,hk.le,?_⟩
  intro N
  let a := max N k + 1
  have hka : k < a := by unfold a; omega
  refine ⟨a,by unfold a; omega,?_⟩
  intro R₀ l₀
  obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt (max 4 R₀) (by norm_num : (1:ℝ) < 2)
  obtain ⟨i,hi⟩ := pow_unbounded_of_one_lt l₀ (by norm_num : (1:ℝ) < 2)
  let j := max i (a+3)
  let r := (2:ℕ)^m
  have hr4 : 4 ≤ r := by exact_mod_cast ((le_max_left _ _).trans hm.le : (4:ℝ) ≤ 2^m)
  have hr : 0 < (r:ℝ) := by exact_mod_cast (show 0 < r by omega)
  let U := 4 * (r:ℝ)^4
  have hrU : polaronR .d2 U = (r:ℝ) := by
    unfold U polaronR exchangeJ
    rw [show 4 / (4 * (r:ℝ)^4) = ((r:ℝ)^4)⁻¹ by field_simp, neg_div,
      Real.rpow_neg (by positivity), Real.inv_rpow (by positivity), inv_inv,
      ← Real.rpow_natCast, ← Real.rpow_mul hr.le]
    norm_num [Dim.toReal]
  have hrr : R₀ ≤ (r:ℝ) := by simpa [r] using (le_max_right _ _).trans hm.le
  refine ⟨U,by unfold U; positivity,hrr.trans_eq hrU.symm,2^j*r,2^k*r,?_,?_,?_,?_,?_,?_,?_⟩
  · exact ⟨hr4.trans (Nat.le_mul_of_pos_left _ (by positivity)),j+m,(pow_add _ _ _).symm⟩
  · rw [Torus.ell,hrU,Nat.cast_mul,mul_div_cancel_right₀ _ hr.ne',Nat.cast_pow,Nat.cast_ofNat]
    exact hi.le.trans (pow_le_pow_right₀ (by norm_num) (le_max_left _ _))
  · exact (show 2 ≤ r by omega).trans (Nat.le_mul_of_pos_left _ (by positivity))
  · exact ⟨k+m,(pow_add _ _ _).symm⟩
  · exact mul_dvd_mul (pow_dvd_pow 2 (by unfold j; omega)) (dvd_refl r)
  · rw [hrU,Nat.cast_mul,mul_div_cancel_right₀ _ hr.ne',Nat.cast_pow,Nat.cast_ofNat]
    exact ⟨le_rfl, le_mul_of_one_le_left (by positivity) (by norm_num)⟩
  have hα : (0.466 + HubbardRegion.alpha .d2)/2 ≤ 1 := by
    have h : HubbardRegion.alpha .d2 ≤ 1 := by
      rw [HubbardRegion.alpha_two,div_le_iff₀ (by linarith [Real.pi_gt_three])]
      linarith [Real.pi_gt_three]
    linarith only [h]
  have hα' : 0 < (0.466 + HubbardRegion.alpha .d2)/2 :=
    (by norm_num [alphaMin2D] : 0 < alphaMin2D).trans_le coefficient
  let W : Window := ⟨a,r,by omega,by omega,_,hα',hα,1/16,by norm_num,by norm_num⟩
  rw [hrU]
  refine ⟨W,rfl,rfl,rfl,⟨by omega,by change 1 ≤ r; omega,?_,le_rfl,?_⟩,?_⟩
  · exact Real.rpow_le_self_of_one_le (by exact_mod_cast (show 1 ≤ r by omega)) (by norm_num)
  · exact Nat.mul_le_mul_right r (Nat.pow_le_pow_right (by decide : 0 < 2) (le_max_right _ _))
  exact Nat.mul_lt_mul_of_pos_right (pow_lt_pow_right₀ (by decide : (1:ℕ) < 2) hka) (by omega)

#print axioms long_window

#print axioms form_split
#print axioms reference_excess
#print axioms reference_enlarged

end OneDrop.DenseCell2
