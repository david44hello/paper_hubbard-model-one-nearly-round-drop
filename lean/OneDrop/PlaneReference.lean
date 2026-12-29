-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.DenseEnd
public import OneDrop.DenseCell2
public import FromZero.PlaneUpper
import Mathlib

@[expose] public section
noncomputable section
namespace OneDrop.Boundary

open Filter Topology MeasureTheory HubbardCoexistence HubbardCoexistence.Phys
open HubbardFerro HubbardSurface WeakExchange WeakExchange.CellSurface FixedU
open ExactHubbard ExactHubbard.Coherent ExactHubbard.Coherent.PlanarCost
open ExactHubbard.Restore FixedU.Marginal
open SquareTJ SquareTJ.Statements2D SquareTJ.NoReadLaw2D SquareTJ.PlanarZ
open HubbardDoping.Body HubbardDoping.Spin
open scoped Classical

set_option autoImplicit false
set_option maxHeartbeats 2200000

section Pin
variable {d : Dim} {L n r : ℕ} [NeZero L] {U μ : ℝ}
    {Z : FromZero.Potential d L} {f : Ensemble d L} {φ : Recorded d L r}

private lemma erased_sector {ψ : Vec d L}
    (hψ : ψ ∈ electronSector (V d L × Fin 2) n) (D : SetOfSites d L) :
    Ensemble.eraseBranch (d := d) ψ D ∈ electronSector (V d L × Fin 2) (n-D.card) := by
  have hr (l : List (V d L)) :
      removeList (d := d) l (ExactHubbard.weighted (d := d)
        (fun X => if doublons (d := d) X = D then 1 else 0) ψ) ∈
          electronSector (V d L × Fin 2) (n-l.length) := by
    induction l with
    | nil =>
      intro X hx
      simp only [removeList, List.map_nil, List.prod_nil, Module.End.one_apply]
      simp [ExactHubbard.weighted, hψ X (by simpa using hx)]
    | cons x l ih =>
      intro X hx
      rw [show removeList (d := d) (x::l) = annihilate (x,1) * removeList (d := d) l
        by simp [removeList], Module.End.mul_apply, annihilate_apply]
      split
      · rfl
      rename_i h
      have he : (insert (x,(1:Fin 2)) X).card ≠ n-l.length := by
        rw [Finset.card_insert_of_notMem h]
        simp only [List.length_cons] at hx
        omega
      rw [ih _ he, mul_zero]
  simpa only [Finset.length_toList, removeList, Ensemble.eraseBranch] using hr D.toList

private def paddedVector (f : Ensemble d L) (p : Slots d L × Fin f.n) : Vec d L :=
  if p.1 = 0 then f.v p.2 else 0

private def padded (f : Ensemble d L) : Ensemble d L where
  n := Fintype.card (Slots d L × Fin f.n)
  v i := paddedVector f ((Fintype.equivFin _).symm i)
  unit := by
    rw [(Fintype.equivFin _).symm.sum_comp (fun p => ‖paddedVector f p‖^2),
      Fintype.sum_prod_type, Finset.sum_eq_single (0 : Slots d L)]
    · simpa [paddedVector] using f.unit
    · intro j _ hj
      simp [paddedVector, hj]
    simp

private lemma padded_avg (f : Ensemble d L) (A : Op d L) :
    (padded f).avg A = f.avg A := by
  unfold Ensemble.avg padded
  dsimp only
  rw [(Fintype.equivFin _).symm.sum_comp (fun p => expect A (paddedVector f p)),
    Fintype.sum_prod_type, Finset.sum_eq_single (0 : Slots d L)]
  · simp [paddedVector]
  · intro j _ hj
    simp [paddedVector, hj, expect]
  simp

private def branchSlot (n : ℕ) (D : SetOfSites d L) : Slots d L :=
  Fin.ofNat _ (n-D.card)

private lemma slot_of_erased {ψ : Vec d L}
    (hψ : ψ ∈ electronSector (V d L × Fin 2) n) (D : SetOfSites d L)
    (X : Occupation d L) (hx : Ensemble.eraseBranch (d := d) ψ D X ≠ 0) :
    slot d X = branchSlot (d := d) n D := by
  have hX : X.card = n-D.card :=
    by_contra fun h => hx (erased_sector (d := d) hψ D X h)
  apply Fin.ext
  change X.card = (n-D.card) % (Fintype.card (V d L × Fin 2) + 1)
  rw [← hX, Nat.mod_eq_of_lt (Nat.lt_succ_of_le (Finset.card_le_univ _))]

private def rearrange (n : ℕ) (f : Ensemble d L) :
    Slots d L × (Fin f.n × SetOfSites d L) ≃ (Slots d L × Fin f.n) × SetOfSites d L where
  toFun p := ((Equiv.swap 0 (branchSlot (d := d) n p.2.2) p.1, p.2.1), p.2.2)
  invFun p := (Equiv.swap 0 (branchSlot (d := d) n p.2) p.1.1, p.1.2, p.2)
  left_inv p := by simp
  right_inv p := by simp

/-- A fixed electron sector leaves exactly one possible number slot in each
doublon branch. Relabeling by this slot only adds zero vectors to the ensemble. -/
theorem numbered_ground (hf : Dense.Ground Z U μ n f) (hr : f.RecordedBy φ) :
    ∃ f' : Ensemble d L, Dense.Ground Z U μ n f' ∧ f'.RecordedBy (numbered φ) ∧
      ∀ A : Op d L, f'.avg A = f.avg A := by
  refine ⟨padded f, ⟨?_, (padded_avg f _).trans hf.2⟩, ?_, padded_avg f⟩
  · intro i
    change paddedVector f _ ∈ _
    unfold paddedVector
    split
    · exact hf.1 _
    exact Submodule.zero_mem _
  obtain ⟨e, he⟩ := hr
  let E := Fintype.equivFin (Slots d L × Fin f.n)
  refine ⟨(Fintype.equivFin _).symm.trans ((Equiv.prodCongr (Equiv.refl _) e).trans
    ((rearrange n f).trans (Equiv.prodCongr E (Equiv.refl _)))), ?_⟩
  intro i
  let p := (Fintype.equivFin (Slots d L × Fin r)).symm i
  let D := (e p.2).2
  let j := (e p.2).1
  let s := branchSlot (d := d) n D
  change numberedComponents φ p =
    Ensemble.eraseBranch (d := d) (paddedVector f (E.symm (E (Equiv.swap 0 s p.1, j)))) D
  rw [E.symm_apply_apply, paddedVector]
  have hz : Equiv.swap 0 s p.1 = 0 ↔ p.1 = s := by
    rw [← (Equiv.swap 0 s).injective.eq_iff, Equiv.swap_apply_self, Equiv.swap_apply_left]
  have hs (X : Occupation d L) (hx : φ.ψ p.2 X ≠ 0) : slot d X = s := by
    rw [he] at hx
    exact slot_of_erased (d := d) (hf.1 j) D X hx
  dsimp only
  simp only [hz]
  split
  · rename_i hp
    change _ = Ensemble.eraseBranch (d := d) (f.v (e p.2).1) (e p.2).2
    rw [← he]
    ext X
    by_cases h : φ.ψ p.2 X = 0
    · simp [numberedComponents, h]
    simp [numberedComponents, hs X h, hp]
  · rename_i hp
    have h0 : Ensemble.eraseBranch (d := d) (0 : Vec d L) D = 0 := by
      have hz' : ExactHubbard.weighted (d := d)
          (fun X => if doublons (d := d) X = D then 1 else 0) 0 = 0 := by
        ext X
        simp [ExactHubbard.weighted]
      rw [Ensemble.eraseBranch, hz', map_zero]
    rw [h0]
    ext X
    by_cases h : φ.ψ p.2 X = 0
    · simp [numberedComponents, h]
    simp [numberedComponents, hs X h, Ne.symm hp]

private lemma numbered_sum (hf : Dense.Ground Z U μ n f) (hr : f.RecordedBy φ)
    (F : Vec d L → ℝ) (hF : F 0 = 0) :
    ∑ i, F ((numbered φ).ψ i) = ∑ i, F (φ.ψ i) := by
  let E := (Fintype.equivFin (Slots d L × Fin r)).symm
  change (∑ i, F (numberedComponents φ (E i))) = _
  rw [E.sum_comp (fun p => F (numberedComponents φ p)), Fintype.sum_prod_type, Finset.sum_comm]
  obtain ⟨e,he⟩ := hr
  refine Finset.sum_congr rfl fun i _ => ?_
  let s := branchSlot (d := d) n (e i).2
  have hs (X : Occupation d L) (hx : φ.ψ i X ≠ 0) : slot d X = s := by
    rw [he] at hx
    exact slot_of_erased (d := d) (hf.1 _) _ X hx
  rw [Finset.sum_eq_single s]
  · apply congrArg F
    ext X
    by_cases h : φ.ψ i X = 0
    · simp [numberedComponents,h]
    simp [numberedComponents,hs X h]
  · intro j _ hj
    refine Eq.trans (congrArg F ?_) hF
    ext X
    by_cases h : φ.ψ i X = 0
    · simp [numberedComponents,h]
    simp [numberedComponents,hs X h,Ne.symm hj]
  simp

/-- On a fixed-sector ground state numbering preserves the coherent
discrepancy exactly. The positive part here is outside the register sum. -/
theorem numbered_refExcess {Z : FromZero.Potential .d2 L} {f : Ensemble .d2 L}
    {φ : Recorded .d2 L r} (hf : Dense.Ground Z U μ n f) (hr : f.RecordedBy φ)
    (p l q : ℕ) [NeZero p] (W : Window) (R : ℝ) (g : TJConf (V .d2 L) → ℝ) :
    Planar.refExcess p l q W R ((numbered φ).waves g) =
      Planar.refExcess p l q W R (φ.waves g) := by
  unfold Planar.refExcess
  refine congrArg (Outside.unifSiteLaw .d2 L).mean (funext fun t => ?_)
  let F := fun ψ : Vec .d2 L =>
    D_Q_physC p l q W R (translateWaveC t (LocalGauge.gauged g ψ)) 0
  have hF : F 0 = 0 := by
    have h0 : translateWaveC t (LocalGauge.gauged g 0) = 0 := by
      funext x
      simp [translateWaveC, LocalGauge.gauged]
    unfold F D_Q_physC D_chiC
    rw [h0]
    simp [Outside.weightedKinetic, Outside.weightedOrdCost, partSingleMean2DC,
      partSpinLabelWeight, partLabelAmp, ampl, HubbardDoping.holeVec, Law.mean]
  have h (m : ℕ) (ψ : Recorded .d2 L m) :
      Planar.excess p l q W R (fun i => translateWaveC t (ψ.waves g i)) 0 =
        max 0 (∑ i, F (ψ.ψ i)) := by
    change Planar.excess p l q W R
      (fun i x => DenseCell2.shifted (projectedFamily ψ g) t x i) 0 = _
    unfold Planar.excess
    rw [DenseCell2.form_split, ← Finset.sum_sub_distrib]
    rfl
  rw [h, h, numbered_sum hf hr F hF]

#print axioms numbered_refExcess

end Pin

#print axioms numbered_ground

section Finite
variable {L p p₁ q n l l₁ : ℕ} [NeZero L] [NeZero p] [NeZero p₁]
    {U R ν b w τ η v e : ℝ} {A W : Window}

/-- The stronger componentwise discrepancy decreases when the coefficient
in the bond form is raised, including from 0.466 to the paper's midpoint. -/
theorem familyExcess_mono (hn : A.n = W.n) (hs : A.s = W.s)
    (hδ : A.δ = W.δ) (hα : A.α ≤ W.α) (p l q : ℕ) [NeZero p] (R : ℝ)
    (f : Family (Fin n) L) (Q : Sites .d2 L) :
    familyExcess p l q W R f Q ≤ familyExcess p l q A R f Q := by
  refine Finset.sum_le_sum fun i _ => ?_
  unfold D_pos_physC D_Q_physC D_chiC
  refine max_le_max le_rfl (sub_le_sub_left ?_ _)
  unfold partSingleMean2DC
  refine Law.mean_le _ fun P _ => ?_
  have hi (Z : Window) := (integrable_part_scalePair_rawPair_all P
    (fun x => f x i) (chiHatQ q Q) (chiHatQ_mem_Icc q Q) Z R 0 Finset.univ).2.2.1
  exact integral_mono (hi A) (hi W) fun ω =>
    mul_le_mul_of_nonneg_left (DenseCell2.qbar_mono hn hs hδ hα _ R) (partSpinLabelWeight_nonneg ..)

/-- Finite size and one-body estimates before choosing the ensemble.
The last two clauses are the two inputs of the finite planar comparison. -/
def PlaneMesh (L q n₀ s : ℕ) [NeZero L] (R ν w η v τ e : ℝ) : Prop :=
  0 < ν ∧ 2*η ≤ ν*rhoStarConst .d2 ∧ Eq31Pointwise (1/10) R n₀ s L ∧
  ∃ (A : Window) (D : WeakExchange.Grid .d2 L q) (B z μ C₂ c cT cp c₀ : ℝ),
    A.n = n₀ ∧ A.s = s ∧ A.α = alphaMin2D ∧ A.δ = 1/16 ∧
    0 < z ∧ z ≤ ν*rhoStarConst .d2 ∧ z ≤ v/2 ∧
    (∀ {m : ℕ} {ψ : Recorded .d2 L m} {g : TJConf (V .d2 L) → ℝ},
      IsLocalGauge (torusGraph 2 L) g →
      surfaceEnergy .d2 R (kappaConst .d2) Finset.univ (projectedFamily ψ g) ≤
        e * WeakExchange.vol .d2 R (Finset.univ : Region .d2 L) →
      DenseCell2.Energy R B e (projectedFamily ψ g)) ∧
    (∀ K : Cells .d2 L R w, OneDrop.dyadic K.k → K.k ∣ q → K.offset = 0 →
      RefSetup D A K (kappaConst .d2) μ τ η cT c₀ (e/2) e e e B z ∧
      ∃ T, Absorb.CubeBudget D A (fun _ : Unit => K) μ η C₂ c cT cp c₀ e T) ∧
    (∀ {p l : ℕ} [NeZero p], CellParams L p l →
      l = smallCellSide2D R ∨ l = largeCellSide2D R (1/100) w →
      RefMesh L p l q A R μ τ w η cT c₀ (e/2) e e)

/-- The same mesh gives the original coherent readout for every register. -/
theorem PlaneMesh.readout {n₀ s : ℕ} (hev : IsEvenTorusSize L)
    (h : PlaneMesh L q n₀ s R ν w η v τ e) :
    DenseCell2.Readout L q n₀ s R ν w (2*η) v τ e := by
  obtain ⟨hν,hη,_,A,D,B,z,μ,C₂,c,cT,cp,c₀,rfl,rfl,hα,hδ,hz,hzν,hzv,hload,hsetup,hm⟩ := h
  intro U hu hR f m φ hr hn he
  refine DenseCell2.atShift_of_mesh (D := D) (C₂ := C₂) (b := c) (cp := cp)
    (μ := μ) (cT := cT) (c₀ := c₀) (B := B) hν hη hz hzν hzv hα hδ hR hu
    hev hr hn he (fun hg => hload hg) ?_ ?_
  · simpa only [mul_div_cancel_left₀ _ (two_ne_zero : (2:ℝ) ≠ 0)] using hsetup
  · intro p l ip hp hl
    rw [mul_div_cancel_left₀ _ (two_ne_zero : (2:ℝ) ≠ 0)]
    exact hm hp hl

/-- Apply the finite comparison *before* taking the coherent positive part.
This retains the sum of the positive discrepancies needed by WidePay. -/
theorem plane_reference_at
    {K : Cells .d2 L (polaronR .d2 U) w} {f : Ensemble .d2 L} {φ : Recorded .d2 L n}
    (hu : 0 < U) (hp : CellParams L p l) (hp₁ : CellParams L p₁ l₁)
    (hk : OneDrop.dyadic K.k) (hkq : K.k ∣ q) (ho : K.offset = 0)
    (hs : l = smallCellSide2D (polaronR .d2 U))
    (hs' : l₁ = largeCellSide2D (polaronR .d2 U) (1/100) w)
    (hw : alphaMin2D ≤ W.α) (hδ : W.δ = 1/16)
    (hr : f.RecordedBy φ)
    (hm : PlaneMesh L q W.n W.s (polaronR .d2 U) ν w η v τ e)
    (hn : (1-ν)*rhoStarConst .d2*volume .d2 U L ≤ f.avg (localVacancies Finset.univ))
    (he : projectedEnergy φ U (exchangeDensity 2) (kappaConst .d2) Finset.univ ≤
      e * volume .d2 U L)
    {g : TJConf (V .d2 L) → ℝ} (hg : IsLocalGauge (torusGraph 2 L) g)
    {a : V .d2 L → Occupation .d2 L → ℝ} (hsg : ∀ t, Spin.shiftSigns (d := .d2) t (a t)) :
    ReferencePrices p p₁ l l₁ q W K τ η (3*ν) v v
      (fun t => projectedFamily (movedRecord (numbered φ) (hsg t)) g) := by
  obtain ⟨hν,hη,_,A,D,B,z,μ,C₂,c,cT,cp,c₀,han,has,ha,hδa,hz,hzν,hzv,hload,setup,mesh⟩ := hm
  obtain ⟨H,T,hcb⟩ := setup K hk hkq ho
  have M := mesh hp (.inl hs)
  have M' := mesh hp₁ (.inr hs')
  let R := polaronR .d2 U
  let J := (Finset.univ : Region .d2 L)
  let N := WeakExchange.vol .d2 R J
  let y := fun t => projectedFamily (movedRecord (numbered φ) (hsg t)) g
  have hR := polaronR_pos .d2 hu
  have hV : N = volume .d2 U L := by unfold N J; rw [GlueAverage.vol_univ]; rfl
  have hN : 0 ≤ N := hV.symm ▸ (FromZero.volume_pos .d2 L hu).le
  have hmove (t) : Moves t (projectedFamily (numbered φ) g) (y t) :=
    moves_of_numbered H.even hg (hsg t) _ (numbered_sectors _ _)
  have henergy (t) : DenseCell2.Energy R B e (y t) := by
    apply hload (ψ := movedRecord (numbered φ) (hsg t)) hg
    rw [show WeakExchange.vol .d2 (polaronR .d2 U) J = _ from hV]
    exact (pull_energy (d := .d2) H.even.1 hu hg (hsg t) (numbered φ) _).trans_le
      ((torus_read H.even.1 hu hr hg _).trans_le he)
  have hbad (t) := (reference_charges H M hcb (henergy t).unit
    (henergy t).load (henergy t).cost).1
  have hgain (t) := (reference_charges H M' hcb (henergy t).unit
    (henergy t).load (henergy t).cost).2
  have hv : z ≤ v := by linarith only [hz,hzv]
  have hem (t) : measureOn p l K τ η true (y t) J ≤ 3*ν*N := by
    have ho' : (1-ν)*rhoStarConst .d2*N ≤ occupation .d2 J (y t) :=
      (hV.symm ▸ hn : (1-ν)*rhoStarConst .d2*N ≤ f.avg (localVacancies Finset.univ)).trans_eq
        (shifted_occupation H.even hu hr hg hsg t).symm
    have h := empty_bound hR H.width H.thresh.le K τ p l (henergy t).unit
    dsimp only at h
    apply le_of_mul_le_mul_left _ (Sec1.rhoStarConst_pos .d2)
    linarith only [h,ho',hbad t,mul_le_mul_of_nonneg_right hη hN,
      mul_le_mul_of_nonneg_right hzν hN]
  have hl := Nat.le_of_dvd (NeZero.pos L) D.divides
  refine ⟨fun _ hi => mean_on_enlarged hR D.positive D.divides hp (M.fine.trans hl) hkq ho
    hmove (by positivity) true hem hi, fun _ hi => mean_on_enlarged hR D.positive D.divides hp
    (M.fine.trans hl) hkq ho hmove (hz.le.trans hv) false
    (fun t => (hbad t).trans (mul_le_mul_of_nonneg_right hv hN)) hi, ?_⟩
  intro i hi
  refine (mean_discrepancy (W := W) (u := z) hR D.positive D.divides hp₁
    (M'.fine.trans hl) hmove (fun t => ?_) hi).trans hv
  exact (Finset.sum_le_sum fun Q _ => familyExcess_mono han has (hδa.trans hδ.symm)
    (ha.trans_le hw) p₁ l₁ q R (y t) Q).trans (hgain t)

#print axioms plane_reference_at

end Finite

open SquareTJ.ReductionStep1_2D

private lemma plane_even {L : ℕ} (hL : OneDrop.admissibleSide L) : IsEvenTorusSize L := by
  rcases hL with ⟨hl, k, rfl⟩
  refine ⟨hl, even_iff_two_dvd.mpr ?_⟩
  cases k with
  | zero => norm_num at hl
  | succ k => rw [pow_succ]; exact dvd_mul_left _ _

set_option maxHeartbeats 5400000 in
/-- Keep the finite tests used by the readout. In particular the large-cell
comparison is available for each component before summing over the register.
Both thresholds are independent of the ensemble and of the rounded width. -/
theorem plane_mesh_schedule {ν w : ℝ} (hν : 0 < ν) (hw : 8 ≤ w) :
    ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η ∈ Set.Ioc (0:ℝ) η₀, ∀ v : ℝ, 0 < v →
    ∃ S₀ : ℝ, 1000*w ≤ S₀ ∧ ∀ S ≥ S₀, ∃ N : ℕ, 1 ≤ N ∧ ∀ n₀ ≥ N,
    ∃ τMax : ℝ, 0 < τMax ∧ ∀ τ : ℝ, 0 < τ → τ ≤ τMax →
    ∃ σ : OneDrop.Transfer.Scales .d2, σ.n = n₀ ∧ OneDrop.Windows.Chosen σ ∧
    ∃ e R₀ l₀ : ℝ, 0 < e ∧ 1 ≤ R₀ ∧ 16*S ≤ l₀ ∧
    ∀ R ≥ R₀, ∀ (L : ℕ) [NeZero L], OneDrop.admissibleSide L → l₀ ≤ (L:ℝ)/R →
    ∀ q : ℕ, 2 ≤ q → q ∣ L → (q:ℝ)/R ∈ Set.Icc S (2*S) →
      PlaneMesh L q n₀ (σ.s R) R ν w η v τ e := by
  obtain ⟨η₁,hη₁,budget⟩ := Uniform.plane_budget w hw
  have hρ := Sec1.rhoStarConst_pos .d2
  refine ⟨min η₁ (ν*rhoStarConst .d2)/2, by positivity, ?_⟩
  intro η hη v hv
  have hη0 := hη.1
  obtain ⟨hηb,hην⟩ := le_min_iff.mp ((le_div_iff₀' (by norm_num : (0:ℝ) < 2)).mp hη.2)
  obtain ⟨C₂,c,cT,cp,c₀,Sb,hT,hc,hSb,pick⟩ := budget (2*η) ⟨by positivity,hηb⟩
  obtain ⟨B,Rb,hB,hRb,hload⟩ := DenseCell2.load_from_cost
  let z := min (ν*rhoStarConst .d2) (v/2)
  have hz : 0 < z := by unfold z; positivity
  obtain ⟨e,he,hbad,hgain⟩ := ref_small hz (half_pos hB) hT hc
  rw [show 2*(B/2) = B by ring] at hbad hgain
  have he0 := he.1
  obtain ⟨N,hN,htest⟩ := test_schedule he0
  have hw0 : 0 < w := by linarith only [hw]
  refine ⟨max (1000*w) (max Sb (352/e)),le_max_left _ _,?_⟩
  intro S hS
  simp only [max_le_iff] at hS
  obtain ⟨hS',hsb,hse⟩ := hS
  have hS1 := hSb.trans hsb
  refine ⟨N,hN,?_⟩
  intro n₀ hn
  obtain ⟨σ,rfl,hσ,lb,hbudget⟩ := pick S hsb n₀ (hN.trans hn) e he0
  refine ⟨((e/2)/4)/step1ExConst2D,div_pos (by positivity) step1ExConst2D_pos,?_⟩
  intro τ ht ht'
  have hτ := (le_div_iff₀' step1ExConst2D_pos).mp ht'
  obtain ⟨R₀,hR₀⟩ := eventually_atTop.mp
    ((eventually_ge_atTop Rb).and (htest.and
      ((cellSides_rpow_eventually (by norm_num : (0:ℝ) < 1/100) hw0).and
        ((DenseCell2.uniform_rates (F := cT*c₀*lossCoeff w η) he0 ht hτ).and
          (hbudget.and (hσ.fits.and (Metric.tendsto_nhds.mp σ.thresholdLimit e he0)))))))
  refine ⟨σ,rfl,hσ,e,max 1 R₀,max (28*S) lb,he0,le_max_left _ _,
    le_trans (by linarith only [hS1] : 16*S ≤ 28*S) (le_max_left _ _),?_⟩
  intro R hR L inst hL hl q hq hd hqR
  obtain ⟨hr1,hr₀⟩ := max_le_iff.mp hR
  obtain ⟨hrb,htestR,hfit,hrates,hbudgetR,hfits,hμ⟩ := hR₀ R hr₀
  obtain ⟨hLR,hbl⟩ := max_le_iff.mp hl
  have hr := zero_lt_one.trans_le hr1
  have htL := plane_even hL
  have h14 : 14*q ≤ L := by
    have h : 14*(q:ℝ) ≤ L := by
      linarith only [(div_le_iff₀ hr).mp hqR.2,(le_div_iff₀ hr).mp hLR]
    exact_mod_cast h
  have hq1 := hS1.trans hqR.1
  obtain ⟨heq,hstop⟩ := hfits L q (by linarith only [hLR,hS1]) hq1
  let A : Window := ⟨σ.n,σ.s R,σ.blocks,heq.s₀_pos,alphaMin2D,
    by norm_num [alphaMin2D],by norm_num [alphaMin2D],1/16,by norm_num,by norm_num⟩
  have hnear : |kappaConst .d2 - R^2*σ.μ R| ≤ e := by
    rw [Real.dist_eq] at hμ
    rw [abs_sub_comm]
    exact hμ.le
  have hRq : R ≤ (q:ℝ) := by simpa using (le_div_iff₀ hr).mp hq1
  have hscale : 352 / ((q:ℝ)/R)^2 ≤ e := by
    have hq2 : (q:ℝ)/R ≤ ((q:ℝ)/R)^2 := by nlinarith only [hq1]
    rw [div_le_iff₀ (by positivity : 0 < ((q:ℝ)/R)^2)]
    exact (div_le_iff₀' he0).mp (hse.trans (hqR.1.trans hq2))
  have hμ' : |R^2*σ.μ R| ≤ kappaConst .d2 + 1 := by
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp hnear,Sec1.kappaConst_pos .d2,he.2]
  obtain ⟨D⟩ := grid_nonempty_of_dvd .d2 L q hd
  refine ⟨hν,hην,heq,A,D,B,z,σ.μ R,C₂,c,cT,cp,c₀,rfl,rfl,rfl,rfl,hz,
    min_le_left _ _,min_le_right _ _,?_,?_,?_⟩
  · intro m ψ g hg
    exact hload htL hrb (by linarith only [hLR,hS1]) he.2 hg
  · intro K hk hkq ho
    refine ⟨⟨htL,h14,hkq,ho,hr1,hw,hη0,ht,hq1,hscale,A.elliptic.le,A.upper,
      hstop,hT,hc,hB.le,he,hnear,le_rfl,⟨half_pos he0,half_le_self he0.le⟩,
      ⟨he0.le,le_rfl⟩,hbad,hgain⟩,?_⟩
    simpa only [mul_div_cancel_left₀ _ (two_ne_zero : (2:ℝ) ≠ 0)] using
      hbudgetR L q hq hd hbl hqR A rfl rfl rfl rfl D K hk hkq ho
  intro p l ip hp hside
  have hf : Fits R l := by
    rcases hside with rfl | rfl
    · exact ⟨hfit.1,hfit.2.1⟩
    · exact hfit.2.2
  obtain ⟨hl,_,hlR,_⟩ := fits_bounds hr1 hf heq.lower heq.upper
  have h100 : 100*l ≤ q := by
    have hh : 100 ≤ (q:ℝ)/R := by linarith only [hS',hw,hqR.1]
    have h : 100*(l:ℝ) ≤ q := by linarith only [hlR,(le_div_iff₀ hr).mp hh]
    exact_mod_cast h
  have hrate := hrates l q A hf hRq heq.lower heq.upper (σ.μ R) hμ' L (by omega)
  exact ⟨hp,by omega,by omega,hrate.1,hrate.2.1,hrate.2.2,
    htestR σ.n A.s l q hn hl (by omega) hf.1 hf.2 hRq A rfl rfl rfl rfl L htL heq p hp⟩

#print axioms plane_mesh_schedule

section Physical
variable {L p p₁ q n l l₁ : ℕ} [NeZero L] [NeZero p] [NeZero p₁]
    {U μ ν b w τ η v e a₀ : ℝ} {Z : FromZero.Potential .d2 L}
    {f : Ensemble .d2 L} {φ : Recorded .d2 L n}

/-- The physical ensemble in the first case of Lemma 3.1. The mesh is
independent of the state. The charge and energy inputs come from the very
same record, via the number-preserving whole-torus identities. -/
theorem plane_reference
    {K : Cells .d2 L (polaronR .d2 U) w} {W : Window}
    (hp : CellParams L p l) (hp₁ : CellParams L p₁ l₁)
    (hk : OneDrop.dyadic K.k) (hkq : K.k ∣ q) (ho : K.offset = 0)
    (hs : l = smallCellSide2D (polaronR .d2 U))
    (hs' : l₁ = largeCellSide2D (polaronR .d2 U) (1/100) w)
    (hw : alphaMin2D ≤ W.α) (hδ : W.δ = 1/16)
    (hr : f.RecordedBy φ)
    (hm : PlaneMesh L q W.n W.s (polaronR .d2 U) (4*b) w η v τ e)
    (hf : Dense.Physical Z U μ (4*b) a₀ e f)
    {g : TJConf (V .d2 L) → ℝ} (hg : IsLocalGauge (torusGraph 2 L) g)
    {a : V .d2 L → Occupation .d2 L → ℝ} (hsg : ∀ t, Spin.shiftSigns (d := .d2) t (a t)) :
    ReferencePrices p p₁ l l₁ q W K τ η (12*b) v v
      (fun t => projectedFamily (movedRecord (numbered φ) (hsg t)) g) := by
  have hu : 0 < U := by linarith only [hf.large]
  rw [show 12*b = 3*(4*b) by ring]
  exact plane_reference_at hu hp hp₁ hk hkq ho hs hs' hw hδ hr hm
    ((le_div_iff₀ (FromZero.volume_pos .d2 L hu)).mp hf.lower)
    (Uniform.physical_projected_energy hf hr) hg hsg

private theorem physical_cells {n₀ s : ℕ}
    (hev : IsEvenTorusSize L) (hq : 2 ≤ q) (hτ : 0 < τ)
    (hm : PlaneMesh L q n₀ s (polaronR .d2 U) ν w η v τ e)
    (hf : Dense.Physical Z U μ ν a₀ e f) (hr : f.RecordedBy φ) :
    Torus.CellBounds L n q n₀ s hq (polaronR .d2 U) ν w (2*η) v τ hτ .d2 φ := by
  have hu : 0 < U := by linarith only [hf.large]
  have h := hm.readout hev U hu rfl f n φ hr
    ((le_div_iff₀ (FromZero.volume_pos .d2 L hu)).mp hf.lower)
    (Uniform.physical_projected_energy hf hr)
  dsimp only [Torus.CellBounds]
  intro K hk hd ho p inst hp hl g hg
  obtain ⟨he,_,hx⟩ := h K hk hd ho p hp hl g hg
  refine ⟨he,?_⟩
  intro p₁ inst₁ hp₁ hl₁ W hn hs hα hδ
  exact hx p₁ hp₁ hl₁ W hn hs hα hδ (by rw [hs]; exact hm.2.2.1)

end Physical

#print axioms plane_reference

open OneDrop.Torus

/-- Numbering is also covered by the literal quantifiers of DenseAt.
The minimizing sector, the chemical potential and the window are unchanged. -/
theorem numbered_cell_bounds {d : Dim} {L n r n₀ s q : ℕ} [NeZero L]
    {Z : FromZero.Potential d L} {U ν w η v S η' C C' τ : ℝ} {hτ : 0 < τ}
    {f : Ensemble d L} {φ : Recorded d L r}
    (h : Torus.DenseAt Z U ν w η v S η' C C' τ hτ n₀ s)
    (hn : n ≤ 2 * torusSites d L)
    (hf : Dense.Ground Z U (scaledSlope d U + C / ell d U L) n f)
    (hr : f.RecordedBy φ) (hq : 2 ≤ q) (hdy : OneDrop.dyadic q) (hd : q ∣ L)
    (hsize : (q:ℝ) / polaronR d U ∈ Set.Icc S (2*S)) :
    Torus.CellBounds L _ q n₀ s hq (polaronR d U) ν w η v τ hτ d (numbered φ) := by
  obtain ⟨f',hf',hr',_⟩ := numbered_ground hf hr
  exact ((h _ (Or.inl rfl) n hn f' hf'.1 hf'.2).2.1 rfl).2 q hq hdy hd hsize _ _ hr'

#print axioms numbered_cell_bounds

/-- Prices for the first tilt. Both the minimum coefficient used in
PlaneConditions and the midpoint used in CellBounds are permitted. -/
def GroundPrices {L : ℕ} [NeZero L] (Z : FromZero.Potential .d2 L)
    (U b w η v S C τ : ℝ) (n₀ s : ℕ) : Prop :=
  let R := polaronR .d2 U
  let μ := scaledSlope .d2 U + C / ell .d2 U L
  ∀ m : ℕ, m ≤ 2 * torusSites .d2 L → ∀ f : Ensemble .d2 L, Dense.Ground Z U μ m f →
  ∀ q : ℕ, 2 ≤ q → OneDrop.dyadic q → q ∣ L → (q:ℝ) / R ∈ Set.Icc S (2*S) →
  ∀ n : ℕ, ∀ φ : Recorded .d2 L n, f.RecordedBy φ →
  ∀ (p p₁ l l₁ : ℕ) [NeZero p] [NeZero p₁],
    CellParams L p l → CellParams L p₁ l₁ →
    l = smallCellSide2D R → l₁ = largeCellSide2D R (1/100) w →
  ∀ K : Cells .d2 L R w, OneDrop.dyadic K.k → K.k ∣ q → K.offset = 0 →
  ∀ W : Window, W.n = n₀ → W.s = s → alphaMin2D ≤ W.α → W.δ = 1/16 →
  ∀ g : TJConf (V .d2 L) → ℝ, IsLocalGauge (torusGraph 2 L) g →
  ∀ a : V .d2 L → Occupation .d2 L → ℝ, ∀ hsg : ∀ t, Spin.shiftSigns (d := .d2) t (a t),
    ReferencePrices p p₁ l l₁ q W K τ η (12*b) v v
      (fun t => projectedFamily (movedRecord (numbered φ) (hsg t)) g)

set_option maxHeartbeats 3200000 in
/-- Lemma 3.1 on the plane, strengthened at the first tilt. No trial state,
readout, mesh, energy, density or price hypothesis is imposed on the ground
state. Choose the scales once for both conclusions, before U and L. -/
theorem plane_reference_ground {b : ℝ} (hb : 4*b ∈ Set.Ioc (0:ℝ) (1/16)) :
    ∃ C C' η₁ : ℝ, 0 < C ∧ 0 < C' ∧ 0 < η₁ ∧
    ∀ w ≥ (8:ℝ), ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η ∈ Set.Ioc (0:ℝ) η₀,
    ∀ v : ℝ, 0 < v → ∃ S₀ : ℝ, 1000*w ≤ S₀ ∧
    ∀ S ≥ S₀, ∀ η' ∈ Set.Ioc (0:ℝ) η₁, ∃ N : ℕ, 1 ≤ N ∧ ∀ n₀ ≥ N,
    ∃ τMax : ℝ, 0 < τMax ∧ ∀ τ : ℝ, ∀ hτ : 0 < τ, τ ≤ τMax →
    ∃ σ : OneDrop.Transfer.Scales .d2, σ.n = n₀ ∧ OneDrop.Windows.Chosen σ ∧
    ∃ R₀ l₀ : ℝ, 1 ≤ R₀ ∧ 16*S ≤ l₀ ∧
      OnTori .d2 (FromZero.setupFor .d2) R₀ l₀ fun U L [NeZero L] Z =>
        Torus.DenseAt Z U (4*b) w (2*η) v S η' C C' τ hτ n₀ (σ.s (polaronR .d2 U)) ∧
        GroundPrices Z U b w η v S C τ n₀ (σ.s (polaronR .d2 U)) := by
  obtain ⟨C₁,h₁⟩ := Clearing.constants .d2
  obtain ⟨C,C',η₁,hC,hC',hη₁,pressure⟩ :=
    Dense.pressure_law h₁ hb (Patchwork.trial_slope .d2 _ hb)
  refine ⟨C,C',η₁,hC,hC',hη₁,?_⟩
  intro w hw
  obtain ⟨η₀,hη₀,pick⟩ := plane_mesh_schedule hb.1 hw
  refine ⟨η₀,hη₀,?_⟩
  intro η hη v hv
  obtain ⟨S₀,hS₀,select⟩ := pick η hη v hv
  refine ⟨S₀,hS₀,?_⟩
  intro S hS η' hη'
  obtain ⟨u,l,hp⟩ := pressure η' hη'
  obtain ⟨N,hN,choose⟩ := select S hS
  refine ⟨N,hN,?_⟩
  intro n₀ hn
  obtain ⟨τMax,hτMax,act⟩ := choose n₀ hn
  refine ⟨τMax,hτMax,?_⟩
  intro τ hτ ht
  obtain ⟨σ,hσ,hchosen,e,R₀,l₀,he,hR₀,hl₀,ready⟩ := act τ hτ ht
  obtain ⟨lp,_,hphys⟩ := Dense.full_interval_physical .d2 hb hC he
  obtain ⟨u₁,phys⟩ := eventually_atTop.mp hphys
  obtain ⟨u₂,havail⟩ := eventually_atTop.mp (FromZero.setup_available .d2)
  refine ⟨σ,hσ,hchosen,max R₀ (max u (max u₁ u₂)),max l₀ (max l lp),
    hR₀.trans (le_max_left _ _),hl₀.trans (le_max_left _ _),?_⟩
  intro U hu hR
  obtain ⟨hr,hr'⟩ := max_le_iff.mp hR
  have hu' := hr'.trans (Pairs.GridPlan.radius_to_U .d2 hu (hR₀.trans hr))
  simp only [max_le_iff] at hu'
  refine ⟨havail U hu'.2.2,?_⟩
  intro L inst hL hl Z hz
  simp only [max_le_iff] at hl
  have pay := hp U hu'.1 L hL hl.2.1 Z hz
  have tests := ready _ hr L hL hl.1
  let μ := scaledSlope .d2 U + C / ell .d2 U L
  have physical (m : ℕ) (hm : m ≤ 2 * torusSites .d2 L) (f : Ensemble .d2 L)
      (hf : Dense.Ground Z U μ m f) :
      Dense.Physical Z U μ (4*b) (4*b + min (4*b) e) e f := by
    obtain ⟨hden,hpos,_⟩ := pay μ (Or.inl rfl) m hm f hf
    exact phys U hu'.2.1 L hl.2.2 Z hz hpos.le m f hf hden
  constructor
  · intro m' hm' op E p m hm f hf hg
    obtain ⟨hden,_,hfirst,hsecond⟩ := pay m' hm' m hm f ⟨hf,hg⟩
    refine ⟨hden,?_,hsecond⟩
    intro h
    refine ⟨hfirst h,?_⟩
    have hf' : Dense.Ground Z U μ m f := by rw [show μ = m' from h.symm]; exact ⟨hf,hg⟩
    intro q hq _ hd hqR r φ hr'
    exact physical_cells (plane_even hL) hq hτ (tests q hq hd hqR) (physical m hm f hf') hr'
  · intro m hm f hf q hq _ hd hqR n φ hr' p p₁ l l₁ ip ip₁ hp hp₁ hs hs'
      K hk hkq ho W hn' hstep hw' hδ g hg a hsg
    have hmesh := tests q hq hd hqR
    rw [← hn', ← hstep] at hmesh
    exact plane_reference hp hp₁ hk hkq ho hs hs' hw' hδ hr' hmesh (physical m hm f hf) hg hsg

end OneDrop.Boundary

#print axioms OneDrop.Boundary.plane_reference_ground
