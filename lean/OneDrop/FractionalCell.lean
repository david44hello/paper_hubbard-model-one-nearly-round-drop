-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Version 0.10. Fractional-state form of the cube comparison in the continuum lower bound.
module

public import RoundDrop.BlowupShell
public import OneDrop.Confined

@[expose] public section
noncomputable section
namespace OneDrop.Fractional

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff
open Metric RoundDrop RoundDrop.Blowup

variable {d : Dim}

def scaledPoint (j : ℕ) (b x : Space d) := (stretch d j)⁻¹ • (x - b)

def phaseAt (j : ℕ) (v : Orbitals d) (b : Space d) :=
  (fun x => stretch d j • x + b) ⁻¹' v.occupied

def tested (j : ℕ) (v : Orbitals d) (z : Space d) (f : Space d → ℝ) :=
  v.localEnergy (fun x => f (scaledPoint j z x)) / surfaceScale d j

def Convergence (p : LimitData d) (N : ℕ → ℕ) (v : ℕ → Orbitals d)
    (b : ℕ → Space d) : Prop :=
  Tendsto (fun i => volume (symmDiff (phaseAt (N i) (v i) (b i)) p.E)) atTop (𝓝 0) ∧
  vague (fun i => pushed (v i).D₁ (b i) (N i)) p.μ₁ ∧
  vague (fun i => pushed (v i).D₂ (b i) (N i)) p.μ₂ ∧
  ∀ f : Space d → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
    Tendsto (fun i => tested (N i) (v i) (b i) f) atTop (𝓝 (p.action f))

/- The following uses the geometry of G's shifted cubes. The radius
average now applies to every state with the displayed integrability
and defect bounds. No assumption of unit occupations enters. -/
section
variable {j : ℕ} {Q : Window d} {b y : Space d} {δ w t : ℝ}

def slab (Q : Window d) (δ : ℝ) :=
  {x | ∀ i, |Q.coord x i| ≤ if i = firstAxis d then δ^2 * Q.s else Q.s}

lemma slab_volume (Q : Window d) (hs : 0 < Q.s) (δ : ℝ) :
    volume (slab Q δ) = ENNReal.ofReal ((2 * δ^2 * Q.s) * (2*Q.s)^(d.toNat-1)) := by
  let a (i : Fin d.toNat) := if i = firstAxis d then δ^2 * Q.s else Q.s
  let J (i : Fin d.toNat) := Set.Icc (-a i) (a i)
  have hc : MeasurePreserving Q.coord volume volume :=
    Q.U.symm.measurePreserving.comp (measurePreserving_sub_right volume Q.z)
  have h := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp
    (Fin d.toNat)).comp hc
  have he : slab Q δ = ((MeasurableEquiv.toLp 2 (Fin d.toNat → ℝ)).symm ∘ Q.coord) ⁻¹'
      (Set.univ.pi J) := by
    ext x
    simp only [Set.mem_preimage, Function.comp_apply, Set.mem_univ_pi, J, Set.mem_Icc]
    exact forall_congr' fun i => abs_le
  have hr : ∀ i ∈ Finset.univ.erase (firstAxis d), volume (J i) = ENNReal.ofReal (2*Q.s) := by
    intro i hi
    simp [J, a, Finset.ne_of_mem_erase hi, Real.volume_Icc, two_mul]
  rw [he, ← Measure.map_apply h.measurable (MeasurableSet.univ_pi fun _ => measurableSet_Icc),
    h.map_eq, volume_pi_pi, ← Finset.mul_prod_erase _ _ (Finset.mem_univ (firstAxis d)),
    Finset.prod_congr rfl hr, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, Fintype.card_fin, ← ENNReal.ofReal_pow (by positivity : 0 ≤ 2*Q.s),
    ENNReal.ofReal_mul (by positivity)]
  simp [a, Real.volume_Icc, show 2 * δ^2 * Q.s = δ^2 * Q.s + δ^2 * Q.s by ring]

def drift (d : Dim) (e : Exterior) (δ s : ℝ) :=
  if e = .half then 8*δ^2*s^d.toNat else 0

/-- In physical coordinates the center moves with the mollifier. -/
def moved (Q : Window d) (j : ℕ) (b y : Space d) : Window d :=
  ⟨stretch d j • (Q.z + y) + b, Q.U, 0⟩

def SmallShift (Q : Window d) (δ : ℝ) (y : Space d) : Prop :=
  ∀ i, |Q.U.symm y i| ≤ δ^2 * Q.s

lemma moved_coord (hj : 1 ≤ j) (Q : Window d) (b y x : Space d) (t : ℝ) (i : Fin d.toNat) :
    (resize (moved Q j b y) t).coord x i =
      stretch d j * (Q.coord (scaledPoint j b x) i - Q.U.symm y i) := by
  have he : x - (stretch d j • (Q.z + y) + b) =
      stretch d j • ((scaledPoint j b x - Q.z) - y) := by
    rw [scaledPoint, smul_sub, smul_sub, smul_inv_smul₀ (stretch_pos d hj).ne', smul_add]
    abel
  simp only [Window.coord, resize, moved, he, map_smul, map_sub, PiLp.smul_apply, PiLp.sub_apply,
    smul_eq_mul]

/-- The shifted band is in the original cube and the half-space can
only change sign inside the transverse slab of width 2δ²s. -/
lemma band_location (hj : 1 ≤ j) (hs : 0 < Q.s) (hδ : 0 < δ) (hδ' : δ ≤ 1/8)
    (hy : SmallShift Q δ y) (ht : t < (1-δ)*Q.s*stretch d j)
    {x : Space d} (hx : x ∈ (resize (moved Q j b y) t).band w) :
    scaledPoint j b x ∈ box Q ∧ ∀ e : Exterior,
      scaledPoint j b x ∉ (if e = .half then slab Q δ else ∅) →
      (x ∈ (resize (moved Q j b y) t).target e ↔ scaledPoint j b x ∈ Q.target e) := by
  have hL := stretch_pos d hj
  let z := scaledPoint j b x
  have hz : z ∈ box Q := by
    intro i
    have hh := (coord_le_rad (moved Q j b y) x i).trans_lt
      (show rad (moved Q j b y) x < t from sub_pos.mp hx.1)
    change |(resize (moved Q j b y) t).coord x i| < t at hh
    rw [moved_coord hj, abs_mul, abs_of_pos hL] at hh
    have h' := (mul_lt_mul_iff_right₀ hL).mp ((hh.trans ht).trans_eq (mul_comm _ _))
    have ha := mul_le_mul_of_nonneg_right (show δ^2 ≤ δ by nlinarith) hs.le
    change |Q.coord z i| < Q.s
    linarith [abs_sub_abs_le_abs_sub (Q.coord z i) (Q.U.symm y i), hy i]
  refine ⟨hz, ?_⟩
  intro e h
  cases e with
  | full => simp [Window.target]
  | empty => simp [Window.target]
  | half =>
    have hfar : δ^2 * Q.s < |Q.coord z (firstAxis d)| := by
      by_contra! hn
      apply h
      rw [ite_eq_left rfl]
      intro i
      by_cases hi : i = firstAxis d
      · subst i
        rw [ite_eq_left rfl]
        exact hn
      simpa only [ite_eq_right hi] using (hz i).le
    have hm (a : ℝ) : stretch d j * a < 0 ↔ a < 0 := by
      simpa using (show stretch d j * a < stretch d j * 0 ↔ a < 0 from mul_lt_mul_iff_right₀ hL)
    simp only [Window.target, Set.mem_ofPred_eq, Window.height, moved_coord hj, hm]
    have hp := abs_le.mp (hy (firstAxis d))
    change Q.coord z (firstAxis d) - Q.U.symm y (firstAxis d) < 0 ↔ Q.coord z (firstAxis d) < 0
    rcases lt_abs.mp hfar with h' | h' <;> constructor <;> intro h'' <;> linarith

end

section
variable {j : ℕ} {Q : Window d} {b y : Space d} {δ w t : ℝ} {F : Orbitals d}

def zone (p : LimitData d) (Q : Window d) (e : Exterior) (δ : ℝ)
    (P : Set (Space d)) :=
  ((box Q ∩ symmDiff P p.E) ∪ (box Q ∩ symmDiff p.E (Q.target e))) ∪
    (if e = .half then slab Q δ else ∅)

lemma zone_bound (p : LimitData d) (hs : 0 < Q.s) (e : Exterior) (δ : ℝ)
    (P : Set (Space d)) (hP : volume (symmDiff P p.E) ≠ ⊤) :
    volume (zone p Q e δ P) ≠ ⊤ ∧
    volume.real (zone p Q e δ P) ≤ volume.real (symmDiff P p.E) +
      errorVol p Q e + drift d e δ Q.s := by
  have hf : volume (box Q) ≠ ⊤ :=
    measure_ne_top_of_subset (box_outer Q hs) measure_closedBall_lt_top.ne
  have hh : volume (if e = .half then slab Q δ else ∅) ≠ ⊤ ∧
      volume.real (if e = .half then slab Q δ else ∅) ≤ drift d e δ Q.s := by
    unfold drift
    split
    · rw [measureReal_def, slab_volume Q hs]
      refine ⟨ENNReal.ofReal_ne_top, ?_⟩
      rw [ENNReal.toReal_ofReal (by positivity)]
      cases d <;> norm_num [Dim.toNat] <;> nlinarith [mul_nonneg (sq_nonneg δ) (sq_nonneg Q.s)]
    · simp
  unfold zone
  constructor
  · exact (measure_union_lt_top (measure_union_lt_top
      (measure_mono Set.inter_subset_left |>.trans_lt hf.lt_top)
      (measure_mono Set.inter_subset_left |>.trans_lt hf.lt_top)) hh.1.lt_top).ne
  exact (measureReal_union_le _ _).trans (add_le_add ((measureReal_union_le _ _).trans
    (add_le_add (measureReal_mono Set.inter_subset_right hP) le_rfl)) hh.2)

lemma physical_volume (hj : 1 ≤ j) (b : Space d) (A : Set (Space d)) :
    volume (scaledPoint j b ⁻¹' A) =
      ENNReal.ofReal (stretch d j * surfaceScale d j) * volume A := by
  have hr := stretch_pos d hj
  have he : scaledPoint j b ⁻¹' A = (fun x => x + -b) ⁻¹'
      ((fun x => (stretch d j)⁻¹ • x) ⁻¹' A) := by
    ext x
    simp only [Set.mem_preimage, scaledPoint, sub_eq_add_neg]
  rw [he, measure_preimage_add_right, Measure.addHaar_preimage_smul volume (inv_ne_zero hr.ne'),
    finrank_euclideanSpace_fin, inv_pow, inv_inv, abs_of_pos (pow_pos hr _),
    ← stretch_power, ← pow_succ', show d.toNat - 1 + 1 = d.toNat by cases d <;> decide]

lemma in_zone (p : LimitData d) (e : Exterior) (hj : 1 ≤ j) (hs : 0 < Q.s)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/8) (hy : SmallShift Q δ y)
    (ht : t < (1-δ)*Q.s*stretch d j) :
    (resize (moved Q j b y) t).band w ∩
      symmDiff F.occupied ((resize (moved Q j b y) t).target e) ⊆
      scaledPoint j b ⁻¹' zone p Q e δ (phaseAt j F b) := by
  rintro x ⟨hx,hd⟩
  obtain ⟨hbox,he⟩ := band_location hj hs hδ hδ' hy ht hx
  by_cases h : scaledPoint j b x ∈ (if e = .half then slab Q δ else ∅)
  · exact Or.inr h
  have hP : scaledPoint j b x ∈ phaseAt j F b ↔ x ∈ F.occupied := by
    change stretch d j • ((stretch d j)⁻¹ • (x-b)) + b ∈ F.occupied ↔ _
    rw [smul_inv_smul₀ (stretch_pos d hj).ne', sub_add_cancel]
  have htarget := he e h
  left
  simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_symmDiff, hP, hbox, ← htarget]
  rw [Set.mem_symmDiff] at hd
  tauto

/-- One integrable envelope for the discrepancy in every band sampled
at the given shift. Passing to the measurable hull avoids any choice of
pointwise representatives of the scaled phases. -/
theorem discrepancy_envelope (p : LimitData d) (e : Exterior) (hj : 1 ≤ j)
    (hs : 0 < Q.s) (hδ : 0 < δ) (hδ' : δ ≤ 1/8) (hy : SmallShift Q δ y)
    (w : ℝ) (hP : volume (symmDiff (phaseAt j F b) p.E) ≠ ⊤) :
    ∃ g : Space d → ℝ, Integrable g volume ∧ 0 ≤ᵐ[volume] g ∧
      (∫ x, g x) ≤ stretch d j * surfaceScale d j *
        (volume.real (symmDiff (phaseAt j F b) p.E) + errorVol p Q e + drift d e δ Q.s) ∧
      ∀ t < (1-δ)*Q.s*stretch d j,
        let T := resize (moved Q j b y) t
        volume.real (T.band w ∩ symmDiff F.occupied (T.target e)) ≤
          shell (moved Q j b y) 0 (4*w) g t := by
  let Z := zone p Q e δ (phaseAt j F b)
  let A := toMeasurable volume (scaledPoint j b ⁻¹' Z)
  have hA : MeasurableSet A := measurableSet_toMeasurable _ _
  obtain ⟨hz,hv⟩ := zone_bound p hs e δ _ hP
  have ha : volume A ≠ ⊤ := by
    unfold A
    rw [measure_toMeasurable, physical_volume hj]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hz
  let g := A.indicator (fun _ => (1:ℝ))
  have hi : Integrable g volume :=
    (integrable_indicator_iff hA).mpr (integrableOn_const ha)
  have hn : 0 ≤ᵐ[volume] g := ae_of_all _ fun x => by
    change (0:ℝ) ≤ A.indicator _ x
    by_cases h : x ∈ A <;> simp [h]
  refine ⟨g,hi,hn,?_,?_⟩
  · unfold g
    rw [integral_indicator_const _ hA, smul_eq_mul, mul_one, measureReal_def]
    unfold A
    have hL := stretch_pos d hj
    have hS := scale_pos d hj
    rw [measure_toMeasurable, physical_volume hj, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity)]
    exact mul_le_mul_of_nonneg_left hv (by positivity)
  intro t ht T
  have hsub : T.band w ∩ symmDiff F.occupied (T.target e) ⊆ A ∩ T.band w :=
    Set.subset_inter ((in_zone p e hj hs hδ hδ' hy ht).trans (subset_toMeasurable _ _))
      Set.inter_subset_left
  have hm : (∫ x in T.band w, g x) = volume.real (A ∩ T.band w) := by
    unfold g
    rw [integral_indicator_const _ hA, smul_eq_mul, mul_one,
      measureReal_restrict_apply hA]
  exact (measureReal_mono hsub (measure_ne_top_of_subset Set.inter_subset_left ha)).trans
    (hm.symm.trans_le (shell_majorant _ hi hn fun _ hx => band_visible hx))

end

section
def start (s δ L : ℝ) := (1-2*δ)*s*L
def stop (s δ L : ℝ) := (1-δ)*s*L
def radii (s δ L : ℝ) := Set.Ioo (start s δ L) (stop s δ L)

lemma radii_volume {s δ L : ℝ} (hs : 0 < s) (hδ : 0 < δ) (hL : 0 < L) :
    volume.real (radii s δ L) = δ*s*L := by
  have h : stop s δ L - start s δ L = δ*s*L := by unfold start stop; ring
  exact (Real.volume_real_Ioo_of_le (sub_nonneg.mp (h.symm ▸ (by positivity : 0 ≤ δ*s*L)))).trans h

/-- Radius integration of the two penalties, including cancellation
of the factor 1/w against the overlap length 4w. -/
private lemma integrate_prices {l u G A w r B C : ℝ} (Q : Window d) (hw : 0 < w)
    (hr : 0 < r) (hB : 0 < B) (hC : 0 < C)
    {g h : Space d → ℝ} (gi : Integrable g volume) (gp : 0 ≤ᵐ[volume] g)
    (hi : Integrable h volume) (hp : 0 ≤ᵐ[volume] h)
    {f : ℝ → ℝ} (fi : IntegrableOn f (Set.Ioo l u) volume)
    (hf : ∀ t ∈ Set.Ioo l u, G ≤ f t + C * (A +
      shell Q 0 (4*w) g t / w + B * shell Q (-2*r) (4*w+2*r) h t)) :
    volume.real (Set.Ioo l u) * G ≤ (∫ t in Set.Ioo l u, f t) +
      C * (volume.real (Set.Ioo l u)*A + 4 * (∫ x, g x) +
        B * ((4*w+4*r) * ∫ x, h x)) := by
  obtain ⟨g₁,g₂⟩ := shell_average Q l u (by positivity : 0 ≤ 4*w) gi gp
  obtain ⟨h₁,h₂⟩ := shell_average Q l u (by linarith : -2*r ≤ 4*w+2*r) hi hp
  have hm : volume (Set.Ioo l u) ≠ ⊤ := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top
  have hA := integrableOn_const (C := A) hm
  have h₃ := Integrable.div_const g₁ w
  have h₄ := Integrable.const_mul h₁ B
  have hu := setIntegral_mono_on (integrableOn_const (C := G) hm)
    (fi.add (Integrable.const_mul ((hA.add h₃).add h₄) C)) measurableSet_Ioo hf
  rw [setIntegral_const, smul_eq_mul, integral_add' fi
    (Integrable.const_mul ((hA.add h₃).add h₄) C), integral_const_mul] at hu
  simp only [Pi.add_apply] at hu
  have hsum : IntegrableOn (fun t => A + shell Q 0 (4*w) g t / w) (Set.Ioo l u) volume :=
    hA.add h₃
  rw [integral_add hsum h₄, integral_add hA h₃, integral_const_mul, integral_div,
    setIntegral_const, smul_eq_mul] at hu
  apply hu.trans
  simp only [sub_zero] at g₂
  rw [show 4*w+2*r - -2*r = 4*w+4*r by ring] at h₂
  have hg : (∫ t in Set.Ioo l u, shell Q 0 (4*w) g t) / w ≤ 4 * ∫ x, g x := by
    rw [div_le_iff₀ hw]
    exact g₂.trans_eq (by ring)
  gcongr

def sampled (v : Orbitals d) (θ : RoundDrop.Cutoff) (Q : Window d) (w t : ℝ) :=
  v.cutoffEnergy ((resize Q t).cut θ w)

lemma expected_floor (hσ : 0 ≤ sigma d) (Q : Window d) (e : Exterior)
    {j : ℕ} (hj : 1 ≤ j) {s δ t : ℝ} (hs : 0 < s) (hd : δ ≤ 1/8)
    (ht : t ∈ radii s δ (stretch d j)) :
    gain d e 0 δ s * surfaceScale d j ≤ (resize Q t).expected e := by
  unfold gain Window.expected
  split
  · simp only [faceRate, zero_mul, sub_zero, resize]
    rw [← stretch_power, mul_assoc, mul_assoc, ← mul_pow, ← mul_pow]
    apply mul_le_mul_of_nonneg_left _ hσ
    apply pow_le_pow_left₀
    · have h := stretch_pos d hj
      have : 0 ≤ 1-2*δ := by linarith
      positivity
    · have ht' : (1-2*δ)*s*stretch d j < t := ht.1
      linarith
  · simp

private lemma normalize_prices {L S w δ s G A T C B r V M : ℝ}
    (hL : 0 < L) (hS : 0 < S) (hw : 0 < w) (hd : 0 < δ) (hs : 0 < s)
    (h : δ*s*L*(G*S) ≤ δ*s*L*(T*S) +
      C*(δ*s*L*(A*S/w) + 4*(L*S*V) + B*((4*w+4*r)*(M*S)))) :
    G ≤ T + C*(A/w + 4/(δ*s)*V + (B*(4*w+4*r)*M/(δ*s))/L) := by
  apply le_of_mul_le_mul_left _ (show 0 < δ*s*L*S by positivity)
  calc
    _ = δ*s*L*(G*S) := by ring
    _ ≤ _ := h
    _ = _ := by field_simp


/-- One application of the physical cell inequality averaged over radii.
The last error vanishes at fixed w,B,r. The phase term has no w left. -/
theorem radius_average (hσ : 0 ≤ sigma d) (p : LimitData d)
    (Q : Window d) (e : Exterior) (θ : RoundDrop.Cutoff) {j : ℕ} {F : Orbitals d}
    {w δ C B r M T : ℝ} {b y : Space d}
    (hj : 1 ≤ j) (hw : 0 < w) (hs : 0 < Q.s) (hδ : 0 < δ) (hd : δ ≤ 1/8)
    (hC : 0 < C) (hB : 0 < B) (hr : 0 < r)
    (hy : SmallShift Q δ y) (hP : volume (symmDiff (phaseAt j F b) p.E) ≠ ⊤)
    (hi : Integrable F.defects volume) (hp : 0 ≤ᵐ[volume] F.defects)
    (hM : F.defect Set.univ ≤ M * surfaceScale d j)
    (cell : ∀ t ∈ radii Q.s δ (stretch d j),
      let L := resize (moved Q j b y) t
      L.expected e - C * L.fee e F w B r ≤ F.cutoffEnergy (L.cut θ w))
    (fi : IntegrableOn (sampled F θ (moved Q j b y) w)
      (radii Q.s δ (stretch d j)) volume)
    (hu : (∫ t in radii Q.s δ (stretch d j), sampled F θ (moved Q j b y) w t) ≤
      δ*Q.s*stretch d j * (T * surfaceScale d j)) :
    gain d e 0 δ Q.s ≤ T + C * (Q.s^(d.toNat-1)/w +
      4/(δ*Q.s) * (volume.real (symmDiff (phaseAt j F b) p.E) + errorVol p Q e +
        drift d e δ Q.s) + (B*(4*w+4*r)*M/(δ*Q.s))/stretch d j) := by
  obtain ⟨g,gi,gp,gV,hg⟩ := discrepancy_envelope p e hj hs hδ hd hy w hP
  let P := moved Q j b y
  let S := surfaceScale d j
  have hL := stretch_pos d hj
  have hS := scale_pos d hj
  have ha : ∀ t ∈ radii Q.s δ (stretch d j), gain d e 0 δ Q.s * surfaceScale d j ≤
      sampled F θ P w t +
      C * (Q.s^(d.toNat-1)*S/w + shell P 0 (4*w) g t / w +
        B * shell P (-2*r) (4*w+2*r) F.defects t) := by
    intro t ht
    have hex := expected_floor hσ P e hj hs hd ht
    apply hex.trans
    apply (sub_le_iff_le_add.mp (cell t ht)).trans
    apply add_le_add le_rfl
    apply mul_le_mul_of_nonneg_left _ hC.le
    unfold Window.fee
    refine add_le_add (add_le_add ?_ ?_) ?_
    · apply div_le_div_of_nonneg_right _ hw.le
      change t^(d.toNat-1) ≤ Q.s^(d.toNat-1)*surfaceScale d j
      rw [← stretch_power, ← mul_pow]
      have hl : (1-2*δ)*Q.s*stretch d j < t := ht.1
      have hh : t < (1-δ)*Q.s*stretch d j := ht.2
      have hbase : 0 < 1-2*δ := by linarith
      have ht0 : 0 ≤ t := (show 0 < (1-2*δ)*Q.s*stretch d j by positivity).le.trans hl.le
      apply pow_le_pow_left₀ ht0
      linarith [mul_pos (mul_pos hδ hs) hL]
    · exact div_le_div_of_nonneg_right (hg t ht.2) hw.le
    · exact mul_le_mul_of_nonneg_left (thick_fee P _ w t hr hi hp) hB.le
  have h := integrate_prices P hw hr hB hC gi gp hi hp fi ha
  change volume.real (radii Q.s δ (stretch d j)) * _ ≤ _ +
    C * (volume.real (radii Q.s δ (stretch d j))*_ + _ + _) at h
  rw [radii_volume hs hδ hL] at h
  rw [Orbitals.defect, setIntegral_univ] at hM
  apply normalize_prices hL hS hw hδ hs
  exact h.trans (add_le_add hu (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left gV (by norm_num)))
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hM (by positivity)) hB.le)) hC.le))

end

variable {N : ℕ → ℕ} {F : ℕ → Orbitals d} {b : ℕ → Space d}
  {p : LimitData d} {θ : RoundDrop.Cutoff} {C₀ M : ℝ}

/-- Open comparison in Step 2. Integrate in physical radii. It suffices
to find one small translation with at most the smoothed average cost.
The same smooth test must work for every width. The constant K may
depend on this fixed macroscopic cube and smoothing parameter.

This concerns localization and smoothing only. It involves no choice
of exterior, surface tension, limit measures or lower estimate. -/
def AverageComparison (θ : RoundDrop.Cutoff) (N : ℕ → ℕ)
    (F : ℕ → Orbitals d) (b : ℕ → Space d) : Prop :=
  ∀ Q : Window d, 0 < Q.s → ∀ δ : ℝ, 0 < δ → δ ≤ 1/8 →
    ∃ (f : Space d → ℝ) (K : ℝ), Plateau Q f ∧ ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
      ∀ w : ℝ, 1 ≤ w → ∀ᶠ i in atTop, ∃ y : Space d, SmallShift Q δ y ∧
        let h := sampled (F i) θ (moved Q (N i) (b i) y) w
        let J := radii Q.s δ (stretch d (N i))
        IntegrableOn h J volume ∧ (∫ t in J, h t) ≤
          δ*Q.s*stretch d (N i) * ((tested (N i) (F i) (b i) f + K/w) * surfaceScale d (N i))

private lemma absorb_drift (d : Dim) (e : Exterior) {C δ s : ℝ} (hC : 0 < C)
    (hδ : 0 < δ) (hs : 0 < s) {V A : ℝ} (hv : 0 ≤ V)
    (h : gain d e 0 δ s ≤ A + C * (4/(δ*s) * (V + drift d e δ s))) :
    gain d e (32*C) δ s - 32*C/(δ*s) * V ≤ A := by
  have hpos : 0 ≤ C * V / (δ*s) := by positivity
  by_cases he : e = .half
  · have hcancel : C * (4/(δ*s) * drift d e δ s) =
        32*C*δ*s^(d.toNat-1) := by
      rw [drift, ite_eq_left he]
      have hp : s ^ d.toNat = s^(d.toNat-1) * s := by
        rw [← pow_succ, show d.toNat-1+1 = d.toNat by cases d <;> decide]
      rw [hp]
      field_simp
      norm_num
    simp only [gain, ite_eq_left he, faceRate, zero_mul, sub_zero] at h ⊢
    simp only [div_eq_mul_inv] at h hpos hcancel ⊢
    linarith only [h,hcancel,hpos]
  · simp only [gain, drift, ite_eq_right he, add_zero] at h ⊢
    simp only [div_eq_mul_inv] at h hpos ⊢
    linarith only [h,hpos]

private lemma large_start {s δ : ℝ} (hs : 0 < s) (hd : δ ≤ 1/8)
    (ht : Tendsto N atTop atTop) :
    Tendsto (fun i => start s δ (stretch d (N i))) atTop atTop :=
  ((stretch_large d).comp ht).const_mul_atTop (mul_pos (by linarith : 0 < 1-2*δ) hs)

/-- End of Step 2. First take the limit in the sequence of localized states
at each fixed w, then let w tend to infinity. In particular, none of
the width-dependent constants of the joining lemma need uniform bounds. -/
theorem cubes_of_comparison (hσ : 0 ≤ sigma d) (hcell : CubeBound d)
    (ht : Tendsto N atTop atTop) (hn : ∀ i, 1 ≤ N i)
    (hc : Convergence p N F b)
    (h₀ : 0 < C₀) (hreg : ∀ i, Controlled (F i) C₀)
    (hi : ∀ i, Integrable (F i).defects volume ∧
      (∀ᵐ x ∂volume, 0 ≤ (F i).defects x))
    (hm : ∀ i, (F i).defect Set.univ ≤ M * surfaceScale d (N i))
    (ha : AverageComparison θ N F b) : Cubes p := by
  obtain ⟨C,hC,hw⟩ := hcell θ C₀ h₀
  refine ⟨32*C,by positivity,?_⟩
  intro Q hs δ hδ hd e
  obtain ⟨f,K,hf,hf',hcompact,hav⟩ := ha Q hs δ hδ hd
  refine ⟨f,hf,?_⟩
  let V := errorVol p Q e + drift d e δ Q.s
  let P (i : ℕ) := symmDiff (phaseAt (N i) (F i) (b i)) p.E
  have hvol : Tendsto (fun i => volume.real (P i)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.toReal_zero, measureReal_def, P] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hc.1
  have hloc : Tendsto (fun i => tested (N i) (F i) (b i) f) atTop (𝓝 (p.action f)) :=
    hc.2.2.2 f hf' hcompact
  have hfixed (w : ℝ) (hw' : 1 ≤ w) :
      gain d e 0 δ Q.s ≤ p.action f + K/w +
        C * (Q.s^(d.toNat-1)/w + 4/(δ*Q.s) * V) := by
    obtain ⟨B,r,s₀,hB,hr,_,hbound⟩ := hw w hw'
    have hl := (large_start (d := d) hs hd ht).eventually (eventually_ge_atTop s₀)
    let D := B*(4*w+4*r)*M/(δ*Q.s)
    have hsmall : Tendsto (fun i => D/stretch d (N i)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop ((stretch_large d).comp ht)
    have hlim := (hloc.add_const (K/w)).add
      ((((hvol.add_const (errorVol p Q e)).add_const (drift d e δ Q.s)).const_mul
        (4/(δ*Q.s)) |>.const_add (Q.s^(d.toNat-1)/w)).add hsmall |>.const_mul C)
    rw [zero_add, add_zero] at hlim
    apply ge_of_tendsto hlim
    filter_upwards [hl, hav w hw', hc.1.eventually_lt_const ENNReal.zero_lt_top]
      with i hlow hav' hP
    obtain ⟨y,hy,hfi,hfa⟩ := hav'
    apply radius_average hσ p Q e θ (hn i) (lt_of_lt_of_le zero_lt_one hw') hs hδ hd
      hC hB hr hy hP.ne (hi i).1 (hi i).2 (hm i) _ hfi hfa
    intro t hmem
    exact hbound _ e _ (hlow.trans hmem.1.le) (hreg i)
  have hK : Tendsto (fun w : ℝ => K/w) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hQ : Tendsto (fun w : ℝ => Q.s^(d.toNat-1)/w) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hlim := (hK.const_add (p.action f)).add
    ((hQ.add_const (4/(δ*Q.s) * V)).const_mul C)
  rw [add_zero, zero_add] at hlim
  apply absorb_drift d e hC hδ hs measureReal_nonneg
  exact ge_of_tendsto hlim ((eventually_ge_atTop 1).mono hfixed)

end OneDrop.Fractional
#print axioms OneDrop.Fractional.cubes_of_comparison
