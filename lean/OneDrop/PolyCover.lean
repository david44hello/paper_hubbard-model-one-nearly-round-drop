-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.ExposedFaces
public import OneDrop.Shell
import Mathlib

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OneDrop.Shell

open Filter Topology MeasureTheory HubbardCoexistence
open HubbardRegion (Space Lattice axis)
open RoundDrop.Faces (Poly)
open scoped Classical ENNReal

variable {d : Dim} {c t D : ℝ}

namespace PolyCover

/-- A strip along the lower face perpendicular to the axis i. -/
private def strip (b : Space d) (c t : ℝ) (i : Fin d.toNat) (k : Lattice d) :
    Set (Space d) :=
  {x | ∀ j : Fin d.toNat,
    let l := b j + c * (k j : ℝ)
    x j ∈ Set.Icc l (l + if j = i then t else c)}

private lemma strip_volume (hc : 0 < c) (ht : 0 < t) (b : Space d)
    (i : Fin d.toNat) (k : Lattice d) :
    volume.real (strip b c t i k) = t * c ^ (d.toNat - 1) := by
  let I := fun j => Set.Icc (b j + c * (k j : ℝ))
    (b j + c * (k j : ℝ) + if j = i then t else c)
  have hm : MeasurableSet (Set.univ.pi I) :=
    MeasurableSet.univ_pi fun _ => measurableSet_Icc
  have hp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d.toNat)
  have he : strip b c t i k =
      (MeasurableEquiv.toLp 2 (Fin d.toNat → ℝ)).symm ⁻¹' (Set.univ.pi I) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_univ_pi]
    rfl
  rw [he, measureReal_def, ← Measure.map_apply hp.measurable hm, hp.map_eq, volume_pi_pi,
    ENNReal.toReal_prod]
  simp only [I, Real.volume_Icc, add_sub_cancel_left]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  simp only [ite_true, ENNReal.toReal_ofReal ht.le]
  congr 1
  calc
    _ = ∏ _j ∈ Finset.univ.erase i, c := by
      refine Finset.prod_congr rfl fun j hj => ?_
      rw [ite_eq_right (Finset.mem_erase.mp hj).1, ENNReal.toReal_ofReal hc.le]
    _ = _ := by simp [Finset.card_erase_of_mem]

/-- Only exposed lower faces can lose volume under a small positive translation.
The cell on the other side of an internal face absorbs the entire strip. -/
private lemma loss_le (hc : 0 < c) (ht : 0 < t) (htc : t ≤ c) (b : Space d)
    (K : Finset (Lattice d)) (i : Fin d.toNat) :
    let O := Cut.gridUnion d c b K
    volume.real (O \ OptimalBalls.translate O (t • axis i)) ≤
      ((Cut.edgeCells K i (-1)).card : ℝ) * (t * c ^ (d.toNat - 1)) := by
  let O := Cut.gridUnion d c b K
  let E := Cut.edgeCells K i (-1)
  let U := ⋃ k ∈ E, strip b c t i k
  have hu : U ⊆ O := by
    refine Set.iUnion₂_subset fun k hk x hx => ⟨k, (Finset.mem_filter.mp hk).1, ?_⟩
    intro j
    have hw : (if j = i then t else c) ≤ c := by
      split
      · exact htc
      · exact le_rfl
    exact Set.Icc_subset_Icc le_rfl (add_le_add le_rfl hw) (hx j)
  have hsub : O \ OptimalBalls.translate O (t • axis i) ⊆ U := by
    rintro x ⟨⟨k, hk, hx⟩, hout⟩
    have hi := hx i
    have hlow : x i ≤ b i + c * (k i : ℝ) + t := by
      by_contra! h
      refine hout ⟨k, hk, ?_⟩
      intro j
      by_cases hj : j = i
      · subst j
        simp [axis]
        constructor <;> linarith only [h, ht, hi.2]
      simpa [axis, EuclideanSpace.single, hj] using hx j
    have hmiss : k + Pi.single i (-1 : ℤ) ∉ K := by
      intro h
      refine hout ⟨_, h, ?_⟩
      intro j
      by_cases hj : j = i
      · subst j
        simp [axis]
        constructor <;> linarith only [hlow, htc, hi.1]
      simpa [axis, EuclideanSpace.single, hj] using hx j
    refine Set.mem_iUnion₂.mpr ⟨k, Finset.mem_filter.mpr ⟨hk, hmiss⟩, ?_⟩
    intro j
    by_cases hj : j = i
    · subst j
      simpa using And.intro hi.1 hlow
    simpa [hj] using hx j
  refine (measureReal_mono hsub (measure_ne_top_of_subset hu
    (Cut.isCompact_gridUnion c b K).measure_lt_top.ne)).trans ?_
  refine (measureReal_biUnion_finset_le E (strip b c t i)).trans_eq ?_
  simp only [strip_volume hc ht, Finset.sum_const, nsmul_eq_mul, E]

/-- The common part of a region and its translate cancels. The two
remainders have equal volume by invariance of Lebesgue measure. -/
private lemma translated_test {O : Set (Space d)} (hO : MeasurableSet O)
    (hv : volume O ≠ ⊤) {ψ : Space d → ℝ} (hψ : Continuous ψ)
    (hb : ∀ x, ‖ψ x‖ ≤ 1) (v : Space d) :
    (∫ x in O, ψ (x + v)) - (∫ x in O, ψ x) ≤
      2 * volume.real (O \ OptimalBalls.translate O v) := by
  let T := OptimalBalls.translate O v
  have hT : MeasurableSet T := (measurable_id.sub_const v) hO
  have ht : volume T = volume O := OptimalBalls.volume_translate O v
  have hi {A : Set (Space d)} (ha : volume A ≠ ⊤) : IntegrableOn ψ A :=
    IntegrableOn.of_bound ha.lt_top hψ.aestronglyMeasurable 1 (.of_forall hb)
  have he : (∫ x in O, ψ (x + v)) = ∫ x in T, ψ x := by
    rw [← integral_indicator hO, ← integral_indicator hT,
      ← integral_add_right_eq_self (T.indicator ψ) v]
    refine integral_congr_ae (.of_forall fun x => ?_)
    have he' : x + v ∈ T ↔ x ∈ O := by
      change x + v - v ∈ O ↔ x ∈ O
      rw [add_sub_cancel_right]
    simp only [Set.indicator, he']
  have diff (A B : Set (Space d)) : A \ (A ∩ B) = A \ B := by
    ext x
    simp only [Set.mem_sdiff, Set.mem_inter_iff]
    tauto
  have hrem (A B : Set (Space d)) (hmA : MeasurableSet A)
      (hA : volume A ≠ ⊤) (hB : MeasurableSet B) :
      (∫ x in A, ψ x) - (∫ x in A ∩ B, ψ x) ∈
        Set.Icc (-volume.real (A \ B)) (volume.real (A \ B)) := by
    have hm : MeasurableSet (A ∩ B) := hmA.inter hB
    rw [← setIntegral_sdiff hm (hi hA) Set.inter_subset_left, diff]
    have hfin : volume (A \ B) ≠ ⊤ := measure_ne_top_of_subset Set.sdiff_subset hA
    have h := norm_setIntegral_le_of_norm_le_const (f := ψ) hfin.lt_top (fun x _ => hb x)
    simp only [Real.norm_eq_abs, one_mul] at h
    exact abs_le.mp h
  have htfin : volume T ≠ ⊤ := by rwa [ht]
  have hvol : volume.real (T \ O) = volume.real (O \ T) := by
    rw [← diff T O, measureReal_sdiff Set.inter_subset_left (hT.inter hO) htfin,
      Set.inter_comm T, ← diff O T, measureReal_sdiff Set.inter_subset_left (hO.inter hT) hv,
      show volume.real T = volume.real O from congrArg ENNReal.toReal ht]
  have h1 := (hrem T O hT htfin hO).2
  have h2 := (hrem O T hO hv hT).1
  rw [hvol, Set.inter_comm T] at h1
  rw [he]
  change _ ≤ 2 * volume.real (O \ T)
  linarith only [h1, h2]

/-- A scalar partial derivative integrated on the grid union is bounded
by twice the area of the exposed lower faces in its direction. -/
private lemma partial_le (hc : 0 < c) (b : Space d) (K : Finset (Lattice d))
    (i : Fin d.toNat) {ψ : Space d → ℝ} (hψ : ContDiff ℝ 1 ψ)
    (hs : HasCompactSupport ψ) (hb : ∀ x, ‖ψ x‖ ≤ 1) :
    (∫ x in Cut.gridUnion d c b K, fderiv ℝ ψ x (axis i)) ≤
      2 * ((Cut.edgeCells K i (-1)).card : ℝ) * c ^ (d.toNat - 1) := by
  let O := Cut.gridUnion d c b K
  let v : Space d := axis i
  let F := fun t : ℝ => ∫ x in O, ψ (x + t • v)
  have hO := Cut.isCompact_gridUnion c b K
  have hv : volume O ≠ ⊤ := hO.measure_lt_top.ne
  have hD : Continuous (fun x => fderiv ℝ ψ x v) :=
    (hψ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  obtain ⟨M, hM⟩ := (hs.fderiv_apply ℝ v).exists_bound_of_continuous hD
  have hcont (s : ℝ) : Continuous (fun x => ψ (x + s • v)) :=
    hψ.continuous.comp (continuous_id.add continuous_const)
  have hder : HasDerivAt F (∫ x in O, fderiv ℝ ψ x v) 0 := by
    have hline (x : Space d) (s : ℝ) : HasDerivAt (fun r : ℝ => x + r • v) v s := by
      simpa only [id_eq, one_smul] using ((hasDerivAt_id s).smul_const v).const_add x
    have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := volume.restrict O) (x₀ := 0) (s := Set.univ) (bound := fun _ => M)
      (F := fun s x => ψ (x + s • v)) (F' := fun s x => fderiv ℝ ψ (x + s • v) v)
      univ_mem (.of_forall fun s => (hcont s).aestronglyMeasurable)
      (IntegrableOn.of_bound hv.lt_top (hcont 0).aestronglyMeasurable 1
        (.of_forall fun x => hb _))
      ((hD.comp (continuous_id.add continuous_const)).aestronglyMeasurable)
      (.of_forall fun x s _ => hM (x + s • v)) (integrableOn_const hv)
      (.of_forall fun x s _ => (hψ.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt
        s (hline x s))).2
    simpa only [zero_smul, add_zero] using h
  apply le_of_tendsto (hasDerivAt_iff_tendsto_slope_left_right.mp hder).2
  filter_upwards [Ioc_mem_nhdsGT hc] with t ht
  rw [slope_def_field, sub_zero, div_le_iff₀ ht.1]
  have hzero : F 0 = ∫ x in O, ψ x := by simp [F]
  rw [hzero]
  refine (translated_test hO.measurableSet hv hψ.continuous hb (t • v)).trans ?_
  refine (mul_le_mul_of_nonneg_left (loss_le hc ht.1 ht.2 b K i)
    (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
  ring

/-- A full mesh translation in each positive coordinate direction detects
enough lost volume to bound the De Giorgi perimeter of a closed grid union. -/
theorem perimeter_le (hc : 0 < c) (b : Space d) (K : Finset (Lattice d)) {M : ℝ}
    (hloss : ∀ i : Fin d.toNat, let O := Cut.gridUnion d c b K
      volume.real (O \ OptimalBalls.translate O (c • axis i)) ≤ M) :
    OptimalBalls.perimeter (Cut.gridUnion d c b K) ≤
      ENNReal.ofReal (d.toNat * (2 * M / c)) := by
  let O := Cut.gridUnion d c b K
  refine iSup_le ?_
  rintro ⟨φ, hφ, hs, hb⟩
  apply ENNReal.ofReal_le_ofReal
  change (∫ x in O, OptimalBalls.divergence φ x) ≤ _
  let f := fun (i : Fin d.toNat) (x : Space d) => φ x i
  have hf (i) : ContDiff ℝ 1 (f i) := contDiff_euclidean.mp hφ i
  have hfs (i) : HasCompactSupport (f i) := hs.comp_left (g := fun v : Space d => v i) rfl
  have he (x : Space d) : OptimalBalls.divergence φ x =
      ∑ i : Fin d.toNat, fderiv ℝ (f i) x (axis i) := by
    unfold OptimalBalls.divergence OptimalBalls.pd
    refine Finset.sum_congr rfl fun i _ => ?_
    have h : HasFDerivAt (f i)
        ((EuclideanSpace.proj i : Space d →L[ℝ] ℝ).comp (fderiv ℝ φ x)) x :=
      (EuclideanSpace.proj i : Space d →L[ℝ] ℝ).hasFDerivAt.comp x
        (hφ.differentiable one_ne_zero x).hasFDerivAt
    rw [h.fderiv]
    rfl
  have hi (i : Fin d.toNat) : IntegrableOn (fun x => fderiv ℝ (f i) x (axis i)) O := by
    have hh : Continuous (fun x => fderiv ℝ (f i) x (axis i)) :=
      ((hf i).continuous_fderiv one_ne_zero).clm_apply continuous_const
    exact (hh.integrable_of_hasCompactSupport ((hfs i).fderiv_apply ℝ (axis i))).integrableOn
  simp_rw [he]
  rw [integral_finsetSum _ fun i _ => hi i]
  calc
    _ ≤ ∑ _i : Fin d.toNat, 2 * M / c := by
      refine Finset.sum_le_sum fun i _ => ?_
      refine (partial_le hc b K i (hf i) (hfs i) (fun x =>
        (PiLp.norm_apply_le (φ x) i).trans (hb x))).trans ?_
      have hcount : ((Cut.edgeCells K i (-1)).card : ℝ) * c ^ d.toNat ≤ M := by
        refine (Cut.edge_cells_le hc b K i (-1)).trans ?_
        simpa using hloss i
      rw [le_div_iff₀ hc, mul_assoc, mul_assoc, ← pow_succ,
        Nat.sub_add_cancel (show 1 ≤ d.toNat by cases d <;> decide)]
      exact mul_le_mul_of_nonneg_left hcount (by norm_num)
    _ = _ := by simp

#print axioms perimeter_le

/-! ### Finite selection and clearance -/

private def index (c : ℝ) (x : Space d) : Lattice d := fun i => ⌊x i / c⌋

private lemma mem_index (hc : 0 < c) (x : Space d) :
    x ∈ closedCell 0 c (index c x) := by
  intro i
  simp only [PiLp.zero_apply, zero_add, index, Set.mem_Icc]
  constructor
  · rw [mul_comm]
    exact (le_div_iff₀ hc).mp (Int.floor_le _)
  · have h' := (div_lt_iff₀ hc).mp (Int.lt_floor_add_one (x i / c))
    rw [add_mul, one_mul, mul_comm] at h'
    exact h'.le

private lemma cell_diameter (hc : 0 < c) {k : Lattice d} {x y : Space d}
    (hx : x ∈ closedCell 0 c k) (hy : y ∈ closedCell 0 c k) :
    dist x y ≤ 2 * c := by
  rw [dist_eq_norm]
  apply le_of_sq_le_sq _ (by positivity)
  rw [EuclideanSpace.real_norm_sq_eq]
  calc
    _ ≤ ∑ _i : Fin d.toNat, c ^ 2 := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hi : |(x - y) i| ≤ c := by
        rw [PiLp.sub_apply, abs_le]
        constructor <;> linarith only [(hx i).1, (hx i).2, (hy i).1, (hy i).2]
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hi 2
    _ = (d.toNat : ℝ) * c ^ 2 := by simp
    _ ≤ _ := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (by cases d <;> norm_num [Dim.toNat]) (sq_nonneg _)

/-- A finite grid neighborhood of an arbitrary bounded set. Selecting the
indices of the open thickening suffices even at limit points of the set. -/
theorem finite_grid (hc : 0 < c) {S : Set (Space d)} (hb : Bornology.IsBounded S) :
    ∃ K : Finset (Lattice d), let O := Cut.gridUnion d c 0 K
      (∀ x ∈ closure S, ∀ y ∉ O, c ≤ dist x y) ∧
      (∀ x ∈ O, ∃ y ∈ S, dist x y ≤ 3 * c) := by
  let T := Metric.thickening c S
  obtain ⟨R, hR⟩ := hb.subset_closedBall 0
  let J := Fintype.piFinset fun _ : Fin d.toNat =>
    Finset.Icc ⌊-(c + R) / c⌋ ⌊(c + R) / c⌋
  have hfin : (index c '' T).Finite := by
    refine J.finite_toSet.subset ?_
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, hy, hxy⟩ := Metric.mem_thickening_iff.mp hx
    have hx' : ‖x‖ ≤ c + R := by
      rw [← dist_zero_right]
      exact (dist_triangle x y 0).trans (add_le_add hxy.le (Metric.mem_closedBall.mp (hR hy)))
    refine Fintype.mem_piFinset.mpr fun i => Finset.mem_Icc.mpr ?_
    have hi : |x i| ≤ c + R := by
      rw [← Real.norm_eq_abs]
      exact (PiLp.norm_apply_le x i).trans hx'
    exact ⟨Int.floor_mono (div_le_div_of_nonneg_right (abs_le.mp hi).1 hc.le),
      Int.floor_mono (div_le_div_of_nonneg_right (abs_le.mp hi).2 hc.le)⟩
  let K := hfin.toFinset
  let O := Cut.gridUnion d c 0 K
  have hsub : T ⊆ O := fun x hx => ⟨index c x, hfin.mem_toFinset.mpr ⟨x, hx, rfl⟩,
    mem_index hc x⟩
  refine ⟨K, ?_, ?_⟩
  · intro x hx y hy
    have hclosed : IsClosed {z : Space d | c ≤ dist z y} :=
      isClosed_le continuous_const (continuous_id.dist continuous_const)
    refine closure_minimal (s := S) ?_ hclosed hx
    intro z hz
    exact le_of_not_gt fun h => hy (hsub (Metric.mem_thickening_iff.mpr
      ⟨z, hz, (dist_comm y z).trans_lt h⟩))
  · rintro x ⟨k, hk, hx⟩
    obtain ⟨z, hz, rfl⟩ := hfin.mem_toFinset.mp hk
    obtain ⟨y, hy, hzy⟩ := Metric.mem_thickening_iff.mp hz
    have h := cell_diameter hc hx (mem_index hc z)
    exact ⟨y, hy, (dist_triangle x z y).trans (by linarith only [h, hzy])⟩

#print axioms finite_grid

/-- The layer used for charging the exposed faces. Both bounding sets
are strict superlevel sets, so the volume of the layer is a difference. -/
def band (f : Space d → ℝ) (a : ℝ) : Set (Space d) :=
  {x | -a < f x} \ {x | a < f x}

/-- A single-scale estimate. No regularity or measurability of S is needed. -/
theorem cover (hc : 0 < c) {f : Space d → ℝ} (hf : LipschitzWith 1 f)
    (hb : Bornology.IsBounded {x | -(D + 10 * c) < f x})
    (S : Set (Space d)) (hin : {x | D < f x} ⊆ S) (hout : S ⊆ {x | -D < f x}) :
    ∃ K : Finset (Lattice d), let O := ⋃ k ∈ K, closedCell 0 c k
      (∀ x ∈ closure S, ∀ y ∉ O, c ≤ dist x y) ∧
      (∀ x ∈ O, ∃ y ∈ S, dist x y ≤ 3 * c) ∧
      OptimalBalls.perimeter O ≤ ENNReal.ofReal
        (d.toNat * (2 * volume.real (band f (D + 10 * c)) / c)) := by
  have hs : Bornology.IsBounded S := by
    apply hb.subset
    intro x hx
    exact lt_trans (by linarith only [hc] : -(D + 10 * c) < -D) (hout hx)
  obtain ⟨K, hsep, hnear⟩ := finite_grid hc hs
  let O := Cut.gridUnion d c 0 K
  have hSO : S ⊆ O := by
    intro x hx
    by_contra h
    have hh := hsep x (subset_closure hx) x h
    rw [dist_self] at hh
    exact hc.not_ge hh
  have hdiff (x y : Space d) : f x - f y ≤ dist x y := by
    have h := hf.dist_le_mul x y
    rw [Real.dist_eq, NNReal.coe_one, one_mul] at h
    exact (le_abs_self _).trans h
  have hsub (i : Fin d.toNat) :
      O \ OptimalBalls.translate O (c • axis i) ⊆ band f (D + 10 * c) := by
    rintro x ⟨hx, hx'⟩
    obtain ⟨y, hy, hxy⟩ := hnear x hx
    have hy' : -D < f y := hout hy
    have hxy' := hdiff y x
    rw [dist_comm] at hxy'
    have hlow : f (x - c • axis i) ≤ D :=
      le_of_not_gt fun h => hx' (hSO (hin h))
    have hdist : dist x (x - c • axis i) = c := by
      rw [dist_eq_norm, sub_sub_cancel, norm_smul, Real.norm_of_nonneg hc.le]
      simp [axis]
    have hupper := hdiff x (x - c • axis i)
    rw [hdist] at hupper
    change -(D + 10 * c) < f x ∧ ¬ D + 10 * c < f x
    constructor <;> linarith only [hc, hy', hxy, hxy', hlow, hupper]
  have hfin : volume (band f (D + 10 * c)) ≠ ⊤ :=
    measure_ne_top_of_subset Set.sdiff_subset hb.measure_lt_top.ne
  have he : (⋃ k ∈ K, closedCell 0 c k) = O := by
    ext x
    simp only [O, Cut.gridUnion, closedCell, Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
  refine ⟨K, ?_⟩
  dsimp only
  rw [he]
  exact ⟨hsep, hnear, perimeter_le hc 0 K (fun i => measureReal_mono (hsub i) hfin)⟩

#print axioms cover

/-! ### Specialization to the tangential polytope -/

open RoundDrop.Faces (closest closest_ge slab_dist body_open bounded_scale body_volume)

/-- The same formula as OneDrop.Shell.level in RoughCell. The grid estimate
only needs FacesRim and does not depend on the trial-state construction. -/
abbrev level (W : Poly d) (r : ℝ) (x : Space d) : ℝ :=
  let _ := W.has_face
  r * W.r - inner ℝ x (W.ν (closest W.ν x))

private lemma level_lip (W : Poly d) (r : ℝ) : LipschitzWith 1 (level W r) := by
  let _ := W.has_face
  have upper (x y : Space d) : level W r x - level W r y ≤ dist x y := by
    unfold level
    rw [sub_sub_sub_cancel_left, dist_comm, dist_eq_norm]
    exact (sub_le_sub_left (closest_ge W.ν x (closest W.ν y)) _).trans (slab_dist (W.unit _) y x)
  refine lipschitzWith_iff_dist_le_mul.mpr fun x y => ?_
  rw [Real.dist_eq, NNReal.coe_one, one_mul, abs_le]
  have h := upper y x
  rw [dist_comm] at h
  exact ⟨by linarith only [h], upper x y⟩

private lemma level_gt (W : Poly d) (r u : ℝ) :
    {x | u < level W r x} = RoundDrop.Faces.body W.ν (r * W.r - u) := by
  let _ := W.has_face
  ext x
  change u < r * W.r - inner ℝ x (W.ν (closest W.ν x)) ↔
    ∀ k, inner ℝ x (W.ν k) < r * W.r - u
  exact ⟨fun h k => (closest_ge W.ν x k).trans_lt (lt_sub_comm.mp h),
    fun h => lt_sub_comm.mp (h _)⟩

private lemma powers (d : Dim) {r t : ℝ} (ht : 0 < t) (hr : t < r) :
    (r + t) ^ d.toNat - (r - t) ^ d.toNat ≤ 8 * t * r ^ (d.toNat - 1) := by
  have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.le hr.le 2) ht.le
  cases d <;> norm_num [Dim.toNat]
  · nlinarith only [mul_pos ht (ht.trans hr)]
  · nlinarith only [h]

/-- Outer and inner parallel polytopes are dilates of the same body. -/
theorem band_bound (W : Poly d) {a : ℝ} (ha : 0 < a) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ r : ℝ in atTop,
      Bornology.IsBounded {x | -a < level W r x} ∧
      volume.real (band (level W r) a) ≤ B * r ^ (d.toNat - 1) := by
  let t := a / W.r
  have ht : 0 < t := div_pos ha W.pos
  let V := volume.real (RoundDrop.Faces.body W.ν W.r)
  have hV : 0 < V := by
    unfold V
    rw [W.normalized]
    exact inv_pos.mpr (HubbardSurface.Sec1.rhoStarConst_pos d)
  refine ⟨8 * t * V, by positivity, ?_⟩
  filter_upwards [eventually_gt_atTop t] with r hr
  have hp := add_pos (ht.trans hr) ht
  have hm := sub_pos.mpr hr
  have houter : {x | -a < level W r x} =
      RoundDrop.Faces.body W.ν ((r + t) * W.r) := by
    rw [level_gt, sub_neg_eq_add, add_mul, show t * W.r = a from div_mul_cancel₀ _ W.pos.ne']
  have hinner : {x | a < level W r x} =
      RoundDrop.Faces.body W.ν ((r - t) * W.r) := by
    rw [level_gt, sub_mul, show t * W.r = a from div_mul_cancel₀ _ W.pos.ne']
  have hsub : {x | a < level W r x} ⊆ {x | -a < level W r x} :=
    fun _ hx => (neg_lt_self ha).trans hx
  rw [hinner, houter] at hsub
  have hb := bounded_scale hp W.bounded
  rw [band, houter, hinner]
  refine ⟨hb, ?_⟩
  rw [measureReal_sdiff hsub (body_open _ _).measurableSet hb.measure_lt_top.ne,
    body_volume hp, body_volume hm, ← sub_mul]
  refine (mul_le_mul_of_nonneg_right (powers d ht hr) hV.le).trans_eq ?_
  ring

#print axioms band_bound

end PolyCover

/-- Finite grid construction for Lemma 2.2. The perimeter constant and
the dilation threshold are uniform over all sets between the two levels. -/
theorem poly_cover (W : Poly d) (hc : 0 < c) (hD : 1 ≤ D) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ r : ℝ in atTop, ∀ S : Set (Space d),
      {x | D < PolyCover.level W r x} ⊆ S →
      S ⊆ {x | -D < PolyCover.level W r x} →
      ∃ K : Finset (Lattice d), let O := ⋃ k ∈ K, closedCell 0 c k
        (∀ x ∈ closure S, ∀ y ∉ O, c ≤ dist x y) ∧
        (∀ x ∈ O, ∃ y ∈ S, dist x y ≤ 6 * c) ∧
        OptimalBalls.perimeter O ≤ ENNReal.ofReal (C * r ^ (d.toNat - 1)) := by
  obtain ⟨B, hB, he⟩ := PolyCover.band_bound W (a := D + 10 * c) (by linarith)
  have hd : 0 < d.toNat := by cases d <;> decide
  refine ⟨d.toNat * (2 * B / c), by positivity, ?_⟩
  filter_upwards [he] with r hr
  intro S hin hout
  obtain ⟨K, hsep, hnear, hper⟩ :=
    PolyCover.cover hc (PolyCover.level_lip W r) hr.1 S hin hout
  refine ⟨K, hsep, ?_, hper.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  · intro x hx
    obtain ⟨y, hy, hxy⟩ := hnear x hx
    exact ⟨y, hy, hxy.trans (by linarith only [hc])⟩
  · refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hr.2 (by norm_num : (0:ℝ) ≤ 2)) hc.le)
      (Nat.cast_nonneg d.toNat)).trans_eq ?_
    ring

#print axioms poly_cover

end OneDrop.Shell
