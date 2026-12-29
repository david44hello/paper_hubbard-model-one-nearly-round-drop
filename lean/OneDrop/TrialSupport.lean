-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.ShellBox
public import OneDrop.ExposedFaces
public import HubbardSurface.Sec2Surface
import HubbardRegion.Pieces.Pauli

@[expose] public section
noncomputable section

namespace OneDrop.Shell

open HubbardCoexistence HubbardFerro MeasureTheory
open HubbardRegion (Space Spinor Lattice pauliProject)
open HubbardSurface.Sec1 (kappaConst_pos)
open scoped Classical InnerProductSpace

variable {d : Dim} {a : Parameters d} {s : Drop d} {ζ r R : ℝ}
  {A : Finset (Lattice d)}

/-! The finite set of sites in Lemma 2.3. -/

theorem isCompact_region (a : Parameters d) (s : Drop d) :
    IsCompact (region a s) := by
  rw [← gridUnion_eq_region]
  exact Cut.isCompact_gridUnion _ _ _

/-- A bounded set admits an exact finite sampling, including points on closed faces. -/
theorem exists_isOmega_of_bounded {O : Set (Space d)} (hO : Bornology.IsBounded O)
    (hR : 0 < R) : ∃ A : Finset (Lattice d), IsOmega R O A := by
  obtain ⟨B, hB⟩ := hO.subset_closedBall 0
  obtain ⟨N, hN⟩ := exists_nat_gt (R * B)
  let box : Finset (Lattice d) :=
    Fintype.piFinset fun _ => Finset.Icc (-(N : ℤ)) (N : ℤ)
  refine ⟨box.filter fun x => scaledPoint R x ∈ O, fun x => ?_⟩
  rw [Finset.mem_filter]
  refine ⟨And.right, fun hx => ⟨?_, hx⟩⟩
  have hn := mem_closedBall_zero_iff.mp (hB hx)
  rw [scaledPoint, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hR).le,
    inv_mul_le_iff₀ hR] at hn
  refine Fintype.mem_piFinset.mpr fun i => Finset.mem_Icc.mpr ?_
  have hi : |(x i : ℝ)| ≤ (N : ℝ) :=
    (PiLp.norm_apply_le (latticePoint x) i).trans (hn.trans hN.le)
  exact_mod_cast abs_le.mp hi

theorem exists_isOmega (a : Parameters d) (s : Drop d) (hR : 0 < R) :
    ∃ A : Finset (Lattice d), IsOmega R (region a s) A :=
  exists_isOmega_of_bounded (isCompact_region a s).isBounded hR

theorem dist_scaledPoint (hR : 0 < R) (x y : Lattice d) :
    dist (scaledPoint R x) (scaledPoint R y) =
      R⁻¹ * dist (latticePoint x) (latticePoint y) := by
  rw [scaledPoint, scaledPoint, dist_eq_norm, ← smul_sub, norm_smul,
    Real.norm_of_nonneg (inv_pos.mpr hR).le, dist_eq_norm]

/-! Boundary support of the sampled kernel. -/

theorem SmoothAt.hasCompactSupport_K (hs : SmoothAt ζ a r s) : HasCompactSupport s.K := by
  have hc := isCompact_region a s
  refine (hc.prod hc).of_isClosed_subset (isClosed_tsupport _) fun z hz => ?_
  by_contra hout
  exact a.mesh_pos.not_ge (by simpa using hs.support z hz z hout)

/-- The product distance is unchanged when just one coordinate moves. -/
theorem SmoothAt.kernel_zero_of_near_exterior (hs : SmoothAt ζ a r s)
    {x z : Space d} (hz : z ∉ region a s) (hxz : dist x z < a.c) (y : Space d) :
    s.K (x, y) = 0 ∧ s.K (y, x) = 0 := by
  constructor
  · by_contra hn
    have h := hs.support (x, y) (subset_tsupport _ hn) (z, y) (fun h => hz h.1)
    exact hxz.not_ge (by simpa [Prod.dist_eq] using h)
  · by_contra hn
    have h := hs.support (y, x) (subset_tsupport _ hn) (y, z) (fun h => hz h.2)
    exact hxz.not_ge (by simpa [Prod.dist_eq] using h)

/-- No membership assumption is needed on the first lattice point. -/
theorem SmoothAt.kernel_zero_of_dist_le (hs : SmoothAt ζ a r s) (hR : 0 < R)
    (hA : IsOmega R (region a s) A) {x z : Lattice d} (hz : z ∉ A)
    (hxz : dist (latticePoint x) (latticePoint z) ≤ a.c * R / 2) (y : Space d) :
    s.K (scaledPoint R x, y) = 0 ∧ s.K (y, scaledPoint R x) = 0 := by
  apply hs.kernel_zero_of_near_exterior (mt (hA z).mpr hz)
  rw [dist_scaledPoint hR, inv_mul_lt_iff₀ hR, mul_comm R]
  exact hxz.trans_lt (half_lt_self (mul_pos a.mesh_pos hR))

theorem SmoothAt.kernel_zero_nearComplement (hs : SmoothAt ζ a r s) (hR : 0 < R)
    (hA : IsOmega R (region a s) A) {x : ↥A} (hx : nearComplement A (a.c * R / 2) x)
    (y : Space d) : s.K (scaledPoint R x.val, y) = 0 := by
  obtain ⟨z, hz, hxz⟩ := hx
  exact (hs.kernel_zero_of_dist_le hR hA hz hxz y).1

theorem SmoothAt.diagonal_zero_nearComplement (hs : SmoothAt ζ a r s) (hR : 0 < R)
    (hA : IsOmega R (region a s) A) {x : ↥A} (hx : nearComplement A (a.c * R / 2) x) :
    s.K (scaledPoint R x.val, scaledPoint R x.val) = 0 :=
  hs.kernel_zero_nearComplement hR hA hx _

/-- Real spin trace before the lattice volume factor is applied. -/
def diagonalTrace (s : Drop d) (x : Space d) : ℝ :=
  (LinearMap.trace ℂ Spinor (s.K (x, x)).toLinearMap).re

/-- One-sided control suffices. The multiplier can vary from site to site. -/
theorem SmoothAt.noBoundaryHoles_of_trace_le (hs : SmoothAt ζ a r s) (hR : 0 < R)
    (hA : IsOmega R (region a s) A) {Φ : ElectronOp ↥A} (hΦ : IsState Φ)
    (w : ↥A → ℝ) (hle : ∀ x : ↥A, stateExpect (emptyOp x) Φ ≤
      w x * diagonalTrace s (scaledPoint R x.val)) :
    NoBoundaryHoles A (a.c * R / 2) Φ := by
  intro x hx
  refine le_antisymm ?_ (HubbardSurface.Sec2.stateExpect_emptyOp_nonneg x Φ hΦ.1)
  simpa [diagonalTrace, hs.diagonal_zero_nearComplement hR hA hx] using hle x

/-- In particular the unmodified sampling uses the multiplier (R^d)⁻¹. -/
theorem SmoothAt.noBoundaryHoles_of_trace_eq (hs : SmoothAt ζ a r s) (hR : 0 < R)
    (hA : IsOmega R (region a s) A) {Φ : ElectronOp ↥A} (t : ℝ)
    (heq : ∀ x : ↥A, stateExpect (emptyOp x) Φ =
      t * diagonalTrace s (scaledPoint R x.val)) :
    NoBoundaryHoles A (a.c * R / 2) Φ := by
  intro x hx
  rw [heq, diagonalTrace, hs.diagonal_zero_nearComplement hR hA hx]
  simp

/-! The exact interior in Lemma 2.3(c). -/

theorem deep_antitone (a : Parameters d) (r : ℝ) : Antitone (deep a r) :=
  fun _ _ h _ hx => ⟨hx.1, h.trans_lt hx.2⟩

/-- The full unit neighborhood of a deep point stays in the constant-spin region.
Preconnectedness rules out crossing the frontier even at an edge of the polytope. -/
theorem closedBall_subset_deep {x : Space d} (hx : x ∈ deep a r (a.D + 1)) :
    Metric.closedBall x 1 ⊆ deep a r a.D := by
  intro y hy
  have hxy : dist x y ≤ 1 := by rw [dist_comm]; exact Metric.mem_closedBall.mp hy
  constructor
  · by_contra hout
    have ho : IsOpen (body a r) := RoundDrop.Faces.body_open _ _
    have hc : Metric.closedBall x 1 ⊆ closure (body a r) ∪ (body a r)ᶜ := by
      intro z _
      by_cases hz : z ∈ body a r
      · exact Or.inl (subset_closure hz)
      exact Or.inr hz
    obtain ⟨z, hz, hz₁, hz₂⟩ := isPreconnected_closed_iff.mp
      (convex_closedBall x 1).isPreconnected _ _ isClosed_closure ho.isClosed_compl hc
      ⟨x, Metric.mem_closedBall_self zero_le_one, subset_closure hx.1⟩ ⟨y, hy, hout⟩
    have hf : z ∈ frontier (body a r) := ⟨hz₁, fun hi => hz₂ (interior_subset hi)⟩
    have hdist : Metric.infDist x (frontier (body a r)) ≤ dist x z :=
      Metric.infDist_le_dist_of_mem hf
    rw [dist_comm] at hdist
    exact (lt_add_of_pos_left 1 a.depth_pos |>.trans hx.2).not_ge
      (hdist.trans (Metric.mem_closedBall.mp hz))
  · have hl := (Metric.lipschitz_infDist_pt (frontier (body a r))).dist_le_mul x y
    rw [Real.dist_eq, NNReal.coe_one, one_mul] at hl
    linarith only [hx.2, (abs_le.mp (hl.trans hxy)).2]

/-- In lattice units every site within R of the deep set is sampled and has
the constant projection. In particular a dipole of radius at most R fits. -/
theorem SmoothAt.interior_of_dist_le (hs : SmoothAt ζ a r s) (hR : 0 < R)
    (hA : IsOmega R (region a s) A) {x y : Lattice d}
    (hx : scaledPoint R x ∈ deep a r (a.D + 1))
    (hxy : dist (latticePoint x) (latticePoint y) ≤ R) :
    y ∈ A ∧ ∀ v : Spinor, s.P (scaledPoint R y) v = pauliProject s.p v := by
  have hy : scaledPoint R y ∈ deep a r a.D := by
    apply closedBall_subset_deep hx
    rwa [Metric.mem_closedBall, dist_comm, dist_scaledPoint hR, inv_mul_le_iff₀ hR, mul_one]
  exact ⟨(hA y).mpr (hs.interior hy), hs.interiorP _ hy⟩

theorem SmoothAt.mem_of_deep (hs : SmoothAt ζ a r s) (hA : IsOmega R (region a s) A)
    (x : Lattice d) (hx : scaledPoint R x ∈ deep a r (a.D + 1)) : x ∈ A :=
  (hA x).mpr (hs.interior (deep_antitone a r (le_add_of_nonneg_right zero_le_one) hx))

theorem SmoothAt.projection_of_deep (hs : SmoothAt ζ a r s) {x : Lattice d}
    (hx : scaledPoint R x ∈ deep a r (a.D + 1)) (v : Spinor) :
    s.P (scaledPoint R x) v = pauliProject s.p v :=
  hs.interiorP _ (deep_antitone a r (le_add_of_nonneg_right zero_le_one) hx) v

theorem SmoothAt.kernel_of_deep (hs : SmoothAt ζ a r s) {x y : Lattice d}
    (hx : scaledPoint R x ∈ deep a r (a.D + 1))
    (hy : scaledPoint R y ∈ deep a r (a.D + 1)) (v : Spinor) :
    s.K (scaledPoint R x, scaledPoint R y) v =
      gammaP s.p (scaledPoint R x) (scaledPoint R y) v :=
  hs.interiorK _ (deep_antitone a r (le_add_of_nonneg_right zero_le_one) hx)
    _ (deep_antitone a r (le_add_of_nonneg_right zero_le_one) hy) v

/-! Normalization of the interior sea in cycle frequencies. -/

/-- At coincident points the Fourier integral is exactly the band volume. -/
theorem fourierKernel_band_zero (d : Dim) :
    fourierKernel (RoundDrop.band d (kappaConst d)) 0 = (rhoStarConst d : ℂ) := by
  simp only [fourierKernel, inner_zero_right, mul_zero, Complex.ofReal_zero,
    zero_mul, Complex.exp_zero, setIntegral_const, RoundDrop.band_volume d (kappaConst_pos d)]
  simp [Complex.real_smul, rhoStarConst]

/-- The spin projection contributes one copy of the Fermi density. -/
theorem SmoothAt.diagonalTrace_of_interior (hs : SmoothAt ζ a r s) {x : Space d}
    (hx : x ∈ deep a r a.D) : diagonalTrace s x = rhoStarConst d := by
  have ht : LinearMap.trace ℂ Spinor (s.K (x, x)).toLinearMap = (rhoStarConst d : ℂ) := by
    rw [LinearMap.trace_eq_matrix_trace ℂ (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis,
      Matrix.trace, Fin.sum_univ_two]
    simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
      OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr,
      EuclideanSpace.basisFun_apply, ContinuousLinearMap.coe_coe, hs.interiorK x hx x hx,
      gammaP, sub_self, fourierKernel_band_zero, PiLp.smul_apply, smul_eq_mul,
      HubbardRegion.Pieces.pauliProject_zero, HubbardRegion.Pieces.pauliProject_one]
    simp [EuclideanSpace.single]
    ring
  rw [diagonalTrace, ht, Complex.ofReal_re]

open scoped Pointwise in
/-- Dilation of an untruncated band, with the exact lattice volume factor. -/
theorem fourierKernel_band_scale (hR : 0 < R) (μ : ℝ) (z : Space d) :
    fourierKernel (RoundDrop.band d (μ / R ^ 2)) z =
      (R ^ d.toNat)⁻¹ • fourierKernel (RoundDrop.band d μ) (R⁻¹ • z) := by
  have hB : R • RoundDrop.band d (μ / R ^ 2) = RoundDrop.band d μ := by
    ext ξ
    rw [Set.mem_smul_set_iff_inv_smul_mem₀ hR.ne']
    change OptimalBalls.kin (R⁻¹ • ξ) < μ / R ^ 2 ↔ OptimalBalls.kin ξ < μ
    have hkin : OptimalBalls.kin (R⁻¹ • ξ) = (R⁻¹)^2 * OptimalBalls.kin ξ := by
      unfold OptimalBalls.kin
      rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hR).le]
      ring
    rw [hkin, inv_pow, inv_mul_lt_iff₀ (pow_pos hR _),
      mul_div_cancel₀ _ (pow_ne_zero _ hR.ne')]
  let F := fun ξ : Space d =>
    Complex.exp (((2 * Real.pi * ⟪ξ, R⁻¹ • z⟫_ℝ : ℝ) : ℂ) * Complex.I)
  have hi := Measure.setIntegral_comp_smul_of_pos volume F
    (RoundDrop.band d (μ / R ^ 2)) hR
  rw [hB, finrank_euclideanSpace_fin] at hi
  refine Eq.trans ?_ hi
  apply integral_congr_ae
  filter_upwards with ξ
  simp only [F, real_inner_smul_left, real_inner_smul_right, inv_mul_cancel_left₀ hR.ne']

/-- At the threshold the band is open, so it still fits the half-open zone. -/
theorem band_subset_zone (h : Real.sqrt (kappaConst d) / Real.pi ≤ R) :
    RoundDrop.band d (kappaConst d / R ^ 2) ⊆ zone d := by
  have hk := kappaConst_pos d
  have hR : 0 < R := lt_of_lt_of_le (by positivity) h
  rw [RoundDrop.band_eq (by positivity)]
  have hr : Real.sqrt (kappaConst d / R ^ 2) / (2 * Real.pi) ≤ 1 / 2 := by
    rw [Real.sqrt_div hk.le, Real.sqrt_sq hR.le, div_le_iff₀ (by positivity),
      show (1 : ℝ) / 2 * (2 * Real.pi) = Real.pi by ring, div_le_iff₀ hR, mul_comm]
    exact (div_le_iff₀ Real.pi_pos).mp h
  intro ξ hξ j
  have hj : |ξ j| < 1 / 2 :=
    (PiLp.norm_apply_le ξ j).trans_lt ((mem_ball_zero_iff.mp hξ).trans_le hr)
  rw [abs_lt, ← neg_div] at hj
  exact ⟨hj.1.le, hj.2⟩

theorem holeKernel_eq_sample (h : Real.sqrt (kappaConst d) / Real.pi ≤ R)
    (x y : Lattice d) :
    holeKernel R x y = (R ^ d.toNat)⁻¹ • fourierKernel (RoundDrop.band d (kappaConst d))
      (scaledPoint R x - scaledPoint R y) := by
  have hk := kappaConst_pos d
  have hR : 0 < R := lt_of_lt_of_le (by positivity) h
  rw [holeKernel, Set.inter_eq_self_of_subset_right (band_subset_zone h),
    fourierKernel_band_scale hR, scaledPoint, scaledPoint, smul_sub]

/-- The raw sampled kernel has exactly the spin and Fourier factors of the
infinite sea in the interior. This identity needs no finite-volume approximation. -/
theorem SmoothAt.sample_eq_holeKernel (hs : SmoothAt ζ a r s)
    (h : Real.sqrt (kappaConst d) / Real.pi ≤ R) {x y : Lattice d}
    (hx : scaledPoint R x ∈ deep a r (a.D + 1))
    (hy : scaledPoint R y ∈ deep a r (a.D + 1)) (v : Spinor) :
    (R ^ d.toNat)⁻¹ • s.K (scaledPoint R x, scaledPoint R y) v =
      holeKernel R x y • pauliProject s.p v := by
  rw [hs.kernel_of_deep hx hy, gammaP, holeKernel_eq_sample h, smul_assoc]

/-- Entrywise particle-hole conversion with the original stagger signs. -/
theorem SmoothAt.seaCovariance_eq_sample (hs : SmoothAt ζ a r s)
    (h : Real.sqrt (kappaConst d) / Real.pi ≤ R) {x y : Lattice d}
    (hx : scaledPoint R x ∈ deep a r (a.D + 1))
    (hy : scaledPoint R y ∈ deep a r (a.D + 1)) (σ τ : Fin 2) :
    seaCovariance s.p R x y σ τ =
      s.P (scaledPoint R x) (EuclideanSpace.single τ (1 : ℂ)) σ *
        (if x = y then (1 : ℂ) else 0) -
      stagger x * stagger y * ((R ^ d.toNat)⁻¹ • s.K (scaledPoint R x, scaledPoint R y)
        (EuclideanSpace.single τ (1 : ℂ))) σ := by
  rw [seaCovariance, hs.projection_of_deep hx, hs.sample_eq_holeKernel h hx hy,
    PiLp.smul_apply, smul_eq_mul]
  ring

#print axioms isCompact_region
#print axioms exists_isOmega_of_bounded
#print axioms exists_isOmega
#print axioms dist_scaledPoint
#print axioms SmoothAt.hasCompactSupport_K
#print axioms SmoothAt.kernel_zero_of_near_exterior
#print axioms SmoothAt.kernel_zero_of_dist_le
#print axioms SmoothAt.kernel_zero_nearComplement
#print axioms SmoothAt.diagonal_zero_nearComplement
#print axioms SmoothAt.noBoundaryHoles_of_trace_le
#print axioms SmoothAt.noBoundaryHoles_of_trace_eq
#print axioms deep_antitone
#print axioms closedBall_subset_deep
#print axioms SmoothAt.interior_of_dist_le
#print axioms SmoothAt.mem_of_deep
#print axioms SmoothAt.projection_of_deep
#print axioms SmoothAt.kernel_of_deep
#print axioms fourierKernel_band_zero
#print axioms SmoothAt.diagonalTrace_of_interior
#print axioms fourierKernel_band_scale
#print axioms band_subset_zone
#print axioms holeKernel_eq_sample
#print axioms SmoothAt.sample_eq_holeKernel
#print axioms SmoothAt.seaCovariance_eq_sample

end OneDrop.Shell
