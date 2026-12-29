-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.SeaBridge
public import HubbardRegion.Discrete.Modulus
public import HubbardRegion.Existence.Lower
public import RoundDrop.Tail

/-! Section 4.1. Columns of the given lattice factor on the half-open cells. -/
@[expose] public section
noncomputable section

namespace OneDrop.Transfer.LatticePair

open MeasureTheory HubbardCoexistence OneDrop.SeaCost
open HubbardRegion (Space Spinor)
open HubbardRegion.Discrete (scaled locate mesh_whole Off)
open scoped Classical Matrix InnerProductSpace ComplexConjugate ComplexOrder

variable {d : Dim} {P : Lines d} (g : LatticePair P) {R : ℝ}

/-- The j-th spinor column of the rescaled matrix. -/
def field (R : ℝ) (j : P.Index) (x : Space d) : Spinor :=
  WithLp.toLp 2 (fun i => g.F R x i j)

private def column (j : P.Index) (z : SiteZ d) : Spinor :=
  WithLp.toLp 2 (fun i => rows g.factor z i j)

private lemma column_off (j : P.Index) : Off P.Ω (g.column j) := by
  intro z hz
  ext i
  simp [column, rows, hz]

private lemma field_scaled (R : ℝ) (j : P.Index) :
    g.field R j = scaled d R (locate d R) (g.column j) := by
  funext x
  ext i
  simp only [field, F_rows, scaled, column, Matrix.smul_apply, smul_eq_mul,
    PiLp.smul_apply, Complex.real_smul]
  rfl

theorem field_mem (hR : 0 < R) (j : P.Index) : MemLp (g.field R j) 2 volume := by
  rw [field_scaled]
  exact HubbardRegion.Discrete.scaled_mem (mesh_whole d hR) (g.column_off j)

theorem field_measurable (hR : 0 < R) (j : P.Index) : Measurable (g.field R j) := by
  rw [field_scaled]
  exact HubbardRegion.Discrete.scaled_meas (mesh_whole d hR) (g.column_off j)

theorem field_off (j : P.Index) {x : Space d} (hx : x ∉ cells d R P.Ω) :
    g.field R j x = 0 := by
  change siteAt d R x ∉ P.Ω at hx
  ext i
  simp [field, F, hx]

/-- The support is contained in a finite union of closed rescaled cubes. -/
theorem field_compact (hR : 0 < R) (j : P.Index) : HasCompactSupport (g.field R j) := by
  let C (z : ↥P.Ω) : Set (Fin d.toNat → ℝ) :=
    Set.univ.pi fun i => Set.Icc ((z.val i : ℝ) / R) (((z.val i : ℝ) + 1) / R)
  have hc (z : ↥P.Ω) : IsCompact (C z) := isCompact_univ_pi fun _ => isCompact_Icc
  refine HasCompactSupport.of_support_subset_isCompact
    ((isCompact_iUnion hc).image (PiLp.continuous_toLp 2 _)) ?_
  intro x hx
  have hz : siteAt d R x ∈ P.Ω := by
    by_contra h
    exact hx (g.field_off j h)
  refine ⟨x.ofLp, Set.mem_iUnion.mpr ⟨⟨siteAt d R x, hz⟩, fun i _ => ?_⟩, by simp⟩
  change (⌊R * x i⌋ : ℝ) / R ≤ x i ∧ x i ≤ ((⌊R * x i⌋ : ℝ) + 1) / R
  rw [div_le_iff₀ hR, le_div_iff₀ hR, mul_comm (x i)]
  exact ⟨Int.floor_le _, (Int.lt_floor_add_one _).le⟩

/-- The projection in (4.1) vanishes outside the specified sites in both dimensions. -/
theorem siteP_F (R : ℝ) (x : Space d) :
    P.siteP (siteAt d R x) * g.F R x = g.F R x := by
  rw [F_rows, Matrix.mul_smul]
  by_cases hz : siteAt d R x ∈ P.Ω
  · have he : P.siteP (siteAt d R x) = P.line (siteAt d R x) := by
      simp [Lines.siteP, Lines.line, hz]
    rw [he, SeaBridge.line_rows]
  · simp [rows, hz]

theorem field_aligned (R : ℝ) (j : P.Index) (x : Space d) :
    P.siteP (siteAt d R x) *ᵥ (g.field R j x).ofLp = (g.field R j x).ofLp := by
  funext i
  exact congrArg (fun A : Matrix (Fin 2) P.Index ℂ => A i j) (g.siteP_F R x)

theorem F_gram (hR : 0 < R) (x y : Space d) :
    g.F R x * (g.F R y)ᴴ =
      ((R ^ d.toNat : ℝ) : ℂ) • g.kernel (siteAt d R x) (siteAt d R y) := by
  rw [F_rows, F_rows, kernel_gram, Matrix.conjTranspose_smul, Matrix.mul_smul,
    Matrix.smul_mul, smul_smul, Complex.star_def, Complex.conj_ofReal,
    ← Complex.ofReal_mul, ← sq, Real.sq_sqrt (by positivity)]

theorem field_kernel (hR : 0 < R) (x y : Space d) (a b : Fin 2) :
    ∑ j, g.field R j x a * conj (g.field R j y b) =
      ((R ^ d.toNat : ℝ) : ℂ) * g.kernel (siteAt d R x) (siteAt d R y) a b := by
  simpa only [field, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.star_def, Matrix.smul_apply, smul_eq_mul] using
    congrArg (fun A : SpinMatrix => A a b) (g.F_gram hR x y)

theorem field_rho (hR : 0 < R) (x : Space d) :
    ∑ j, ‖g.field R j x‖ ^ 2 = g.rho R x := by
  calc
    _ = (g.F R x * (g.F R x)ᴴ).trace.re := by
      simp only [field, EuclideanSpace.norm_sq_eq, Matrix.trace,
        Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def,
        Complex.mul_conj, Complex.re_sum, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
      rw [Finset.sum_comm]
    _ = _ := by
      rw [g.F_gram hR, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
      rfl

theorem field_mass (hR : 0 < R) :
    (∫ x, ∑ j, ‖g.field R j x‖ ^ 2) = g.trace := by
  simp_rw [g.field_rho hR]
  exact (rho_integral g hR).2

/-- Write B = factor* factor. The defect 1 - B is the sum of the
square (1 - B)² and the compression of P - Γ by the factor. -/
theorem factor_defect : (1 - g.factorᴴ * g.factor).PosSemidef := by
  have h := g.admissible.2.conjTranspose_mul_mul_same g.factor
  rw [Matrix.mul_assoc, Matrix.sub_mul, SeaBridge.proj_factor,
    Matrix.mul_assoc g.factor, Matrix.mul_sub, ← Matrix.mul_assoc] at h
  have hs := Matrix.posSemidef_self_mul_conjTranspose (1 - g.factorᴴ * g.factor)
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub,
    Matrix.mul_one] at hs
  simpa only [sub_add_cancel] using hs.add h

theorem factor_contract (c : P.Index → ℂ) :
    ∑ i, ‖(g.factor *ᵥ c) i‖ ^ 2 ≤ ∑ j, ‖c j‖ ^ 2 := by
  have he (v : P.Index → ℂ) : (star v ⬝ᵥ v).re = ∑ i, ‖v i‖ ^ 2 := by
    simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  rw [← he, ← he, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
  have h := g.factor_defect.re_dotProduct_nonneg c
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, map_sub, sub_nonneg] at h
  exact h

/-- Integration cancels the rescaling exactly, including for a linear
combination of columns. The remaining norm uses counting measure on the sites. -/
theorem field_synthesis (hR : 0 < R) (c : P.Index → ℂ) :
    (∫ x, ‖∑ j, c j • g.field R j x‖ ^ 2) = ∑ i, ‖(g.factor *ᵥ c) i‖ ^ 2 := by
  let u (z : SiteZ d) : Spinor := ∑ j, c j • g.column j z
  have hoff : ∀ z ∉ P.Ω, ‖u z‖ ^ 2 = 0 := by
    intro z hz
    simp [u, fun j => g.column_off j z hz]
  have he (x : Space d) :
      ‖∑ j, c j • g.field R j x‖ ^ 2 = R ^ d.toNat * ‖u (siteAt d R x)‖ ^ 2 := by
    simp_rw [field_scaled, scaled, smul_comm (c _) (Real.sqrt (R ^ d.toNat)),
      ← Finset.smul_sum]
    rw [norm_smul, mul_pow, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt (by positivity)]
    rfl
  simp_rw [he]
  rw [integral_const_mul, (cell_sum hR P.Ω (fun z => ‖u z‖ ^ 2) hoff).2,
    mul_inv_cancel_left₀ (by positivity), ← Finset.sum_coe_sort, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [EuclideanSpace.norm_sq_eq]
  simp [u, column, rows, z.property, Matrix.mulVec, dotProduct, mul_comm]

/-- Duality for a contractive synthesis map, by testing the norm of the residual. -/
private lemma bessel_of_synthesis {I H : Type} [Fintype I] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (f : I → H)
    (hf : ∀ c : I → ℂ, ‖∑ j, c j • f j‖ ^ 2 ≤ ∑ j, ‖c j‖ ^ 2) (v : H) :
    ∑ j, ‖⟪f j, v⟫_ℂ‖ ^ 2 ≤ ‖v‖ ^ 2 := by
  let c (j : I) := ⟪f j, v⟫_ℂ
  let w := ∑ j, c j • f j
  have hp : (⟪w, v⟫_ℂ).re = ∑ j, ‖c j‖ ^ 2 := by
    rw [show w = ∑ j, c j • f j from rfl, sum_inner, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [inner_smul_left, mul_comm, Complex.mul_conj, Complex.ofReal_re,
      Complex.normSq_eq_norm_sq]
  have h := norm_sub_sq (𝕜 := ℂ) w v
  rw [RCLike.re_to_complex, hp] at h
  change ∑ j, ‖c j‖ ^ 2 ≤ _
  have hw : ‖w‖ ^ 2 ≤ ∑ j, ‖c j‖ ^ 2 := hf c
  linarith only [h, hw, sq_nonneg ‖w - v‖]

/-- The initial family obeys the Pauli bound for arbitrary L² test spinors. -/
theorem field_bessel (hR : 0 < R) (v : Space d → Spinor) (hv : MemLp v 2 volume) :
    ∑ j, ‖∫ x, ⟪g.field R j x, v x⟫_ℂ‖ ^ 2 ≤ ∫ x, ‖v x‖ ^ 2 := by
  let f (j : P.Index) : RoundDrop.Wave d := (g.field_mem hR j).toLp _
  have hf (c : P.Index → ℂ) : ‖∑ j, c j • f j‖ ^ 2 ≤ ∑ j, ‖c j‖ ^ 2 := by
    have he : ⇑(∑ j, c j • f j) =ᵐ[volume] fun x => ∑ j, c j • g.field R j x := by
      refine (Lp.coeFn_fun_finsetSum Finset.univ (fun j => c j • f j)).trans ?_
      have hfj (j : P.Index) : ⇑(f j) =ᵐ[volume] g.field R j :=
        (g.field_mem hR j).coeFn_toLp
      filter_upwards [ae_all_iff.mpr hfj, ae_all_iff.mpr fun j => Lp.coeFn_smul (c j) (f j)]
        with x hx hs
      simp only [hs, Pi.smul_apply, hx]
    rw [RoundDrop.wave_norm he, g.field_synthesis hR]
    exact g.factor_contract c
  rw [← RoundDrop.wave_norm hv.coeFn_toLp]
  simp_rw [← HubbardRegion.Direct.gram_pair (g.field_mem hR _) hv]
  exact bessel_of_synthesis f hf (hv.toLp v)

/-- The localized upper bound in (4.1) only charges the test spinor on Ω. -/
theorem field_bessel_cells (hR : 0 < R) (v : Space d → Spinor) (hv : MemLp v 2 volume) :
    ∑ j, ‖∫ x, ⟪g.field R j x, v x⟫_ℂ‖ ^ 2 ≤ ∫ x in cells d R P.Ω, ‖v x‖ ^ 2 := by
  let S := cells d R P.Ω
  have hm : Measurable (siteAt d R) := by unfold siteAt; fun_prop
  have hs : MeasurableSet S := P.Ω.measurableSet.preimage hm
  have hp (j : P.Index) (x : Space d) :
      ⟪g.field R j x, S.indicator v x⟫_ℂ = ⟪g.field R j x, v x⟫_ℂ := by
    by_cases hx : x ∈ S
    · rw [Set.indicator_of_mem hx]
    · simp [g.field_off j hx]
  have hn (x : Space d) :
      ‖S.indicator v x‖ ^ 2 = S.indicator (fun y => ‖v y‖ ^ 2) x := by
    by_cases hx : x ∈ S <;> simp [hx]
  have h := g.field_bessel hR (S.indicator v) (hv.indicator hs.nullMeasurableSet)
  simp_rw [hp, hn] at h
  rwa [integral_indicator hs] at h

end OneDrop.Transfer.LatticePair

#print axioms OneDrop.Transfer.LatticePair.field_mem
#print axioms OneDrop.Transfer.LatticePair.field_measurable
#print axioms OneDrop.Transfer.LatticePair.field_off
#print axioms OneDrop.Transfer.LatticePair.field_compact
#print axioms OneDrop.Transfer.LatticePair.siteP_F
#print axioms OneDrop.Transfer.LatticePair.field_aligned
#print axioms OneDrop.Transfer.LatticePair.F_gram
#print axioms OneDrop.Transfer.LatticePair.field_kernel
#print axioms OneDrop.Transfer.LatticePair.field_rho
#print axioms OneDrop.Transfer.LatticePair.field_mass
#print axioms OneDrop.Transfer.LatticePair.factor_defect
#print axioms OneDrop.Transfer.LatticePair.factor_contract
#print axioms OneDrop.Transfer.LatticePair.field_synthesis
#print axioms OneDrop.Transfer.LatticePair.field_bessel
#print axioms OneDrop.Transfer.LatticePair.field_bessel_cells
