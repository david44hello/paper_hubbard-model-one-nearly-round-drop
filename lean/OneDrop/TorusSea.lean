-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.LiftFree
public import OneDrop.WaveSlope
import all OneDrop.ShellOperator
import Mathlib

@[expose] public section
noncomputable section

namespace OneDrop.Shell

open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface MeasureTheory
open HubbardRegion (Direction Lattice Space pauliProject)
open HubbardRegion.Trial (Rotation)
open RoundDrop.SpinFrame (baseSpinor baseSpinor_norm)
open RoundDrop.Faces.Packets (frequencies frequency)
open scoped Classical InnerProductSpace ComplexConjugate

variable {d : Dim} {A : Finset (Lattice d)} {p : Direction} {R : ℝ}

/-! ### The polarized sea restricted to an arbitrary finite lattice set -/

private lemma lift_sea (hp : ‖p‖ = 1) (hR : seaSamplingThreshold d ≤ R)
    (A : Finset (Lattice d)) :
    ∃ Φ : ElectronOp ↥A, IsState Φ ∧ LinearMap.range Φ ≤ projectedSpace ↥A ∧
      (∀ x : ↥A, stateExpect (emptyOp x) Φ = rhoStarConst d / R ^ d.toNat) ∧
      ∀ n : ℕ, ∀ i j : Fin n → ↥A × Fin 2, moment Φ i j =
        Matrix.det (Matrix.of fun k l : Fin n =>
          seaCovariance p R (i k).1.val (j l).1.val (i k).2 (j l).2) := by
  let U : Rotation ↥A :=
    ⟨fun _ => baseSpinor p, fun _ _ => 0, fun _ => baseSpinor_norm hp, by simp⟩
  have hs (X : Finset ↥A) (x : ↥A) : U.spin X x = baseSpinor p := by
    simp [Rotation.spin, Rotation.correction, HubbardRegion.Trial.normalize, U,
      baseSpinor_norm hp]
  have ht : ∀ x ∈ (Set.univ : Set ↥A), ∀ X, U.spin X x = baseSpinor p ∧
      U.spin (insert x X) = U.spin X :=
    fun x _ X => ⟨hs X x, funext fun z => (hs _ z).trans (hs X z).symm⟩
  obtain ⟨Φ, hΦ⟩ := lift_free alternating_sq alternating_edge
    (holeCompression_posSemidef (d := d) R A)
    (holeCompression_compl_posSemidef (d := d) R A) U ht
  refine ⟨Φ, hΦ.state, hΦ.range, ?_, ?_⟩
  · intro x
    rw [hΦ.vacancy, holeCompression_apply, holeKernel_diagonal hR, Complex.ofReal_re]
  intro n i j
  rw [hΦ.moments n i j (fun _ => ⟨Set.mem_univ _, Set.mem_univ _⟩)]
  apply congrArg Matrix.det
  ext k l
  exact sea_entry hp (holeCompression_apply (d := d) R A (i k).1 (j l).1) _ _

/-! ### Compression and the first moment -/

variable {Φ : ElectronOp ↥A}

private lemma sea_hop_sum (hm : ∀ i j : Fin 1 → ↥A × Fin 2, moment Φ i j =
    Matrix.det (Matrix.of fun k l : Fin 1 =>
      seaCovariance p R (i k).1.val (j l).1.val (i k).2 (j l).2)) (x y : ↥A) :
    (∑ σ : Fin 2, stateExpect (create (x, σ) * annihilate (y, σ)) Φ) =
      (if x = y then 1 else 0) -
        alternating A x * alternating A y * (holeKernel (d := d) R x.val y.val).re := by
  have hσ (σ : Fin 2) : stateExpect (create (x, σ) * annihilate (y, σ)) Φ =
      (seaCovariance p R x.val y.val σ σ).re := by
    simpa only [stateExpect, moment, show List.finRange 1 = [0] from rfl,
      List.reverse_singleton, List.map_singleton, List.prod_singleton, Matrix.det_fin_one,
      Matrix.of_apply] using congrArg Complex.re (hm (fun _ => (x, σ)) (fun _ => (y, σ)))
  have htrace : (∑ σ : Fin 2, pauliProject p (EuclideanSpace.single σ 1) σ) = 1 := by
    rw [Fin.sum_univ_two, HubbardRegion.Pieces.pauliProject_zero,
      HubbardRegion.Pieces.pauliProject_one]
    simp [EuclideanSpace.single]
    ring
  have he (z : ↥A) : stagger z.val = (alternating A z : ℂ) := by
    simp [alternating, stagger, apply_ite Complex.ofReal]
  simp only [hσ, ← Complex.re_sum, seaCovariance, ← Finset.sum_mul, htrace,
    one_mul, he, ← Complex.ofReal_mul, Complex.sub_re, Complex.re_ofReal_mul,
    Subtype.val_inj, apply_ite Complex.re, Complex.one_re, Complex.zero_re]

private lemma sea_bond_eq (hs : IsState Φ) (hr : LinearMap.range Φ ≤ projectedSpace ↥A)
    (hv : ∀ x : ↥A, stateExpect (emptyOp x) Φ = rhoStarConst d / R ^ d.toNat)
    (hm : ∀ i j : Fin 1 → ↥A × Fin 2, moment Φ i j =
      Matrix.det (Matrix.of fun k l : Fin 1 =>
        seaCovariance p R (i k).1.val (j l).1.val (i k).2 (j l).2)) (x y : ↥A) :
    stateExpect (kineticBond x y) Φ =
      2 * (rhoStarConst d / R ^ d.toNat - (if x = y then 1 else 0) +
        alternating A x * alternating A y * (holeKernel (d := d) R x.val y.val).re) := by
  have hadd (B C : ElectronOp ↥A) :
      stateExpect (B + C) Φ = stateExpect B Φ + stateExpect C Φ := by
    simp only [stateExpect, add_mul, map_add, Complex.add_re]
  have hsub (B C : ElectronOp ↥A) :
      stateExpect (B - C) Φ = stateExpect B Φ - stateExpect C Φ := by
    simp only [stateExpect, sub_mul, map_sub, Complex.sub_re]
  have hsum (B : Fin 2 → ElectronOp ↥A) :
      stateExpect (∑ σ, B σ) Φ = ∑ σ, stateExpect (B σ) Φ := by
    simp only [stateExpect, Finset.sum_mul, map_sum, Complex.re_sum]
  unfold kineticBond
  dsimp only
  rw [hsub, hadd, hv, hv, ShellOperator.state_compress hs hr, hsum]
  simp only [hadd, Finset.sum_add_distrib, sea_hop_sum hm]
  rw [← holeKernel_conj R x.val y.val, Complex.conj_re]
  simp only [show y = x ↔ x = y from eq_comm]
  ring

/-! ### Directional cost of the spherical band -/

private lemma waveSlope_swap (i j : Fin d.toNat) : waveSlope d i = waveSlope d j := by
  let e : Space d ≃ₗᵢ[ℝ] Space d :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap i j)
  have hs (ξ : Space d) : frequency (e ξ) j = frequency ξ i := by
    change (2 * Real.pi) * ξ ((Equiv.swap i j).symm j) = (2 * Real.pi) * ξ i
    simp
  have h := e.measurePreserving.setIntegral_preimage_emb
    e.toHomeomorph.measurableEmbedding (fun ξ => (frequency ξ j) ^ 2)
    (RoundDrop.band d (kappaConst d))
  rw [RoundDrop.band_eq (Sec1.kappaConst_pos d), LinearIsometryEquiv.preimage_ball,
    map_zero] at h
  simp only [waveSlope, frequencies, RoundDrop.band_eq (Sec1.kappaConst_pos d)]
  simpa only [hs] using h

/-- Each coordinate contributes an equal share of the kinetic integral. -/
theorem waveSlope_isotropic (d : Dim) (i : Fin d.toNat) :
    (d.toNat : ℝ) * waveSlope d i = kappaConst d * rhoStarConst d - RoundDrop.aCost d := by
  rw [← sum_waveSlope]
  calc
    _ = ∑ _ : Fin d.toNat, waveSlope d i := by simp
    _ = _ := Finset.sum_congr rfl fun j _ => waveSlope_swap i j

private lemma holeKernel_norm_le (hR : seaSamplingThreshold d ≤ R) (x y : Lattice d) :
    ‖holeKernel (d := d) R x y‖ ≤ rhoStarConst d / R ^ d.toNat := by
  have hp := (seaSamplingThreshold_pos d).trans_le hR
  rw [holeKernel_sampling hR, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (by positivity), div_eq_inv_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold fourierKernel
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  simp [Complex.norm_exp, RoundDrop.band_volume d (Sec1.kappaConst_pos d), rhoStarConst]

/-- The sampled edge estimate, with the spherical cost divided among the axes. -/
theorem holeKernel_adj_le (hR : seaSamplingThreshold d ≤ R) {x y : ↥A}
    (hxy : (latSubGraph A).Adj x y) :
    2 * (rhoStarConst d / R ^ d.toNat - (holeKernel (d := d) R x.val y.val).re) ≤
      (kappaConst d * rhoStarConst d - RoundDrop.aCost d) /
        (d.toNat * R ^ (d.toNat + 2)) := by
  have hp := (seaSamplingThreshold_pos d).trans_le hR
  have hd : 0 < (d.toNat : ℝ) := by cases d <;> norm_num [Dim.toNat]
  obtain ⟨i, hi⟩ := hxy
  have h : 2 * (rhoStarConst d - R ^ d.toNat * (holeKernel (d := d) R x.val y.val).re)
      ≤ R⁻¹ ^ 2 * waveSlope d i := by
    rcases hi with hi | hi
    · rw [hi]
      exact (holeKernel_edge hR x.val i).2.2
    rw [← holeKernel_conj R y.val x.val, Complex.conj_re, hi]
    exact (holeKernel_edge hR y.val i).2.2
  rw [← waveSlope_isotropic d i, pow_add, mul_div_mul_left _ _ hd.ne',
    mul_comm (R ^ d.toNat) (R ^ 2), div_mul_eq_div_div,
    div_eq_inv_mul (waveSlope d i) (R ^ 2), ← inv_pow]
  apply (le_div_iff₀ (pow_pos hp d.toNat)).mpr
  rw [mul_assoc, sub_mul, div_mul_cancel₀ _ (pow_ne_zero _ hp.ne'), mul_comm _ (R ^ d.toNat)]
  exact h

/-- The polarized sea on any finite lattice set. The uniform estimate applies to
arbitrary pairs, while every lattice edge has the sharp directional bound. -/
theorem exists_lattice_sea (p : Direction) (hp : ‖p‖ = 1) (R : ℝ)
    (hR : seaSamplingThreshold d ≤ R) (A : Finset (Lattice d)) :
    ∃ Φ : ElectronOp ↥A, IsState Φ ∧ LinearMap.range Φ ≤ projectedSpace ↥A ∧
      (∀ x : ↥A, stateExpect (emptyOp x) Φ = rhoStarConst d / R ^ d.toNat) ∧
      (∀ n : ℕ, ∀ i j : Fin n → ↥A × Fin 2, moment Φ i j =
        Matrix.det (Matrix.of fun k l : Fin n =>
          seaCovariance p R (i k).1.val (j l).1.val (i k).2 (j l).2)) ∧
      ∀ x y : ↥A, stateExpect (kineticBond x y) Φ ≤ 4 * rhoStarConst d / R ^ d.toNat ∧
        ((latSubGraph A).Adj x y → stateExpect (kineticBond x y) Φ ≤
          (kappaConst d * rhoStarConst d - RoundDrop.aCost d) /
            (d.toNat * R ^ (d.toNat + 2))) := by
  obtain ⟨Φ, hs, hr, hv, hm⟩ := lift_sea hp hR A
  refine ⟨Φ, hs, hr, hv, hm, fun x y => ?_⟩
  rw [sea_bond_eq hs hr hv (hm 1) x y]
  constructor
  · have ha (z : ↥A) : |alternating A z| = 1 := by
      unfold alternating
      split <;> simp
    have hu : alternating A x * alternating A y * (holeKernel (d := d) R x.val y.val).re ≤
        rhoStarConst d / R ^ d.toNat := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul, abs_mul, ha, ha, one_mul, one_mul]
      exact (Complex.abs_re_le_norm _).trans (holeKernel_norm_le hR _ _)
    have hi : (0 : ℝ) ≤ (if x = y then 1 else 0) := by split <;> norm_num
    rw [mul_div_assoc]
    linarith only [hi, hu]
  intro hxy
  rw [ite_eq_right hxy.ne, sub_zero, alternating_edge x y hxy, neg_one_mul, ← sub_eq_add_neg]
  exact holeKernel_adj_le hR hxy

#print axioms waveSlope_isotropic
#print axioms holeKernel_adj_le
#print axioms exists_lattice_sea

end OneDrop.Shell
