-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.SampleCov
public import OneDrop.WaveSlope
public import OneDrop.LocalTurn

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OneDrop.Shell

open HubbardCoexistence HubbardFerro OneDrop.Transfer
open HubbardRegion (Space Lattice Spinor)
open HubbardRegion.Trial (Rotation)
open scoped InnerProductSpace ComplexConjugate

variable {d : Dim} {ι : Type} [Fintype ι]

/-- The wall covariance conjugates the amplitude at the destination. -/
private lemma wall_moving {V : Type} (U : Rotation V) (x y : V) (a b : ι → ℂ) :
    (∑ i, ‖b i • U.first x y - a i • U.first y x‖ ^ 2) =
      (∑ i, a i * conj (a i)).re * ‖U.first y x‖ ^ 2 +
      (∑ i, b i * conj (b i)).re * ‖U.first x y‖ ^ 2 -
      2 * ((∑ i, a i * conj (b i)) * ⟪U.first x y, U.first y x⟫_ℂ).re := by
  change (∑ i, U.moving x y (a i) (b i)) = _
  simp only [U.moving_eq, Finset.sum_mul, Complex.re_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_comm (conj (b i)) (a i)]
  simp only [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]

/-- Each cutoff only constrains the spin at its own endpoint. -/
private lemma sea_moving {p q : ℝ} {u v b₀ : Spinor} (hb₀ : ‖b₀‖ = 1)
    (hu : p ≠ 0 → u = b₀) (hv : q ≠ 0 → v = b₀) (a b c : ℂ) :
    p * p * a.re * ‖u‖ ^ 2 + q * q * b.re * ‖v‖ ^ 2 -
      2 * (p * q * (c * ⟪v, u⟫_ℂ).re) =
    p ^ 2 * a.re + q ^ 2 * b.re - 2 * p * q * c.re := by
  by_cases hp : p = 0 <;> by_cases hq : q = 0
  · simp [hp, hq]
  · simp [hp, hv hq, hb₀, sq]
  · simp [hq, hu hp, hb₀, sq]
  · simp [hu hp, hv hq, inner_self_eq_norm_sq_to_K, hb₀]
    ring

/-- The moving price splits into the normalized wall sum and the scalar
cutoff sea price for any two sites, including coincident sites. -/
theorem move_split {R h : ℝ} {A : Finset (Lattice d)} {H : Space d → Bundle ι}
    {ψ : Space d → ℝ} {b : ↥A → Spinor} {U : Rotation ↥A} {b₀ : Spinor}
    (_hR : 0 < R) (_hb : ∀ z, ‖b z‖ = 1) (hb₀ : ‖b₀‖ = 1)
    (hfix : ∀ z : ↥A, ψ (scaledPoint R z.val) ≠ 0 → ∀ w, U.first w z = b₀)
    (x y : ↥A) :
    let γ := sampleCov R A H ψ b h
    let ψx := ψ (scaledPoint R x.val)
    let ψy := ψ (scaledPoint R y.val)
    (γ x x).re * ‖U.first y x‖ ^ 2 + (γ y y).re * ‖U.first x y‖ ^ 2 -
      2 * (γ x y * ⟪U.first x y, U.first y x⟫_ℂ).re =
    ((1 + h) * R ^ d.toNat)⁻¹ *
      (∑ i, ‖sampleAmp R A H b i y • U.first x y -
        sampleAmp R A H b i x • U.first y x‖ ^ 2) +
    (ψx ^ 2 * (holeKernel (d := d) R x.val x.val).re +
      ψy ^ 2 * (holeKernel (d := d) R y.val y.val).re -
      2 * ψx * ψy * (holeKernel (d := d) R x.val y.val).re) := by
  intro γ ψx ψy
  have hsea := sea_moving (p := ψx) (q := ψy) hb₀
    (fun hx => hfix x hx y) (fun hy => hfix y hy x)
    (holeKernel (d := d) R x.val x.val) (holeKernel (d := d) R y.val y.val)
    (holeKernel (d := d) R x.val y.val)
  rw [← hsea, wall_moving U x y (fun i => sampleAmp R A H b i x)
    (fun i => sampleAmp R A H b i y)]
  simp only [γ, ψx, ψy, sampleCov, Matrix.of_apply, add_mul, Complex.add_re,
    mul_assoc, Complex.re_ofReal_mul]
  ring

end OneDrop.Shell

#print axioms OneDrop.Shell.move_split
