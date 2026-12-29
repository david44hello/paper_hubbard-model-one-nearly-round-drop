-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.MainClaims
public import OneDrop.Transfer

@[expose] public section
noncomputable section

namespace OneDrop.SeaCost

open MeasureTheory HubbardCoexistence HubbardFerro OneDrop.Transfer
open HubbardRegion (Space Spinor axis alpha)
open RoundDrop (aCost)
open scoped Classical Matrix ComplexOrder ENNReal

variable {d : Dim} {P : Lines d} {m : ℕ}

/-! Algebra on a single bond. The scalar kernels in Transfer use counting measure.
We keep that normalization until conversion to differenceCost. -/

def weight (A X : SpinMatrix) : ℝ := (A * X).trace.re

def quad {ι : Type} [Fintype ι] (A : SpinMatrix) (V : Matrix (Fin 2) ι ℂ) : ℝ :=
  weight A (V * Vᴴ)

def inc (G : SiteZ d → SiteZ d → SpinMatrix) (x y : SiteZ d) :=
  G y y - G y x - (G x y - G x x)

def cols (v : Fin m → SiteZ d → Spinor) (x : SiteZ d) : Matrix (Fin 2) (Fin m) ℂ :=
  Matrix.of fun i k => v k x i

lemma weight_add (A X Y : SpinMatrix) : weight A (X + Y) = weight A X + weight A Y := by
  simp [weight, Matrix.mul_add]

lemma weight_smul (A X : SpinMatrix) (r : ℝ) :
    weight A ((r : ℂ) • X) = r * weight A X := by
  simp [weight, Matrix.trace_smul]

lemma inc_add (G F : SiteZ d → SiteZ d → SpinMatrix) (x y : SiteZ d) :
    inc (fun u z => G u z + F u z) x y = inc G x y + inc F x y := by
  ext i j
  simp only [inc, Matrix.add_apply, Matrix.sub_apply]
  ring

lemma inc_gram {ι : Type} [Fintype ι] (V : SiteZ d → Matrix (Fin 2) ι ℂ) (x y : SiteZ d) :
    inc (fun u z => V u * (V z)ᴴ) x y = (V y - V x) * (V y - V x)ᴴ := by
  simp only [inc, Matrix.conjTranspose_sub, Matrix.mul_sub, Matrix.sub_mul]
  abel

lemma modulated_eq (v : Fin m → SiteZ d → Spinor) (K : SiteZ d → ℂ) (x y : SiteZ d) :
    modulated d v K x y = K (x - y) • (cols v x * (cols v y)ᴴ) := by
  ext i j
  simp [modulated, cols, Matrix.mul_apply, Finset.mul_sum, mul_assoc]

/-- The matrix version of (s:eq:modulated), before contraction with the bond
matrix. Both off-diagonal values are required to equal the same real number. -/
theorem bond_modulation (v : Fin m → SiteZ d → Spinor) (K : SiteZ d → ℂ)
    (x y : SiteZ d) {p q : ℝ}
    (h₀ : K 0 = p) (hxy : K (x - y) = q) (hyx : K (y - x) = q) :
    inc (modulated d v K) x y =
      (q : ℂ) • ((cols v y - cols v x) * (cols v y - cols v x)ᴴ) +
      ((p - q : ℝ) : ℂ) • (cols v x * (cols v x)ᴴ + cols v y * (cols v y)ᴴ) := by
  rw [← inc_gram (cols v)]
  simp only [inc, modulated_eq, sub_self, h₀, hxy, hyx, Complex.ofReal_sub,
    sub_smul, smul_add, smul_sub]
  abel

theorem bond_weight (A : SpinMatrix) (v : Fin m → SiteZ d → Spinor)
    (K : SiteZ d → ℂ) (x y : SiteZ d) {p q : ℝ}
    (h₀ : K 0 = p) (hxy : K (x - y) = q) (hyx : K (y - x) = q) :
    weight A (inc (modulated d v K) x y) =
      q * quad A (cols v y - cols v x) +
        (p - q) * (quad A (cols v x) + quad A (cols v y)) := by
  rw [bond_modulation v K x y h₀ hxy hyx, weight_add, weight_smul, weight_smul, weight_add]
  rfl

lemma quad_nonneg {ι : Type} [Fintype ι] {A : SpinMatrix}
    (hA : A.PosSemidef) (V : Matrix (Fin 2) ι ℂ) : 0 ≤ quad A V := by
  unfold quad weight
  rw [← Matrix.mul_assoc, Matrix.trace_mul_cycle]
  exact (Complex.nonneg_iff.mp (hA.conjTranspose_mul_mul_same V).trace_nonneg).1

lemma quad_mono {ι : Type} [Fintype ι] {A B : SpinMatrix}
    (h : (B - A).PosSemidef) (V : Matrix (Fin 2) ι ℂ) : quad A V ≤ quad B V := by
  have hh := quad_nonneg h V
  simpa [quad, weight, Matrix.sub_mul, sub_nonneg] using hh

lemma line_psd (P : Lines d) (x : SiteZ d) :
    (P.line x).PosSemidef ∧ (1 - P.line x).PosSemidef := by
  have hproj : (rankOneProj (P.χ x)).PosSemidef ∧ (1 - rankOneProj (P.χ x)).PosSemidef := by
    let X : Matrix (Fin 2) Unit ℂ := Matrix.of fun i _ => P.χ x i
    have hx : Xᴴ * X = 1 := by
      ext i j
      have hu := congrArg Complex.ofReal (P.unit x)
      simp only [Complex.ofReal_sum, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj,
        Complex.ofReal_one] at hu
      simpa [X, Matrix.mul_apply, mul_comm] using hu
    have he : rankOneProj (P.χ x) = X * Xᴴ := by
      ext i j
      simp [rankOneProj, X, Matrix.mul_apply]
    rw [he]
    refine ⟨Matrix.posSemidef_self_mul_conjTranspose _, ?_⟩
    have hi : X * Xᴴ * (X * Xᴴ) = X * Xᴴ := by
      rw [← Matrix.mul_assoc, Matrix.mul_assoc X Xᴴ X, hx, Matrix.mul_one]
    have h := Matrix.posSemidef_self_mul_conjTranspose (1 - X * Xᴴ)
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub,
      Matrix.mul_one, hi, sub_self, sub_zero] at h
    exact h
  unfold Lines.line Lines.siteP
  split_ifs
  all_goals first | exact hproj | simp [Matrix.PosSemidef.one, Matrix.PosSemidef.zero]
lemma real_nonneg {r : ℝ} (h : 0 ≤ r) : 0 ≤ (r : ℂ) :=
  Complex.nonneg_iff.mpr ⟨h,rfl⟩


lemma bond_mono (P : Lines d) {a b : ℝ} (hab : a ≤ b) (δ : ℝ) (x y : SiteZ d) :
    (P.bond b δ x y - P.bond a δ x y).PosSemidef := by
  unfold Lines.bond
  dsimp only
  split
  · rw [sub_self]
    exact Matrix.PosSemidef.zero
  · have e :
        (b : ℂ) • (1 : SpinMatrix) + (((1-b)/2 : ℝ) : ℂ) • (P.line x + P.line y) -
          ((a : ℂ) • (1 : SpinMatrix) + (((1-a)/2 : ℝ) : ℂ) • (P.line x + P.line y)) =
        (((b-a)/2 : ℝ) : ℂ) • ((1 - P.line x) + (1 - P.line y)) := by
      ext i j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      push_cast
      ring
    rw [e]
    exact ((line_psd P x).2.add (line_psd P y).2).smul
      (real_nonneg (by linarith))

lemma bond_bounds (P : Lines d) {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (δ : ℝ) (x y : SiteZ d) :
    (P.bond a δ x y).PosSemidef ∧ (1 - P.bond a δ x y).PosSemidef := by
  have h1 : P.bond 1 δ x y = 1 := by simp [Lines.bond]
  refine ⟨?_, h1 ▸ bond_mono P ha.2 δ x y⟩
  unfold Lines.bond
  dsimp only
  split
  · exact Matrix.PosSemidef.one
  · exact (Matrix.PosSemidef.one.smul (real_nonneg ha.1)).add
      (((line_psd P x).1.add (line_psd P y).1).smul
        (real_nonneg (div_nonneg (sub_nonneg.mpr ha.2) (by norm_num))))

lemma alpha_range {a : ℝ} (ha : a ∈ Set.Ico (alpha0 d) (alpha d)) :
    a ∈ Set.Icc (0 : ℝ) 1 := by
  have hg : 0 ≤ HubbardRegion.gamma d := by
    cases d with
    | d2 =>
      rw [HubbardRegion.gamma, sub_nonneg, div_le_iff₀ Real.pi_pos]
      linarith [Real.pi_gt_three]
    | d3 =>
      unfold HubbardRegion.gamma
      apply integral_nonneg
      intro
      positivity
  have hb : alpha d ≤ 1 :=
    (div_le_one (by linarith : 0 < 1 + HubbardRegion.gamma d)).mpr (by linarith)
  have ht : thetaVal d < 1 := by cases d <;> norm_num [thetaVal]
  obtain ⟨h₁,h₂⟩ := ha
  unfold alpha0 at h₁
  exact ⟨by linarith, h₂.le.trans hb⟩

def rows (B : P.Kernel) (x : SiteZ d) : Matrix (Fin 2) P.Index ℂ :=
  if hx : x ∈ P.Ω then Matrix.of fun i j => B (⟨x,hx⟩,i) j else 0

lemma block_gram (B : P.Kernel) (x y : SiteZ d) :
    P.block (B * Bᴴ) x y = rows B x * (rows B y)ᴴ := by
  by_cases hx : x ∈ P.Ω <;> by_cases hy : y ∈ P.Ω <;>
    simp [Lines.block, rows, hx, hy]
  ext i j
  simp [Matrix.mul_apply]

lemma F_rows (g : LatticePair P) (R : ℝ) (x : Space d) :
    g.F R x = (Real.sqrt (R ^ d.toNat) : ℂ) • rows g.factor (siteAt d R x) := by
  by_cases h : siteAt d R x ∈ P.Ω
  · ext i j
    simp [LatticePair.F, rows, h]
  · simp [LatticePair.F, rows, h]

lemma kernel_gram (g : LatticePair P) :
    g.kernel = fun x y => rows g.factor x * (rows g.factor y)ᴴ := by
  funext x y
  exact block_gram g.factor x y

open scoped MatrixOrder Matrix.Norms.L2Operator in
lemma block_factor {H : P.Kernel} (hH : H.PosSemidef) :
    ∃ B : P.Kernel, P.block H = fun x y => rows B x * (rows B y)ᴴ := by
  have he : CFC.sqrt H * (CFC.sqrt H)ᴴ = H := by
    rw [← Matrix.star_eq_conjTranspose, (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg H)).star_eq]
    exact CFC.sqrt_mul_sqrt_self H hH.nonneg
  refine ⟨CFC.sqrt H, ?_⟩
  funext x y
  rw [← block_gram, he]

lemma differenceCost_eq (g : LatticePair P) {R : ℝ} (hR : 0 < R) (σ : ℝ)
    (A : SiteZ d → SiteZ d → SpinMatrix) (x y : Space d) :
    g.differenceCost R A σ x y =
      (σ ^ 2)⁻¹ * (R ^ d.toNat *
        weight (A (siteAt d R x) (siteAt d R y))
          (inc g.kernel (siteAt d R x) (siteAt d R y))) := by
  let t := σ⁻¹ * Real.sqrt (R ^ d.toNat)
  have hd : g.difference R σ x y =
      (t : ℂ) • (rows g.factor (siteAt d R y) - rows g.factor (siteAt d R x)) := by
    simp only [LatticePair.difference, F_rows, ← smul_sub, smul_smul, t,
      Complex.ofReal_mul, Complex.ofReal_inv]
  unfold LatticePair.differenceCost
  dsimp only
  rw [hd, kernel_gram, inc_gram, Matrix.conjTranspose_smul, Matrix.mul_smul,
    Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.trace_smul,
    Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Matrix.mul_assoc]
  simp only [weight, smul_eq_mul, Complex.re_ofReal_mul]
  dsimp [t]
  rw [mul_mul_mul_comm, ← sq, ← sq, Real.sq_sqrt (by positivity), inv_pow, mul_assoc]

/-- The two kernel errors imply a relative bound on a single bond.
D is the weighted squared difference, S the weighted sum at the endpoints,
N the unweighted sum. B and M include the common positive remainder. -/
lemma scalar_bond {p p' q q' b r s D S N B B' M : ℝ}
    (hb : 0 < b) (hr : 0 ≤ r) (hs : 0 ≤ s) (hs1 : s ≤ 1)
    (hq : b ≤ q) (hpq : q ≤ p)
    (h₀ : |p' - p| ≤ r * b) (hz : |(p' - q') - (p - q)| ≤ r * b * s)
    (hD : 0 ≤ D) (hS : 0 ≤ S) (hN : S ≤ N)
    (hB : q * D + (p - q) * S ≤ B) (hM : p * N ≤ M)
    (he : B' - B = (q' - q) * D + ((p' - q') - (p - q)) * S) :
    |B' - B| ≤ r * (2 * B + s * M) := by
  have hq' : |q' - q| ≤ 2 * r * b := by
    have hh := mul_le_mul_of_nonneg_left hs1 (mul_nonneg hr hb.le)
    rw [abs_le] at h₀ hz ⊢
    constructor <;> linarith
  have hDB : b * D ≤ B :=
    (mul_le_mul_of_nonneg_right hq hD).trans
      ((le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hpq) hS)).trans hB)
  have hSM : b * S ≤ M :=
    (mul_le_mul (hq.trans hpq) hN hS (hb.le.trans (hq.trans hpq))).trans hM
  rw [he]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg hD, abs_of_nonneg hS]
  refine (add_le_add (mul_le_mul_of_nonneg_right hq' hD)
    (mul_le_mul_of_nonneg_right hz hS)).trans ?_
  calc
    _ = r * (2 * (b * D) + s * (b * S)) := by ring
    _ ≤ _ := by gcongr

lemma scalar_diag {p p' b r N M M' : ℝ} (hr : 0 ≤ r)
    (hp : b ≤ p) (h₀ : |p' - p| ≤ r * b) (hN : 0 ≤ N)
    (hM : p * N ≤ M) (he : M' - M = (p' - p) * N) :
    |M' - M| ≤ r * M := by
  rw [he, abs_mul, abs_of_nonneg hN]
  refine (mul_le_mul_of_nonneg_right h₀ hN).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right hp hN).trans hM) hr

/-- Common parameters for the two seas at zero, in counting normalization.
The intended b and r are c/R^d and (C/ℓ)/c. -/
structure Diagonal (K J : SiteZ d → ℂ) (b r : ℝ) : Prop where
  lower_pos : 0 < b
  rate_nonneg : 0 ≤ r
  old_real : K 0 = ((K 0).re : ℂ)
  new_real : J 0 = ((J 0).re : ℂ)
  lower : b ≤ (K 0).re
  error : |(J 0).re - (K 0).re| ≤ r * b

structure Shift (K J : SiteZ d → ℂ) (b r σ : ℝ) (z : SiteZ d) : Prop where
  old_pos : K z = ((K z).re : ℂ)
  old_neg : K (-z) = ((K z).re : ℂ)
  new_pos : J z = ((J z).re : ℂ)
  new_neg : J (-z) = ((J z).re : ℂ)
  lower : b ≤ (K z).re
  upper : (K z).re ≤ (K 0).re
  error : |((J 0).re - (J z).re) - ((K 0).re - (K z).re)| ≤ r * b * σ ^ 2

variable {w : Scales d} {R : ℝ} {L : ℕ} [NeZero L] {g g' : LatticePair P}
  {H : P.Kernel} {v : Fin m → SiteZ d → Spinor} {b r : ℝ}

def density (g : LatticePair P) (x : SiteZ d) := (g.kernel x x).trace.re

lemma density_nonneg (g : LatticePair P) (x : SiteZ d) : 0 ≤ density g x := by
  rw [density, kernel_gram]
  exact (Complex.nonneg_iff.mp (Matrix.posSemidef_self_mul_conjTranspose _).trace_nonneg).1

lemma density_decomp {K : SiteZ d → ℂ} {p : ℝ} (hK : K 0 = p)
    (he : ∀ x y, g.kernel x y = P.block H x y + modulated d v K x y) (x : SiteZ d) :
    density g x = (P.block H x x).trace.re + p * quad 1 (cols v x) := by
  rw [density, he, modulated_eq, sub_self, hK]
  simp [quad, weight, Matrix.trace_smul]

lemma density_lb (h : seaReplacement w R L g g' H v)
    (h₀ : Diagonal (w.torusSea R L) (w.infiniteSea R) b r) (x : SiteZ d) :
    (w.torusSea R L 0).re * quad 1 (cols v x) ≤ density g x := by
  rw [density_decomp h₀.old_real h.2.1]
  apply le_add_of_nonneg_left
  obtain ⟨B,hB⟩ := block_factor h.1
  rw [hB]
  exact (Complex.nonneg_iff.mp (Matrix.posSemidef_self_mul_conjTranspose _).trace_nonneg).1

theorem density_error (h : seaReplacement w R L g g' H v)
    (h₀ : Diagonal (w.torusSea R L) (w.infiniteSea R) b r) (x : SiteZ d) :
    |density g' x - density g x| ≤ r * density g x := by
  apply scalar_diag h₀.rate_nonneg h₀.lower h₀.error
    (quad_nonneg Matrix.PosSemidef.one _) (density_lb h h₀ x)
  rw [density_decomp h₀.old_real h.2.1, density_decomp h₀.new_real h.2.2]
  ring

lemma cost_decomp {K : SiteZ d → ℂ} {p q : ℝ}
    (he : ∀ x y, g.kernel x y = P.block H x y + modulated d v K x y)
    (A : SpinMatrix) (x y : SiteZ d)
    (h₀ : K 0 = p) (hxy : K (x - y) = q) (hyx : K (y - x) = q) :
    weight A (inc g.kernel x y) = weight A (inc (P.block H) x y) +
      (q * quad A (cols v y - cols v x) +
        (p - q) * (quad A (cols v x) + quad A (cols v y))) := by
  rw [show g.kernel = _ from funext fun u => funext (he u), inc_add, weight_add,
    bond_weight A v K x y h₀ hxy hyx]

theorem bond_error (h : seaReplacement w R L g g' H v)
    (h₀ : Diagonal (w.torusSea R L) (w.infiniteSea R) b r)
    {A : SpinMatrix} (hA : A.PosSemidef) (hI : (1 - A).PosSemidef)
    (x y : SiteZ d) {σ : ℝ} (hσ : σ ^ 2 ≤ 1)
    (hz : Shift (w.torusSea R L) (w.infiniteSea R) b r σ (y - x)) :
    |weight A (inc g'.kernel x y) - weight A (inc g.kernel x y)| ≤
      r * (2 * weight A (inc g.kernel x y) + σ ^ 2 * (density g x + density g y)) := by
  have eo := cost_decomp h.2.1 A x y h₀.old_real
    (by rw [← neg_sub y x]; exact hz.old_neg : w.torusSea R L (x - y) =
      ((w.torusSea R L (y - x)).re : ℂ)) hz.old_pos
  have en := cost_decomp h.2.2 A x y h₀.new_real
    (by rw [← neg_sub y x]; exact hz.new_neg : w.infiniteSea R (x - y) =
      ((w.infiniteSea R (y - x)).re : ℂ)) hz.new_pos
  refine scalar_bond h₀.lower_pos h₀.rate_nonneg (sq_nonneg _) hσ hz.lower hz.upper
    h₀.error hz.error (quad_nonneg hA (cols v y - cols v x))
    (add_nonneg (quad_nonneg hA (cols v x)) (quad_nonneg hA (cols v y)))
    (add_le_add (quad_mono hI _) (quad_mono hI _)) ?_ ?_ ?_
  · rw [eo]
    apply le_add_of_nonneg_left
    obtain ⟨B,hB⟩ := block_factor h.1
    rw [hB, inc_gram]
    exact quad_nonneg hA _
  · rw [mul_add]
    exact add_le_add (density_lb h h₀ x) (density_lb h h₀ y)
  · rw [eo,en]
    ring

lemma trace_eq (g : LatticePair P) :
    g.trace = ∑ x ∈ P.Ω, density g x := by
  rw [← Finset.sum_coe_sort, LatticePair.trace]
  unfold Matrix.trace
  rw [Fintype.sum_prod_type, Complex.re_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp [density, LatticePair.kernel, Lines.block, x.property, Matrix.trace]

lemma trace_nonneg (g : LatticePair P) : 0 ≤ g.trace := by
  rw [trace_eq]
  exact Finset.sum_nonneg fun x _ => density_nonneg g x

theorem trace_error (h : seaReplacement w R L g g' H v)
    (h₀ : Diagonal (w.torusSea R L) (w.infiniteSea R) b r) :
    |g'.trace - g.trace| ≤ r * g.trace := by
  rw [trace_eq, trace_eq, ← Finset.sum_sub_distrib, Finset.mul_sum]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => density_error h h₀ x)

lemma scale_bond {X Y D t s : ℝ} (ht : 0 < t) (hs : 0 < s)
    (h : |Y - X| ≤ r * (2 * X + s * D)) :
    |s⁻¹ * (t * Y) - s⁻¹ * (t * X)| ≤
      r * (2 * (s⁻¹ * (t * X)) + t * D) := by
  rw [← mul_sub, ← mul_sub, abs_mul, abs_mul,
    abs_of_pos (inv_pos.mpr hs), abs_of_pos ht]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h ht.le)
    (inv_nonneg.mpr hs.le)).trans ?_
  exact le_of_eq (by field_simp)

lemma difference_error (h : seaReplacement w R L g g' H v)
    (h₀ : Diagonal (w.torusSea R L) (w.infiniteSea R) b r)
    (hR : 0 < R) {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) (δ : ℝ)
    (x y : Space d) {σ : ℝ} (hs : 0 < σ) (hσ : σ ^ 2 ≤ 1)
    (hz : Shift (w.torusSea R L) (w.infiniteSea R) b r σ
      (siteAt d R y - siteAt d R x)) :
    |g'.differenceCost R (P.bond a δ) σ x y - g.differenceCost R (P.bond a δ) σ x y| ≤
      r * (2 * g.differenceCost R (P.bond a δ) σ x y + (g.rho R x + g.rho R y)) := by
  rw [differenceCost_eq g' hR, differenceCost_eq g hR, LatticePair.rho,
    LatticePair.rho, ← mul_add]
  obtain ⟨hA,hI⟩ := bond_bounds P ha δ (siteAt d R x) (siteAt d R y)
  exact scale_bond (by positivity) (by positivity)
    (bond_error h h₀ hA hI _ _ hσ hz)

/-! The atomic measure permits arbitrary real integrands. -/

lemma ν_integrable (w : Scales d) (R : ℝ) (f : ℝ → ℝ) : Integrable f (w.ν R) := by
  apply integrable_finsetSum_measure.mpr
  intro i _
  apply integrable_finsetSum_measure.mpr
  intro k _
  exact (integrable_dirac (by finiteness)).smul_measure ENNReal.ofReal_ne_top

lemma ν_ae (w : Scales d) (hR : 0 < R) {p : ℝ → Prop}
    (h : ∀ k : ℕ, 1 ≤ k → k ≤ 2 ^ w.n * w.s R → p (k / R)) :
    ∀ᵐ σ ∂w.ν R, p σ := by
  apply ae_finsetSum_measure_iff.mpr
  intro i hi
  apply ae_finsetSum_measure_iff.mpr
  intro k hk
  apply Measure.ae_smul_measure
  rw [ae_dirac_eq]
  refine h k ?_ ?_
  · exact (Nat.one_le_iff_ne_zero.mpr (mul_ne_zero (by positivity)
      (Nat.ne_of_gt (w.first R hR)))).trans (Finset.mem_Ico.mp hk).1
  · refine (Finset.mem_Ico.mp hk).2.le.trans ?_
    rw [← mul_assoc, ← pow_succ']
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (Finset.mem_range.mp hi))

lemma ν_const (w : Scales d) (hR : 0 < R) (c : ℝ) :
    (∫ _ : ℝ, c ∂w.ν R) = c := by
  have hn : (w.n : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt w.blocks
  have hi := integrable_finsetSum_measure.mp (ν_integrable w R (fun _ => c))
  unfold Scales.ν
  rw [integral_finsetSum_measure hi]
  calc
    _ = ∑ _i ∈ Finset.range w.n, (w.n : ℝ)⁻¹ * c := by
      refine Finset.sum_congr rfl fun i him => ?_
      rw [integral_finsetSum_measure (integrable_finsetSum_measure.mp (hi i him))]
      let a := 2 ^ i * w.s R
      have ha : (a : ℝ) ≠ 0 := by
        have hs : 0 < w.s R := w.first R hR
        unfold a
        positivity
      change (∑ k ∈ Finset.Ico a (2*a), ∫ _ : ℝ, c ∂(ENNReal.ofReal
        ((w.n : ℝ)⁻¹ * (a : ℝ)⁻¹) • Measure.dirac ((k : ℝ) / R))) = _
      simp only [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (by positivity :
        0 ≤ (w.n : ℝ)⁻¹ * (a : ℝ)⁻¹), smul_eq_mul, Finset.sum_const, Nat.card_Ico,
        show 2*a-a = a by omega, nsmul_eq_mul]
      field_simp
    _ = _ := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      field_simp

/-! Exact spatial integration on half-open cells. -/

lemma cell_volume (hR : 0 < R) (z : SiteZ d) :
    MeasurableSet {x : Space d | siteAt d R x = z} ∧
    volume {x : Space d | siteAt d R x = z} = ENNReal.ofReal ((R ^ d.toNat)⁻¹) := by
  let e := (MeasurableEquiv.toLp 2 (Fin d.toNat → ℝ)).symm
  let l : Fin d.toNat → ℝ := fun i => (z i : ℝ) / R
  let u : Fin d.toNat → ℝ := fun i => ((z i : ℝ) + 1) / R
  let S := Set.univ.pi fun i => Set.Ico (l i) (u i)
  have hs : MeasurableSet S := MeasurableSet.univ_pi fun _ => measurableSet_Ico
  have he : {x : Space d | siteAt d R x = z} = e ⁻¹' S := by
    ext x
    change (fun i => ⌊R * x i⌋) = z ↔ ∀ i ∈ Set.univ, x i ∈ Set.Ico (l i) (u i)
    simp only [funext_iff, Int.floor_eq_iff, Set.mem_univ, forall_const, Set.mem_Ico,
      l, u, div_le_iff₀ hR, lt_div_iff₀ hR, mul_comm R]
  rw [he]
  refine ⟨hs.preimage e.measurable, ?_⟩
  rw [(EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp
    (Fin d.toNat)).measure_preimage hs.nullMeasurableSet]
  unfold S
  rw [Real.volume_pi_Ico]
  have hd : ∀ i, u i - l i = R⁻¹ := by intro i; unfold u l; ring
  simp only [hd, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← ENNReal.ofReal_pow (inv_nonneg.mpr hR.le), inv_pow]

lemma cell_sum (hR : 0 < R) (s : Finset (SiteZ d)) (f : SiteZ d → ℝ)
    (hf : ∀ z ∉ s, f z = 0) :
    Integrable (fun x : Space d => f (siteAt d R x)) ∧
    (∫ x : Space d, f (siteAt d R x)) = (R ^ d.toNat)⁻¹ * ∑ z ∈ s, f z := by
  let F (z : SiteZ d) :=
    {x : Space d | siteAt d R x = z}.indicator (fun _ => f z)
  have hi : ∀ z ∈ s, Integrable (F z) volume := by
    intro z _
    apply (integrable_indicator_iff (cell_volume hR z).1).mpr
    exact integrableOn_const (by rw [(cell_volume hR z).2]; exact ENNReal.ofReal_ne_top)
  have he : (fun x : Space d => f (siteAt d R x)) = fun x => ∑ z ∈ s, F z x := by
    funext x
    rw [Finset.sum_eq_single (siteAt d R x)]
    · simp [F]
    · intro y _ hy
      simp [F, Ne.symm hy]
    · intro hx
      simp [F, hf _ hx]
  rw [he]
  refine ⟨integrable_finsetSum s hi, ?_⟩
  rw [integral_finsetSum s hi, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  unfold F
  rw [integral_indicator_const _ (cell_volume hR z).1, Measure.real, (cell_volume hR z).2,
    ENNReal.toReal_ofReal (by positivity), smul_eq_mul]

lemma rho_integral (g : LatticePair P) (hR : 0 < R) :
    Integrable (g.rho R) ∧ (∫ x : Space d, g.rho R x) = g.trace := by
  have h := cell_sum hR P.Ω (density g) (by
    intro z hz
    simp [density, LatticePair.kernel, Lines.block, hz])
  change Integrable (fun x => R ^ d.toNat * density g (siteAt d R x)) ∧
    (∫ x : Space d, R ^ d.toNat * density g (siteAt d R x)) = g.trace
  refine ⟨h.1.const_mul _, ?_⟩
  rw [integral_const_mul, h.2, trace_eq, mul_inv_cancel_left₀ (by positivity)]

def aligned (d : Dim) (R : ℝ) (u : Space d) (z : SiteZ d) :=
  ∀ x : Space d, siteAt d R (x + u) = siteAt d R x + z

lemma aligned.neg {u : Space d} {z : SiteZ d} (h : aligned d R u z) :
    aligned d R (-u) (-z) := by
  intro x
  have he := h (x + -u)
  rw [neg_add_cancel_right] at he
  rw [he, add_neg_cancel_right]

lemma aligned_axis (hR : 0 < R) (i : Fin d.toNat) (k : ℕ) :
    aligned d R ((k / R : ℝ) • axis i) (Pi.single i (k : ℤ)) := by
  intro x
  funext j
  change ⌊R * (x j + (k / R : ℝ) * axis i j)⌋ =
    ⌊R * x j⌋ + (Pi.single i (k : ℤ) : SiteZ d) j
  rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ hR.ne']
  by_cases hij : j = i
  · subst j
    simp [axis, Int.floor_add_natCast]
  · simp [axis, hij]

lemma cost_integrable (g : LatticePair P) (A : SiteZ d → SiteZ d → SpinMatrix)
    (hR : 0 < R) (σ : ℝ) {u : Space d} {z : SiteZ d} (hu : aligned d R u z) :
    Integrable (fun x => g.differenceCost R A σ x (x + u)) := by
  let f := fun x => (σ ^ 2)⁻¹ * (R ^ d.toNat *
    weight (A x (x + z)) (inc g.kernel x (x + z)))
  let S := P.Ω ∪ P.Ω.image (fun x => x - z)
  have hf : ∀ x ∉ S, f x = 0 := by
    intro x hx
    have h₁ : x ∉ P.Ω := fun hh => hx (Finset.mem_union_left _ hh)
    have h₂ : x + z ∉ P.Ω := fun hh =>
      hx (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x + z,hh,add_sub_cancel_right _ _⟩))
    simp [f, weight, inc, LatticePair.kernel, Lines.block, h₁, h₂]
  unfold aligned at hu
  simp_rw [differenceCost_eq g hR, hu]
  exact (cell_sum hR S f hf).1

lemma Shift.neg {K J : SiteZ d → ℂ} {σ : ℝ} {z : SiteZ d} (h : Shift K J b r σ z) :
    Shift K J b r σ (-z) := by
  have e : (K (-z)).re = (K z).re := by rw [h.old_neg, Complex.ofReal_re]
  have f : (J (-z)).re = (J z).re := by rw [h.new_neg, Complex.ofReal_re]
  constructor
  · rw [e]; exact h.old_neg
  · rw [e,neg_neg]; exact h.old_pos
  · rw [f]; exact h.new_neg
  · rw [f,neg_neg]; exact h.new_pos
  · rw [e]; exact h.lower
  · rw [e]; exact h.upper
  · rw [e,f]; exact h.error

def side (g : LatticePair P) (A : SiteZ d → SiteZ d → SpinMatrix)
    (R σ : ℝ) (u : Space d) :=
  ∫ x : Space d, g.differenceCost R A σ x (x + u)

def both (g : LatticePair P) (A : SiteZ d → SiteZ d → SpinMatrix)
    (R : ℝ) (i : Fin d.toNat) (σ : ℝ) :=
  ∫ x : Space d, (g.differenceCost R A σ x (x + σ • axis i) +
    g.differenceCost R A σ x (x - σ • axis i)) / 2

def kinetic (g : LatticePair P) (w : Scales d) (R a δ : ℝ) :=
  ∑ i : Fin d.toNat, ∫ σ : ℝ, both g (P.bond a δ) R i σ ∂w.ν R

lemma both_eq (g : LatticePair P) (A : SiteZ d → SiteZ d → SpinMatrix)
    (hR : 0 < R) {σ : ℝ} {i : Fin d.toNat} {z : SiteZ d}
    (hu : aligned d R (σ • axis i) z) :
    both g A R i σ = (side g A R σ (σ • axis i) + side g A R σ (-(σ • axis i))) / 2 := by
  unfold both side
  simp only [sub_eq_add_neg]
  rw [integral_div, integral_add (cost_integrable g A hR σ hu)
    (cost_integrable g A hR σ hu.neg)]

lemma side_error (h : seaReplacement w R L g g' H v)
    (h₀ : Diagonal (w.torusSea R L) (w.infiniteSea R) b r)
    (hR : 0 < R) {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) (δ : ℝ)
    {σ : ℝ} (hs : 0 < σ) (hσ : σ ^ 2 ≤ 1) {u : Space d} {z : SiteZ d}
    (hu : aligned d R u z) (hz : Shift (w.torusSea R L) (w.infiniteSea R) b r σ z) :
    |side g' (P.bond a δ) R σ u - side g (P.bond a δ) R σ u| ≤
      r * (2 * side g (P.bond a δ) R σ u + 2 * g.trace) := by
  let F := fun (G : LatticePair P) (x : Space d) => G.differenceCost R (P.bond a δ) σ x (x + u)
  have hF : ∀ G, Integrable (F G) := fun G => cost_integrable G _ hR σ hu
  obtain ⟨hi,he⟩ := rho_integral g hR
  have ht : Integrable (fun x => g.rho R (x + u)) :=
    (measurePreserving_add_right volume u).integrable_comp_of_integrable hi
  change |(∫ x, F g' x) - ∫ x, F g x| ≤ r * (2 * (∫ x, F g x) + 2 * g.trace)
  rw [← integral_sub (hF g') (hF g)]
  refine abs_integral_le_integral_abs.trans ?_
  calc
    _ ≤ ∫ x, r * (2 * F g x + (g.rho R x + g.rho R (x + u))) := by
      apply integral_mono ((hF g').sub (hF g)).abs
        ((((hF g).const_mul 2).add (hi.add ht)).const_mul r)
      intro x
      exact difference_error h h₀ hR ha δ x (x+u) hs hσ
        (by rw [hu x, add_sub_cancel_left]; exact hz)
    _ = _ := by
      rw [integral_const_mul, integral_add ((hF g).const_mul 2)
        (show Integrable (fun x => g.rho R x + g.rho R (x + u)) from hi.add ht),
        integral_const_mul, integral_add hi ht, integral_add_right_eq_self (g.rho R), he,
        two_mul g.trace]

lemma both_error (h : seaReplacement w R L g g' H v)
    (h₀ : Diagonal (w.torusSea R L) (w.infiniteSea R) b r)
    (hR : 0 < R) {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) (δ : ℝ)
    {σ : ℝ} (hs : 0 < σ) (hσ : σ ^ 2 ≤ 1) {i : Fin d.toNat} {z : SiteZ d}
    (hu : aligned d R (σ • axis i) z) (hz : Shift (w.torusSea R L) (w.infiniteSea R) b r σ z) :
    |both g' (P.bond a δ) R i σ - both g (P.bond a δ) R i σ| ≤
      r * (2 * both g (P.bond a δ) R i σ + 2 * g.trace) := by
  rw [both_eq g' _ hR hu, both_eq g _ hR hu]
  have hp := side_error h h₀ hR ha δ hs hσ hu hz
  have hm := side_error h h₀ hR ha δ hs hσ hu.neg hz.neg
  rw [abs_le] at hp hm ⊢
  constructor <;> linarith

/-- Estimates on the integer axis shifts in the specified window. -/
def Steps (w : Scales d) (R : ℝ) (L : ℕ) [NeZero L] (b r : ℝ) : Prop :=
  ∀ (i : Fin d.toNat) (k : ℕ), 1 ≤ k → k ≤ 2 ^ w.n * w.s R →
    Shift (w.torusSea R L) (w.infiniteSea R) b r (k / R) (Pi.single i (k : ℤ))

theorem kinetic_error (h : seaReplacement w R L g g' H v)
    (h₀ : Diagonal (w.torusSea R L) (w.infiniteSea R) b r)
    (hsteps : Steps w R L b r)
    (hR : 0 < R) (he : w.epsilon R ≤ 1)
    {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) (δ : ℝ) :
    |kinetic g' w R a δ - kinetic g w R a δ| ≤
      r * (2 * kinetic g w R a δ + 2 * d.toNat * g.trace) := by
  let F := fun G i => both (P := P) G (P.bond a δ) R i
  have hi : ∀ i : Fin d.toNat,
      |(∫ σ, F g' i σ ∂w.ν R) - ∫ σ, F g i σ ∂w.ν R| ≤
        r * (2 * (∫ σ, F g i σ ∂w.ν R) + 2 * g.trace) := by
    intro i
    rw [← integral_sub (ν_integrable w R _) (ν_integrable w R _)]
    refine abs_integral_le_integral_abs.trans ?_
    calc
      _ ≤ ∫ σ, r * (2 * F g i σ + 2 * g.trace) ∂w.ν R := by
        apply integral_mono_ae (ν_integrable w R _) (ν_integrable w R _)
        apply ν_ae w hR
        intro k hk hk'
        have hpos : 0 < (k : ℝ) / R := div_pos (by exact_mod_cast hk : (0 : ℝ) < k) hR
        have hle : (k : ℝ) / R ≤ 1 :=
          (div_le_div_of_nonneg_right (Nat.cast_le.mpr hk') hR.le).trans he
        exact both_error h h₀ hR ha δ hpos (by nlinarith) (aligned_axis hR i k)
          (hsteps i k hk hk')
      _ = _ := by
        rw [integral_const_mul, integral_add (ν_integrable w R _) (ν_integrable w R _),
          integral_const_mul, ν_const w hR]
  unfold kinetic
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => hi i).trans ?_)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  dsimp only [F]
  exact le_of_eq (by ring)

lemma side_mono (g : LatticePair P) (hR : 0 < R)
    {a₀ a : ℝ} (ha : a₀ ≤ a) (δ σ : ℝ) {u : Space d} {z : SiteZ d} (hu : aligned d R u z) :
    side g (P.bond a₀ δ) R σ u ≤ side g (P.bond a δ) R σ u := by
  apply integral_mono (cost_integrable g _ hR σ hu) (cost_integrable g _ hR σ hu)
  intro x
  dsimp only
  rw [differenceCost_eq g hR, differenceCost_eq g hR, kernel_gram, inc_gram]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact quad_mono (bond_mono P ha δ _ _) _

theorem oneBodyEnergy_mono (g : LatticePair P) (w : Scales d) (hR : 0 < R)
    {a₀ a : ℝ} (ha : a₀ ≤ a) (δ : ℝ) :
    g.oneBodyEnergy w R a₀ δ ≤ g.oneBodyEnergy w R a δ := by
  unfold LatticePair.oneBodyEnergy LatticePair.form
  refine add_le_add (sub_le_sub ?_ le_rfl) le_rfl
  apply Finset.sum_le_sum
  intro i _
  apply integral_mono_ae (ν_integrable w R _) (ν_integrable w R _)
  apply ν_ae w hR
  intro k _ _
  have hu := aligned_axis hR i k
  change both g (P.bond a₀ δ) R i (k / R) ≤ both g (P.bond a δ) R i (k / R)
  rw [both_eq g _ hR hu, both_eq g _ hR hu]
  exact div_le_div_of_nonneg_right
    (add_le_add (side_mono g hR ha δ _ hu) (side_mono g hR ha δ _ hu.neg)) (by norm_num)

/-! Passing from the kinetic form to the full energy. -/

lemma form_eq (g : LatticePair P) (w : Scales d) (R a δ : ℝ) :
    g.oneBodyEnergy w R a δ =
      kinetic g w R a δ - w.kappa R * g.trace + aCost d * P.Ω.card / R ^ d.toNat := rfl

lemma volume_nonneg (P : Lines d) (w : Scales d) (hR : 0 < R) :
    0 ≤ aCost d * P.Ω.card / R ^ d.toNat := by
  rw [mul_div_right_comm, ← w.balance R hR]
  apply mul_nonneg _ (Nat.cast_nonneg _)
  apply mul_nonneg (sq_nonneg _)
  exact integral_nonneg fun _ => le_max_left _ _

/-- The common volume cancels in the difference. Its nonnegativity bounds
the original kinetic term in terms of the original energy and trace. -/
lemma energy_of_kinetic {T T' n n' Q Q' κ V D K : ℝ}
    (he : T = Q - κ * n + V) (he' : T' = Q' - κ * n' + V)
    (ht : 0 ≤ T) (hn : 0 ≤ n) (hv : 0 ≤ V) (hk : |κ| ≤ K)
    (hd : 0 ≤ D) (hr : 0 ≤ r)
    (htn : |n' - n| ≤ r * n) (hQ : |Q' - Q| ≤ r * (2 * Q + 2 * D * n)) :
    |T' - T| + |n' - n| ≤ r * (3 + 2 * D + 3 * K) * (T + n) := by
  have hkn : 0 ≤ K := (abs_nonneg _).trans hk
  have hub : Q ≤ T + K * n := by
    linarith [mul_le_mul_of_nonneg_right ((le_abs_self κ).trans hk) hn]
  have hdiff : T' - T = (Q' - Q) - κ * (n' - n) := by rw [he, he']; ring
  rw [hdiff]
  calc
    _ ≤ (|Q' - Q| + |κ * (n' - n)|) + |n' - n| := by
      exact add_le_add (abs_sub _ _) le_rfl
    _ ≤ (r * (2 * (T + K * n) + 2 * D * n) + K * (r * n)) + r * n := by
      rw [abs_mul]
      exact add_le_add (add_le_add (hQ.trans (by gcongr))
        (mul_le_mul hk htn (abs_nonneg _) hkn)) htn
    _ ≤ _ := by
      rw [mul_assoc r (3 + 2 * D + 3 * K)]
      have hle : 2 * (T + K * n) + 2 * D * n + K * n + n ≤
          (3 + 2 * D + 3 * K) * (T + n) := by
        nlinarith [mul_nonneg hd ht, mul_nonneg hkn ht]
      linarith only [mul_le_mul_of_nonneg_left hle hr]

theorem energy_error (h : seaReplacement w R L g g' H v)
    (h₀ : Diagonal (w.torusSea R L) (w.infiniteSea R) b r)
    (hsteps : Steps w R L b r)
    (hR : 0 < R) (he : w.epsilon R ≤ 1) {K : ℝ} (hk : |w.kappa R| ≤ K)
    {a : ℝ} (ha : a ∈ Set.Ico (alpha0 d) (alpha d)) (δ : ℝ)
    (hpos : 0 ≤ g.oneBodyEnergy w R (alpha0 d) δ) :
    |g'.oneBodyEnergy w R a δ - g.oneBodyEnergy w R a δ| + |g'.trace - g.trace| ≤
      r * (3 + 2 * d.toNat + 3 * K) * (g.oneBodyEnergy w R a δ + g.trace) :=
  energy_of_kinetic (form_eq g w R a δ) (form_eq g' w R a δ)
    (hpos.trans (oneBodyEnergy_mono g w hR ha.1 δ)) (trace_nonneg g) (volume_nonneg P w hR)
    hk (Nat.cast_nonneg _) h₀.rate_nonneg (trace_error h h₀)
    (kinetic_error h h₀ hsteps hR he (alpha_range ha) δ)

/-! Reality and evenness follow directly from inversion of momentum. -/

open scoped ComplexConjugate
open HubbardTexture (TorMom)
open UnitAddTorus (mFourier)

lemma character_neg {n : ℕ} (z : Fin n → ℤ) (t : TorMom n) :
    mFourier z (-t) = conj (mFourier z t) := by
  rw [← UnitAddTorus.mFourier_neg]
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, fourier_apply,
    Pi.neg_apply, smul_neg, neg_smul]

lemma fermi_even (n s : ℕ) (μ : ℝ) (t : TorMom d.toNat) :
    fermiInd d n s μ (-t) = fermiInd d n s μ t := by
  have he (z : Fin d.toNat → ℤ) : ‖mFourier z (-t) - 1‖ = ‖mFourier z t - 1‖ := by
    rw [character_neg, ← map_one (starRingEnd ℂ), ← map_sub, map_one]
    rw [starRingEnd_apply, norm_star]
  simp only [fermiInd, multiW, scaleAvg, he]

def wave (w : Scales d) (R : ℝ) (z : SiteZ d) (t : TorMom d.toNat) : ℂ :=
  mFourier z t * (fermiInd d w.n (w.s R) (w.μ R) t : ℂ)

lemma wave_neg (w : Scales d) (R : ℝ) (z : SiteZ d) (t : TorMom d.toNat) :
    wave w R z (-t) = conj (wave w R z t) := by
  rw [wave, wave, fermi_even, character_neg, map_mul, Complex.conj_ofReal]

lemma wave_flip (w : Scales d) (R : ℝ) (z : SiteZ d) (t : TorMom d.toNat) :
    wave w R (-z) t = conj (wave w R z t) := by
  rw [wave, wave, UnitAddTorus.mFourier_neg, map_mul, Complex.conj_ofReal]

theorem infiniteSea_real (w : Scales d) (R : ℝ) (z : SiteZ d) :
    w.infiniteSea R z = ((w.infiniteSea R z).re : ℂ) ∧
    w.infiniteSea R (-z) = ((w.infiniteSea R z).re : ℂ) := by
  have he : conj (w.infiniteSea R z) = w.infiniteSea R z := by
    change conj (∫ t, wave w R z t) = ∫ t, wave w R z t
    rw [← integral_conj]
    simp_rw [← wave_neg]
    have : (volume : Measure (TorMom d.toNat)).IsNegInvariant :=
      Measure.IsAddHaarMeasure.isNegInvariant_of_regular _
    exact integral_neg_eq_self _ _
  have hr := (Complex.conj_eq_iff_re.mp he).symm
  refine ⟨hr, ?_⟩
  rw [← hr, ← he]
  change (∫ t, wave w R (-z) t) = conj (∫ t, wave w R z t)
  simp_rw [wave_flip, integral_conj]

def momentum (k : FixedU.V d L) : TorMom d.toNat :=
  fun i => (((k i).val : ℝ) / L : ℝ)

lemma momentum_neg (k : FixedU.V d L) : momentum (-k) = -momentum k := by
  funext i
  simp only [momentum, Pi.neg_apply]
  by_cases h : k i = 0
  · simp [h]
  · have : NeZero (k i) := ⟨h⟩
    have hL : (L : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne L
    rw [ZMod.val_neg_of_ne_zero, Nat.cast_sub (ZMod.val_lt _).le, sub_div, div_self hL,
      AddCircle.coe_sub, AddCircle.coe_period, zero_sub]

lemma torusSea_eq (w : Scales d) (R : ℝ) (L : ℕ) [NeZero L] (z : SiteZ d) :
    w.torusSea R L z =
      (∑ k : FixedU.V d L, wave w R z (momentum k)) / (torusSites d L : ℂ) := rfl

theorem torusSea_real (w : Scales d) (R : ℝ) (L : ℕ) [NeZero L] (z : SiteZ d) :
    w.torusSea R L z = ((w.torusSea R L z).re : ℂ) ∧
    w.torusSea R L (-z) = ((w.torusSea R L z).re : ℂ) := by
  have he : conj (w.torusSea R L z) = w.torusSea R L z := by
    rw [torusSea_eq, map_div₀, map_natCast, map_sum]
    simp_rw [← wave_neg, ← momentum_neg]
    congr 1
    exact Equiv.sum_comp (Equiv.neg (FixedU.V d L)) (fun k => wave w R z (momentum k))
  have hr := (Complex.conj_eq_iff_re.mp he).symm
  refine ⟨hr, ?_⟩
  rw [← hr, ← he, torusSea_eq, torusSea_eq, map_div₀, map_natCast, map_sum]
  simp_rw [wave_flip]

theorem torusSea_le_zero_shift (w : Scales d) (R : ℝ) (L : ℕ) [NeZero L] (z : SiteZ d) :
    (w.torusSea R L z).re ≤ (w.torusSea R L 0).re := by
  have hpoint (t : TorMom d.toNat) : (wave w R z t).re ≤ (wave w R 0 t).re := by
    have hle : (mFourier z t).re ≤ 1 :=
      (Complex.re_le_norm _).trans
        ((ContinuousMap.norm_coe_le_norm _ t).trans UnitAddTorus.mFourier_norm.le)
    unfold wave fermiInd
    split <;> simp [UnitAddTorus.mFourier_zero, hle]
  rw [torusSea_eq, torusSea_eq, div_eq_mul_inv, div_eq_mul_inv,
    ← Complex.ofReal_natCast, ← Complex.ofReal_inv]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
    sub_zero, Complex.re_sum]
  exact mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun k _ => hpoint _) (by positivity)

/-- Rescaled real kernels, as in (s:eq:kernels). -/
def kernel (R : ℝ) (K : SiteZ d → ℂ) (z : SiteZ d) := R ^ d.toNat * (K z).re

/-- The two pointwise estimates of Lemma 5.1, needed only at the origin
and the positive axis steps of the form. The argument E is C / ℓ. -/
structure KernelErrors (w : Scales d) (R : ℝ) (L : ℕ) [NeZero L] (E : ℝ) : Prop where
  at_zero :
    |kernel R (w.torusSea R L) 0 - kernel R (w.infiniteSea R) 0| ≤ E
  increment : ∀ (i : Fin d.toNat) (k : ℕ), 1 ≤ k → k ≤ 2 ^ w.n * w.s R →
    let z : SiteZ d := Pi.single i (k : ℤ)
    |(kernel R (w.torusSea R L) 0 - kernel R (w.torusSea R L) z) -
      (kernel R (w.infiniteSea R) 0 - kernel R (w.infiniteSea R) z)| ≤ E * (k / R) ^ 2

/-- This lower bound in the proof of Lemma 5.1 is separate from the
two approximation errors. We include the zero shift. -/
def TorusLower (w : Scales d) (R : ℝ) (L : ℕ) [NeZero L] (c : ℝ) : Prop :=
  ∀ (i : Fin d.toNat) (k : ℕ), k ≤ 2 ^ w.n * w.s R →
    c ≤ kernel R (w.torusSea R L) (Pi.single i (k : ℤ))

lemma scale_error {x y E c t s : ℝ} (ht : 0 < t) (hc : 0 < c)
    (h : |t * x - t * y| ≤ E * s) :
    |y - x| ≤ E / c * (c / t) * s := by
  rw [← mul_sub, abs_mul, abs_of_pos ht, abs_sub_comm x y] at h
  have eh : E / c * (c / t) * s = E * s / t := by field_simp
  rw [eh, le_div_iff₀ ht, mul_comm]
  exact h

lemma kernel_inputs {c E : ℝ} (hR : 0 < R) (hc : 0 < c)
    (herr : KernelErrors w R L E) (hl : TorusLower w R L c) :
    Diagonal (w.torusSea R L) (w.infiniteSea R) (c / R ^ d.toNat) (E / c) ∧
    Steps w R L (c / R ^ d.toNat) (E / c) := by
  have ht : 0 < R ^ d.toNat := by positivity
  have hl' (i : Fin d.toNat) (k : ℕ) (hk : k ≤ 2 ^ w.n * w.s R) :
      c / R ^ d.toNat ≤ (w.torusSea R L (Pi.single i (k : ℤ))).re := by
    rw [div_le_iff₀ ht, mul_comm]
    exact hl i k hk
  constructor
  · refine ⟨div_pos hc ht, div_nonneg ((abs_nonneg _).trans herr.at_zero) hc.le,
      (torusSea_real _ _ _ _).1, (infiniteSea_real _ _ _).1, ?_, ?_⟩
    · let i : Fin d.toNat := ⟨0, by cases d <;> decide⟩
      simpa using hl' i 0 (Nat.zero_le _)
    · have h := herr.at_zero
      unfold kernel at h
      simpa using (scale_error (s := 1) (E := E) ht hc (by simpa using h)
        (x := (w.torusSea R L 0).re) (y := (w.infiniteSea R 0).re))
  · intro i k hk hk'
    let z : SiteZ d := Pi.single i (k : ℤ)
    obtain ⟨ho,ho'⟩ := torusSea_real w R L z
    obtain ⟨hn,hn'⟩ := infiniteSea_real w R z
    refine ⟨ho,ho',hn,hn',hl' i k hk',torusSea_le_zero_shift w R L z,?_⟩
    apply scale_error ht hc
    rw [mul_sub, mul_sub]
    exact herr.increment i k hk hk'

/-- Lemma 5.1 for the chosen parameters. The lower bound and both errors
are in rescaled units. Only the initial energy at the midpoint needs to be
nonnegative. No restriction on the support cube enters this implication. -/
theorem difference_of_kernel_estimates {c C ℓ K a δ : ℝ}
    (hR : 0 < R) (he : w.epsilon R ≤ 1) (hk : |w.kappa R| ≤ K)
    (hc : 0 < c) (herr : KernelErrors w R L (C / ℓ)) (hl : TorusLower w R L c)
    (ha : a ∈ Set.Ico (alpha0 d) (alpha d))
    (hpos : 0 ≤ g.oneBodyEnergy w R (alpha0 d) δ)
    (h : seaReplacement w R L g g' H v) :
    |g'.oneBodyEnergy w R a δ - g.oneBodyEnergy w R a δ| + |g'.trace - g.trace| ≤
      (C / c * (3 + 2 * d.toNat + 3 * K)) / ℓ * (g.oneBodyEnergy w R a δ + g.trace) := by
  obtain ⟨h₀,hsteps⟩ := kernel_inputs hR hc herr hl
  refine (energy_error h h₀ hsteps hR he hk ha δ hpos).trans (le_of_eq ?_)
  ring

end OneDrop.SeaCost
