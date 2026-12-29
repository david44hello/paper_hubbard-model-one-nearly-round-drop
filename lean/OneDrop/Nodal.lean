-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.MainClaims

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OneDrop.Nodal

open Filter Topology MeasureTheory HubbardCoexistence
open HubbardRegion (Space axis)
open scoped Classical ContDiff FourierTransform InnerProductSpace

variable {d : Dim}
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-! ## The domain and the weight in Section 4.2 -/

/-- The Hilbert-valued weak Sobolev condition on the whole Euclidean space.
This unfolds to `RoundDrop.WeakFourier.H1H G g` with `n = d.toNat`.
The gradient is specified by weak derivatives of the given representative. -/
def HilbertH1 (G : Space d → H) (g : Fin d.toNat → Space d → H) : Prop :=
  MemLp G 2 volume ∧
    ∀ a, MemLp (g a) 2 volume ∧
      LocallyIntegrable G volume ∧ LocallyIntegrable (g a) volume ∧
      ∀ φ : Space d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
        (∫ x, φ x • g a x) =
          -(∫ x, (fderiv ℝ φ x (axis (d := d) a)) • G x)

/-- The paper's angular frequency is q = 2πξ.
Use the Plancherel transform on L², with no L¹ assumption on G. -/
def BandH1 (t : ℝ) (G : Space d → H)
    (g : Fin d.toNat → Space d → H) : Prop :=
  ∃ h : HilbertH1 G g,
    ∀ᵐ ξ : Space d ∂volume, 2 / t < 2 * Real.pi * ‖ξ‖ →
      (𝓕 (h.1.toLp G) : Lp H 2 (volume : Measure (Space d))) ξ = 0

def profile (d : Dim) (z : Space d) : ℝ :=
  ((1 + ‖z‖ ^ 2) ^ d.toNat)⁻¹

/-- The normalized weight ϖ of (4.2)'s nodal estimate. -/
def varpi (d : Dim) (z : Space d) : ℝ :=
  profile d z / (∫ w, profile d w)

def kernel (d : Dim) (t : ℝ) (z : Space d) : ℝ :=
  (t ^ d.toNat)⁻¹ * varpi d (t⁻¹ • z)

def gradSq (g : Fin d.toNat → Space d → H) (x : Space d) : ℝ :=
  ∑ a, ‖g a x‖ ^ 2

def total (g : Fin d.toNat → Space d → H) : ℝ :=
  ∫ x, gradSq g x

/-- The nonnegative square root of the weighted local gradient energy. -/
def ebar (t : ℝ) (g : Fin d.toNat → Space d → H) (x : Space d) : ℝ :=
  Real.sqrt (∫ y, kernel d t (x - y) * gradSq g y)

def cutRadius (t θ : ℝ) (g : Fin d.toNat → Space d → H)
    (x : Space d) : ℝ :=
  θ * t * ebar t g x

def sublevel (G : Space d → H) (r : Space d → ℝ) : Set (Space d) :=
  {x | ‖G x‖ ≤ r x}

/-- Lemma 4.2, lines 680–685.
The threshold is chosen before the Hilbert space, scale and function.
Both spatial dimensions of the model are included. -/
def lemma_4_2 : Prop :=
  ∀ d : Dim, ∀ δ : ℝ, 0 < δ →
    ∃ θ₀ : ℝ, 0 < θ₀ ∧
      ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
        [CompleteSpace H] (t : ℝ), 0 < t →
      ∀ (G : Space d → H) (g : Fin d.toNat → Space d → H),
        BandH1 t G g →
        (∫ x in sublevel G (cutRadius t θ₀ g), gradSq g x) ≤ δ * total g

/-! ## Difference quotients for the projection argument

Use a positive step h independent of the band scale t.
The discrete integration by parts identity permits testing with the exact
radial projection, including on the boundary of the variable ball.
-/

variable {F : Type} [NormedAddCommGroup F]

def normTwo (f : Space d → F) : ℝ :=
  Real.sqrt (∫ x, ‖f x‖ ^ 2)

def forward [NormedSpace ℝ F] (h : ℝ) (f : Space d → F)
    (a : Fin d.toNat) (x : Space d) : F :=
  h⁻¹ • (f (x + h • axis (d := d) a) - f x)

def diffNorm [NormedSpace ℝ F] (h : ℝ) (f : Space d → F) : ℝ :=
  Real.sqrt (∑ a : Fin d.toNat, ∫ x, ‖forward h f a x‖ ^ 2)

/-- The positive discrete Laplacian ∑ₐ Dₐ* Dₐ. -/
def negLap (h : ℝ) (G : Space d → H) (x : Space d) : H :=
  ∑ a : Fin d.toNat,
    h⁻¹ • (forward h G a (x - h • axis (d := d) a) - forward h G a x)

/-- Count a difference only when both endpoints belong to A. -/
def edgeEnergy (G : Space d → H) (A : Set (Space d)) (h : ℝ) : ℝ :=
  ∑ a : Fin d.toNat,
    ∫ x in {x : Space d | x ∈ A ∧ x + h • axis (d := d) a ∈ A},
      ‖forward h G a x‖ ^ 2

/-- Metric projection onto the closed ball of nonnegative radius r. -/
def clip (r : ℝ) (u : H) : H :=
  if ‖u‖ ≤ r then u else (r / ‖u‖) • u

def test (G : Space d → H) (r : Space d → ℝ) (x : Space d) : H :=
  clip (r x) (G x)

/-- The gradient pairing with the projected function. -/
def pairing (h : ℝ) (G V : Space d → H) : ℝ :=
  ∑ a : Fin d.toNat,
    ∫ x, (⟪forward h G a x, forward h V a x⟫_ℂ).re

/-- The error from varying the radius between the two endpoints. -/
def radiusError (h : ℝ) (G : Space d → H) (r : Space d → ℝ) : ℝ :=
  ∑ a : Fin d.toNat,
    ∫ x, ‖forward h G a x‖ * |forward h r a x|

/-! ## Intermediate estimates to prove

All declarations in this section are propositions about the concrete
functions above. The final reduction below uses three of these estimates.
-/

/-- Put w = √Kₜ. Its logarithmic gradient is -d z / (t² + |z|²).
Thus |∇w| ≤ d w / (2t). Apply the fundamental theorem of calculus
along each coordinate, Jensen's inequality and translation invariance
to obtain the difference quotient bound. -/
def KernelEstimates (d : Dim) : Prop :=
  Integrable (profile d) volume ∧
  0 < (∫ z, profile d z) ∧
  (∫ z, varpi d z) = 1 ∧
  ∀ t : ℝ, 0 < t →
    let K := kernel d t
    let w := fun z => Real.sqrt (K z)
    (∀ z, 0 < K z) ∧
    Integrable K volume ∧
    (∫ z, K z) = 1 ∧
    ContDiff ℝ 1 w ∧
    (∀ z, OptimalBalls.gradSq w z ≤ (d.toReal / (2 * t)) ^ 2 * K z) ∧
    ∀ h : ℝ, 0 < h → diffNorm h w ≤ d.toReal / (2 * t)

/-- For each x, ebar is the L² norm in y of
√Kₜ(x-y) √(gradSq g y). The reverse triangle inequality and Tonelli give
diffNorm h ebar ≤ diffNorm h (√Kₜ) √(total g).
This estimate does not require a frequency cutoff. -/
def EnvelopeEstimates (d : Dim) : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (t θ : ℝ), 0 < t → 0 < θ →
  ∀ g : Fin d.toNat → Space d → H, (∀ a, MemLp (g a) 2 volume) →
    let r := cutRadius t θ g
    let S := Real.sqrt (total g)
    (∀ x : Space d, Integrable (fun y => kernel d t (x - y) * gradSq g y) volume) ∧
    (∫ x, ebar t g x ^ 2) = total g ∧
    MemLp r 2 volume ∧
    normTwo r = θ * t * S ∧
    ∀ h : ℝ, 0 < h → diffNorm h r ≤ d.toReal / 2 * θ * S

/-- The discrete Laplacian multiplier is
mₕ(ξ) = ∑ₐ |exp(2π i h ξₐ) - 1|² / h² ≤ OptimalBalls.kin ξ.
On the band, mₕ² ≤ (2/t)² OptimalBalls.kin ξ.

For the localized limit, first obtain strong L² convergence of forward
differences to g a. The omitted part of A has translated endpoint
outside A. Its g a energy tends to zero by L² translation continuity
of A.indicator (g a). This also handles positive-measure level sets. -/
def FourierEstimates (d : Dim) : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (t : ℝ), 0 < t →
  ∀ (G : Space d → H) (g : Fin d.toNat → Space d → H),
    BandH1 t G g →
    let S := Real.sqrt (total g)
    (∀ a : Fin d.toNat,
      Tendsto (fun h : ℝ => normTwo (fun x => forward h G a x - g a x))
        (𝓝[>] 0) (𝓝 0)) ∧
    (∀ A : Set (Space d), NullMeasurableSet A volume →
      Tendsto (edgeEnergy G A) (𝓝[>] 0) (𝓝 (∫ x in A, gradSq g x))) ∧
    ∀ h : ℝ, 0 < h →
      MemLp (negLap h G) 2 volume ∧
      t * normTwo (negLap h G) ≤ 2 * S ∧
      diffNorm h G ≤ S

/-- Monotonicity at fixed radius follows by Cauchy–Schwarz and
monotonicity of s ↦ min r s on nonnegative lengths.
Changing one radius costs at most |r-s| in norm.
When both endpoints are inside their balls the projection fixes both. -/
def RadialEstimates : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (r s : ℝ) (u v : H), 0 ≤ r → 0 ≤ s →
    ‖clip r u‖ ≤ r ∧
    ‖clip r v - clip s v‖ ≤ |r - s| ∧
    0 ≤ (⟪u - v, clip r u - clip r v⟫_ℂ).re ∧
    (if ‖u‖ ≤ r ∧ ‖v‖ ≤ s then ‖u - v‖ ^ 2 else 0) ≤
      (⟪u - v, clip r u - clip s v⟫_ℂ).re + ‖u - v‖ * |r - s|

/-- Integrate the preceding two-point inequality after division by h².
Translate the first term in each backward difference to obtain the
integration by parts identity. The last two bounds are Cauchy–Schwarz
in space and, for the radius error, also in the coordinate index. -/
def ProjectionEstimates (d : Dim) : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (G : Space d → H) (r : Space d → ℝ),
    MemLp G 2 volume → MemLp r 2 volume → (∀ x, 0 ≤ r x) →
    let A := sublevel G r
    let V := test G r
    NullMeasurableSet A volume ∧
    MemLp V 2 volume ∧
    ∀ h : ℝ, 0 < h →
      edgeEnergy G A h ≤ pairing h G V + radiusError h G r ∧
      pairing h G V = (∫ x, (⟪negLap h G x, V x⟫_ℂ).re) ∧
      pairing h G V ≤ normTwo (negLap h G) * normTwo r ∧
      radiusError h G r ≤ diffNorm h G * diffNorm h r

/-! ## Reduction to the three analytic estimates -/

/-- The projection argument gives the explicit bound
(2 + d/2) θ ∫ |∇G|² on the energy of the closed sublevel set.
No division by the gradient energy or by ebar is needed. -/
theorem lemma_4_2_of_estimates
    (hFourier : ∀ d : Dim, FourierEstimates d)
    (hEnvelope : ∀ d : Dim, EnvelopeEstimates d)
    (hProjection : ∀ d : Dim, ProjectionEstimates d) :
    lemma_4_2 := by
  intro d δ hδ
  have hc : 0 < 2 + d.toReal / 2 := by
    cases d <;> norm_num [Dim.toReal]
  let θ := δ / (2 + d.toReal / 2)
  have hθ : 0 < θ := div_pos hδ hc
  have hθδ : θ * (2 + d.toReal / 2) = δ :=
    div_mul_cancel₀ δ hc.ne'
  refine ⟨θ, hθ, ?_⟩
  intro H _ _ _ t ht G g hG
  obtain ⟨_, hlim, hspec⟩ := hFourier d H t ht G g hG
  obtain ⟨hsob, _⟩ := hG
  let r := cutRadius t θ g
  let S := Real.sqrt (total g)
  have hS : 0 ≤ S := Real.sqrt_nonneg _
  have hE : 0 ≤ total g := by
    unfold total gradSq
    exact integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hS2 : S ^ 2 = total g := Real.sq_sqrt hE
  obtain ⟨_, _, hr, hrN, hrD⟩ :=
    hEnvelope d H t θ ht hθ g (fun a => (hsob.2 a).1)
  have hr0 : ∀ x, 0 ≤ r x :=
    fun _ => mul_nonneg (mul_pos hθ ht).le (Real.sqrt_nonneg _)
  obtain ⟨hA, _, htest⟩ := hProjection d H G r hsob.1 hr hr0
  refine le_of_tendsto (hlim (sublevel G r) hA) ?_
  filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
  obtain ⟨_, hL, hD⟩ := hspec h hh
  obtain ⟨hedge, _, hmain, herr⟩ := htest h hh
  change normTwo r = θ * t * S at hrN
  have hm : normTwo (negLap h G) * normTwo r ≤ 2 * S * (θ * S) := by
    rw [hrN]
    calc
      _ = t * normTwo (negLap h G) * (θ * S) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hL (mul_nonneg hθ.le hS)
  have hd : diffNorm h G * diffNorm h r ≤
      S * (d.toReal / 2 * θ * S) :=
    mul_le_mul hD (hrD h hh) (Real.sqrt_nonneg _) hS
  calc
    _ ≤ 2 * S * (θ * S) + S * (d.toReal / 2 * θ * S) :=
      hedge.trans (add_le_add (hmain.trans hm) (herr.trans hd))
    _ = θ * (2 + d.toReal / 2) * S ^ 2 := by ring
    _ = δ * total g := by rw [hθδ, hS2]

end OneDrop.Nodal
