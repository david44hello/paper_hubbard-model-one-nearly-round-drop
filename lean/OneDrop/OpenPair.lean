-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.Transfer
public import OneDrop.WindowsSea
public import WeakExchange.Truncate
public import WeakExchange.ShiftBounds
public import WeakExchange.GridBuild1D

/-! # Proposition 5.2, opening one translated period

We use the support-reducing cutoff of WeakExchange. The representative and
folding maps agree with those of WeakExchange.PeriodLift, whose analytic
dependencies are unnecessary for the finite matrix argument here.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OneDrop.OpenPair

open HubbardCoexistence OneDrop.Transfer
open FixedU (V)
open HubbardFerro (projMat IsAdmissibleGamma)
open HubbardRegion (Space Spinor)
open WeakExchange (Pair Orb Kernel spinProjection torusDist1D)
open WeakExchange.ShiftBounds (gamma_eq_zero_of_notMem_left gamma_eq_zero_of_notMem_right)
open scoped Classical Matrix ComplexOrder

variable {d : Dim} {L m : ℕ} [NeZero L]

/-- Representatives in the period starting at the cutting planes through t. -/
def rep (t x : V d L) : SiteZ d := fun a => ((x a - t a).val : ℤ)

def fold (t : V d L) (z : SiteZ d) : V d L := fun a => (z a : ZMod L) + t a

@[simp] theorem fold_rep (t x : V d L) : fold t (rep t x) = x := by
  ext a
  simp [fold, rep]

theorem rep_injective (t : V d L) : Function.Injective (rep t) :=
  Function.LeftInverse.injective (fold_rep t)

/-- The physical projection is cut down to the nonzero set of ξ.
The spin lines for the planar bond test extend periodically. -/
def lines (p : Pair d L) (t : V d L) (ξ : V d L → ℝ) : Lines d where
  Ω := (p.Ω.filter fun x => ξ x ≠ 0).image (rep t)
  χ z := p.χ (fold t z)
  unit z := p.unit (fold t z)

variable (p : Pair d L) (t : V d L) (ξ : V d L → ℝ)

@[simp] theorem mem_lines (x : V d L) :
    rep t x ∈ (lines p t ξ).Ω ↔ x ∈ p.Ω ∧ ξ x ≠ 0 := by
  simp [lines, Finset.mem_image, (rep_injective t).eq_iff]

theorem rep_fold {z : SiteZ d} (hz : z ∈ (lines p t ξ).Ω) : rep t (fold t z) = z := by
  obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hz
  rw [fold_rep]

theorem siteP_rep (x : V d L) :
    (lines p t ξ).siteP (rep t x) = if ξ x ≠ 0 then p.siteP x else 0 := by
  simp only [Lines.siteP, mem_lines]
  by_cases h : ξ x = 0 <;> simp [h, Pair.siteP, lines]

/-- Folding both matrix indices is a principal compression. -/
def index (i : (lines p t ξ).Index) : Orb d L := (fold t i.1.val, i.2)

/-- Compress the masked torus matrix to the physical sites of the opened pair. -/
def liftMatrix (A : Kernel d L) : (lines p t ξ).Kernel :=
  let D := Pair.multiplier d L ξ
  (D * A * Dᴴ).submatrix (index p t ξ) (index p t ξ)

theorem liftMatrix_positive {A : Kernel d L} (hA : A.PosSemidef) :
    (liftMatrix p t ξ A).PosSemidef :=
  (hA.mul_mul_conjTranspose_same (Pair.multiplier d L ξ)).submatrix (index p t ξ)

theorem block_mem (A : Kernel d L) {z w : SiteZ d}
    (hz : z ∈ (lines p t ξ).Ω) (hw : w ∈ (lines p t ξ).Ω) (i j : Fin 2) :
    (lines p t ξ).block (liftMatrix p t ξ A) z w i j =
      (ξ (fold t z) : ℂ) * A (fold t z, i) (fold t w, j) * (ξ (fold t w) : ℂ) := by
  rw [Lines.block, dite_eq_left hz, dite_eq_left hw, Matrix.of_apply]
  exact Pair.multiplier_entry ξ A (fold t z, i) (fold t w, j)

variable (hξ : ∀ x, ξ x ∈ Set.Icc (0 : ℝ) 1)

include hξ in
/-- Both inequalities survive multiplication by ξ and compression. -/
theorem admissible :
    IsAdmissibleGamma (lines p t ξ).Ω (lines p t ξ).χ (liftMatrix p t ξ p.Γ) := by
  let q := p.truncate ξ hξ
  have hproj : projMat (lines p t ξ).Ω (lines p t ξ).χ =
      (spinProjection (d := d) q.Ω q.χ).submatrix (index p t ξ) (index p t ξ) := by
    ext i j
    have hi : fold t i.1.val ∈ q.Ω := by
      obtain ⟨x, hx, he⟩ := Finset.mem_image.mp i.1.property
      rw [← he, fold_rep]
      exact hx
    have he : fold t i.1.val = fold t j.1.val ↔ i.1 = j.1 := by
      constructor
      · intro h
        exact Subtype.ext (by rw [← rep_fold p t ξ i.1.property, h, rep_fold p t ξ j.1.property])
      · intro h
        rw [h]
    simp only [projMat, Matrix.of_apply, Matrix.submatrix_apply, spinProjection, index,
      hi, he, and_true]
    rfl
  have hΓ : liftMatrix p t ξ p.Γ = q.Γ.submatrix (index p t ξ) (index p t ξ) := by
    ext i j
    simp only [liftMatrix, Matrix.submatrix_apply, Pair.multiplier_entry, q, Pair.truncate_kernel]
  refine ⟨liftMatrix_positive p t ξ p.positive, ?_⟩
  rw [hproj, hΓ]
  exact q.cap.submatrix (index p t ξ)

/-- Realize the compression with a square factor on the new, possibly empty, index set. -/
def liftPair : LatticePair (lines p t ξ) :=
  (Windows.realize _ _ (admissible p t ξ hξ)).choose

theorem liftPair_Γ : (liftPair p t ξ hξ).Γ = liftMatrix p t ξ p.Γ :=
  (Windows.realize _ _ (admissible p t ξ hξ)).choose_spec

theorem kernel_block (z w : SiteZ d) :
    (liftPair p t ξ hξ).kernel z w = (lines p t ξ).block (liftMatrix p t ξ p.Γ) z w := by
  rw [LatticePair.kernel, liftPair_Γ]

/-- This includes sites outside the projection, and sites on which ξ is zero. -/
theorem kernel_rep (x y : V d L) (i j : Fin 2) :
    (liftPair p t ξ hξ).kernel (rep t x) (rep t y) i j =
      (ξ x : ℂ) * p.Γ (x, i) (y, j) * (ξ y : ℂ) := by
  rw [kernel_block]
  by_cases hx : rep t x ∈ (lines p t ξ).Ω
  · by_cases hy : rep t y ∈ (lines p t ξ).Ω
    · rw [block_mem p t ξ _ hx hy, fold_rep, fold_rep]
    · rw [Lines.block, dite_eq_left hx, dite_eq_right hy, Matrix.zero_apply]
      by_cases hy' : y ∈ p.Ω
      · have h : ξ y = 0 := by_contra fun h => hy ((mem_lines p t ξ y).mpr ⟨hy', h⟩)
        simp [h]
      · simp [gamma_eq_zero_of_notMem_right p x hy']
  · rw [Lines.block, dite_eq_right hx, Matrix.zero_apply]
    by_cases hx' : x ∈ p.Ω
    · have h : ξ x = 0 := by_contra fun h => hx ((mem_lines p t ξ x).mpr ⟨hx', h⟩)
      simp [h]
    · simp [gamma_eq_zero_of_notMem_left p hx']

/-- Outside the selected period the kernel is extended by zero. -/
theorem kernel_eq (z w : SiteZ d) (i j : Fin 2) :
    (liftPair p t ξ hξ).kernel z w i j =
      if rep t (fold t z) = z ∧ rep t (fold t w) = w then
        (ξ (fold t z) : ℂ) * p.Γ (fold t z, i) (fold t w, j) * (ξ (fold t w) : ℂ)
      else 0 := by
  split
  · next h =>
      have e := kernel_rep p t ξ hξ (fold t z) (fold t w) i j
      rw [h.1, h.2] at e
      exact e
  · next h =>
      rw [LatticePair.kernel, Lines.block]
      by_cases hz : z ∈ (lines p t ξ).Ω
      · have hw : w ∉ (lines p t ξ).Ω := fun hw =>
          h ⟨rep_fold p t ξ hz, rep_fold p t ξ hw⟩
        rw [dite_eq_left hz, dite_eq_right hw, Matrix.zero_apply]
      · rw [dite_eq_right hz, Matrix.zero_apply]

theorem trace_eq :
    (liftPair p t ξ hξ).trace = (p.truncate ξ hξ).localTrace Finset.univ := by
  let g := liftPair p t ξ hξ
  let f (z : SiteZ d) := ∑ i : Fin 2, (g.kernel z z i i).re
  have ht : g.trace = ∑ z ∈ (lines p t ξ).Ω, f z := by
    rw [LatticePair.trace, Matrix.trace, Complex.re_sum, Fintype.sum_prod_type,
      ← Finset.sum_coe_sort _ f]
    refine Finset.sum_congr rfl fun z _ => ?_
    simp [f, LatticePair.kernel, Lines.block, z.property]
  rw [ht]
  change (∑ z ∈ (p.truncate ξ hξ).Ω.image (rep t), f z) = _
  rw [Finset.sum_image (rep_injective t).injOn, Pair.localTrace]
  have hf (x : V d L) : f (rep t x) =
      ∑ i, ((p.truncate ξ hξ).Γ (x, i) (x, i)).re := by
    simp only [f, g, kernel_rep, Pair.truncate_kernel]
  simp_rw [hf]
  apply Finset.sum_subset (Finset.subset_univ _)
  intro x _ hx
  simp [gamma_eq_zero_of_notMem_left (p.truncate ξ hξ) hx]

theorem trace_weighted :
    (liftPair p t ξ hξ).trace =
      ∑ x : V d L, ξ x ^ 2 * ∑ i, (p.Γ (x, i) (x, i)).re := by
  rw [trace_eq, Pair.localTrace]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pair.truncate_kernel]
  change ((ξ x : ℂ) * p.Γ (x, i) (x, i) * (ξ x : ℂ)).re = _
  rw [mul_right_comm, ← sq, ← Complex.ofReal_pow, Complex.re_ofReal_mul]

theorem trace_le : (liftPair p t ξ hξ).trace ≤ p.localTrace Finset.univ := by
  rw [trace_weighted, Pair.localTrace]
  refine Finset.sum_le_sum fun x _ => mul_le_of_le_one_left ?_ ?_
  · exact Finset.sum_nonneg fun i _ =>
      (Complex.nonneg_iff.mp (p.positive.diag_nonneg (i := (x, i)))).1
  · nlinarith [(hξ x).1, (hξ x).2]

/-! ## One common rescaled cube -/

/-- Each active site has periodic distance at least R/2 from every cut plane. -/
def Away (R : ℝ) : Prop :=
  ∀ x : V d L, ξ x ≠ 0 → ∀ a : Fin d.toNat, R / 2 ≤ (torusDist1D (x a) (t a) : ℝ)

variable {R : ℝ}

theorem rep_bounds (hR : 0 < R) (ha : Away t ξ R) {x : V d L} (hx : ξ x ≠ 0)
    (a : Fin d.toNat) :
    (rep t x a : ℝ) / R ∈ Set.Icc (1 / 2) (1 / 2 + ((L : ℝ) / R - 1)) := by
  have h := ha x hx a
  rw [torusDist1D, Nat.cast_min, Nat.cast_sub (ZMod.val_lt _).le, le_min_iff] at h
  simp only [rep, Int.cast_natCast, Set.mem_Icc, le_div_iff₀ hR, div_le_iff₀ hR,
    add_mul, sub_mul, div_mul_cancel₀ _ hR.ne']
  constructor <;> linarith [h.1, h.2]

/-- In particular, the projection and hence both indices of every nonzero
kernel block lie in the same cube of side L/R − 1. -/
theorem lines_cube (hR : 0 < R) (ha : Away t ξ R) {z : SiteZ d}
    (hz : z ∈ (lines p t ξ).Ω) (a : Fin d.toNat) :
    (z a : ℝ) / R ∈ Set.Icc (1 / 2) (1 / 2 + ((L : ℝ) / R - 1)) := by
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
  exact rep_bounds t ξ hR ha (Finset.mem_filter.mp hx).2 a

variable (v : Fin m → V d L → Spinor)

/-- Zero extension from one period. No restriction on the original v is needed. -/
def liftFamily (k : Fin m) (z : SiteZ d) : Spinor :=
  if rep t (fold t z) = z then (ξ (fold t z) : ℂ) • v k (fold t z) else 0

@[simp] theorem liftFamily_rep (k : Fin m) (x : V d L) :
    liftFamily t ξ v k (rep t x) = (ξ x : ℂ) • v k x := by
  simp [liftFamily]

theorem cube (hR : 0 < R) (ha : Away t ξ R) :
    cubeSupported d R ((L : ℝ) / R) (liftFamily t ξ v) := by
  refine ⟨WithLp.toLp 2 (fun _ => (1 / 2 : ℝ)), ?_⟩
  intro k z hz a
  have he : rep t (fold t z) = z := by
    by_contra h
    exact hz (by simp [liftFamily, h])
  have hx : ξ (fold t z) ≠ 0 := by
    intro h
    exact hz (by simp [liftFamily, h])
  have h := rep_bounds t ξ hR ha hx a
  rw [he] at h
  exact h

/-! ## Opening two decompositions with the same positive remainder -/

/-- The scalar coefficient is read at a difference of representatives,
including for the nonperiodic replacement. -/
def SeaSum (A H : Kernel d L) (K : SiteZ d → ℂ) : Prop :=
  ∀ (x y : V d L) (i j : Fin 2), A (x, i) (y, j) = H (x, i) (y, j) +
    ∑ k, K (rep t x - rep t y) * v k x i * star (v k y j)

/-- Positivity of the remainder and a strictly positive sea diagonal
force every component of the modulation to vanish off the projection. -/
theorem sea_support {H : Kernel d L} (hH : H.PosSemidef) {K : SiteZ d → ℂ}
    {c : ℝ} (hc : 0 < c) (hK : K 0 = (c : ℂ)) (hs : SeaSum t v p.Γ H K)
    (k : Fin m) {x : V d L} (hx : x ∉ p.Ω) : v k x = 0 := by
  ext i
  have hd := congrArg Complex.re (hs x x i i)
  have he (a : ℂ) : ((c : ℂ) * a * star a).re = c * ‖a‖ ^ 2 := by
    rw [mul_assoc, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      Complex.re_ofReal_mul, Complex.ofReal_re]
  rw [gamma_eq_zero_of_notMem_left p hx, Complex.zero_re, sub_self, hK,
    Complex.add_re, Complex.re_sum] at hd
  simp only [he] at hd
  have hnonneg := (Complex.nonneg_iff.mp (hH.diag_nonneg (i := (x, i)))).1
  change v k x i = 0
  by_contra hn
  have hp : 0 < ∑ l, c * ‖v l x i‖ ^ 2 :=
    Finset.sum_pos' (fun _ _ => mul_nonneg hc.le (sq_nonneg _))
      ⟨k, Finset.mem_univ _, mul_pos hc (pow_pos (norm_pos_iff.mpr hn) _)⟩
  linarith only [hd, hnonneg, hp]

private theorem family_zero (hv : ∀ k x, x ∉ p.Ω → v k x = 0)
    {z : SiteZ d} (hz : z ∉ (lines p t ξ).Ω) (k : Fin m) : liftFamily t ξ v k z = 0 := by
  by_cases he : rep t (fold t z) = z
  · by_cases hx : fold t z ∈ p.Ω
    · have h : ξ (fold t z) = 0 := by
        by_contra hn
        exact hz (he ▸ (mem_lines p t ξ _).mpr ⟨hx, hn⟩)
      simp [liftFamily, h]
    · simp [liftFamily, hv k _ hx]
  · simp [liftFamily, he]

/-- The identity extends to every pair of lattice sites, including sites
outside this period and sites removed by the mask or by the spin projection. -/
theorem sea_blocks {A H : Kernel d L} {K : SiteZ d → ℂ}
    (hv : ∀ k x, x ∉ p.Ω → v k x = 0) (hs : SeaSum t v A H K) (z w : SiteZ d) :
    (lines p t ξ).block (liftMatrix p t ξ A) z w =
      (lines p t ξ).block (liftMatrix p t ξ H) z w + modulated d (liftFamily t ξ v) K z w := by
  ext i j
  by_cases hz : z ∈ (lines p t ξ).Ω
  · by_cases hw : w ∈ (lines p t ξ).Ω
    · rw [Matrix.add_apply, block_mem p t ξ _ hz hw, block_mem p t ξ _ hz hw,
        hs, rep_fold p t ξ hz, rep_fold p t ξ hw, mul_add, add_mul,
        Finset.mul_sum, Finset.sum_mul, modulated, Matrix.of_apply]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [liftFamily, ite_eq_left (rep_fold p t ξ hz), ite_eq_left (rep_fold p t ξ hw),
        PiLp.smul_apply, smul_eq_mul, Complex.star_def, map_mul, Complex.conj_ofReal]
      ring
    · simp [Lines.block, hz, hw, modulated, family_zero p t ξ v hv hw]
  · simp [Lines.block, hz, modulated, family_zero p t ξ v hv hz]

/-- Put a second torus density under the first pair's spin projection.
The chosen spinors can differ if the second density obeys this bound. -/
def underCap (q : Pair d L) (hcap : (spinProjection (d := d) p.Ω p.χ - q.Γ).PosSemidef) :
    Pair d L where
  Ω := p.Ω
  χ := p.χ
  unit := p.unit
  F := q.F
  cap := hcap

/-- Proposition 5.2, the input to the sea estimate after opening the torus.
The second density is already admissible under the same projection. The
common remainder is compressed only once, and the modulation is exactly ξv. -/
theorem open_seas (w : Scales d) (hR : 0 < R) (ha : Away t ξ R)
    (q : Pair d L) (hcap : (spinProjection (d := d) p.Ω p.χ - q.Γ).PosSemidef)
    (H : Kernel d L) (hH : H.PosSemidef)
    (ht : SeaSum t v p.Γ H (w.torusSea R L)) (hi : SeaSum t v q.Γ H (w.infiniteSea R)) :
    cubeSupported d R ((L : ℝ) / R) (liftFamily t ξ v) ∧
    seaReplacement w R L (liftPair p t ξ hξ) (liftPair (underCap p q hcap) t ξ hξ)
      (liftMatrix p t ξ H) (liftFamily t ξ v) := by
  have hv : ∀ k x, x ∉ p.Ω → v k x = 0 := fun k _ hx =>
    sea_support p t v hH (Windows.torusDensity_mem (L := L) w hR).1
      (Windows.torusSea_zero w R) ht k hx
  refine ⟨cube t ξ v hR ha, liftMatrix_positive p t ξ hH, ?_, ?_⟩
  · exact fun z u => (kernel_block p t ξ hξ z u).trans (sea_blocks p t ξ v hv ht z u)
  · exact fun z u => (kernel_block (underCap p q hcap) t ξ hξ z u).trans
      (sea_blocks p t ξ v hv hi z u)

#print axioms siteP_rep
#print axioms admissible
#print axioms liftPair_Γ
#print axioms kernel_rep
#print axioms kernel_eq
#print axioms trace_eq
#print axioms trace_weighted
#print axioms trace_le
#print axioms lines_cube
#print axioms liftFamily_rep
#print axioms cube
#print axioms sea_support
#print axioms open_seas

end OneDrop.OpenPair
