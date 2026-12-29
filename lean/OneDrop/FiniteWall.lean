-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.Regular
public import OneDrop.QuadraticDual
public import RoundDrop.StateTrace

@[expose] public section
noncomputable section

namespace OneDrop.Transfer

open MeasureTheory Filter Topology HubbardCoexistence
open HubbardRegion (Space Spinor Direction axis alpha pauliProject)
open RoundDrop (Orbitals)
open RoundDrop.SpinFrame (pauliProject_zero_right pauliProject_smul pauliProject_idem)
open OneDrop.Nodal (HilbertH1)
open scoped Classical ContDiff InnerProductSpace

variable {d : Dim} {u : Orbitals d} {S : Finset ℕ} {A N : Set (Space d)}
  {p₀ : Direction} {n : Space d → Direction}

namespace FiniteWall

/-- Complex scalar for the nonnegative square root of the occupation. -/
def weight (u : Orbitals d) (i : ℕ) : ℂ := Real.sqrt (u.ν i)

/-- Keep the original eigenvectors in the order given by the finite set. -/
def values (u : Orbitals d) (S : Finset ℕ) (x : Space d) : Bundle (Fin S.card) :=
  WithLp.toLp 2 fun j =>
    let i := (S.equivFin.symm j).val
    weight u i • u.G i x

/-- The whole derivative of each retained column, before any projection. -/
def gradient (u : Orbitals d) (S : Finset ℕ) (a : Fin d.toNat) (x : Space d) :
    Bundle (Fin S.card) :=
  WithLp.toLp 2 fun j =>
    let i := (S.equivFin.symm j).val
    weight u i • u.grad i a x

private lemma sum_enum (S : Finset ℕ) (b : ℕ → ℝ) :
    (∑ j : Fin S.card, b (S.equivFin.symm j).val) = ∑ i ∈ S, b i :=
  (Equiv.sum_comp S.equivFin.symm (fun i : S => b i.val)).trans (Finset.sum_coe_sort S b)

private lemma weight_sq (hu : u.IsState) (i : ℕ) : ‖weight u i‖ ^ 2 = u.ν i := by
  rw [weight, Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (hu.weights i).1]

private lemma mass_one (hu : u.IsState) {i : ℕ} (hi : 0 < u.ν i) :
    (∫ x, ‖u.G i x‖ ^ 2) = 1 := by
  have h := integral_re (HubbardRegion.Ortho.pairing (hu.h1 i).1 (hu.h1 i).1)
  change (∫ x, RCLike.re ⟪u.G i x, u.G i x⟫_ℂ) =
    RCLike.re (∫ x, ⟪u.G i x, u.G i x⟫_ℂ) at h
  rw [hu.gram i i hi hi, ite_eq_left rfl] at h
  simpa only [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
    ← Complex.ofReal_pow, RCLike.re_to_complex, Complex.ofReal_re, Complex.one_re] using h

/-- Cauchy-Schwarz for each normalized orbital and summability of the trace
suffice for convergence of the quadratic form on every L² test. -/
theorem gamma_summable (hu : u.IsState) {v : Space d → Spinor} (hv : MemLp v 2 volume) :
    Summable (fun i => u.ν i * ‖∫ x, ⟪u.G i x, v x⟫_ℂ‖ ^ 2) := by
  refine Summable.of_nonneg_of_le (fun i => mul_nonneg (hu.weights i).1 (sq_nonneg _))
    (fun i => ?_) (hu.mass_sum.mul_right (‖hv.toLp v‖ ^ 2))
  rcases (hu.weights i).1.eq_or_lt with hi | hi
  · simp [← hi]
  have hG : MemLp (u.G i) 2 volume := (hu.h1 i).1
  have he : (∫ x, ⟪u.G i x, v x⟫_ℂ) = ⟪hG.toLp (u.G i), hv.toLp v⟫_ℂ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hG.coeFn_toLp, hv.coeFn_toLp] with x hx hy
    rw [hx, hy]
  apply mul_le_mul_of_nonneg_left _ hi.le
  rw [he]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm (𝕜 := ℂ) _ _) 2).trans_eq ?_
  rw [mul_pow, RoundDrop.wave_norm hG.coeFn_toLp, mass_one hu hi, one_mul]

theorem choose (hu : u.IsState) {δ : ℝ} (hδ : 0 < δ) :
    ∃ S : Finset ℕ, (∀ i ∈ S, 0 < u.ν i) ∧
      (∫ x, u.rho x) ≤ (∑ i ∈ S, u.ν i) + δ := by
  have ht : (∑' i, u.ν i) - δ < ∑' i, u.ν i := sub_lt_self _ hδ
  obtain ⟨T, hT⟩ := (hu.mass_sum.hasSum.eventually (lt_mem_nhds ht)).exists
  let S := T.filter fun i => 0 < u.ν i
  refine ⟨S, fun i hi => (Finset.mem_filter.mp hi).2, ?_⟩
  have he : ∑ i ∈ S, u.ν i = ∑ i ∈ T, u.ν i := by
    refine Finset.sum_subset (Finset.filter_subset _ T) fun i hi h => ?_
    exact le_antisymm (not_lt.mp fun hp => h (Finset.mem_filter.mpr ⟨hi, hp⟩)) (hu.weights i).1
  rw [he, hu.trial.density_integral.2, Orbitals.trace]
  exact (sub_le_iff_le_add.mp (le_of_lt hT))

private lemma values_mem (hu : u.IsState) (S : Finset ℕ) : MemLp (values u S) 2 volume :=
  memLp_piLp_iff.mpr fun j =>
    ((hu.h1 (S.equivFin.symm j).val).1.const_smul (weight u (S.equivFin.symm j).val))

private lemma gradient_mem (hu : u.IsState) (S : Finset ℕ) (a : Fin d.toNat) :
    MemLp (gradient u S a) 2 volume :=
  memLp_piLp_iff.mpr fun j =>
    (((hu.h1 (S.equivFin.symm j).val).2 a).1.const_smul (weight u (S.equivFin.symm j).val))

/-- Changing the representative of the bundle leaves the full weak derivatives intact. -/
theorem hilbertH1 (hu : u.IsState) {f : Space d → Bundle (Fin S.card)}
    (hf : f =ᵐ[volume] values u S) : HilbertH1 f (gradient u S) := by
  have hF := values_mem hu S
  have hm : MemLp f 2 volume := hF.ae_eq hf.symm
  refine ⟨hm, fun a => ?_⟩
  have hg := gradient_mem hu S a
  refine ⟨hg, hm.locallyIntegrable one_le_two, hg.locallyIntegrable one_le_two, ?_⟩
  intro φ hφ hc
  let v := axis (d := d) a
  have he : (∫ x, fderiv ℝ φ x v • f x) = ∫ x, fderiv ℝ φ x v • values u S x := by
    apply integral_congr_ae
    filter_upwards [hf] with x hx
    rw [hx]
  have hI := (hg.locallyIntegrable one_le_two).integrable_smul_left_of_hasCompactSupport
    hφ.continuous hc
  have hJ := (hF.locallyIntegrable one_le_two).integrable_smul_left_of_hasCompactSupport
    ((hφ.continuous_fderiv (by simp)).clm_apply (continuous_const (y := v))) (hc.fderiv_apply ℝ v)
  change (∫ x, φ x • gradient u S a x) = -(∫ x, fderiv ℝ φ x v • f x)
  rw [he]
  refine PiLp.ext fun j => ?_
  let ev : Bundle (Fin S.card) →L[ℝ] Spinor := PiLp.proj 2 (fun _ : Fin S.card => Spinor) j
  change ev (∫ x, φ x • gradient u S a x) = ev (-(∫ x, fderiv ℝ φ x v • values u S x))
  rw [map_neg, ← ev.integral_comp_comm hI, ← ev.integral_comp_comm hJ]
  let i := (S.equivFin.symm j).val
  exact (HubbardRegion.Ortho.weak_smul ((hu.h1 i).2 a).2 (weight u i)).2.2 φ hφ hc

/-- A total unit field with the prescribed direction throughout N. Only the
magnetization of the original state needs to be measurable. -/
theorem direction_rep (hu : u.IsState) (hp : ‖p₀‖ = 1) (hN : MeasurableSet N)
    (hs : ∀ᵐ x ∂volume, x ∈ N → x ∈ u.occupied → u.spin x = p₀) :
    ∃ n : Space d → Direction, Measurable n ∧ (∀ x, ‖n x‖ = 1) ∧
      (∀ x ∈ N, n x = p₀) ∧ (∀ᵐ x ∂volume, x ∈ u.occupied → n x = u.spin x) := by
  let m := hu.measurable.aemeasurable.mk u.magnet
  have hm : Measurable m := hu.measurable.aemeasurable.measurable_mk
  let n := fun x => if x ∈ N then p₀ else if ‖m x‖ = 1 then m x else p₀
  refine ⟨n, Measurable.ite hN measurable_const
    (Measurable.ite (measurableSet_eq_fun hm.norm measurable_const) hm measurable_const),
    ?_, fun x hx => ite_eq_left hx, ?_⟩
  · intro x
    unfold n
    split
    · exact hp
    split
    · assumption
    · exact hp
  filter_upwards [hu.measurable.aemeasurable.ae_eq_mk, hu.unit, hs] with x hx hunit hspin hocc
  have he : m x = u.spin x := hx.symm.trans (Set.indicator_of_mem hocc _)
  by_cases h : x ∈ N
  · exact (ite_eq_left h).trans (hspin h hocc).symm
  · simp only [n, ite_eq_right h, he, ite_eq_left (hunit hocc)]

/-- The multiplication operator is still the original one almost everywhere,
including on the complement of the occupied set. -/
private lemma projection_eq (he : A =ᵐ[volume] u.occupied)
    (hn : ∀ᵐ x ∂volume, x ∈ u.occupied → n x = u.spin x) (S : Finset ℕ) :
    ∀ᵐ x ∂volume, ∀ (z : Bundle (Fin S.card)) j, projOrZero A n x z j = u.P x (z j) := by
  filter_upwards [he, hn] with x hx hspin z j
  have hmem : x ∈ A ↔ x ∈ u.occupied := Iff.of_eq hx
  by_cases ho : x ∈ u.occupied
  · rw [projOrZero, ite_eq_left (hmem.mpr ho), Orbitals.P, ite_eq_left ho, hspin ho]
    rfl
  · rw [projOrZero, ite_eq_right (mt hmem.mp ho), Orbitals.P, ite_eq_right ho]
    rfl

private lemma P_smul (u : Orbitals d) (x : Space d) (b : ℂ) (v : Spinor) :
    u.P x (b • v) = b • u.P x v := by
  by_cases hx : x ∈ u.occupied
  · simp only [Orbitals.P, ite_eq_left hx, pauliProject_smul]
  · simp [Orbitals.P, hx]

/-- Project a measurable representative once. This gives exact support and
alignment even on exceptional null sets, without changing the Sobolev class. -/
theorem representative (hu : u.IsState) (hS : ∀ i ∈ S, 0 < u.ν i)
    (hA : MeasurableSet A) (he : A =ᵐ[volume] u.occupied)
    (hn : Measurable n) (hunit : ∀ x, ‖n x‖ = 1)
    (hspin : ∀ᵐ x ∂volume, x ∈ u.occupied → n x = u.spin x) :
    ∃ f : Space d → Bundle (Fin S.card), f =ᵐ[volume] values u S ∧
      Aligned f n ∧ Measurable f ∧ (∀ x, x ∉ A → f x = 0) := by
  have hm := (values_mem hu S).aemeasurable
  let F := hm.mk (values u S)
  let f := fun x => projOrZero A n x (F x)
  refine ⟨f, ?_, ⟨hn, hunit, ?_⟩, projOrZero_measurable hA hn hm.measurable_mk, ?_⟩
  · have hall : ∀ᵐ x ∂volume, ∀ j : Fin S.card,
        u.P x (u.G (S.equivFin.symm j).val x) = u.G (S.equivFin.symm j).val x :=
      ae_all_iff.mpr fun j => hu.aligned _ (hS _ (S.equivFin.symm j).property)
    filter_upwards [projection_eq he hspin S, hm.ae_eq_mk, hall] with x hproj hx ha
    refine PiLp.ext fun j => ?_
    change projOrZero A n x (F x) j = values u S x j
    rw [hproj, show F x = values u S x from hx.symm]
    let i := (S.equivFin.symm j).val
    change u.P x (weight u i • u.G i x) = weight u i • u.G i x
    rw [P_smul, ha j]
  · intro x j
    by_cases hx : x ∈ A
    · simp only [f, projOrZero, ite_eq_left hx]
      exact pauliProject_idem (hunit x) _
    · simp [f, projOrZero, hx, pauliProject_zero_right]
  · intro x hx
    exact ite_eq_right hx

/-- Squared norm of the selected columns at each point. -/
theorem values_sq (hu : u.IsState) (S : Finset ℕ) (x : Space d) :
    ‖values u S x‖ ^ 2 = ∑ i ∈ S, u.ν i * ‖u.G i x‖ ^ 2 := by
  rw [bundle_norm_sq, ← sum_enum S (fun i => u.ν i * ‖u.G i x‖ ^ 2)]
  refine Finset.sum_congr rfl fun j _ => ?_
  let i := (S.equivFin.symm j).val
  change ‖weight u i • u.G i x‖ ^ 2 = _
  rw [norm_smul, mul_pow, weight_sq hu]

theorem mass (hu : u.IsState) (hS : ∀ i ∈ S, 0 < u.ν i)
    {f : Space d → Bundle (Fin S.card)} (hf : f =ᵐ[volume] values u S) :
    (∫ x, ‖f x‖ ^ 2) = ∑ i ∈ S, u.ν i := by
  have hi (i) (_ : i ∈ S) : Integrable (fun x => u.ν i * ‖u.G i x‖ ^ 2) volume :=
    (hu.h1 i).1.norm.integrable_sq.const_mul _
  calc
    _ = ∫ x, ∑ i ∈ S, u.ν i * ‖u.G i x‖ ^ 2 := by
      apply integral_congr_ae
      filter_upwards [hf] with x hx
      rw [hx, values_sq hu]
    _ = _ := by
      rw [integral_finsetSum S hi]
      exact Finset.sum_congr rfl fun i h => by rw [integral_const_mul, mass_one hu (hS i h), mul_one]

/-- Positivity of the density implies convergence of its defining series.
Off the occupied set the supported representative vanishes almost everywhere. -/
theorem density_le (hu : u.IsState) (he : A =ᵐ[volume] u.occupied)
    {f : Space d → Bundle (Fin S.card)} (hf : f =ᵐ[volume] values u S)
    (hsupp : ∀ x, x ∉ A → f x = 0) :
    ∀ᵐ x ∂volume, ‖f x‖ ^ 2 ≤ u.rho x := by
  filter_upwards [he, hf] with x hx hfx
  by_cases ho : x ∈ u.occupied
  · have hsum : Summable (fun i => u.ν i * ‖u.G i x‖ ^ 2) := by
      by_contra h
      exact (show 0 < u.rho x from ho).ne' (tsum_eq_zero_of_not_summable h)
    rw [hfx, values_sq hu]
    exact hsum.sum_le_tsum S fun i _ => mul_nonneg (hu.weights i).1 (sq_nonneg _)
  · have hmem : x ∈ A ↔ x ∈ u.occupied := Iff.of_eq hx
    rw [hsupp x (mt hmem.mp ho), norm_zero, zero_pow (by decide : 2 ≠ 0)]
    exact hu.density_nonneg x

/-- The sum of the line prices is exactly the partial kinetic density. The
projection uses all of A, even at zeros of the truncated field. -/
theorem price_ae (hu : u.IsState) (S : Finset ℕ) (he : A =ᵐ[volume] u.occupied)
    (hspin : ∀ᵐ x ∂volume, x ∈ u.occupied → n x = u.spin x) :
    ∀ᵐ x ∂volume, (∑ a, linePrice (alpha d) A n x (gradient u S a x)) =
      ∑ i ∈ S, u.ν i * u.orbital i x := by
  filter_upwards [projection_eq he hspin S, hu.pythagoras] with x hproj hpy
  have hprice (i : ℕ) (v : Spinor) :
      alpha d * ‖weight u i • v‖ ^ 2 + (1 - alpha d) * ‖u.P x (weight u i • v)‖ ^ 2 =
        u.ν i * (‖u.P x v‖ ^ 2 + alpha d * ‖v - u.P x v‖ ^ 2) := by
    rw [P_smul, norm_smul, norm_smul, mul_pow, mul_pow, weight_sq hu, ← hpy v]
    ring
  rw [← sum_enum S (fun i => u.ν i * u.orbital i x)]
  simp only [linePrice, bundle_norm_sq, Orbitals.orbital, Finset.mul_sum, ← Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ => ?_
  rw [hproj]
  exact hprice (S.equivFin.symm j).val (u.grad _ a x)

theorem price (hu : u.IsState) (S : Finset ℕ) (hA : MeasurableSet A)
    (he : A =ᵐ[volume] u.occupied) (hn : Measurable n) (hunit : ∀ x, ‖n x‖ = 1)
    (hspin : ∀ᵐ x ∂volume, x ∈ u.occupied → n x = u.spin x) :
    (∑ a, ∫ x, linePrice (alpha d) A n x (gradient u S a x)) =
      ∑ i ∈ S, u.ν i * u.orbitalCost i := by
  have hi (a) (_ : a ∈ Finset.univ) :=
    linePrice_integrable (alpha d) hA hn hunit (gradient_mem hu S a)
  have ho (i) (_ : i ∈ S) : Integrable (fun x => u.ν i * u.orbital i x) volume :=
    (hu.orbital_int i).const_mul _
  rw [← integral_finsetSum _ hi, integral_congr_ae (price_ae hu S he hspin),
    integral_finsetSum S ho]
  exact Finset.sum_congr rfl fun i _ => integral_const_mul _ _

/-- Every quadratic form of the finite family is the corresponding partial sum. -/
theorem gamma (hu : u.IsState) {f : Space d → Bundle (Fin S.card)}
    (hf : f =ᵐ[volume] values u S) (v : Space d → Spinor) :
    (∑ j, ‖∫ x, ⟪col f j x, v x⟫_ℂ‖ ^ 2) =
      ∑ i ∈ S, u.ν i * ‖∫ x, ⟪u.G i x, v x⟫_ℂ‖ ^ 2 := by
  rw [← sum_enum S (fun i => u.ν i * ‖∫ x, ⟪u.G i x, v x⟫_ℂ‖ ^ 2)]
  refine Finset.sum_congr rfl fun j _ => ?_
  let i := (S.equivFin.symm j).val
  have he : (∫ x, ⟪col f j x, v x⟫_ℂ) = ∫ x, ⟪weight u i • u.G i x, v x⟫_ℂ := by
    apply integral_congr_ae
    filter_upwards [hf] with x hx
    rw [col, hx]
    rfl
  rw [he]
  simp only [inner_smul_left, integral_const_mul, norm_mul, mul_pow, RCLike.norm_conj,
    weight_sq hu, i]

/-- Finite spectral truncation with its index set, column representatives,
and full weighted gradient specified explicitly. -/
theorem truncate (u : Orbitals d) (hu : u.IsState)
    (A : Set (Space d)) (hA : MeasurableSet A) (he : A =ᵐ[volume] u.occupied)
    (p₀ : Direction) (hp : ‖p₀‖ = 1) (N : Set (Space d)) (hN : MeasurableSet N)
    (hs : ∀ᵐ x ∂volume, x ∈ N → x ∈ u.occupied → u.spin x = p₀)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ S : Finset ℕ, (∀ i ∈ S, 0 < u.ν i) ∧
      ∃ (f : Space d → Bundle (Fin S.card)) (n : Space d → Direction),
        f =ᵐ[volume] values u S ∧ (∀ᵐ x ∂volume, x ∈ u.occupied → n x = u.spin x) ∧
        HilbertH1 f (gradient u S) ∧ Aligned f n ∧ Measurable f ∧
        (∀ x, x ∉ A → f x = 0) ∧ (∀ x ∈ N, n x = p₀) ∧
        (∀ᵐ x ∂volume, ‖f x‖ ^ 2 ≤ u.rho x) ∧
        (∫ x, u.rho x) ≤ (∫ x, ‖f x‖ ^ 2) + δ ∧
        (∑ a, ∫ x, linePrice (alpha d) A n x (gradient u S a x)) ≤ (∫ x, u.kineticAt x) ∧
        (∀ v : Space d → Spinor, MemLp v 2 volume →
          (∑ j, ‖∫ x, ⟪col f j x, v x⟫_ℂ‖ ^ 2) ≤ u.gammaForm v) := by
  obtain ⟨S, hS, htrace⟩ := choose hu hδ
  obtain ⟨n, hn, hunit, hnN, hspin⟩ := direction_rep hu hp hN hs
  obtain ⟨f, hf, halign, hm, hsupp⟩ := representative hu hS hA he hn hunit hspin
  refine ⟨S, hS, f, n, hf, hspin, hilbertH1 hu hf, halign, hm, hsupp, hnN,
    density_le hu he hf hsupp, ?_, ?_, ?_⟩
  · rw [mass hu hS hf]
    exact htrace
  · rw [price hu S hA he hn hunit hspin, hu.trial.kinetic_integral.2]
    exact hu.trial.total.sum_le_tsum S fun i _ => mul_nonneg (hu.weights i).1 (u.orbitalCost_nonneg i)
  · intro v hv
    rw [gamma hu hf v]
    exact (gamma_summable hu hv).sum_le_tsum S fun i _ => mul_nonneg (hu.weights i).1 (sq_nonneg _)

#print axioms gamma_summable
#print axioms choose
#print axioms hilbertH1
#print axioms direction_rep
#print axioms representative
#print axioms values_sq
#print axioms mass
#print axioms density_le
#print axioms price_ae
#print axioms price
#print axioms gamma
#print axioms truncate

end FiniteWall

/-- A finite bundle for the wall transfer. Its spin is fixed on N and its
line price is charged on the original measurable occupied set A. -/
theorem finite_wall (u : Orbitals d) (hu : u.IsState)
    (A : Set (Space d)) (hA : MeasurableSet A) (he : A =ᵐ[volume] u.occupied)
    (p₀ : Direction) (hp : ‖p₀‖ = 1) (N : Set (Space d)) (hN : MeasurableSet N)
    (hs : ∀ᵐ x ∂volume, x ∈ N → x ∈ u.occupied → u.spin x = p₀)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ (k : ℕ) (f : Space d → Bundle (Fin k))
      (g : Fin d.toNat → Space d → Bundle (Fin k)) (n : Space d → Direction),
      HilbertH1 f g ∧ Aligned f n ∧ Measurable f ∧
      (∀ x, x ∉ A → f x = 0) ∧ (∀ x ∈ N, n x = p₀) ∧
      (∀ᵐ x ∂volume, ‖f x‖ ^ 2 ≤ u.rho x) ∧
      (∫ x, u.rho x) ≤ (∫ x, ‖f x‖ ^ 2) + δ ∧
      (∑ i, ∫ x, linePrice (alpha d) A n x (g i x)) ≤ (∫ x, u.kineticAt x) ∧
      (∀ v : Space d → Spinor, MemLp v 2 volume →
        (∑ i, ‖∫ x, ⟪col f i x, v x⟫_ℂ‖ ^ 2) ≤ u.gammaForm v) := by
  obtain ⟨S, _, f, n, _, _, h⟩ := FiniteWall.truncate u hu A hA he p₀ hp N hN hs δ hδ
  exact ⟨S.card, f, FiniteWall.gradient u S, n, h⟩

#print axioms finite_wall

end OneDrop.Transfer
