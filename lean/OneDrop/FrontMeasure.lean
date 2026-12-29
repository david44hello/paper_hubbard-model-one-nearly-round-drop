-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.Front
public import WeakExchange.FullChargeBudget
public import WeakExchange.CrudeApplyStripCap
import Mathlib

/-! # Exterior measurements and prices determined by the outside rows -/

@[expose] public section
noncomputable section
namespace OneDrop.Shell.Front

open HubbardCoexistence HubbardCoexistence.Phys HubbardSurface HubbardFerro
open WeakExchange WeakExchange.JointState
open ExactHubbard ExactHubbard.Coherent
open MeasureTheory
open scoped Classical InnerProductSpace Matrix ComplexOrder

variable {d : Dim} {L : ℕ} [NeZero L] {W : Region d L}
  {τ : ℝ} {P : Finset (Region d L)}
  {ι κ κ' : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [Fintype κ']
  {s : Side W τ P ι κ} {r : Side W τ P ι κ'}

/-- The two stages of the reading act on each outside row by the same map. -/
lemma read_row (s : Side W τ P ι κ) (ω : ReadSpace W τ P ι) (k : TJConf ↥W × κ) :
    spinRead s.cell ω.2 (readExterior W ω.1 (row W s.wave k)) = s.f ω k.2 k.1 := by
  unfold Side.f
  rw [← sample_coord, sample_fiber s.disjoint s.outside]
  rfl

theorem measured_form (hc : s.cell = r.cell)
    (h : SameForm (row W s.wave) (row W r.wave)) (ω : ReadSpace W τ P ι) :
    SameForm (fun k : TJConf ↥W × κ => s.f ω k.2 k.1)
      (fun k : TJConf ↥W × κ' => r.f ω k.2 k.1) := by
  rw [← funext (read_row s ω), ← funext (read_row r ω), hc]
  exact h.map ((spinRead r.cell ω.2).comp (readExterior W ω.1))

omit [Fintype ι] [DecidableEq ι] in
theorem chi_eq (hc : s.cell = r.cell) : s.χ = r.χ := by
  funext ω x
  unfold Side.χ
  rw [hc]

/-- Equality of forms also tests vector-valued maps by summing over coordinates. -/
theorem form_inner_eq {E α β X : Type} [AddCommGroup E] [Module ℂ E]
    [Fintype α] [Fintype β] [Fintype X] {u : α → E} {v : β → E}
    (h : SameForm u v) (A B : E →ₗ[ℂ] EuclideanSpace ℂ X) :
    (∑ i, ⟪A (u i), B (u i)⟫_ℂ) = ∑ j, ⟪A (v j), B (v j)⟫_ℂ := by
  simp only [PiLp.inner_apply]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  let ev := (EuclideanSpace.proj (𝕜 := ℂ) x).toLinearMap
  exact h (ev.comp A) (ev.comp B)

section Outside
variable (hc : s.cell = r.cell) (h : SameForm (row W s.wave) (row W r.wave))
include hc h

/-- Arbitrary linear observations of the measured exterior Fock vectors
have the same summed correlations, even for different recording spaces. -/
theorem measured_inner_eq (ω : ReadSpace W τ P ι) {X : Type} [Fintype X]
    (A B : Fock ↥Wᶜ →ₗ[ℂ] EuclideanSpace ℂ X) :
    (∑ a, ∑ i, ⟪A (s.f ω i a), B (s.f ω i a)⟫_ℂ) =
      ∑ a, ∑ i, ⟪A (r.f ω i a), B (r.f ω i a)⟫_ℂ := by
  simpa only [Fintype.sum_prod_type] using form_inner_eq (measured_form hc h ω) A B

theorem measured_norm_sq_eq (ω : ReadSpace W τ P ι) {X : Type} [Fintype X]
    (A : Fock ↥Wᶜ →ₗ[ℂ] EuclideanSpace ℂ X) :
    (∑ a, ∑ i, ‖A (s.f ω i a)‖^2) = ∑ a, ∑ i, ‖A (r.f ω i a)‖^2 := by
  apply Complex.ofReal_injective
  simpa only [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
    Complex.ofReal_sum, Complex.ofReal_pow] using measured_inner_eq hc h ω A A

theorem mass_eq (ω : ReadSpace W τ P ι) : s.mass ω = r.mass ω :=
  measured_norm_sq_eq hc h ω (X := Finset ↥Wᶜ) LinearMap.id

/-- The normalized kernel is also determined at readings of mass zero. -/
theorem gamma_eq (ω : ReadSpace W τ P ι) : (s.pair ω).Γ = (r.pair ω).Γ := by
  have hm := mass_eq hc h ω
  by_cases hz : s.mass ω = 0
  · simp only [Side.pair, pauliPair_Γ, normHoleGamma, Side.weight_embedded, ← hm, hz,
      ite_true]
  ext ⟨x,a⟩ ⟨y,b⟩
  apply mul_left_cancel₀ (show (s.mass ω : ℂ) ≠ 0 by exact_mod_cast hz)
  conv_rhs => rw [hm]
  by_cases he : x ∈ Wᶜ ∧ y ∈ Wᶜ
  · rw [s.mass_pair ω ⟨x,he.1⟩ ⟨y,he.2⟩ a b, r.mass_pair ω ⟨x,he.1⟩ ⟨y,he.2⟩ a b,
      chi_eq hc, measured_inner_eq hc h ω (annihilate ⟨y,he.2⟩) (annihilate ⟨x,he.1⟩)]
  · rw [s.mass_off ω _ _ he, r.mass_off ω _ _ he]

/-- The Pauli construction chooses its factor from the kernel alone. -/
theorem pair_eq (ω : ReadSpace W τ P ι) : s.pair ω = r.pair ω := by
  have hg := gamma_eq hc h ω
  simp only [Side.pair, pauliPair_Γ] at hg
  have he : (⟨_, normHoleGamma_posSemidef (stdSign _) Wᶜ (s.χ ω) (s.embedded ω)⟩ :
      {M : WeakExchange.Kernel d L // M.PosSemidef}) =
    ⟨_, normHoleGamma_posSemidef (stdSign _) Wᶜ (r.χ ω) (r.embedded ω)⟩ :=
    Subtype.ext hg
  have hf := congrArg (fun M : {M : WeakExchange.Kernel d L // M.PosSemidef} =>
    Classical.choose (posSemidef_exists_herm_sqrt' M.2)) he
  have hχ := congrFun (chi_eq hc) ω
  unfold Side.pair pauliPair
  congr 1

section Prices
variable {R w : ℝ}

theorem cubeB_eq (K : Cells d L R w) (η : ℝ) (q : ℕ) :
    HotCubes.cubeB (readMeasure W τ P ι) s.mass K η q W s.pair =
      HotCubes.cubeB (readMeasure W τ P ι) r.mass K η q W r.pair := by
  rw [funext (mass_eq hc h), funext (pair_eq hc h)]

theorem cubeV_eq (K : Cells d L R w) (η : ℝ) (q : ℕ) :
    HotCubes.cubeV (readMeasure W τ P ι) s.mass K η q W s.pair =
      HotCubes.cubeV (readMeasure W τ P ι) r.mass K η q W r.pair := by
  rw [funext (mass_eq hc h), funext (pair_eq hc h)]

theorem cubePrice_eq (K : Cells d L R w) (q : ℕ) (η ς ζ A : ℝ) :
    FullCharge.cubePrice s K q η ς ζ A = FullCharge.cubePrice r K q η ς ζ A := by
  funext t
  unfold FullCharge.cubePrice
  rw [cubeB_eq hc h, cubeV_eq hc h]

theorem badCharge_eq (K : Cells d L R w) (η : ℝ) (q : ℕ) :
    CrudeApply.Strip.badCharge s K η q = CrudeApply.Strip.badCharge r K η q :=
  cubeB_eq hc h K η q

end Prices

theorem vacancy_eq (ω : ReadSpace W τ P ι) (x : Sites d L) :
    CrudeApply.Strip.vacancy s ω x = CrudeApply.Strip.vacancy r ω x := by
  unfold CrudeApply.Strip.vacancy
  split
  · exact measured_norm_sq_eq hc h ω (annihilate ⟨x, by assumption⟩)
  · rfl

end Outside

private lemma row_distance {α β : Type} [Fintype β] (M : Matrix α β ℂ) (u v : α) :
    (∑ t, ‖M v t - M u t‖^2) =
      ((M * Mᴴ) v v - (M * Mᴴ) v u - (M * Mᴴ) u v + (M * Mᴴ) u u).re := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib, Complex.re_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  have he (z : ℂ) : ‖z‖^2 = (star z * z).re := by
    rw [RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  rw [he, star_sub]
  apply congrArg Complex.re
  ring

private lemma bond_filtered (s : Side W τ P ι κ) (ς : ℝ) (kc : ℕ) (ω : ReadSpace W τ P ι)
    (φ : Sites d L → ℝ) (x y : Sites d L) :
    s.bond ς kc ω φ x y =
      ∑ i : Fin 2, ∑ t : Side.Column W κ,
        ‖(scalarSiteDiag d L φ * s.filtered ς kc ω) (y,i) t -
          (scalarSiteDiag d L φ * s.filtered ς kc ω) (x,i) t‖^2 := by
  conv_rhs => rw [Finset.sum_comm]
  simp only [Side.bond, exteriorPair, HubbardTexture.sq2, Pi.sub_apply,
    Fintype.sum_prod_type, Side.filtered_column]

/-- Equality holds bond by bond for every common spatial weight. -/
theorem bond_eq (hc : s.cell = r.cell) (h : SameForm (row W s.wave) (row W r.wave))
    (ς : ℝ) (kc : ℕ) (ω : ReadSpace W τ P ι) (φ : Sites d L → ℝ) (x y : Sites d L) :
    s.bond ς kc ω φ x y = r.bond ς kc ω φ x y := by
  have hn : s.normalized ς kc ω = r.normalized ς kc ω := by
    unfold Side.normalized Side.matrixField
    rw [pair_eq hc h ω, chi_eq hc]
  have hg := weighted_gram_left (s.filtered_gram ς kc ω) (scalarSiteDiag d L φ)
  rw [hn, mass_eq hc h ω, ← weighted_gram_left (r.filtered_gram ς kc ω)] at hg
  rw [bond_filtered, bond_filtered]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [row_distance, row_distance, hg]

section Local
open Crude CrudeApply.Strip
variable (hc : s.cell = r.cell) (h : SameForm (row W s.wave) (row W r.wave))
include hc h

theorem local_bond_eq (R ζ ς : ℝ) (kc : ℕ) (Y : Region d L) (ω : ReadSpace W τ P ι) :
    (∑ e ∈ nearSurfaceBonds d L W Y (4*ζ*R), s.bond ς kc ω (fun _ => 1) e.1 e.2) =
      ∑ e ∈ nearSurfaceBonds d L W Y (4*ζ*R), r.bond ς kc ω (fun _ => 1) e.1 e.2 :=
  Finset.sum_congr rfl fun _ _ => bond_eq hc h ς kc ω _ _ _

theorem local_vacancy_eq (R ζ : ℝ) (Y : Region d L) (ω : ReadSpace W τ P ι) :
    (∑ x ∈ crudeLayer d W Y (5*ζ*R), vacancy s ω x) / R^2 =
      (∑ x ∈ crudeLayer d W Y (5*ζ*R), vacancy r ω x) / R^2 :=
  congrArg (· / R^2) (Finset.sum_congr rfl fun x _ => vacancy_eq hc h ω x)

/-- Subtract the crossing sum before integrating, so no integrability
assumptions are needed to separate terms. -/
theorem localQ_sub_crossing_eq (R ζ ς : ℝ) (kc : ℕ) (Y : Region d L)
    (ω : ReadSpace W τ P ι) :
    localQ s R ζ ς kc Y ω - (∑ e ∈ boundaryBondsIn d L W Y, crossing s ς kc ω e) =
      localQ r R ζ ς kc Y ω - (∑ e ∈ boundaryBondsIn d L W Y, crossing r ς kc ω e) := by
  unfold localQ localStrip
  rw [local_bond_eq hc h, local_vacancy_eq hc h]
  abel

theorem integral_local_bond_eq (R ζ ς : ℝ) (kc : ℕ) (Y : Region d L) :
    (∫ ω, ∑ e ∈ nearSurfaceBonds d L W Y (4*ζ*R), s.bond ς kc ω (fun _ => 1) e.1 e.2
      ∂readMeasure W τ P ι) =
    ∫ ω, ∑ e ∈ nearSurfaceBonds d L W Y (4*ζ*R), r.bond ς kc ω (fun _ => 1) e.1 e.2
      ∂readMeasure W τ P ι :=
  integral_congr_ae (ae_of_all _ (local_bond_eq hc h R ζ ς kc Y))

theorem integral_local_vacancy_eq (R ζ : ℝ) (Y : Region d L) :
    (∫ ω, (∑ x ∈ crudeLayer d W Y (5*ζ*R), vacancy s ω x) / R^2 ∂readMeasure W τ P ι) =
    ∫ ω, (∑ x ∈ crudeLayer d W Y (5*ζ*R), vacancy r ω x) / R^2 ∂readMeasure W τ P ι :=
  integral_congr_ae (ae_of_all _ (local_vacancy_eq hc h R ζ Y))

theorem integral_localQ_sub_crossing_eq (R ζ ς : ℝ) (kc : ℕ) (Y : Region d L) :
    (∫ ω, localQ s R ζ ς kc Y ω - (∑ e ∈ boundaryBondsIn d L W Y, crossing s ς kc ω e)
      ∂readMeasure W τ P ι) =
    ∫ ω, localQ r R ζ ς kc Y ω - (∑ e ∈ boundaryBondsIn d L W Y, crossing r ς kc ω e)
      ∂readMeasure W τ P ι :=
  integral_congr_ae (ae_of_all _ (localQ_sub_crossing_eq hc h R ζ ς kc Y))

end Local

#print axioms read_row
#print axioms measured_form
#print axioms form_inner_eq
#print axioms measured_inner_eq
#print axioms measured_norm_sq_eq
#print axioms mass_eq
#print axioms chi_eq
#print axioms gamma_eq
#print axioms pair_eq
#print axioms cubeB_eq
#print axioms cubeV_eq
#print axioms cubePrice_eq
#print axioms badCharge_eq
#print axioms vacancy_eq
#print axioms bond_eq
#print axioms local_bond_eq
#print axioms local_vacancy_eq
#print axioms localQ_sub_crossing_eq
#print axioms integral_local_bond_eq
#print axioms integral_local_vacancy_eq
#print axioms integral_localQ_sub_crossing_eq

end OneDrop.Shell.Front
