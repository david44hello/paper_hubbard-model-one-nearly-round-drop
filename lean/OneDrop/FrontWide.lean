-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.FrontEdge
public import SquareTJ.WideNearCold2D
import Mathlib

@[expose] public section
noncomputable section
namespace OneDrop.Shell.Front

open HubbardCoexistence HubbardCoexistence.Phys HubbardSurface HubbardFerro
open WeakExchange WeakExchange.JointState
open ExactHubbard ExactHubbard.Coherent
open SquareTJ.WideJoin2D SquareTJ.Wide.Near
open HubbardTexture (sq2)
open scoped Classical InnerProductSpace ComplexConjugate

private lemma sum_tests {E I J B : Type} [AddCommGroup E] [Module ℂ E]
    [Fintype I] [Fintype J] [Fintype B] {u : I → E} {v : J → E}
    (h : SameForm u v) (D : B → E →ₗ[ℂ] ℂ) :
    (∑ i, ∑ b, ‖D b (u i)‖ ^ 2) = ∑ j, ∑ b, ‖D b (v j)‖ ^ 2 := by
  rw [Finset.sum_comm, Finset.sum_comm (s := (Finset.univ : Finset J))]
  refine Finset.sum_congr rfl fun b _ => ?_
  have he := h (D b) (D b)
  simp only [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal] at he
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, Complex.ofReal_sum]
  simp only [Complex.ofReal_pow]
  exact he

section Crossing

variable {B E : Type} [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E]

/-- Move the phase of the transfer into the spinor. Opposite spinors separate
the interference term from the two diagonal terms. -/
private lemma cross_split (v : Spinor) (a : ℝ) {c : ℂ} (hc : ‖c‖ = 1)
    (x : B) (y : E) (u : TJConf B → Fock E) :
    crossCost v ((a : ℂ) * c) x y u =
      (1 + a) / 2 * crossCost (conj c • v) 1 x y u +
      (1 - a) / 2 * crossCost (-(conj c • v)) 1 x y u +
      (a ^ 2 - 1) * outerWeight y 1 u := by
  have ho : outerWeight y c u = outerWeight y 1 u := by
    simp only [outerWeight, norm_smul, hc, norm_one]
  have hp : sideCross (conj c • v) 1 x y u = sideCross v c x y u := by
    unfold sideCross
    refine Finset.sum_congr rfl fun b _ => ?_
    split
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [one_smul, inner_smul_left, Pi.smul_apply, smul_eq_mul]
      congr 1
      ring
    · rfl
  have hn (w : Spinor) : sideCross (-w) 1 x y u = -sideCross w 1 x y u := by
    unfold sideCross
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    split
    · simp only [Pi.neg_apply, mul_neg, neg_mul, Complex.neg_re, Finset.sum_neg_distrib]
    · rw [neg_zero]
  simp only [crossCost, outer_real_smul, cross_real_smul, ho, hn, hp]
  ring

end Crossing

variable {L : ℕ} [NeZero L] {W : Region .d2 L} {τ : ℝ} {P : Finset (Region .d2 L)}
    {ι κ κ' : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [Fintype κ']
    {s : Side W τ P ι κ} {r : Side W τ P ι κ'}

private lemma read_rows (s : Side W τ P ι κ) (ω : ReadSpace W τ P ι) :
    (fun k : TJConf ↥W × κ => s.f ω k.2 k.1) =
      fun k => ((spinRead s.cell ω.2).comp (readExterior W ω.1)) (row W s.wave k) := by
  funext k
  rw [Side.f, ← sample_coord, sample_fiber s.disjoint s.outside]
  rfl

private lemma exterior_form (hc : s.cell = r.cell) (h : Matches W s.wave r.wave)
    (ω : ReadSpace W τ P ι) :
    SameForm (fun k : TJConf ↥W × κ => s.f ω k.2 k.1)
      (fun k : TJConf ↥W × κ' => r.f ω k.2 k.1) := by
  rw [read_rows s ω, read_rows r ω, hc]
  exact h.outside.map ((spinRead r.cell ω.2).comp (readExterior W ω.1))

private lemma sum_outer_eq (hc : s.cell = r.cell) (h : Matches W s.wave r.wave)
    (ω : ReadSpace W τ P ι) (y : ↥Wᶜ) :
    (∑ i, outerWeight y 1 (s.f ω i)) = ∑ i, outerWeight y 1 (r.f ω i) := by
  have he := sum_tests (exterior_form hc h ω) (fun Y : Finset ↥Wᶜ =>
    (EuclideanSpace.proj Y).toLinearMap.comp (annihilate y))
  simp only [Fintype.sum_prod_type] at he
  unfold outerWeight
  rw [Finset.sum_comm, Finset.sum_comm (s := (Finset.univ : Finset κ'))]
  simp only [one_smul, PiLp.norm_sq_eq_of_L2]
  exact he

private lemma sum_cross_eq (hc : s.cell = r.cell) (h : Matches W s.wave r.wave)
    (ω : ReadSpace W τ P ι) (x : ↥W) (y : ↥Wᶜ) (hx : x.val ∈ rim .d2 W)
    (v : Spinor) (hv : sq2 v = 1) (t : ℂ) :
    (∑ i, crossCost v t x y (s.f ω i)) = ∑ i, crossCost v t x y (r.f ω i) := by
  have hu (w : Spinor) (hw : sq2 w = 1) :
      (∑ i, crossCost w 1 x y (s.f ω i)) = ∑ i, crossCost w 1 x y (r.f ω i) := by
    have he := boundaryEdgeCost_eq hc x.val y.val x.property y.property (h.edge x hx) ω (fun _ => w)
    rw [JointState.boundaryEdgeCost_eq _ _ _ _ hw, JointState.boundaryEdgeCost_eq _ _ _ _ hw] at he
    exact he
  let c := Complex.exp ((t.arg : ℂ) * Complex.I)
  have ht : (‖t‖ : ℂ) * c = t := Complex.norm_mul_exp_arg_mul_I t
  have hc' : ‖c‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hp : sq2 (conj c • v) = 1 := by
    rw [WeakExchange.sq2_smul, Complex.norm_conj, hc', hv, one_pow, one_mul]
  have hn : sq2 (-(conj c • v)) = 1 := by
    simpa only [sq2, Pi.neg_apply, norm_neg] using hp
  rw [← ht]
  simp only [cross_split v ‖t‖ hc', Finset.sum_add_distrib, ← Finset.mul_sum,
    hu _ hp, hu _ hn, sum_outer_eq hc h ω y]

/-- At an exterior site each spin component is a linear functional of the
Fock vector. Taking the same interior twice makes the layer exactly Wᶜ. -/
private lemma wide_tests (ς : ℝ) (kc : ℕ) (b : Sites .d2 L → ℝ)
    (χ : Sites .d2 L → Spinor) (φ : Sites .d2 L → ℝ) (x : Sites .d2 L) (hx : x ∈ Wᶜ) :
    ∃ D : Finset ↥Wᶜ → Fin 2 → Fock ↥Wᶜ →ₗ[ℂ] ℂ,
      ∀ Y j u, D Y j u = wideWeightedG Wᶜ ς kc b χ φ u Y x j := by
  let z : ↥(layer W W) := ⟨x, Finset.mem_inter.mpr ⟨hx, hx⟩⟩
  let T := wideTextureRows (layer W W) Wᶜ ς kc b χ
  let ξ := wideSpin Wᶜ b χ
  let A (Y : Finset ↥Wᶜ) (w : ↥Wᶜ) := (EuclideanSpace.proj Y).toLinearMap.comp (annihilate w)
  refine ⟨fun Y j => (star (ξ x) j) • ((φ x : ℂ) • ∑ w, T z w • A Y w), ?_⟩
  intro Y j u
  have he : modTexVec φ T ξ u Y z = wideWeightedG Wᶜ ς kc b χ φ u Y x :=
    modTexVec_wide_eq_wideWeightedG Finset.inter_subset_left ς kc b χ φ (fun _ _ _ => rfl) u Y z
  rw [← he]
  simp only [LinearMap.smul_apply, LinearMap.sum_apply, modTexVec, Pi.smul_apply, smul_eq_mul]
  rw [mul_comm (star (ξ x) j)]
  rfl

private lemma exterior_pair_eq (hc : s.cell = r.cell) (h : Matches W s.wave r.wave)
    (ω : ReadSpace W τ P ι) (ς : ℝ) (kc : ℕ) (b : Sites .d2 L → ℝ)
    (χ : Sites .d2 L → Spinor) (φ : Sites .d2 L → ℝ) (x y : Sites .d2 L)
    (hx : x ∈ Wᶜ) (hy : y ∈ Wᶜ) :
    wideExteriorPair W ς kc b χ φ (s.f ω) x y = wideExteriorPair W ς kc b χ φ (r.f ω) x y := by
  obtain ⟨Dx, hDx⟩ := wide_tests ς kc b χ φ x hx
  obtain ⟨Dy, hDy⟩ := wide_tests ς kc b χ φ y hy
  have he := sum_tests (exterior_form hc h ω)
    (fun k : Finset ↥Wᶜ × Fin 2 => Dy k.1 k.2 - Dx k.1 k.2)
  simpa only [Fintype.sum_prod_type, LinearMap.sub_apply, hDx, hDy,
    wideExteriorPair, sq2, Pi.sub_apply] using he

/-- The local wide-window price is determined at each reading by the exterior
and twisted edge forms and the cell assignment. The two registers are arbitrary. -/
theorem wideLocal_eq (hc : s.cell = r.cell) (h : Matches W s.wave r.wave)
    (ω : ReadSpace W τ P ι) (ς ζ R : ℝ) (kc : ℕ) (Y : Region .d2 L) :
    wideLocal s ω ς ζ R kc Y = wideLocal r ω ς ζ R kc Y := by
  unfold wideLocal
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) (congrArg (· / R ^ 2) ?_)
  · refine Finset.sum_congr rfl fun e he => ?_
    obtain ⟨hx, hy⟩ := Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).1
    unfold nearPair
    rw [hc]
    exact exterior_pair_eq hc h ω ς kc _ _ _ _ _ hx hy
  · refine Finset.sum_congr rfl fun e he => ?_
    have hx : e.1 ∈ rim .d2 W := Finset.mem_image.mpr ⟨e, (Finset.mem_filter.mp he).1, rfl⟩
    unfold crossPair
    split
    · rename_i hm
      have hs : sideWideSpin s ς ζ R ω = sideWideSpin r ς ζ R ω := by
        unfold sideWideSpin
        rw [hc]
      have ht : sideWideMult s ς ζ R ω = sideWideMult r ς ζ R ω := by
        unfold sideWideMult
        rw [hc]
      rw [hs, ht]
      exact sum_cross_eq hc h ω ⟨e.1, hm.1⟩ ⟨e.2, hm.2⟩ hx _ (sideWideSpin_unit r ς ζ R ω e.2) _
    · rfl
  · refine Finset.sum_congr rfl fun x _ => ?_
    unfold JointHotCut.density
    split
    · exact sum_outer_eq hc h ω _
    · rfl

#print axioms wideLocal_eq

end OneDrop.Shell.Front
