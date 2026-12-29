-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.WallSwitch
public import OneDrop.InnerPoly
public import OneDrop.WallBill
public import OneDrop.FiniteWall
public import OneDrop.SmoothWeight
import Mathlib

@[expose] public section
noncomputable section
namespace OneDrop.Shell

open MeasureTheory Filter Topology HubbardCoexistence HubbardFerro HubbardSurface
open HubbardRegion (Space Spinor Direction Lattice pauliProject)
open RoundDrop RoundDrop.Faces
open scoped Classical ENNReal InnerProductSpace ContDiff

open OneDrop.Transfer

variable {d : Dim} {W : Poly d} {r s : ℝ} {c : Layer d}

variable {ζ B D C t : ℝ} {p : Direction} {φ ψ : Space d → ℝ} {w : Layer d} {u v : Orbitals d}

open HubbardSurface.Sec1
variable {M₀ V : ℝ}

open HubbardRegion (alpha alpha_pos alpha_le_one)
open OneDrop.Nodal (HilbertH1 total gradSq)
variable {ι : Type} [Fintype ι] {f : Space d → Bundle ι}
    {g : Fin d.toNat → Space d → Bundle ι} {n : Space d → Direction} {A : Set (Space d)}
    {U δ : ℝ}

lemma total_price (hg : HilbertH1 f g) (hn : Aligned f n) (hA : MeasurableSet A) :
    alpha d * total g ≤ ∑ i, ∫ x, linePrice (alpha d) A n x (g i x) := by
  have hi (i : Fin d.toNat) (_ : i ∈ Finset.univ) :=
    (hg.2 i).1.integrable_norm_pow (p := 2) (by decide)
  unfold total gradSq
  rw [integral_finsetSum _ hi, Finset.mul_sum]
  refine Finset.sum_le_sum fun i h => ?_
  rw [← integral_const_mul]
  refine integral_mono ((hi i h).const_mul _)
    (linePrice_integrable _ hA hn.1 hn.2.1 (hg.2 i).1) fun x => ?_
  exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr (alpha_le_one d)) (sq_nonneg _))

def maxInput (d : Dim) (ζ M₀ : ℝ) :=
  max M₀ ((|surfaceTerm d + 2*ζ| + kappaConst d * M₀) / alpha d)

structure WallInput (W : Poly d) (r B D U V δ : ℝ) (p : Direction)
    (φ : Space d → ℝ) (u v : Orbitals d) (A : Set (Space d))
    (f : Space d → Bundle ι) (g : Fin d.toNat → Space d → Bundle ι) (n : Space d → Direction) : Prop where
  set : MeasurableSet A
  subset : A ⊆ slab W r D
  old : ∀ᵐ x ∂volume, x ∈ A → x ∈ u.occupied
  size : volume.real A ≤ V
  h1 : HilbertH1 f g
  aligned : Aligned f n
  measurable : Measurable f
  support : ∀ x, x ∉ A → f x = 0
  spin : ∀ x, B < level W r x → n x = p
  mass : (∫ x, ‖f x‖^2) ≤ U*V
  density : (∫ x, v.rho x) ≤ (∫ x, ‖f x‖^2) + δ*V
  cost : (∑ i, ∫ x, linePrice (alpha d) A n x (g i x)) ≤ (∫ x, v.kineticAt x)
  grad : total g ≤ U*V
  reserve : Reserve f φ

theorem Trimmed.input (h : Trimmed W r B D p φ u v) (hp : ‖p‖ = 1)
    (hr : 0 < r) (hD : 0 < D) (hV : volume.real (slab W r D) ≤ V)
    (hrV : r^(d.toNat-1) ≤ V) (hδ : 0 < δ)
    (hmass : (∫ x, v.rho x) ≤ M₀*V)
    (hcost : net v ≤ (surfaceTerm d + 2*ζ) * r ^ (d.toNat-1)) :
    ∃ (k : ℕ) (A : Set (Space d)) (f : Space d → Bundle (Fin k))
      (g : Fin d.toNat → Space d → Bundle (Fin k)) (n : Space d → Direction),
      WallInput W r B D (maxInput d ζ M₀) V δ p φ u v A f g n := by
  have hpos := (pow_pos hr (d.toNat-1)).trans_le hrV
  let A := toMeasurable volume v.occupied ∩ slab W r D
  have ha : MeasurableSet A :=
    (measurableSet_toMeasurable _ _).inter (closed_slab W r D).measurableSet
  have he : A =ᵐ[volume] v.occupied := by
    filter_upwards [h.state.occ.toMeasurable_ae_eq,h.support] with x hx hs
    exact propext ⟨fun hm => (Iff.of_eq hx).mp hm.1,
      fun hm => ⟨(Iff.of_eq hx).mpr hm,(hs hm).1⟩⟩
  have hN : MeasurableSet {x | B < level W r x} :=
    (isOpen_lt continuous_const (level_lip W r).continuous).measurableSet
  obtain ⟨k,f,g,n,hg,hn,hm,hs,hsp,hrho,hρ,hprice,hγ⟩ :=
    finite_wall v h.state A ha he p hp _ hN h.spin _ (mul_pos hδ hpos)
  refine ⟨k,A,f,g,n,ha,Set.inter_subset_right,?_,
    (measureReal_mono Set.inter_subset_right (compact_slab W hr hD).measure_lt_top.ne).trans hV,
    hg,hn,hm,hs,hsp,?_,hρ,hprice,?_,?_⟩
  · filter_upwards [he,h.support] with x hx ho hxA
    exact (ho ((Iff.of_eq hx).mp hxA)).2
  · exact (integral_mono_ae hg.1.norm.integrable_sq
      h.state.trial.density_integral.1 hrho).trans
      (hmass.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hpos.le))
  · apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right _ _) hpos.le)
    rw [div_mul_eq_mul_div,le_div_iff₀' (alpha_pos d),add_mul,mul_assoc (kappaConst d)]
    have hb := mul_le_mul (le_abs_self (surfaceTerm d + 2*ζ)) hrV (pow_pos hr _).le
      (abs_nonneg _)
    unfold net at hcost
    refine (total_price hg hn ha).trans (hprice.trans ?_)
    linarith only [hcost,hb,mul_le_mul_of_nonneg_left hmass (kappaConst_pos d).le]
  intro f' hf'
  exact (hγ f' hf').trans (h.bessel f' hf').2

end OneDrop.Shell
#print axioms OneDrop.Shell.Trimmed.input
