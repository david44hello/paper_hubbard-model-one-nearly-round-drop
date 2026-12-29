-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.DressLift
public import OneDrop.DeepLift
public import OneDrop.FreeAmps
public import OneDrop.ComplementWick
public import OneDrop.LocalTurn
public import OneDrop.TrialSupport
public import RoundDrop.SpinFramePatch
import Mathlib

@[expose] public section
noncomputable section
namespace OneDrop.Shell

open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardRegion (Spinor Direction Space Lattice pauliProject)
open HubbardRegion.Trial (Rotation)
open HubbardRegion.Trial.Rotation (ampDensity ampPair ampCovariance)
open RoundDrop.SpinFrame (baseSpinor baseSpinor_norm baseSpinor_pauliProject)
open Filter Topology MeasureTheory
open scoped ComplexOrder InnerProductSpace ComplexConjugate Classical Matrix

variable {V : Type} [Fintype V] [DecidableEq V] {e : V → ℝ} {G : SimpleGraph V}
    {γ : Matrix V V ℂ} {ρmax : ℝ} {b : Spinor} {T : Set V}
    {d : Dim} {A : Finset (Lattice d)} {R r : ℝ} {p : Direction} {a : Parameters d}

def dressedCov (e : V → ℝ) (b : Spinor) (γ : Matrix V V ℂ)
    (i j : V × Fin 2) : ℂ :=
  ((e i.1 : ℂ)*b i.2) * (1-γ) i.1 j.1 * ((e j.1:ℂ)*conj (b j.2))

lemma dressed_det {n : ℕ} (i j : Fin n → V × Fin 2) (e : V → ℝ)
    (b : Spinor) (γ : Matrix V V ℂ) :
    (∏ k, (e (i k).1:ℂ)*b (i k).2) * (∏ k,(e (j k).1:ℂ)*conj (b (j k).2)) *
      Matrix.det (Matrix.of fun k l : Fin n => (1-γ) (i k).1 (j l).1) =
      Matrix.det (Matrix.of fun k l : Fin n => dressedCov e b γ (i k) (j l)) := by
  let X := fun k => (e (i k).1:ℂ)*b (i k).2
  let Y := fun k => (e (j k).1:ℂ)*conj (b (j k).2)
  let Z := Matrix.of fun k l : Fin n => (1-γ) (i k).1 (j l).1
  have he : (Matrix.of fun k l : Fin n => dressedCov e b γ (i k) (j l)) =
      Matrix.diagonal X * Z * Matrix.diagonal Y := by
    ext k l
    simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.of_apply, dressedCov, X, Y, Z]
  rw [he,Matrix.det_mul,Matrix.det_mul,Matrix.det_diagonal,Matrix.det_diagonal]
  unfold X Y Z
  ring

structure DressedState (G : SimpleGraph V) (e : V → ℝ) (b : Spinor)
    (T : Set V) (U : Rotation V) (γ : Matrix V V ℂ) (Φ : ElectronOp V) : Prop where
  state : IsState Φ
  range : LinearMap.range Φ ≤ projectedSpace V
  vacancy : ∀ x, stateExpect (emptyOp x) Φ = (γ x x).re
  bond : ∀ {m : ℕ} {δ r ρmax : ℝ}, U.LocalSmall m r → 0 < δ →
    (∀ x, (γ x x).re ≤ ρmax) → ∀ x y, G.Adj x y →
    stateExpect (kineticBond x y) Φ ≤
      U.covarianceCost m δ r ρmax x y (γ x x).re (γ y y).re (γ x y)
  moments : ∀ n : ℕ, ∀ i j : Fin n → V × Fin 2,
    (∀ k, (i k).1 ∈ T ∧ (j k).1 ∈ T) →
    moment Φ i j = Matrix.det (Matrix.of fun k l : Fin n => dressedCov e b γ (i k) (j l))

set_option maxHeartbeats 1500000 in
theorem lift_free (he : ∀ x, e x * e x = 1)
    (hedge : ∀ x y, G.Adj x y → e x * e y = -1)
    (hγ : γ.PosSemidef) (hI : (1-γ).PosSemidef) (U : Rotation V)
    (ht : ∀ x ∈ T, ∀ X, U.spin X x = b ∧ U.spin (insert x X) = U.spin X) :
    ∃ Φ, DressedState G e b T U γ Φ := by
  obtain ⟨F,hm,hcard,hcov,hpair,hwick⟩ := exists_free_amps γ hγ hI
  obtain ⟨g,hg,hfill⟩ := exists_vacancySigns e he
  have hGauge := isVacancyGauge_of_vacancySigns hg hfill G hedge
  obtain ⟨ξ,hξ,hstate,hsub,hvac,hh⟩ := exists_dressLift F hm
    (fun i => ⟨_,hcard i⟩) U.spin_unit hGauge
  let sg := (stdSign V).sgn
  have hc (x y) : ampCovariance sg F x y = γ x y := hcov x y
  have hd (x) : ampDensity sg F x = (γ x x).re := by
    rw [← hc,HubbardRegion.Trial.Rotation.ampCovariance_self,Complex.ofReal_re]
  refine ⟨∑ i,pureOp (ξ i),hstate,hsub,fun x => (hvac x).trans (hd x),?_,?_⟩
  · intro m δ r ρmax hs hδ hmax x y he
    have hp (x z) : ampPair sg F x z ≤ (γ x x).re * ρmax := by
      have hn : 0 ≤ (γ x x).re := by
        rw [← hd]
        exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
      exact (hpair x z).trans (mul_le_mul_of_nonneg_left (hmax z) hn)
    rw [hh x y he,← hc x y]
    exact U.mixed_bond_covariance sg F hs (G.ne_of_adj he) hδ (hd x) (hd y)
      (fun z _ => hp x z) (fun z _ => hp y z)
  intro n i j hmem
  rw [moment_lifted hg hfill U.spin_unit ht (fun i => (hξ i).1) (fun i => (hξ i).2) i j hmem,
    complement_wick hwick n (fun k => (i k).1) (fun k => (j k).1)]
  exact dressed_det i j e b γ

def alternating (A : Finset (Lattice d)) (x : ↥A) : ℝ :=
  if Even (∑ i, x.val i) then 1 else -1

lemma alternating_sq (x : ↥A) : alternating A x * alternating A x = 1 := by
  unfold alternating
  split <;> norm_num

lemma alternating_edge (x y : ↥A) (hxy : (latSubGraph A).Adj x y) :
    alternating A x * alternating A y = -1 := by
  have step (x y : ↥A) (j : Fin d.toNat) (hy : y.val = x.val + Pi.single j 1) :
      alternating A x * alternating A y = -1 := by
    have he : ∑ i, y.val i = (∑ i, x.val i)+1 := by
      rw [hy]
      simp only [Pi.add_apply,Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_eq_single j (fun k _ hk => Pi.single_eq_of_ne hk 1) (by simp),
        Pi.single_eq_same]
    unfold alternating
    simp only [he,Int.even_iff]
    split_ifs <;> first | norm_num | omega
    all_goals omega
  obtain ⟨j,h|h⟩ := hxy
  · exact step x y j h
  rw [mul_comm]
  exact step y x j h

lemma sea_entry (hp : ‖p‖ = 1) {γ : Matrix ↥A ↥A ℂ} {x y : ↥A}
    (h : γ x y = holeKernel (d := d) R x.val y.val) (σ τ : Fin 2) :
    dressedCov (alternating A) (baseSpinor p) γ (x,σ) (y,τ) =
      seaCovariance p R x.val y.val σ τ := by
  have he (x : ↥A) : (alternating A x:ℂ) = stagger x.val := by
    simp [alternating,stagger,apply_ite Complex.ofReal]
  have hP : pauliProject p (EuclideanSpace.single τ 1) σ =
      conj (baseSpinor p τ) * baseSpinor p σ := by
    rw [baseSpinor_pauliProject hp]
    simp [EuclideanSpace.inner_single_right]
  simp only [dressedCov,Matrix.sub_apply,Matrix.one_apply,he,h,seaCovariance,hP,Subtype.val_inj]
  by_cases hxy : x = y
  · subst y
    have hsq : stagger x.val * stagger x.val = 1 := by
      rw [← he,← Complex.ofReal_mul,alternating_sq,Complex.ofReal_one]
    simp only [ite_true]
    linear_combination (baseSpinor p σ * conj (baseSpinor p τ)) * hsq
  simp only [ite_eq_right hxy]
  ring

end OneDrop.Shell
#print axioms OneDrop.Shell.lift_free
#print axioms OneDrop.Shell.sea_entry
