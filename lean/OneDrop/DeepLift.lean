-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.Shell
public import OneDrop.VacancySigns
public import HubbardRegion.Trial.Dressed
public import HubbardDoping.Main.Bridge
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

namespace OneDrop.Shell

open HubbardCoexistence HubbardCoexistence.Phys
open HubbardCoexistence.Phys.LocalGauge (gauged)
open HubbardDoping (confOf holeVec holeVec_eq holeVec_confOf sum_conf)
open HubbardRegion (Spinor)
open HubbardRegion.Trial (trialSpin trial_dummy assigned assigned_unit up conjugate)
open HubbardRegion.Pieces.ProductState (tensor inner_tensor)
open scoped ComplexConjugate InnerProductSpace

variable {V : Type} [Fintype V] [DecidableEq V]
  {e : V → ℝ} {g : TJConf V → ℝ}
  {U : Finset V → V → Spinor} {T : Set V} {b : Spinor}
  {ψ χ : Fock (V × Fin 2)} {f h : Fock V}

namespace DeepLift

/-- Removing an electron preserves the constraint against double occupation. -/
private lemma projected_annihilate (hp : ψ ∈ projectedSpace V) (p : V × Fin 2) :
    annihilate p ψ ∈ projectedSpace V := by
  intro S hS
  have hd : ¬ NoDouble (insert p S) := fun hn => hS fun x hx =>
    hn x ⟨Finset.mem_insert_of_mem hx.1, Finset.mem_insert_of_mem hx.2⟩
  simp [annihilate_apply, hp _ hd]

/-- The spin at a hole is the dummy spin. Filling it changes just one
factor of the tensor, even when the texture depends on the other holes. -/
private lemma tensor_fill {x : V} (σ : Fin 2) {η : TJConf V} (hx : η x = none)
    (hu : ∀ X, U X x = b ∧ U (insert x X) = U X) :
    tensor (assigned U ((holes η).erase x))
        (fun y => (Function.update η x (some σ) y).getD 0) =
      conj (b σ) * tensor (assigned U (holes η)) (fun y => (η y).getD 0) := by
  have hm := (mem_holes η x).mpr hx
  have he := (hu ((holes η).erase x)).2
  rw [Finset.insert_erase hm] at he
  unfold tensor
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ x),
      ← Finset.mul_prod_erase Finset.univ
        (fun y => assigned U (holes η) y ((η y).getD 0)) (Finset.mem_univ x)]
  have h₀ : assigned U (holes η) x ((η x).getD 0) = 1 := by
    simp [assigned, hm, hx, up]
  simp only [h₀, one_mul, Function.update_self]
  congr 1
  · simp [assigned, (hu ((holes η).erase x)).1, conjugate]
  · refine Finset.prod_congr rfl fun y hy => ?_
    have hne := (Finset.mem_erase.mp hy).1
    simp [assigned, hne, he]

variable (hg : ∀ η, g η * g η = 1)
  (hfill : ∀ η x σ, η x = none →
    jwSign (x, σ) (emb η) * g (Function.update η x (some σ)) =
      g η * e x * jwSign x ((holes η).erase x))

include hg hfill in
private lemma gauged_fill (ψ : Fock (V × Fin 2)) {x : V} (σ : Fin 2)
    {η : TJConf V} (hx : η x = none) :
    gauged g (annihilate (x, σ) ψ) η =
      (e x : ℂ) * jwSign x ((holes η).erase x) *
        gauged g ψ (Function.update η x (some σ)) := by
  have hs : g η * jwSign (x, σ) (emb η) =
      e x * jwSign x ((holes η).erase x) * g (Function.update η x (some σ)) := by
    calc
      _ = g η * (jwSign (x, σ) (emb η) * g (Function.update η x (some σ))) *
          g (Function.update η x (some σ)) := by rw [mul_assoc, mul_assoc, hg, mul_one]
      _ = _ := by rw [hfill η x σ hx, ← mul_assoc, ← mul_assoc, hg, one_mul]
  have hm : (x, σ) ∉ emb η := by simp [hx]
  rw [gauged, annihilate_apply, ite_eq_right hm, ← emb_fill σ hx, gauged,
    ← mul_assoc, ← Complex.ofReal_mul, hs, Complex.ofReal_mul, Complex.ofReal_mul, mul_assoc]

include hg hfill in
/-- In the dressed amplitudes a local electron annihilator creates a hole. -/
private lemma annihilate_trial (hp : ψ ∈ projectedSpace V)
    (hψ : gauged g ψ = confOf (trialSpin f.ofLp U))
    {x : V} (σ : Fin 2) (hu : ∀ X, U X x = b ∧ U (insert x X) = U X) :
    gauged g (annihilate (x, σ) ψ) =
      confOf (trialSpin (((e x : ℂ) * conj (b σ)) • create x f).ofLp U) := by
  funext η
  by_cases hx : η x = none
  · have hm := (mem_holes η x).mpr hx
    rw [gauged_fill hg hfill ψ σ hx, hψ, confOf, confOf, trialSpin, trialSpin,
      holes_fill, tensor_fill σ hx hu, PiLp.smul_apply, smul_eq_mul,
      create_apply, ite_eq_left hm]
    ring
  · have hm : x ∉ holes η := mt (mem_holes η x).mp hx
    have hz : annihilate (x, σ) ψ (emb η) = 0 := by
      rw [annihilate_apply]
      split
      · rfl
      · rename_i hs
        obtain ⟨τ, hτ⟩ := Option.ne_none_iff_exists'.mp hx
        have hn : σ ≠ τ := fun h => hs ((mem_emb _ _ _).mpr (hτ.trans (congrArg some h.symm)))
        have hd := not_noDouble_of_mem hn (Finset.mem_insert_self (x, σ) (emb η))
          (Finset.mem_insert_of_mem ((mem_emb _ _ _).mpr hτ))
        rw [hp _ hd, mul_zero]
    rw [gauged, hz, mul_zero, confOf, trialSpin, PiLp.smul_apply, smul_eq_mul,
      create_apply, ite_eq_right hm, mul_zero, zero_mul]

include hg in
/-- Dressed vectors have the same complex overlaps as their hole amplitudes. -/
private lemma inner_trial (hu : ∀ X z, ‖U X z‖ = 1) (hp : ψ ∈ projectedSpace V)
    (hψ : gauged g ψ = confOf (trialSpin f.ofLp U))
    (hχ : gauged g χ = confOf (trialSpin h.ofLp U)) :
    ⟪ψ, χ⟫_ℂ = ⟪f, h⟫_ℂ := by
  have reindex (u v : TJConf V → ℂ) :
      (∑ η, conj (u η) * v η) = ∑ X, ∑ s, conj (holeVec u X s) * holeVec v X s := by
    rw [sum_conf]
    refine Finset.sum_congr rfl fun X _ => Finset.sum_congr rfl fun s _ => ?_
    rw [holeVec_eq, holeVec_eq]
    split <;> simp
  rw [LocalGauge.inner_eq_gauged hg hp, hψ, hχ, reindex,
    holeVec_confOf _ (trial_dummy _ _), holeVec_confOf _ (trial_dummy _ _),
    PiLp.inner_apply]
  refine Finset.sum_congr rfl fun X _ => ?_
  calc
    _ = conj (f X) * h X *
        ∑ s, conj (tensor (assigned U X) s) * tensor (assigned U X) s := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [trialSpin, trialSpin, map_mul, mul_mul_mul_comm]
    _ = _ := by
      rw [inner_tensor, RCLike.inner_apply]
      simp [inner_self_eq_norm_sq_to_K, assigned_unit hu, mul_comm]

variable (ht : ∀ x ∈ T, ∀ X, U X x = b ∧ U (insert x X) = U X)

include hg hfill ht in
/-- In a reversed word the zeroth index acts first. No sites have to
be distinct, and each step still gives a projected vector. -/
private lemma annihilate_word (hp : ψ ∈ projectedSpace V)
    (hψ : gauged g ψ = confOf (trialSpin f.ofLp U))
    {n : ℕ} (i : Fin n → V × Fin 2) (hi : ∀ k, (i k).1 ∈ T) :
    ((List.finRange n).reverse.map fun k => annihilate (i k)).prod ψ ∈ projectedSpace V ∧
    gauged g (((List.finRange n).reverse.map fun k => annihilate (i k)).prod ψ) =
      confOf (trialSpin ((∏ k, (e (i k).1 : ℂ) * conj (b (i k).2)) •
        ((List.finRange n).reverse.map fun k => create (i k).1).prod f).ofLp U) := by
  induction n generalizing ψ f with
  | zero => simp [hp, hψ]
  | succ n ih =>
    have h₀ := annihilate_trial hg hfill hp hψ (i 0).2 (ht _ (hi 0))
    obtain ⟨hp', hψ'⟩ := ih (projected_annihilate hp (i 0)) h₀
      (fun k => i k.succ) (fun k => hi k.succ)
    simp only [List.finRange_succ, List.reverse_cons, List.map_append, List.prod_append,
      List.map_singleton, List.prod_singleton, ← List.map_reverse, List.map_map,
      Function.comp_def, Module.End.mul_apply]
    refine ⟨hp', ?_⟩
    rw [hψ', map_smul, smul_smul, Fin.prod_univ_succ, mul_comm _ ((e (i 0).1 : ℂ) * _)]

/-- Move an ordered product across the inner product, reversing its order. -/
private lemma inner_word {ι α : Type} [Fintype ι]
    (C A : α → Module.End ℂ (Fock ι))
    (hadj : ∀ k v w, ⟪v, C k w⟫_ℂ = ⟪A k v, w⟫_ℂ)
    (l : List α) (v w : Fock ι) :
    ⟪v, (l.map C).prod w⟫_ℂ = ⟪(l.reverse.map A).prod v, w⟫_ℂ := by
  induction l generalizing v with
  | nil => simp
  | cons k l ih =>
    rw [List.map_cons, List.prod_cons, Module.End.mul_apply, hadj, ih,
      List.reverse_cons, List.map_append, List.prod_append, List.map_singleton,
      List.prod_singleton, Module.End.mul_apply]

end DeepLift

open DeepLift

/-- Local CAR moments of a family of lifted hole amplitudes. Both products
in the hole trace retain their original order, with creation and annihilation
interchanged. No normalization or fixed charge sector is needed. -/
theorem moment_lifted {I : Type*} [Fintype I]
    (hg : ∀ η, g η * g η = 1)
    (hfill : ∀ η x σ, η x = none →
      jwSign (x, σ) (emb η) * g (Function.update η x (some σ)) =
        g η * e x * jwSign x ((holes η).erase x))
    (hu : ∀ X z, ‖U X z‖ = 1)
    (ht : ∀ x ∈ T, ∀ X, U X x = b ∧ U (insert x X) = U X)
    {ξ : I → Fock (V × Fin 2)} {F : I → Finset V → ℂ}
    (hp : ∀ l, ξ l ∈ projectedSpace V)
    (hξ : ∀ l, gauged g (ξ l) = confOf (trialSpin (F l) U))
    {n : ℕ} (i j : Fin n → V × Fin 2) (hij : ∀ k, (i k).1 ∈ T ∧ (j k).1 ∈ T) :
    moment (∑ l, pureOp (ξ l)) i j =
      (∏ k, (e (i k).1 : ℂ) * b (i k).2) *
      (∏ k, (e (j k).1 : ℂ) * conj (b (j k).2)) *
      LinearMap.trace ℂ (Fock V)
        (((List.finRange n).map fun k => annihilate (i k).1).prod *
         ((List.finRange n).reverse.map fun k => create (j k).1).prod *
         ∑ l, pureOp (WithLp.toLp 2 (F l))) := by
  simp only [moment, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  obtain ⟨hpi, hi⟩ := annihilate_word (f := WithLp.toLp 2 (F l)) hg hfill ht
    (hp l) (hξ l) i (fun k => (hij k).1)
  have hj := (annihilate_word (f := WithLp.toLp 2 (F l)) hg hfill ht
    (hp l) (hξ l) j (fun k => (hij k).2)).2
  rw [LocalGauge.trace_pureOp, LocalGauge.trace_pureOp, Module.End.mul_apply,
    Module.End.mul_apply,
    inner_word (fun k => create (i k)) (fun k => annihilate (i k))
      (fun _ _ _ => by rw [create, LinearMap.adjoint_inner_right]),
    inner_word (fun k => annihilate (i k).1) (fun k => create (i k).1)
      (fun _ _ _ => by rw [create, LinearMap.adjoint_inner_left]),
    inner_trial hg hu hpi hi hj, inner_smul_left, inner_smul_right, ← mul_assoc]
  simp only [map_prod, map_mul, Complex.conj_ofReal, Complex.conj_conj]

#print axioms moment_lifted

end OneDrop.Shell
