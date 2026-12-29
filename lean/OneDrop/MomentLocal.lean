-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.LocalLift
import WeakExchange.JointStateFermion
import Mathlib

@[expose] public section
noncomputable section

namespace OneDrop.Shell

open HubbardCoexistence HubbardFerro

variable {V W Z : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    [Fintype Z] [DecidableEq Z]

namespace MomentLocal

/-- Both lists are in product order. The second list is reversed when
passing from the indexing convention of `moment` to this one. -/
private def word {X : Type} (a : X → V) (s t : List (X × Fin 2)) : ElectronOp V :=
  (s.map fun x => create (spinMap a x)).prod *
    (t.map fun x => annihilate (spinMap a x)).prod

private lemma prod_lift {ι κ X : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (j : ι → κ) (C : ι → Module.End ℂ (Fock ι)) (D : κ → Module.End ℂ (Fock κ))
    (h : ∀ x f, D (j x) (lift j f) = lift j (C x f)) (a : X → ι)
    (s : List X) (f : Fock ι) :
    (s.map fun x => D (j (a x))).prod (lift j f) =
      lift j ((s.map fun x => C (a x)).prod f) := by
  induction s with
  | nil => rfl
  | cons x s ih =>
    rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons,
      Module.End.mul_apply, ih, h, Module.End.mul_apply]

private lemma pull_word {A : Finset Z} (i : V → Z) (hi : Function.Injective i)
    (a : ↥A → V) (ha : ∀ x, i (a x) = x.val) (s t : List (↥A × Fin 2)) :
    pullOp (spinMap i) (word Subtype.val s t) = word a s t := by
  have hs := spinMap_injective i hi
  have he (x : ↥A × Fin 2) : spinMap Subtype.val x = spinMap i (spinMap a x) :=
    Prod.ext (ha x.1).symm rfl
  apply pullOp_eq_of_lift _ hs
  intro f
  simp only [word, Module.End.mul_apply, he]
  rw [prod_lift _ annihilate annihilate (annihilate_lift _ hs) (spinMap a) t,
    prod_lift _ create create (create_lift _ hs) (spinMap a) s]

private lemma indices {X : Type} (s : List X) {n : ℕ} (hs : s.length = n) :
    ∃ u : Fin n → X, (List.finRange n).map u = s := by
  subst n
  exact ⟨s.get, by rw [← List.ofFn_eq_map, List.ofFn_get]⟩

/-- Commute one annihilator through the creators of `t`. The prefix `s`
records those already crossed. Each contraction removes a balanced pair. -/
private lemma move_one {X : Type} (a : X → V) (L : ElectronOp V →ₗ[ℂ] ℂ)
    (h : ∀ s t, s.length = t.length → L (word a s t) = 0)
    (x : X × Fin 2) (s t u : List (X × Fin 2)) (hlen : s.length + t.length = u.length + 1) :
    L ((s.map fun y => create (spinMap a y)).prod *
      (annihilate (spinMap a x) * word a t u)) = 0 := by
  induction t generalizing s with
  | nil =>
    have h₀ := h s (x :: u) (by simpa using hlen)
    simpa only [word, List.map_nil, List.prod_nil, one_mul, List.map_cons, List.prod_cons] using h₀
  | cons y t ih =>
    rw [List.length_cons] at hlen
    have h₁ := h (s ++ t) u (by rw [List.length_append]; omega)
    have h₂ := ih (s ++ [y]) (by rw [List.length_append, List.length_singleton]; omega)
    simp only [word, List.map_append, List.prod_append, List.map_singleton,
      List.prod_singleton, mul_assoc] at h₁ h₂
    rw [word, List.map_cons, List.prod_cons, mul_assoc (create _), ← mul_assoc (annihilate _),
      eq_sub_of_add_eq (WeakExchange.JointState.annihilate_create_anticomm _ _)]
    split <;> simp only [sub_mul, one_mul, zero_mul, mul_sub, mul_zero, mul_assoc,
      map_sub, map_zero, h₁, h₂, sub_zero]

/-- A functional vanishing on balanced words still vanishes on them after
left multiplication by a local operator. Quantifying over the functional
lets the multiplication case apply this assertion twice. -/
private lemma local_mul {A : Finset Z} {T : ElectronOp Z} (hT : FixedU.LocalOn A T)
    (L : ElectronOp Z →ₗ[ℂ] ℂ)
    (hL : ∀ s t : List (↥A × Fin 2), s.length = t.length → L (word Subtype.val s t) = 0) :
    ∀ s t : List (↥A × Fin 2), s.length = t.length → L (T * word Subtype.val s t) = 0 := by
  induction hT generalizing L with
  | zero => intro s t _; rw [zero_mul, map_zero]
  | one => intro s t h; rw [one_mul, hL s t h]
  | @gen x y hx hy =>
    intro s t h
    have hg := move_one (Subtype.val : ↥A → Z) L hL (⟨y.1, hy⟩, y.2)
      [(⟨x.1, hx⟩, x.2)] s t (by rw [List.length_singleton, h, add_comm])
    rw [List.map_singleton, List.prod_singleton] at hg
    rw [mul_assoc]
    exact hg
  | add _ _ ih₁ ih₂ =>
    intro s t h
    rw [add_mul, map_add, ih₁ L hL s t h, ih₂ L hL s t h, add_zero]
  | sub _ _ ih₁ ih₂ =>
    intro s t h
    rw [sub_mul, map_sub, ih₁ L hL s t h, ih₂ L hL s t h, sub_zero]
  | neg _ ih =>
    intro s t h
    rw [neg_mul, map_neg, ih L hL s t h, neg_zero]
  | smul c _ ih =>
    intro s t h
    rw [smul_mul_assoc, map_smul, ih L hL s t h, smul_zero]
  | @mul T S _ _ ihT ihS =>
    intro s t h
    rw [mul_assoc]
    exact ihS (L.comp (LinearMap.mulLeft ℂ T)) (ihT L hL) s t h

end MomentLocal

open MomentLocal

section Moments

variable {i : V → Z} {j : W → Z} {A : Finset Z} {a : ↥A → V} {b : ↥A → W}
    {ρ : ElectronOp V} {σ : ElectronOp W}

/-- Agreement of all balanced moments on the common sites implies agreement
of the complex traces for every operator in the local bilinear algebra. -/
theorem trace_pullOp_eq_of_moments (hi : Function.Injective i) (hj : Function.Injective j)
    (ha : ∀ x, i (a x) = x.val) (hb : ∀ x, j (b x) = x.val)
    (hm : ∀ n : ℕ, ∀ u v : Fin n → ↥A × Fin 2,
      moment ρ (spinMap a ∘ u) (spinMap a ∘ v) = moment σ (spinMap b ∘ u) (spinMap b ∘ v))
    (T : ElectronOp Z) (hT : FixedU.LocalOn A T) :
    LinearMap.trace ℂ (Fock (V × Fin 2)) (pullOp (spinMap i) T * ρ) =
      LinearMap.trace ℂ (Fock (W × Fin 2)) (pullOp (spinMap j) T * σ) := by
  let L := ((LinearMap.trace ℂ (Fock (V × Fin 2))).comp (LinearMap.mulRight ℂ ρ)).comp
      (pullOpLinear (spinMap i)) -
    ((LinearMap.trace ℂ (Fock (W × Fin 2))).comp (LinearMap.mulRight ℂ σ)).comp
      (pullOpLinear (spinMap j))
  have hL (s t : List (↥A × Fin 2)) (hst : s.length = t.length) :
      L (word Subtype.val s t) = 0 := by
    simp only [L, LinearMap.sub_apply, LinearMap.comp_apply, pullOpLinear_apply,
      pull_word i hi a ha, pull_word j hj b hb]
    apply sub_eq_zero.mpr
    obtain ⟨u, hu⟩ := indices s hst
    obtain ⟨v, hv⟩ := indices t.reverse (List.length_reverse (as := t))
    have hv' : (List.finRange t.length).reverse.map v = t := by
      rw [List.map_reverse, hv, List.reverse_reverse]
    rw [← hv', ← hu]
    simp only [word, List.map_map]
    exact hm t.length u v
  apply sub_eq_zero.mp
  change L T = 0
  simpa only [word, List.map_nil, List.prod_nil, mul_one] using local_mul hT L hL [] [] rfl

/-- The local expectations of the two lifted operators agree. -/
theorem stateExpect_pullOp_eq_of_moments (hi : Function.Injective i) (hj : Function.Injective j)
    (ha : ∀ x, i (a x) = x.val) (hb : ∀ x, j (b x) = x.val)
    (hm : ∀ n : ℕ, ∀ u v : Fin n → ↥A × Fin 2,
      moment ρ (spinMap a ∘ u) (spinMap a ∘ v) = moment σ (spinMap b ∘ u) (spinMap b ∘ v))
    (T : ElectronOp Z) (hT : FixedU.LocalOn A T) :
    stateExpect (pullOp (spinMap i) T) ρ = stateExpect (pullOp (spinMap j) T) σ :=
  congrArg Complex.re (trace_pullOp_eq_of_moments hi hj ha hb hm T hT)

end Moments

section Sea

open HubbardRegion (Direction Lattice)

variable {d : Dim} {P Q : Parameters d} {r s R : ℝ} {p : Direction}
    {B C : Finset (Lattice d)} {Φ : ElectronOp ↥B} {Ψ : ElectronOp ↥C}

/-- The two particle-hole signs together depend only on the displacement. -/
private lemma seaCovariance_of_sub_eq {x y z w : Lattice d} (h : x - y = z - w)
    (σ τ : Fin 2) : seaCovariance p R x y σ τ = seaCovariance p R z w σ τ := by
  have sign (u v : Lattice d) : stagger u * stagger v = stagger (u - v) := by
    simp only [stagger, Pi.sub_apply, Finset.sum_sub_distrib, Int.even_iff]
    split_ifs <;> norm_num <;> omega
  have point (u v : Lattice d) :
      latticePoint u - latticePoint v = latticePoint (u - v) := by
    ext k
    simp [latticePoint]
  have he : x = y ↔ z = w := by rw [← sub_eq_zero, h, sub_eq_zero]
  simp only [seaCovariance, holeKernel, point, sign, h, he]

/-- Two deep samples of the same sea have equal moments whenever the
correspondence preserves lattice displacements, including odd translations. -/
theorem SameSea.moments_eq_of_sub_eq {X : Type} {a : X → ↥B} {b : X → ↥C}
    (hΦ : SameSea P r R p B Φ) (hΨ : SameSea Q s R p C Ψ)
    (ha : ∀ x, scaledPoint R (a x).val ∈ deep P r (P.D + 1))
    (hb : ∀ x, scaledPoint R (b x).val ∈ deep Q s (Q.D + 1))
    (hsub : ∀ x y, (a x).val - (a y).val = (b x).val - (b y).val)
    (n : ℕ) (u v : Fin n → X × Fin 2) :
    moment Φ (spinMap a ∘ u) (spinMap a ∘ v) = moment Ψ (spinMap b ∘ u) (spinMap b ∘ v) := by
  rw [hΦ.2 n (spinMap a ∘ u) (spinMap a ∘ v) (fun k => ⟨ha (u k).1, ha (v k).1⟩),
    hΨ.2 n (spinMap b ∘ u) (spinMap b ∘ v) (fun k => ⟨hb (u k).1, hb (v k).1⟩)]
  apply congrArg Matrix.det
  ext k l
  exact seaCovariance_of_sub_eq (hsub (u k).1 (v l).1) (u k).2 (v l).2

/-- On matching deep sites, local tests cannot distinguish the lifted states. -/
theorem SameSea.stateExpect_pullOp_eq {A : Finset Z} {i : ↥B → Z} {j : ↥C → Z}
    {a : ↥A → ↥B} {b : ↥A → ↥C}
    (hΦ : SameSea P r R p B Φ) (hΨ : SameSea Q s R p C Ψ)
    (hi : Function.Injective i) (hj : Function.Injective j)
    (ha : ∀ x, i (a x) = x.val) (hb : ∀ x, j (b x) = x.val)
    (hB : ∀ x, scaledPoint R (a x).val ∈ deep P r (P.D + 1))
    (hC : ∀ x, scaledPoint R (b x).val ∈ deep Q s (Q.D + 1))
    (hsub : ∀ x y, (a x).val - (a y).val = (b x).val - (b y).val)
    (T : ElectronOp Z) (hT : FixedU.LocalOn A T) :
    stateExpect (pullOp (spinMap i) T) Φ = stateExpect (pullOp (spinMap j) T) Ψ :=
  stateExpect_pullOp_eq_of_moments hi hj ha hb
    (hΦ.moments_eq_of_sub_eq hΨ hB hC hsub) T hT

end Sea

#print axioms trace_pullOp_eq_of_moments
#print axioms stateExpect_pullOp_eq_of_moments
#print axioms SameSea.moments_eq_of_sub_eq
#print axioms SameSea.stateExpect_pullOp_eq

end OneDrop.Shell
