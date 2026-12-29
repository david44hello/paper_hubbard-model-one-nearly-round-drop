-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.Cut

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OneDrop.Cut

open HubbardCoexistence HubbardFerro FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut FromZero.Circuit
open scoped Classical

variable {d : Dim} {L : ℕ} [NeZero L]

/-- The two occurrences of the second-order family cancel at each support. -/
theorem short_add_tail_eq (d : Dim) (U : ℝ) (hd : 4 ∣ L) :
    let Z := potential d U hd
    Z.short + Z.tail =
      execute (program d hd U) hops - ExactHubbard.Pair.core d L U := by
  unfold potential ExactHubbard.Pair.short
  dsimp only
  abel

/-! We keep track of the vacuum on each individual support. This allows
arbitrary occupation on the other sites throughout the circuit. -/

private def EmptyOn (S : SetOfSites d L) (ψ : Vec d L) : Prop :=
  ∀ X : Config d L, ψ X ≠ 0 → ∀ p ∈ X, p.1 ∉ S

private def Kills (F : Family d L) : Prop :=
  ∀ (S : SetOfSites d L) (ψ : Vec d L), EmptyOn S ψ → F S ψ = 0

variable {S T : SetOfSites d L} {ψ : Vec d L} {F G H : Family d L}

private lemma EmptyOn.restrict (h : EmptyOn S ψ) (ht : T ⊆ S) : EmptyOn T ψ :=
  fun X hx p hp hpt => h X hx p hp (ht hpt)

private lemma EmptyOn.project (h : EmptyOn S ψ) (k : ℕ) :
    EmptyOn S (localDoublonProj S k ψ) := by
  intro X hx
  apply h X
  intro hz
  exact hx (by simp [localDoublonProj_apply, hz])

private lemma EmptyOn.annihilate_eq_zero (h : EmptyOn S ψ) {x : V d L}
    (hx : x ∈ S) (σ : Fin 2) : annihilate (x,σ) ψ = 0 := by
  ext X
  have hz : ψ (insert (x,σ) X) = 0 := by
    by_contra hn
    exact h _ hn (x,σ) (Finset.mem_insert_self _ _) hx
  simp [annihilate_apply, hz]

private lemma kills_hops : Kills (hops : Family d L) := by
  intro S ψ h
  rw [hops, LinearMap.smul_apply, LinearMap.sum_apply]
  conv_rhs => rw [← smul_zero (((1 / 2 : ℝ) : ℂ))]
  congr 1
  refine Finset.sum_eq_zero fun x hx => ?_
  rw [LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun y hy => ?_
  split
  · simp only [LinearMap.neg_apply, LinearMap.sum_apply, LinearMap.add_apply,
      Module.End.mul_apply, h.annihilate_eq_zero hx, h.annihilate_eq_zero hy,
      map_zero, add_zero, Finset.sum_const_zero, neg_zero]
  · rfl

private lemma EmptyOn.single_eq_zero (h : EmptyOn S ψ) {y : V d L}
    (hy : y ∈ S) : singleOp y ψ = 0 := by
  ext X
  rw [singleOp_apply, PiLp.zero_apply]
  by_cases hx : ψ X = 0
  · rw [hx, mul_zero]
  · have hn (σ : Fin 2) : (y,σ) ∉ X := fun hp => h X hx (y,σ) hp hy
    simp [siteOcc, hn]

private lemma EmptyOn.spin_eq_zero (h : EmptyOn S ψ) {y : V d L}
    (hy : y ∈ S) (a : Fin 3) : spinOp a y ψ = 0 := by
  simp only [spinOp, LinearMap.sum_apply, LinearMap.smul_apply, Module.End.mul_apply,
    h.annihilate_eq_zero hy, map_zero, smul_zero, Finset.sum_const_zero]

private lemma kills_singlet : Kills (singletTerm : Family d L) := by
  intro S ψ h
  rw [singletTerm, LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun x _ => ?_
  rw [LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun y hy => ?_
  split
  · simp only [singletOp, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.sum_apply, Module.End.mul_apply, h.single_eq_zero hy,
      h.spin_eq_zero hy, map_zero, smul_zero, Finset.sum_const_zero, sub_zero]
  · rfl

private lemma Kills.sub (hf : Kills F) (hg : Kills G) : Kills (F - G) := by
  intro S ψ h
  rw [Pi.sub_apply, LinearMap.sub_apply, hf S ψ h, hg S ψ h, sub_zero]

private lemma Kills.add (hf : Kills F) (hg : Kills G) : Kills (F + G) := by
  intro S ψ h
  rw [Pi.add_apply, LinearMap.add_apply, hf S ψ h, hg S ψ h, add_zero]

private lemma Kills.scale (hf : Kills F) (c : ℂ) : Kills (c • F) := by
  intro S ψ h
  rw [Pi.smul_apply, LinearMap.smul_apply, hf S ψ h, smul_zero]

private lemma Kills.diagonal (hf : Kills F) : Kills (BeforeCut.diag F) := by
  intro S ψ h
  rw [BeforeCut.diag_apply, pinchDoublons, LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [Module.End.mul_apply, Module.End.mul_apply, hf S _ (h.project k), map_zero]

private lemma Kills.generate (hf : Kills F) (U : ℝ) : Kills (generator U F) := by
  intro S ψ h
  rw [generator, LinearMap.smul_apply, inverseD, LinearMap.sum_apply]
  conv_rhs => rw [← smul_zero (((U⁻¹ : ℝ) : ℂ))]
  congr 1
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [LinearMap.smul_apply, Module.End.mul_apply, Module.End.mul_apply,
    hf S _ (h.project j), map_zero, smul_zero]

private lemma kills_core (U : ℝ) : Kills (ExactHubbard.Pair.core d L U) := by
  have hz : BeforeCut.diag (hops : Family d L) = vZeroTerm :=
    funext pinchDoublons_hops
  rw [ExactHubbard.Pair.core, ← hz]
  exact kills_hops.diagonal.sub (kills_singlet.scale _)

/-- The two products vanish separately on the vacuum of the union. -/
private lemma Kills.comm (hf : Kills F) (hg : Kills G) : Kills (bracket F G) := by
  intro S ψ h
  rw [bracket, LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun T _ => ?_
  rw [LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun R _ => ?_
  split
  · next he =>
      rw [← he.1] at h
      rw [LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply,
        hf T ψ (h.restrict Finset.subset_union_left),
        hg R ψ (h.restrict Finset.subset_union_right), map_zero, map_zero, sub_zero]
  · rfl

private lemma Kills.power (hf : Kills F) (hg : Kills G) (k : ℕ) :
    Kills (adPower F G k) := by
  induction k with
  | zero => exact hg
  | succ k ih => exact hf.comm ih

private lemma Kills.correction (hf : Kills F) (hg : Kills G) (hh : Kills H) (k : ℕ) :
    Kills (corrTerm F G H k) :=
  ((hf.power hg k).scale _).sub ((hf.power hh k).scale _)

private lemma Kills.step (hf : Kills F) (U : ℝ) (k : ℕ) : Kills (stepTerm U F k) :=
  (hf.generate U).correction hf (hf.sub hf.diagonal) k

/-- Evaluation at a vector commutes with a summable operator series.
In the other case the defining totalized sum is zero. -/
private lemma kills_familySum {D : ℕ → Family d L} (hD : ∀ k, Kills (D k)) :
    Kills (familySum D) := by
  intro S ψ h
  let f := fun k => LinearMap.toContinuousLinearMap (D k S)
  change (∑' k, f k) ψ = 0
  by_cases hs : Summable f
  · let ev : (Vec d L →L[ℂ] Vec d L) →L[ℂ] Vec d L :=
      ContinuousLinearMap.apply ℂ (Vec d L) ψ
    change ev (∑' k, f k) = 0
    have hz : (fun k => ev (f k)) = fun _ => 0 := funext fun k => hD k S ψ h
    rw [ev.map_tsum hs, hz, tsum_zero]
  · rw [tsum_eq_zero_of_not_summable hs]
    rfl

private lemma Kills.color (hf : Kills F) (hd : 4 ∣ L) (i : Fin (colorCount d)) :
    Kills (colorPiece hd F i) := by
  intro S ψ h
  unfold colorPiece
  split
  · exact hf S ψ h
  · rfl

private lemma Kills.of_pass (hf : Kills F) {hd : 4 ∣ L} {U : ℝ} {p : GatePair d L}
    (hp : p ∈ pass hd U F) : Kills p.1 ∧ Kills p.2 := by
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hp
  exact ⟨(hf.generate U).color hd i, (hf.sub hf.diagonal).color hd i⟩

private lemma kills_program (U : ℝ) (hd : 4 ∣ L) :
    ∀ p ∈ program d hd U, Kills p.1 ∧ Kills p.2 := by
  intro p hp
  rcases List.mem_append.mp hp with hp | hp
  · have hm : p ∈ pass hd U (halfHops d L) := by simpa [roundOne] using hp
    have hh : Kills (halfHops d L) := kills_hops.scale _
    exact hh.of_pass hm
  · have hc : Kills (firstCorrected d L U) :=
      (kills_hops.step U 0).add (kills_hops.step U 1)
    exact hc.of_pass hp

private lemma Kills.gate (hf : Kills F) {p : GatePair d L}
    (hp : Kills p.1 ∧ Kills p.2) : Kills (applyGate p F) :=
  kills_familySum fun k => hp.1.correction hf hp.2 k

private lemma Kills.run (hf : Kills F) {xs : List (GatePair d L)}
    (hx : ∀ p ∈ xs, Kills p.1 ∧ Kills p.2) : Kills (execute xs F) := by
  induction xs generalizing F with
  | nil => exact hf
  | cons p ps ih =>
    rw [execute]
    exact ih (hf.gate (hx p List.mem_cons_self))
      (fun q hq => hx q (List.mem_cons_of_mem p hq))

private lemma kills_potential (U : ℝ) (hd : 4 ∣ L) :
    let Z := potential d U hd
    Kills (Z.short + Z.tail) := by
  dsimp only
  rw [short_add_tail_eq]
  exact (kills_hops.run (kills_program U hd)).sub (kills_core U)

/-- Every interaction supported outside the occupied region annihilates
the state, including superpositions with arbitrary particle number. -/
theorem exterior_vacuum (U : ℝ) (hd : 4 ∣ L) (S : SetOfSites d L)
    {A : SetOfSites d L} {ψ : Vec d L}
    (hout : ∀ X, ψ X ≠ 0 → ∀ p ∈ X, p.1 ∈ A) (hs : S ⊆ Aᶜ) :
    let Z := potential d U hd
    (Z.short S + Z.tail S) ψ = 0 := by
  apply kills_potential (d := d) U hd S ψ
  intro X hx p hp hps
  exact Finset.mem_compl.mp (hs hps) (hout X hx p hp)

/-- The exact circuit potential annihilates the Fock vacuum support by support. -/
theorem vacuum_potential (U : ℝ) (hd : 4 ∣ L) (S : SetOfSites d L) :
    let Z := potential d U hd
    (Z.short S + Z.tail S) (EuclideanSpace.single ∅ (1 : ℂ)) = 0 := by
  apply kills_potential (d := d) U hd S (EuclideanSpace.single ∅ (1 : ℂ))
  intro X hx p hp
  have hne : X ≠ ∅ := Finset.ne_empty_of_mem hp
  exact False.elim (hx (by simp [hne]))

#print axioms short_add_tail_eq
#print axioms vacuum_potential
#print axioms exterior_vacuum

end OneDrop.Cut
