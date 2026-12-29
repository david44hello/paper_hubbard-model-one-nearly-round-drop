-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardCoexistence.Phys.LocalGauge
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

namespace OneDrop.Shell

open HubbardCoexistence HubbardCoexistence.Phys

/-! The same gauge must work across sectors with different numbers of holes.
We first change the ordering of orbitals, then take the complement on sites. -/

/-- Change the orbital sign rule on the whole Fock basis, keeping the sign
of each individual insertion. -/
theorem exists_reorderingGauge {ι : Type*} [Fintype ι] [DecidableEq ι] (s : SignRule ι) :
    ∃ u : Finset ι → ℝ, (∀ S, u S * u S = 1) ∧
      ∀ a S, a ∉ S → jwSign a S * u (insert a S) = u S * ∏ k ∈ S, s.sgn k a := by
  let t := stdSign ι
  obtain ⟨u, hu, hins⟩ := exists_pairGauge (fun k a => s.sgn k a * t.sgn k a)
    (fun a b h => by rw [s.anti a b h, t.anti a b h, neg_mul_neg])
    (fun a b => by rw [mul_mul_mul_comm, s.sq_one, t.sq_one, one_mul])
  refine ⟨u, hu, fun a S ha => ?_⟩
  have h := hins a S ha
  rw [Finset.prod_mul_distrib] at h
  change u (insert a S) = u S * ((∏ k ∈ S, s.sgn k a) * jwSign a S) at h
  rw [h, ← mul_assoc (u S), mul_comm (jwSign a S), mul_assoc (u S * _),
    jwSign_mul_self, mul_one]

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem emb_fill {η : TJConf V} {x : V} (σ : Fin 2) (hx : η x = none) :
    emb (Function.update η x (some σ)) = insert (x, σ) (emb η) := by
  ext ⟨y, τ⟩
  by_cases h : y = x
  · subst y
    simp [mem_emb, hx, eq_comm]
  · simp [mem_emb, h]

theorem holes_fill (η : TJConf V) (x : V) (σ : Fin 2) :
    holes (Function.update η x (some σ)) = (holes η).erase x := by
  ext y
  by_cases h : y = x <;> simp [mem_holes, h]

/-- At an empty site the other electrons contribute precisely the sites
outside the holes. Together with the remaining holes they give one column. -/
private lemma liftSign_fill {η : TJConf V} {x : V} (σ : Fin 2) (hx : η x = none) :
    (∏ k ∈ emb η, (liftSign (stdSign V)).sgn k (x, σ)) =
      colSign (stdSign V) x * jwSign x ((holes η).erase x) := by
  have hocc : (∏ k ∈ emb η, (liftSign (stdSign V)).sgn k (x, σ)) =
      jwSign x (holes η)ᶜ := by
    unfold jwSign
    refine Finset.prod_bij (fun p _ => p.1) ?_ ?_ ?_ ?_
    · rintro ⟨y, τ⟩ hy
      rw [mem_emb] at hy
      simp [mem_holes, hy]
    · rintro ⟨y, τ⟩ hy ⟨z, ρ⟩ hz hyz
      obtain rfl : y = z := hyz
      rw [mem_emb] at hy hz
      rw [hy] at hz
      simpa using hz
    · intro y hy
      rw [Finset.mem_compl, mem_holes] at hy
      obtain ⟨τ, hτ⟩ := Option.ne_none_iff_exists'.mp hy
      exact ⟨(y, τ), (mem_emb _ _ _).mpr hτ, rfl⟩
    · rintro ⟨y, τ⟩ hy
      have h : y ≠ x := by rintro rfl; simp [mem_emb, hx] at hy
      simp only [liftSign, h, ite_false]
      rfl
  have hd : Disjoint (holes η)ᶜ ((holes η).erase x) :=
    Finset.disjoint_left.mpr fun _ h h' => Finset.mem_compl.mp h (Finset.mem_of_mem_erase h')
  have hu : (holes η)ᶜ ∪ (holes η).erase x = Finset.univ.erase x := by
    ext y
    by_cases h : y = x
    · subst y
      simp [mem_holes, hx]
    · by_cases hy : y ∈ holes η <;> simp [h, hy]
  have hc : colSign (stdSign V) x = jwSign x (holes η)ᶜ * jwSign x ((holes η).erase x) := by
    unfold colSign
    rw [← hu, Finset.prod_union hd]
    rfl
  rw [hocc, hc, mul_assoc, jwSign_mul_self, mul_one]

/-- One sign on all projected configurations intertwines filling a hole
with creating an electron of either spin, for any choice of site signs. -/
theorem exists_vacancySigns (e : V → ℝ) (he : ∀ x, e x * e x = 1) :
    ∃ g : TJConf V → ℝ, (∀ η, g η * g η = 1) ∧
      ∀ η x σ, η x = none →
        jwSign (x, σ) (emb η) * g (Function.update η x (some σ)) =
          g η * e x * jwSign x ((holes η).erase x) := by
  obtain ⟨u, hu, hins⟩ := exists_reorderingGauge (liftSign (stdSign V))
  let w := fun x => colSign (stdSign V) x * e x
  have hw (x : V) : w x * w x = 1 := by
    unfold w
    rw [mul_mul_mul_comm, colSign_mul_self, he, one_mul]
  refine ⟨fun η => u (emb η) * ∏ z ∈ holes η, w z, fun η => ?_, fun η x σ hx => ?_⟩
  · rw [mul_mul_mul_comm, hu, one_mul, prod_mul_self_eq_one _ w hw]
  · have hmem := (mem_holes η x).mpr hx
    have hfresh : (x, σ) ∉ emb η := by simp [mem_emb, hx]
    have hwx : w x * e x = colSign (stdSign V) x := by
      unfold w
      rw [mul_assoc, he, mul_one]
    dsimp only
    rw [emb_fill σ hx, holes_fill, ← mul_assoc, hins _ _ hfresh, liftSign_fill σ hx,
      ← Finset.mul_prod_erase (holes η) w hmem, ← hwx]
    ring

variable {e : V → ℝ} {g : TJConf V → ℝ}
    (hg : ∀ η, g η * g η = 1)
    (hfill : ∀ η x σ, η x = none →
      jwSign (x, σ) (emb η) * g (Function.update η x (some σ)) =
        g η * e x * jwSign x ((holes η).erase x))

include hfill in
/-- The same sign identity at the occupied end of an insertion. -/
theorem vacancySigns_remove {η : TJConf V} {x : V} {σ : Fin 2} (hx : η x = some σ) :
    jwSign (x, σ) ((emb η).erase (x, σ)) * g η =
      g (Function.update η x none) * e x * jwSign x (holes η) := by
  let δ : TJConf V := Function.update η x none
  have hδ : δ x = none := Function.update_self ..
  have hη : Function.update δ x (some σ) = η := by
    unfold δ
    rw [Function.update_idem, ← hx, Function.update_eq_self]
  have hE := emb_fill σ hδ
  have hH := holes_fill δ x σ
  rw [hη] at hE hH
  have h := hfill δ x σ hδ
  rw [hη, ← hH] at h
  rw [hE, Finset.erase_insert (by simp [mem_emb, hδ])]
  exact h

private lemma std_hopAmp {ι : Type*} [Fintype ι] [DecidableEq ι] (a b : ι) (S : Finset ι) :
    hopAmp (stdSign ι) a b S = jwSign a (S.erase b) * jwSign b (S.erase b) := by
  unfold hopAmp
  rw [Finset.prod_mul_distrib]
  rfl

private lemma cancel_sign {a b c : ℝ} (hb : b * b = 1) (h : a * b = c) : a = b * c := by
  rw [← h, mul_left_comm, hb, mul_one]

include hg hfill in
private lemma vacancySigns_spin {η : TJConf V} {x : V} {σ τ : Fin 2}
    (hx : η x = some τ) (hne : τ ≠ σ) :
    hopAmp (stdSign (V × Fin 2)) (x, σ) (x, τ) (emb η) =
      g (Function.update η x (some σ)) * g η := by
  have hf : (x, σ) ∉ emb η := by simpa [mem_emb, hx] using hne
  have h := vacancySigns_remove hfill (η := Function.update η x (some σ))
    (x := x) (σ := σ) (Function.update_self ..)
  rw [Function.update_idem, LocalGauge.holes_update σ (by simp [hx]),
    ← vacancySigns_remove hfill hx, LocalGauge.emb_update σ hx, hopTo_erase hf] at h
  rw [std_hopAmp, cancel_sign (hg _) h, mul_assoc, mul_comm (jwSign _ _) (g η),
    mul_assoc, jwSign_mul_self, mul_one]

/-- Removing the electron from either end of a hop gives the same state.
The two hole signs on the way back see the opposite endpoint in opposite orders. -/
private lemma jwSign_swapAt {η : TJConf V} {x y : V} {σ : Fin 2}
    (hx : η x = none) (hy : η y = some σ) :
    jwSign x (holes (swapAt x y η)) * jwSign y (holes η) = -holeSign (stdSign V) x y η := by
  have hxy : x ≠ y := by rintro rfl; simp [hx] at hy
  have h₁ : jwSign x (holes (swapAt x y η)) =
      (stdSign V).sgn y x * jwSign x ((holes η).erase x) := by
    rw [holes_swapAt_hop hx (by simp [hy])]
    unfold hopTo jwSign
    rw [Finset.prod_insert (by simp [mem_holes, hy])]
    rfl
  have h₂ : jwSign y (holes η) = (stdSign V).sgn x y * jwSign y ((holes η).erase x) :=
    (Finset.mul_prod_erase (holes η) (fun z => orbSign z y) ((mem_holes η x).mpr hx)).symm
  rw [h₁, h₂, mul_mul_mul_comm, (stdSign V).anti x y hxy, neg_mul, (stdSign V).sq_one,
    neg_one_mul]
  unfold holeSign
  rw [Finset.prod_mul_distrib]
  rfl

include hg hfill in
private lemma vacancySigns_hop {η : TJConf V} {x y : V} {σ : Fin 2}
    (hedge : e x * e y = -1) (hx : η x = none) (hy : η y = some σ) :
    hopAmp (stdSign (V × Fin 2)) (x, σ) (y, σ) (emb η) =
      g (swapAt x y η) * g η * holeSign (stdSign V) x y η := by
  have hxy : x ≠ y := by rintro rfl; simp [hx] at hy
  have hf : (x, σ) ∉ emb η := by simp [mem_emb, hx]
  have hc : Function.update (swapAt x y η) x none = Function.update η y none := by
    funext z
    by_cases hz : z = x
    · subst z
      simp [hxy, hx]
    by_cases hz' : z = y
    · subst z
      simp [hz, swapAt_right, hx]
    simp [hz, hz', swapAt_of_ne hz hz']
  have h := vacancySigns_remove hfill ((swapAt_left x y η).trans hy)
  rw [emb_swapAt_hop hx hy, hopTo_erase hf, hc] at h
  apply cancel_sign (by rw [mul_mul_mul_comm, hg, hg, one_mul])
  rw [std_hopAmp, mul_mul_mul_comm, h, vacancySigns_remove hfill hy, mul_mul_mul_comm,
    mul_mul_mul_comm (g _), hg, hedge, one_mul, jwSign_swapAt hx hy, neg_one_mul, neg_neg]

variable (G : SimpleGraph V) (hedge : ∀ x y, G.Adj x y → e x * e y = -1)

include hg hfill hedge in
/-- Every gauge with the insertion identity is local on any graph whose
edges reverse the site sign. Exchange is a pair of spin changes with the
extra minus sign from interchanging the annihilated orbitals. -/
theorem isLocalGauge_of_vacancySigns : IsLocalGauge G g := by
  refine ⟨⟨hg, fun x y η σ ha hx hy => vacancySigns_hop hg hfill (hedge x y ha) hx hy,
    ?_⟩, fun _ _ _ _ hx hn => vacancySigns_spin hg hfill hx hn⟩
  intro x y η σ τ ha hx hy hn
  have hxy := G.ne_of_adj ha
  have hb : (x, τ) ∈ emb η := (mem_emb _ _ _).mpr hx
  have hd : (y, σ) ∈ emb η := (mem_emb _ _ _).mpr hy
  have ha' : (y, τ) ∉ emb η := by simpa [mem_emb, hy] using hn.symm
  have hc : (x, σ) ∉ emb η := by simpa [mem_emb, hx] using hn
  have hne (s t : Fin 2) : (y, s) ≠ (x, t) := fun h => hxy (Prod.ext_iff.mp h).1.symm
  have hx' : Function.update η y (some τ) x = some τ := by rwa [Function.update_of_ne hxy]
  have hsw : Function.update (Function.update η y (some τ)) x (some σ) = swapAt x y η := by
    funext z
    by_cases hz : z = x
    · subst z
      rw [Function.update_self, swapAt_left, hy]
    by_cases hz' : z = y
    · subst z
      rw [Function.update_of_ne hz, Function.update_self, swapAt_right, hx]
    rw [Function.update_of_ne hz, Function.update_of_ne hz', swapAt_of_ne hz hz']
  rw [hopAmp_exchange _ hb hd ha' hc (hne τ σ) (hne σ τ).symm,
    ← LocalGauge.emb_update τ hy, vacancySigns_spin hg hfill hx' hn,
    vacancySigns_spin hg hfill hy hn.symm, hsw, mul_assoc,
    ← mul_assoc (g (Function.update η y (some τ))), hg, one_mul]

include hg hfill hedge in
theorem isVacancyGauge_of_vacancySigns : IsVacancyGauge G g :=
  (isLocalGauge_of_vacancySigns hg hfill G hedge).toIsVacancyGauge

#print axioms exists_reorderingGauge
#print axioms exists_vacancySigns
#print axioms vacancySigns_remove
#print axioms isLocalGauge_of_vacancySigns
#print axioms isVacancyGauge_of_vacancySigns

end OneDrop.Shell
