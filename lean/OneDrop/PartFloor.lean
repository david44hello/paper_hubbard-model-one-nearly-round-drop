-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.RawPart
import HubbardCoexistence.Phys.PinnedHubbard.Observables
import Mathlib

@[expose] public section
noncomputable section

namespace OneDrop.Cut

open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro FixedU
open HubbardCoexistence.Phys.Tensor
open scoped InnerProductSpace

section Slices

variable {Y : Type} [Fintype Y] [DecidableEq Y]

omit [Fintype Y] in
/-- The signed charge of a joined configuration counts only the electrons
in the first factor. The subtraction is in the reals even above half filling. -/
private lemma deficit_join (A : Finset Y) (S : Conf ↥A) (T : Conf {x // x ∉ A}) :
    (∑ x ∈ A, (1 - Pin.occ x (joinS (orb (Equiv.sumCompl (· ∈ A))) S T))) =
      (A.card : ℝ) - S.card := by
  let e := Equiv.sumCompl (· ∈ A)
  have hc : ∑ u : ↥A × Fin 2, (if u ∈ S then (1 : ℝ) else 0) = S.card := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    simp
  rw [Fintype.sum_prod_type] at hc
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
    ← Finset.sum_coe_sort A]
  congr 1
  refine Eq.trans ?_ hc
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun σ _ => ?_
  exact if_congr (inl_mem_joinS (orb e) (S := S) (T := T) (a := (x, σ))) rfl rfl

/-- A slice need not have unit norm. On a zero slice no feasibility
assumption about the proposed electron count is needed. -/
private lemma slice_floor (H : SimpleGraph Y) [DecidableRel H.Adj] (U c a : ℝ)
    (ha : ∀ m ≤ 2 * Fintype.card Y, a ≤ eHub H U m + c * ((Fintype.card Y : ℝ) - m))
    (m : ℕ) (χ : Conf Y → ℂ) (hs : SuppOn (fun S : Conf Y => S.card = m) χ) :
    a * nsq χ ≤ qf (hubMat (stdSign _) H U) χ +
      c * ∑ S, ((Fintype.card Y : ℝ) - S.card) * ‖χ S‖ ^ 2 := by
  rw [← sub_le_iff_le_add]
  refine le_trans (b := eHub H U m * nsq χ) ?_ (bot_mul_nsq_le _ _ hs)
  rw [nsq, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun S _ => ?_
  by_cases h : S.card = m
  · have hb : S.card ≤ 2 * Fintype.card Y :=
      (Finset.card_le_univ S).trans_eq (by rw [Fintype.card_prod, Fintype.card_fin, Nat.mul_comm])
    rw [← h, ← mul_assoc, ← sub_mul]
    exact mul_le_mul_of_nonneg_right (sub_le_iff_le_add.mpr (ha S.card hb)) (sq_nonneg _)
  · simp [hs S h]

/-- Fixing the exterior configuration determines the interior particle
number. Sum the variational bounds with the actual slice weights. -/
private lemma glued_floor (G : SimpleGraph Y) [DecidableRel G.Adj] (A : Finset Y)
    (U c a : ℝ) (ha : ∀ m ≤ 2 * A.card, a ≤ partH G U A m + c * ((A.card : ℝ) - m))
    (n : ℕ) (φ : Conf Y → ℂ) (hs : SuppOn (fun R : Conf Y => R.card = n) φ) :
    a * nsq φ ≤
      Pin.inF (glue (orb (Equiv.sumCompl (· ∈ A))) (stdSign _) (stdSign _)) G (· ∈ A) U φ +
      c * ∑ R, (∑ x ∈ A, (1 - Pin.occ x R)) * ‖φ R‖ ^ 2 := by
  let e := Equiv.sumCompl (· ∈ A)
  let H := subGraph G (· ∈ A)
  let s := glue (orb e) (stdSign _) (stdSign _)
  have hp : Pin.InW e = (· ∈ A) := by
    funext z
    obtain ⟨w | x, rfl⟩ := e.surjective z
    · exact propext (iff_of_true (Pin.inW_inl e w) w.2)
    · exact propext (iff_of_false (Pin.not_inW_inr e x) x.2)
  have he : Pin.inF s G (· ∈ A) U φ = Pin.inF s G (Pin.InW e) U φ := by
    congr 1
    exact hp.symm
  have hl : ∀ m ≤ 2 * Fintype.card ↥A,
      a ≤ eHub H U m + c * ((Fintype.card ↥A : ℝ) - m) := by
    rw [Fintype.card_coe]
    exact ha
  rw [he, Pin.inF_eq e (G := G) (G₁ := H) (fun _ _ => Iff.rfl),
    Pin.nsq_conf e, Pin.sum_conf e (fun R => (∑ x ∈ A, (1 - Pin.occ x R)) * ‖φ R‖ ^ 2),
    Finset.sum_comm (s := (Finset.univ : Finset (Conf ↥A))),
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun T _ => ?_
  have hχ : SuppOn (fun S : Conf ↥A => S.card = n - T.card)
      (fun S => φ (joinS (orb e) S T)) := by
    intro S hS
    refine hs _ fun h => hS ?_
    have hc : S.card + T.card = n := (card_joinS (orb e) S T).symm.trans h
    omega
  simpa only [Fintype.card_coe, e, deficit_join] using
    slice_floor H U c a hl (n - T.card) (fun S => φ (joinS (orb e) S T)) hχ

end Slices

section Expectations

/-- Use the zero-interaction Hubbard matrix to change the hopping signs
while keeping the given state, up to the diagonal sign gauge. -/
private lemma gauge_hopping {Y : Type} [Fintype Y] [DecidableEq Y]
    (K : SimpleGraph Y) [DecidableRel K.Adj] (ψ : Fock (Y × Fin 2))
    {s : SignRule (Y × Fin 2)} {g : Conf Y → ℝ} (hg : ∀ R, g R * g R = 1)
    (hhop : ∀ a b R, b ∈ R → a ∉ R →
      hopAmp (stdSign _) a b R = g (hopTo a b R) * g R * hopAmp s a b R) :
    expect (hoppingOp K) ψ =
      -Pin.hopE s (fun b => K.Adj b.1.1 b.1.2) (fun R => g R • ψ R) := by
  have h0 : hoppingOp K = hubbardOp K 0 := by simp [hubbardOp]
  rw [h0, Pin.expect_eq]
  refine Eq.trans (b := qf (hubMat s K 0) (fun R => g R • ψ R)) ?_ ?_
  · unfold qf
    refine Finset.sum_congr rfl fun R' _ => ?_
    rw [hubbardOp_apply, inner_sum]
    refine Finset.sum_congr rfl fun R _ => ?_
    rw [hubMat_gauge hg hhop, ← Complex.real_smul, real_inner_smul_right,
      real_inner_smul_left, real_inner_smul_right]
    ring
  · simp [Pin.qf_hubMat]

variable {d : Dim} {L : ℕ} [NeZero L]

/-- The graph retaining only edges internal to A still acts on the full
Fock space. Its hopping expectation is exactly the first term of barePart. -/
private lemma internal_hopping (G : SimpleGraph (V d L)) [DecidableRel G.Adj]
    (A : SetOfSites d L) (ψ : Vec d L)
    {s : SignRule (V d L × Fin 2)} {g : Conf (V d L) → ℝ} (hg : ∀ R, g R * g R = 1)
    (hhop : ∀ a b R, b ∈ R → a ∉ R →
      hopAmp (stdSign _) a b R = g (hopTo a b R) * g R * hopAmp s a b R) :
    -(∑ x ∈ A, ∑ y ∈ A, if G.Adj x y then ∑ σ : Fin 2,
      expect (create (x,σ) * annihilate (y,σ)) ψ else 0) =
      -Pin.hopE s (Pin.EIn G (· ∈ A)) (fun R => g R • ψ R) := by
  let K : SimpleGraph (V d L) :=
    { Adj := fun x y => G.Adj x y ∧ x ∈ A ∧ y ∈ A
      symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
      loopless := ⟨fun x h => G.loopless.irrefl x h.1⟩ }
  let _ : DecidableRel K.Adj := fun x y => by dsimp [K]; infer_instance
  refine Eq.trans ?_ (gauge_hopping K ψ hg hhop)
  rw [Clearing.expect_hopping (d := d)]
  have restrict (f : V d L → ℝ) :
      (∑ x ∈ A, f x) = ∑ x, if x ∈ A then f x else 0 := by
    rw [← Finset.sum_filter]
    simp
  congr 1
  rw [restrict]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : x ∈ A
  · rw [ite_eq_left hx, restrict]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hy : y ∈ A <;> simp [K, hx, hy]
  · simp [K, hx]

/-- At each site the defect indicator equals twice the doublon indicator
plus the signed deficit. -/
private lemma defects_local (A : SetOfSites d L) (R : Occupation d L) :
    (Pin.dp (· ∈ A) R : ℝ) =
      2 * ((A ∩ FixedU.doublons (d := d) R).card : ℝ) + ∑ x ∈ A, (1 - Pin.occ x R) := by
  have hf : (Finset.univ.filter fun x => x ∈ A ∧ IsDefect R x) = A.filter (IsDefect R) := by
    ext x
    simp
  have hd : A ∩ FixedU.doublons (d := d) R =
      A.filter fun x => (x, (0 : Fin 2)) ∈ R ∧ (x, (1 : Fin 2)) ∈ R := by
    ext x
    simp [FixedU.doublons]
  rw [Pin.dp, hf, hd, ← Finset.sum_boole, ← Finset.sum_boole,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h₀ : (x, (0 : Fin 2)) ∈ R <;> by_cases h₁ : (x, (1 : Fin 2)) ∈ R <;>
    norm_num [IsDefect, Pin.occ_eq, h₀, h₁]

/-- Center the on-site interaction only in A, leaving the residual
chemical potential on its signed charge. -/
private lemma diagonal_terms (A : SetOfSites d L) (U μ : ℝ) (ψ : Vec d L) :
    U * expect (localDoublons (d := d) A) ψ +
      μ * expect (ExactHubbard.chargeOp (d := d) A) ψ =
    (∑ R, U / 2 * Pin.dp (· ∈ A) R * ‖ψ R‖ ^ 2) +
      (μ - U / 2) * ∑ R, (∑ x ∈ A, (1 - Pin.occ x R)) * ‖ψ R‖ ^ 2 := by
  have hq : ExactHubbard.chargeOp (d := d) A = deficitOp A := by
    rw [ExactHubbard.chargeOp, localVacancies_eq, add_sub_cancel_right, deficitOp,
      Finset.sum_sub_distrib, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ]
    rfl
  have hd : expect (localDoublons (d := d) A) ψ =
      ∑ R, ((A ∩ FixedU.doublons (d := d) R).card : ℝ) * ‖ψ R‖ ^ 2 := by
    apply Pin.expect_diag
    intro R
    rw [localDoublons_apply (d := d), Complex.ofReal_natCast]
  rw [hd, hq, Pin.expect_deficit, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun R _ => ?_
  rw [defects_local (d := d)]
  ring

end Expectations

/-- A common lower bound for the tilted sector minima on A bounds the
actual local expectation of every normalized fixed-number state. -/
theorem local_lower (d : Dim) : LocalLower d := by
  intro L _ U μ A a ha n ψ hψ h1
  let s := glue (orb (Equiv.sumCompl (· ∈ A))) (stdSign _) (stdSign _)
  obtain ⟨g, hg, hhop⟩ := hopAmp_gauge s (stdSign _)
  let φ : Conf (V d L) → ℂ := fun R => g R • ψ R
  have hs : SuppOn (fun R : Conf (V d L) => R.card = n) φ := by
    intro R hR
    exact (congrArg (g R • ·) (hψ R hR)).trans (smul_zero _)
  have hn (R : Conf (V d L)) : ‖φ R‖ = ‖ψ R‖ := Pin.norm_gauge (hg R) _
  have hnorm : nsq φ = 1 := by
    calc
      nsq φ = nsq (fun R => ψ R) := by simp only [nsq, hn]
      _ = 1 := by rw [Pin.nsq_fock, h1, one_pow]
  have h := glued_floor (torusGraph d.toNat L) A U (μ - U / 2) a ha n φ hs
  rw [hnorm, mul_one, Pin.inF] at h
  simp only [hn] at h
  rw [barePart, internal_hopping (d := d) _ A ψ hg hhop, add_assoc,
    diagonal_terms (d := d), ← add_assoc, neg_add_eq_sub]
  exact h

end OneDrop.Cut

#print axioms OneDrop.Cut.local_lower
