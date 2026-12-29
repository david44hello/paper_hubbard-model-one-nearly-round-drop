-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.Torus
public import FromZero.Aggregate
import FromZero.TagMass
import FromZero.Completion

@[expose] public section
noncomputable section

namespace OneDrop.Torus

open HubbardCoexistence HubbardFerro FixedU
open ExactHubbard (Layout)
open RoundDrop (surfaceScale)
open FromZero FromZero.Labels
open scoped Classical

set_option autoImplicit false

variable {d : Dim} {L : ℕ} [NeZero L]

/- The fixed-layout part of FromZero.TreeMass, using only tag weights and
completion. Each complete record of nonzero weight determines one leaf. -/
open FromZero.Record in
private lemma leaf_mass (G : Layout d L) (U b c₅ : ℝ) : MassAt G U b c₅ := by
  intro X
  have hfix (s : G.Record) (hs : s ∈ leaves G) :=
    (total_fixed G U b c₅ X (leaf_good G hs).1).symm
  rw [Finset.sum_congr rfl hfix, Finset.sum_comm]
  refine Eq.trans ?_ (total_one G U b c₅ X)
  refine Finset.sum_congr rfl fun t _ => ?_
  have hw (s : G.Record) :
      totalWeight G (fixTag G U b c₅ X s) t =
        if agrees G t s then totalWeight G (chance G U b c₅ X) t else 0 := by
    split
    · rename_i ha
      refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun x _ => ?_
      exact ite_eq_right (fun h => h.2 (ha i x h.1))
    · rename_i ha
      unfold agrees at ha
      push Not at ha
      obtain ⟨i, x, hn, he⟩ := ha
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      refine Finset.prod_eq_zero (Finset.mem_univ x) ?_
      exact ite_eq_left ⟨hn, he⟩
  simp_rw [hw]
  by_cases ht : totalWeight G (chance G U b c₅ X) t = 0
  · simp [ht]
  have hcomplete : complete G t := by
    intro i x hx
    by_contra hp
    apply ht
    unfold totalWeight
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    refine Finset.prod_eq_zero (Finset.mem_univ x) ?_
    simp [chance, hx, hp]
  obtain ⟨s, hs, ha⟩ := leaf_exists hcomplete
  rw [Finset.sum_eq_single_of_mem s hs, ite_eq_left ha]
  intro s' hs' hn
  exact ite_eq_right (fun ha' => hn (leaf_unique hs' hs ha' ha))

variable {G : Layout d L} {Z : Potential d L} {h : ℕ}
  {U ε b c₄ c₅ cStar c₆ C Cb C₁ a e c : ℝ}

/-- On a normalized leaf, one copy of the penalty pays for localization
and the other dominates the lower bound on the unscaled payment. -/
private lemma two_payments (hu : 1 ≤ U) (hr : 1 ≤ polaronR d U)
    (hs : 1 ≤ G.scale U 0) (ht : 0 < c₄)
    (hc : 2 * c₄ ≤ unitPrice d b cStar) (hj : 2 * c₄ ≤ c₆)
    {s : G.Record} {p : ℝ}
    (hpay : ∀ X : Occupation d L, X.card = torusSites d L - h →
      amp G U b c₅ s X ≠ 0 → p ≤ P G U s X + Jcost G U b c₅ s X)
    {ψ : Vec d L} (hψ : ψ ∈ sectorH d L h) (hn : ‖ψ‖ = 1)
    (hsup : Supported G U b c₅ s ψ) :
    c₄ * p + c₄ * avg (d := d) ψ (penalty G U b c₅ s) ≤
      ExactHubbard.interface d b (G.scale U 0) cStar * avg (d := d) ψ (P G U s) +
        c₆ * polaronR d U ^ 2 * U * avg (d := d) ψ (Jcost G U b c₅ s) := by
  have hu' := zero_lt_one.trans_le hu
  have hP (X : Occupation d L) : 0 ≤ P G U s X := pay_nonnegative G hu' s X _
  have hJ := J_nonnegative G hu' b c₅ s
  have hw : p * ‖ψ‖ ^ 2 ≤ avg (d := d) ψ (penalty G U b c₅ s) := by
    rw [PiLp.norm_sq_eq_of_L2, Finset.mul_sum, avg]
    refine Finset.sum_le_sum fun X _ => ?_
    by_cases hx : ψ X = 0
    · simp [hx]
    have hX : X.card = torusSites d L - h :=
      Classical.byContradiction fun hbad => hx (hψ X hbad)
    have ha : amp G U b c₅ s X ≠ 0 := fun hz => hx (hsup X hz)
    rw [mul_comm p]
    refine mul_le_mul_of_nonneg_left ((hpay X hX ha).trans ?_) (sq_nonneg _)
    exact add_le_add (le_mul_of_one_le_left (hP X) (one_le_pow₀ hs))
      (le_mul_of_one_le_left (hJ X) (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hr) hu))
  rw [hn, one_pow, mul_one] at hw
  have hpaid := mul_le_mul_of_nonneg_left hw ht.le
  have h₁ := mul_le_mul_of_nonneg_right hc (mul_nonneg
    (pow_nonneg (zero_le_one.trans hs) (d.toNat - 1)) (avg_nonnegative ψ hP))
  have h₂ := mul_le_mul_of_nonneg_right hj (mul_nonneg
    (mul_nonneg (sq_nonneg (polaronR d U)) hu'.le) (avg_nonnegative ψ hJ))
  rw [avg_penalty] at hpaid ⊢
  unfold ExactHubbard.interface
  unfold unitPrice at h₁
  linarith only [hpaid, h₁, h₂]

/-- Restore the squared norm after testing the normalized state.
The zero vector needs no normalization. -/
private lemma homogeneous_gain {s : G.Record} {z : ℝ} {ψ : Vec d L}
    (hψ : ψ ∈ sectorH d L h) (hsup : Supported G U b c₅ s ψ)
    (hgain : ∀ v ∈ sectorH d L h, ‖v‖ = 1 → Supported G U b c₅ s v →
      z ≤ grandCost Z U h v - c₄ * avg (d := d) v (penalty G U b c₅ s)) :
    z * ‖ψ‖ ^ 2 ≤ grandCost Z U h ψ - c₄ * avg (d := d) ψ (penalty G U b c₅ s) := by
  by_cases hz : ψ = 0
  · subst ψ
    simp [grandCost, avg, expect]
  have hp := norm_pos_iff.mpr hz
  let r := ‖ψ‖⁻¹
  have hn : ‖(r : ℂ) • ψ‖ = 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hp), inv_mul_cancel₀ hp.ne']
  have hs : Supported G U b c₅ s ((r : ℂ) • ψ) := by
    intro X hx
    change (r : ℂ) * ψ X = 0
    rw [hsup X hx, mul_zero]
  have hv := hgain _ ((sectorH d L h).smul_mem _ hψ) hn hs
  rw [cost_smul, avg_smul, mul_left_comm c₄ (r ^ 2), ← mul_sub] at hv
  apply le_of_mul_le_mul_left _ (pow_pos (inv_pos.mpr hp) 2)
  rw [mul_left_comm _ z, ← mul_pow, inv_mul_cancel₀ hp.ne', one_pow, mul_one]
  exact hv

/-- Proposition 3.3, Step 3, before absorbing the two finite-size errors.
The surface estimate is needed only where the leaf amplitude is nonzero
in the specified charge sector. -/
theorem sum_gains (hch : ChainBound G Z U ε b c₄ c₅ a)
    (hl : LeafEstimate G Z U b c₅ cStar c₆ C Cb C₁ a)
    (he : Admissible d U L C₁ e)
    (ht : 0 < c₄) (hc : 2 * c₄ ≤ unitPrice d b cStar) (hj : 2 * c₄ ≤ c₆)
    (hs : 1 ≤ G.scale U 0) (hr : 1 ≤ polaronR d U) (hu : 1 ≤ U)
    (hh : h ≤ torusSites d L)
    (hpay : ∀ s ∈ leaves G, ∀ X : Occupation d L, X.card = torusSites d L - h →
      amp G U b c₅ s X ≠ 0 →
        c * surfaceScale d h ≤ P G U s X + Jcost G U b c₅ s X)
    {f : Vec d L} (hf : f ∈ sectorH d L h) (hn : ‖f‖ = 1) :
    e + (c₄ * c) * surfaceScale d h - Cb * (h : ℝ) / ell d U L -
      (C + 1) * a * (h : ℝ) ≤ grandCost Z U h f := by
  let z := e + (c₄ * c) * surfaceScale d h - Cb * (h : ℝ) / ell d U L - C * a * h
  have hbranch (s : G.Record) (hmem : s ∈ leaves G) :
      let ψ := branch G U b c₅ s f
      z * ‖ψ‖ ^ 2 ≤ grandCost Z U h ψ - c₄ * avg (d := d) ψ (penalty G U b c₅ s) := by
    refine homogeneous_gain (branch_sector hf s) (branch_supported s f) ?_
    intro v hv h1 hsup
    have hprice := two_payments hu hr hs ht hc hj (hpay s hmem) hv h1 hsup
    have hleaf := hl e he s hmem h hh v hv h1 hsup
    unfold z
    linarith only [hprice, hleaf]
  have hsum := Finset.sum_le_sum hbranch
  rw [← Finset.mul_sum, sum_norms (leaf_mass G U b c₅), hn, one_pow, mul_one] at hsum
  calc
    _ = z - a * h := by unfold z; ring
    _ ≤ _ := (sub_le_sub hsum le_rfl).trans (hch.1 h hh f hf hn)

end OneDrop.Torus

#print axioms OneDrop.Torus.sum_gains
