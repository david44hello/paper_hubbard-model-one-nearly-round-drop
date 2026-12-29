-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.CutMetrics
public import FromZero.RealHoles

@[expose] public section
noncomputable section
namespace OneDrop.Cut

open Filter Topology HubbardCoexistence HubbardFerro FixedU
open FromZero FromZero.Match
open ExactHubbard (Ensemble)
open scoped Classical

variable {d : Dim} {L : ℕ} [NeZero L] {U C ε : ℝ}

variable {Z : Potential d L} {f : Ensemble d L} {K μ κ t : ℝ}

lemma empty_marks {X : OneDrop.Config d L} (hX : X.card = torusSites d L)
    {π : FromZero.Match.Pairs (V d L)} (hπ : Valid (defects (d := d) X) π) :
    marks (defects (d := d) X) π = ∅ := by
  have h := charge_count (d := d) X
  have hm := marks_card hπ
  exact Finset.card_eq_zero.mp (by omega)

lemma count_zero {X : OneDrop.Config d L} (hX : X.card = torusSites d L)
    (W : Weights (V d L)) (u : V d L → ℝ) :
    count W (defects (d := d) X) u = 0 := by
  rw [count_eq_mean]
  unfold mean
  apply div_eq_zero_iff.mpr
  left
  refine Finset.sum_eq_zero fun π hπ => ?_
  dsimp only
  rw [empty_marks hX (Finset.mem_filter.mp hπ).2, Finset.sum_empty, mul_zero]

def mass (s : Seeds (V d L)) (X : OneDrop.Config d L) :=
  mean (bare (d := d)) (defects (d := d) X) false (fun π => ∑ p ∈ π, s.pair p.1 p.2)

lemma charge_zero_tilt (μ : ℝ) {ψ : Vec d L} (hψ : ψ ∈ sectorH d L 0) :
    expect (tilted Z U μ) ψ = expect (Z.ham U) ψ := by
  have h := chargeOp_univ_sectorH (Nat.zero_le _) hψ
  simp only [tilted,expect,LinearMap.add_apply,LinearMap.smul_apply,h,Nat.cast_zero,
    zero_smul,smul_zero,add_zero]

/-- The single-mark loss vanishes exactly in the neutral sector.
The tilted energy on the right is evaluated without normalizing the
component, so this estimate can be summed over an ensemble. -/
theorem clean_component {s : Seeds (V d L)} {ψ : Vec d L}
    (hu : 0 < U) (hs : s.bounded) (hψ : ψ ∈ sectorH d L 0)
    (hc : cleaning Z U μ ε κ K s ψ) :
    U/2 * avg (d := d) ψ (mass s) - K * ε * exchangeJ U * (∑ x, s.base x) * ‖ψ‖^2 ≤
      expect (Z.ham U) ψ - groundEnergy (tilted Z U μ) ⊤ * ‖ψ‖^2 := by
  let W := law (d := d) s
  have hcount (u : V d L → ℝ) :
      (∑ X, ‖ψ X‖^2 * count W (defects (d := d) X) u) = 0 := by
    refine Finset.sum_eq_zero fun X _ => ?_
    by_cases hx : ψ X = 0
    · simp [hx]
    have hX : X.card = torusSites d L := by
      by_contra h
      exact hx (hψ X (by simpa using h))
    rw [count_zero hX,mul_zero]
  have hb : avg (d := d) ψ (mass s) ≤
      ∑ X, ‖ψ X‖^2 * stopped W (defects (d := d) X) := by
    refine Finset.sum_le_sum fun X _ => ?_
    by_cases hx : ψ X = 0
    · simp [hx]
    have hX : X.card = torusSites d L - 0 := by
      by_contra h
      exact hx (hψ X h)
    have ha := (charge_allowed (d := d) (Nat.zero_le _) hX).1
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    unfold mass
    rw [← mean_law_false_eq_bare s]
    exact torus_pair_seed_gain hs ha
  dsimp only [cleaning] at hc
  rw [hcount, mul_zero, sub_zero, charge_zero_tilt μ hψ] at hc
  exact (sub_le_sub (mul_le_mul_of_nonneg_left hb (half_pos hu).le) le_rfl).trans hc

theorem clean_ensemble {s : Seeds (V d L)} (hu : 0 < U) (hs : s.bounded)
    (hf : ∀ i, f.v i ∈ sectorH d L 0)
    (hc : ∀ i, cleaning Z U μ ε κ K s (f.v i)) :
    U/2 * (∑ i, avg (d := d) (f.v i) (mass s)) - K * ε * exchangeJ U * (∑ x, s.base x) ≤
      f.avg (Z.ham U) - groundEnergy (tilted Z U μ) ⊤ := by
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    clean_component hu hs (hf i) (hc i)
  simpa only [Finset.sum_sub_distrib,← Finset.mul_sum,f.unit,mul_one,Ensemble.avg] using h

lemma torusEnergy_zero (hf : ∀ i, f.v i ∈ sectorH d L 0) :
    torusEnergy Z U f =
      polaronR d U ^ 2 * (f.avg (Z.ham U) - rawE d U 0 * torusSites d L) := by
  simp only [torusEnergy,Ensemble.avg,charge_zero_tilt _ (hf _)]

end OneDrop.Cut

#print axioms OneDrop.Cut.clean_ensemble
#print axioms OneDrop.Cut.torusEnergy_zero
