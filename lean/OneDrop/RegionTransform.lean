-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.RawPart
public import OneDrop.GridPerimeter
public import FromZero.RegionalJoin
public import ExactHubbard.Matched
public import ExactHubbard.SiteHops
public import HubbardCoexistence.Phys.PinnedLocal.Expect
import Mathlib

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OneDrop.Cut
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro FixedU FixedU.BeforeCut
open WeakExchange (rim boundary shifts)
open ExactHubbard (chargeOp bondEnergy)
open ExactHubbard.Join (defect)
open FromZero (Potential)
open FromZero.Patch (bondAt faceFactor)
open scoped Classical InnerProductSpace

variable {d : Dim} {L : ℕ} [NeZero L] {A : SetOfSites d L} {ψ : Vec d L}
    {x y : V d L} {Z : Potential d L} {U C₀ ε : ℝ} {r : ℕ}

/-! ### Vacuum extension and the nearest-neighbour terms -/

private lemma vacuum_site
    (hv : ∀ X, ψ X ≠ 0 → ∀ p ∈ X, p.1 ∈ A) (hx : x ∉ A) :
    defect (d := d) x ψ = ψ ∧ doubleOp x ψ = 0 ∧
    singleOp x ψ = 0 ∧ ∀ a : Fin 3, spinOp a x ψ = 0 := by
  have hzero (X : Occupation d L) (σ : Fin 2) (hp : (x,σ) ∈ X) : ψ X = 0 :=
    by_contra fun hn => hx (hv X hn (x,σ) hp)
  have ha (σ : Fin 2) : annihilate (x,σ) ψ = 0 := by
    ext X
    change (if (x,σ) ∈ X then 0 else (jwSign (x,σ) X : ℂ) * ψ (insert (x,σ) X)) = 0
    rw [hzero _ σ (Finset.mem_insert_self _ _), mul_zero, ite_self]
  have hn : siteNumber x ψ = 0 := by
    simp only [siteNumber, LinearMap.sum_apply, Module.End.mul_apply, ha, map_zero,
      Finset.sum_const_zero]
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext X
    rw [ExactHubbard.Join.defect_apply, ExactHubbard.occupancy_pair]
    by_cases h₀ : (x,0) ∈ X
    · simp [hzero X 0 h₀]
    by_cases h₁ : (x,1) ∈ X
    · simp [hzero X 1 h₁]
    simp [h₀,h₁]
  · ext X
    rw [double_apply (d := d), PiLp.zero_apply]
    split
    · rename_i h
      exact hzero X 0 h.1
    · rfl
  · rw [singleOp, Module.End.mul_apply, LinearMap.sub_apply, hn, sub_zero,
      show (2 : Op d L) = 1 + 1 by norm_num, LinearMap.add_apply, Module.End.one_apply,
      map_add, hn, add_zero]
  · intro a
    simp only [spinOp, LinearMap.sum_apply, LinearMap.smul_apply, Module.End.mul_apply,
      ha, map_zero, smul_zero, Finset.sum_const_zero]

/-- Moving the left spin to the bra makes either vacuum endpoint sufficient. -/
private lemma exterior_singlet
    (hv : ∀ X, ψ X ≠ 0 → ∀ p ∈ X, p.1 ∈ A) (h : x ∉ A ∨ y ∉ A) :
    expect (singletOp x y) ψ = 0 := by
  simp only [expect, singletOp, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.sum_apply, Module.End.mul_apply, inner_sub_right, inner_smul_right, inner_sum,
    ← ExactHubbard.Pair.single_symm (d := d) x ψ,
    ← ExactHubbard.Pair.spin_symm (d := d) _ x ψ]
  rcases h with hx | hy
  · obtain ⟨_, _, hs, ht⟩ := vacuum_site hv hx
    simp [hs, ht]
  · obtain ⟨_, _, hs, ht⟩ := vacuum_site hv hy
    simp [hs, ht]

private lemma exterior_bond (U : ℝ)
    (hv : ∀ X, ψ X ≠ 0 → ∀ p ∈ X, p.1 ∈ A) (h : x ∉ A ∨ y ∉ A) :
    expect (bondAt d U x y) ψ = 0 := by
  unfold bondAt
  split
  · rename_i hadj
    have hh : expect (bondHopD (d := d) x y) ψ = 0 := by
      rcases h with hx | hy
      · exact ExactHubbard.Join.no_cross (d := d) hadj.ne (Or.inl rfl)
          (Or.inr (vacuum_site hv hx).1)
      · exact ExactHubbard.Join.no_cross (d := d) hadj.ne (Or.inr rfl)
          (Or.inr (vacuum_site hv hy).1)
    rw [Pinned.expect_sub, Pinned.expect_smul, hh, exterior_singlet hv h, mul_zero, sub_zero]
  · simp [expect]

private lemma restrict_bonds (U : ℝ)
    (hv : ∀ X, ψ X ≠ 0 → ∀ p ∈ X, p.1 ∈ A) :
    expect (∑ x ∈ A, ∑ y ∈ A, bondAt d U x y) ψ =
      expect (∑ x : V d L, ∑ y : V d L, bondAt d U x y) ψ := by
  simp only [Pinned.expect_sum]
  calc
    _ = ∑ x ∈ A, ∑ y : V d L, expect (bondAt d U x y) ψ := by
      refine Finset.sum_congr rfl fun x _ => Finset.sum_subset (Finset.subset_univ _) ?_
      exact fun y _ hy => exterior_bond U hv (Or.inr hy)
    _ = _ := Finset.sum_subset (Finset.subset_univ _) fun x _ hx =>
      Finset.sum_eq_zero fun y _ => exterior_bond U hv (Or.inl hx)

private lemma restrict_doublons
    (hv : ∀ X, ψ X ≠ 0 → ∀ p ∈ X, p.1 ∈ A) :
    expect (localDoublons (d := d) A) ψ = expect (D d L) ψ := by
  rw [localDoublons, D, Pinned.expect_sum, Pinned.expect_sum]
  refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_
  simp [expect, (vacuum_site hv hx).2.1]

/-- A missing neighbour can occur only at a rim site, where the hole weight is zero. -/
private lemma vacancy_endpoint (hl : 3 ≤ L)
    (hrim : ∀ x ∈ rim d A, defect (d := d) x ψ = 0) :
    (∑ x ∈ A, ∑ y ∈ A,
      if (torusGraph d.toNat L).Adj x y then expect (emptyOp x) ψ else 0) =
      2 * d.toReal * expect (localVacancies (d := d) A) ψ := by
  rw [localVacancies, Pinned.expect_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [Finset.sum_subset (Finset.subset_univ A) ?_, ← Finset.sum_filter,
    Finset.sum_const, torus_degree _ _ hl, nsmul_eq_mul]
  · rw [Nat.cast_mul, Nat.cast_ofNat, show (d.toNat : ℝ) = d.toReal by
      cases d <;> norm_num [Dim.toReal, Dim.toNat]]
  intro y _ hy
  split
  · rename_i hxy
    have hx' : x ∈ rim d A := Finset.mem_image.mpr ⟨(x,y),
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, Finset.mem_compl.mpr hy⟩, hxy⟩, rfl⟩
    have hz := ExactHubbard.Join.defect_mean (d := d) x ψ
    rw [show expect (defect (d := d) x) ψ = 0 by simp [expect, hrim x hx']] at hz
    linarith only [hz, emptyOp_expect_nonneg (d := d) x ψ, doubleOp_expect_nonneg (d := d) x ψ]
  · rfl

/-- In the ordered internal sum, each endpoint contributes the full degree
times the vacancy count. Only the hopping and exchange terms extend outside. -/
private lemma internal_bonds (hl : 3 ≤ L) (U : ℝ)
    (hv : ∀ X, ψ X ≠ 0 → ∀ p ∈ X, p.1 ∈ A)
    (hrim : ∀ x ∈ rim d A, defect (d := d) x ψ = 0) :
    expect (∑ x ∈ A, ∑ y ∈ A, if (torusGraph d.toNat L).Adj x y then
      bondEnergy (d := d) U x y else 0) ψ =
      expect (∑ x : V d L, ∑ y : V d L, bondAt d U x y) ψ +
      2 * (2 * d.toReal * expect (localVacancies (d := d) A) ψ) := by
  have hsecond : (∑ x ∈ A, ∑ y ∈ A,
      if (torusGraph d.toNat L).Adj x y then expect (emptyOp y) ψ else 0) =
      2 * d.toReal * expect (localVacancies (d := d) A) ψ := by
    rw [Finset.sum_comm, ← vacancy_endpoint hl hrim]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
    exact if_congr (SimpleGraph.adj_comm _ _ _) rfl rfl
  have hp (x y : V d L) :
      expect (if (torusGraph d.toNat L).Adj x y then bondEnergy (d := d) U x y else 0) ψ =
      expect (bondAt d U x y) ψ +
      (if (torusGraph d.toNat L).Adj x y then expect (emptyOp x) ψ else 0) +
      (if (torusGraph d.toNat L).Adj x y then expect (emptyOp y) ψ else 0) := by
    unfold bondAt
    split
    · simp only [bondEnergy, Pinned.expect_add, Pinned.expect_sub]
      ring
    · simp
  rw [← restrict_bonds U hv]
  simp only [Pinned.expect_sum, hp, Finset.sum_add_distrib, vacancy_endpoint hl hrim, hsecond]
  ring

/-! ### Interaction terms that cross the cut -/

private lemma interaction_site_bound (hz : Z.good U C₀ ε r) (hu : 0 < U)
    (hc : 0 < C₀) (he : ε ≤ 1) (hψ : ‖ψ‖ = 1) (x : V d L) :
    (∑ S : SetOfSites d L, if x ∈ S then |expect (Z.short S + Z.tail S) ψ| else 0) ≤
      faceFactor d C₀ * exchangeJ U := by
  have hw (F : Family d L) :
      (∑ S : SetOfSites d L, if x ∈ S then onorm (d := d) (F S) else 0) ≤ weight 0 F := by
    simpa only [zero_mul, Real.exp_zero, one_mul] using weight_at (A := F) (κ := 0) le_rfl x
  have hb (P : Op d L) : |expect P ψ| ≤ onorm (d := d) P := by
    simpa only [expect, hψ, one_pow, mul_one] using unit_cost (d := d) P ψ
  refine le_trans ?_ ((add_le_add (hw Z.short) (hw Z.tail)).trans
    (FromZero.Patch.potential_size hz hu hc he))
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun S _ => ?_
  split
  · rw [Pinned.expect_add]
    exact (abs_add_le _ _).trans (add_le_add (hb _) (hb _))
  · simp

/-- A connected term of range at most r cannot cross the cut while avoiding the strip. -/
private lemma crossing_zero {S : SetOfSites d L} {F : Family d L}
    (hl : 2 ≤ L) (hF : Local F) (hcard : ∀ T, r < T.card → F T = 0)
    (hi : ¬ S ⊆ A) (ho : ¬ S ⊆ Aᶜ) (hd : Disjoint S (FromZero.Leaf.strip A r)) :
    F S = 0 := by
  by_contra hn
  obtain ⟨x, hx, hxa⟩ := Finset.not_subset.mp ho
  have hxA : x ∈ A := by simpa using hxa
  have hs : Perturbation.Supported (d := d) r S :=
    ⟨le_of_not_gt fun h => hn (hcard S h), (hF S).1 hn⟩
  have safe := FromZero.Patch.outside_strip hl hxA (Finset.disjoint_left.mp hd hx)
  apply hi
  intro y hy
  apply safe y
  exact Nat.cast_le (α := ℝ) |>.mp
    ((FromZero.Match.torusMaxDist_le_distance (d := d) x y).trans
      (FromZero.Match.local_distance hs hx hy))

private lemma interaction_strip (hl : 2 ≤ L) (hr : 3 ≤ r)
    (hz : Z.good U C₀ ε r) (hu : 0 < U) (hc : 0 < C₀) (he : ε ≤ 1)
    (hψ : ‖ψ‖ = 1) (hout : ∀ S ⊆ Aᶜ, (Z.short S + Z.tail S) ψ = 0) :
    expect (total (Z.short + Z.tail)) ψ ≤
      expect (∑ S ∈ A.powerset, (Z.short S + Z.tail S)) ψ +
      faceFactor d C₀ * exchangeJ U * (FromZero.Leaf.strip A r).card := by
  have ht := touch_sum (FromZero.Leaf.strip A r)
    (fun S => |expect (Z.short S + Z.tail S) ψ|) _ (fun _ => abs_nonneg _)
    (fun x _ => interaction_site_bound hz hu hc he hψ x)
  refine le_trans ?_ (add_le_add le_rfl ht)
  have hp : A.powerset = Finset.univ.filter (fun S => S ⊆ A) := by ext; simp
  rw [total, Pinned.expect_sum, Pinned.expect_sum, hp, Finset.sum_filter,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun S _ => ?_
  rw [Pi.add_apply]
  by_cases hi : S ⊆ A
  · rw [ite_eq_left hi]
    exact le_add_of_nonneg_right (ite_nonneg le_rfl (abs_nonneg _))
  rw [ite_eq_right hi, zero_add]
  split
  · rename_i hd
    by_cases ho : S ⊆ Aᶜ
    · simp [expect, hout S ho]
    have hs : Z.short S = 0 := crossing_zero hl hz.1
      (fun T h => (hz.2.2.2.2.2.2.1 T).1 (hr.trans_lt h)) hi ho hd
    have ht' : Z.tail S = 0 :=
      crossing_zero hl hz.2.2.2.1 hz.2.2.2.2.2.2.2.1 hi ho hd
    simp [hs, ht', expect]
  · exact le_abs_self _

/-- The transformed Hamiltonian estimate for Lemma 2.5, in unscaled units.
The constant depends only on the dimension, the short-term bound and the range.
The vacuum annihilation hypothesis concerns the sum of the two interaction families. -/
theorem region_transform (d : Dim) {C₀ : ℝ} (hc : 0 < C₀) {r : ℕ} (hr : 3 ≤ r) :
    ∃ K : ℝ, 0 ≤ K ∧
    ∀ L : ℕ, ∀ [NeZero L], upperSide L →
    ∀ U : ℝ, 0 < U → ∀ (Z : Potential d L) (ε : ℝ), Z.good U C₀ ε r → ε ≤ 1 →
    ∀ A : SetOfSites d L, ∀ ψ : Vec d L, ‖ψ‖ = 1 →
    (∀ X, ψ X ≠ 0 → ∀ p ∈ X, p.1 ∈ A) →
    (∀ x ∈ rim d A, defect (d := d) x ψ = 0) →
    (∀ S ⊆ Aᶜ, (Z.short S + Z.tail S) ψ = 0) →
    expect (Z.ham U) ψ + 2 * d.toReal * expect (chargeOp (d := d) A) ψ ≤
      expect (regionalOp Z U A) ψ + K / U * (boundary d L A).card := by
  have hf := FromZero.Patch.faceFactor_pos d hc
  refine ⟨8 * faceFactor d C₀ * (shifts d (r : ℝ)).card, by positivity, ?_⟩
  intro L inst hL U hu Z ε hz he A ψ hψ hv hrim hout
  have hl : 3 ≤ L := le_trans (by decide : 3 ≤ 4) hL.1
  have hJ : 0 < exchangeJ U := div_pos (by norm_num) hu
  have hcost := (interaction_strip (le_trans (by decide : 2 ≤ 3) hl) hr hz hu hc he hψ hout).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (strip_card_le_boundary A r)
      (mul_nonneg hf.le hJ.le)))
  have hb := internal_bonds hl U hv hrim
  have hd := restrict_doublons hv
  have hh : Z.ham U = (U : ℂ) • D d L + total (Z.short + Z.tail) +
      ((1 : ℂ) / 2) • ∑ x : V d L, ∑ y : V d L, bondAt d U x y := rfl
  rw [hh, regionalOp, chargeOp, show (1 : ℂ) / 2 = ((1/2 : ℝ) : ℂ) by norm_num]
  simp only [Pinned.expect_add, Pinned.expect_sub, Pinned.expect_smul, hb, ← hd]
  rw [exchangeJ] at hcost
  simp only [div_eq_mul_inv] at hcost ⊢
  linarith only [hcost]

#print axioms region_transform

end OneDrop.Cut
