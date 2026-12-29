-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Trial.Pointwise

@[expose] public section
noncomputable section

namespace HubbardRegion.Trial.Rotation

open HubbardDoping.Body
open scoped InnerProductSpace ComplexConjugate

variable {V : Type} [Fintype V] [DecidableEq V]
variable (U : Rotation V) {m : ℕ} {r δ : ℝ}

open Classical in
/-- Uniform control of every correction, with at most `m` nonzero turns
both from each hole and into each spin. -/
def LocalSmall (U : Rotation V) (m : ℕ) (r : ℝ) : Prop :=
  U.small (Fintype.card V) m r ∧
    ∀ z, (Finset.univ.filter fun x => U.turn x z ≠ 0).card ≤ m

/-- Only holes acting at this particular spin enter Cauchy-Schwarz. -/
lemma local_crowd_bound (hs : U.LocalSmall m r) (Y : Finset V) (x : V) :
    ‖U.correction Y x‖^2 ≤ m * U.crowd Y x := by
  classical
  let S := Y ∩ (Finset.univ.filter fun z => U.turn z x ≠ 0)
  have hc : S.card ≤ m :=
    (Finset.card_le_card Finset.inter_subset_right).trans (hs.2 x)
  have he : U.correction S x = U.correction Y x := by
    refine Finset.sum_subset Finset.inter_subset_left fun z hz hn => ?_
    by_contra h
    exact hn (Finset.mem_inter.mpr ⟨hz, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩)
  have hl : U.crowd S x ≤ U.crowd Y x := by
    refine Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    by_cases hz : z ∈ S
    · simp [hz, show z ∈ Y from (Finset.mem_inter.mp hz).1]
    simp only [hz, ↓reduceIte]
    split <;> norm_num
  rw [← he]
  exact (U.crowd_bound S x).trans (mul_le_mul (Nat.cast_le.mpr hc) hl
    (U.crowd_nonneg S x) (Nat.cast_nonneg _))

lemma local_endpoint_error {y : V} {Y : Finset V} (hy : y ∉ Y)
    (hs : U.LocalSmall m r) (x : V) :
    ‖U.spin (insert y Y) x - U.first y x‖^2 ≤ 2 * (r^4 + m * U.crowd Y x) := by
  have hm : ‖U.spin (insert y Y) x - (U.base x + U.correction (insert y Y) x)‖ ≤ r^2 :=
    (normalized_error (U.unit _) (U.tangent _ _)).trans
      (pow_le_pow_left₀ (norm_nonneg _) (hs.1.2.1 _ (Finset.card_le_univ _) _) _)
  have hu : ‖U.spin (insert y Y) x - U.first y x‖ ≤ r^2 + ‖U.correction Y x‖ := by
    refine (norm_sub_le_norm_sub_add_norm_sub _ (U.base x + U.correction (insert y Y) x) _).trans
      (add_le_add hm ?_)
    rw [U.inserted hy, first, ← add_assoc, add_sub_cancel_left]
  refine (pow_le_pow_left₀ (norm_nonneg _) hu 2).trans ?_
  linarith only [U.local_crowd_bound hs Y x, sq_nonneg (r^2 - ‖U.correction Y x‖)]

lemma local_endpoint_shift {y : V} {Y : Finset V} (hy : y ∉ Y)
    (hs : U.LocalSmall m r) (x : V) (A : ℂ) :
    ‖A • U.spin (insert y Y) x - A • U.first y x‖^2 ≤ 2 * U.leakage m r Y x A := by
  rw [← smul_sub, norm_smul, mul_pow, leakage, mul_left_comm (2:ℝ)]
  exact mul_le_mul_of_nonneg_left (U.local_endpoint_error hy hs x) (sq_nonneg _)

lemma local_delta_inner {x y : V} {Y : Finset V} (hx : x ∉ Y) (hy : y ∉ Y)
    (hs : U.LocalSmall m r) : diffInner U.spin Y x y ≤ 8 * m * r^2 := by
  have hcard : Y.card + 1 ≤ Fintype.card V := by
    rw [← Finset.card_insert_of_notMem hx]
    exact Finset.card_le_univ _
  exact U.delta_inner hx hy rfl
    ⟨hs.1.1, fun X hX => hs.1.2.1 X (hX.trans hcard), hs.1.2.2⟩

/-- The same local constant works for every configuration and every scalar amplitude. -/
theorem local_pointwise (sg : V → V → ℝ) (F : Finset V → ℂ)
    (hs : U.LocalSmall m r) (Y : Finset V) {x y : V} (hxy : x ≠ y) (hd : 0 < δ) :
    hop sg F U.spin Y x y ≤ U.ampCost m m δ r Y x y (amp sg F Y x) (amp sg F Y y) := by
  by_cases hz : amp sg F Y x = 0 ∨ amp sg F Y y = 0
  · refine le_trans ?_ ((U.zero_case x y _ _ hz).trans (U.ampCost_base m m hd r Y x y _ _))
    rw [hop, hop_value _ _ U.spin_unit]
    rcases hz with h|h <;> simp [h]
  obtain ⟨ha, hb⟩ := not_or.mp hz
  have hx : x ∉ Y := fun h => ha (by simp [amp, h])
  have hy : y ∉ Y := fun h => hb (by simp [amp, h])
  let A := amp sg F Y x
  let B := amp sg F Y y
  refine (hop_main _ _ U.spin_unit Y hxy hd).trans (add_le_add ?_
    (mul_le_mul_of_nonneg_left (add_le_add (U.delta_spin hx hy)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
        (Finset.sum_nonneg fun _ _ => norm_nonneg _) (U.local_delta_inner hx hy hs) 2)
        (by positivity))) (sq_nonneg _)))
  have h := (norm_shift (A • U.spin (insert y Y) x) (B • U.spin (insert x Y) y)
    (A • U.first y x) (B • U.first x y) hd).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (add_le_add (U.local_endpoint_shift hy hs x A)
        (U.local_endpoint_shift hx hs y B)) (by norm_num)) (by positivity)))
  refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 1 + δ)).trans_eq ?_
  unfold moving
  dsimp only [A, B]
  ring

omit [DecidableEq V] in
/-- Sum of squared turns into a fixed spin. Singletons give the pointwise
bound, and the incoming support gives the count. -/
lemma incoming_sq_le (hs : U.LocalSmall m r) (x : V) :
    ∑ z, ‖U.turn z x‖^2 ≤ m * r^2 := by
  classical
  let S := Finset.univ.filter fun z => U.turn z x ≠ 0
  have he : ∑ z ∈ S, ‖U.turn z x‖^2 = ∑ z, ‖U.turn z x‖^2 := by
    refine Finset.sum_subset (Finset.subset_univ S) fun z _ hn => ?_
    have hz0 : U.turn z x = 0 := by simpa [S] using hn
    simp [hz0]
  rw [← he]
  refine (Finset.sum_le_card_nsmul S _ (r^2) ?_).trans ?_
  · intro z _
    have h : ‖U.turn z x‖ ≤ r := by
      simpa only [correction, Finset.sum_singleton] using
        hs.1.2.1 {z} (Finset.card_le_univ _) x
    exact pow_le_pow_left₀ (norm_nonneg _) h _
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hs.2 x)) (sq_nonneg _)

/-! The index of the mixture is arbitrary. Its weights have already been
absorbed into the scalar amplitudes. -/

variable {ι : Type*} [Fintype ι] (sg : V → V → ℝ) (F : ι → Finset V → ℂ)

def ampDensity (x : V) : ℝ := ∑ i, ∑ Y, ‖amp sg (F i) Y x‖^2

/-- The second site is among the other holes. In particular this is zero
on the diagonal, even for signs of arbitrary magnitude. -/
def ampPair (x z : V) : ℝ :=
  ∑ i, ∑ Y : Finset V, if z ∈ Y then ‖amp sg (F i) Y x‖^2 else 0

/-- The conjugate amplitude is at the destination `y`. -/
def ampCovariance (x y : V) : ℂ :=
  ∑ i, ∑ Y, conj (amp sg (F i) Y y) * amp sg (F i) Y x

def mixedMoving (x y : V) : ℝ :=
  ∑ i, ∑ Y, U.moving x y (amp sg (F i) Y x) (amp sg (F i) Y y)

lemma ampPair_nonneg (x z : V) : 0 ≤ ampPair sg F x z := by
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun Y _ => ?_
  split
  · exact sq_nonneg _
  exact le_rfl

lemma ampPair_self (x : V) : ampPair sg F x x = 0 := by
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun Y _ => ?_
  by_cases hx : x ∈ Y <;> simp [amp, hx]

lemma ampCovariance_self (x : V) : ampCovariance sg F x x = (ampDensity sg F x : ℂ) := by
  simp only [ampCovariance, ampDensity, Complex.conj_mul', Complex.ofReal_sum,
    Complex.ofReal_pow]

omit [Fintype V] [DecidableEq V] in
lemma moving_eq (x y : V) (A B : ℂ) :
    U.moving x y A B =
      ‖A‖^2 * ‖U.first y x‖^2 + ‖B‖^2 * ‖U.first x y‖^2 -
        2 * (conj B * A * ⟪U.first x y, U.first y x⟫_ℂ).re := by
  rw [moving, norm_sub_sq (𝕜 := ℂ), inner_smul_left, inner_smul_right,
    RCLike.re_to_complex, norm_smul, norm_smul, mul_pow, mul_pow, mul_assoc (conj B)]
  ring

/-- The moving contribution depends only on the scalar one-particle data. -/
theorem mixedMoving_covariance (x y : V) :
    U.mixedMoving sg F x y =
      ampDensity sg F x * ‖U.first y x‖^2 + ampDensity sg F y * ‖U.first x y‖^2 -
        2 * (ampCovariance sg F x y * ⟪U.first x y, U.first y x⟫_ℂ).re := by
  simp only [mixedMoving, moving_eq, ampDensity, ampCovariance, Finset.sum_mul,
    Complex.re_sum, Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib]

/-- Exactly the two-site inclusion weights occur in the crowd term. -/
lemma mixed_crowd (x : V) :
    (∑ i, ∑ Y, ‖amp sg (F i) Y x‖^2 * U.crowd Y x) =
      ∑ z, ampPair sg F x z * ‖U.turn z x‖^2 := by
  have he (i : ι) : (∑ Y, ‖amp sg (F i) Y x‖^2 * U.crowd Y x) =
      ∑ z, (∑ Y : Finset V, if z ∈ Y then ‖amp sg (F i) Y x‖^2 else 0) *
        ‖U.turn z x‖^2 := by
    simp only [crowd, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [← mul_assoc, mul_ite, mul_one, mul_zero, Finset.sum_mul]
  simp only [he, ampPair, Finset.sum_mul]
  rw [Finset.sum_comm]

lemma mixed_leakage_eq (m : ℕ) (r : ℝ) (x : V) :
    (∑ i, ∑ Y, U.leakage m r Y x (amp sg (F i) Y x)) =
      ampDensity sg F x * r^4 + m * ∑ z, ampPair sg F x z * ‖U.turn z x‖^2 := by
  rw [← U.mixed_crowd sg F x]
  simp only [leakage, ampDensity, mul_add, mul_left_comm (‖amp sg (F _) _ x‖^2) (m:ℝ),
    Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]

/-- One endpoint. The pair bound already implies nonnegativity of its
right hand side, so no positivity or normalization of the input is needed. -/
theorem mixed_leakage (hs : U.LocalSmall m r) (x : V) {ρ ρmax : ℝ}
    (hx : ampDensity sg F x = ρ) (hp : ∀ z, ampPair sg F x z ≤ ρ * ρmax) :
    (∑ i, ∑ Y, U.leakage m r Y x (amp sg (F i) Y x)) ≤
      ρ * (r^4 + (m:ℝ)^2 * r^2 * ρmax) := by
  have h0 := (ampPair_nonneg sg F x x).trans (hp x)
  rw [U.mixed_leakage_eq, hx]
  calc
    _ ≤ ρ * r^4 + m * ((ρ * ρmax) * ∑ z, ‖U.turn z x‖^2) := by
      rw [Finset.mul_sum (a := ρ * ρmax)]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_right (hp z) (sq_nonneg _))
        (Nat.cast_nonneg _))
    _ ≤ ρ * r^4 + m * ((ρ * ρmax) * (m * r^2)) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (U.incoming_sq_le hs x) h0) (Nat.cast_nonneg _))
    _ = _ := by ring

private lemma ampPair_le_of_ne {x y : V} (hxy : x ≠ y) {b : ℝ}
    (hp : ∀ z, x ≠ z → ampPair sg F x z ≤ b) : ∀ z, ampPair sg F x z ≤ b := by
  intro z
  by_cases h : x = z
  · subst z
    rw [ampPair_self]
    exact (ampPair_nonneg sg F x y).trans (hp y hxy)
  exact hp z h

/-- Bond estimate with the moving term still written as an expectation.
Only the pair bounds involving one of the two endpoints are used. -/
theorem mixed_bond (hs : U.LocalSmall m r) {x y : V} (hxy : x ≠ y) (hd : 0 < δ)
    {ρx ρy ρmax : ℝ} (hx : ampDensity sg F x = ρx) (hy : ampDensity sg F y = ρy)
    (hpx : ∀ z, x ≠ z → ampPair sg F x z ≤ ρx * ρmax)
    (hpy : ∀ z, y ≠ z → ampPair sg F y z ≤ ρy * ρmax) :
    (∑ i, ∑ Y, hop sg (F i) U.spin Y x y) ≤
      (1 + δ)^2 * U.mixedMoving sg F x y +
      4 * (1 + δ) * (1 + δ⁻¹) * ((ρx + ρy) * (r^4 + (m:ℝ)^2 * r^2 * ρmax)) +
      ρx * (U.tail x y + remainder m δ r) := by
  refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun Y _ =>
    U.local_pointwise sg (F i) hs Y hxy hd).trans ?_
  have lx := U.mixed_leakage sg F hs x hx (ampPair_le_of_ne sg F hxy hpx)
  have ly := U.mixed_leakage sg F hs y hy (ampPair_le_of_ne sg F hxy.symm hpy)
  rw [add_mul ρx ρy]
  unfold ampDensity at hx
  simp only [ampCost, mixedMoving, Finset.sum_add_distrib, ← Finset.sum_mul,
    ← Finset.mul_sum, hx]
  exact add_le_add (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (add_le_add lx ly) (by positivity))) le_rfl

/-- The scalar bound with the two densities and the oriented covariance
as its only state data. -/
def covarianceCost (m : ℕ) (δ r ρmax : ℝ) (x y : V) (ρx ρy : ℝ) (γ : ℂ) : ℝ :=
  (1 + δ)^2 * (ρx * ‖U.first y x‖^2 + ρy * ‖U.first x y‖^2 -
    2 * (γ * ⟪U.first x y, U.first y x⟫_ℂ).re) +
  4 * (1 + δ) * (1 + δ⁻¹) * ((ρx + ρy) * (r^4 + (m:ℝ)^2 * r^2 * ρmax)) +
  ρx * (U.tail x y + remainder m δ r)

theorem mixed_bond_covariance (hs : U.LocalSmall m r) {x y : V} (hxy : x ≠ y)
    (hd : 0 < δ) {ρx ρy ρmax : ℝ} (hx : ampDensity sg F x = ρx) (hy : ampDensity sg F y = ρy)
    (hpx : ∀ z, x ≠ z → ampPair sg F x z ≤ ρx * ρmax)
    (hpy : ∀ z, y ≠ z → ampPair sg F y z ≤ ρy * ρmax) :
    (∑ i, ∑ Y, hop sg (F i) U.spin Y x y) ≤
      U.covarianceCost m δ r ρmax x y ρx ρy (ampCovariance sg F x y) := by
  have h := U.mixed_bond sg F hs hxy hd hx hy hpx hpy
  rw [U.mixedMoving_covariance, hx, hy] at h
  exact h

/-! For a sign rule, the amplitude marginals are the ordinary inclusion
weights of the original configurations. Only off-diagonal signs are used. -/

section Inclusion
variable (hsq : ∀ z x, z ≠ x → sg z x * sg z x = 1)
include hsq

omit [Fintype V] [Fintype ι] in
private lemma amp_sq_insert (i : ι) (x : V) (Y : Finset V) :
    ‖amp sg (F i) Y x‖^2 = if x ∈ Y then 0 else ‖F i (insert x Y)‖^2 := by
  by_cases h : x ∈ Y
  · simp [amp, h]
  rw [amp, ite_eq_right h, ite_eq_right h, smul_eq_mul]
  apply HubbardDoping.norm_sign_mul
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun z hz => hsq z x (fun he => h (he ▸ hz))

lemma ampDensity_eq_inclusion (x : V) :
    ampDensity sg F x = ∑ i, ∑ X : Finset V, if x ∈ X then ‖F i X‖^2 else 0 := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← HubbardDoping.sum_insert_flip x (fun X => ‖F i X‖^2)]
  exact Finset.sum_congr rfl fun Y _ => amp_sq_insert sg F hsq i x Y

lemma ampPair_eq_inclusion {x z : V} (hxz : x ≠ z) :
    ampPair sg F x z =
      ∑ i, ∑ X : Finset V, if x ∈ X ∧ z ∈ X then ‖F i X‖^2 else 0 := by
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := HubbardDoping.sum_insert_flip x
    (fun X => if z ∈ X then ‖F i X‖^2 else 0)
  refine Eq.trans ?_ (h.trans ?_)
  · refine Finset.sum_congr rfl fun Y _ => ?_
    rw [amp_sq_insert sg F hsq]
    by_cases hx : x ∈ Y <;> simp [hx, hxz.symm]
  refine Finset.sum_congr rfl fun X _ => ?_
  by_cases hx : x ∈ X <;> simp [hx]

/-- Form for a mixture supplied by its configuration probabilities.
No determinantal representation of these probabilities is required. -/
theorem mixed_bond_inclusion (hs : U.LocalSmall m r) {x y : V} (hxy : x ≠ y)
    (hd : 0 < δ) {ρ : V → ℝ} {ρmax : ℝ}
    (hρ : ∀ a, (∑ i, ∑ X : Finset V, if a ∈ X then ‖F i X‖^2 else 0) = ρ a)
    (hp : ∀ a z, a ≠ z →
      (∑ i, ∑ X : Finset V, if a ∈ X ∧ z ∈ X then ‖F i X‖^2 else 0) ≤ ρ a * ρmax) :
    (∑ i, ∑ Y, hop sg (F i) U.spin Y x y) ≤
      U.covarianceCost m δ r ρmax x y (ρ x) (ρ y) (ampCovariance sg F x y) := by
  have h₁ (a : V) := (ampDensity_eq_inclusion sg F hsq a).trans (hρ a)
  have h₂ (a z : V) (haz : a ≠ z) :=
    (ampPair_eq_inclusion sg F hsq haz).trans_le (hp a z haz)
  exact U.mixed_bond_covariance sg F hs hxy hd (h₁ x) (h₁ y) (h₂ x) (h₂ y)

end Inclusion

#print axioms local_pointwise
#print axioms mixedMoving_covariance
#print axioms mixed_leakage
#print axioms mixed_bond
#print axioms mixed_bond_covariance
#print axioms mixed_bond_inclusion

end HubbardRegion.Trial.Rotation
