-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.MainClaims
public import FixedU.Window

@[expose] public section
noncomputable section

namespace OneDrop.MarkCharge
open Filter Topology HubbardCoexistence HubbardFerro FixedU
open HubbardRegion (Space)
open scoped Classical InnerProductSpace

/-! Step 4 of Theorem 5.6. We estimate the block of the rotation from the
original bad event into the rotated good event. For each candidate ball,
split the former event by ONE offending cube. The latter event is bounded
by a union over balls. This uses the two-sided gap in FixedU.leakage. -/

section Events
variable {ι κ : Type} [Fintype ι]

def proj (P : ι → Prop) : Fiber ι →L[ℂ] Fiber ι :=
  diagOp (fun i => if P i then 1 else 0)

lemma proj_apply (P : ι → Prop) (x : Fiber ι) (i : ι) :
    proj P x i = if P i then x i else 0 := by
  simp only [proj, diag_apply]
  split <;> simp

lemma proj_mass (P : ι → Prop) (x : Fiber ι) :
    ‖proj P x‖ ^ 2 = ∑ i, if P i then ‖x i‖ ^ 2 else 0 := by
  rw [PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [proj_apply]
  split <;> simp

lemma proj_le (P : ι → Prop) (x : Fiber ι) : ‖proj P x‖ ≤ ‖x‖ := by
  simpa only [proj, one_mul] using diag_le (fun i => if P i then 1 else 0) x zero_le_one
    (by intro i; split <;> norm_num)

lemma proj_split (P : ι → Prop) (x : Fiber ι) :
    proj P x + proj (fun i => ¬ P i) x = x := by
  ext i
  by_cases h : P i <;> simp [proj_apply, h]

lemma proj_union (P : ι → Prop) (S : Finset κ) (E : κ → ι → Prop)
    (h : ∀ i, P i → ∃ j ∈ S, E j i) (x : Fiber ι) :
    ‖proj P x‖ ^ 2 ≤ ∑ j ∈ S, ‖proj (E j) x‖ ^ 2 := by
  simp only [proj_mass]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases hi : P i
  · obtain ⟨j, hj, he⟩ := h i hi
    rw [ite_eq_left hi]
    calc
      ‖x i‖ ^ 2 = (if E j i then ‖x i‖ ^ 2 else 0) := (ite_eq_left he).symm
      _ ≤ _ := Finset.single_le_sum (f := fun j => if E j i then ‖x i‖ ^ 2 else 0)
        (fun _ _ => by split <;> positivity) hj
  · rw [ite_eq_right hi]
    exact Finset.sum_nonneg fun _ _ => by split <;> positivity

/-- A disjoint split on the input side. A configuration failing several
tests is charged to just one of them. No divisibility or nonempty grid
assumption is needed. -/
lemma proj_partition [Nonempty κ] (P : ι → Prop) (S : Finset κ) (E : κ → ι → Prop)
    (h : ∀ i, P i → ∃ j ∈ S, E j i) (x : Fiber ι) :
    ∃ v : κ → Fiber ι, (∑ j ∈ S, v j) = proj P x ∧
      (∑ j ∈ S, ‖v j‖ ^ 2) = ‖proj P x‖ ^ 2 ∧
      ∀ j i, v j i ≠ 0 → E j i := by
  let k (i : ι) := if hi : P i then (h i hi).choose else Classical.arbitrary κ
  have hk (i : ι) (hi : P i) : k i ∈ S ∧ E (k i) i := by
    simp only [k, dite_eq_left hi]
    exact (h i hi).choose_spec
  refine ⟨fun j => proj (fun i => P i ∧ k i = j) x, ?_, ?_, ?_⟩
  · ext i
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    by_cases hi : P i
    · rw [Finset.sum_eq_single_of_mem (k i) (hk i hi).1]
      · simp [proj_apply, hi]
      · intro j _ hj
        simp [proj_apply, Ne.symm hj]
    · simp [proj_apply, hi]
  · simp only [proj_mass]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : P i
    · rw [Finset.sum_eq_single_of_mem (k i) (hk i hi).1]
      · simp [hi]
      · intro j _ hj
        simp [Ne.symm hj]
    · simp [hi]
  · intro j i hij
    rw [proj_apply] at hij
    split at hij
    · rename_i hi
      rw [← hi.2]
      exact (hk i hi.1).2
    · exact (hij rfl).elim

/-- Cauchy-Schwarz acts only on the finite index set of tests. -/
lemma proj_input [Nonempty κ] (A : Fiber ι →L[ℂ] Fiber ι)
    (P : ι → Prop) (S : Finset κ) (E : κ → ι → Prop)
    (h : ∀ i, P i → ∃ j ∈ S, E j i) {e : ℝ}
    (ht : ∀ j ∈ S, ∀ v : Fiber ι, (∀ i, v i ≠ 0 → E j i) → ‖A v‖ ≤ e * ‖v‖)
    (x : Fiber ι) :
    ‖A (proj P x)‖ ^ 2 ≤ S.card * (e ^ 2 * ‖proj P x‖ ^ 2) := by
  obtain ⟨v, hv, hs, he⟩ := proj_partition P S E h x
  rw [← hs, ← hv, map_sum]
  calc
    _ ≤ (∑ j ∈ S, ‖A (v j)‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
    _ ≤ (S.card : ℝ) * ∑ j ∈ S, ‖A (v j)‖ ^ 2 := sq_sum_le_card_mul_sum_sq
    _ ≤ _ := by
      rw [Finset.mul_sum (a := e ^ 2)]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hj => ?_) (by positivity)
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (ht j hj _ (he j)) 2

end Events


section Windows
variable {ι κ β : Type} [Fintype ι]

/-- Uncentered, on the whole Hilbert space. For a unitary rotation this
norm equals the norm of the difference of conjugated charges. -/
def motion (A : Fiber ι →L[ℂ] Fiber ι) (a : ι → ℝ) : ℝ :=
  ‖A.comp (diagOp a) - (diagOp a).comp A‖

lemma diag_sub_const (a : ι → ℝ) (b : ℝ) (x : Fiber ι) :
    diagOp (fun i => a i - b) x = diagOp a x - (b : ℂ) • x := by
  ext i
  simp [diag_apply, sub_mul]

lemma centered_comm (A : Fiber ι →L[ℂ] Fiber ι) (a : ι → ℝ) (b : ℝ) (x : Fiber ι) :
    ‖A (diagOp (fun i => a i - b) x) - diagOp (fun i => a i - b) (A x)‖ ≤
      motion A a * ‖x‖ := by
  rw [diag_sub_const, diag_sub_const, map_sub, map_smul, sub_sub_sub_cancel_right]
  exact (A.comp (diagOp a) - (diagOp a).comp A).le_opNorm x

/-- Spectral separation for a single cube. Only an upper width on the
rotated side and a lower width on the original side enter the estimate. -/
theorem separated (A : Fiber ι →L[ℂ] Fiber ι) (a : ι → ℝ) (b : ℝ)
    {r R e : ℝ} (hr : 0 ≤ r) (hR : r < R) (hc : motion A a ≤ e * (R - r))
    (P : ι → Prop) (hp : ∀ i, P i → |a i - b| ≤ r)
    (v : Fiber ι) (hv : ∀ i, v i ≠ 0 → ¬ |a i - b| ≤ R) :
    ‖proj P (A v)‖ ≤ e * ‖v‖ := by
  let w (i : ι) := a i - b
  let T := (diagOp (withinWindow w r)).comp (A.comp (diagOp (beyondWindow w R)))
  have ht : ‖T‖ ≤ e :=
    (leakage A w hr hR (show 0 ≤ motion A a from norm_nonneg _)
      (centered_comm A a b)).trans ((div_le_iff₀ (sub_pos.mpr hR)).mpr hc)
  have hq : diagOp (beyondWindow w R) v = v := by
    ext i
    by_cases hi : v i = 0
    · simp [diag_apply, hi]
    · simp [diag_apply, beyondWindow, w, hv i hi]
  have heq : proj P (T v) = proj P (A v) := by
    change proj P (diagOp (withinWindow w r) (A (diagOp (beyondWindow w R) v))) = _
    rw [hq]
    ext i
    by_cases hi : P i
    · simp [proj_apply, hi, diag_apply, withinWindow, w, hp i hi]
    · simp [proj_apply, hi]
  rw [← heq]
  exact (proj_le _ _).trans ((T.le_opNorm v).trans
    (mul_le_mul_of_nonneg_right ht (norm_nonneg _)))

/-- The event F for the rotated vector is covered by simultaneous inner
windows. Each simultaneous outer window implies the desired event G for
the original vector. The centers can depend on the candidate and cube. -/
theorem simultaneous [Nonempty κ] (A : Fiber ι →L[ℂ] Fiber ι)
    (F G : ι → Prop) (B : Finset β) (Z : Finset κ) (a : κ → ι → ℝ)
    (b : β → κ → ℝ) (r R : κ → ℝ) {e : ℝ}
    (hw : ∀ z ∈ Z, 0 ≤ r z ∧ r z < R z ∧ motion A (a z) ≤ e * (R z - r z))
    (hin : ∀ i, F i → ∃ y ∈ B, ∀ z ∈ Z, |a z i - b y z| ≤ r z)
    (hout : ∀ i, ∀ y ∈ B, (∀ z ∈ Z, |a z i - b y z| ≤ R z) → G i)
    (x : Fiber ι) :
    ‖proj F (A (proj (fun i => ¬ G i) x))‖ ^ 2 ≤
      B.card * (Z.card * (e ^ 2 * ‖proj (fun i => ¬ G i) x‖ ^ 2)) := by
  let P (y : β) (i : ι) := ∀ z ∈ Z, |a z i - b y z| ≤ r z
  refine (proj_union F B P hin _).trans ?_
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun y hy => ?_
  let E (z : κ) (i : ι) := ¬ |a z i - b y z| ≤ R z
  have hE (i : ι) (hi : ¬ G i) : ∃ z ∈ Z, E z i := by
    by_contra! h
    exact hi (hout i y hy fun z hz => by simpa [E] using h z hz)
  apply proj_input ((proj (P y)).comp A) (fun i => ¬ G i) Z E hE
  intro z hz v hv
  obtain ⟨hr, hR, hc⟩ := hw z hz
  exact separated A (a z) (b y z) hr hR hc (P y) (fun i hi => hi z hz) v hv

/-- Triangle inequality for the two input pieces and the difference of
squares. The excess in *probability* is at most twice the amplitude loss. -/
theorem event_transfer (A : Fiber ι →L[ℂ] Fiber ι) (F G : ι → Prop) (x : Fiber ι)
    (ha : ∀ v, ‖A v‖ ≤ ‖v‖) (hx : ‖x‖ = 1) {t : ℝ}
    (ht : ‖proj F (A (proj (fun i => ¬ G i) x))‖ ≤ t) :
    ‖proj F (A x)‖ ^ 2 ≤ ‖proj G x‖ ^ 2 + 2 * t := by
  have h1 : ‖proj F (A x)‖ ≤ ‖proj G x‖ + t := by
    conv_lhs => rw [← proj_split G x, map_add, map_add]
    exact (norm_add_le _ _).trans (add_le_add ((proj_le _ _).trans (ha _)) ht)
  have h2 : ‖proj F (A x)‖ + ‖proj G x‖ ≤ 2 := by
    linarith only [(proj_le F (A x)).trans (ha x), proj_le G x, hx]
  have h3 := mul_le_mul_of_nonneg_right (sub_le_iff_le_add'.mpr h1)
    (show 0 ≤ ‖proj F (A x)‖ + ‖proj G x‖ by positivity)
  linarith only [h3, mul_le_mul_of_nonneg_left h2 ((norm_nonneg _).trans ht)]

end Windows


section Fock
variable {d : Dim} {U ζ : ℝ} {h L q : ℕ} [NeZero L]
  {Z B : Finset (Space d)}

def density (d : Dim) (U : ℝ) := rhoStarConst d / polaronR d U ^ d.toNat

def valid (d : Dim) (U : ℝ) (h L : ℕ) [NeZero L] (y : Space d) : Prop :=
  0 < radius d U h ∧ 2 * radius d U h ≤ L ∧
    vol (d := d) (L := L) (ball L y (radius d U h)) =
      (h : ℝ) * polaronR d U ^ d.toNat / rhoStarConst d

def weight (d : Dim) (U : ℝ) (L q : ℕ) [NeZero L] (z : Space d) :=
  density d U * vol (d := d) (L := L) (cell L z q)

def target (d : Dim) (U : ℝ) (h L q : ℕ) [NeZero L] (y z : Space d) :=
  density d U * vol (d := d) (L := L) (ball L y (radius d U h) ∩ cell L z q)

def charge (d : Dim) (L q : ℕ) [NeZero L] (z : Space d) : Config d L → ℝ :=
  missing (d := d) (sitesIn (d := d) (L := L) (cell L z q))

def rot {ι : Type} [Fintype ι] (Y : Fiber ι ≃ₗᵢ[ℂ] Fiber ι) :=
  Y.toContinuousLinearEquiv.toContinuousLinearMap

lemma good_iff (X : Config d L) :
    Good d U h L ζ q Z X ↔ ∃ y : Space d, valid d U h L y ∧
      ∀ z ∈ Z, |charge d L q z X - target d U h L q y z| ≤ ζ * weight d U L q z := by
  simp only [Good, valid, charge, target, weight, density, mul_assoc, and_assoc]

/-- A finite cover in the coordinates that the theorem tests. -/
def BallNet (d : Dim) (U : ℝ) (h L : ℕ) [NeZero L] (ζ : ℝ) (q : ℕ)
    (Z B : Finset (Space d)) : Prop :=
  (∀ y ∈ B, valid d U h L y) ∧
    ∀ y, valid d U h L y → ∃ y' ∈ B, ∀ z ∈ Z,
      |target d U h L q y z - target d U h L q y' z| ≤ ζ / 4 * weight d U L q z

lemma inner_window (hn : BallNet d U h L ζ q Z B)
    (X : Config d L) (hx : Good d U h L (ζ / 4) q Z X) :
    ∃ y' ∈ B, ∀ z ∈ Z,
      |charge d L q z X - target d U h L q y' z| ≤ ζ / 2 * weight d U L q z := by
  obtain ⟨y, hy, hw⟩ := (good_iff X).mp hx
  obtain ⟨y', hy', he⟩ := hn.2 y hy
  refine ⟨y', hy', fun z hz => ?_⟩
  exact (abs_sub_le _ (target d U h L q y z) _).trans
    ((add_le_add (hw z hz) (he z hz)).trans (by linarith))

lemma probability_eq (P : Config d L → Prop) (x : Vec d L) :
    probability d L (fun X => ‖x X‖ ^ 2) P = ‖proj P x‖ ^ 2 := (proj_mass P x).symm


/-- Finite-volume Step 4. The *same* q and Z occur at both tolerances.
The rotation maps the original electron vector to the vector in Step 3. -/
theorem transfer {e : ℝ} (hζ : 0 < ζ) (hn : BallNet d U h L ζ q Z B)
    (hw : ∀ z ∈ Z, 0 < weight d U L q z)
    (Y : Vec d L ≃ₗᵢ[ℂ] Vec d L)
    (hc : ∀ z ∈ Z, motion (rot Y) (charge d L q z) ≤ e * (ζ / 2 * weight d U L q z))
    (hs : (B.card : ℝ) * (Z.card * e ^ 2) ≤ (ζ / 4) ^ 2)
    (g : Vec d L) (hg : ‖g‖ = 1)
    (hf : 1 - ζ / 4 ≤ probability d L (fun X => ‖Y g X‖ ^ 2) (Good d U h L (ζ / 4) q Z)) :
    1 - ζ ≤ probability d L (fun X => ‖g X‖ ^ 2) (Good d U h L ζ q Z) := by
  let F := Good d U h L (ζ / 4) q Z
  let G := Good d U h L ζ q Z
  let v := proj (fun i => ¬ G i) g
  have hv : ‖v‖ ≤ 1 := (proj_le _ _).trans hg.le
  have hb : ‖proj F (rot Y v)‖ ^ 2 ≤ B.card * (Z.card * (e ^ 2 * ‖v‖ ^ 2)) := by
    refine simultaneous (rot Y) F G B Z (charge d L q) (target d U h L q)
      (fun z => ζ / 2 * weight d U L q z) (fun z => ζ * weight d U L q z)
      ?_ (inner_window hn) ?_ g
    · intro z hz
      have hp := hw z hz
      refine ⟨by positivity, by nlinarith, ?_⟩
      exact (hc z hz).trans (by apply le_of_eq; ring)
    · exact fun i y hy h => (good_iff i).mpr ⟨y, hn.1 y hy, h⟩
  have ht : ‖proj F (rot Y v)‖ ≤ ζ / 4 := by
    apply le_of_sq_le_sq _ (by positivity)
    refine hb.trans (le_trans ?_ hs)
    gcongr
    exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ (norm_nonneg _) hv)
  have hp := event_transfer (rot Y) F G g (fun x => (Y.norm_map x).le) hg ht
  rw [probability_eq] at hf ⊢
  change 1 - ζ / 4 ≤ ‖proj F (rot Y g)‖ ^ 2 at hf
  change 1 - ζ ≤ ‖proj G g‖ ^ 2
  linarith only [hp, hf, hζ]

end Fock

end OneDrop.MarkCharge
