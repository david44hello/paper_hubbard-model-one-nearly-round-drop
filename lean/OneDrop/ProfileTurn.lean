-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.Shell
public import OneDrop.LocalTurn
public import HubbardRegion.Trial.Profile

@[expose] public section
noncomputable section

namespace OneDrop.Shell

open HubbardCoexistence HubbardRegion
open HubbardRegion.Pieces.Turn (turnDiff)
open scoped InnerProductSpace

variable {d : Dim} (P : Trial.Profile d) (A : Finset (Lattice d)) (R : ℝ)
  (b : ↥A → Spinor) (w : Fin d.toNat → ↥A → Spinor)

/-- The turn at the sampled spin `z` due to the hole at `x`. -/
def profileTurn (x z : ↥A) : Spinor :=
  R⁻¹ • ∑ a, P.q a (z.val - x.val) • w a z

/-- Restriction of the lattice profile to the finite set of sampled sites. -/
def profileRotation (hb : ∀ z, ‖b z‖ = 1) (hw : ∀ a z, ⟪b z, w a z⟫_ℂ = 0) :
    Trial.Rotation ↥A where
  base := b
  turn := profileTurn P A R w
  unit := hb
  perp x z := by simp [profileTurn, hw]

variable (hb : ∀ z, ‖b z‖ = 1) (hw : ∀ a z, ⟪b z, w a z⟫_ℂ = 0)

private lemma profileTurn_mem_core (x z : ↥A) (h : profileTurn P A R w x z ≠ 0) :
    z.val - x.val ∈ P.core := by
  by_contra hn
  have hq (a : Fin d.toNat) : P.q a (z.val - x.val) = 0 :=
    Classical.byContradiction fun ha => hn (P.inside ha)
  exact h (by simp [profileTurn, hq])

/-- Summing over distinct offsets in a sample costs at most the full support sum. -/
private lemma sum_offsets_le {V : Type} (X : Finset V) (e : V → Lattice d)
    (he : Function.Injective e) (S : Finset (Lattice d)) (f : Lattice d → ℝ)
    (hn : ∀ u, 0 ≤ f u) (hz : ∀ u, u ∉ S → f u = 0) :
    ∑ x ∈ X, f (e x) ≤ ∑ u ∈ S, f u := by
  rw [← Finset.sum_image he.injOn]
  calc
    _ ≤ ∑ u ∈ X.image e ∪ S, f u :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left (fun u _ _ => hn u)
    _ = _ := (Finset.sum_subset Finset.subset_union_right (fun u _ hu => hz u hu)).symm

private lemma profile_correction_le (C : ℝ) (hC : 0 < C) (hR : 0 < R)
    (hbound : ∀ a z, ‖w a z‖ ≤ C) (X : Finset ↥A) (z : ↥A) :
    ‖(profileRotation P A R b w hb hw).correction X z‖ ≤
      (∑ u ∈ P.core, ∑ a, |P.q a u| * C) / R := by
  simp only [Trial.Rotation.correction, profileRotation, profileTurn, ← Finset.smul_sum,
    norm_smul, Real.norm_of_nonneg (inv_pos.mpr hR).le, div_eq_inv_mul]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_) (inv_pos.mpr hR).le
  let f (u : Lattice d) := ∑ a, |P.q a u| * C
  have hn (u : Lattice d) : 0 ≤ f u :=
    Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) hC.le
  have hz (u : Lattice d) (hu : u ∉ P.core) : f u = 0 := by
    have hq (a : Fin d.toNat) : P.q a u = 0 :=
      Classical.byContradiction fun h => hu (P.inside h)
    simp [f, hq]
  refine le_trans ?_ (sum_offsets_le X (fun x => z.val - x.val)
    (fun _ _ h => Subtype.ext (sub_right_inj.mp h)) P.core f hn hz)
  refine Finset.sum_le_sum fun x _ =>
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hbound a z) (abs_nonneg _)

private lemma profile_spin_fixed (hR : (∑ u ∈ P.core, ‖latticePoint u‖) ≤ R)
    (x : ↥A) (p : Spinor) (hx : b x = p)
    (hz : ∀ z : ↥A, dist (latticePoint x.val) (latticePoint z.val) ≤ R → ∀ a, w a z = 0)
    (X : Finset ↥A) :
    (profileRotation P A R b w hb hw).spin X x = p ∧
    (profileRotation P A R b w hb hw).spin (insert x X) =
      (profileRotation P A R b w hb hw).spin X := by
  have h0 : 0 ≤ R := (Finset.sum_nonneg fun _ _ => norm_nonneg _).trans hR
  have hc : (profileRotation P A R b w hb hw).correction X x = 0 := by
    have hx0 := hz x (by rwa [dist_self])
    simp [Trial.Rotation.correction, profileRotation, profileTurn, hx0]
  have ht (z : ↥A) : (profileRotation P A R b w hb hw).turn x z = 0 := by
    by_contra h
    have hu := profileTurn_mem_core P A R w x z h
    have he : latticePoint (z.val - x.val) = latticePoint z.val - latticePoint x.val := by
      ext i
      simp [latticePoint]
    have hd : dist (latticePoint x.val) (latticePoint z.val) ≤ R := by
      rw [dist_comm, dist_eq_norm, ← he]
      exact (Finset.single_le_sum (f := fun u => ‖latticePoint u‖)
        (fun _ _ => norm_nonneg _) hu).trans hR
    exact h (by simp [profileRotation, profileTurn, hz z hd])
  constructor
  · rw [Trial.Rotation.spin, hc, add_zero]
    change Trial.normalize (b x) = p
    rw [Trial.normalize, hb, inv_one, one_smul, hx]
  by_cases h : x ∈ X
  · rw [Finset.insert_eq_of_mem h]
  funext z
  rw [Trial.Rotation.spin, Trial.Rotation.spin, Trial.Rotation.inserted _ h, ht, zero_add]

/-- Uniform in the finite sample, the base field, the slopes and the configuration.
At a site with vanishing slopes in its R-neighborhood the spin is fixed and inserting
the site has no effect anywhere. -/
theorem profileRotation_localSmall (C : ℝ) (hC : 0 < C) :
    ∃ m : ℕ, ∃ M : ℝ, 0 < M ∧ ∃ R₀ : ℝ, 0 < R₀ ∧
      ∀ R : ℝ, R₀ ≤ R → ∀ (A : Finset (Lattice d)) (b : ↥A → Spinor)
        (w : Fin d.toNat → ↥A → Spinor) (hb : ∀ z, ‖b z‖ = 1)
        (hw : ∀ a z, ⟪b z, w a z⟫_ℂ = 0), (∀ a z, ‖w a z‖ ≤ C) →
        (profileRotation P A R b w hb hw).LocalSmall m (M / R) ∧
        ∀ (T : Set ↥A) (p : Spinor), (∀ x ∈ T, b x = p ∧
          ∀ z : ↥A, dist (latticePoint x.val) (latticePoint z.val) ≤ R → ∀ a, w a z = 0) →
          ∀ x ∈ T, ∀ X : Finset ↥A, (profileRotation P A R b w hb hw).spin X x = p ∧
            (profileRotation P A R b w hb hw).spin (insert x X) =
              (profileRotation P A R b w hb hw).spin X := by
  classical
  let M := max 1 (∑ u ∈ P.core, ∑ a, |P.q a u| * C)
  let D := ∑ u ∈ P.core, ‖latticePoint u‖
  have hM : 0 < M := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨P.core.card, M, hM, max M D, hM.trans_le (le_max_left _ _), ?_⟩
  intro R hR A b w hb hw hbound
  obtain ⟨hm, hd⟩ := max_le_iff.mp hR
  have hr := hM.trans_le hm
  refine ⟨⟨⟨⟨(div_pos hM hr).le, (div_le_one hr).mpr hm⟩, ?_, ?_⟩, ?_⟩, ?_⟩
  · intro X _ z
    exact (profile_correction_le P A R b w hb hw C hC hr hbound X z).trans
      (div_le_div_of_nonneg_right (le_max_right _ _) hr.le)
  · intro x
    refine Finset.card_le_card_of_injOn (fun z : ↥A => z.val - x.val) ?_ ?_
    · exact fun z hz => profileTurn_mem_core P A R w x z (Finset.mem_filter.mp hz).2
    exact fun _ _ _ _ he => Subtype.ext (sub_left_inj.mp he)
  · intro z
    refine Finset.card_le_card_of_injOn (fun x : ↥A => z.val - x.val) ?_ ?_
    · exact fun x hx => profileTurn_mem_core P A R w x z (Finset.mem_filter.mp hx).2
    exact fun _ _ _ _ he => Subtype.ext (sub_right_inj.mp he)
  intro T p hT x hx
  exact profile_spin_fixed P A R b w hb hw hd x p (hT x hx).1 (hT x hx).2

/-- At a common spin, neither exceptional argument of `turnDiff` occurs. -/
theorem profileTurn_sub (x y : ↥A) (c : Fin d.toNat) (hxy : y.val = x.val + Pi.single c 1)
    (z : ↥A) (hz : z ∈ Trial.common x y) :
    profileTurn P A R w y z - profileTurn P A R w x z =
      R⁻¹ • ∑ a, turnDiff P.q (z.val - x.val) c a • w a z := by
  obtain ⟨hzy, hz'⟩ := Finset.mem_erase.mp hz
  have h0 : z.val - x.val ≠ 0 :=
    fun h => (Finset.mem_erase.mp hz').1 (Subtype.ext (sub_eq_zero.mp h))
  have h1 : z.val - x.val ≠ Pi.single c 1 := by
    intro he
    apply hzy
    apply Subtype.ext
    rw [hxy, ← he, add_sub_cancel]
  have hy : z.val - y.val = z.val - x.val - Pi.single c 1 := by
    rw [hxy]
    abel
  simp only [profileTurn, hy, ← smul_sub, ← Finset.sum_sub_distrib, ← sub_smul,
    turnDiff, ite_eq_right (not_or.mpr ⟨h0, h1⟩)]

/-- In the frame sum, the extra sites outside the sample contribute nonnegative
terms. No size or support condition on the extension is needed. -/
theorem profileRotation_tail_le (x y : ↥A) (c : Fin d.toNat)
    (hxy : y.val = x.val + Pi.single c 1)
    (wExtension : Fin d.toNat → Lattice d → Spinor)
    (hext : ∀ a (z : ↥A), wExtension a z.val = w a z) :
    (profileRotation P A R b w hb hw).tail x y ≤
      (R⁻¹)^2 * ∑ u ∈ P.frame, ‖∑ a, turnDiff P.q u c a • wExtension a (x.val + u)‖^2 := by
  let f (u : Lattice d) := ‖∑ a, turnDiff P.q u c a • wExtension a (x.val + u)‖^2
  have hoff (u : Lattice d) (hu : u ∉ P.frame) : f u = 0 := by
    simp [f, P.diff_off hu]
  have hsum := sum_offsets_le (Trial.common x y) (fun z => z.val - x.val)
    (fun _ _ h => Subtype.ext (sub_left_inj.mp h)) P.frame f (fun _ => sq_nonneg _) hoff
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hsum (sq_nonneg R⁻¹))
  rw [Finset.mul_sum]
  apply le_of_eq
  refine Finset.sum_congr rfl fun z hz => ?_
  simp only [profileRotation, profileTurn_sub P A R w x y c hxy z hz,
    norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, f, add_sub_cancel, hext]

#print axioms profileTurn
#print axioms profileRotation
#print axioms profileRotation_localSmall
#print axioms profileTurn_sub
#print axioms profileRotation_tail_le

end OneDrop.Shell
