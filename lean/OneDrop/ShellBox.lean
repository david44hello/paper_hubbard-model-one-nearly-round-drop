-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.Shell

@[expose] public section
noncomputable section

namespace OneDrop.Shell

open HubbardCoexistence HubbardFerro
open HubbardRegion (Space Lattice)
open scoped Classical

variable {d : Dim} {R : ℝ} {O : Set (Space d)} {A : Finset (Lattice d)} {L : ℕ}

/-- The two descriptions use the same closed cubes, including their faces. -/
theorem gridUnion_eq_region (a : Parameters d) (s : Drop d) :
    Cut.gridUnion d a.c s.origin s.cubes = region a s := by
  ext x
  simp only [Cut.gridUnion, region, closedCell, Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]

/-- The finite witness represents exactly the lattice part in the cut problem. -/
theorem IsOmega.latticePart_eq (hA : IsOmega R O A) :
    Cut.latticePart d R O = (A : Set (Lattice d)) := by
  ext x
  have he : scaledPoint R x =
      WithLp.toLp 2 (fun j : Fin d.toNat => (x j : ℝ) / R) := by
    ext j
    simp [scaledPoint, latticePoint, div_eq_mul_inv, mul_comm]
  simpa only [Cut.latticePart, Set.mem_ofPred_eq, Finset.mem_coe, he] using (hA x).symm

/-- The distance to the open body controls the norm even when there is
no closest point in the body. -/
private lemma norm_le_of_enclosure {a : Parameters d} {r ζ B : ℝ} {s : Drop d}
    (hB : RoundDrop.Faces.body a.W.ν a.W.r ⊆ Metric.closedBall 0 B)
    (hr : 0 < r) (hs : SmoothAt ζ a r s) {x : Space d} (hx : x ∈ region a s) :
    ‖x‖ ≤ a.D + r * B := by
  have hne : (body a r).Nonempty := by
    refine ⟨0, fun k => ?_⟩
    rw [inner_zero_left]
    exact mul_pos hr a.W.pos
  apply sub_le_iff_le_add.mp
  refine le_trans ?_ (hs.enclosure x hx)
  apply (Metric.le_infDist hne).mpr
  intro y hy
  have hyB := mem_closedBall_zero_iff.mp (RoundDrop.Faces.body_radius hr hB hy)
  have hxy := dist_triangle x y 0
  rw [dist_zero_right, dist_zero_right] at hxy
  exact sub_le_iff_le_add.mpr (hxy.trans (add_le_add_right hyB _))

/-- A single box constant works for every smooth drop with these parameters,
uniformly in the tolerance, dilation and lattice scale. -/
theorem omega_bounds (d : Dim) (a : Parameters d) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {r R ζ : ℝ} {s : Drop d} {A : Finset (Lattice d)},
      1 ≤ r → 1 ≤ R → SmoothAt ζ a r s → IsOmega R (region a s) A →
      (padding A : ℝ) ≤ C * r * R := by
  obtain ⟨B, hB⟩ := a.W.bounded.subset_closedBall 0
  let C := max 1 (a.D + B)
  have hC : 1 ≤ C := le_max_left _ _
  refine ⟨C, hC, ?_⟩
  intro r R ζ s A hr hR hs hA
  have hr' := zero_lt_one.trans_le hr
  have hR' := zero_lt_one.trans_le hR
  have hC' := zero_lt_one.trans_le hC
  suffices hpad : padding A ≤ ⌊C * r * R⌋₊ from
    (Nat.cast_le.mpr hpad).trans (Nat.floor_le (by positivity))
  refine Finset.sup_le fun x hx => Finset.sup_le fun j _ => Nat.le_floor ?_
  have hx' := norm_le_of_enclosure hB hr' hs ((hA x).mp hx)
  have hnorm : ‖scaledPoint R x‖ ≤ C * r := calc
    _ ≤ a.D + r * B := hx'
    _ ≤ a.D * r + r * B :=
      add_le_add_left (le_mul_of_one_le_right a.depth_pos.le hr) _
    _ = (a.D + B) * r := by ring
    _ ≤ C * r := mul_le_mul_of_nonneg_right (le_max_right _ _) hr'.le
  rw [scaledPoint, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hR').le,
    inv_mul_le_iff₀ hR', mul_comm R] at hnorm
  rw [← Int.cast_natCast, ← Int.abs_eq_natAbs, Int.cast_abs, ← Real.norm_eq_abs]
  exact (PiLp.norm_apply_le (latticePoint x) j).trans hnorm

private lemma coord_le_padding {x : Lattice d} (hx : x ∈ A) (j : Fin d.toNat) :
    |x j| ≤ (padding A : ℤ) := by
  rw [Int.abs_eq_natAbs]
  exact Int.ofNat_le.mpr
    ((Finset.le_sup (f := fun i => (x i).natAbs) (Finset.mem_univ j)).trans
      (Finset.le_sup (f := fun y : Lattice d => Finset.univ.sup fun i => (y i).natAbs) hx))

/-- The full coordinate spread is at most twice the padding. -/
theorem fits_of_padding (hL : 2 * padding A + Cut.s₀ d < L) :
    Cut.fits d L (A : Set (Lattice d)) := by
  intro x hx y hy j
  have hxy := (abs_sub (x j) (y j)).trans
    (add_le_add (coord_le_padding hx j) (coord_le_padding hy j))
  omega

theorem IsOmega.fits (hA : IsOmega R O A) (hL : 2 * padding A + Cut.s₀ d < L) :
    Cut.fits d L (Cut.latticePart d R O) := by
  rw [hA.latticePart_eq]
  exact fits_of_padding hL

private lemma dist_step (x : Lattice d) (i : Fin d.toNat) :
    dist (latticePoint x) (latticePoint (x + Pi.single i 1)) = 1 := by
  have he : latticePoint (x + Pi.single i 1) =
      latticePoint x + EuclideanSpace.single i (1 : ℝ) := by
    ext j
    by_cases h : j = i <;> simp [latticePoint, EuclideanSpace.single, h]
  rw [he, dist_self_add_right]
  simp

variable [NeZero L]

/-- Lift either orientation of a torus edge starting at the specified
integer representative. The endpoint can cross the periodic seam. -/
private lemma lift_step {x : Lattice d} {y : FixedU.V d L}
    (h : (torusGraph d.toNat L).Adj (FixedU.place (d := d) 0 x) y) :
    ∃ z : Lattice d, FixedU.place (d := d) 0 z = y ∧
      dist (latticePoint x) (latticePoint z) = 1 := by
  obtain ⟨_, i, hi⟩ := h
  have step := FixedU.BeforeCut.place_unit (d := d) (0 : FixedU.V d L)
  rcases hi with hp | hm
  · exact ⟨x + Pi.single i 1, (step x i).trans hp.symm, dist_step x i⟩
  · let z : Lattice d := x - Pi.single i 1
    have hz : z + Pi.single i 1 = x := sub_add_cancel _ _
    have he := step z i
    rw [hz, hm] at he
    have hd := dist_step z i
    rw [hz, dist_comm] at hd
    exact ⟨z, (add_right_cancel he).symm, hd⟩

/-- An outgoing bond witnesses a missing lattice neighbor. This direction
does not require injectivity of the placement. -/
theorem nearComplement_of_mem_rim (x : ↥A)
    (hx : FixedU.place (d := d) (L := L) 0 x.val ∈
      WeakExchange.rim d (Cut.embedded d L (A : Set (Lattice d)))) :
    nearComplement A 1 x := by
  obtain ⟨⟨u, y⟩, huy, he⟩ := Finset.mem_image.mp hx
  change u = FixedU.place (d := d) (L := L) 0 x.val at he
  subst u
  obtain ⟨hmem, hadj⟩ := Finset.mem_filter.mp huy
  have hy := Finset.mem_compl.mp (Finset.mem_product.mp hmem).2
  obtain ⟨z, hz, hd⟩ := lift_step (d := d) (x := x.val) hadj
  refine ⟨z, fun hzA => hy ?_, hd.le⟩
  simp only [Cut.embedded, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨z, hzA, hz⟩

theorem IsOmega.nearComplement_of_mem_rim (hA : IsOmega R O A) (x : ↥A)
    (hx : FixedU.place (d := d) (L := L) 0 x.val ∈
      WeakExchange.rim d (Cut.embedded d L (Cut.latticePart d R O))) :
    nearComplement A 1 x := by
  rw [hA.latticePart_eq] at hx
  exact Shell.nearComplement_of_mem_rim x hx

#print axioms gridUnion_eq_region
#print axioms IsOmega.latticePart_eq
#print axioms omega_bounds
#print axioms fits_of_padding
#print axioms IsOmega.fits
#print axioms nearComplement_of_mem_rim
#print axioms IsOmega.nearComplement_of_mem_rim

end OneDrop.Shell
