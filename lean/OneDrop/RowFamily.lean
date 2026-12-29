-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.SpliceRealize

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OneDrop.RowFamily

open HubbardCoexistence HubbardRegion MeasureTheory RoundDrop.Splice
open scoped Classical InnerProductSpace

variable {d : Dim} {ι : Type} [Fintype ι]

/-- Insert a spinor as column i of a linear map on the coefficient space. -/
def column (i : ι) : Spinor →L[ℂ] Row (EuclideanSpace ℂ ι) :=
  ContinuousLinearMap.smulRightL ℂ (EuclideanSpace ℂ ι) Spinor (EuclideanSpace.proj i)

def row (u : ι → Spinor) : Row (EuclideanSpace ℂ ι) := ∑ i, column i (u i)

lemma row_apply (u : ι → Spinor) (c : EuclideanSpace ℂ ι) :
    row u c = ∑ i, c i • u i := by
  rw [row, sum_apply]
  rfl

lemma row_single [DecidableEq ι] (u : ι → Spinor) (i : ι) :
    row u (EuclideanSpace.single i 1) = u i := by
  rw [row_apply, Finset.sum_eq_single i]
  · simp [EuclideanSpace.single]
  · intro j _ hj
    simp [EuclideanSpace.single, hj]
  · simp

private lemma coord_sq [DecidableEq ι] (c : EuclideanSpace ℂ ι) :
    ‖c‖ ^ 2 = ∑ i, ‖⟪EuclideanSpace.single i 1, c⟫_ℂ‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, EuclideanSpace.inner_single_left, map_one, one_mul]

/-- Compute the squared row norm by summing the two spin coordinates in each column. -/
lemma sq_eq [DecidableEq ι] (A : Row (EuclideanSpace ℂ ι)) :
    RoundDrop.Splice.sq A = ∑ i, ‖A (EuclideanSpace.single i 1)‖ ^ 2 := by
  unfold RoundDrop.Splice.sq
  simp_rw [coord_sq (ι := ι), ContinuousLinearMap.adjoint_inner_right,
    EuclideanSpace.inner_single_right, one_mul, RCLike.norm_conj]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => (EuclideanSpace.norm_sq_eq _).symm

lemma costSq_eq (d : Dim) (P : Line) (u : ι → Spinor) :
    costSq d P (row u) = ∑ i, (‖P (u i)‖ ^ 2 + alpha d * ‖u i - P (u i)‖ ^ 2) := by
  simp only [costSq, sq_eq, ContinuousLinearMap.comp_apply, sub_apply,
    row_single, Finset.mul_sum, Finset.sum_add_distrib]

variable (v : ι → Space d → Spinor) (w : ι → Fin d.toNat → Space d → Spinor)
  (n : Space d → Direction)

/-- The original finite family and its specified derivatives, with no choice of basis
depending on x and no change of representatives. -/
def frame : Frame d (EuclideanSpace ℂ ι) where
  A x := row fun i => v i x
  D a x := row fun i => w i a x
  n := n

lemma frame_A (x : Space d) (c : EuclideanSpace ℂ ι) :
    (frame v w n).A x c = ∑ i, c i • v i x := row_apply _ _

lemma frame_D (a : Fin d.toNat) (x : Space d) (c : EuclideanSpace ℂ ι) :
    (frame v w n).D a x c = ∑ i, c i • w i a x := row_apply _ _

lemma frame_n : (frame v w n).n = n := rfl

theorem rho_eq (x : Space d) :
    (frame v w n).rho x = ∑ i, ‖v i x‖ ^ 2 := by
  simp only [Frame.rho, frame, sq_eq, row_single]

/-- The cost with the specified line, including at points of zero density. -/
theorem cost_eq (x : Space d) :
    (∑ a, costSq d (line (n x)) ((frame v w n).D a x)) =
      ∑ a, ∑ i, (‖pauliProject (n x) (w i a x)‖ ^ 2 +
        alpha d * ‖w i a x - pauliProject (n x) (w i a x)‖ ^ 2) :=
  Finset.sum_congr rfl fun a _ => costSq_eq d (line (n x)) (fun i => w i a x)

variable {v w n}

lemma row_memLp (hv : ∀ i, MemLp (v i) 2 volume) :
    MemLp (fun x => row (fun i => v i x)) 2 volume :=
  memLp_finsetSum Finset.univ (f := fun i x => column i (v i x))
    (fun i _ => (column i).comp_memLp' (hv i))

/-- Reindex only inside the finite H¹ combination lemma. -/
theorem sobolev (h : ∀ i, H1 (whole d) (v i) (w i)) (n : Space d → Direction) :
    (frame v w n).Sobolev := by
  refine ⟨row_memLp (v := v) (fun i => (h i).1),
    fun a => row_memLp (v := fun i => w i a) (fun i => ((h i).2 a).1), ?_⟩
  intro c
  let e := (Fintype.equivFin ι).symm
  let G : HubbardRegion.Field d (Space d) (Fintype.card ι) :=
    ⟨fun j => v (e j), fun j => w (e j)⟩
  have hG : SobolevTuple (whole d) G := fun j => h (e j)
  convert Ortho.h1_mix hG (fun j => c (e j)) using 1
  · funext x
    rw [frame_A]
    exact (e.sum_comp (fun i => c i • v i x)).symm
  · funext a x
    rw [frame_D]
    exact (e.sum_comp (fun i => c i • w i a x)).symm

/-- Each coordinate is the original column tested against the wave. -/
theorem response_apply (w : ι → Fin d.toNat → Space d → Spinor) (n : Space d → Direction)
    (hv : ∀ i, MemLp (v i) 2 volume) {f : Space d → Spinor} (hf : MemLp f 2 volume) (i : ι) :
    response (frame v w n).A f i = ∫ x, ⟪v i x, f x⟫_ℂ := by
  have hA : MemLp (frame v w n).A 2 volume := row_memLp hv
  simpa only [EuclideanSpace.inner_single_left, map_one, one_mul, frame, row_single] using
    response_pair hA hf (EuclideanSpace.single i 1)

theorem response_sq (w : ι → Fin d.toNat → Space d → Spinor) (n : Space d → Direction)
    (hv : ∀ i, MemLp (v i) 2 volume) {f : Space d → Spinor} (hf : MemLp f 2 volume) :
    ‖response (frame v w n).A f‖ ^ 2 = ∑ i, ‖∫ x, ⟪v i x, f x⟫_ℂ‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp_rw [response_apply w n hv hf]

theorem aligned (w : ι → Fin d.toNat → Space d → Spinor) {x : Space d}
    (h : ∀ i, pauliProject (n x) (v i x) = v i x) (c : EuclideanSpace ℂ ι) :
    line (n x) ((frame v w n).A x c) = (frame v w n).A x c := by
  have fix (i : ι) : line (n x) (v i x) = v i x := h i
  simp only [frame_A, map_sum, map_smul, fix]

theorem aligned_ae (w : ι → Fin d.toNat → Space d → Spinor)
    (h : ∀ i, ∀ᵐ x ∂volume, pauliProject (n x) (v i x) = v i x) :
    ∀ᵐ x ∂volume, ∀ c, line (n x) ((frame v w n).A x c) = (frame v w n).A x c := by
  filter_upwards [ae_all_iff.mpr h] with x hx
  exact aligned w hx

/-- Alignment also holds for the frame's projection, which is zero off the occupied set. -/
theorem projected (w : ι → Fin d.toNat → Space d → Spinor) {x : Space d}
    (h : ∀ i, pauliProject (n x) (v i x) = v i x) (c : EuclideanSpace ℂ ι) :
    (frame v w n).P x ((frame v w n).A x c) = (frame v w n).A x c := by
  rw [Frame.P]
  split
  · exact aligned w h c
  · rename_i hx
    change ¬ 0 < (frame v w n).rho x at hx
    rw [rho_eq] at hx
    have hz : ∀ i, v i x = 0 := by
      intro i
      by_contra hi
      exact hx ((sq_pos_of_pos (norm_pos_iff.mpr hi)).trans_le
        (Finset.single_le_sum (f := fun j => ‖v j x‖ ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ i)))
    simp [frame_A, hz]

end OneDrop.RowFamily

#print axioms OneDrop.RowFamily.sobolev
#print axioms OneDrop.RowFamily.rho_eq
#print axioms OneDrop.RowFamily.response_apply
#print axioms OneDrop.RowFamily.response_sq
#print axioms OneDrop.RowFamily.cost_eq
#print axioms OneDrop.RowFamily.aligned
#print axioms OneDrop.RowFamily.aligned_ae
#print axioms OneDrop.RowFamily.projected
