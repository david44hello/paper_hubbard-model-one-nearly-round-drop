-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.Regular
public import OneDrop.ReserveMask
public import OneDrop.RowFamily
public import OneDrop.MaskBounds

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OneDrop.Transfer

open MeasureTheory HubbardCoexistence
open HubbardRegion (Space Spinor Direction axis H1 whole weakPartial_of_C1 pauliProject)
open OneDrop.SmoothShift (dir dir_smoothness dir_compact)
open scoped ContDiff

variable {d : Dim} {ι : Type} [Fintype ι] {G : Space d → Bundle ι} {ε : ℝ}

/-- Coordinate evaluation commutes with the classical derivative, so the
columns have exactly the weak derivatives specified in the row frame. -/
theorem col_h1 (hG : ContDiff ℝ ∞ G) (hc : HasCompactSupport G) (j : ι) :
    H1 (whole d) (col G j) (fun a => col (dir G a) j) := by
  let ev : Bundle ι →L[ℝ] Spinor := PiLp.proj 2 (fun _ : ι => Spinor) j
  have hs : ContDiff ℝ 1 (col G j) := ev.contDiff.comp (hG.of_le (by simp))
  have hL : MemLp G 2 volume := hG.continuous.memLp_of_hasCompactSupport hc
  refine ⟨ev.comp_memLp' hL, fun a => ?_⟩
  have hd : MemLp (dir G a) 2 volume :=
    (dir_smoothness hG a).continuous.memLp_of_hasCompactSupport (dir_compact hc a)
  refine ⟨ev.comp_memLp' hd, ?_⟩
  have he : col (dir G a) j = fun x => fderiv ℝ (col G j) x (axis (d := d) a) := by
    funext x
    change ev (fderiv ℝ G x (axis a)) = fderiv ℝ (ev ∘ G) x (axis a)
    rw [(ev.hasFDerivAt.comp x (hG.differentiable (by simp) x).hasFDerivAt).fderiv]
    rfl
  change HubbardRegion.WeakPartial (axis a) (col G j) (col (dir G a) j)
  rw [he]
  exact weakPartial_of_C1 _ hs

theorem rowFrame_sobolev (hG : ContDiff ℝ ∞ G) (hc : HasCompactSupport G)
    (n : Space d → Direction) : (rowFrame G n).Sobolev :=
  RowFamily.sobolev (v := col G) (w := fun j a => col (dir G a) j) (col_h1 hG hc) n

/-- Positive row density detects precisely the nonzero bundles. -/
theorem rowFrame_occupied_eq_support (G : Space d → Bundle ι) (n : Space d → Direction) :
    (rowFrame G n).occupied = Function.support G := by
  ext x
  change 0 < (rowFrame G n).rho x ↔ G x ≠ 0
  rw [rowFrame, RowFamily.rho_eq]
  change 0 < ∑ j, ‖G x j‖ ^ 2 ↔ G x ≠ 0
  rw [← bundle_norm_sq, sq_pos_iff, norm_ne_zero_iff]

theorem rowFrame_compact (hc : HasCompactSupport G) (n : Space d → Direction) :
    ∃ R : ℝ, ∀ᵐ x ∂volume, x ∈ (rowFrame G n).occupied → ‖x‖ ≤ R := by
  obtain ⟨R, hR⟩ := hc.exists_bound_of_continuousOn continuousOn_id
  rw [rowFrame_occupied_eq_support]
  exact ⟨R, Filter.Eventually.of_forall fun x hx => hR x (subset_tsupport G hx)⟩

/-- Both rules hold for every radius, including zero, and every fallback direction. -/
theorem maskApply_zero_and_direction (hε : ε ∈ Set.Ioc (0 : ℝ) (1 / 10))
    (r : ℝ) (v : Bundle ι) (p₀ : Direction) :
    (v = 0 → maskApply ε r v v = 0) ∧
    ((∀ j, pauliProject p₀ (v j) = v j) → direction ε r v p₀ = p₀) := by
  refine ⟨fun hv => ?_, direction_eq_of_fixed hε⟩
  apply norm_le_zero_iff.mp
  exact (norm_maskApply_le hε r v v).trans_eq (norm_eq_zero.mpr hv)

#print axioms col_h1
#print axioms rowFrame_sobolev
#print axioms rowFrame_occupied_eq_support
#print axioms rowFrame_compact
#print axioms maskApply_zero_and_direction

end OneDrop.Transfer
