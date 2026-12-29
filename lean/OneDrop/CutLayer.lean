-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.Core
public import RoundDrop.FacesBound

@[expose] public section
noncomputable section

namespace OneDrop.Shell

open HubbardCoexistence MeasureTheory Filter
open HubbardRegion (Space Spinor)
open RoundDrop (Layer Orbitals Wave)
open scoped Classical InnerProductSpace

variable {d : Dim} {c : Layer d} {φ : Space d → ℝ}

/-- Restrict the sea amplitude while retaining the core and its spin data. -/
def restrictedLayer (c : Layer d) (φ : Space d → ℝ) : Layer d :=
  { c with ψ := fun x => c.ψ x * φ x }

theorem restrictedLayer_hasCompactSupport (hcψ : HasCompactSupport c.ψ) (φ : Space d → ℝ) :
    HasCompactSupport (restrictedLayer c φ).ψ :=
  hcψ.mul_right

theorem restrictedLayer_psi_eq_min (hc : c.Valid) (hr : ∀ x, φ x ∈ Set.Icc (0 : ℝ) 1)
    (hφ2 : ∀ x, φ x ≠ 1 → c.ψ x = 1) (x : Space d) :
    (restrictedLayer c φ).ψ x = min (c.ψ x) (φ x) := by
  change c.ψ x * φ x = _
  by_cases h : φ x = 1
  · rw [h, mul_one, min_eq_left (hc.range x).2]
  rw [hφ2 x h, one_mul, min_eq_right (hr x).2]

/-- Alignment forces every orbital of positive weight to vanish off the occupied set. -/
theorem core_gammaForm_eq_on_occupied {u : Orbitals d} (hu : u.IsState)
    {v w : Space d → Spinor} (he : ∀ᵐ x ∂volume, x ∈ u.occupied → v x = w x) :
    u.gammaForm v = u.gammaForm w := by
  refine tsum_congr fun i => ?_
  rcases (hu.weights i).1.eq_or_lt with hz | hp
  · simp [← hz]
  congr 3
  apply integral_congr_ae
  filter_upwards [hu.aligned i hp, he] with x ha hx
  by_cases ho : x ∈ u.occupied
  · rw [hx ho]
  have hz : u.G i x = 0 := by simpa [Orbitals.P, ho] using ha.symm
  simp [hz]

private lemma cutLayer_mem (hφ : LipschitzWith 1 φ) (hr : ∀ x, φ x ∈ Set.Icc (0 : ℝ) 1)
    {v : Space d → Spinor} (hv : MemLp v 2 volume) :
    MemLp (fun x => φ x • v x) 2 volume := by
  refine hv.mono (hφ.continuous.aestronglyMeasurable.smul hv.aestronglyMeasurable) ?_
  filter_upwards with x
  rw [norm_smul, Real.norm_of_nonneg (hr x).1]
  exact mul_le_of_le_one_left (norm_nonneg _) (hr x).2

/-- Test the original dominance inequality on the cut wave. Wherever the cutoff
changes the wave, the original sea has amplitude one and leaves zero allowance. -/
theorem restrictedLayer_valid (hc : c.Valid) (hφ : LipschitzWith 1 φ)
    (hr : ∀ x, φ x ∈ Set.Icc (0 : ℝ) 1)
    (hφ1 : ∀ᵐ x ∂volume, x ∈ c.core.occupied → φ x = 1)
    (hφ2 : ∀ x, φ x ≠ 1 → c.ψ x = 1) :
    (restrictedLayer c φ).Valid := by
  obtain ⟨K, hK⟩ := hc.lip
  have hmin := restrictedLayer_psi_eq_min hc hr hφ2
  have hl : LipschitzWith (K + 1) (restrictedLayer c φ).ψ := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [hmin x, hmin y, NNReal.coe_add, add_mul]
    exact (dist_triangle _ (min (c.ψ y) (φ x)) _).trans
      (add_le_add ((hK.min_const (φ x)).dist_le_mul x y)
        ((hφ.const_min (c.ψ y)).dist_le_mul x y))
  have hr' (x) : (restrictedLayer c φ).ψ x ∈ Set.Icc (0 : ℝ) 1 := by
    rw [hmin x]
    exact ⟨le_min (hc.range x).1 (hr x).1, (min_le_left _ _).trans (hc.range x).2⟩
  refine ⟨hc.state, hc.unit, ⟨_, hl⟩, hr', ?_, ?_⟩
  · filter_upwards [hc.overlap] with x hx
    intro ho hn
    exact hx ho (left_ne_zero_of_mul hn)
  intro v hv
  have hm := cutLayer_mem hφ hr hv
  have he : c.core.gammaForm v = c.core.gammaForm (fun x => φ x • v x) := by
    apply core_gammaForm_eq_on_occupied hc.state
    filter_upwards [hφ1] with x hx ho
    rw [hx ho, one_smul]
  refine he.le.trans ((hc.bound _ hm).trans ?_)
  refine integral_mono (RoundDrop.Faces.allowance_int hc.state hc.unit hK.continuous hc.range hm)
    (RoundDrop.Faces.allowance_int (c := restrictedLayer c φ) hc.state hc.unit
      hl.continuous hr' hv) ?_
  intro x
  by_cases h : φ x = 1
  · simp [RoundDrop.Faces.layer_projection, restrictedLayer, h]
  simp only [hφ2 x h, one_pow, sub_self, zero_mul]
  exact mul_nonneg (sub_nonneg.mpr (pow_le_one₀ (hr' x).1 (hr' x).2)) (sq_nonneg _)

/-- The restricted quadratic form is the original form tested on the cut wave,
so the original contraction gives the local, weighted norm bound. -/
theorem restrictedLayer_gammaForm (hc : c.Valid) (hφ : LipschitzWith 1 φ)
    (hr : ∀ x, φ x ∈ Set.Icc (0 : ℝ) 1)
    (hφ1 : ∀ᵐ x ∂volume, x ∈ c.core.occupied → φ x = 1)
    (hφ2 : ∀ x, φ x ≠ 1 → c.ψ x = 1) (v : Wave d) :
    let hc' := restrictedLayer_valid hc hφ hr hφ1 hφ2
    ∃ hmem : MemLp (fun x => φ x • v x) 2 volume,
      (restrictedLayer c φ).gammaForm v (hc'.cut v) =
          c.gammaForm (hmem.toLp _) (hc.cut _) ∧
      (restrictedLayer c φ).gammaForm v (hc'.cut v) ≤ ∫ x, φ x ^ 2 * ‖v x‖ ^ 2 := by
  intro hc'
  have hmem := cutLayer_mem hφ hr (Lp.memLp v)
  let w : Wave d := hmem.toLp _
  have hw : (w : Space d → Spinor) =ᵐ[volume] fun x => φ x • v x := hmem.coeFn_toLp
  have hcore : c.core.gammaForm v = c.core.gammaForm w := by
    apply core_gammaForm_eq_on_occupied hc.state
    filter_upwards [hw, hφ1] with x hx h1 ho
    rw [hx, h1 ho, one_smul]
  have hsea : (hc'.cut v).toLp _ = (hc.cut w).toLp _ := by
    apply Lp.ext
    filter_upwards [(hc'.cut v).coeFn_toLp, (hc.cut w).coeFn_toLp, hw] with x ha hb hx
    rw [ha, hb, hx, restrictedLayer, mul_smul]
  have he : (restrictedLayer c φ).gammaForm v (hc'.cut v) = c.gammaForm w (hc.cut w) := by
    unfold Layer.gammaForm
    rw [hsea, ← hcore]
    rfl
  refine ⟨hmem, he, he.le.trans ((RoundDrop.Faces.contraction hc w).2.trans_eq ?_)⟩
  rw [RoundDrop.wave_norm hw]
  simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]

#print axioms restrictedLayer_hasCompactSupport
#print axioms restrictedLayer_psi_eq_min
#print axioms core_gammaForm_eq_on_occupied
#print axioms restrictedLayer_valid
#print axioms restrictedLayer_gammaForm

end OneDrop.Shell
