-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.LeafStates

@[expose] public section
noncomputable section
namespace OneDrop.LeafStates
open scoped Classical

/-- Keep a single good event when two errors are charged to a common
budget. Only the expectation on the support needs to be monotone. -/
theorem common_event {ι : Type} {mean : (ι → ℝ) → ℝ} {live : ι → Prop}
    (h : MeanOn mean live) (base good : ι → Prop)
    (err : ι → ℝ) {η ζ m : ℝ} (hm : 0 < m) (hη : η ≤ ζ/2)
    (hn : ∀ i, live i → 0 ≤ err i)
    (hb : 1 - η ≤ mean (fun i => if base i then (1:ℝ) else 0))
    (he : mean err ≤ m * (ζ/2))
    (hg : ∀ i, live i → base i → err i ≤ m → good i) :
    1 - ζ ≤ mean (fun i => if good i then (1:ℝ) else 0) := by
  let a (i) := if base i then (1:ℝ) else 0
  let b (i) := if good i then (1:ℝ) else 0
  have ht : mean (fun x => m * a x) ≤ mean (fun x => m * b x + err x) := by
    apply h.mono
    intro x hx
    have hp := hn x hx
    by_cases ha : base x
    · by_cases hsmall : err x ≤ m
      · simp [a,b,ha,hg x hx ha hsmall,hp]
      · have hb' : 0 ≤ m * b x := mul_nonneg hm.le (by unfold b; split <;> norm_num)
        simpa [a,ha] using (le_of_not_ge hsmall).trans (le_add_of_nonneg_left hb')
    · have hb' : 0 ≤ m * b x := mul_nonneg hm.le (by unfold b; split <;> norm_num)
      simpa [a,ha] using add_nonneg hb' hp
  rw [h.scale,h.add,h.scale] at ht
  change 1 - ζ ≤ mean b
  change 1 - η ≤ mean a at hb
  apply le_of_mul_le_mul_left _ hm
  linarith only [ht,he,mul_le_mul_of_nonneg_left hb hm.le,
    mul_le_mul_of_nonneg_left hη hm.le]

end OneDrop.LeafStates
#print axioms OneDrop.LeafStates.common_event
