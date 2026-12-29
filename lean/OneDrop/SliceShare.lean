-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.SlicedBox
public import OneDrop.PackedSlope
public import OneDrop.CubePayMean
public import OneDrop.BorderPrice
public import OneDrop.TileAbs
import Mathlib

@[expose] public section
noncomputable section
namespace OneDrop.Patchwork

open Filter Topology HubbardCoexistence HubbardFerro FixedU ExactHubbard
open WeakExchange (cube boundary)
open FromZero.Patch (box localShare Definite run_definite)
open scoped Classical

variable {d : Dim} {L q : ℕ} [NeZero L] [NeZero q]
    {U ε B c b W δ ν C P : ℝ} {f : Ensemble d L} {t : V d q} {z : V d L} {h : ℕ}

lemma cube_volume (hq : q ≤ L) (U : ℝ) (z : V d L) :
    regionVol (d := d) U (cube q z) = ((q:ℝ) / polaronR d U)^d.toNat := by
  rw [regionVol,WeakExchange.Paths.card_cube_eq hq,Nat.cast_pow,div_pow]

lemma boundary_small (hu : 0 < U) (hq : q ≤ L) (hB : 0 ≤ B) (z : V d L) :
    polaronR d U ^ 2 * (B / U * (boundary d L (cube q z)).card) ≤
      B * d.toNat / q * regionVol (d := d) U (cube q z) := by
  have hc := Nat.mul_le_mul_right q (boundary_cube_card_le (d := d) q z)
  rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel (WeakExchange.Whitney.dim_toNat_pos d),
    ← WeakExchange.Whitney.cube_card (d := d) hq z] at hc
  have he := Join.scaled_volume d hu ((boundary d L (cube q z)).card:ℝ)
  have hh : ((boundary d L (cube q z)).card:ℝ) ≤
      2 * d.toNat / (q:ℝ) * (cube q z).card := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (Nat.cast_pos.mpr (NeZero.pos q))]
    exact_mod_cast hc
  have hr := HubbardSurface.polaronR_pos d hu
  have hp := div_le_div_of_nonneg_right hh (pow_pos hr d.toNat).le
  rw [exchangeJ] at he
  rw [regionVol]
  have h₀ := div_nonneg (Nat.cast_nonneg (α := ℝ) (boundary d L (cube q z)).card)
    (pow_pos hr d.toNat).le
  simp only [div_eq_mul_inv] at hp he h₀ ⊢
  linarith only [congrArg (fun x => B*x) he,mul_le_mul_of_nonneg_left hp hB,mul_nonneg hB h₀]

set_option maxHeartbeats 1000000 in
theorem slice_share (hu : 160 ≤ U) (hB : 0 < B) (hR : 1 ≤ polaronR d U)
    (hl : upperSide L) (p : q ∣ L) (hq : 4 ≤ q) (hqL : q+2 ≤ L)
    (ht : Cut.LocalTrial d U B)
    (hZ : (Shell.potential d U hl.2).good U 8300 ε (Cut.s₀ d)) (he : ε ≤ 1)
    (hc : 0 < c) (hz : z ∈ starts p t) (hf : ∀ i, Definite (f.v i))
    (hcost : ∀ m ≤ 2*(cube q z).card,
      c * max (((cube q z).card:ℝ) - m - b) 0 ≤
        Cut.costPart d U (cube q z) m + W * regionVol (d := d) U (cube q z)) :
    let g := clear p (polaronR d U) t f
    let Q := cube q z
    c * overPay g Q b ≤
      (∑ x ∈ Q, localShare (Shell.potential d U hl.2) U (Cut.m₀ d U) g x) +
      (W + (borderPrice d + B*d.toNat)/q)*regionVol (d := d) U Q := by
  intro g Q
  have hp : 0 < U := by linarith only [hu]
  have hr (i) (x) (hx : x ∈ WeakExchange.rim d Q) :
      chargeOp (d := d) {x} (g.v i) = 0 := by
    have hh := gap_le_one_of_mem_cube_border p hq hz (Finset.mem_union_left _ hx)
    have h₁ : (MeanMask.gap t (project p x) : ℝ) ≤ 1 := by exact_mod_cast hh
    obtain ⟨ha,hb⟩ := clear_site p f (HubbardSurface.polaronR_pos d hp) (h₁.trans hR) i
    rw [chargeOp,localVacancies,localDoublons,Finset.sum_singleton,Finset.sum_singleton,
      LinearMap.sub_apply]
    exact sub_eq_zero.mpr (ha.trans hb.symm)
  have h₁ := sliced_box d hp hB ht hl hZ Q hc hcost g (run_definite _ _ _ hf) hr
  have h₂ := box_clear_cube_le p hq hqL hz hZ he hu hR (Shell.m₀ d U) f
  have h₃ := boundary_small hp (by omega : q ≤ L) hB.le z
  refine h₁.trans ((add_le_add (add_le_add h₂ h₃) le_rfl).trans_eq ?_)
  change _ = (∑ x ∈ Q, localShare (Shell.potential d U hl.2) U (Shell.m₀ d U) g x) + _
  dsimp only [Q,g]
  ring

end OneDrop.Patchwork
#print axioms OneDrop.Patchwork.slice_share
