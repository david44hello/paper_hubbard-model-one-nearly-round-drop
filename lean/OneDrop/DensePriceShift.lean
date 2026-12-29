-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.LocalFee
public import OneDrop.DenseDefs
public import FromZero.EdgePayment
public import FromZero.DenseCharge
public import ExactHubbard.RunRecord
import Mathlib

@[expose] public section
noncomputable section
namespace OneDrop.Boundary
open HubbardCoexistence HubbardFerro FixedU WeakExchange ExactHubbard
open FromZero FromZero.Patch FromZero.Leaf FromZero.Labels OneDrop.Torus
open scoped Classical

variable {d : Dim} {L h r : ℕ} [NeZero L] {G : Layout d L} {Z : Potential d L}
    {ψ : Vec d L} {s : G.Record} {U b c A B z : ℝ}

/-! The full region in O, part (3) of the proof of (l:eq:bound2).
We compare the two prices before choosing a region from the law. -/

private lemma filled_dense_charge {I : Region d L} (hi : NearDense G s r I)
    (hr : 10 ≤ r) (hn : ‖ψ‖ = 1) (u : Draw d G.q) :
    (filled (voidSide G s u) (pureState (d := d) ψ hn)).avg (chargeOp I) =
      expect (chargeOp (d := d) I) ψ := by
  have hsub : I ⊆ (voidSide G s u)ᶜ := fun _ hx =>
    Finset.mem_compl.mpr (Finset.disjoint_left.mp (void_gap hi hr u).disjoint hx)
  refine (filled_same _ _ I hsub _ ?_).trans (pure_avg hn _)
  unfold chargeOp localVacancies localDoublons
  exact .sub
    (.finset_sum _ _ fun x hx => .mono (Finset.singleton_subset_iff.mpr hx) (empty_local x))
    (.finset_sum _ _ fun x hx => .mono (Finset.singleton_subset_iff.mpr hx) (double_local x))

/-- Average the slope identity on the support of the law. The pressure only
needs an upper bound since the region volume is nonnegative. -/
private lemma mean_shift_cost {C E : ℝ} (hu : 0 < U) (hg : standard G U)
    (hb : b ∈ Set.Ioo (0:ℝ) (1/8)) (hs : s ∈ leaves G) (hh : h ≤ torusSites d L)
    (hψ : ψ ∈ sectorH d L h) (hn : ‖ψ‖ = 1) (hsup : Supported G U b c s ψ)
    (hr : 10 ≤ r) (π : Law (Region d L)) (hπ : ∀ I, 0 < π.weight I → NearDense G s r I)
    (f : Ensemble d L) (hB : 0 < B) (hC : 0 ≤ C)
    (hp : Dense.press Z U (mZero d U + A / ell d U L) ≤ B / ell d U L)
    (hq : ∀ I, NearDense G s r I → -(A / ell d U L) * f.avg (chargeOp I) ≤
      C / ell d U L * regionVol (d := d) U I + E) :
    let m := mZero d U + A / ell d U L
    π.mean (denseNet Z U m (Dense.press Z U m) f) ≤
      π.mean (box Z U (mZero d U) f) + (2*(B+C)/rhoStarConst d)*h/ell d U L + E := by
  intro m
  have hR := HubbardSurface.polaronR_pos d hu
  have hl : 0 < ell d U L := div_pos (Nat.cast_pos.mpr (NeZero.pos L)) hR
  rw [← π.mean_const ((2*(B+C)/rhoStarConst d)*h/ell d U L), ← Law.mean_add,
    ← π.mean_const E, ← Law.mean_add]
  refine π.mean_le fun I hw => ?_
  have hi := hπ I hw
  have hv : regionVol (d := d) U I ≤ 2/rhoStarConst d*h :=
    interior_le hu hg hb hs hh hψ hn hsup hi hr
  have hvol : (Dense.press Z U m + C / ell d U L) * regionVol (d := d) U I ≤
      (2*(B+C)/rhoStarConst d)*h/ell d U L :=
    (mul_le_mul (add_le_add hp (le_refl (C / ell d U L))) hv (by unfold regionVol; positivity)
      (by positivity)).trans_eq (by ring)
  dsimp only [denseNet, m] at hvol ⊢
  rw [box_slope Z U (mZero d U), add_sub_cancel_left]
  linarith only [hvol, hq I hi]

/-- For fixed U the one-site bound suffices even without an upper cutoff on
r. This version applies to any ensemble, with a cost growing as R^d. -/
theorem dense_price_shift_fixed (hu : 0 < U) (hg : standard G U)
    (hb : b ∈ Set.Ioo (0:ℝ) (1/8)) (hs : s ∈ leaves G) (hh : h ≤ torusSites d L)
    (hψ : ψ ∈ sectorH d L h) (hn : ‖ψ‖ = 1) (hsup : Supported G U b c s ψ)
    (hr : 10 ≤ r) (f : Ensemble d L)
    (π : Law (Region d L)) (hπ : ∀ I, 0 < π.weight I → NearDense G s r I)
    (hA : 0 < A) (hB : 0 < B)
    (hp : Dense.press Z U (mZero d U + A / ell d U L) ≤ B / ell d U L) :
    let m := mZero d U + A / ell d U L
    π.mean (denseNet Z U m (Dense.press Z U m) f) ≤
      π.mean (box Z U (mZero d U) f) +
        (2*(B + A * polaronR d U ^ d.toNat)/rhoStarConst d)*h/ell d U L := by
  have hR := HubbardSurface.polaronR_pos d hu
  have hl : 0 < ell d U L := div_pos (Nat.cast_pos.mpr (NeZero.pos L)) hR
  have hq (I : Region d L) : -(I.card : ℝ) ≤ f.avg (chargeOp I) := by
    rw [chargeOp, avg_sub, localVacancies, localDoublons, avg_sum, avg_sum]
    have he := Finset.sum_nonneg (s := I) fun x _ => Join.avg_empty f x
    have hd := Finset.sum_le_sum (s := I) fun x _ => Coherent.double_cap f x
    simpa only [Finset.sum_const, nsmul_eq_mul, mul_one, zero_sub] using sub_le_sub he hd
  refine le_trans ?_ (add_zero _).le
  refine mean_shift_cost hu hg hb hs hh hψ hn hsup hr π hπ f hB (by positivity) hp ?_
  intro I _
  refine (mul_le_mul_of_nonpos_left (hq I) (neg_nonpos.mpr (div_nonneg hA.le hl.le))).trans_eq ?_
  rw [regionVol, add_zero]
  field_simp

/-- The exact finite-size threshold for a prescribed share of the pair cost.
The pressure coefficient depends only on the dimension and B. -/
theorem dense_price_shift (hu : 0 < U) (hg : standard G U)
    (hb : b ∈ Set.Ioo (0:ℝ) (1/8)) (hs : s ∈ leaves G) (hh : h ≤ torusSites d L)
    (hψ : ψ ∈ sectorH d L h) (hn : ‖ψ‖ = 1) (hsup : Supported G U b c s ψ)
    (hr : 10 ≤ r) (hm : r+10 ≤ G.M) (u : Draw d G.q)
    (π : Law (Region d L)) (hπ : ∀ I, 0 < π.weight I → NearDense G s r I)
    (hA : 0 < A) (hB : 0 < B) (hz : 0 < z)
    (hl : A * crossFactor d / (z/1000 * (polaronR d U ^ 2 * U)) ≤ ell d U L)
    (hp : Dense.press Z U (mZero d U + A / ell d U L) ≤ B / ell d U L) :
    let f := filled (voidSide G s u) (pureState (d := d) ψ hn)
    let m := mZero d U + A / ell d U L
    π.mean (denseNet Z U m (Dense.press Z U m) f) ≤
      π.mean (box Z U (mZero d U) f) + (2*B/rhoStarConst d)*h/ell d U L +
        z/1000 * pairs G U s ψ := by
  intro f m
  have hR := HubbardSurface.polaronR_pos d hu
  have hℓ : 0 < ell d U L := div_pos (Nat.cast_pos.mpr (NeZero.pos L)) hR
  have hcross : A / ell d U L * crossFactor d ≤ z/1000 * (polaronR d U ^ 2 * U) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hℓ]
    exact (div_le_iff₀' (by positivity : 0 < z/1000 * (polaronR d U ^ 2 * U))).mp hl
  have hq (I) (hi : NearDense G s r I) :
      -(A / ell d U L) * f.avg (chargeOp I) ≤ z/1000 * pairs G U s ψ := by
    have hc := dense_charge hu hg hb hs hh hψ hn hsup hi hr hm
    have h₀ := mul_nonneg (mul_nonneg (show 0 ≤ 1-2*b by linarith only [hb.2])
      (HubbardSurface.Sec1.rhoStarConst_pos d).le) (volume_nonnegative G hu s)
    have h₁ := mul_le_mul_of_nonneg_left (h₀.trans hc) (div_nonneg hA.le hℓ.le)
    have h₂ := mul_le_mul_of_nonneg_right hcross (avg_nonnegative ψ (selected_nn (collar G s)))
    unfold f pairs
    rw [filled_dense_charge hi hr hn u]
    linarith only [h₁, h₂]
  simpa only [add_zero] using
    (mean_shift_cost (E := z/1000 * pairs G U s ψ) hu hg hb hs hh hψ hn hsup hr π hπ f hB
      (le_refl 0) hp (fun I hi => by simpa only [zero_div, zero_mul, zero_add] using hq I hi))

/-- For U ≥ 4 the sharp pressure coefficient in `dense_price_shift` works
with a side threshold chosen before U. -/
theorem dense_price_shift_threshold (d : Dim) (hU : 4 ≤ U) (hA : 0 < A) (hz : 0 < z) :
    A * crossFactor d / (z/1000 * (polaronR d U ^ 2 * U)) ≤
      A * crossFactor d / (z/1000 * 4) := by
  have hu : 0 < U := by linarith only [hU]
  have hR : 1 ≤ polaronR d U := by
    have hj : exchangeJ U ≤ 1 := (div_le_iff₀ hu).mpr (by linarith only [hU])
    have hd := HubbardSurface.Sec1.dim_toReal_pos d
    exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos (div_pos (by norm_num) hu) hj
      (div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity))
  have hscale := hU.trans (le_mul_of_one_le_left hu.le (one_le_pow₀ hR (n := 2)))
  exact div_le_div_of_nonneg_left (mul_nonneg hA.le (crossFactor_pos d).le) (by positivity)
    (mul_le_mul_of_nonneg_left hscale (by positivity))

/-- Both the coefficient and the side threshold are uniform over all U > 0.
For U ≤ 4 the one-site estimate costs at most A per unit of scaled volume
divided by the side. For larger U the pair estimate suffices. -/
theorem dense_price_shift_uniform (hu : 0 < U) (hg : standard G U)
    (hb : b ∈ Set.Ioo (0:ℝ) (1/8)) (hs : s ∈ leaves G) (hh : h ≤ torusSites d L)
    (hψ : ψ ∈ sectorH d L h) (hn : ‖ψ‖ = 1) (hsup : Supported G U b c s ψ)
    (hr : 10 ≤ r) (hm : r+10 ≤ G.M) (u : Draw d G.q)
    (π : Law (Region d L)) (hπ : ∀ I, 0 < π.weight I → NearDense G s r I)
    (hA : 0 < A) (hB : 0 < B) (hz : 0 < z)
    (hl : A * crossFactor d / (z/1000 * 4) ≤ ell d U L)
    (hp : Dense.press Z U (mZero d U + A / ell d U L) ≤ B / ell d U L) :
    let f := filled (voidSide G s u) (pureState (d := d) ψ hn)
    let m := mZero d U + A / ell d U L
    π.mean (denseNet Z U m (Dense.press Z U m) f) ≤
      π.mean (box Z U (mZero d U) f) + (2*(B+A)/rhoStarConst d)*h/ell d U L +
        z/1000 * pairs G U s ψ := by
  intro f m
  have hR := HubbardSurface.polaronR_pos d hu
  have hℓ : 0 < ell d U L := div_pos (Nat.cast_pos.mpr (NeZero.pos L)) hR
  have hρ := HubbardSurface.Sec1.rhoStarConst_pos d
  rcases le_total 4 U with hU | hU
  · have hside := (dense_price_shift_threshold d hU hA hz).trans hl
    refine (dense_price_shift hu hg hb hs hh hψ hn hsup hr hm u π hπ hA hB hz hside hp).trans ?_
    have hBA : B ≤ B+A := le_add_of_nonneg_right hA.le
    gcongr
  have hsmall : polaronR d U ≤ 1 := by
    have hj : 1 ≤ exchangeJ U := (le_div_iff₀ hu).mpr (by linarith only [hU])
    have hd := HubbardSurface.Sec1.dim_toReal_pos d
    exact Real.rpow_le_one_of_one_le_of_nonpos hj
      (div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity))
  have hsmallA : A * polaronR d U ^ d.toNat ≤ A :=
    mul_le_of_le_one_right hA.le (pow_le_one₀ hR.le hsmall)
  have hpair := mul_nonneg (show 0 ≤ z/1000 by positivity) (costs_nonneg G hu b c s ψ).2.2
  refine (dense_price_shift_fixed hu hg hb hs hh hψ hn hsup hr f π hπ hA hB hp).trans
    (le_trans ?_ (le_add_of_nonneg_right hpair))
  gcongr

end OneDrop.Boundary

#print axioms OneDrop.Boundary.dense_price_shift_fixed
#print axioms OneDrop.Boundary.dense_price_shift
#print axioms OneDrop.Boundary.dense_price_shift_threshold
#print axioms OneDrop.Boundary.dense_price_shift_uniform
