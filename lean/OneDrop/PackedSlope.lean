-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.LocalTrial
public import OneDrop.FiniteTorus

@[expose] public section
noncomputable section

namespace OneDrop.Patchwork

open Filter HubbardCoexistence HubbardCoexistence.Phys HubbardFerro FixedU
open OneDrop.Torus
open ExactHubbard (volume regionVol)
open WeakExchange (cube)

/-- The corner used by `wideBox` lies one step inside each lower face.
The extra room in the period rules out any additional bond across the faces. -/
private lemma cube_partH {D L q : ℕ} [NeZero L] (hq : 2 ≤ q) (hL : q + 2 ≤ L)
    (z : Site D L) (U : ℝ) (n : ℕ) :
    partH (torusGraph D L) U (cube q z) n = openCubeHub D q U n := by
  let w : Site D L := fun j => z j + 1
  have hbox : cube q z = Localize.wideBox (q - 2) w := by
    rw [WeakExchange.Paths.cube_eq_piFinset (by omega : q ≤ L), Localize.wideBox,
      Nat.sub_add_cancel hq]
    have hs (j : Fin D) (k : ℕ) : w j + (k : ZMod L) - 1 = z j + k := by
      dsimp only [w]
      rw [add_right_comm, add_sub_cancel_right]
    simp only [WeakExchange.Paths.interval1D, hs]
  let e := TorusBox.cubeEquiv hq hL w (· ∈ cube q z) (fun _ => by rw [hbox])
  unfold partH openCubeHub
  refine (eHub_congr e _ _ (fun x y => ?_) U n).symm
  change (∃ j : Fin D, y.1 = x.1 + Pi.single j 1 ∨ x.1 = y.1 + Pi.single j 1) ↔
    TorusBox.cubePt w x.1 ≠ TorusBox.cubePt w y.1 ∧
    ∃ j : Fin D, TorusBox.cubePt w y.1 = TorusBox.cubePt w x.1 + Pi.single j 1 ∨
      TorusBox.cubePt w x.1 = TorusBox.cubePt w y.1 + Pi.single j 1
  simp only [TorusBox.cubePt_step hL w x.2 y.2, TorusBox.cubePt_step hL w y.2 x.2]
  refine ⟨fun h => ⟨fun he => ?_, h⟩, And.right⟩
  rw [TorusBox.cubePt_inj hL w x.2 y.2 he] at h
  exact (latGraph D).loopless.irrefl y.1 h

/-- Replicate a sector on the auxiliary torus. The centering term in
`Cut.value_eq_raw` and the reference energy both scale by the copy count. -/
private lemma pack_cost {d : Dim} {L q m n : ℕ} [NeZero L] [NeZero q] [NeZero (m*q)]
    (U : ℝ) (hq : 4 ≤ q) (hL : q + 2 ≤ L) (hm : 2 ≤ m) (z : V d L)
    (hn : n ≤ 2 * (cube q z).card) :
    m ^ d.toNat * n ≤ 2 * torusSites d (m*q) ∧
    sectorValue d U (m*q) (m ^ d.toNat * n) ≤
      (m:ℝ) ^ d.toNat * Cut.costPart d U (cube q z) n := by
  have hQ : (cube q z).card = torusSites d q :=
    WeakExchange.Paths.card_cube_eq (by omega : q ≤ L) z
  rw [hQ] at hn
  have hN : torusSites d (m*q) = m ^ d.toNat * torusSites d q := mul_pow _ _ _
  have hn' : m ^ d.toNat * n ≤ 2 * torusSites d (m*q) := by
    rw [hN, mul_left_comm 2]
    exact Nat.mul_le_mul_left _ hn
  refine ⟨hn', ?_⟩
  have hp := Clearing.raw_pack d U hq hm hn
  rw [Cut.value_eq_raw hn', Cut.rawMin, partH_univ, ExactHubbard.sites_card,
    Cut.costPart, Cut.rawMin, cube_partH (by omega : 2 ≤ q) hL, hQ, hN]
  simp only [Nat.cast_mul, Nat.cast_pow]
  linarith only [mul_le_mul_of_nonneg_left hp (sq_nonneg (polaronR d U))]

/-- Absorb the loss on the excess by reducing the slope by half.
Only the threshold density then enters the volume error. -/
private lemma absorb_slope {x b v E ε c D K l : ℝ} (hv : 0 ≤ v)
    (hl : 0 < l) (hD : 0 ≤ D) (hs : D / l ≤ c / 2) (hk : D * b ≤ K)
    (h : c * max (x - b * v) 0 - ε * v - D / l * x ≤ E) :
    c / 2 * max (x - b * v) 0 ≤ E + (ε + K / l) * v := by
  have hx : x ≤ max (x - b * v) 0 + b * v :=
    sub_le_iff_le_add.mp (le_max_left _ _)
  have h₁ := mul_le_mul_of_nonneg_left hx (div_nonneg hD hl.le)
  have h₂ := mul_le_mul_of_nonneg_right hs (le_max_right (x - b * v) 0)
  have h₃ : D / l * b ≤ K / l := by
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hk hl.le
  linarith only [h, h₁, h₂, mul_le_mul_of_nonneg_right h₃ hv]

/-- On the electron-rich side the positive part is zero, and the
all-sector floor only charges the surface error. -/
private theorem signed_torus (d : Dim) {ν : ℝ} (hν : ν ∈ Set.Ioc (0:ℝ) (1/16)) :
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ U : ℝ in atTop,
      ∀ (L : ℕ) [NeZero L], upperSide L → K ≤ ell d U L →
      ∀ n ≤ 2 * torusSites d L,
        c * max (signedCharge d L n - Steep.edge d ν * volume d U L) 0 ≤
          sectorValue d U L n + (ε + K / ell d U L) * volume d U L := by
  obtain ⟨c, D, hc, hD, hs⟩ := Clearing.density_slope d hν
  obtain ⟨C, hC, hf⟩ := Clearing.all_holes d
  let K := max 1 (max (D / (c / 2)) (D * Steep.edge d ν))
  have hK : 0 < K := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨c / 2, K, half_pos hc, hK, ?_⟩
  intro ε he
  filter_upwards [hs ε he, hf ε he, FromZero.radius_large d, scaledSlope_eventually_nonneg d,
    eventually_ge_atTop (4 * d.toReal + C)] with U hsteep hfloor hr hμ hu
  intro L inst hL hlarge n hn
  have hl : 1 ≤ ell d U L := (le_max_left _ _).trans hlarge
  have hp := zero_lt_one.trans_le hl
  have hv : 0 ≤ volume d U L := by rw [Dense.volume_eq]; positivity
  by_cases h : n ≤ torusSites d L
  · have h₁ : D / (c / 2) ≤ K := (le_max_left _ _).trans (le_max_right _ _)
    have h₂ : D * Steep.edge d ν ≤ K := (le_max_right _ _).trans (le_max_right _ _)
    have h₃ : D / ell d U L ≤ c / 2 :=
      (div_le_iff₀ hp).mpr ((div_le_iff₀' (half_pos hc)).mp (h₁.trans hlarge))
    exact absorb_slope hv hp hD h₃ h₂ (hsteep L hL hl n h)
  · have hx : signedCharge d L n ≤ 0 := sub_nonpos.mpr (Nat.cast_le.mpr (le_of_not_ge h))
    have hb : 0 ≤ Steep.edge d ν := by
      have hρ := HubbardSurface.Sec1.rhoStarConst_pos d
      have hν' := hν.1
      unfold Steep.edge
      positivity
    have hf' := (all_sectors hC hu hr hμ hfloor hL hl).1 n hn
    rw [max_eq_right hx, mul_zero, sub_zero] at hf'
    rw [max_eq_right (sub_nonpos.mpr (hx.trans (mul_nonneg hb hv))), mul_zero]
    have hface : ell d U L ^ (d.toNat - 1) ≤ volume d U L := by
      rw [Dense.volume_eq]
      exact pow_le_pow_right₀ hl (Nat.sub_le _ _)
    linarith only [hf', mul_le_mul_of_nonneg_left hface he.le,
      mul_nonneg (div_nonneg hK.le hp.le) hv]

/-- Signed steepness on any translated open cube, including cubes
crossing the ambient torus seam. Only the auxiliary period needs to
be divisible by four. -/
theorem packed_slope (d : Dim) (ν : ℝ) (hν : ν ∈ Set.Ioc (0:ℝ) (1/16)) :
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ U : ℝ in atTop,
      ∀ (L q : ℕ) [NeZero L], 4 ≤ q → q + 2 ≤ L → K ≤ (q:ℝ) / polaronR d U →
      ∀ z : V d L, ∀ n ≤ 2 * (cube q z).card,
        let Q := cube q z
        let v := regionVol (d := d) U Q
        c * max (((Q.card:ℝ) - n) - (1 + ν/2) * rhoStarConst d * v) 0 ≤
          Cut.costPart d U Q n + (ε + K / ((q:ℝ) / polaronR d U)) * v := by
  obtain ⟨c, K, hc, hK, hs⟩ := signed_torus d hν
  refine ⟨c, K, hc, hK, ?_⟩
  intro ε he
  filter_upwards [hs ε he, eventually_gt_atTop (0:ℝ)] with U htorus hu
  intro L q inst hq hL hsize z n hn Q v
  let _ : NeZero q := ⟨by omega⟩
  have hside : upperSide (4*q) := ⟨by omega, dvd_mul_right _ _⟩
  have hle : (q:ℝ) / polaronR d U ≤ ell d U (4*q) :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr (by omega)) (HubbardSurface.polaronR_pos d hu).le
  obtain ⟨hn', hcost⟩ := pack_cost (d := d) U hq hL (by decide : 2 ≤ 4) z hn
  have hs' := htorus (4*q) hside (hsize.trans hle) _ hn'
  have herr := div_le_div_of_nonneg_left hK.le (hK.trans_le hsize) hle
  have hv := FromZero.volume_pos d (4*q) hu
  have h := hs'.trans (add_le_add hcost (mul_le_mul_of_nonneg_right
    (add_le_add le_rfl herr) hv.le))
  let M := ((4:ℕ):ℝ) ^ d.toNat
  have hM : 0 < M := by unfold M; positivity
  have hN : (torusSites d (4*q) : ℝ) = M * (Q.card:ℝ) := by
    rw [torusSites, mul_pow, Nat.cast_mul, Nat.cast_pow, show Q.card = q ^ d.toNat from
      WeakExchange.Paths.card_cube_eq (by omega : q ≤ L) z]
  have hx : signedCharge d (4*q) (4 ^ d.toNat * n) = M * ((Q.card:ℝ) - n) := by
    rw [signedCharge, hN, Nat.cast_mul, Nat.cast_pow, mul_sub]
  have hV : volume d U (4*q) = M * v := by
    rw [volume, hN, mul_div_assoc]
    rfl
  have hmax (x b : ℝ) : max (M * x - b * (M * v)) 0 = M * max (x - b * v) 0 := by
    rw [mul_max_of_nonneg _ _ hM.le, mul_zero, mul_sub, mul_left_comm b]
  rw [hx, hV, hmax] at h
  apply (mul_le_mul_iff_right₀ hM).mp
  rw [mul_left_comm M c, mul_add M, mul_left_comm M (ε + _)]
  exact h

end OneDrop.Patchwork

#print axioms OneDrop.Patchwork.packed_slope
