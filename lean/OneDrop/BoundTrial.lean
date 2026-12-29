-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.SupportSlope

@[expose] public section
noncomputable section
namespace OneDrop.Patchwork

open HubbardCoexistence HubbardFerro FixedU Filter Topology OneDrop.Torus
open ExactHubbard (volume)
open HubbardSurface.Sec1 (rhoStarConst_pos)

def Pullback (d : Dim) (ν : ℝ) :=
  ∃ K : ℝ, 0 < K ∧ ∀ᶠ U : ℝ in atTop,
    ∀ (L : ℕ) [NeZero L], upperSide L → 1 ≤ ell d U L →
    ∀ a ∈ Set.Ioc (0:ℝ) 1, ∃ n ≤ 2 * torusSites d L,
      a * ((1-ν/4) * rhoStarConst d) - K / ell d U L ≤
        a * Dense.density d U L n - Dense.cost d U L n

/-- Realize the selected sector in the given potential. Its charge needs no
surface correction, and the shift times its density bounds its cost. -/
private lemma trial_of_sector {d : Dim} {U ν A : ℝ} {L n : ℕ} [NeZero L]
    {Z : FromZero.Potential d L} (hU : 0 < U) (hν : ν/4 ≤ 1)
    (hA : 0 < A) (hl : 0 < ell d U L) (hn : n ≤ 2 * torusSites d L)
    (hq : |signedCharge d L n - rhoStarConst d * volume d U L| ≤
      ν/4 * rhoStarConst d * volume d U L)
    (hp : 0 ≤ A / ell d U L * Dense.density d U L n - Dense.cost d U L n)
    (hZ : FromZero.Applies (FromZero.setupFor d) U Z) :
    Dense.trial Z U ν (2 * rhoStarConst d * A) := by
  have hr := rhoStarConst_pos d
  have hv := FromZero.volume_pos d L hU
  obtain ⟨Y, hy⟩ := hZ.2.2.2
  obtain ⟨f, hf, _, _, he⟩ := Torus.sectorValue_realized hU hy hn
  obtain ⟨hlo, hhi⟩ := abs_le.mp hq
  refine ⟨f, ?_, ?_⟩
  · have hx : Dense.density d U L n ≤ 2 * rhoStarConst d := by
      apply (div_le_iff₀ hv).mpr
      have hm := mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hr.le hν) hv.le
      linarith only [hhi, hm]
    rw [he]
    apply (div_le_div_iff_of_pos_right hv).mp
    rw [mul_div_assoc, Dense.face_div_volume hU, mul_one_div]
    refine (sub_nonneg.mp hp).trans ?_
    exact (mul_le_mul_of_nonneg_left hx (div_pos hA hl).le).trans_eq (by ring)
  · rw [Dense.avg_charge_eq_signedCharge hf]
    refine (sub_le_self _ (by positivity)).trans ?_
    linarith only [hlo]

/-- At shift A/ell the gap between the two density thresholds absorbs the
pullback loss. Choose A and the side threshold before U and the potential. -/
theorem trial_of_pullback (d : Dim) {ν : ℝ} (hν : ν ∈ Set.Ioc (0:ℝ) (1/16))
    {B : ℝ} (ht : TorusConstant d B)
    (hp : Pullback d (ν/4))
    (hs : ∃ c D : ℝ, 0 < c ∧ 0 ≤ D ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ U : ℝ in atTop,
        ∀ (L : ℕ) [NeZero L], upperSide L → 1 ≤ ell d U L → Dense.steep d U L (ν/4) c D ε) :
    Dense.TrialLaw d ν := by
  obtain ⟨K, _, pull⟩ := hp
  obtain ⟨c, D, hc, hD, steep⟩ := hs
  let δ := ν/4
  have hδ : δ ∈ Set.Ioc (0:ℝ) (1/16) := by
    unfold δ
    constructor <;> linarith only [hν.1, hν.2]
  have hr := rhoStarConst_pos d
  have hd := hδ.1
  obtain ⟨A, hK, hA, choose⟩ := ((eventually_ge_atTop (K / (δ/4 * rhoStarConst d))).and
    (Dense.side_choices (B := B) (D := D) hδ hr hc)).exists
  have hmargin := (div_le_iff₀ (by positivity : 0 < δ/4 * rhoStarConst d)).mp hK
  have hη : δ*c/8 ∈ Set.Ioc (0:ℝ) (δ*c/8) := ⟨by positivity, le_rfl⟩
  obtain ⟨ε, he, hsize⟩ := choose _ hη
  obtain ⟨r, fit⟩ := eventually_atTop.mp hsize
  refine ⟨2 * rhoStarConst d * A, by positivity, max 1 (max A r), ?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ), pull, steep ε he, ht.2 1 one_pos]
    with U hU hpull hg htorus
  intro L inst hL hl
  simp only [max_le_iff] at hl
  have hside := fit _ hl.2.2
  have hu := dyadic_four hL
  let a := A / ell d U L
  have ha : a ∈ Set.Ioc (0:ℝ) 1 :=
    ⟨div_pos hA hside.pos, (div_le_one hside.pos).mpr hl.2.1⟩
  obtain ⟨n, hn, hw⟩ := hpull L hu hl.1 a ha
  have hloss : K / ell d U L ≤ a * (δ/4 * rhoStarConst d) := by
    unfold a
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hmargin hside.pos.le
  have htrial : a * ((1-δ/2) * rhoStarConst d) ≤
      a * Dense.density d U L n - Dense.cost d U L n := by
    calc
      _ = a * ((1-δ/4) * rhoStarConst d) - a * (δ/4 * rhoStarConst d) := by ring
      _ ≤ a * ((1-δ/4) * rhoStarConst d) - K / ell d U L := sub_le_sub_left hloss _
      _ ≤ _ := hw
  have hlow := (htorus L hL hl.1).1 n hn
  have hq := (Dense.density_pressure hU hδ hc hD hA hη hside (Or.inl rfl)
    hlow (hg L hu hl.1) htrial le_rfl).1
  have hpos := (mul_pos ha.1 (mul_pos (show 0 < 1-δ/2 by linarith only [hδ.2]) hr)).le.trans htrial
  intro Z hZ
  exact trial_of_sector hU (by linarith only [hν.2]) hA hside.pos hn hq hpos hZ

end OneDrop.Patchwork

#print axioms OneDrop.Patchwork.trial_of_pullback
