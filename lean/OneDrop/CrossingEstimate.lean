-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.Location
public import OneDrop.CleanCross
public import OneDrop.WallCount
public import OneDrop.TiltFloor
public import FromZero.MainProof
public import FromZero.CleaningLaw
public import FromZero.BulkFloor

@[expose] public section
noncomputable section
namespace OneDrop.Pairs

open Filter Topology MeasureTheory HubbardCoexistence HubbardFerro FixedU
open HubbardRegion (Space)
open RoundDrop (Orbitals surfaceTerm surfaceScale stretch)
open LeafStates (Close)
open MarkSteps (Covered)
open FromZero.Match (markProb)
open scoped Classical InnerProductSpace ENNReal

variable {d : Dim} {L : ℕ} [NeZero L] {A : Trial d L} {f : Vec d L}

/-- Normalize the two payments. The bound X is nonnegative even when
the particular vector has negative excess. -/
private theorem normalize {R U K M E ε J I X H V c D : ℝ}
    (hK : 0 ≤ K) (hε : 0 ≤ ε) (hc : 0 ≤ c) (hD : 0 ≤ D)
    (hX : 0 ≤ X) (hH : 0 ≤ H) (hV : 0 ≤ V)
    (hp : U * M ≤ K * (E + ε * J * I)) (he : R ^ 2 * E ≤ X + c * H)
    (hb : R ^ 2 * J * I ≤ D * V) :
    R ^ 2 * U * M ≤ K * (1 + c + D) * (X + H + ε * V) := by
  rw [mul_assoc (R ^ 2),mul_assoc K]
  refine (mul_le_mul_of_nonneg_left hp (sq_nonneg R)).trans ?_
  rw [mul_left_comm (R ^ 2) K]
  apply mul_le_mul_of_nonneg_left _ hK
  calc
    _ = R ^ 2 * E + ε * (R ^ 2 * J * I) := by ring
    _ ≤ (X + c * H) + ε * (D * V) := add_le_add he (mul_le_mul_of_nonneg_left hb hε)
    _ ≤ _ := by
      linarith only [hH,mul_nonneg hε hV,mul_nonneg hc hX,mul_nonneg hD hX,
        mul_nonneg hD hH,mul_nonneg hc (mul_nonneg hε hV)]

/-- Crossing estimate at one choice of admissible slope. -/
theorem crossing_of_admissible (hs : 0 < surfaceTerm d)
    {C₁ l₀ : ℝ} (hc : 0 < C₁)
    (hadm : ∀ᶠ U : ℝ in atTop, ∀ L : ℕ, ∀ [NeZero L], admissibleSide L →
      l₀ * polaronR d U ≤ (L : ℝ) →
        Torus.Admissible d U L C₁ (Torus.undopedValue d U L)) :
    CrossingLaw d := by
  intro ζ hζ
  have hz := hζ.1
  let D := FromZero.setupFor d
  let C := max 2 (kappaConst d + 1)
  have hC : 2 ≤ C := le_max_left _ _
  obtain ⟨K,hK,H⟩ := Crossing.plane_price (FromZero.cleaning_law d) D C hC
  let A := surfaceTerm d + 1
  let B := K * (1 + 2*C₁ + 4*d.toNat)
  have hA : 0 ≤ A := by unfold A; positivity
  have hB : 0 ≤ B := by unfold B; positivity
  have hκ := HubbardSurface.Sec1.kappaConst_pos d
  have hslope := FromZero.slope_limit (FromZero.linearity d)
  have hlo := hslope.eventually_const_lt (show kappaConst d / 2 < kappaConst d by linarith)
  have hhi := hslope.eventually_lt_const (lt_add_one (kappaConst d))
  obtain ⟨u,hu⟩ := eventually_atTop.mp (H.and (hadm.and (hlo.and hhi)))
  let r := max 1 (max l₀ (4*C₁ / kappaConst d))
  have hr : 1 ≤ r := le_max_left _ _
  refine ⟨B * (A + 1 + 1/ζ),max u (max 4 (4*d.toReal)), lt_max_of_lt_right
    (lt_max_of_lt_left (by norm_num)),1,one_pos,r,zero_lt_one.trans_le hr,?_⟩
  intro U hU h hh L inst hL hN hlen hcap Z Y hZ hY g hg hn hX q T hgrid
  obtain ⟨hu₀,hu₁,hu₂⟩ := (show u ≤ U ∧ 4 ≤ U ∧ 4*d.toReal ≤ U by
    simpa only [max_le_iff] using hU)
  obtain ⟨hclean,had,hlo',hhi'⟩ := hu U hu₀
  have hpos : 0 < U := by linarith
  let R := polaronR d U
  let l := Torus.ell d U L
  have hR : 0 < R := HubbardSurface.polaronR_pos d hpos
  have hth : 1 ≤ stretch d h :=
    Real.one_le_rpow (by exact_mod_cast hh) (by
      cases d <;> norm_num [Dim.toReal,Dim.toNat])
  have hside : r * R ≤ L := (mul_le_mul_of_nonneg_left
    (le_mul_of_one_le_left hR.le hth) (zero_le_one.trans hr)).trans hlen
  have hfit : length d U h ≤ L :=
    (le_mul_of_one_le_left (length_nonneg d hpos h) hr).trans hlen
  have hrl : r ≤ l := (le_div_iff₀ hR).mpr hside
  have hl : 0 < l := zero_lt_one.trans_le (hr.trans hrl)
  have hlarge : 4 * C₁ / kappaConst d ≤ l :=
    (le_max_right _ _).trans ((le_max_right _ _).trans hrl)
  have had' := had L hL ((mul_le_mul_of_nonneg_right
    ((le_max_left _ _).trans (le_max_right _ _)) hR.le).trans hside)
  let μ := FromZero.mZero d U - 2*C₁/l
  have hμ : μ ∈ Set.Icc (0:ℝ) C := by
    constructor
    · have ht : 2*C₁/l ≤ kappaConst d / 2 := by
        rw [div_le_iff₀ hl]
        linarith only [(div_le_iff₀ hκ).mp hlarge]
      exact sub_nonneg.mpr (ht.trans hlo'.le)
    · exact (sub_le_self _ (by positivity : 0 ≤ 2*C₁/l)).trans
        (hhi'.le.trans (le_max_right _ _))
  have hε : D.C / U ∈ Set.Icc (0:ℝ) 1 :=
    ⟨div_nonneg (by linarith [D.hu]) hpos.le,(div_le_one hpos).mpr hZ.1⟩
  have hp := hclean L Z hZ μ hμ h hN (Y g) ((hY.2.2.1 _ g).mpr hg)
    ((Y.norm_map g).trans hn) q T
  have htilt := TiltFloor.defectExcess_eq hZ hY had' hu₂ hμ.1 hN hg hn
  have hw := WallCount.scaled_boundary_card_le hgrid hu₁ hh hζ
  let V := l ^ d.toNat / (R * ζ * stretch d h)
  have hV : 0 ≤ V := by
    have hst := zero_lt_one.trans_le hth
    unfold V
    positivity
  have h₁ : R ^ 2 * FromZero.defectExcess Z U μ (Y g) ≤
      A * surfaceScale d h + (2*C₁) * (h/l) := by
    rw [show R ^ 2 * FromZero.defectExcess Z U μ (Y g) =
        stateExcess d U h L g + 2*C₁/l * h from htilt]
    exact add_le_add hX (le_of_eq (by ring))
  have h₂ : R ^ 2 * exchangeJ U *
      (Crossing.boundary T (Crossing.cellSites (d := d) L q)).card ≤ 4*d.toNat * V := by
    unfold V
    rw [← mul_div_assoc]
    exact hw
  have hx := mul_nonneg hA (RoundDrop.scale_pos d hh).le
  have hf := normalize hK.le hε.1 (show 0 ≤ 2*C₁ by positivity)
    (show 0 ≤ 4*(d.toNat:ℝ) by positivity) hx
    (show 0 ≤ (h:ℝ)/l by positivity) hV hp h₁ h₂
  refine SurfaceMultiply.mean_of_sizeCap hu₁ hh hz hfit hcap hA hB
    (le_refl (A * surfaceScale d h)) hε.2 ?_
  simp only [mul_div_assoc] at hf ⊢
  exact hf

theorem crossing_law (hs : 0 < surfaceTerm d) (h : Torus.proposition_3_3) :
    CrossingLaw d := by
  obtain ⟨C₁,hC,θ,c,U₀,l₀,_,_,_,_,H⟩ := h d
  apply crossing_of_admissible (l₀ := l₀) hs hC.1
  exact (eventually_ge_atTop U₀).mono fun U hu L _ hL hside => (H U hu L hL hside).1

end OneDrop.Pairs
#print axioms OneDrop.Pairs.crossing_law
