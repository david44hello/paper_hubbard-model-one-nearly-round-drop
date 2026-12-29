-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.PairControl

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OneDrop.Pairs

open Filter HubbardCoexistence HubbardFerro FixedU

/-- The common windows are chosen after α. The lower bound on U suffices
for the collar construction on every compatible trial at this width. -/
private theorem geometric_at {d : Dim} {P : Parameters} {z C C₁ S : ℝ}
    (hw : 24 ≤ P.w) (hz : z ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    ContourAt False d P z C C₁ S := by
  intro α hα
  obtain ⟨H, hH, hδ, _⟩ := Windows.exists_valid d (n := 1) le_rfl hα
    (δ := z) ⟨hz.1, hz.2.le⟩ (τ := 1) zero_lt_one
  have hw₀ : 0 < P.w := lt_of_lt_of_le (by norm_num) hw
  obtain ⟨u, hu⟩ := eventually_atTop.mp
    ((FromZero.Patch.radius_tends d).eventually_ge_atTop (64 / P.w))
  refine ⟨H, hH, hδ.le, 0, u, 0, ?_⟩
  intro L inst A hU _ _ _ _ hP _ ha _ Z _ _ f _ _ E he
  have hwA : 24 ≤ A.par.w := by rw [hP]; exact hw
  have hwR : 64 ≤ A.par.w * A.R := by
    rw [hP]
    exact (div_le_iff₀' hw₀).mp (hu A.U hU)
  obtain ⟨Q, hQ⟩ := E.exists_collar_sea ha hwA hwR
  exact ⟨E, he, Q, fun s ω _ => (hQ s ω).1, False.elim⟩

/-- Choose all leaf parameters before the test coefficient, with only the
contour energy comparison disabled. -/
theorem geometric_choice {d : Dim} {C₁ : ℝ} : ContourChoice False d C₁ := by
  refine ⟨1, 1 / 16, zero_lt_one, by norm_num, ?_⟩
  intro η hη b hb _ z hz M₀ cap loss hcap hloss K hK lim hchain
  let w := max 24 (1 / b)
  let M := max M₀ 20
  let c₄ := min cap (b * η)
  have h₄ : 0 < c₄ := lt_min hcap (mul_pos hb.1 hη.1)
  let P : Parameters := {
    b := b
    w := w
    η := b
    M := M
    c₄ := c₄
    c₅ := lim c₄
    C₂ := 1
    rateConst := K
    loss := min loss η
    ς := 1
    ζc := 1 / 2
    sMin := max (4 * ((M : ℝ) + 4)) (100 * w) }
  have hw : 24 ≤ P.w := le_max_left _ _
  have hp : P.valid d η := by
    exact ⟨⟨hb.1, hb.2.trans_lt (by norm_num)⟩, le_max_right _ _, ⟨hb.1, le_rfl⟩,
      le_max_right _ _, ⟨h₄, min_le_right _ _⟩, le_rfl, hK,
      ⟨lt_min hloss hη.1, min_le_right _ _⟩, ⟨zero_lt_one, le_rfl⟩,
      ⟨by norm_num [P], le_rfl⟩, le_max_left _ _, le_max_right _ _,
      lim, hchain, (hchain.1 c₄ h₄).1, le_rfl⟩
  exact ⟨P, rfl, hp, hw, le_max_left _ _, min_le_left _ _, min_le_left _ _, rfl,
    Eventually.of_forall fun _ => geometric_at hw hz⟩

/-- Only the lower endpoint changes. All outcomes, the family and the
leaf-measurable bound are transported together, for either energy flag. -/
private theorem later_joint_bounds {d : Dim} {L : ℕ} [NeZero L]
    {A : Trial d L} {f : Vec d L} (E : Experiment A f) (r : ℝ)
    {p : Prop} {X η J Ca Cp : ℝ} (h : E.jointBounds p X η J Ca Cp) :
    (E.later r).jointBounds p X η J Ca Cp := by
  obtain ⟨Q, Z, hz, h₁, h₂, h₃, h₄, h₅, h₆⟩ := h
  refine ⟨fun s ω => Q s (E.orig r s ω), Z, hz, h₁, h₂, ?_, h₄, h₅, h₆⟩
  exact fun s ω ho => h₃ s (E.orig r s ω) ho

set_option maxHeartbeats 700000 in
private theorem later_joint_width {p : Prop} {P : Parameters} {d : Dim}
    {η C₃ Ca Cp S : ℝ} (h : JointWidth p P d η C₃ Ca Cp S) (r : ℝ) :
    JointWidth p (P.later r) d η C₃ Ca Cp S := by
  obtain ⟨B, J, hJ, h⟩ := h
  refine ⟨B, J, hJ, ?_⟩
  intro α hα
  obtain ⟨H, hH, R, hR, n, hn, c, hc, build⟩ := h α hα
  refine ⟨H, hH, R, hR, n, hn, c, hc, ?_⟩
  intro U hu hr m hm L inst hL hN hs
  obtain ⟨A, hU, hh, hP, he, ha, Z, Y, hz, hy, hch, test⟩ := build U hu hr m hm L hL hN hs
  refine ⟨A.later r, hU, hh, congrArg (fun q => Parameters.later q r) hP, he, ha,
    Z, Y, hz, hy, hch, ?_⟩
  intro g hg hn X hx
  obtain ⟨E, hv, hp⟩ := test g hg hn hx
  exact ⟨E.later r, hv, later_joint_bounds E r hp⟩

/-- Absorb the eventual threshold in the single choice of parameters. -/
theorem later_joint {p : Prop} {P : Parameters} {d : Dim} {η C₃ Ca Cp b : ℝ}
    (hb : P.b = b) (hp : P.valid d η)
    (h : ∀ᶠ S : ℝ in atTop, JointWidth p P d η C₃ Ca Cp S) :
    ∃ P : Parameters, P.b = b ∧ P.valid d η ∧
      ∀ S ≥ P.sMin, JointWidth p P d η C₃ Ca Cp S := by
  obtain ⟨r, hr⟩ := eventually_atTop.mp h
  exact ⟨P.later r, hb, Parameters.valid_later hp r, fun S hs =>
    later_joint_width (hr S ((le_max_right _ _).trans hs)) r⟩

/-- With (a) active, the joint witnesses give all of Proposition 3.4. -/
theorem complete_joint (h : JointGoal True) : OneDrop.Pairs.proposition_3_4 := by
  simpa only [JointGoal, JointWidth, proposition_3_4, Experiment.jointBounds,
    Experiment.pairBounds, true_implies] using h

end OneDrop.Pairs

#print axioms OneDrop.Pairs.geometric_choice
#print axioms OneDrop.Pairs.later_joint
#print axioms OneDrop.Pairs.complete_joint
