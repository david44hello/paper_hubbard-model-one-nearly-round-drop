-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.DenseEnd
public import OneDrop.GlueSea

@[expose] public section
noncomputable section
namespace OneDrop.Dense
open Filter Topology HubbardCoexistence HubbardFerro FixedU
open FromZero (Potential Applies setupFor)
open ExactHubbard (Ensemble volume)
open OneDrop.Torus
open WeakExchange.GluePrice (seaBulkDefect)
open HubbardSurface.Sec1 (rhoStarConst_pos kappaConst_pos)

variable {d : Dim} {L : ℕ} [NeZero L] {U A B ν M δ : ℝ} {Z : Potential d L}

def glueReady (Z : Potential d L) (U μ M : ℝ) : Prop :=
  0 ≤ FromZero.Patch.adjusted d (setupFor d) U μ ∧
  seaBulkDefect d L (polaronR d U) (FromZero.Patch.adjusted d (setupFor d) U μ) +
    2 * ((setupFor d).C / U) + press Z U μ ≤ M

/-- The pressure coefficient is independent of the later tolerances in
the reference and layer arguments. -/
def FiniteRef (d : Dim) (ν A B : ℝ) : Prop :=
  ∀ δ M : ℝ, 0 < δ → 0 < M →
    ∃ l : ℝ, 1 ≤ l ∧ ∀ᶠ U : ℝ in atTop, ∀ (L : ℕ) [NeZero L],
    admissibleSide L → l ≤ ell d U L →
    ∀ Z : Potential d L, Applies (setupFor d) U Z →
    let μ := scaledSlope d U + A / ell d U L
    ∀ n ≤ 2 * torusSites d L, ∀ f : Ensemble d L, Ground Z U μ n f →
      0 < press Z U μ ∧ press Z U μ ≤ B / ell d U L ∧
      |signedCharge d L n - rhoStarConst d * volume d U L| ≤ ν * rhoStarConst d * volume d U L ∧
      (∃ r ∈ Set.Ioc (0:ℝ) δ, Physical Z U μ ν ν r f) ∧ glueReady Z U μ M

set_option maxHeartbeats 1100000 in
theorem finite_ref (d : Dim) (hν : ν ∈ Set.Ioc (0:ℝ) (1/16)) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ FiniteRef d ν A B := by
  obtain ⟨C₁,ht⟩ := Clearing.constants d
  obtain ⟨A,B,η₀,hA,hB,hη,hpress⟩ := pressure_law ht hν (Patchwork.trial_slope d ν hν)
  obtain ⟨u,l₁,hpress⟩ := hpress η₀ ⟨hη,le_rfl⟩
  obtain ⟨c,D,hc,_,hst⟩ := Clearing.density_slope d hν
  have hρ := rhoStarConst_pos d
  have hν' := hν.1
  have hk := kappaConst_pos d
  refine ⟨A,B,hA,hB,?_⟩
  intro δ M hδ hM
  obtain ⟨R₀,t,ls,_,ht,hs,sea⟩ := Uniform.glue_sea d (by positivity : 0 < M/3)
  let r := min δ (min t (kappaConst d))
  have hr : 0 < r := lt_min hδ (lt_min ht hk)
  obtain ⟨l₂,hl₂,hphys⟩ := steep_physical d hν hc D hA hr
  have hu' : Tendsto (fun U : ℝ => 2*((setupFor d).C/U)) atTop (𝓝 0) := by
    have h : Tendsto (fun U : ℝ => (setupFor d).C / U) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
    simpa only [mul_zero] using h.const_mul (2:ℝ)
  refine ⟨max l₂ (max l₁ (max ls (B/(M/3)))),hl₂.trans (le_max_left _ _),?_⟩
  filter_upwards [hphys, hst (c*ν*rhoStarConst d/8) (by positivity),
    (FromZero.Patch.radius_tends d).eventually_ge_atTop R₀,
    hu'.eventually_le_const (by positivity : 0 < M/3),eventually_ge_atTop u,
    eventually_gt_atTop (0:ℝ)] with U hp hsteep hR hu hU hpos
  intro L inst hL hl Z hz μ n hn f hf
  simp only [max_le_iff] at hl
  have hl' := hl₂.trans hl.1
  obtain ⟨hden,hpr,hupper,_⟩ := hpress U hU L hL hl.2.1 Z hz μ (Or.inl rfl) n hn f hf
  have bound := hupper rfl
  have hff := hp L hl.1 Z hz hpr.le n f hf ((density_iff hpos).mp hden).1 _ le_rfl
    (hsteep L (dyadic_four hL) hl')
  have hpress' : press Z U μ ≤ M/3 := bound.trans
    ((div_le_iff₀ (zero_lt_one.trans_le hl')).mpr ((div_le_iff₀' (by positivity : 0 < M/3)).mp hl.2.2.2))
  have hh := (abs_le.mp hff.adjusted_near).1
  have hsea := sea _ _ hR (hff.adjusted_near.trans ((min_le_right _ _).trans (min_le_left _ _)))
    L hl.2.2.1
  refine ⟨hpr,bound,hden,?_,?_,?_⟩
  · exact ⟨r,⟨hr,min_le_left _ _⟩,hff⟩
  · linarith only [hh, show r ≤ kappaConst d from (min_le_right _ _).trans (min_le_right _ _)]
  · linarith only [hpress',hu,hsea]

end OneDrop.Dense
#print axioms OneDrop.Dense.finite_ref
