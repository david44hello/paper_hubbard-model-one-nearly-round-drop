-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.Shell
public import OneDrop.GlueSea
public import FromZero.HighPhysical

@[expose] public section
noncomputable section
namespace OneDrop.Shell.Joining

open Filter Topology HubbardCoexistence HubbardFerro
open FromZero.Patch (adjusted localRate radius_tends walls)
open WeakExchange.GlueAverage (shellCoeff shellCoeff_pos)

/-- Choose the coefficient in `FromZero.Patch.spatial_average` before the slope
shift. Only the side threshold for the sea depends on the chosen radius. -/
theorem wall_choice_U (d : Dim) (D₀ : FromZero.Setup) {W b w δ : ℝ}
    (_hW : 0 < W) (hb : 0 < b) (hw : 24 ≤ w) (hδ : 0 < δ) :
    ∃ η₀ M : ℝ, 0 < η₀ ∧ 0 ≤ M ∧ ∀ η ∈ Set.Ioc (0 : ℝ) η₀,
      ∀ᶠ U : ℝ in atTop,
      let R := polaronR d U
      let μ := adjusted d D₀ U (Shell.m₀ d U - η)
      |μ - kappaConst d| ≤ δ ∧
      walls d D₀.C₀ W / R + M * shellCoeff d * w ≤ b ∧
      ∀ᶠ L : ℕ in atTop, ∀ [NeZero L],
        WeakExchange.GluePrice.seaBulkDefect d L R μ + 2 * (D₀.C / U) ≤ M := by
  have hw' : 0 < w := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 24) hw
  have hc := mul_pos (shellCoeff_pos d) hw'
  let M := b / 2 / (shellCoeff d * w)
  have hM : 0 < M := div_pos (half_pos hb) hc
  have hcost : M * shellCoeff d * w = b / 2 := by
    rw [mul_assoc, div_mul_cancel₀ _ hc.ne']
  obtain ⟨R₀, s, l, hR₀, hs, _, sea⟩ := OneDrop.Uniform.glue_sea d (half_pos hM)
  have ht := lt_min hδ hs
  refine ⟨min δ s / 2, M, half_pos ht, hM.le, ?_⟩
  intro η hη
  have hR := radius_tends d
  have hm : Tendsto (Shell.m₀ d) atTop (𝓝 (kappaConst d)) := FromZero.Leaf.initial_limit d
  have hpow := (tendsto_pow_atTop (n := d.toNat) (by cases d <;> decide)).comp hR
  have hlocal : Tendsto (fun U => localRate d D₀.C₀ / polaronR d U ^ d.toNat) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hpow
  have hμ : Tendsto (fun U => |adjusted d D₀ U (Shell.m₀ d U - η) - kappaConst d|)
      atTop (𝓝 η) := by
    have h := (((hm.sub_const η).sub hlocal).sub_const (kappaConst d)).abs
    rw [sub_zero, show kappaConst d - η - kappaConst d = -η by ring, abs_neg, abs_of_pos hη.1] at h
    exact h
  have hwall : Tendsto (fun U => walls d D₀.C₀ W / polaronR d U) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hR
  have htail : Tendsto (fun U : ℝ => D₀.C / U) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have htwo := htail.const_mul 2
  rw [mul_zero] at htwo
  filter_upwards [hR.eventually_ge_atTop R₀,
    hμ.eventually_le_const (hη.2.trans_lt (half_lt_self ht)),
    hwall.eventually_le_const (half_pos hb), htwo.eventually_le_const (half_pos hM)]
    with U hr hnear hfee hsmall
  intro R μ
  obtain ⟨hδ', hs'⟩ := le_min_iff.mp hnear
  refine ⟨hδ', (add_le_add hfee hcost.le).trans_eq (add_halves b), ?_⟩
  have hpos : 0 < R := zero_lt_one.trans_le (hR₀.trans hr)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (l * R)] with L hL
  intro inst
  have hsea := sea R μ hr hs' L ((le_div_iff₀ hpos).mpr hL)
  exact (add_le_add hsea hsmall).trans_eq (add_halves M)

end OneDrop.Shell.Joining

#print axioms OneDrop.Shell.Joining.wall_choice_U
