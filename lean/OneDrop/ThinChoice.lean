-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.ThinAt
import Mathlib

@[expose] public section
noncomputable section
namespace OneDrop.Shell.Joining

open Filter Topology HubbardCoexistence HubbardFerro HubbardSurface
open WeakExchange WeakExchange.GlueAverage WeakExchange.JointState
open ExactHubbard ExactHubbard.Coherent
open FixedU (V SetOfSites)
open FromZero (Potential Setup Applies)
open FromZero.Patch (periodicMean multipleFour box adjusted spatialFee wallRate boundaryVolume)
open scoped Classical

variable {d : Dim} {L q : ℕ} [NeZero L] {U μ R c η W M δ ζ r : ℝ} {D₀ : Setup}
    {Z : Potential d L} {I J Ω S : SetOfSites d L} {f g : Ensemble d L}
    {a : Parameters d} {s : Drop d} {A : Finset (HubbardRegion.Lattice d)}
    {ι : Type} [Fintype ι] {π : Law ι}

open HubbardRegion (Space)
open OneDrop.Transfer (Bundle SmoothKernel)
open FromZero.Patch (background localRate TrialData Definite)
open HubbardRegion.Trial (Profile)
variable {Φ : ElectronOp ↥A} {K ψ φ : Space d → ℝ}
    {F H : Space d → Bundle ι} {m t ξ J₀ C S₁ h M₀ j₀ : ℝ} {P : Profile d} {l : ℕ}


lemma thin_error_limit (a : Parameters d) (D₀ : Setup) (η : ℝ) (hη : 0 < η)
    {h j : ℝ → ℝ} (hh : Tendsto h atTop (𝓝 0)) (hj : Tendsto j atTop (𝓝 0)) :
    Tendsto (fun U => thinError a D₀ U η (h (polaronR d U)) (j (polaronR d U))) atTop
      (𝓝 (η * massCap a)) := by
  have hR := FromZero.Patch.radius_tends d
  have hm : Tendsto (m₀ d) atTop (𝓝 (kappaConst d)) := FromZero.Leaf.initial_limit d
  have hμ := ((hm.sub_const η).sub_const (kappaConst d)).abs
  have hd := (tendsto_pow_atTop (n := d.toNat) (by cases d <;> decide)).comp hR
  have hl : Tendsto (fun U => localRate d D₀.C₀ / polaronR d U ^ d.toNat) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hd
  have ht : Tendsto (fun U : ℝ => D₀.C / U) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have h₁ := (hj.comp hR).add (((hh.comp hR).mul_const (a.C^2)).const_mul (kappaConst d))
  have h₂ := ((hμ.add hl).mul_const (massCap a))
  have he := (h₁.add h₂).add (ht.const_mul 2)
  rw [show kappaConst d - η - kappaConst d = -η by ring,abs_neg,abs_of_pos hη] at he
  simpa only [thinError,Function.comp_apply,zero_mul,mul_zero,zero_add,add_zero] using he

lemma make_room (a : Parameters d) (D₀ : Setup) (S J C : ℝ)
    (hζ : 0 < ζ) (hmax : 0 < M) :
    ∃ η ξ : ℝ, 0 < η ∧ η ≤ M ∧ 0 < ξ ∧
      ∀ h j : ℝ → ℝ, Tendsto h atTop (𝓝 0) → Tendsto j atTop (𝓝 0) →
      ∀ᶠ U : ℝ in atTop, let R := polaronR d U; meshFee a S J R + max (ξ*C + thinError a D₀ U η (h R) (j R)) 0 * (bandCost a*S) ≤ ζ := by
  have ht : Tendsto (fun z : ℝ => max (z*C + z*massCap a) 0 * (bandCost a*S))
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have hz : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using (((hz.mul_const C).add (hz.mul_const (massCap a))).max
      (tendsto_const_nhds (x := (0:ℝ)))).mul_const (bandCost a*S)
  have hm : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hp : ∀ᶠ z : ℝ in 𝓝[>] 0, 0 < z ∧ z < M ∧
      max (z*C+z*massCap a) 0 * (bandCost a*S) < ζ := by
    filter_upwards [self_mem_nhdsWithin,hm.eventually_lt_const hmax,ht.eventually_lt_const hζ]
      with z hz h₁ h₂ using ⟨hz,h₁,h₂⟩
  obtain ⟨η,hη,hM,hc⟩ := hp.exists
  refine ⟨η,η,hη,le_of_lt hM,hη,?_⟩
  intro h j hh hj
  have he := (thin_error_limit a D₀ η hη hh hj).const_add (η*C)
  have hh' := (he.max (tendsto_const_nhds (x := (0:ℝ)))).mul_const (bandCost a*S)
  have hg := ((meshFee_limit a S J).comp (FromZero.Patch.radius_tends d)).add hh'
  rw [zero_add] at hg
  exact hg.eventually (ge_mem_nhds hc)

end OneDrop.Shell.Joining
#print axioms OneDrop.Shell.Joining.make_room
