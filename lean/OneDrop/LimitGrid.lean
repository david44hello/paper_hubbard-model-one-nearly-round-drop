-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.OfferGrid
public import OneDrop.WallChoiceU
public import OneDrop.SmallCharge
public import OneDrop.PickTorus
public import OneDrop.SeaArrival
public import OneDrop.Schedule
public import OneDrop.Interface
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

open WeakExchange.CellSurface WeakExchange.HotCubes
open FromZero.Patch (TrialData spatial_average walls)
open scoped Classical
variable {p l : ℕ} {B w b α : ℝ} {hL : 4 ∣ L}
    {Φ : ElectronOp ↥A} {hq : 2 ≤ q}


open FromZero.Patch (samples)
open FixedU (Recorded)
open HubbardCoexistence.Phys
open OneDrop.Transfer (SmoothKernel)
variable {ν ε : ℝ}

lemma gridPrice_pos (a : Parameters d) (hζ : 0 < ζ) : 0 < gridPrice a ζ :=
  div_pos (half_pos hζ) (bandCost_pos a)

lemma dense_budget (e : CoreScale a (polaronR d U) r B q) (hs : SmoothAt ζ a r s)
    (hA : IsOmega (polaronR d U) (region a s) A)
    (hsize : 2*padding A+Cut.s₀ d < L)
    (hr : bandCost a*B ≤ r) (hδ : 0 < δ) (hj : δ ≤ ζ/2/(ballScale d*r)) :
    ∀ J ⊆ placed A L, δ * regionVol (d := d) U J ≤ portion d ζ r := by
  intro J hJ
  have ht := e.small_total hs hA hsize hr hJ
  have hd := (le_div_iff₀ (mul_pos (ballScale_pos d) e.rpos)).mp hj
  refine (mul_le_mul_of_nonneg_left ht hδ.le).trans ?_
  rw [radius_power d r,← mul_assoc,← mul_assoc,portion]
  rw [← mul_assoc] at hd
  exact mul_le_mul_of_nonneg_right hd (pow_pos e.rpos _).le

lemma large_scales (a : Parameters d) (hζ : 0 < ζ) (hB : 1 ≤ B) (hd : a.D+a.c ≤ B) :
    ∀ᶠ r : ℝ in atTop, a.r₀ ≤ r ∧ 0 < r ∧ 202*B < r*a.W.r ∧ bandCost a*B ≤ r ∧
      samples d * (Patchwork.M d + 2) * (bandCost a*B) ≤ ζ/4*r ∧
      ∀ R : ℝ, 1 ≤ R → ∀ q : ℕ, (q:ℝ)/R ∈ Set.Icc B (2*B) → CoreScale a R r B q := by
  have hp := zero_lt_one.trans_le hB
  filter_upwards [eventually_ge_atTop a.r₀,eventually_gt_atTop (202*B / a.W.r),
    eventually_ge_atTop (bandCost a*B),
    eventually_ge_atTop (samples d*(Patchwork.M d+2)*(bandCost a*B)/(ζ/4)),
    eventually_slab a.W (show 0 < 60*B by positivity)]
    with r hr h₁ h₂ h₃ h₄
  have hpos := a.scale_pos.trans_le hr
  refine ⟨hr,hpos,(div_lt_iff₀ a.W.pos).mp h₁,h₂,(div_le_iff₀' (by positivity)).mp h₃,
    fun R hR q hq => ⟨hR,hB,hd,hpos,hq.1,hq.2,h₄.trans_eq ?_⟩⟩
  unfold bandCost
  ring

end OneDrop.Shell.Joining
#print axioms OneDrop.Shell.Joining.dense_budget
#print axioms OneDrop.Shell.Joining.large_scales
