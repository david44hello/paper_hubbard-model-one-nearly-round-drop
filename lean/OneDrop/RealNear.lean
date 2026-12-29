-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.JoinedReference
public import FromZero.DenseAccounting
public import FromZero.CubicComparison
public import FromZero.PlaneInterfaceCost
public import FromZero.CubicNear
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero.Patch
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

open HubbardCoexistence.Phys
open Labels Leaf Restore Coherent CellSurface WeakExchange.JointState FixedU.Marginal
variable {L j n r h : ℕ} [NeZero L] (G : Layout .d2 L)
    {t : G.Record} {D₀ : Setup} {P₀ : Recorded .d2 L n}
    {C C₂ b w ς ζ τ η δ U m x : ℝ} {Z : Potential .d2 L}
    {ψ : Vec .d2 L} {g : TJConf (V .d2 L) → ℝ}

variable {p₁ l l₁ : ℕ} [NeZero j] [NeZero p₁] {Cw : ℝ} {W : Window}

def FiniteSquare {q : ℕ} (Z : Potential .d2 L) (U m b C Cw C₂ τ η : ℝ)
    (hq : 2 ≤ q) (p p₁ l l₁ : ℕ) [NeZero p] [NeZero p₁] (W : Window)
    (K : Cells .d2 L (polaronR .d2 U) w) : Prop :=
  let R := polaronR .d2 U
  ∀ {g : TJConf (V .d2 L) → ℝ} {u : V .d2 L → Occupation .d2 L → ℝ},
    IsLocalGauge (torusGraph 2 L) g → (∀ t, Spin.shiftSigns (d := .d2) t (u t)) →
    ∀ (S : Region .d2 L), S ⊆ corners .d2 L q →
    let O := S.biUnion (cube q)
    let ρ := Exterior.law hq p l O
    O.Nonempty → Oᶜ.Nonempty →
    ∀ {n : ℕ} {f : Ensemble .d2 L} {ψ : Recorded .d2 L n},
    f.RecordedBy ψ → SectorMixture (projectedFamily ψ g) →
    -OneDrop.Dense.press Z U m * ρ.mean (vol .d2 R) ≤
      ρ.mean (denseSide Z U m f) +
      PlanarCost.interfaceCost p p₁ l l₁ q W K C Cw C₂ b τ η O (amplitudes g ψ.ψ)

theorem finite_square_near (hf : TrialData D₀ Z U m (OneDrop.Dense.press Z U m))
    (hδ : 0 ≤ δ) (hq : 2 ≤ G.q)
    (hh : h ≤ torusSites .d2 L) (hψ : ψ ∈ sectorH .d2 L h)
    (hn : ‖ψ‖ = 1) (ha : affordable G D₀ U δ) (hr : 10 ≤ r) (hm : r+10 ≤ G.M)
    (hg : IsLocalGauge (torusGraph 2 L) g)
    (u : Draw .d2 G.q)
    (hp : CellParams L j l)
    (hlq : 8*l ≤ G.q)
    (K : Cells .d2 L (polaronR .d2 U) w) (hc : FiniteSquare Z U m b C Cw C₂ τ η hq j p₁ l l₁ W K)
    (hP : (filled (voidSide G t u) (pureState (d := .d2) ψ hn)).RecordedBy P₀) :
    let f := filled (voidSide G t u) (pureState (d := .d2) ψ hn)
    let O := inside G t r
    let π := Exterior.law hq j l O
    0 ≤ π.mean (denseNet Z U m (OneDrop.Dense.press Z U m) f) +
      PlanarCost.interfaceCost j p₁ l l₁ G.q W K C Cw C₂ b τ η O (family P₀ g) +
      δ * pairs G U t ψ := by
  intro f O π
  have h0 : TrialData D₀ Z U m (OneDrop.Dense.press Z U m + 0) := by simpa using hf
  refine (dense_account (G := G) (t := t) h0 le_rfl hδ hh hψ hn ha hr hm u π
    (fun _ hI => snapped_near hp hlq hI)
    (PlanarCost.interfaceCost j p₁ l l₁ G.q W K C Cw C₂ b τ η O (family P₀ g)) ?_ ?_).trans_eq (by simp [f,O,π])
  · intro hO
    have hs : surfaceCubes .d2 G.q O = ∅ := by
      rcases hO with hO|hO <;> simp [O,hO,surfaceCubes,WeakExchange.thicken,rim,boundary]
    simp [PlanarCost.interfaceCost,hs]
  intro _ h₁ h₂
  have he : denseCubes G t r ⊆ corners .d2 L G.q := by
    rw [← base_corners]
    exact fun _ ha => (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp ha).1).1
  rw [zero_mul,sub_zero]
  exact hc (u := canonical (d := .d2)) hg (fun _ => permute_valid _)
    (denseCubes G t r) he h₁ h₂ hP (filled_sector hψ hn hP g)

end FromZero.Patch

#print axioms FromZero.Patch.finite_square_near
