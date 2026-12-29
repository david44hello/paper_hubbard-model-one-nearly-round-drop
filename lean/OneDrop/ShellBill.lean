-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.ShellBillCore
public import OneDrop.TailBill
import Mathlib

@[expose] public section
noncomputable section

namespace OneDrop.Shell

open HubbardCoexistence HubbardFerro HubbardSurface
open HubbardRegion (Space Lattice)
open HubbardRegion.Trial (Profile)
open OneDrop.Transfer
open ExactHubbard (Ensemble)
open FromZero (Potential)
open FromZero.Patch (box background localRate)
open scoped Classical

variable {d : Dim} {a : Parameters d} {ζ r R : ℝ} {s : Drop d}
    {A : Finset (Lattice d)} {ι : Type} [Fintype ι]
    {H f : Space d → Bundle ι} {K ψ φ W : Space d → ℝ} {m t : ℝ}
    {P : Profile d} {h M : ℝ} {l : ℕ} {Φ : ElectronOp ↥A}
    {L : ℕ} [NeZero L] {Z : Potential d L} {g : Ensemble d L}
    {U C ε η : ℝ} {r₁ : ℕ}

/-- The sampled state pays the raw kinetic and density sum on any selection
of sites, with the error proportional to the selected volume. -/
theorem Sampled.box_bill {hs : SmoothAt ζ a r s} {hA : IsOmega R (region a s) A}
    (hΦ : Sampled P hs hA H ψ h l M Φ)
    (hrow : SamplePlan a r s K m t f H φ ψ)
    (hRU : R = polaronR d U) (hsize : 2 * padding A + Cut.s₀ d < L)
    (hg : ∀ i, g.v i ∈ projectedSpace (FixedU.V d L))
    (havg : ∀ T : FixedU.Op d L,
      g.avg T = stateExpect (pullOp (spinMap (wrapSite A L)) T) Φ)
    (hz : Z.good U C ε r₁) (hc : 0 < C) (he : 0 ≤ ε) (hu : 0 < U)
    (hR : 1 ≤ R) (hR' : seaSamplingThreshold d ≤ R) (hh : 0 ≤ h)
    (hk : ∀ x : ↥A, R ^ d.toNat * (R ^ 2 * rightKineticAt A Φ x) ≤
      W (scaledPoint R x.val) + η)
    (B : Finset ↥A) (μ : ℝ) :
    let err := η + kappaConst d * (h * a.C ^ 2) +
      (|μ - kappaConst d| + localRate d C / R ^ d.toNat) * massCap a +
      |background d U - exchangeDensity d.toNat| + ε
    box Z U μ g (B.image (wrapSite A L)) ≤
      (∑ x ∈ B, (W (scaledPoint R x.val) - kappaConst d * rawRho H ψ (scaledPoint R x.val) +
        exchangeDensity d.toNat)) / R ^ d.toNat + err * (B.card / R ^ d.toNat) := by
  refine projected_shell_bill (σ := reducedRho H ψ h) (ρ := rawRho H ψ)
    (cap := massCap a) (δ := h * a.C ^ 2) hRU hR hsize hz hu hc he
    hΦ.dressed.state hΦ.dressed.range hg havg ?_ ?_ hk B μ
  · exact fun x => (hΦ.dressed.vacancy x).trans (hrow.diagonal hR' A h x)
  intro z
  obtain ⟨h₀, h₁, h₂, hd⟩ := reducedRho_bounds hrow hh z
  exact ⟨h₀, h₁.trans h₂, hd⟩

#print axioms Sampled.box_bill

end OneDrop.Shell
