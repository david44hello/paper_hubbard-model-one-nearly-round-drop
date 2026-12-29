-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.CutTrace
public import OneDrop.DeepRho
public import OneDrop.ScaleTransfer
public import RoundDrop.Witness

@[expose] public section
noncomputable section
namespace OneDrop.Pairs

open Filter Topology MeasureTheory HubbardCoexistence HubbardFerro FixedU
open HubbardRegion (Space)
open RoundDrop (Orbitals surfaceTerm surfaceScale stretch)
open OneDrop.Transfer OneDrop.ScaleTransfer
open scoped Classical InnerProductSpace ENNReal

variable {d : Dim} {L : ℕ} [NeZero L] {A : Trial d L} {f : Vec d L}

/-- The data after opening at a specified seam, replacing the
compressed sea, and retaining a set of exact sea sites. -/
structure Opened (d : Dim) where
  P : Lines d
  g : LatticePair P
  S : Finset (SiteZ d)
  p : HubbardRegion.Direction

namespace Opened

def energy (B : Opened d) (w : Scales d) (R α' : ℝ) :=
  B.g.transferEnergy w R α'

def error (B : Opened d) (w : Scales d) (R α' ξ D C : ℝ) :=
  ξ * V₀ R D (B.energy w R α') B.P.Ω B.S + C / D ^ 2 * V₁ R D B.S

def mismatch (B : Opened d) (w : Scales d) (R α' ξ D C : ℝ) (n : ℝ) (F : Set (Space d)) :=
  let V := ξ * V₀ R D (B.energy w R α') B.P.Ω B.S
  let T := B.energy w R α' + B.error w R α' ξ D C
  (V + |w.rho R - rhoStarConst d| * volume.real (deep R D B.S) + |B.g.trace - n|) +
    (V + T / RoundDrop.aCost d + volume.real (symmDiff (cells d R B.P.Ω) F))

/-- All costs on the right concern only the opened pair. Both conclusions
apply to one and the same transferred state. -/
theorem bounds {B : Opened d} {w : Scales d} {R α' ξ D C C₀ : ℝ}
    {u : Orbitals d} (hR : 0 < R) (ht : transferConclusion w R α' ξ D C C₀ B.g B.S B.p u)
    (hpos : 0 ≤ u.excess) (n : ℝ) {F : Set (Space d)} (hF : volume F ≠ ⊤) :
    u.excess ≤ B.energy w R α' + B.error w R α' ξ D C ∧
    |u.trace - n| + volume.real (symmDiff u.occupied F) ≤ B.mismatch w R α' ξ D C n F := by
  have ha : 0 < RoundDrop.aCost d := HubbardSurface.Sec1.exchangeDensity_pos d
  have he : u.excess ≤ B.energy w R α' + B.error w R α' ξ D C := by
    unfold error energy
    rw [← add_assoc]
    exact (le_add_of_nonneg_right (mul_nonneg ha.le measureReal_nonneg)).trans ht.2.1
  refine ⟨he,add_le_add (trace_bound hR ht n) ?_⟩
  let V := ξ * V₀ R D (B.energy w R α') B.P.Ω B.S
  have hv : 0 ≤ V := by
    have hx : 0 ≤ ξ * V₀ R D (B.energy w R α') B.P.Ω B.S :=
      measureReal_nonneg.trans ht.2.2.1
    exact hx
  have hT := hpos.trans he
  have h := symmDiff_bound hR ht hpos hF
  change volume.real (symmDiff u.occupied F) ≤
    V + (B.energy w R α' + B.error w R α' ξ D C) / RoundDrop.aCost d +
      volume.real (symmDiff (cells d R B.P.Ω) F)
  have hnn := add_nonneg (add_nonneg hv (div_nonneg hT ha.le))
    (show 0 ≤ volume.real (symmDiff (cells d R B.P.Ω) F) from measureReal_nonneg)
  rw [measureReal_def,← ENNReal.toReal_ofReal hnn]
  apply ENNReal.toReal_mono ENNReal.ofReal_ne_top
  unfold error
  rw [← add_assoc (B.energy w R α')]
  exact h

end Opened

end OneDrop.Pairs
#print axioms OneDrop.Pairs.Opened.bounds
