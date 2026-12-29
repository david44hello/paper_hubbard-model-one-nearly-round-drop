-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.ReadsRegion
public import OneDrop.BoxValue
public import OneDrop.RegionLaw
public import OneDrop.MixJoined
public import OneDrop.LocalRestrict
public import ExactHubbard.TwoSides
import Mathlib

@[expose] public section
noncomputable section
namespace OneDrop.Shell
open HubbardCoexistence HubbardFerro FixedU
open ExactHubbard (Ensemble)
open HubbardRegion (Lattice Space)
open Filter Topology
open scoped Classical

variable {d : Dim} {L : ℕ} [NeZero L] {A : Finset (Lattice d)}
    {U r ζ : ℝ} {a : Parameters d} {s : Drop d}
    {f : Ensemble d L} {ρ : ElectronOp ↥A}

open FromZero.Patch (box)
open FromZero.Circuit (runCap)
open WeakExchange (Law)
variable {C ε : ℝ} {u : ℕ} {hL : 4 ∣ L}

def localDeviation (A : SetOfSites d L) (t : ℝ) (f : Ensemble d L) :=
  f.avg (regionChargeOp A (fun q => |q-t|))

lemma ReadsRegion.energy_eq (h : ReadsRegion A f ρ) (hu : 1 ≤ U)
    (hc : 32*runCap d ≤ U) (hz : (potential d U hL).good U C ε u) :
    regionalEnergy d U A ρ = box (potential d U hL) U (m₀ d U) f (placed A L) := by
  rw [box_value (zero_lt_one.trans_le hu),regionalEnergy,h.charge,
    h.physical hL hu hc (regionalOp_local hz _),card_placed h.fits]

lemma ReadsRegion.charge_eq (h : ReadsRegion A f ρ) (r : ℝ) :
    chargeDeviation d r A ρ = localDeviation (placed A L) (r^d.toNat) f := by
  rw [localDeviation,avg_regionChargeOp]
  have he := local_restrict_charge_law (wrapSite_injective h.fits) h.test
    (fun q => |q-r^d.toNat|)
  refine Eq.trans ?_ he
  unfold chargeDeviation
  simp only [Fintype.card_coe]

/-- All draws can be taken on a larger common torus. No approximation
is made when returning to the matrix on the prescribed lattice region. -/
theorem joined_of_placed (hu : 1 ≤ U) (hc : 32*runCap d ≤ U)
    (hz : (potential d U hL).good U C ε u)
    (hA : IsOmega (polaronR d U) (region a s) A) (hsize : 2*padding A + Cut.s₀ d < L)
    {ι : Type} [Fintype ι] (π : Law ι) (Ψ : ι → Ensemble d L)
    (hbd : ∀ i, 0 < π.weight i → ClearRim A (a.c * polaronR d U / 2) (Ψ i))
    (he : π.mean (fun i => box (potential d U hL) U (m₀ d U) (Ψ i) (placed A L)) ≤
      (RoundDrop.surfaceTerm d + 4*ζ)*r^(d.toNat-1))
    (hq : π.mean (fun i => localDeviation (placed A L) (r^d.toNat) (Ψ i)) ≤ ζ*r^d.toNat) :
    JoinedAt ζ a s U r := by
  choose Ξ hΞ using fun i => reads_region hsize (Ψ i)
  refine joinedAt_of_mean hA π Ξ (fun i _ => (hΞ i).state)
    (fun i hi => (hΞ i).boundary (hbd i hi)) ?_ ?_
  · simp_rw [fun i => (hΞ i).energy_eq hu hc hz]
    exact he
  simp_rw [fun i => (hΞ i).charge_eq r]
  exact hq

end OneDrop.Shell
#print axioms OneDrop.Shell.joined_of_placed
