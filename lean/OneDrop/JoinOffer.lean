-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.JoinDraw
public import OneDrop.EnsembleFloor
import Mathlib

@[expose] public section
noncomputable section
namespace OneDrop.Shell.Joining
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface ExactHubbard ExactHubbard.Coherent
open WeakExchange.JointState
open scoped Matrix ComplexConjugate

open MeasureTheory Join Leaf Restore Reading
open scoped ComplexOrder


open FromZero (Potential Setup Applies)
open FromZero.Patch (box box_slope box_same adjusted background localRate)

variable {d : Dim} {L : ℕ} [NeZero L] {U μ R c η : ℝ} {D₀ : Setup}
    {Z : Potential d L} {I J Ω S : SetOfSites d L} {f g Ξ : Ensemble d L}

open HubbardRegion (Lattice)
variable {A : Finset (HubbardRegion.Lattice d)} {b : ℝ}

variable {ζ r : ℝ} {a : Parameters d} {s : Drop d}

def target (d : Dim) (ζ r : ℝ) := (RoundDrop.surfaceTerm d + 4*ζ) * r^(d.toNat-1)

structure Offer (a : Parameters d) (s : Drop d) (A : Finset (HubbardRegion.Lattice d))
    (L : ℕ) [NeZero L] (U r ζ η : ℝ) (D₀ : Setup) (hL : 4 ∣ L) {ι : Type}
    [Fintype ι] (π : Law ι) (p : ι → JoinDraw a U A L) : Prop where
  region_eq : IsOmega (polaronR d U) (region a s) A
  fits : 2*padding A + Cut.s₀ d < L
  applies : Applies D₀ U (potential d U hL)
  close : |background d U - exchangeDensity d.toNat| ≤ D₀.C / U
  valid : ∀ i, 0 < π.weight i → (p i).Valid D₀ (potential d U hL) η
  energy : π.mean (fun i => (p i).price D₀ (potential d U hL) η) ≤ target d ζ r
  charge : π.mean (fun i => (p i).deviation r) ≤ ζ/2*r^d.toNat

def Offers (a : Parameters d) (s : Drop d) (U r ζ η : ℝ) : Prop :=
  ∃ A L, ∃ inst : NeZero L, letI := inst
    ∃ D₀ hL, ∃ ι : Type, ∃ inst' : Fintype ι, letI := inst'
      ∃ π : Law ι, ∃ p, Offer a s A L U r ζ η D₀ hL π p

set_option maxHeartbeats 1500000 in
theorem Offers.joined (h : Offers a s U r ζ η)
    (hu : 1 ≤ U) (hc : 32*FromZero.Circuit.runCap d ≤ U)
    (hη : 0 < η) (hmax : target d ζ r + r^(d.toNat-1) ≤ η * (ζ/2*r^d.toNat))
    (hl : ∀ A, IsOmega (polaronR d U) (region a s) A →
      ∀ ρ : ElectronOp ↥A, IsState ρ → NoBoundaryDefects A (a.c * polaronR d U / 2) ρ →
        -(1 * r^(d.toNat-1)) ≤ regionalEnergy d U A ρ) : JoinedAt ζ a s U r := by
  obtain ⟨A,L,inst,D₀,hL,ι,inst',π,p,hp⟩ := h
  letI := inst
  letI := inst'
  let Z := potential d U hL
  let Ω := placed A L
  let M := m₀ d U
  let H := JoinDraw.margin a U
  have hz := hp.applies.2.2.1
  have he (i : ι) : ∃ (Ξ : Ensemble d L) (q : ℝ), 0 < π.weight i →
      ClearRim A H Ξ ∧ 0 ≤ q ∧
      localDeviation Ω (r^d.toNat) Ξ ≤ (p i).deviation r + q ∧
      box Z U M Ξ Ω + η*q ≤ (p i).price D₀ Z η := by
    by_cases hi : 0 < π.weight i
    · obtain ⟨Ξ,q,hq⟩ := (p i).actual hp.applies hp.close (hp.valid i hi) r
      exact ⟨Ξ,q,fun _ => hq⟩
    exact ⟨(p i).f,0,fun h' => (hi h').elim⟩
  choose Ψ q hw using he
  have hfloor (i : ι) (hi : 0 < π.weight i) :
      -r^(d.toNat-1) ≤ box Z U M (Ψ i) Ω := by
    obtain ⟨ρ,hρ⟩ := reads_region hp.fits (Ψ i)
    have hlow := hl A hp.region_eq ρ hρ.state (hρ.boundary (hw i hi).1)
    rw [one_mul,hρ.energy_eq hu hc hz] at hlow
    exact hlow
  have hboth := mean_charge (ζ := ζ) (r := r^d.toNat) (q := q) π hη
    (fun i hi => (hw i hi).2.1) (fun i hi => (hw i hi).2.2.1)
    (fun i hi => (hw i hi).2.2.2) hfloor hp.energy hp.charge hmax
  exact joined_of_placed hu hc hz hp.region_eq hp.fits π Ψ (fun i hi => (hw i hi).1)
    hboth.1 hboth.2

theorem charge_scale (d : Dim) (hζ : 0 < ζ) (hη : 0 < η) :
    ∀ᶠ r : ℝ in atTop, target d ζ r + r^(d.toNat-1) ≤ η*(ζ/2*r^d.toNat) := by
  filter_upwards [eventually_gt_atTop (0:ℝ),
    eventually_ge_atTop ((RoundDrop.surfaceTerm d + 4*ζ+1)/(η*(ζ/2)))] with r hr h
  have hh := (div_le_iff₀' (by positivity)).mp h
  have hd : r^d.toNat = r*r^(d.toNat-1) := by
    rw [← pow_succ',Nat.sub_add_cancel (by cases d <;> decide : 1 ≤ d.toNat)]
  rw [hd,target]
  linarith only [mul_le_mul_of_nonneg_right hh (pow_pos hr (d.toNat-1)).le]

end OneDrop.Shell.Joining
#print axioms OneDrop.Shell.Joining.Offers.joined
#print axioms OneDrop.Shell.Joining.charge_scale
