-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.SeamInside
public import OneDrop.LocalCharge
public import OneDrop.ClipEqual
public import OneDrop.PlacedJoin
public import OneDrop.BoxValue
public import OneDrop.RegionLaw
public import OneDrop.JoinCollapse
public import OneDrop.JoinUpper
public import FromZero.ClipEnergy
public import WeakExchange.JointHotCutBridge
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

/-- A choice of retained shell I, dense region J, and the hot cut S.
The first marginal may be modified at the hot cut. The second is exact. -/
structure JoinDraw (a : Parameters d) (U : ℝ) (A : Finset (HubbardRegion.Lattice d)) (L : ℕ) [NeZero L] where
  I : SetOfSites d L
  J : SetOfSites d L
  S : SetOfSites d L
  f : Ensemble d L
  g : Ensemble d L
  c : ℝ

namespace JoinDraw
variable (p : JoinDraw a U A L)

def margin (a : Parameters d) (U : ℝ) := a.c * polaronR d U / 2

structure Valid (p : JoinDraw a U A L) (D₀ : Setup) (Z : Potential d L) (η : ℝ) : Prop where
  geometry : JoinFit D₀ p.I p.J p.S A (polaronR d U) (margin a U)
  clean : ClearRim A (margin a U) p.f
  noDouble : ∀ x ∈ p.I ∩ placed A L, p.f.avg (doubleOp x) = 0
  join : Seam Z U (m₀ d U - η) (adjusted d D₀ U (m₀ d U - η)) (polaronR d U)
    p.I p.J p.S p.f p.g p.c

def price (D₀ : Setup) (Z : Potential d L) (η : ℝ) :=
  regionPrice D₀ Z U (m₀ d U) η p.I p.J A p.f p.g p.c

def deviation (r : ℝ) := localDeviation p.J (r^d.toNat) p.g

theorem actual (ha : Applies D₀ U Z)
    (hclose : |background d U - exchangeDensity d.toNat| ≤ D₀.C / U)
    (h : p.Valid D₀ Z η) (r : ℝ) :
    ∃ (Ξ : Ensemble d L) (q : ℝ), ClearRim A (margin a U) Ξ ∧ 0 ≤ q ∧
      localDeviation (placed A L) (r^d.toNat) Ξ ≤ p.deviation r + q ∧
      box Z U (m₀ d U) Ξ (placed A L) + η*q ≤ p.price D₀ Z η := by
  obtain ⟨Ξ,hb,hg,hd,he⟩ := h.join.inside ha hclose h.geometry h.clean h.noDouble
  have hj := h.geometry.dense
  refine ⟨Ξ,excessCharge (placed A L) p.J Ξ,hb,
    avg_charge_sub_nonneg_of_no_doubles Ξ hj hd,?_,he⟩
  have hh := avg_regionChargeOp_abs_sub_le_of_no_doubles Ξ hj hd (r^d.toNat)
  rw [hg _ (Finset.Subset.refl _) _ (localOn_regionChargeOp _ _)] at hh
  exact hh

end JoinDraw

lemma mean_charge {ι : Type} [Fintype ι] (π : Law ι) {E Q e b q : ι → ℝ}
    {T F r η ζ : ℝ} (hη : 0 < η)
    (h₀ : ∀ i, 0 < π.weight i → 0 ≤ q i)
    (hQ : ∀ i, 0 < π.weight i → Q i ≤ b i + q i)
    (hE : ∀ i, 0 < π.weight i → E i + η*q i ≤ e i)
    (hl : ∀ i, 0 < π.weight i → -F ≤ E i)
    (hp : π.mean e ≤ T) (hb : π.mean b ≤ ζ/2*r)
    (hsize : T + F ≤ η * (ζ/2*r)) :
    π.mean E ≤ T ∧ π.mean Q ≤ ζ*r := by
  have h₁ := (π.mean_le hE).trans hp
  rw [Law.mean_add,Law.mean_scale] at h₁
  have h₂ := π.mean_le hQ
  rw [Law.mean_add] at h₂
  have h₃ := π.mean_le hl
  have h₄ := π.mean_le h₀
  rw [Law.mean_const] at h₃ h₄
  have hq : π.mean q ≤ ζ/2*r := by
    apply le_of_mul_le_mul_left _ hη
    linarith only [h₁,h₃,hsize]
  exact ⟨by linarith only [h₁,mul_nonneg hη.le h₄],by linarith only [h₂,hb,hq]⟩

end OneDrop.Shell.Joining
#print axioms OneDrop.Shell.Joining.JoinDraw.actual
#print axioms OneDrop.Shell.Joining.mean_charge
