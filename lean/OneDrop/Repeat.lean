-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.AffineCut
public import OneDrop.ClearMove

@[expose] public section
noncomputable section
namespace OneDrop.Clearing

open Filter Topology HubbardCoexistence HubbardFerro FixedU
open ExactHubbard (Ensemble)
open WeakExchange (Law Region)
open WeakExchange.Outside (unifSiteLaw)
open FromZero (Potential)
open scoped Classical

variable {d : Dim} {L : ℕ} [NeZero L] {U R C ε : ℝ}

open ExactHubbard.Join
open FromZero.Patch
open OneDrop.Torus
open FromZero (Applies Setup)
open ExactHubbard (volume)
variable {f : Ensemble d L} {Z : Potential d L} {K μ : ℝ}

def charge (f : Ensemble d L) := f.avg (ExactHubbard.chargeOp (d := d) Finset.univ)

/-- A box already prepared for repetition. Each component has a fixed
charge and all sites within the seam are singly occupied. -/
def Prepared (R : ℝ) (t : V d L) (f : Ensemble d L) : Prop :=
  (∀ i, Definite (f.v i)) ∧
    ∀ x : V d L, (MeanMask.gap t x : ℝ) ≤ R → ∀ i,
      emptyOp x (f.v i) = 0 ∧ doubleOp x (f.v i) = 0

theorem prepared {h : ℕ} (hr : 0 < R) (t : V d L)
    (hf : ∀ i, f.v i ∈ sectorH d L h) :
    Prepared R t (clear R t f) :=
  ⟨clear_definite R t (fun i => ⟨_,hf i⟩),fun _ hx => clear_site f hr hx⟩

/-- The remaining tiling construction. The error is paid per copy.
There is no hypothesis about any thermodynamic limit in this statement. -/
def Repeated (Z : Potential d L) (U ε : ℝ) (f : Ensemble d L) : Prop :=
  ∀ m₀ : ℕ, ∃ m : ℕ, m₀ ≤ m ∧ 1 ≤ m ∧
    ∃ inst : NeZero (m*L), let _ := inst; IsEvenTorusSize (m*L) ∧
    ∃ D : Setup, ∃ Z' : Potential d (m*L), Applies D U Z' ∧
    ∃ g : Ensemble d (m*L),
      charge g = (m:ℝ)^d.toNat * charge f ∧
      Cut.torusEnergy Z' U g ≤
        (m:ℝ)^d.toNat * (Cut.torusEnergy Z U f + ε * ell d U L ^ (d.toNat-1))

def RepeatLaw (d : Dim) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ U : ℝ in atTop,
    ∀ (L : ℕ) [NeZero L] (hL : upperSide L), 1 ≤ ell d U L →
      ∀ (t : V d L) (f : Ensemble d L), Prepared (polaronR d U) t f →
        Repeated (Cut.potential d U hL.2) U ε f

theorem repeated_floor (hu : 0 < U) (hr : Repeated Z U ε f) {p : ℝ}
    (hs : ∀ x ∈ Steep.domain d U, μ*x-p ≤ Steep.physical d U x) :
    -p * volume d U L ≤ testCost Z U μ f + ε * ell d U L ^ (d.toNat-1) := by
  let E := testCost Z U μ f + ε * ell d U L ^ (d.toNat-1)
  have hlower (δ : ℝ) (hδ : 0 < δ) : -(p+δ) * volume d U L ≤ E := by
    obtain ⟨N,hN⟩ := eventually_atTop.mp (torusEnergy_affine d hu hδ)
    obtain ⟨m,hm,hm',inst,hev,D,Z',hZ',g,hc,hg⟩ := hr N
    letI : NeZero (m*L) := inst
    have hl := (hN (m*L) (hm.trans (Nat.le_mul_of_pos_right m (NeZero.pos L)))
      hev μ p hs D Z' hZ' g).trans hg
    have hv : volume d U (m*L) = (m:ℝ)^d.toNat * volume d U L := by
      simp only [volume,torusSites,mul_pow,Nat.cast_mul,Nat.cast_pow,mul_div_assoc]
    unfold charge at hc
    rw [hc,hv] at hl
    apply le_of_mul_le_mul_left _ (pow_pos (Nat.cast_pos.mpr hm' : (0:ℝ) < m) d.toNat)
    unfold E testCost
    linarith only [hl]
  by_contra! h
  have hv := FromZero.volume_pos d L hu
  let δ := (-p * volume d U L - E) / (2*volume d U L)
  have hδ : 0 < δ := div_pos (sub_pos.mpr h) (by positivity)
  have he : δ * (2 * volume d U L) = -p * volume d U L - E :=
    div_mul_cancel₀ _ (by positivity)
  change E < -p * volume d U L at h
  linarith only [hlower δ hδ,he,h]

end OneDrop.Clearing
#print axioms OneDrop.Clearing.repeated_floor
