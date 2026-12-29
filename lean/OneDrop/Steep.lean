-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.Model
public import Mathlib

@[expose] public section
noncomputable section

namespace OneDrop.Steep
open HubbardCoexistence HubbardFerro FixedU Filter Topology
open scoped Classical

def domain (d : Dim) (U : ℝ) :=
  Set.Icc (-(polaronR d U ^ d.toNat)) (polaronR d U ^ d.toNat)

def volume (d : Dim) (U : ℝ) (L : ℕ) :=
  (torusSites d L : ℝ) / polaronR d U ^ d.toNat

/-- The independent natural number n counts electrons, not holes.
This includes the sectors above half filling. -/
def minimum (d : Dim) (U : ℝ) (L n : ℕ) [NeZero L] :=
  groundEnergy (hubbardModelOp (torusGraph d.toNat L) U)
    (electronSector (V d L × Fin 2) n)

/-- Thermodynamic excess of the physical Hubbard model in the units
of the paper. Subtracting the finite undoped minimum removes the
background at exactly zero density. -/
def Limit (d : Dim) (U : ℝ) (E : ℝ → ℝ) : Prop :=
  ∀ ρ ∈ domain d U, ∀ ε : ℝ, 0 < ε → ∃ τ : ℝ, 0 < τ ∧
    ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], IsEvenTorusSize L →
    ∀ n ≤ 2 * torusSites d L,
      let N := torusSites d L
      let h := (N : ℝ) - n
      |h / volume d U L - ρ| < τ →
      |polaronR d U ^ 2 * (minimum d U L n -
        minimum d U L N + 2 * d.toReal * h) / volume d U L -
        E ρ| ≤ ε

/-- A positive initial segment as in (1.2), with slope in scaled units. -/
def Ray (d : Dim) (U : ℝ) (E : ℝ → ℝ) (m : ℝ) : Prop :=
  ∃ r : ℝ, 0 < r ∧ r ≤ polaronR d U ^ d.toNat ∧
    ∀ ρ ∈ Set.Icc (0:ℝ) r, E ρ = m * ρ

def edge (d : Dim) (ν : ℝ) := (1 + ν/2) * rhoStarConst d

def Bound (d : Dim) (U : ℝ) (E : ℝ → ℝ) (m ν c ε : ℝ) : Prop :=
  ∀ ρ ∈ domain d U, c * max (ρ - edge d ν) 0 - ε ≤ E ρ - m * ρ

/-- Equation (2.4) inside the proof of Lemma 2.4. The exact scaled
slope is fixed by a positive affine interval. -/
def exactSteepness (d : Dim) : Prop :=
  ∀ ν ∈ Set.Ioo (0:ℝ) 1, ∃ c : ℝ, 0 < c ∧
    ∀ᶠ U : ℝ in atTop, ∀ E : ℝ → ℝ, Limit d U E →
      ∀ m : ℝ, Ray d U E m → Bound d U E m ν c 0

/-- The Hubbard specialization needed at positive temperature.
The coefficient is chosen before the additive error and is uniform
in the full signed density interval. -/
def kappaSteepness (d : Dim) : Prop :=
  ∀ b ∈ Set.Ioo (0:ℝ) 1, ∃ c : ℝ, 0 < c ∧
    ∀ ζ : ℝ, 0 < ζ → ∀ᶠ U : ℝ in atTop,
      ∀ E : ℝ → ℝ, Limit d U E → Bound d U E (kappaConst d) b c ζ

/-- The large-U linearity and slope convergence used from the
zero-doping theorem, in the normalization of (1.2). -/
def InitialSlopes (d : Dim) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ U : ℝ in atTop,
    ∀ E : ℝ → ℝ, Limit d U E →
      ∃ m : ℝ, Ray d U E m ∧ |m - kappaConst d| ≤ ε

/-- Particle-hole symmetry for the thermodynamic function. -/
def Symmetry (d : Dim) : Prop :=
  ∀ᶠ U : ℝ in atTop, ∀ E : ℝ → ℝ, Limit d U E →
    ∀ ρ ∈ Set.Icc (0:ℝ) (polaronR d U ^ d.toNat),
      E (-ρ) = E ρ + polaronR d U ^ 2 * (U - 4*d.toReal) * ρ

/-- Above the threshold absorb the slope error into half the positive
part. Below it only a bounded interval pays an additive error. -/
theorem replace_slope {x t y c m κ ε : ℝ} (hx : 0 ≤ x) (ht : 0 < t)
    (_hc : 0 < c) (hm : |m-κ| ≤ min (c/2) (ε/t))
    (he : c * max (x-t) 0 ≤ y - m*x) :
    c/2 * max (x-t) 0 - ε ≤ y - κ*x := by
  have hb := (neg_le_abs (m-κ)).trans hm
  have hb' : κ - m ≤ min (c/2) (ε/t) := by linarith only [hb]
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hb'
  have h₃ := (le_div_iff₀ ht).mp h₂
  rcases le_total t x with h|h
  · rw [max_eq_left (sub_nonneg.mpr h)] at he ⊢
    linarith only [mul_le_mul_of_nonneg_right h₁ (sub_nonneg.mpr h), h₃, he]
  · rw [max_eq_right (sub_nonpos.mpr h)] at he ⊢
    have h₄ : 0 ≤ ε / t := (abs_nonneg _).trans (hm.trans (min_le_right _ _))
    have h₅ := (mul_le_mul_of_nonneg_right h₂ hx).trans
      (mul_le_mul_of_nonneg_left h h₄)
    rw [div_mul_cancel₀ _ ht.ne'] at h₅
    linarith only [he,h₅]

/-- Passage from (2.4) to the version tilted by κ. The negative side
is controlled by particle-hole symmetry, without multiplying a small
additive error by the length of the expanding interval. -/
theorem kappa_of_exact {d : Dim} (hρ : 0 < rhoStarConst d)
    (hk : 0 ≤ kappaConst d) (h0 : InitialSlopes d) (hs : Symmetry d)
    (he : exactSteepness d) : kappaSteepness d := by
  intro b hb
  obtain ⟨c,hc,H⟩ := he b hb
  refine ⟨c/2,half_pos hc,?_⟩
  intro ζ hζ
  have ht : 0 < edge d b := mul_pos (by linarith [hb.1]) hρ
  filter_upwards [H,hs,h0 (min (c/2) (ζ / edge d b))
    (lt_min (half_pos hc) (div_pos hζ ht)),eventually_ge_atTop (4*d.toReal)]
    with U hbound hsym hslopes hU
  intro E hE
  obtain ⟨m,hr,hm⟩ := hslopes E hE
  have hf := hbound E hE m hr
  have hpos (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ polaronR d U ^ d.toNat) :
      c/2 * max (x - edge d b) 0 - ζ ≤ E x - kappaConst d * x := by
    apply replace_slope hx ht hc hm
    simpa only [sub_zero] using hf x ⟨by linarith, hx'⟩
  intro x hx
  rcases le_total 0 x with h|h
  · exact hpos x h hx.2
  · have hn : 0 ≤ -x := neg_nonneg.mpr h
    have hn' : -x ≤ polaronR d U ^ d.toNat := neg_le.mp hx.1
    have hp := hpos (-x) hn hn'
    have hph := hsym E hE (-x) ⟨hn,hn'⟩
    rw [neg_neg] at hph
    rw [max_eq_right (by linarith : x - edge d b ≤ 0)]
    have hc' := mul_nonneg (half_pos hc).le (le_max_right (-x-edge d b) 0)
    have hcorr := mul_nonneg (mul_nonneg (sq_nonneg (polaronR d U))
      (sub_nonneg.mpr hU)) hn
    linarith only [hc',hp,hph,hcorr,mul_nonneg hk hn]

end OneDrop.Steep
#print axioms OneDrop.Steep.kappa_of_exact
