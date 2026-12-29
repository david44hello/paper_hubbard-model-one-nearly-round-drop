-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.WallChoice
import Mathlib

@[expose] public section
noncomputable section
namespace OneDrop.Shell

open MeasureTheory Filter Topology HubbardCoexistence HubbardFerro HubbardSurface
open HubbardRegion (Space Spinor Direction Lattice pauliProject)
open RoundDrop RoundDrop.Faces
open scoped Classical ENNReal InnerProductSpace ContDiff

open OneDrop.Transfer

variable {d : Dim} {W : Poly d} {r s : ℝ} {c : Layer d}

variable {ζ B D C t : ℝ} {p : Direction} {φ ψ : Space d → ℝ} {w : Layer d} {u v : Orbitals d}

open HubbardSurface.Sec1
variable {M₀ V : ℝ}

open HubbardRegion (alpha alpha_pos alpha_le_one)
open OneDrop.Nodal (HilbertH1 total gradSq)
variable {ι : Type} [Fintype ι] {f : Space d → Bundle ι}
    {g : Fin d.toNat → Space d → Bundle ι} {n : Space d → Direction} {A : Set (Space d)}
    {U δ : ℝ}

open OneDrop.SmoothShift (dir smooth)
variable {K : Space d → ℝ} {G : Space d → Bundle ι} {θ ε t₀ m Λ J : ℝ}

variable {b b₀ c₀ H₀ : ℝ} {O : Set (Space d)} {H : Space d → Bundle ι}

variable {a : Parameters d} {I : Finset (Lattice d)}

variable {Q : ℝ}

structure SamplePlan (a : Parameters d) (r : ℝ) (s : Drop d)
    (K : Space d → ℝ) (m t : ℝ) (f H : Space d → Bundle ι) (φ ψ : Space d → ℝ) : Prop where
  coat : Coating a r s H ψ
  wall_smooth : ContDiff ℝ ∞ H
  wall_jets : ∀ k : ℕ, k ≤ 4 → ∀ x, ‖iteratedFDeriv ℝ k H x‖ ≤ a.C
  psi_smooth : ContDiff ℝ ∞ ψ
  psi_jets : ∀ k : ℕ, k ≤ 4 → ∀ x, ‖iteratedFDeriv ℝ k ψ x‖ ≤ a.C
  scale : t ∈ Set.Icc m 1
  square : MemLp f 2 volume
  measurable : Measurable f
  phi : Measurable φ
  phi_range : ∀ x, φ x ∈ Set.Icc (0:ℝ) 1
  psi_range : ∀ x, ψ x ∈ Set.Icc (0:ℝ) 1
  overlap : ∀ x y, dist x y ≤ t → φ y^2 + ψ x^2 ≤ 1
  reserve : Reserve f φ
  projected : ∀ x, ∃ b ∈ Set.Icc (0:ℝ) 1, ∃ n : Direction, ‖n‖ = 1 ∧
    ∀ i, H x i = b • pauliProject n (smooth K t f x i)

def SampleReady (a : Parameters d) (r : ℝ) (s : Drop d)
    (K : Space d → ℝ) (m : ℝ) : Prop :=
  ∃ (k : ℕ) (t : ℝ) (f H : Space d → Bundle (Fin k)) (φ ψ : Space d → ℝ),
    SamplePlan a r s K m t f H φ ψ

lemma coated_between (hs : SmoothSwitch D t₀ C (level W r) φ ψ)
    (hD : 10 ≤ D) (he : ε ∈ Set.Ioc (0:ℝ) (1/10)) (b : ℝ)
    (hoff : ∀ x, 5*D+1 < |level W r x| → G x = 0) :
    {x | 5*D+2 < level W r x} ⊆ coated (projected ε b G) ψ ∧
      coated (projected ε b G) ψ ⊆ {x | -(5*D+2) < level W r x} := by
  constructor
  · intro x hx
    change 5*D+2 < level W r x at hx
    exact Or.inr (ne_of_eq_of_ne (hs.psi_one x (by linarith)) one_ne_zero)
  intro x hx
  change -(5*D+2) < level W r x
  by_contra! hk
  rcases hx with hx|hx
  · have hz := hoff x (by linarith only [hk,neg_le_abs (level W r x)])
    exact hx (norm_le_zero_iff.mp ((norm_maskApply_le he (chosenRadius b G x) (G x) (G x)).trans_eq
      (norm_eq_zero.mpr hz)))
  exact hx (hs.psi_zero x (by linarith))

def GridFits (W : Poly d) (r h c C : ℝ) : Prop :=
  ∀ S : Set (Space d), {x | h < level W r x} ⊆ S → S ⊆ {x | -h < level W r x} →
    ∃ I : Finset (Lattice d), let O := cubesOf c I
      (∀ x ∈ closure S, ∀ y ∉ O, c ≤ dist x y) ∧
      (∀ x ∈ O, ∃ y ∈ S, dist x y ≤ 6*c) ∧
      OptimalBalls.perimeter O ≤ ENNReal.ofReal (C*r^(d.toNat-1))

theorem GridFits.mono (h : GridFits W r H₀ c₀ C) (hr : 0 < r) (hC : C ≤ J) :
    GridFits W r H₀ c₀ J := by
  intro S hi ho
  obtain ⟨I,h₁,h₂,h₃⟩ := h S hi ho
  exact ⟨I,h₁,h₂,h₃.trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right hC (pow_pos hr _).le))⟩

def Jets (d : Dim) (b₀ ε J E : ℝ) : Prop :=
  ∀ b ∈ Set.Icc b₀ 1, ∀ {ι : Type} [Fintype ι]
      (G : Space d → Bundle ι), ContDiff ℝ ∞ G →
      (∀ n : ℕ, n ≤ 5 → ∀ x, ‖iteratedFDeriv ℝ n G x‖ ≤ E) →
      ∀ n : ℕ, n ≤ 4 → ∀ x : Space d,
        ‖iteratedFDeriv ℝ n (projected ε b G) x‖ ≤ J ∧
        ‖iteratedFDeriv ℝ n (momentField G) x‖ ≤ J ∧
        (b₀ ^ 2 / 8 ≤ ‖momentField G x‖ →
          ‖iteratedFDeriv ℝ n (momentLine G) x‖ ≤ J)

def KernelJets (d : Dim) (J C L : ℝ) : Prop :=
  ∀ {ι : Type} [Fintype ι] (H : Space d → Bundle ι)
      (p : Direction) (ψ : Space d → ℝ), ContDiff ℝ ∞ H →
      (∀ n : ℕ, n ≤ 4 → ∀ x, ‖iteratedFDeriv ℝ n H x‖ ≤ J) →
      ‖p‖ = 1 → ContDiff ℝ ∞ ψ →
      (∀ n : ℕ, n ≤ 4 → ∀ x, ‖iteratedFDeriv ℝ n ψ x‖ ≤ C) →
      ContDiff ℝ ∞ (coatKernel H p ψ) ∧
      (∀ n : ℕ, n ≤ 4 → ∀ x, ‖iteratedFDeriv ℝ n (coatKernel H p ψ) x‖ ≤ L)

/-- All quantitative choices except the dilation threshold. -/
structure Recipe (a : Parameters d) (B ζ M₀ D t₀ Q δ m : ℝ) (K : Space d → ℝ) where
  budget : Allowance a.W B ζ D t₀ Q δ
  kernel : SmoothKernel K
  C : ℝ
  Λ : ℝ
  θ : ℝ
  ε : ℝ
  E : ℝ
  J : ℝ
  L : ℝ
  bound : C ≤ a.C
  switch : ∀ r : ℝ, 0 < r → ∃ φ ψ : Space d → ℝ, SmoothSwitch D t₀ C (level a.W r) φ ψ
  cone : ε ∈ Set.Ioc (0:ℝ) (1/10)
  ratio : θ ∈ Set.Ioc (0:ℝ) 1
  motion : Motion ε L
  move_pos : 0 < L
  small : 4*smallSetFee Λ ε θ ≤ ε^2
  energy : energyFee d (maxInput d ζ M₀) Λ ε θ L ≤ δ
  loss : (8/ε^2+1)*(Λ+2)*θ^2 ≤ δ
  spill : θ^2 ≤ δ
  scale : 0 < m
  choose : ∀ {V : ℝ} {Ω : Set (Space d)} {ι : Type} [Fintype ι] {f : Space d → Bundle ι},
    RawField f Ω V (maxInput d ζ M₀) m →
    ∃ t ∈ Set.Icc m t₀, Regular f (smooth K t f) Ω V Λ t θ
  rawCap : ∀ t : ℝ, m ≤ t → ∀ {ι : Type} [Fintype ι] {f : Space d → Bundle ι}
    {Ω : Set (Space d)} {V : ℝ}, RawField f Ω V (maxInput d ζ M₀) m →
    ∀ n : ℕ, n ≤ 5 → ∀ x, ‖iteratedFDeriv ℝ n (smooth K t f) x‖ ≤ E
  jets : Jets d (θ*m) ε J E
  jet_pos : 0 < J
  jet_le : max 1 J ≤ a.C
  kernelJets : KernelJets d J C a.C
  mesh : 6*a.c ≤ 1
  threshold : J * (6*a.c) ≤ (θ*m)^2 / 4
  depth : 5*D+3 ≤ a.D
  radius : ∀ r : ℝ, 0 < r → ∀ x, -(5*D+3) < level a.W r x →
    Metric.infDist x (body a r) ≤ a.D

end OneDrop.Shell
#print axioms OneDrop.Shell.coated_between
