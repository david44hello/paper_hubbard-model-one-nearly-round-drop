-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.WindowsSelection
public import SquareTJ.Statements2D

@[expose] public section
noncomputable section
namespace OneDrop.Windows
open Filter Topology HubbardCoexistence HubbardFerro
open OneDrop.Transfer SquareTJ.Statements2D
open scoped Classical
variable {d : Dim} {w : Scales d}

/-- The first step of the chosen window satisfies K (3.1) and the
endpoint fits every rounded width, uniformly in the torus side. -/
theorem Chosen.fits (hw : Chosen w) :
    ∀ᶠ R : ℝ in atTop, ∀ L q : ℕ, 8 ≤ (L:ℝ)/R → 1 ≤ (q:ℝ)/R →
    Eq31Pointwise (1/10) R w.n (w.s R) L ∧ (2:ℕ)^w.n*w.s R ≤ q := by
  filter_upwards [hw.2.1.2 (1/10) (by norm_num),w.shrinking.eventually_le_const one_pos,
    eventually_gt_atTop (0:ℝ)] with R hside hstop hR
  intro L q hL hq
  have he : (((2:ℕ)^w.n*w.s R:ℕ):ℝ) ≤ R := (div_le_one hR).mp hstop
  have ht : 8 * (((2:ℕ)^w.n*w.s R:ℕ):ℝ) ≤ L :=
    (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 8)).trans ((le_div_iff₀ hR).mp hL)
  refine ⟨⟨w.blocks,w.first R hR,hside.1,hside.2,?_⟩,
    Nat.cast_le.mp (he.trans ((one_le_div hR).mp hq))⟩
  rw [pow_add,mul_comm ((2:ℕ)^w.n),mul_assoc]
  exact_mod_cast ht

theorem exists_fitting (d : Dim) (n : ℕ) (hn : 1 ≤ n) :
    ∃ w : Scales d, w.n = n ∧ Chosen w ∧
      ∀ᶠ R : ℝ in atTop, ∀ L q : ℕ, 8 ≤ (L:ℝ)/R → 1 ≤ (q:ℝ)/R →
        Eq31Pointwise (1/10) R n (w.s R) L ∧ (2:ℕ)^n*w.s R ≤ q := by
  obtain ⟨w,rfl,hw,_⟩ := exists_chosen d n hn
  exact ⟨w,rfl,hw,hw.fits⟩

end OneDrop.Windows
#print axioms OneDrop.Windows.exists_fitting
