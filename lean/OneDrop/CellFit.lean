-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.Pairs
public import FromZero.PlaneGeometry

@[expose] public section
noncomputable section

namespace OneDrop.Pairs

open Filter HubbardCoexistence WeakExchange
open SquareTJ.Statements2D (largeCellSide2D)

/-- Both measurement sizes in Proposition 3.4 fit the same base grid.
The threshold is uniform in the dimension, torus side and rounded width. -/
theorem measurement_cells_eventually {w S : ℝ} (hw : 1 ≤ w) (hS : 1000 * w ≤ S) :
    ∀ᶠ R : ℝ in atTop, ∀ (_d : Dim) (L : ℕ) [NeZero L] (q : ℕ),
      8 * q ≤ L → (q : ℝ) / R ∈ Set.Icc S (2 * S) →
      8 * Exterior.side R ≤ q ∧
      8 * largeCellSide2D R (1 / 100) w ≤ q ∧
      ∃ p p₁ : ℕ, NeZero p ∧ NeZero p₁ ∧
        CellSurface.CellParams L p (Exterior.side R) ∧
        CellSurface.CellParams L p₁ (largeCellSide2D R (1 / 100) w) := by
  filter_upwards [eventually_ge_atTop (1600 : ℝ),
    eventually_ge_atTop (1600 * w / (1 / 100)),
    Exterior.root_grows.eventually_ge_atTop 2,
    Exterior.root_grows.eventually_ge_atTop (2 * (2 * S))] with R hR hRw hr hrS
  intro _d L _ q hL hq
  have hg := SquareTJ.Assembly2D.noread_geometry_2D (q := q)
    (by norm_num : (0 : ℝ) < 1 / 100) hR hRw hw hr hrS (hS.trans hq.1) hq.2
  have fit {l : ℕ} (hl : 1 ≤ l) (hf : 8 * l ≤ q) :
      ∃ p : ℕ, NeZero p ∧ CellSurface.CellParams L p l := by
    obtain ⟨p, hp⟩ := CellSurface.exists_cellParams hl (by omega : 17 * l ≤ L)
    exact ⟨p, ⟨Nat.ne_of_gt hp.m_pos⟩, hp⟩
  obtain ⟨p, hn, hp⟩ := fit hg.pos_small hg.fine_small
  obtain ⟨p₁, hn₁, hp₁⟩ := fit hg.pos_large hg.fine_large
  exact ⟨hg.fine_small, hg.fine_large, p, p₁, hn, hn₁, hp, hp₁⟩

end OneDrop.Pairs

#print axioms OneDrop.Pairs.measurement_cells_eventually
