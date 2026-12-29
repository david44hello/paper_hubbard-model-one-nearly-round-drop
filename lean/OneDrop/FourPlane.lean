-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.PlanarBoth
import Mathlib

@[expose] public section
noncomputable section

namespace ExactHubbard.Coherent.PlanarCost

open HubbardCoexistence.Phys WeakExchange WeakExchange.Outside SquareTJ.Statements2D
open scoped Classical

variable {L : ℕ} [NeZero L] {n : ℕ} {R w : ℝ} {F : Family (Fin n) L}

set_option maxHeartbeats 1800000 in
/-- Sample both pairs of prices on the same positive-mass planar labels.
The test window is observed at each of the two chemical potentials. -/
theorem planar_both_twice (p l q : ℕ) [NeZero p] (hf : nsq F = 1) (Z : Region .d2 L)
    (K : Cells .d2 L R w) (W₀ W : Window) (W₁ : Window) (μ μ' δ τ η : ℝ) :
    ∃ T : SpinTable .d2 L,
      OneDrop.Pairs.planarTable p l q F Z K W₀ W μ δ τ η T ∧
      OneDrop.Pairs.planarTable p l q F Z K W₁ W μ' δ τ η T := by
  let A := Region .d2 L
  let V := Sites .d2 L
  -- Each potential contributes one reference and one test price for every pair of regions.
  let C := (A × A) ⊕ (A × A)
  let B := A ⊕ A ⊕ V ⊕ V ⊕ C ⊕ C
  let price (U : Window) (m : ℝ) (t : A × A) := priceMoment p l F U q R m δ τ Z t.1 t.2
  let bill (U : Window) (m : ℝ) (t : A × A) (e : SpinRow .d2 L) := e.bill U q R m δ Z t.1 t.2
  let v : B → Moment L p l :=
    Sum.elim (fun Y P ω => holeMean P F ω (FamilySample.indicator Y)) <|
    Sum.elim (lostAt p l F τ) <|
    Sum.elim (fun z P ω => untruncBadCharge K (2*η) (partNoReadRegion τ P Finset.univ ω)
      (raw P F ω) (enlarged .d2 L q z)) <|
    Sum.elim (fun z P ω => untruncEmptyVolume K (2*η) (partNoReadRegion τ P Finset.univ ω)
      (raw P F ω) (enlarged .d2 L q z)) <|
    Sum.elim (Sum.elim (price W₀ μ) (price W μ)) (Sum.elim (price W₁ μ') (price W μ'))
  let u : B → SpinRow .d2 L → ℝ :=
    Sum.elim (fun Y e => e.post.mean (FamilySample.indicator Y)) <|
    Sum.elim (fun Y e => e.loss Finset.univ Y) <|
    Sum.elim (fun z e => e.bad K η (enlarged .d2 L q z)) <|
    Sum.elim (fun z e => e.empty K η (enlarged .d2 L q z)) <|
    Sum.elim (Sum.elim (bill W₀ μ) (bill W μ)) (Sum.elim (bill W₁ μ') (bill W μ'))
  have hi : ∀ j, FiniteMean F (v j) := by
    rintro (Y | Y | z | z | (t | t) | t | t)
    · exact fun P => (integral_holeMean P F (FamilySample.indicator Y)).1
    · exact finite_lostAt p l F τ Y
    · exact fun P => bad_integral P F _ K _ _
    · exact fun P => empty_integral K _ _ _ P F
    · exact finite_price p l F W₀ q R μ δ τ Z t.1 t.2
    · exact finite_price p l F W q R μ δ τ Z t.1 t.2
    · exact finite_price p l F W₁ q R μ' δ τ Z t.1 t.2
    · exact finite_price p l F W q R μ' δ τ Z t.1 t.2
  have he : ∀ j P ω (hp : 0 < mass P F ω), u j (spinRow P F ω τ hp) = v j P ω := by
    rintro (Y | Y | z | z | (t | t) | t | t) P ω hp
    · exact mean_holeLaw P F ω hp _
    · simp only [v, u, Sum.elim_inr, Sum.elim_inl, SpinRow.loss, spinRow, Finset.inter_univ, lostAt]
    all_goals rfl
  obtain ⟨T, hT, hrows⟩ := samples_with_rows hf τ v hi u he
  have hpos := all_positions (T := T) (F := F) (p := p) (l := l) (fun Y => hT (.inl Y))
  have sample (U : Window) (m : ℝ)
      (layer : ∀ Y I, T.avg (fun e => e.bill U q R m δ Z Y I) =
        familyPrice p l U q R m δ τ Z Y F I) : SingleSample T p l q F Z K U m δ τ η :=
    ⟨hpos, fun Y => hT (.inr (.inl Y)), fun z => hT (.inr (.inr (.inl z))),
      fun z => hT (.inr (.inr (.inr (.inl z)))), layer⟩
  have hprice (j : C ⊕ C) := hT (.inr (.inr (.inr (.inr j))))
  exact ⟨T,
    ⟨sample W₀ μ (fun Y I => hprice (.inl (.inl (Y, I)))),
      sample W μ (fun Y I => hprice (.inl (.inr (Y, I)))), hrows⟩,
    ⟨sample W₁ μ' (fun Y I => hprice (.inr (.inl (Y, I)))),
      sample W μ' (fun Y I => hprice (.inr (.inr (Y, I)))), hrows⟩⟩

#print axioms planar_both_twice

end ExactHubbard.Coherent.PlanarCost
