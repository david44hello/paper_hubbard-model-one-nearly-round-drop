-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.MatchSites
import OneDrop.Energy
import FromZero.FiniteShare

@[expose] public section
noncomputable section

namespace OneDrop.Shell.Joining

open Filter HubbardCoexistence HubbardFerro
open ExactHubbard.Coherent (canonical permute_valid)

/-- Choose the dyadic period before fixing the ambient torus. -/
theorem pick_period {R S : ℝ} (hR : 2 ≤ R) (hS : 1 ≤ S) :
    ∃ q : ℕ, 2 ≤ q ∧ OneDrop.dyadic q ∧ (q : ℝ) / R ∈ Set.Icc S (2 * S) := by
  have hr : 0 < R := by linarith
  obtain ⟨q, _, hp, hq⟩ := WeakExchange.choose_dyadic_period
    (δ := 1 / 2) hr le_rfl (by linarith) hS
  have hRq : R ≤ (q : ℝ) := (one_le_div hr).mp (hS.trans hq.1)
  exact ⟨q, by exact_mod_cast hR.trans hRq, hp.2, hq⟩

/-- A sufficiently large power of two accommodates the period, the padded
region and the cell partition while preserving any eventual side condition. -/
theorem pick_torus (d : Dim) (A : Finset (HubbardRegion.Lattice d))
    (q : ℕ) (hq : OneDrop.dyadic q) (l : ℕ) (hl : 1 ≤ l)
    {P : ℕ → Prop} (hP : ∀ᶠ L : ℕ in atTop, P L) :
    ∃ L : ℕ, ∃ inst : NeZero L, letI := inst
      P L ∧ OneDrop.admissibleSide L ∧ 4 ∣ L ∧ q ∣ L ∧ 8 * q ≤ L ∧
      2 * padding A + Cut.s₀ d < L ∧ A.card < torusSites d L ∧
      ∃ p : ℕ, ∃ _ : NeZero p, WeakExchange.CellSurface.CellParams L p l := by
  obtain ⟨j, hj⟩ := hq
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hP.and <|
    (eventually_ge_atTop 4).and <| (eventually_ge_atTop (8 * q)).and <|
    (eventually_gt_atTop (2 * padding A + Cut.s₀ d)).and <|
    (eventually_gt_atTop A.card).and (eventually_ge_atTop (17 * l)))
  let k := max j N
  let L : ℕ := 2 ^ k
  have hk : k < L := Nat.lt_two_pow_self
  obtain ⟨hPL, h4, h8, hfit, hcard, hcell⟩ := hN L ((le_max_right j N).trans hk.le)
  have had : OneDrop.admissibleSide L := ⟨h4, k, rfl⟩
  have hdvd : q ∣ L := hj.symm ▸ pow_dvd_pow 2 (le_max_left j N)
  have hsites : L ≤ torusSites d L :=
    Nat.le_self_pow (WeakExchange.Whitney.dim_toNat_pos d).ne' L
  obtain ⟨p, hp⟩ := WeakExchange.CellSurface.exists_cellParams hl hcell
  exact ⟨L, ⟨Nat.ne_of_gt (Nat.zero_le k |>.trans_lt hk)⟩, hPL, had,
    (OneDrop.dyadic_four had).2, hdvd, h8, hfit, hcard.trans_le hsites,
    p, ⟨Nat.ne_of_gt hp.m_pos⟩, hp⟩

/-- The canonical permutation signs work simultaneously for every translation. -/
theorem pick_shift_signs (d : Dim) (L : ℕ) [NeZero L] :
    ∃ u : FixedU.V d L → FixedU.Occupation d L → ℝ,
      ∀ t, FixedU.Spin.shiftSigns (d := d) t (u t) :=
  ⟨canonical (d := d) (L := L), fun t => permute_valid (FixedU.Spin.shiftO (d := d) t)⟩

#print axioms pick_period
#print axioms pick_torus
#print axioms pick_shift_signs

end OneDrop.Shell.Joining
