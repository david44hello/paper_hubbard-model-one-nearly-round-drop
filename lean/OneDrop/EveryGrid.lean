-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.Examples
public import RoundDrop.Geometry

@[expose] public section
noncomputable section

namespace OneDrop
open Filter Topology HubbardCoexistence HubbardFerro FixedU
open scoped Classical

private theorem smaller_grid {m : ℕ} (hm : dyadic m) (x : ℝ)
    (hx : 1 ≤ x) (hxm : x ≤ m) :
    ∃ q : ℕ, dyadic q ∧ q ∣ m ∧ x ≤ q ∧ (q : ℝ) ≤ 2 * x := by
  obtain ⟨k,rfl⟩ := hm
  have hex : ∃ j : ℕ, x ≤ ((2^j : ℕ) : ℝ) := ⟨k,hxm⟩
  have hk : Nat.find hex ≤ k := Nat.find_min' hex hxm
  refine ⟨2 ^ Nat.find hex,⟨_,rfl⟩,pow_dvd_pow 2 hk,Nat.find_spec hex,?_⟩
  cases h : Nat.find hex with
  | zero => simp only [pow_zero,Nat.cast_one]; linarith
  | succ j =>
    have hsmall := lt_of_not_ge (Nat.find_min hex (show j < Nat.find hex by omega))
    rw [pow_succ,Nat.cast_mul,Nat.cast_ofNat]
    linarith

/-- One choice of U above any threshold admits physical ground states and
valid partitions for every prescribed accuracy. The sizes may depend on
accuracy, hole threshold, lower side factor and energy allowance. -/
theorem realizable_all (d : Dim) (U₀ : ℝ) :
    ∃ U ≥ U₀, 0 < U ∧ ∀ ζ ∈ Set.Ioc (0 : ℝ) 1,
      ∀ (h₀ : ℕ) (C : ℝ) (ε : ℝ), 0 < ε →
      ∃ h ≥ h₀, ∃ L : ℕ, ∃ _ : NeZero L,
      0 < h ∧ h < torusSites d L ∧ admissibleSide L ∧
      C * length d U h ≤ L ∧ sizeCap d U h L ∧
      (∃ q Z, Grid d U h L ζ q Z) ∧
      ∃ ρ : Op d L, IsHubbardGround d L U h ρ ∧ densityOn d L h ρ ∧
        stateExpect (hamiltonian d U L) ρ ≤ energy d U h L + ε * price d U h := by
  obtain ⟨U,hu,hU,H⟩ := Scalable.exists_fixed_U d U₀
  refine ⟨U,hu,hU,?_⟩
  intro ζ hζ h₀ C ε hε
  have hR := HubbardSurface.polaronR_pos d hU
  have ht : Tendsto (fun h => ζ * length d U h) atTop atTop :=
    ((RoundDrop.stretch_large d).atTop_mul_const hR).const_mul_atTop hζ.1
  obtain ⟨n,hn⟩ := eventually_atTop.1 (ht.eventually (eventually_ge_atTop 1))
  obtain ⟨h,hh,L,hL,hpos,hN,hside,hlarge,cap,m,hm,hd,he⟩ := H (max h₀ n) C
  obtain ⟨hh₀, hnh⟩ := max_le_iff.mp hh
  have hx : ζ * length d U h ≤ m := by
    rw [← he]
    exact mul_le_of_le_one_left (Nat.cast_nonneg _) hζ.2
  obtain ⟨q,hq,hdiv,hlo,hhi⟩ := smaller_grid hm _ (hn h hnh) hx
  rw [← mul_assoc] at hhi
  obtain ⟨Z,hgrid⟩ := RealGrid.exists_grid d L h U ζ q hq (hdiv.trans hd) hlo hhi
  obtain ⟨ψ,_,_,_,hψ⟩ := attained d U h L hN.le
  exact ⟨h,hh₀,L,hL,hpos,hN,hside,hlarge,cap,⟨q,Z,hgrid⟩,_,hψ,
    ground_is_eligible d hU hε h L hψ⟩

end OneDrop
#print axioms OneDrop.realizable_all
