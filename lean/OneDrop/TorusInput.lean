-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.Cut
public import OneDrop.Torus
import OneDrop.Energy
import FromZero.NegativeSector
import FixedU.Gap
import FixedU.HBounds

@[expose] public section
noncomputable section

namespace OneDrop.Torus

open Filter Topology HubbardCoexistence HubbardFerro FixedU
open FromZero (Potential RotationAt Realization)
open ExactHubbard (Ensemble)
open scoped Classical InnerProductSpace

set_option autoImplicit false

/-! ## The specific rotation in Lemma 2.6

The potential in the cut estimate is fixed by the list of gates. Keep this
list in the conjugation identity all the way through the last layer. -/

section Circuit
open FromZero.Circuit FixedU.BeforeCut

private lemma gate_bound {d : Dim} {L : ℕ} [NeZero L] {U : ℝ}
    (hL : 4 ∣ L) (hu : 1 ≤ U) (p : GatePair d L) (hp : p ∈ program d hL U) :
    Allowed U p ∧ weight 1 p.1 ≤ runCap d / U := by
  have hpos := zero_lt_one.trans_le hu
  have hcap : 2/U * baseCap d ≤ runCap d / U := by
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (cap_bounds d).2.1 hpos.le
  rcases List.mem_append.mp hp with h | h
  · obtain ⟨ha, hw, _⟩ := first_piece hL hpos h
    refine ⟨ha, ((weight_mono (by norm_num : (1:ℝ) ≤ 2) _).trans hw).trans ?_⟩
    exact (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)).trans hcap
  · obtain ⟨ha, hw, _⟩ := second_piece hL hpos h
    have hs : shortLayerCap d / U ≤ baseCap d :=
      (div_le_self (shortLayerCap_pos d).le hu).trans (le_max_right _ _)
    exact ⟨ha, hw.trans ((mul_le_mul_of_nonneg_left hs (by positivity)).trans hcap)⟩

private lemma list_realization {d : Dim} {L depth : ℕ} [NeZero L] {U B : ℝ}
    (hu : 0 < U) (hb : 0 ≤ B) (hsmall : B / U ≤ 1/32)
    (l : List (GatePair d L)) (hd : 0 < depth) (hl : l.length = depth)
    (h : ∀ p ∈ l, Allowed U p ∧ weight 1 p.1 ≤ B / U) :
    ∃ Y : RotationAt d L, Realization (d := d) Y
      (Potential.mk (ExactHubbard.Pair.short d L U) (execute l hops - second d L U))
      U (96 * depth * B) depth := by
  let n := l.length - 1
  have hn : n + 1 = l.length := by
    unfold n
    omega
  have hn' : n < depth := by omega
  have sched := schedule_of_list (l := l) (fun p hp => (h p hp).1) hn
  have hw (j : ℕ) (hj : j ≤ n) : weight 1 (entry l j).1 ≤ B / U :=
    (h _ (entry_mem l (by omega : j < l.length))).2
  have tr := sched.trace fun j hj => (hw j hj).trans hsmall
  refine ⟨gates tr.layer, ⟨_, n, hn', tr.layer, gates_map tr.layer⟩,
    ?_, gates_preserve tr.layer tr.supp, gates_shift tr.layer tr.sym, ?_⟩
  · rw [tr.exact_rotation, hn, evolve_all, total_form]
  · intro χ Δ hΔ _ hgrad
    exact charge_control (Y := gates tr.layer) hu hb hn' tr.layer hw
      (gates_map tr.layer) χ Δ hΔ hgrad

/-- The actual potential of the cut has a sector-preserving realization,
with one depth and charge constant for all sides and large U. -/
theorem cut_potential_realization (d : Dim) :
    ∃ C : ℝ, ∃ depth : ℕ, ∀ᶠ U : ℝ in atTop,
      ∀ L : ℕ, ∀ [NeZero L], ∀ hL : 4 ∣ L,
        ∃ Y : RotationAt d L, Realization (d := d) Y (Cut.potential d U hL) U C depth := by
  let depth := 3 * colorCount d
  refine ⟨96 * depth * runCap d, depth, ?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ), eventually_ge_atTop (32 * runCap d)]
    with U hu hb
  intro L inst hL
  have hpos := zero_lt_one.trans_le hu
  have hsmall : runCap d / U ≤ 1/32 :=
    (div_le_iff₀ hpos).mpr (by linarith only [hb])
  have hd : 0 < depth := Nat.mul_pos (by decide) (colorCount_pos d)
  unfold Cut.potential
  exact list_realization hpos (runCap_pos d).le hsmall (program d hL U)
    hd (program_length hL U) (gate_bound hL hu)

end Circuit

/-! ## Sector minima and the reference energy -/

section Sectors
variable {d : Dim} {L n depth : ℕ} [NeZero L] {U C : ℝ}
    {Y : RotationAt d L} {Z : Potential d L}

private lemma sector_nonzero (hn : n ≤ 2 * torusSites d L) :
    ∃ ψ ∈ electronSector (V d L × Fin 2) n, ψ ≠ 0 := by
  have hcard : Fintype.card (V d L) = torusSites d L :=
    HubbardCoexistence.Phys.card_site d.toNat L
  obtain ⟨S, hS⟩ := FixedU.exists_conf_card (V := V d L) (n := n) (by rwa [hcard])
  refine ⟨EuclideanSpace.single S 1, ?_, ?_⟩
  · intro T hT
    have hts : T ≠ S := fun e => hT (e ▸ hS)
    simp [hts]
  · intro he
    have := congrArg (fun ψ : Vec d L => ψ S) he
    simp at this

/-- Transport the entire set of unit-vector expectations in each sector. -/
private lemma sector_minimum_eq (hy : Realization (d := d) Y Z U C depth) (n : ℕ) :
    groundEnergy (Z.ham U) (electronSector (V d L × Fin 2) n) =
      groundEnergy (OneDrop.hamiltonian d U L) (electronSector (V d L × Fin 2) n) := by
  unfold groundEnergy
  apply congrArg sInf
  ext r
  constructor
  · rintro ⟨ψ, hψ, h1, rfl⟩
    refine ⟨Y.symm ψ, (hy.2.2.1 n _).mp (by rwa [Y.apply_symm_apply]),
      (Y.symm.norm_map ψ).trans h1, ?_⟩
    have he := FromZero.realization_expect hy (Y.symm ψ)
    rw [Y.apply_symm_apply] at he
    exact he
  · rintro ⟨ψ, hψ, h1, rfl⟩
    exact ⟨Y ψ, (hy.2.2.1 n ψ).mpr hψ, (Y.norm_map ψ).trans h1,
      (FromZero.realization_expect hy ψ).symm⟩

private lemma tilt_expect {ψ : Vec d L}
    (hψ : ψ ∈ electronSector (V d L × Fin 2) n) (h1 : ‖ψ‖ = 1) :
    expect (FromZero.tilted Z U (Cut.m₀ d U)) ψ =
      expect (Z.ham U) ψ +
        (2 * d.toReal - Cut.m₀ d U / polaronR d U ^ 2) * signedCharge d L n := by
  have hz : ExactHubbard.chargeOp (d := d) Finset.univ ψ =
      (signedCharge d L n : ℂ) • ψ := by
    rw [FromZero.chargeOp_univ_electronSector (d := d) hψ, signedCharge,
      Complex.ofReal_sub, Complex.ofReal_natCast, Complex.ofReal_natCast]
  rw [FromZero.tilted, expect, expect, LinearMap.add_apply, LinearMap.smul_apply,
    hz, smul_smul, inner_add_right, inner_smul_right, inner_self_eq_norm_sq_to_K, h1]
  rw [← Complex.ofReal_mul]
  simp only [RCLike.ofReal_one, one_pow, mul_one, Complex.add_re, Complex.ofReal_re]

private lemma scale_tilt (R E B a m q : ℝ) (hr : 0 < R) :
    R^2 * (E + (a - m / R^2) * q - B) = R^2 * (E - B + a * q) - m * q := by
  field_simp
  ring

/-- Every physical electron count has a normalized ensemble at the
transformed minimum. Its signed charge and full reference-subtracted
energy agree exactly with the quantities used in Section 3.1. -/
theorem sectorValue_realized (hu : 0 < U) (hy : Realization (d := d) Y Z U C depth)
    (hn : n ≤ 2 * torusSites d L) :
    ∃ f : Ensemble d L,
      (∀ i : Fin f.n, f.v i ∈ electronSector (V d L × Fin 2) n) ∧
      Cut.hasCharge (d := d) (L := L) Finset.univ ((torusSites d L : ℤ) - n) f ∧
      f.avg (Z.ham U) = groundEnergy (Z.ham U) (electronSector (V d L × Fin 2) n) ∧
      Cut.torusEnergy Z U f = sectorValue d U L n := by
  obtain ⟨ψ, hψ, h1, hm⟩ := exists_groundVector (Z.ham U) _ (sector_nonzero hn)
  let f : Ensemble d L := ⟨1, fun _ => ψ, by simp [h1]⟩
  have havg (A : Op d L) : f.avg A = expect A ψ := by
    change (∑ _i : Fin 1, expect A ψ) = expect A ψ
    simp
  refine ⟨f, fun _ => hψ, ?_, (havg _).trans hm, ?_⟩
  · intro i
    rw [FromZero.chargeOp_univ_electronSector (d := d)
      (show f.v i ∈ electronSector (V d L × Fin 2) n from hψ),
      Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
  · rw [Cut.torusEnergy, havg, tilt_expect hψ h1, hm, sector_minimum_eq hy]
    exact scale_tilt _ _ _ _ _ _ (HubbardSurface.polaronR_pos d hu)

end Sectors

/-- The two estimates of Section 3.1, with the same dimension-dependent
constant as in Lemma 2.6. The electron counts run from zero through 2N. -/
theorem torusConstant_of_lemma_2_6 (hcut : Cut.lemma_2_6) :
    ∀ d : Dim, ∃ C₁ : ℝ, TorusConstant d C₁ := by
  intro d
  obtain ⟨C, hC, εR, hv, hbound⟩ := hcut d
  obtain ⟨B, depth, hrot⟩ := cut_potential_realization d
  refine ⟨C, hC, ?_⟩
  intro ε hε
  have hR : Tendsto (polaronR d) atTop atTop := by
    have hd : -(1 : ℝ) / (d.toReal + 2) < 0 := by cases d <;> norm_num [Dim.toReal]
    exact (tendsto_rpow_neg_nhdsGT_zero hd).comp FixedU.small_exchange
  have hsmall : ∀ᶠ U : ℝ in atTop, εR (polaronR d U) < ε :=
    (hv.2.comp hR).eventually (gt_mem_nhds hε)
  filter_upwards [hbound, hrot, hsmall, eventually_gt_atTop (0 : ℝ)] with U hU hr hs hu
  intro L inst hL hl
  have hside := OneDrop.dyadic_four hL
  obtain ⟨Y, hy⟩ := hr L hside.2
  obtain ⟨hlo, hhi⟩ := hU L hside hl
  have herr := mul_le_mul_of_nonneg_right hs.le
    (pow_nonneg (zero_le_one.trans hl) (d.toNat - 1))
  constructor
  · intro n hn
    obtain ⟨f, _, hq, _, he⟩ := sectorValue_realized hu hy hn
    have hi : (torusSites d L : ℤ) - n ∈ Set.Icc (-(torusSites d L : ℤ)) (torusSites d L : ℤ) :=
      ⟨by omega, by omega⟩
    have hb := hlo _ hi f hq
    rw [he, Int.cast_sub, Int.cast_natCast, Int.cast_natCast] at hb
    exact (sub_le_sub (neg_le_neg herr) le_rfl).trans hb
  · obtain ⟨f, hf, _, hm, he⟩ := sectorValue_realized hu hy
      (show torusSites d L ≤ 2 * torusSites d L by omega)
    have hg : Cut.groundZero (Cut.potential d U hside.2) U f := by
      unfold Cut.groundZero sectorH
      rw [Nat.sub_zero]
      exact ⟨hf, hm⟩
    have hb := hhi f hg
    rw [he] at hb
    exact hb.trans herr

end OneDrop.Torus

#print axioms OneDrop.Torus.cut_potential_realization
#print axioms OneDrop.Torus.sectorValue_realized
#print axioms OneDrop.Torus.torusConstant_of_lemma_2_6
