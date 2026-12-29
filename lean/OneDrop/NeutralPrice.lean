-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.SectorComplete
public import OneDrop.TorusUniform
public import HubbardCoexistence.Phys.Localize
public import FromZero.SpatialScale

@[expose] public section
noncomputable section
namespace OneDrop.Neutral
open Filter Topology HubbardCoexistence HubbardFerro FixedU
open HubbardCoexistence.Phys
open OneDrop.Torus
open scoped Classical
variable {d : Dim} {L q : ℕ} [NeZero L] {C U ε : ℝ}

def unitFee (d : Dim) (C U : ℝ) (q : ℕ) := C * (4 * d.toNat) / ((q:ℝ)*U)

/-- A disjoint union of identical graphs has one common interval
for its minimum per site. The interval only depends on the graph
of a single piece and the bound on its boundary size. -/
theorem divide_partition {m b : ℕ} {P X : ℝ}
    (hu : 0 < U) (hc : 0 ≤ C) (hq : 0 < q)
    (hN : m * q^d.toNat = torusSites d L)
    (hb : b ≤ m * (4*d.toNat * q^(d.toNat-1)))
    (hl : (m:ℝ)*X - C*b/U ≤ P) (hh : P ≤ (m:ℝ)*X) :
    P / torusSites d L ∈ Set.Icc
      (X/(q:ℝ)^d.toNat - unitFee d C U q) (X/(q:ℝ)^d.toNat) := by
  have hn : 0 < (torusSites d L : ℝ) := Nat.cast_pos.mpr (pow_pos (NeZero.pos L) d.toNat)
  have hq' : 0 < (q:ℝ) := Nat.cast_pos.mpr hq
  have he : (torusSites d L : ℝ) = m * (q:ℝ)^d.toNat := by exact_mod_cast hN.symm
  have hv : X / (q:ℝ)^d.toNat * torusSites d L = m * X := by
    rw [he]
    field_simp
  have hc₁ : C*b/U ≤ unitFee d C U q * torusSites d L := by
    refine (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left ((Nat.cast_le (α := ℝ)).mpr hb) hc) hu.le).trans_eq ?_
    rw [unitFee,he]
    push_cast
    have hpow : (q:ℝ)^d.toNat = (q:ℝ)^(d.toNat-1)*q := by
      rw [← pow_succ,Nat.sub_add_cancel (by cases d <;> decide : 1 ≤ d.toNat)]
    rw [hpow]
    field_simp
  rw [Set.mem_Icc,le_div_iff₀ hn,div_le_iff₀ hn,sub_mul,hv]
  exact ⟨(sub_le_sub le_rfl hc₁).trans hl,hh⟩

theorem interval_gap {x y z c : ℝ}
    (hx : x ∈ Set.Icc (z-c) z) (hy : y ∈ Set.Icc (z-c) z) :
    |x-y| ≤ c := by
  rcases hx with ⟨h₁,h₂⟩
  rcases hy with ⟨h₃,h₄⟩
  rw [abs_le]
  constructor <;> linarith

/-- At the half-side choice the exchange factor contributes one
inverse power of the radius after the surface rescaling. -/
theorem fee_identity (hu : 0 < U) (hq : 2*q = L) :
    polaronR d U ^ 2 * (unitFee d C U q * torusSites d L) =
      (2*C*d.toNat / polaronR d U) * ell d U L ^ (d.toNat-1) := by
  have hR := HubbardSurface.polaronR_pos d hu
  have hL : 0 < (L:ℝ) := Nat.cast_pos.mpr (NeZero.pos L)
  have ht : (2:ℝ)*q = L := by exact_mod_cast hq
  have he : 1 ≤ d.toNat := by cases d <;> decide
  have hpow : (L:ℝ)^d.toNat = (L:ℝ)^(d.toNat-1)*L := by
    rw [← pow_succ,Nat.sub_add_cancel he]
  have hU : (q:ℝ)*U = 2*L * (polaronR d U ^ (d.toNat-1) * polaronR d U^3) := by
    have hp : polaronR d U ^ (d.toNat-1) * polaronR d U^3 =
        polaronR d U ^ (d.toNat+2) := by rw [← pow_add,show d.toNat-1+3=d.toNat+2 by omega]
    rw [hp,← ht]
    nth_rw 1 [FromZero.energy_scale_eq d hu]
    ring
  rw [unitFee,hU,torusSites,Nat.cast_pow,hpow,ell,div_pow]
  field_simp
  <;> ring

theorem surface_cost (hu : 0 < U) (hq : 2*q = L)
    (h₀ : OneDrop.energy d U 0 L / torusSites d L = rawHub d U L 0)
    (he : |rawHub d U L 0 - rawE d U 0| ≤ unitFee d C U q) :
    |undopedValue d U L| ≤
      (2*C*d.toNat / polaronR d U) * ell d U L ^ (d.toNat-1) := by
  have hn : 0 < (torusSites d L : ℝ) := Nat.cast_pos.mpr (pow_pos (NeZero.pos L) d.toNat)
  have hf := sectorValue_holes U (Nat.zero_le (torusSites d L))
  rw [Nat.sub_zero,Nat.cast_zero,mul_zero,mul_zero,add_zero,sub_zero] at hf
  rw [undopedValue,hf,← fee_identity hu hq,abs_mul,abs_of_nonneg (sq_nonneg _)]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  rw [← h₀] at he
  have hle := mul_le_mul_of_nonneg_right he hn.le
  rw [show |OneDrop.energy d U 0 L / torusSites d L - rawE d U 0| * torusSites d L =
      |(OneDrop.energy d U 0 L / torusSites d L - rawE d U 0) * torusSites d L| by
        rw [abs_mul,abs_of_pos hn],sub_mul,div_mul_cancel₀ _ hn.ne'] at hle
  exact hle

end OneDrop.Neutral
#print axioms OneDrop.Neutral.divide_partition
#print axioms OneDrop.Neutral.surface_cost
