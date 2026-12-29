-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.Torus
import FromZero.Prescribed

@[expose] public section
noncomputable section

namespace OneDrop.TableLeaf

open HubbardCoexistence HubbardFerro FixedU
open scoped Classical

set_option autoImplicit false

private theorem dyadic_mul {a b : ℕ} (ha : dyadic a) (hb : dyadic b) :
    dyadic (a * b) := by
  obtain ⟨i, rfl⟩ := ha
  obtain ⟨j, rfl⟩ := hb
  exact ⟨i + j, (pow_add _ _ _).symm⟩

/-- The room at the last level guarantees the stronger divisibility
required by the prescribed product cutoff. -/
private theorem top_dvd {a L : ℕ} {R : ℝ} (ha : dyadic a) (hL : admissibleSide L)
    (hR : 0 < R) (hfit : 8 * ((a : ℝ) / R) ≤ (L : ℝ) / R) :
    4 * a ∣ L := by
  rw [← mul_div_assoc, div_le_div_iff_of_pos_right hR] at hfit
  have h8 : 8 * a ≤ L := by exact_mod_cast hfit
  have h4 : 4 * a ≤ L := by omega
  obtain ⟨i, hi⟩ := dyadic_mul (show dyadic 4 from ⟨2, rfl⟩) ha
  obtain ⟨j, hj⟩ := hL.2
  rw [hi, hj] at h4 ⊢
  apply pow_dvd_pow
  by_contra! h
  exact h4.not_gt (pow_lt_pow_right₀ (by norm_num) h)

/-- Round the ninth power of the base scale once. If the current
multiplier is m, the next one is m^10 times this fixed dyadic factor. -/
private theorem scale_step {s m b : ℝ} (hs : 2 ≤ s) (hm : 1 ≤ m)
    (hlo : s ^ 9 ≤ b) (hhi : b ≤ 2 * s ^ 9) :
    (m * s) ^ 10 ≤ m ^ 10 * b * s ∧ m ^ 10 * b * s ≤ (m * s) ^ 100 := by
  have hs0 : 0 ≤ s := by linarith
  have hx : 2 ≤ m * s := hs.trans (le_mul_of_one_le_left hs0 hm)
  have hx1 : 1 ≤ m * s := by linarith
  have hm10 : 0 ≤ m ^ 10 := by positivity
  constructor
  · calc
      (m * s) ^ 10 = m ^ 10 * s ^ 9 * s := by ring
      _ ≤ m ^ 10 * b * s :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlo hm10) hs0
  · calc
      m ^ 10 * b * s ≤ m ^ 10 * (2 * s ^ 9) * s :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hhi hm10) hs0
      _ = 2 * (m * s) ^ 10 := by ring
      _ ≤ (m * s) * (m * s) ^ 10 := mul_le_mul_of_nonneg_right hx (by positivity)
      _ = (m * s) ^ 11 := (pow_succ' _ 10).symm
      _ ≤ (m * s) ^ 100 := pow_le_pow_right₀ hx1 (by norm_num)

private def exponent (j : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => exponent j i * 10 + j

private theorem multipliers {s : ℝ} (hs : 2 ≤ s) :
    ∃ m : ℕ → ℕ, m 0 = 1 ∧ (∀ i, m i ∣ m (i+1)) ∧
      (∀ i, 0 < m i) ∧ (∀ i, dyadic (m i)) ∧
      ∀ i, ((m i : ℝ) * s) ^ 10 ≤ (m (i+1) : ℝ) * s ∧
        (m (i+1) : ℝ) * s ≤ ((m i : ℝ) * s) ^ 100 := by
  have h9 : 1 ≤ s ^ 9 := one_le_pow₀ (by linarith)
  obtain ⟨j, hj, hj'⟩ := exists_nat_pow_near h9 (by norm_num : (1 : ℝ) < 2)
  have hhi : (2 : ℝ) ^ (j+1) ≤ 2 * s ^ 9 := by
    rw [pow_succ']
    exact mul_le_mul_of_nonneg_left hj (by norm_num)
  let m (i : ℕ) : ℕ := 2 ^ exponent (j+1) i
  refine ⟨m, rfl, ?_, fun i => Nat.one_le_two_pow, fun i => ⟨_, rfl⟩, ?_⟩
  · intro i
    refine pow_dvd_pow 2 (show exponent (j+1) i ≤ exponent (j+1) (i+1) from ?_)
    rw [exponent]
    omega
  · intro i
    have hstep : (m (i+1) : ℝ) = (m i : ℝ) ^ 10 * (2 : ℝ) ^ (j+1) := by
      unfold m
      simp only [Nat.cast_pow, Nat.cast_ofNat]
      rw [exponent, pow_add, pow_mul]
    have hm : (1 : ℝ) ≤ m i := by
      have h : 1 ≤ m i := Nat.one_le_two_pow
      exact_mod_cast h
    rw [hstep]
    exact scale_step hs hm hj'.le hhi

/-- Proposition 3.3, Step 2. Fix a single sequence of scales before
choosing the depth. Every fitting prefix gives the prescribed product
layout on every admissible torus, with the same scales at all indices. -/
theorem hierarchy (d : Dim) {M : ℕ} (hm : 20 ≤ M) {S δ U : ℝ}
    (hs : 4 * ((M : ℝ) + 4) ≤ S) (hδ : δ ∈ Set.Ioc (0 : ℝ) (1/2))
    (hu : 0 < U) (hr : 1 ≤ δ * polaronR d U) :
    ∃ l : ℕ → ℝ, l 0 ∈ Set.Icc S (2*S) ∧
      (∀ i, l i ^ 10 ≤ l (i+1) ∧ l (i+1) ≤ l i ^ 100) ∧
      ∀ k : ℕ, ∀ L : ℕ, ∀ [NeZero L], OneDrop.admissibleSide L →
        8 * l k ≤ OneDrop.Torus.ell d U L →
        ∃ G : ExactHubbard.Layout d L, OneDrop.Torus.ProductLayout G U S δ M k ∧
          ∀ i, G.scale U i = l i := by
  have hR := HubbardSurface.polaronR_pos d hu
  have hS : 2 ≤ S := by linarith [Nat.cast_nonneg (α := ℝ) M]
  obtain ⟨q, _, hperiod, hbase⟩ :=
    WeakExchange.choose_dyadic_period hR hδ.2 hr (show 1 ≤ S by linarith)
  let s := (q : ℝ) / polaronR d U
  have hs2 : 2 ≤ s := hS.trans hbase.1
  obtain ⟨m, hzero, hnested, hpos, hdy, hg⟩ := multipliers hs2
  let l (i : ℕ) := (m i : ℝ) * s
  have hl0 : l 0 = s := by simp [l, hzero]
  have hinit : l 0 ∈ Set.Icc S (2*S) := hl0.symm ▸ (show s ∈ Set.Icc S (2*S) from hbase)
  have hside (i : ℕ) : dyadic (m i * q) := dyadic_mul (hdy i) hperiod.2
  have he (i : ℕ) : ((m i * q : ℕ) : ℝ) / polaronR d U = l i := by
    rw [Nat.cast_mul, mul_div_assoc]
  refine ⟨l, hinit, hg, ?_⟩
  intro k L inst hL hfit
  have hd : 4 * (m k * q) ∣ L := top_dvd (hside k) hL hR (by rw [he]; exact hfit)
  have htop := (dvd_mul_left (m k * q) 4).trans hd
  have hqL := (dvd_mul_left q (m k)).trans htop
  have h2 : 2 * q ≤ L := by
    have h4 := Nat.le_of_dvd (NeZero.pos L) hd
    have hq := Nat.le_mul_of_pos_left q (hpos k)
    omega
  let _ : Encodable (ℕ × V d L) := Encodable.ofCountable _
  let G : ExactHubbard.Layout d L :=
    { q := q, k := k, M := M, mult := m, base := hzero
      nested := hnested, positive := hpos, fits := htop
      grid := WeakExchange.symGrid d L q hqL h2
      order := Encodable.encode, ordered := Encodable.encode_injective }
  have hscale (i : ℕ) : G.scale U i = l i := he i
  have hp : FromZero.Prescribed G := ⟨rfl, h2, hd⟩
  refine ⟨G, ⟨hp, fun _ hi _ ha x => FromZero.profile_eq G hp hi ha x,
    ?_, rfl, rfl, fun i _ => hside i, ?_, hperiod.1, ?_⟩, hscale⟩
  · refine ⟨(dvd_mul_right 4 _).trans hd, ?_, hm, ?_, ?_⟩
    · intro i _
      rw [hscale, hscale]
      exact hg i
    · rw [hscale, hl0]
      linarith only [hs2]
    · intro _
      rw [hscale, hscale]
      have ht : 4 * ((M : ℝ) + 4) ≤ l 0 := hs.trans hinit.1
      have h1 : 1 ≤ l 0 := by rw [hl0]; linarith only [hs2]
      calc
        4 * ((G.M : ℝ) + 4) * l 0 ≤ l 0 * l 0 :=
          mul_le_mul_of_nonneg_right ht (zero_le_one.trans h1)
        _ ≤ l 0 ^ 10 := by rw [← sq]; exact pow_le_pow_right₀ h1 (by norm_num)
        _ ≤ l 1 := (hg 0).1
  · rw [hscale]
    exact hinit
  · rw [hscale]
    exact hfit

end OneDrop.TableLeaf

#print axioms OneDrop.TableLeaf.hierarchy
