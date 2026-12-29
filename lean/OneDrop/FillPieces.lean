-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.Piece
import RoundDrop.Bulk
import Mathlib

@[expose] public section
noncomputable section

namespace OneDrop.Cut
open Filter Topology HubbardCoexistence HubbardFerro
open RoundDrop (area power stretch surfaceScale surfaceTerm)

/-- Reserve half of the allowed error for the final one-hole cubes. -/
private theorem choose_piece_fraction {p ε : ℝ} (S : ℝ) (hp : 0 < p) (hε : 0 < ε) :
    ∃ τ ∈ Set.Ioo (0 : ℝ) (1/8), (S + τ) / (1 - (4*τ)^p) ≤ S + ε := by
  let f : ℝ → ℝ := fun τ => (S + τ) / (1 - (4*τ)^p)
  have hpow : ContinuousAt (fun τ : ℝ => (4*τ)^p) 0 :=
    (Real.continuous_rpow_const hp.le).continuousAt.comp (continuousAt_const.mul continuousAt_id)
  have hf : ContinuousAt f 0 :=
    (continuousAt_const.add continuousAt_id).div (continuousAt_const.sub hpow)
      (by simp [Real.zero_rpow hp.ne'])
  have hlt : f 0 < S + ε := by simpa [f, Real.zero_rpow hp.ne'] using lt_add_of_pos_right S hε
  have hi : ∀ᶠ τ in 𝓝[>] (0 : ℝ), τ ∈ Set.Ioo (0 : ℝ) (1/8) :=
    Ioo_mem_nhdsGT (by norm_num)
  obtain ⟨τ,hτ,hfτ⟩ :=
    (hi.and ((hf.tendsto.mono_left nhdsWithin_le_nhds).eventually_lt_const hlt)).exists
  exact ⟨τ,hτ,hfτ.le⟩

/-- The same geometric sum controls both exponents, for length and for energy. -/
private theorem piece_geometric_step {t p A : ℝ} {m r : ℕ}
    (ht : t ∈ Set.Ioo (0 : ℝ) 1) (hp : 0 < p) (hA : 0 ≤ A)
    (hr : (r : ℝ) ≤ t * m) :
    A * (m : ℝ)^p + A / (1 - t^p) * (r : ℝ)^p ≤ A / (1 - t^p) * (m : ℝ)^p := by
  have hd := sub_pos.mpr (Real.rpow_lt_one ht.1.le ht.2 hp)
  have hpow := Real.rpow_le_rpow (Nat.cast_nonneg r) hr hp.le
  rw [Real.mul_rpow ht.1.le (Nat.cast_nonneg m)] at hpow
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left hpow (div_nonneg hA hd.le))).trans ?_
  have he := div_mul_cancel₀ A hd.ne'
  linear_combination -(m : ℝ)^p * he

variable {d : Dim} {U C : ℝ}

/-- Below the approximation threshold the residual charge is filled exactly. -/
private theorem repeat_one_piece {q : ℕ} {B : ℝ}
    (hadd : ∀ {E F : ℝ} {a h b k : ℕ}, Piece d U C a h E → Piece d U C b k F →
      Piece d U C (a+b) (h+k) (E+F))
    (hempty : Piece d U C 0 0 0) (hone : Piece d U C q 1 B) (m : ℕ) :
    Piece d U C (m*q) m (m*B) := by
  induction m with
  | zero => simpa using hempty
  | succ m ih => simpa only [Nat.succ_mul, Nat.cast_succ, add_mul, one_mul] using hadd ih hone

private theorem piece_length_power_pos (d : Dim) : 0 < 1 / d.toReal := by
  cases d <;> norm_num [Dim.toReal]

/-- Add a drop for the current target, and fill only the missing charge recursively.
The constant terms are paid once, at the end of the recursion. -/
private theorem fill_pieces {τ B B' : ℝ} {N : ℕ}
    (hs : 0 ≤ surfaceTerm d) (hu : 0 < U) (ht : 4*τ ∈ Set.Ioo (0 : ℝ) 1)
    (hB : 0 < B) (hB' : 0 < B') (hN : 1 ≤ N)
    (hadd : ∀ {E F : ℝ} {q h r k : ℕ}, Piece d U C q h E → Piece d U C r k F →
      Piece d U C (q+r) (h+k) (E+F))
    (hempty : Piece d U C 0 0 0)
    (hmono : ∀ {E F : ℝ} {q h : ℕ}, Piece d U C q h E → E ≤ F → Piece d U C q h F)
    (hone : ∃ q : ℕ, (q : ℝ) ≤ B' * polaronR d U ∧ Piece d U C q 1 B')
    (hstep : ∀ m : ℕ, N ≤ m → ∃ q h : ℕ, (q : ℝ) ≤ B * OneDrop.length d U m ∧
      (1-4*τ)*m ≤ (h : ℝ) ∧ h ≤ m ∧ Piece d U C q h ((surfaceTerm d + τ) * surfaceScale d m)) :
    ∀ m : ℕ, ∃ q : ℕ,
      (q : ℝ) ≤ B / (1 - (4*τ)^(1 / d.toReal)) * OneDrop.length d U m +
        N * B' * polaronR d U ∧
      Piece d U C q m ((surfaceTerm d + τ) / (1 - (4*τ)^power d) * surfaceScale d m + N * B') := by
  have hR := HubbardSurface.polaronR_pos d hu
  have hd := piece_length_power_pos d
  have hp := RoundDrop.power_pos d
  have hS : 0 ≤ surfaceTerm d + τ := by linarith only [hs, ht.1]
  intro m₀
  refine Nat.strongRecOn m₀ fun m ih => ?_
  by_cases hm : m < N
  · obtain ⟨q,hq,hpiece⟩ := hone
    have hsmall := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm.le) hB'.le
    refine ⟨m*q, ?_, hmono (repeat_one_piece hadd hempty hpiece m) ?_⟩
    · have hden := sub_pos.mpr (Real.rpow_lt_one ht.1.le ht.2 hd)
      have hlen : 0 ≤ OneDrop.length d U m :=
        mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg m) _) hR.le
      rw [Nat.cast_mul]
      refine le_trans ?_ (le_add_of_nonneg_left (mul_nonneg (div_nonneg hB.le hden.le) hlen))
      calc
        _ ≤ (m : ℝ) * (B' * polaronR d U) := mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg m)
        _ = (m : ℝ) * B' * polaronR d U := (mul_assoc _ _ _).symm
        _ ≤ _ := mul_le_mul_of_nonneg_right hsmall hR.le
    · have hden := sub_pos.mpr (Real.rpow_lt_one ht.1.le ht.2 hp)
      exact hsmall.trans (le_add_of_nonneg_left (mul_nonneg (div_nonneg hS hden.le)
        (Real.rpow_nonneg (Nat.cast_nonneg m) _)))
  obtain ⟨q,k,hq,hk,hkm,hpiece⟩ := hstep m (le_of_not_gt hm)
  have hpos : 0 < m := hN.trans (le_of_not_gt hm)
  have hkpos : 0 < k := Nat.cast_pos.mp
    ((mul_pos (sub_pos.mpr ht.2) (Nat.cast_pos.mpr hpos)).trans_le hk)
  have hr : ((m-k : ℕ) : ℝ) ≤ 4*τ*m := by
    rw [Nat.cast_sub hkm]
    linarith only [hk]
  obtain ⟨r,hrq,hrest⟩ := ih (m-k) (Nat.sub_lt hpos hkpos)
  have hjoined := hadd hpiece hrest
  rw [Nat.add_sub_of_le hkm] at hjoined
  refine ⟨q+r, ?_, hmono hjoined ?_⟩
  · rw [Nat.cast_add]
    refine (add_le_add hq hrq).trans ?_
    rw [← add_assoc]
    refine add_le_add ?_ le_rfl
    simpa only [OneDrop.length, stretch, add_mul, mul_assoc] using
      mul_le_mul_of_nonneg_right (piece_geometric_step ht hd hB.le hr) hR.le
  · rw [← add_assoc]
    exact add_le_add (piece_geometric_step ht hp hS hr) le_rfl

/-- Assemble exact charges from approximate drops and one-hole cubes. The repulsion
threshold is uniform in the target charge and in every admissible upper side. -/
theorem upper_of_pieces {d : Dim} (hs : 0 ≤ RoundDrop.surfaceTerm d)
    (ha : 0 < RoundDrop.area d) (happ : ∀ C : ℝ, 0 < C → ApproxPieces d C)
    (hadd : ∀ {U C E F : ℝ} {q h r k : ℕ}, Piece d U C q h E → Piece d U C r k F →
      0 < U → 0 ≤ C → Piece d U C (q+r) (h+k) (E+F))
    (hempty : ∀ U C, Piece d U C 0 0 0)
    (hmono : ∀ {U C E F : ℝ} {q h : ℕ}, Piece d U C q h E → E ≤ F → Piece d U C q h F)
    (hfinish : ∃ C : ℝ, 0 < C ∧ ∀ᶠ U : ℝ in atTop, ∀ {q h : ℕ} {E : ℝ},
      Piece d U C q h E → ∀ L : ℕ, ∀ [NeZero L], upperSide L → 2*q ≤ L →
        OneDrop.excess d U h L ≤ E)
    (hone : ∀ C : ℝ, 0 < C → ∃ B : ℝ, 0 < B ∧ ∀ᶠ U : ℝ in atTop,
      ∃ q : ℕ, (q : ℝ) ≤ B * polaronR d U ∧ Piece d U C q 1 B) :
    OneDrop.UpperLaw d := by
  intro ζ hζ
  have hε : 0 < ζ * area d / 2 := half_pos (mul_pos hζ ha)
  obtain ⟨τ,hτ,hprice⟩ := choose_piece_fraction (surfaceTerm d) (RoundDrop.power_pos d) hε
  have ht : 4*τ ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  obtain ⟨C,hC,hend⟩ := hfinish
  obtain ⟨B,hB,N,hN,hsteps⟩ := happ C hC τ hτ
  obtain ⟨B',hB',hones⟩ := hone C hC
  obtain ⟨U₀,hU₀⟩ := eventually_atTop.1
    ((eventually_gt_atTop (0 : ℝ)).and (hsteps.and (hones.and hend)))
  obtain ⟨h₀,hh₀⟩ := eventually_atTop.1
    ((eventually_ge_atTop (1 : ℕ)).and
      ((RoundDrop.surface_large d).eventually_ge_atTop (N * B' / (ζ * area d / 2))))
  let D := B / (1 - (4*τ)^(1 / d.toReal))
  have hd := piece_length_power_pos d
  have hD : 0 < D := div_pos hB (sub_pos.mpr (Real.rpow_lt_one ht.1.le ht.2 hd))
  refine ⟨U₀,(hU₀ U₀ le_rfl).1,h₀,(hh₀ h₀ le_rfl).1,2 * (D + N * B'),by positivity,?_⟩
  intro U hU h hh L _ hside _ hfit
  obtain ⟨hu,hstep,h₁,hfin⟩ := hU₀ U hU
  obtain ⟨hpos,hbig⟩ := hh₀ h hh
  obtain ⟨q,hq,hpiece⟩ := fill_pieces hs hu ht hB hB' hN
    (fun x y => hadd x y hu hC.le) (hempty U C) hmono h₁ hstep h
  have hqL : 2*q ≤ L := by
    have hR : polaronR d U ≤ OneDrop.length d U h :=
      le_mul_of_one_le_left (HubbardSurface.polaronR_pos d hu).le
        (Real.one_le_rpow (by exact_mod_cast hpos) hd.le)
    have hq' : (q : ℝ) ≤ (D + N * B') * OneDrop.length d U h := by
      rw [add_mul]
      exact hq.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hR (by positivity)))
    rw [mul_assoc] at hfit
    exact_mod_cast (mul_le_mul_of_nonneg_left hq' (by norm_num : (0 : ℝ) ≤ 2)).trans hfit
  refine (hfin hpiece L hside hqL).trans ?_
  have hcost := mul_le_mul_of_nonneg_right hprice (RoundDrop.scale_pos d hpos).le
  refine (add_le_add hcost ((div_le_iff₀ hε).mp hbig)).trans ?_
  unfold surfaceTerm
  exact le_of_eq (by ring)

end OneDrop.Cut

#print axioms OneDrop.Cut.upper_of_pieces
