-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Adapted isolated-flip and endpoint bounds to a variable coefficient. See third_party/ADAPTATIONS.
module

public import HubbardRegion.Energy
public import FixedU.Large31Isolate
import all HubbardPlane.Flip.Dipole
import all HubbardPlane.Flip.Cube
import all FixedU.Large31Isolate

@[expose] public section
noncomputable section

namespace HubbardPlane

/-- Lemma 4.1 with the coefficient from the unrounded planar Green function. -/
theorem lemma_4_1_at (k : ℝ) (hk : 0 < k)
    (hkg : 2 * HubbardRegion.gamma .d2 * k ≤ 1 - HubbardRegion.gamma .d2)
    (u : Z2 → ℂ) (hu : u.support.Finite) :
    k * ∑ a, ‖u (ez a) - u (-ez a)‖ ^ 2 ≤
      ∑' x, ∑ a, if x ≠ 0 ∧ x + ez a ≠ 0 then ‖u (x + ez a) - u x‖ ^ 2 else 0 := by
  let γ := HubbardRegion.gamma .d2
  have hγ : 0 ≤ γ := HubbardRegion.gamma_nonneg .d2
  have hcoef : 2 - 4 / Real.pi = 2 * γ := by
    unfold γ HubbardRegion.gamma
    ring
  have hsum : dipSz u ≤ 2 * γ * ∑ a, fullEn (parP u a) := by
    unfold dipSz
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    have h := dipole_full (parP u a) (parP_support u hu a) a
    obtain ⟨hp, hm⟩ := parP_values u a
    have hv : parP u a (ez a) - parP u a (-ez a) = u (ez a) - u (-ez a) := by
      rw [hp, hm]
      ring
    rwa [hv, hcoef] at h
  have hbound : dipSz u ≤ 2 * γ * (freeEn u + dipSz u / 2) :=
    hsum.trans (mul_le_mul_of_nonneg_left (dp_par_en u hu) (by positivity))
  change k * dipSz u ≤ freeEn u
  rcases hγ.eq_or_lt with hz | hpos
  · rw [← hz, mul_zero, zero_mul] at hbound
    exact (mul_nonpos_of_nonneg_of_nonpos hk.le hbound).trans (freeEn_nonneg u)
  · apply le_of_mul_le_mul_left _ (mul_pos two_pos hpos)
    change 2 * γ * k ≤ 1 - γ at hkg
    linarith only [hbound, mul_le_mul_of_nonneg_right hkg (dipSz_nonneg u)]

#print axioms lemma_4_1_at

open scoped Classical

/-- The zero-boundary part pays for the dipole, up to the four bonds of
the harmonic part at the centre. -/
private lemma dipole_split_at (k : ℝ) (hk : 0 < k)
    (hkg : 2 * HubbardRegion.gamma .d2 * k ≤ 1 - HubbardRegion.gamma .d2)
    (b : ℕ) (β M g : Z2 → ℂ) (hg : ∀ x, ¬ja b x → g x = 0)
    (hdiff : ∀ x, x ≠ 0 → g x = β x - M x) (ε : ℝ) (hε : 0 < ε) :
    k * dipSz β ≤ (1 + ε) * boxE' b g + (1 + 1 / ε) * (2 * jb M) := by
  have hk1 : k ≤ 1 := by
    have hγ : 1 / 3 ≤ HubbardRegion.gamma .d2 := by
      rw [HubbardRegion.gamma, le_sub_comm, div_le_iff₀ Real.pi_pos]
      linarith [Real.pi_gt_three]
    linarith only [hkg, hγ, mul_le_mul_of_nonneg_right hγ hk.le]
  have hfree : k * dipSz g ≤ boxE' b g := by
    rw [← zb b g hg]
    apply lemma_4_1_at k hk hkg
    refine (box b).finite_toSet.subset ?_
    intro x hx
    by_contra hn
    exact hx (hg x (kd b x hn))
  have hsplit : dipSz β ≤ (1 + ε) * dipSz g + (1 + 1 / ε) * (2 * jb M) := by
    unfold dipSz jb
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [show β (ez a) - β (-ez a) = g (ez a) - g (-ez a) +
        ((M (ez a) - M 0) + (M 0 - M (-ez a))) by
      rw [hdiff _ (jw a), hdiff _ (jx a)]
      ring]
    exact (kf _ _ ε hε).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      ((ju _ _).trans (mul_add _ _ _).ge) (by positivity)))
  have herr : 0 ≤ (1 + 1 / ε) * (2 * jb M) :=
    mul_nonneg (by positivity) (mul_nonneg two_pos.le (qf M))
  linarith only [mul_le_mul_of_nonneg_left hsplit hk.le, mul_le_of_le_one_left herr hk1,
    mul_le_mul_of_nonneg_left hfree (show 0 ≤ 1 + ε by positivity)]

/-- Lemma 4.2 on a cube. The harmonic extension and both size constants
are the same for every admissible coefficient. -/
theorem cube_lemma_at (k : ℝ) (hk : 0 < k)
    (hkg : 2 * HubbardRegion.gamma .d2 * k ≤ 1 - HubbardRegion.gamma .d2)
    (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1 / 8) :
    ∃ b₀ : ℕ, ∀ b : ℕ, b₀ ≤ b → ∃ Cb : ℝ, 0 < Cb ∧
    ∃ M : (Z2 → ℂ) →ₗ[ℂ] (Z2 → ℂ), (∀ β x, (∃ j, (b : ℤ) ≤ |x j|) → M β x = β x) ∧
    ∀ β : Z2 → ℂ, β 0 = 0 →
      (1 - δ) * boxE b (M β) + (1 - δ) * k * ∑ a, ‖β (ez a) - β (-ez a)‖ ^ 2 ≤ boxE' b β ∧
      ∑ x ∈ box b, ‖M β x - β x‖ ^ 2 ≤ δ / b * ∑ x ∈ box b, ‖β x‖ ^ 2 + Cb * boxE' b β := by
  obtain ⟨n, hn⟩ := exists_nat_ge (33280 / δ ^ 2)
  refine ⟨n + 2, fun b hb => ?_⟩
  have hb2 : 2 ≤ b := by omega
  have hlarge : 33280 / δ ^ 2 ≤ (b : ℝ) :=
    hn.trans (by exact_mod_cast (show n ≤ b by omega))
  obtain ⟨K, hout, hharm, -⟩ := harmonic_extension b (by omega)
  refine ⟨kc b, by unfold kc; positivity, K, hout, ?_⟩
  intro β hβ
  let M := K β
  have hM : ∀ x, ja b x → jg M x := fun x hx => hharm β x ((jl b x).2 hx)
  -- Choose the value of the remainder at the missing site by averaging.
  let w := β - M
  let c := (w (ez 0) + w (-ez 0) + w (ez 1) + w (-ez 1)) / 4
  let g := fun x => if x = 0 then c else w x
  have hdiff : ∀ x, x ≠ 0 → g x = β x - M x := fun x hx => ite_eq_right hx
  have hg : ∀ x, ¬ja b x → g x = 0 := by
    intro x hx
    have hne : x ≠ 0 := fun h => hx (h.symm ▸ kw b (by omega))
    rw [hdiff x hne, show M x = β x from hout β x ((kq b x).2 hx), sub_self]
  have hcentre := qz b (by omega) g (by
    rw [hdiff _ (jw 0), hdiff _ (jx 0), hdiff _ (jw 1), hdiff _ (jx 1)]
    exact ite_eq_left rfl)
  have horth := kp b M g hM hg
  rw [kn b (by omega) (fun x => M x + g x), kn b (by omega) g,
    qg b (fun x => M x + g x) β (fun x hx => by rw [hdiff x hx]; ring)] at horth
  have hE := (jp b M).1
  have hG := (jp b g).2
  have hB := (jp b β).2
  -- Use the same Young parameter for the centre bonds and the dipole.
  have hε : 0 < δ / 64 := by positivity
  have herr : (1 + 1 / (δ / 64)) * jb M ≤ δ / 8 * boxE b M := by
    refine (mul_le_mul_of_nonneg_left (qk b hb2 M hM) (by positivity)).trans ?_
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ hE
    have hbpos : 0 < (b : ℝ) := by exact_mod_cast (show 0 < b by omega)
    rw [div_le_iff₀ (by positivity)] at hlarge
    rw [one_div_div]
    field_simp
    linarith only [hlarge, hδ1]
  have hdip := dipole_split_at k hk hkg b β M g hg hdiff (δ / 64) hε
  have hstar := za M g (δ / 64) hε
  set E := boxE b M
  set G := boxE' b g
  set B := boxE' b β
  have hsum : E + G ≤ B + δ / 4 * (E + G) := by
    linarith only [horth, hstar, herr, mul_le_mul_of_nonneg_left hcentre hε.le,
      mul_nonneg hδ.le hE]
  have htwo : E + G ≤ 2 * B := by
    linarith only [hsum, hB, mul_le_mul_of_nonneg_right hδ1.le (add_nonneg hE hG)]
  constructor
  · have hpaid : E + k * dipSz β ≤ (1 + δ) * B := by
      linarith only [hdip, herr, hsum, mul_le_mul_of_nonneg_left htwo hδ.le,
        mul_nonneg hδ.le hG]
    change (1 - δ) * E + (1 - δ) * k * dipSz β ≤ B
    rw [mul_assoc (1 - δ) k, ← mul_add]
    refine (mul_le_mul_of_nonneg_left hpaid (by linarith only [hδ1])).trans ?_
    rw [← mul_assoc]
    exact mul_le_of_le_one_left hB (by nlinarith [sq_nonneg δ])
  · apply ki δ hδ hδ1 b hb2 hlarge β M g hβ hdiff
    · have hmass := ks b g hg
      rw [kn b (by omega) g] at hmass
      exact hmass.trans (mul_le_mul_of_nonneg_left
        (by linarith only [htwo, hcentre, hE]) (by positivity))
    · linarith only [htwo, hG]

#print axioms cube_lemma_at

end HubbardPlane

namespace SquareTJ.Large31

open HubbardDoping.Spin (Label)
open HubbardDoping.Body (Near)
open HubbardPlane (T2 Z2 ee cube_lemma_at)
open WeakExchange.Flex
open scoped Classical

/-- Lemma 4.2 for one label on a rectangular mesh, with any positive
dipole coefficient allowed by the planar Green function. -/
theorem lemma_4_2_at (k : ℝ) (hk : 0 < k)
    (hkg : 2 * HubbardRegion.gamma .d2 * k ≤ 1 - HubbardRegion.gamma .d2)
    (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1 / 8) :
    ∃ b₀ : ℕ, ∀ b : ℕ, b₀ ≤ b → ∃ Cb : ℝ, 0 < Cb ∧
    ∀ [Mesh] (L : ℕ) [NeZero L] (l : ℕ) (v : T2 L) (Y : Finset (T2 L))
      (ω : T2 L → Label (T2 L)), 8 * b + 4 ≤ L →
      ∃ M : (T2 L → ℂ) →ₗ[ℂ] (T2 L → ℂ),
      (∀ β x, M β x ≠ β x → ∃ y, Flipped l v ω y ∧ Isolated b l v Y ω y ∧ Near (b - 1) y x) ∧
      ∀ β : T2 L → ℂ, (∀ y, Flipped l v ω y → β y = 0) →
        (1 - δ) * freeStarE b l v Y ω (M β) + (1 - δ) * k * dipE b l v Y ω β ≤ freeE l v ω β ∧
        ∀ y, Flipped l v ω y → Isolated b l v Y ω y →
          ∑ x, (if Near b y x then ‖M β x - β x‖ ^ 2 else 0) ≤
            δ / b * ∑ x, (if Near b y x then ‖β x‖ ^ 2 else 0) +
            Cb * ∑ a, ∑ x, if Near b y x ∧ Near b y (x + ee a) ∧ freeBond l v ω a x then
              ‖β (x + ee a) - β x‖ ^ 2 else 0 := by
  obtain ⟨b₁, hb₁⟩ := cube_lemma_at k hk hkg δ hδ hδ1
  refine ⟨max b₁ 2, fun b hb => ?_⟩
  have hb2 : 2 ≤ b := (le_max_right b₁ 2).trans hb
  obtain ⟨Cb, hCb, K, hK, hcube⟩ := hb₁ b ((le_max_left b₁ 2).trans hb)
  refine ⟨Cb, hCb, ?_⟩
  intro _ L _ l v Y ω hL
  refine ⟨cubeLin b l v Y ω K, ?_, ?_⟩
  · intro β x hx
    rw [i_lin_apply] at hx
    exact i_patch_support b l v Y ω β _ x hx
  intro β hβ
  let F := fun y : IsoY b l v Y ω => K (pbk β y.1)
  have hout : ∀ (y : IsoY b l v Y ω) (u : Z2), (∃ j, (b : ℤ) ≤ |u j|) →
      F y u = pbk β y.1 u := fun y u hu => hK (pbk β y.1) u hu
  have hF (y : IsoY b l v Y ω) := hcube (pbk β y.1) (by
    simpa only [pbk, i_cast_zero, add_zero] using hβ y.1 y.2.1)
  rw [i_lin_apply]
  constructor
  · have hsum := Finset.sum_le_sum (s := Finset.univ) fun y _ => (hF y).1
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
    rw [i_star_ledger b l v Y ω β F hb2 hL hout, i_free_ledger b l v Y ω β hL,
      i_dip_eq b l v Y ω β, mul_add, add_right_comm]
    exact add_le_add hsum (mul_le_of_le_one_left (i_residual_nonneg b l v Y ω β)
      (sub_le_self _ hδ.le))
  · intro y hy hi
    let s : IsoY b l v Y ω := ⟨y, hy, hi⟩
    rw [i_diff_eq b l v Y ω β F hb2 hL hout s,
      i_sum_near b (by omega) s.1 (fun x => ‖β x‖ ^ 2),
      i_local_bond_eq b l v Y ω β hL s]
    exact (hF s).2

#print axioms lemma_4_2_at

end SquareTJ.Large31
