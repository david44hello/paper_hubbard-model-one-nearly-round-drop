-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.BandSum
public import OneDrop.DressedDrop
import all OneDrop.SampleReserve
import Mathlib

@[expose] public section
noncomputable section
namespace OneDrop.Shell.Joining

open Filter Topology MeasureTheory HubbardCoexistence HubbardFerro HubbardSurface
open FixedU (V SetOfSites)
open HubbardRegion (Space Lattice)
open WeakExchange (thicken)
open OneDrop.Transfer (siteAt cells)
open OneDrop.ScaleTransfer (cells_measurable cells_volume cells_finite)
open scoped Classical ENNReal

variable {d : Dim} {L : ℕ} [NeZero L] {a : Parameters d} {s : Drop d}
    {r ζ R H h u S : ℝ} {A : Finset (Lattice d)} {x : Space d}
    {Y : SetOfSites d L} {q : ℕ}

variable {G : Space d → ℝ} {J ξ : ℝ}
open RoundDrop (aCost)

open OneDrop.Transfer (Bundle)
variable {ι : Type} [Fintype ι] {K ψ φ : Space d → ℝ}
    {m t C : ℝ} {f F : Space d → Bundle ι}

def meshFee (a : Parameters d) (S J R : ℝ) :=
  2*(J+kappaConst d*J)/R*(bandCost a*S) + aCost d * omegaCountError a R

lemma meshFee_limit (a : Parameters d) (S J : ℝ) :
    Tendsto (meshFee a S J) atTop (𝓝 0) := by
  have ht : Tendsto (fun R : ℝ => 2*(J+kappaConst d*J)/R) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  unfold meshFee
  simpa only [zero_mul,mul_zero,zero_add] using (ht.mul_const (bandCost a*S)).add
    ((tendsto_omegaCountError a).const_mul (aCost d))

lemma bill_shift (s : Drop d) (F : Space d → Bundle ι) (ψ : Space d → ℝ)
    (hξ : 0 ≤ ξ) (x : Space d) (hb : |lineBill s F ψ 1 x| ≤ C) :
    lineBill s F ψ ξ x ≤ lineBill s F ψ 0 x + ξ*C := by
  have he : lineBill s F ψ ξ x =
      lineBill s F ψ 0 x + ξ*(lineBill s F ψ 1 x - lineBill s F ψ 0 x) := by
    simp only [lineBill,add_sub_add_right_eq_sub,← Finset.sum_sub_distrib,
      Finset.mul_sum,add_right_comm _ (_ + _ * ψ x ^ 2),← Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [he]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    ((sub_le_self _ (lineBill_nn s F ψ le_rfl x)).trans ((le_abs_self _).trans hb)) hξ)

set_option maxHeartbeats 1200000 in
lemma CoreScale.sum_shell (e : CoreScale a R r S q)
    (hs : SmoothAt ζ a r s) (hA : IsOmega R (region a s) A)
    (hR : 1 / a.c ≤ R) (hrow : SamplePlan a r s K m t f F φ ψ)
    (hJ : 0 < J) (hρ : LipschitzWith ⟨J,hJ.le⟩ (rawRho F ψ))
    (hb : LipschitzWith ⟨J,hJ.le⟩ (lineBill s F ψ 0))
    (hC : ∀ x, |lineBill s F ψ 1 x| ≤ C)
    {B : Finset ↥A} (hb' : ∀ z : ↥A, z ∉ B → scaledPoint R z.val ∈ deep a r a.D)
    (hξ : 0 ≤ ξ) :
    (∑ z ∈ B, (lineBill s F ψ ξ (scaledPoint R z.val) -
      kappaConst d * rawRho F ψ (scaledPoint R z.val) + exchangeDensity d.toNat)) / R^d.toNat ≤
      (RoundDrop.surfaceTerm d + ζ + meshFee a S J R)*r^(d.toNat-1) +
        ξ*C*((B.card:ℝ)/R^d.toNat) := by
  let G := fun x => lineBill s F ψ 0 x - kappaConst d*rawRho F ψ x
  have he : ∀ᵐ x ∂volume, G x = s.u.kineticAt x - kappaConst d * s.u.rho x := by
    filter_upwards [hrow.lineBill hs 0,hrow.coat.density] with x hx hρ'
    simp [G,hx,hρ',rawRho]
  have hc : Continuous G := hb.continuous.sub (hρ.continuous.const_mul _)
  have hd (x) (hx : x ∈ deep a r a.D) : G x = -aCost d := deep_price hs hc he hx
  have hi := hs.integrable.2.1.sub (hs.integrable.1.const_mul (kappaConst d))
  have hi' : Integrable G volume := hi.congr (EventuallyEq.symm he)
  have hn : (∫ x, G x) = net s.u := by
    rw [integral_congr_ae he,integral_sub hs.integrable.2.1
      (hs.integrable.1.const_mul _), integral_const_mul]
    rfl
  have hk := Sec1.kappaConst_pos d
  have hl (x y) : G x - G y ≤ (J+kappaConst d*J) * dist y x := by
    have h₁ := (le_abs_self _).trans ((Real.dist_eq ..).symm.le.trans (hb.dist_le_mul x y))
    have h₂ := (le_abs_self _).trans ((Real.dist_eq ..).symm.le.trans (hρ.dist_le_mul y x))
    rw [dist_comm x y] at h₁
    change lineBill s F ψ 0 x - lineBill s F ψ 0 y ≤ J * dist y x at h₁
    change rawRho F ψ y - rawRho F ψ x ≤ J * dist y x at h₂
    unfold G
    linarith only [h₁,mul_le_mul_of_nonneg_left h₂ hk.le]
  have hout (x) (hx : x ∉ region a s) : 0 ≤ G x := by
    obtain ⟨h₁,h₂⟩ := hrow.off hx
    simpa [G,rawRho,h₁,h₂] using lineBill_nn s F ψ le_rfl x
  have hq := e.quadrature hs hA hi' (by positivity) hl hout hd
  rw [hn] at hq
  have ho := hs.omega_count_le hA hR e.rpos.le
  have hsum : ∑ z ∈ B, (G (scaledPoint R z.val) + aCost d) =
      (∑ z : ↥A, G (scaledPoint R z.val)) + A.card*aCost d := by
    rw [Finset.sum_subset (f := fun z : ↥A => G (scaledPoint R z.val) + aCost d) (Finset.subset_univ B) (fun x _ hx => by rw [hd _ (hb' x hx),neg_add_cancel]),
      Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_coe]
  have hcost := hs.cost
  rw [cost_eq_net a s hs.state] at hcost
  refine le_trans (div_le_div_of_nonneg_right (Finset.sum_le_sum
    (g := fun z : ↥A => G (scaledPoint R z.val) + aCost d + ξ*C) fun z _ => ?_) (pow_pos e.Rpos _).le) ?_
  · unfold G
    change _ ≤ _ + exchangeDensity d.toNat + ξ*C
    linarith only [bill_shift s F ψ hξ (scaledPoint R z.val) (hC _)]
  rw [Finset.sum_add_distrib,hsum,Finset.sum_const,nsmul_eq_mul,add_div,add_div]
  have ha : 0 ≤ aCost d := (Sec1.exchangeDensity_pos d).le
  unfold meshFee
  simp only [div_eq_mul_inv] at hq ho ⊢
  linarith only [hq,hcost,mul_le_mul_of_nonneg_left ho ha]

end OneDrop.Shell.Joining
#print axioms OneDrop.Shell.Joining.CoreScale.sum_shell
