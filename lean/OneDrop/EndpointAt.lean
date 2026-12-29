-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.SmallGain
public import OneDrop.ResidualAt
public import OneDrop.EndGradAt
public import OneDrop.FiniteTestAt
public import FixedU.GainLast
import all FixedU.GainComparison
import Mathlib

@[expose] public section
noncomputable section
namespace SquareTJ.Large31

open MeasureTheory WeakExchange WeakExchange.Outside WeakExchange.CellSurface WeakExchange.Flex
open SquareTJ SquareTJ.Statements2D
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardDoping HubbardDoping.Spin
open HubbardDoping.Body hiding cellIdx fullCell freeBond weakBond droppedBond bondPhase amplAt
open HubbardPlane (torQbar T2 ee)
open scoped BigOperators ComplexConjugate Classical

open SquareTJ.CrudeGrad (Covers Labels RowFn cutSector)
open HubbardPlane (alpha0)

variable {L : ℕ} [NeZero L]


open Filter Topology


variable {α k : ℝ}
/-- Estimates for the endpoints of regular lines. The two leading energies
have their physical coefficient. The other terms can use any error that is
small compared with the indicated powers of the mesh and window sizes. -/
def EndpointBoundAt (α k : ℝ) : Prop :=
  ∃ A : ℝ, 0 < A ∧
    let c₁ : ℝ := 1/10
    ∀ B : ℝ, 0 < B → ∀ δ : ℝ, 0 < δ → δ ≤ 1/4 → δ ≤ k/(1+k)-α →
    ∃ b₀ : ℕ, 2 ≤ b₀ ∧ ∀ b : ℕ, b₀ ≤ b →
    ∀ᶠ R : ℝ in atTop, ∀ (s l q : ℕ),
      R^((1:ℝ)/3+c₁) ≤ l → (l:ℝ) ≤ R^(1-c₁) →
      R^(1-c₁/2) ≤ s → (s:ℝ) ≤ R → R ≤ q →
      ∀ [Mesh] (L : ℕ) [NeZero L], 4000*l ≤ L → s ≤ L →
        ∀ χ : Sites .d2 L → ℝ, (∀ x, χ x ∈ Set.Icc (0:ℝ) 1) →
        (∀ x y, (torusGraph 2 L).Adj x y → |χ x - χ y| ≤ B/q) →
        ∀ φ : ComplexWave .d2 L, ∃ K : ℕ, ∃ θ : ℝ,
        let F := cutSector χ φ
        ResidualAt α (bothAt b l K θ (wallK l) F) A (δ/4) l s (totalCost R q χ φ)
          (volumeMean (fun v => internalAt α k l v F b δ))

theorem endpoints_at (ha : alpha0 ≤ α) (ha' : α ≤ 1) (hk : 0 < k)
    (hkg : 2 * HubbardRegion.gamma .d2 * k ≤ 1 - HubbardRegion.gamma .d2)
    (h : JumpEstimate (1/10)) : EndpointBoundAt α k := by
  refine ⟨64,by norm_num,fun B hB δ hd hd1 hgap => ?_⟩
  let c : ℝ := 1/10
  have hc : 0 < c := by unfold c; norm_num
  obtain ⟨b₀,hb₀,hgrad⟩ := end_grad_bound_at α k ha hk hkg δ hd hd1 hgap
  obtain ⟨b₁,hj⟩ := h δ hd hd1
  refine ⟨max b₀ b₁,by omega,fun b hb => ?_⟩
  obtain ⟨P,hp,hp'⟩ := hgrad b (by omega)
  obtain ⟨Q,hq,hq'⟩ := end_weak_bound b (by omega)
  have hd' : 0 < δ/4 := by positivity
  filter_upwards [hj b (by omega),approximation_small hc hd' hB b,
    large_sizes hc (P+Q) (by positivity) (8*b+4:ℕ), uniform_rates hc hd b P Q,
    hole_scales hc (show 0 < (δ/4)^3 by positivity) Q,
    eventually_ge_atTop (1:ℝ)] with R hj' happ hs hu hn hR
  intro s l q hlo hhi hstep hsr hrq M L _ hL hsL χ hχ hLip φ
  let F := cutSector χ φ
  let T := totalCost R q χ φ
  have hf : ∀ Y, IsHoleFamily Y (F Y) := CrudeGrad.cutSector_valid χ φ
  obtain ⟨hP,hQ,hgeom⟩ := hu l hlo
  obtain ⟨hm,hθ,hhalf,hmass⟩ := hgeom L (by omega)
  obtain ⟨hlb,hl,_,_,hls,_,_⟩ := hs l s hlo hhi hstep
  have hbl : 8*b+4 ≤ l := by exact_mod_cast hlb
  have hsl : (s:ℝ) ≤ L := by exact_mod_cast hsL
  have hPL : P*l ≤ L := (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hq.le)
    (Nat.cast_nonneg _)).trans (hls.trans hsl)
  have hQL : Q*l ≤ L := (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hp.le)
    (Nat.cast_nonneg _)).trans (hls.trans hsl)
  have hkt : kinG F + holeG F/R^2 ≤ T :=
    le_add_of_nonneg_right (div_nonneg (Crude.occupation_nonneg ..) (sq_nonneg _))
  have he := hp' L l (levels l) (wallK l) (lineTol l) F hm.big hPL (by omega)
    hm.dyadic hm.top hm.pos hm.small hm.good hhalf hmass hm.fraction hf
  have hw := hq' L l (levels l) (wallK l) (lineTol l) F hm.big hQL
    hm.dyadic hm.top hm.pos hm.small hm.good hhalf hm.fraction hf
  have j := @hj' l hlo hhi M L _ (hstep.trans hsl) F hf
  refine ⟨levels l,lineTol l,residual_intro_at α k ha ha' hk hd hd1 hgap (by omega) (by omega) (by omega)
    (kinetic_le_cost R q χ φ) hf ?_ ?_ ?_ ?_⟩
  · exact free_cap_at k hd hf (kinetic_le_cost R q χ φ) hP he
  · exact j.weaken (fun _ _ _ => le_rfl) (add_le_add le_rfl (mul_le_mul_of_nonneg_left hkt hd.le))
  · exact weak_cap (by linarith) (by linarith) hd hf hkt hQ (hn l hlo) hw
  · exact @happ s l q hlo hhi hstep hsr hrq M L _ hsL (levels l) (lineTol l) (wallK l)
      hm (by linarith) rfl χ hχ hLip φ

def InternalAt (α k : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧
    let c₁ : ℝ := 1/10
    ∀ (C_lip : ℝ), 0 < C_lip →
    ∀ (δ : ℝ), 0 < δ → δ ≤ 1 / 4 → δ ≤ k/(1+k)-α →
      ∃ b₀ : ℕ, 2 ≤ b₀ ∧
      ∀ (b_iso : ℕ), b₀ ≤ b_iso →
        ∀ᶠ R : ℝ in atTop,
          ∀ (n₀ s₀ l q : ℕ), 1 ≤ δ ^ 3 * (n₀ : ℝ) → 1 ≤ l → 1 ≤ q →
            R ^ ((1 : ℝ) / 3 + c₁) ≤ (l : ℝ) → (l : ℝ) ≤ R ^ (1 - c₁) →
            R ≤ (q : ℝ) →
          ∀ (W : Window), W.n = n₀ → W.s = s₀ → W.α = α → W.δ = 1 / 16 →
          ∀ (L : ℕ) [NeZero L], IsEvenTorusSize L → Eq31Pointwise c₁ R n₀ s₀ L →
          ∀ [Mesh], 2*l ≤ L → 8*b_iso+4 ≤ L →
          ∀ (χ : Sites .d2 L → ℝ) (hχ : ∀ x, χ x ∈ Set.Icc (0 : ℝ) 1),
            (∀ x y, (torusGraph 2 L).Adj x y → |χ x - χ y| ≤ C_lip / (q : ℝ)) →
          ∀ (φ : ComplexWave .d2 L),
            let F := CrudeGrad.cutSector χ φ
            let nχ := occupation .d2 (thicken .d2 R (Finset.univ.filter fun x => χ x ≠ 0)) φ
            ∑ v : T2 L, (meshQAt W l v F - internalAt α k l v F b_iso δ) ≤
              (L : ℝ)^2 * (C * δ * (kinG F + holeG F / R^2 + nχ / (q:ℝ)^2))

private lemma gain_sum_at (β : ℝ) {V : Type} [Fintype V] (q t X : V → ℝ) (k e : ℝ)
    (ht : ∀ v, t v + β * X v ≤ k)
    (hq : ∑ v, (q v - t v) ≤ (Fintype.card V : ℝ) * e) :
    ∑ v, (q v + β * X v) ≤ (Fintype.card V : ℝ) * (k + e) := by
  have ha : ∑ v, (q v + β * X v) ≤ ∑ v, (k + (q v - t v)) :=
    Finset.sum_le_sum fun v _ => by linarith only [ht v]
  conv at ha => rhs; rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [mul_add]
  exact ha.trans (add_le_add le_rfl hq)

theorem small_translations (ha : alpha0 ≤ α) (hk : 0 < k)
    (hgap : α < k/(1+k)) (h : InternalAt α k) : SmallTranslation α := by
  obtain ⟨C,hC,h⟩ := h
  have hα : 0 ≤ α := (by norm_num [alpha0] : 0 ≤ alpha0).trans ha
  have hr : 0 < reserve α k := half_pos (sub_pos.mpr hgap)
  refine ⟨reserve α k,C,min (1/4) (k/(1+k)-α),hr,hC,lt_min (by norm_num) (sub_pos.mpr hgap),
    fun A hA δ hδ hmax => ?_⟩
  obtain ⟨hd,hg⟩ := le_min_iff.mp hmax
  obtain ⟨b₀,hb,hb'⟩ := h A hA δ hδ hd hg
  refine ⟨b₀,hb,fun b hble => ?_⟩
  have hbig : ∀ᶠ R : ℝ in atTop,
      ((8*b+4:ℕ):ℝ) ≤ R ^ ((1:ℝ)/3+1/10) :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/3+1/10)).eventually
      (eventually_ge_atTop _)
  filter_upwards [hb' b hble,hbig] with R hR hR'
  intro n s l q hn hl hq hll hlu hrq W hWn hWs hWa hWd L _ hev hs M h2 χ hχ hLip φ
  have hL : 8*b+4 ≤ L := by
    have h0 : 8*b+4 ≤ l := by exact_mod_cast hR'.trans hll
    omega
  have hh := @hR n s l q hn hl hq hll hlu hrq W hWn hWs hWa hWd L _ hev hs M h2 hL χ hχ hLip φ
  let F : Fam L := CrudeGrad.cutSector χ φ
  let N := occupation .d2 (thicken .d2 R (Finset.univ.filter fun x => χ x ≠ 0)) φ
  let E := C * δ * (kinG F + holeG F / R^2 + N / (q:ℝ)^2)
  have hc : (Fintype.card (T2 L) : ℝ) = (L:ℝ)^2 := by simp [ZMod.card]
  have ht (v : T2 L) := internal_keeps_X_at α k l v F b δ hk hα hl (by omega) hL
    (CrudeGrad.cutSector_valid χ φ) hδ hd hg
  have ht' := gain_sum_at (reserve α k) (fun v => meshQAt W l v F) (fun v => internalAt α k l v F b δ)
    (fun v => meshX l b v F) (kinG F) E ht
  rw [hc] at ht'
  exact ht' hh

end SquareTJ.Large31
#print axioms SquareTJ.Large31.endpoints_at
#print axioms SquareTJ.Large31.small_translations
