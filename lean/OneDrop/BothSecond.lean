-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.DeficitSecond
public import OneDrop.ContourEnd
public import OneDrop.CubicConstant
public import OneDrop.PlaneConstant
import Mathlib

@[expose] public section
noncomputable section
namespace OneDrop.Boundary
open Filter Topology HubbardCoexistence HubbardFerro FixedU WeakExchange ExactHubbard
open FromZero FromZero.Patch FromZero.Leaf FromZero.Labels OneDrop.Torus
open scoped Classical

variable {d : Dim} {L h k M : ℕ} [NeZero L] {G : Layout d L} {Z : Potential d L}
    {ψ : Vec d L} {t : G.Record} {D₀ : Setup} {U S b c δ ε e C₁ α K γ : ℝ}

theorem constant_tilt (d : Dim) : ConstantTilt d (setupFor d) := by
  cases d with
  | d2 => exact plane_constant
  | d3 => exact cube_constant

lemma eventually_allowed (d : Dim) (hb : 0 < b) (hα : 0 < α) (hk : 0 < K) :
    ∀ᶠ M : ℕ in atTop, allowance d M (priceTarget d b α) K ≤ 2 * unitPrice d b α := by
  have hv : 0 < unitPrice d b α := mul_pos hα (Real.rpow_pos_of_pos hb _)
  have hf := grid_factor_pos d
  let u := 147456 * (2:ℝ)^19 * K
  have hu : 0 < u := by unfold u; positivity
  have h := (tendsto_pow_const_mul_const_pow_of_lt_one d.toNat
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).const_mul ((3:ℝ)^d.toNat)
  rw [mul_zero] at h
  filter_upwards [h.eventually_le_const (show 0 < unitPrice d b α / gridFactor d / u by positivity),
    eventually_ge_atTop (1:ℕ)] with M ht hM
  have hM' : (1:ℝ) ≤ M := by exact_mod_cast hM
  have hpow : ((2:ℝ)*M+1)^d.toNat * (1/2:ℝ)^M ≤ unitPrice d b α / gridFactor d / u := by
    refine le_trans ?_ ht
    rw [← mul_assoc,← mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
      (by linarith only [hM']) _) (by positivity)
  rw [le_div_iff₀ hu,le_div_iff₀ hf] at hpow
  have he := div_mul_cancel₀ (unitPrice d b α) hf.ne'
  unfold allowance outerTail priceTarget
  unfold u at hpow
  linarith only [hpow,he]

def BothSecond (d : Dim) (C₁ b α β Cb Cb' : ℝ) (M : ℕ) (c : ℝ) :=
  ∀ᶠ S : ℝ in atTop, ∃ z : ℝ, 0 < z ∧ ∃ l : ℝ, ∀ᶠ U : ℝ in atTop,
  ∀ L : ℕ, ∀ [NeZero L], admissibleSide L → l ≤ ell d U L →
  ∀ Z : Potential d L, Applies (setupFor d) U Z →
  ∀ k : ℕ, ∀ G : Layout d L, ProductLayout G U S (1/2) M k →
    OneDrop.Leaf.Second G Z U b c α Cb C₁ ∧
    DeficitSecond G Z U b c β Cb' C₁ (4*b) z

lemma affordable_wide (d : Dim) (M : ℕ) (hε : 0 < ε) :
    ∀ᶠ S : ℝ in atTop, ∀ᶠ U : ℝ in atTop, ∀ L : ℕ, ∀ [NeZero L],
    ∀ G : Layout d L, standard G U → G.M = M → G.scale U 0 ∈ Set.Icc S (2*S) →
      affordable G (setupFor d) U ε := by
  have hsurf : ∀ᶠ S : ℝ in atTop, ∀ᶠ U : ℝ in atTop, ∀ L : ℕ, ∀ [NeZero L],
      ∀ G : Layout d L, rangeOf G M G.k U S → affordable G (setupFor d) U ε := by
    filter_upwards [eventually_ge_atTop (1:ℝ)] with S hs
    exact affordable_eventually d (setupFor d) M hs hε
  filter_upwards [eventual_anchors hsurf] with S hs
  filter_upwards [hs] with U hu
  intro L inst G hst hM hw
  exact hu _ hw L G ⟨hst,hM,rfl,(anchor_mem hw).2⟩

set_option maxHeartbeats 2100000 in
/-- Use the same grid and price parameters for the two independent
comparisons. The positive deficit coefficient is chosen after S and
before any choice of repulsion, side length or charge. -/
theorem both_second (ht : TorusConstant d C₁) :
    ∃ b₀ ∈ Set.Ioc (0:ℝ) (1/128), ∃ α β : ℝ, 0 < α ∧ 0 < β ∧
      ∀ b ∈ Set.Ioc (0:ℝ) b₀, ∃ Cb Cb' : ℝ, 0 < Cb ∧ 0 < Cb' ∧
      ∀ᶠ M : ℕ in atTop, ∀ c ∈ Set.Ioc (0:ℝ) 1, BothSecond d C₁ b α β Cb Cb' M c := by
  obtain ⟨b₁,hb₁,α,hα,hmain⟩ := Results.projections d
  obtain ⟨b₂,hb₂,β,hβ,haux⟩ := constant_tilt d
  refine ⟨min b₁ b₂,⟨lt_min hb₁.1 hb₂.1,(min_le_left _ _).trans hb₁.2⟩,α,β,hα,hβ,?_⟩
  intro b hb
  obtain ⟨ha,hb'⟩ := le_min_iff.mp hb.2
  have hsmall : b ∈ Set.Ioo (0:ℝ) (1/8) := ⟨hb.1,by linarith only [ha,hb₁.2]⟩
  obtain ⟨K,γ,D,hK,hγ,hD,base⟩ := hmain b ⟨hb.1,ha⟩
  obtain ⟨K',γ',D',hK',hγ',hD',tilt⟩ := haux b ⟨hb.1,hb'⟩
  have hr := HubbardSurface.Sec1.rhoStarConst_pos d
  have hc := ht.1
  have he := slack_pos d hb.1 hα
  have he' := slack_pos d hb.1 hβ
  have hm : 0 < unitPrice d b β := mul_pos hβ (Real.rpow_pos_of_pos hb.1 _)
  refine ⟨voidRate d C₁ + D,voidRate d C₁ + D',by unfold voidRate; positivity,
    by unfold voidRate; positivity,?_⟩
  filter_upwards [eventually_ge_atTop (20:ℕ),eventually_allowed d hb.1 hα hK,
    eventually_allowed d hb.1 hβ hK'] with M hM hprice hprice'
  intro c hcc
  filter_upwards [affordable_wide d M (by positivity : 0 < priceSlack d b α / 6),
    affordable_wide d M (by positivity : 0 < priceSlack d b β / 6),
    void_uniform d (setupFor d) M ht he,void_uniform d (setupFor d) M ht he',
    base M hM c hcc,tilt M hM c hcc,eventually_ge_atTop (1:ℝ),
    eventually_ge_atTop (147456*K/γ),eventually_ge_atTop (147456*K'/γ')]
    with S hs hs' hv hv' hproj htilt hS hsize hsize'
  obtain ⟨l₀,hvoid⟩ := hv
  obtain ⟨l₀',hvoid'⟩ := hv'
  obtain ⟨δ,hδ,l,hp⟩ := hproj
  obtain ⟨δ',hδ',z₀,hz₀,go⟩ := htilt
  have hnn := band_nn d M (by linarith only [hS] : 0 ≤ 2*S)
  let z := min z₀ (unitPrice d b β/(bandCost d M (2*S)+1))
  have hz : 0 < z := by unfold z; positivity
  obtain ⟨l',hp'⟩ := go z ⟨hz,min_le_left _ _⟩
  have hbnd := (le_div_iff₀ (by positivity : 0 < bandCost d M (2*S)+1)).mp
    (show z ≤ unitPrice d b β/(bandCost d M (2*S)+1) from min_le_right _ _)
  refine ⟨z,hz,max (max l₀ l₀') (max l l'),?_⟩
  let v := priceSlack d b β/8
  have hvp : 0 < v := by unfold v; positivity
  filter_upwards [hvoid,hvoid',hp,hp',hs,hs',setup_available d,FromZero.radius_large d,
    FromZero.Leaf.initial_bounds d,eventually_ge_atTop (24:ℝ),
    (radius_tends d).eventually_ge_atTop (1/δ),(radius_tends d).eventually_ge_atTop (1/δ'),
    eventually_ge_atTop (z*crossFactor d/v),eventually_ge_atTop (z*(2*(2*S)^(d.toNat+2))/v)]
    with U hv₁ hv₂ hp₁ hp₂ hf hf' hav hR hμ hu hδR hδR' hcost hj
  intro L inst hL hl Z hZ k G hg
  simp only [max_le_iff] at hl
  have hU : 0 < U := by linarith only [hu]
  have ⟨hpr,hχ,hst,hM',hk,hdy,hw,hper,htop⟩ := hg
  have hR' := HubbardSurface.polaronR_pos d hU
  have hG₁ : ProductLayout G U S δ M k := ⟨hpr,hχ,hst,hM',hk,hdy,hw,
    hper.mono hR'.le hδ.2 ((div_le_iff₀' hδ.1).mp hδR),htop⟩
  have hG₂ : ProductLayout G U S δ' M k := ⟨hpr,hχ,hst,hM',hk,hdy,hw,
    hper.mono hR'.le hδ'.2 ((div_le_iff₀' hδ'.1).mp hδR'),htop⟩
  have hbig := mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hU.le (one_le_pow₀ hR (n := 2))) hvp.le
  have hs₀ := (zero_le_one.trans hS).trans hw.1
  have hband : z * bandCost d G.M (G.scale U 0) ≤ unitPrice d b β := by
    rw [hM']
    exact (mul_le_mul_of_nonneg_left ((band_mono d M hs₀ hw.2).trans
      (le_add_of_nonneg_right zero_le_one)) hz.le).trans hbnd
  have hj₁ := (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hs₀ hw.2 (d.toNat+2)) (by norm_num : (0:ℝ) ≤ 2)) hz.le).trans
    (((div_le_iff₀' hvp).mp hj).trans hbig)
  obtain ⟨p,hpress,hres⟩ := hp₂ L hL hl.2.2 Z hZ k G hG₂
  have hdef := project_deficit hZ hU hst hsmall hβ hz (mul_nonneg (by norm_num) hb.1.le)
    hpress (((div_le_iff₀' hvp).mp hcost).trans hbig) hband hj₁ hres
  exact ⟨second_at hZ hu hR hav hμ.1.1 hst (hf L G hst hM' hw) hα hsmall hK.le hγ.le
      ((div_le_iff₀' hγ).mp (hsize.trans hw.1)) (hM'.symm ▸ hprice)
      (hv₁ L hL hl.1.1 Z hZ G hg b hsmall c) (hp₁ L hL hl.2.1 Z hZ k G hG₁),
    deficit_second_at hZ hu hR hav hμ.1.1 hst (hf' L G hst hM' hw) hβ hsmall hK'.le hγ'.le
      ((div_le_iff₀' hγ').mp (hsize'.trans hw.1)) (hM'.symm ▸ hprice')
      (hv₂ L hL hl.1.2 Z hZ G hg b hsmall c) hdef⟩

end OneDrop.Boundary
#print axioms OneDrop.Boundary.both_second
