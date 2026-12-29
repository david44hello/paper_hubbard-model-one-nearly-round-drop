-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.JoinClip
public import OneDrop.JoinCollapse
public import OneDrop.JoinUpper
public import FromZero.ClipEnergy
public import WeakExchange.JointHotCutBridge
import Mathlib

@[expose] public section
noncomputable section
namespace OneDrop.Shell.Joining
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface ExactHubbard ExactHubbard.Coherent
open WeakExchange.JointState
open scoped Matrix ComplexConjugate

open MeasureTheory Join Leaf Restore Reading
open scoped ComplexOrder

/-- Cost of the glued layer with the change to the first side charged as
well. Both retained regions still have exact prescribed marginals. -/
def Seam {d : Dim} {L : ℕ} [NeZero L] (Z : FromZero.Potential d L) (U μ m R : ℝ)
    (A B S : Region d L) (f f' : Ensemble d L) (c : ℝ) : Prop :=
  Attain A B (clip R S A f) f' (layerTest (d := d) U (exchangeDensity d.toNat) m (A ∪ B)ᶜ)
    (FromZero.Patch.box Z U μ f A - FromZero.Patch.box Z U μ (clip R S A f) A +
      chargeEdge U f A + chargeEdge U f' B + c)

lemma Seam.mono {d : Dim} {L : ℕ} [NeZero L] {Z : FromZero.Potential d L} {U μ m R : ℝ}
    {A B S : Region d L} {f f' : Ensemble d L} {c c' : ℝ}
    (h : Seam Z U μ m R A B S f f' c) (he : c ≤ c') :
    Seam Z U μ m R A B S f f' c' := Attain.mono h (add_le_add le_rfl he)
section
variable {d : Dim} {L : ℕ} [NeZero L] {A B : Region d L}
    {τ R w ς : ℝ} {kc : ℕ} {P P' : Finset (Region d L)}
    {ι ι' κ κ' K H : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
    [Fintype κ] [Fintype κ'] [Fintype H]
    {s : Side A τ P ι κ} {r : Side B τ P' ι' κ'} (G : Gluing R w ς kc s r K H)
    {U μ p : ℝ} {Z : FromZero.Potential d L} {D₀ : FromZero.Setup} {f f' : Ensemble d L}
    {col : V d L → Bool}
    {g : TJConf (V d L) → ℝ}
open JointHotCut HotCubes

set_option maxHeartbeats 1600000 in
/-- Exchange a bound for the modified projected wave for a bound on the
unmodified physical inputs, with a fee for the affected region only. -/
theorem clip_witness (h : FromZero.Patch.TrialData D₀ Z U μ p)
    (hu : 300000 ≤ U) (hL : 4 ≤ L) (hpol : 1 ≤ R) (hm : 0 ≤ μ)
    (hbip : Bipartite (torusGraph d.toNat L))
    (hg : IsLocalGauge (torusGraph d.toNat L) g)
    (hf : Records g f s.wave) (hf' : Records g f' r.wave)
    (hR : R = polaronR d U) (hτ : 0 < τ)
    (i₀ : H) (S : Region d L) (Ξ : Output d L)
    (hr : Resolves (Gluing.productMeasure A B τ P P' ι ι') (JointHotCut.trial G S 0) Ξ)
    (hi : SameReducedState A Ξ (removed s R S 0).wave)
    (hj : SameReducedState B Ξ r.wave)
    (E : ℝ) :
    let m := FromZero.Patch.adjusted d D₀ U μ
    surfaceEnergy d R m Finset.univ Ξ ≤ surfaceEnergy d R m A s.wave +
      surfaceEnergy d R m B r.wave + E →
    Seam Z U μ m R A B S f f' (E + clipCost d D₀.C₀ (D₀.C/U) * regionVol (d := d) U (lostSites d R S A)) := by
  intro m he
  have h₁ := clip_energy h (by rwa [← hR]) hm hu hL hg hbip hf S A
  have h₂ := clip_edge R S A f U
  have h₃ := clip_records (s := s) R S (by omega) hg hbip hf
  obtain ⟨col,hc⟩ := hbip
  have h₄ := clipped_join (μ := m) G S (collapse d L) (by linarith only [hu] : 4 ≤ U) hc hL i₀
    (realized hc (one_mul 1) (by omega) hg hτ h₃)
    (realized hc (prefix_sq A) (by omega) hg hτ hf') hr
  rw [increment,← hR,hi.surfaceEnergy_eq _ _ (Finset.Subset.refl A),
    hj.surfaceEnergy_eq _ _ (Finset.Subset.refl B)] at h₄
  dsimp only at h₁
  rw [← hR] at h₁
  change _ - surfaceEnergy d R m A (removed s R S 0).wave ≤ _ at h₁
  unfold Seam
  unfold JoinedLayer at h₄
  refine Attain.mono h₄ ?_
  unfold m
  linarith only [h₁,h₂,he]

end
section
open SquareTJ.WideJoin2D SquareTJ.WideCells2D
variable {L : ℕ} [NeZero L] {A B : Region .d2 L}
    {τ R w ς ζ : ℝ} {kc : ℕ} {P P' : Finset (Region .d2 L)}
    {ι ι' κ κ' K H : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
    [Fintype κ] [Fintype κ'] [Fintype H]
    {s : Side A τ P ι κ} {r : Side B τ P' ι' κ'} (G : WideGluing R w ς ζ kc s r K H)
    {U μ p : ℝ} {Z : FromZero.Potential .d2 L} {D₀ : FromZero.Setup} {f f' : Ensemble .d2 L}
    {col : V .d2 L → Bool}

open JointHotCut HotCubes
variable {g : TJConf (V .d2 L) → ℝ}

set_option maxHeartbeats 1600000 in
/-- Exchange a bound for the modified projected wave for a bound on the
unmodified physical inputs, with a fee for the affected region only. -/
theorem wide_clip_witness (h : FromZero.Patch.TrialData D₀ Z U μ p)
    (hu : 300000 ≤ U) (hL : 4 ≤ L) (hpol : 1 ≤ R) (hm : 0 ≤ μ)
    (hbip : Bipartite (torusGraph 2 L))
    (hg : IsLocalGauge (torusGraph 2 L) g)
    (hf : Records g f s.wave) (hf' : Records g f' r.wave)
    (hR : R = polaronR .d2 U) (hτ : 0 < τ)
    (i₀ : H) (S : Region .d2 L) (Ξ : Output .d2 L)
    (hr : Resolves (Gluing.productMeasure A B τ P P' ι ι') (SquareTJ.Wide.Hot.trial G S 0) Ξ)
    (hi : SameReducedState A Ξ (removed s R S 0).wave)
    (hj : SameReducedState B Ξ r.wave)
    (E : ℝ) :
    let m := FromZero.Patch.adjusted .d2 D₀ U μ
    surfaceEnergy .d2 R m Finset.univ Ξ ≤ surfaceEnergy .d2 R m A s.wave +
      surfaceEnergy .d2 R m B r.wave + E →
    Seam Z U μ m R A B S f f' (E + clipCost .d2 D₀.C₀ (D₀.C/U) * regionVol (d := .d2) U (lostSites .d2 R S A)) := by
  intro m he
  have h₁ := clip_energy h (by rwa [← hR]) hm hu hL hg hbip hf S A
  have h₂ := clip_edge R S A f U
  have h₃ := clip_records (s := s) R S (by omega) hg hbip hf
  obtain ⟨col,hc⟩ := hbip
  have h₄ := wide_clipped_join (μ := m) G S (collapse .d2 L) (by linarith only [hu] : 4 ≤ U) hc hL i₀
    (realized hc (one_mul 1) (by omega) hg hτ h₃)
    (realized hc (prefix_sq A) (by omega) hg hτ hf') hr
  rw [increment,← hR,hi.surfaceEnergy_eq _ _ (Finset.Subset.refl A),
    hj.surfaceEnergy_eq _ _ (Finset.Subset.refl B)] at h₄
  dsimp only at h₁
  rw [← hR] at h₁
  change _ - surfaceEnergy .d2 R m A (removed s R S 0).wave ≤ _ at h₁
  unfold Seam
  unfold JoinedLayer at h₄
  refine Attain.mono h₄ ?_
  unfold m
  linarith only [h₁,h₂,he]

end

end OneDrop.Shell.Joining
#print axioms OneDrop.Shell.Joining.clip_witness
#print axioms OneDrop.Shell.Joining.wide_clip_witness
