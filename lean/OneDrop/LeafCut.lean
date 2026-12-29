-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.AfterTransfer
public import OneDrop.FromLeaf

/-! The continuum state and the good event in Proposition 5.2 can be
chosen using only the leaf and the independent cut. A single choice
of the remaining data for each leaf controls both expectations. -/

@[expose] public section
noncomputable section
namespace OneDrop.Pairs

open Filter Topology MeasureTheory HubbardCoexistence HubbardFerro FixedU
open RoundDrop (surfaceTerm surfaceScale Orbitals)
open WeakExchange (Law)
open scoped Classical ENNReal

namespace Experiment

variable {d : Dim} {L : ℕ} [NeZero L] {A : Trial d L} {f : Vec d L}
    (E : Experiment A f)

/-- Successive choices preserve positive conditional weight. -/
theorem select_outcome (s : A.Leaf f) (g : E.Outcome s → ℝ) :
    ∃ ω, E.positive s ω ∧ g ω ≤ E.conditional s g := by
  let atI := fun (t : ExactHubbard.Draw d A.G.q)
      (r : WeakExchange.Absorb.Radii A.G.M) (I : WeakExchange.Region d L) =>
    (E.read s t).table.ν.mean fun i => g ⟨t,r,I,i⟩
  let atR := fun t r => (A.interiorLaw s.val r).mean (atI t r)
  let shift := fun t => A.radii.mean (atR t)
  obtain ⟨t, ht, et⟩ := WeakExchange.TruncatedPair.Law.exists_le_mean A.shifts shift
  obtain ⟨r, hr, er⟩ := WeakExchange.TruncatedPair.Law.exists_le_mean A.radii (atR t)
  obtain ⟨I, hI, eI⟩ :=
    WeakExchange.TruncatedPair.Law.exists_le_mean (A.interiorLaw s.val r) (atI t r)
  obtain ⟨i, hi, ei⟩ :=
    WeakExchange.TruncatedPair.Law.exists_le_mean (E.read s t).table.ν
      (fun i => g ⟨t,r,I,i⟩)
  exact ⟨⟨t,r,I,i⟩,⟨ht,hr,hI,hi⟩,ei.trans (eI.trans (er.trans et))⟩

def leafCutMean (g : A.Leaf f → V d L → ℝ) : ℝ :=
  E.leaves.mean fun s => (WeakExchange.Outside.unifSiteLaw d L).mean (g s)

/-- No auxiliary readings enter the states, event or averages. -/
def leafCutBounds (X ζ C₀ : ℝ) : Prop :=
  ∃ u : A.Leaf f → V d L → Orbitals d, ∃ good : A.Leaf f → V d L → Prop,
    E.leafCutMean (fun s t => (u s t).excess) ≤ X + ζ * surfaceScale d A.h ∧
    (∀ s t, (u s t).IsState ∧ ∀ᵐ x ∂volume,
        (u s t).rho x + (u s t).kineticAt x ≤ C₀) ∧
    1 - ζ ≤ E.leafCutMean (fun s t => if good s t then 1 else 0) ∧
    ∀ s t, good s t →
        |(u s t).trace - (A.h : ℝ)| ≤ ζ * A.h ∧
        volume (symmDiff (u s t).occupied (A.cutFull s.val t)) ≤
          ENNReal.ofReal (ζ * A.h)

private theorem scalar_selection {x y p q X η ζ S B : ℝ}
    (hs : 0 < S) (hb : 0 < B) (hpen : X + ζ*S ≤ B*S*ζ)
    (hη : (1+B)*η ≤ ζ) (hx : x ≤ X + η*S) (hp : 1-η ≤ p)
    (hy : 0 ≤ y) (hq : q ≤ 1)
    (h : y + (-(B*S))*q ≤ x + (-(B*S))*p) :
    y ≤ X + ζ*S ∧ 1-ζ ≤ q := by
  have hbs := mul_pos hb hs
  have ha := mul_le_mul_of_nonneg_left hp hbs.le
  have hc := mul_le_mul_of_nonneg_right hη hs.le
  have hd : y + B*S*(1-q) ≤ X + ζ*S := by
    linarith only [h, hx, ha, hc]
  constructor
  · exact (le_add_of_nonneg_right (mul_nonneg hbs.le (sub_nonneg.mpr hq))).trans hd
  · exact le_of_mul_le_mul_left (by linarith only [hy,hd,hpen]) hbs

/-- Reward the good event by a constant multiple of surface order.
Choose one reading for each leaf before seeing the cut. -/
theorem select_leaf {X η ζ B C₀ : ℝ} (hh : 1 ≤ A.h)
    (hb : 0 < B) (hB : surfaceTerm d + 1 + ζ ≤ B*ζ)
    (he : (1+B)*η ≤ ζ) (hle : η ≤ ζ)
    (hX : X ≤ (surfaceTerm d + 1) * surfaceScale d A.h)
    (H : E.continuumBounds X η C₀) : E.leafCutBounds X ζ C₀ := by
  obtain ⟨u,G,hmean,hstates,hgood,htrace⟩ := H
  let S := surfaceScale d A.h
  let tLaw := WeakExchange.Outside.unifSiteLaw d L
  let e := fun s ω t => (u s ω t).excess
  let p := fun s ω t => if G s ω t then (1:ℝ) else 0
  let price := fun s ω => tLaw.mean fun t => e s ω t + (-(B*S)) * p s ω t
  choose pick live bound using fun s => E.select_outcome s (price s)
  let v := fun s => u s (pick s)
  let good := fun s => G s (pick s)
  let y := fun s => e s (pick s)
  let q := fun s => p s (pick s)
  have hprice :
      E.leafCutMean y + (-(B*S)) * E.leafCutMean q ≤
        E.cutMean e + (-(B*S)) * E.cutMean p := by
    have h := E.leaves.mean_le (f := fun s => price s (pick s))
      (g := fun s => E.conditional s (price s)) (fun s _ => bound s)
    simp only [price,conditional,Law.mean_add,Law.mean_scale] at h
    exact h
  have hy : 0 ≤ E.leafCutMean y := by
    unfold leafCutMean
    rw [← E.leaves.mean_const 0]
    refine E.leaves.mean_le fun s _ => ?_
    rw [← (WeakExchange.Outside.unifSiteLaw d L).mean_const 0]
    exact Law.mean_le _ fun t _ =>
      trace_nonnegative (RoundDrop.continuum_order d) (hstates s _ (live s) t).1
  have hq : E.leafCutMean q ≤ 1 := by
    unfold leafCutMean
    rw [← E.leaves.mean_const 1]
    refine E.leaves.mean_le fun s _ => ?_
    rw [← (WeakExchange.Outside.unifSiteLaw d L).mean_const 1]
    refine Law.mean_le _ fun t _ => ?_
    simp only [q,p]
    split <;> norm_num
  have hs := RoundDrop.scale_pos d hh
  have hpen : X + ζ*S ≤ B*S*ζ := by
    have hi := mul_le_mul_of_nonneg_right hB hs.le
    unfold S
    linarith only [hX,hi]
  obtain ⟨hm,hg⟩ := scalar_selection hs hb hpen he hmean hgood hy hq hprice
  refine ⟨v,good,hm,fun s => hstates s _ (live s),hg,?_⟩
  intro s t ht
  have hd := htrace s _ (live s) t ht
  have htol := mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg (α := ℝ) A.h)
  exact ⟨hd.1.trans htol, hd.2.trans (ENNReal.ofReal_le_ofReal htol)⟩

end Experiment
end OneDrop.Pairs
#print axioms OneDrop.Pairs.Experiment.select_leaf

namespace OneDrop.Pairs
open Filter Topology MeasureTheory HubbardCoexistence HubbardFerro FixedU
open RoundDrop (surfaceTerm surfaceScale Orbitals)
open scoped Classical ENNReal

theorem Parameters.relax {P : Parameters} {d : Dim} {η ζ : ℝ} (hp : P.valid d η)
    (hle : η ≤ ζ) : P.valid d ζ := by
  obtain ⟨hb,hw,he,hm,h₄,hc,hk,hl,hς,hζ,hm',hw',h⟩ := hp
  exact ⟨hb,hw,he,hm,⟨h₄.1,h₄.2.trans (mul_le_mul_of_nonneg_left hle hb.1.le)⟩,
    hc,hk,⟨hl.1,hl.2.trans hle⟩,hς,hζ,hm',hw',h⟩

/-- Proposition 5.2 with both conclusions on the leaf and cut marginal.
Additional random variables can be retained on the probability space
without being used in the construction. -/
def leafCutLaw : Prop :=
  ∀ d : Dim,
  ∀ ζ ∈ Set.Ioc (0 : ℝ) 1,
  ∃ bMax ∈ Set.Ioo (0 : ℝ) (1 / 8),
  ∀ b ∈ Set.Ioc (0 : ℝ) bMax,
  ∃ P : Parameters, P.b = b ∧ P.valid d ζ ∧
  ∃ s : ℝ, P.sMin ≤ s ∧
  ∃ B : GridPlan d,
  ∃ C₀ : ℝ, 1 ≤ C₀ ∧
  ∃ α' ∈ Set.Ico (alpha₀ d) (HubbardRegion.alpha d),
    onLargeTori d P B s α' (surfaceTerm d + 1)
      (fun L [NeZero L] _A _f E X =>
        E.leafCutBounds X ζ C₀)

end OneDrop.Pairs

namespace OneDrop.Results
open Pairs HubbardCoexistence RoundDrop

theorem proposition_5_2_leaf_cut : leafCutLaw := by
  intro d ζ hζ
  have hs := surface_positive d
  let B := (surfaceTerm d + 2) / ζ
  have hz := hζ.1
  have hb : 0 < B := by unfold B; positivity
  have hp : surfaceTerm d + 1 + ζ ≤ B*ζ := by
    rw [show B * ζ = surfaceTerm d + 2 from div_mul_cancel₀ _ hz.ne']
    linarith only [hζ.2]
  let η := ζ / (1+B)
  have he : 0 < η := by unfold η; positivity
  have heq : (1+B)*η = ζ := mul_div_cancel₀ _ (by positivity : 1+B ≠ 0)
  have hle : η ≤ ζ := by nlinarith only [heq,hb,he]
  obtain ⟨bMax,hm,H⟩ := proposition_5_2 d η ⟨he,hle.trans hζ.2⟩
  refine ⟨bMax,hm,?_⟩
  intro b ha
  obtain ⟨P,hb',hv,s,hs',G,C₀,hc,α',hα,W,hw,R,hR,n,hn,c,hc',build⟩ := H b ha
  refine ⟨P,hb',Parameters.relax hv hle,s,hs',G,C₀,hc,α',hα,W,hw,R,hR,n,hn,c,hc',?_⟩
  intro U hu hr m hm L inst hL hN hsize
  obtain ⟨A,hU,hh,hP,he',ha',Z,Y,hz',hy,hch,test⟩ := build U hu hr m hm L hL hN hsize
  refine ⟨A,hU,hh,hP,he',ha',Z,Y,hz',hy,hch,?_⟩
  intro g hg hnorm X hx
  obtain ⟨E,hv',hest⟩ := test g hg hnorm hx
  refine ⟨E,hv',E.select_leaf (by rw [hh]; exact hn.trans hm) hb hp heq.le hle ?_ hest⟩
  rw [hh]
  exact hx

end OneDrop.Results
#print axioms OneDrop.Results.proposition_5_2_leaf_cut
