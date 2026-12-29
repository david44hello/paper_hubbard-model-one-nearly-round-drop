-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.JoinOffer
public import FromZero.DrawAverage
public import OneDrop.LiftDensity
import Mathlib

@[expose] public section
noncomputable section
namespace OneDrop.Shell.Joining

open Filter Topology HubbardCoexistence HubbardFerro HubbardSurface
open WeakExchange WeakExchange.GlueAverage WeakExchange.JointState
open ExactHubbard ExactHubbard.Coherent
open FixedU (V SetOfSites)
open FromZero (Potential Setup Applies)
open FromZero.Patch (periodicMean multipleFour box adjusted spatialFee wallRate boundaryVolume)
open scoped Classical

variable {d : Dim} {L q : ℕ} [NeZero L] {U μ R c η W M δ ζ r : ℝ} {D₀ : Setup}
    {Z : Potential d L} {I J Ω S : SetOfSites d L} {f g : Ensemble d L}
    {a : Parameters d} {s : Drop d} {A : Finset (HubbardRegion.Lattice d)}
    {ι : Type} [Fintype ι] {π : Law ι}

def wallTerm (D₀ : Setup) (U η : ℝ) (I J : Region d L) :=
  let R := polaronR d U
  bulkError R (adjusted d D₀ U (m₀ d U - η)) I J + bondFee d R I J

def denseTerm (Z : Potential d L) (U : ℝ) (g : Ensemble d L) (J : Region d L) :=
  box Z U (m₀ d U) g J + chargeEdge U g J

def shellTerm (Z : Potential d L) (U η : ℝ) (f : Ensemble d L)
    (A : Finset (HubbardRegion.Lattice d)) (I : Region d L) :=
  box Z U (m₀ d U - η) f (I ∩ placed A L) + chargeEdge U f I

lemma wallTerm_le (hR : R = polaronR d U) (hr : 0 < R)
    (hM : GluePrice.seaBulkDefect d L R (adjusted d D₀ U (m₀ d U - η)) + 2*(D₀.C/U) ≤ M)
    (I J : Region d L) (W : ℝ) :
    W * boundaryVolume (d := d) U J + wallTerm D₀ U η I J + layerFee D₀ U I J ≤
      spatialFee R D₀.C₀ W M I J := by
  subst R
  have heq : regionVol (d := d) U (I ∪ J)ᶜ = WeakExchange.vol d (polaronR d U) (layer I J) := by
    rw [show (I ∪ J)ᶜ = layer I J by ext; simp]; rfl
  have h₁ := mul_le_mul_of_nonneg_right hM
    (show 0 ≤ WeakExchange.vol d (polaronR d U) (layer I J) by unfold WeakExchange.vol; positivity)
  rw [layerFee,heq]
  simp only [wallTerm,boundaryVolume,bulkError,bondFee,edgeSize,spatialFee,wallRate,
    WeakExchange.vol,div_eq_mul_inv] at h₁ ⊢
  linarith only [h₁]

lemma product_mean (π : Law ι) (G : ι → V d L → ℝ) :
    (π.withUniform (V d L)).mean (fun z => G z.1 (multipleFour d z.2)) =
      π.mean (fun z => periodicMean d (G z)) := by
  rw [Law.mean_withUniform]
  simp only [periodicMean,FromZero.Patch.site_mean,Phys.card_site]
  rfl

lemma periodic_add (F : V d L → ℝ) (c : ℝ) :
    periodicMean d (fun t => F t + c) = periodicMean d F + c := by
  simp only [periodicMean,Law.mean_add,Law.mean_const]

lemma price_at (D₀ : Setup) (Z : Potential d L) (U η : ℝ)
    (I J : Region d L) (A : Finset (HubbardRegion.Lattice d))
    (f g : Ensemble d L) (e : ℝ) :
    regionPrice D₀ Z U (m₀ d U) η I J A f g (e + wallTerm D₀ U η I J) =
      shellTerm Z U η f A I + denseTerm Z U g J + (e + wallTerm D₀ U η I J) +
        layerFee D₀ U I J := rfl

lemma price_average (hu : 0 < U)
    (hM : GluePrice.seaBulkDefect d L (polaronR d U) (adjusted d D₀ U (m₀ d U - η)) +
      2*(D₀.C/U) ≤ M)
    (hJ : δ * regionVol (d := d) U J ≤ c)
    (hd : periodicMean d (fun t => denseTerm Z U (moved g t) J) ≤
        δ * regionVol (d := d) U J + W * boundaryVolume (d := d) U J)
    (hf : shellTerm Z U η f A I ≤ μ) (E : V d L → ℝ) :
    periodicMean d (fun t =>
      regionPrice D₀ Z U (m₀ d U) η I J A f (moved g t) (E t + wallTerm D₀ U η I J)) ≤
      μ + c + periodicMean d E + spatialFee (polaronR d U) D₀.C₀ W M I J := by
  have h₁ := wallTerm_le rfl (HubbardSurface.polaronR_pos d hu) hM I J W
  simp only [price_at,periodicMean,Law.mean_add,Law.mean_const] at hd ⊢
  linarith only [hJ,h₁,hf,hd]

end OneDrop.Shell.Joining
#print axioms OneDrop.Shell.Joining.wallTerm_le
#print axioms OneDrop.Shell.Joining.product_mean
#print axioms OneDrop.Shell.Joining.price_average
