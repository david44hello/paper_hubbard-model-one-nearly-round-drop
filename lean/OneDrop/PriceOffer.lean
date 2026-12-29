-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.PriceAverage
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

variable {X Y : ι → Region d L} {E : ι → V d L → ℝ}
  {hL : 4 ∣ L}

def thinTarget (d : Dim) (ζ r : ℝ) := (RoundDrop.surfaceTerm d + 2*ζ)*r^(d.toNat-1)
def portion (d : Dim) (ζ r : ℝ) := ζ/2*r^(d.toNat-1)

set_option maxHeartbeats 1800000 in
theorem make_offer
    (hu : 0 < U) (hA : IsOmega (polaronR d U) (region a s) A)
    (hsize : 2*padding A + Cut.s₀ d < L)
    (ha : Applies D₀ U (potential d U hL))
    (hc : |FromZero.Patch.background d U - exchangeDensity d.toNat| ≤ D₀.C / U)
    (hclean : ClearRim A (JoinDraw.margin a U) f)
    (hno : ∀ x : V d L, f.avg (doubleOp x) = 0)
    (hM : GluePrice.seaBulkDefect d L (polaronR d U) (adjusted d D₀ U (m₀ d U - η)) +
      2*(D₀.C/U) ≤ M)
    (hf : ∀ i, shellTerm (potential d U hL) U η f A (X i) ≤ thinTarget d ζ r)
    (hJ : ∀ i, δ * regionVol (d := d) U (Y i) ≤ portion d ζ r)
    (hd : ∀ J : Region d L,
      periodicMean d (fun t => denseTerm (potential d U hL) U (moved g t) J) ≤
        δ * regionVol (d := d) U J + W * boundaryVolume (d := d) U J)
    (hq : ∀ i, periodicMean d (fun t => localDeviation (Y i) (r^d.toNat) (moved g t)) ≤
      ζ/2*r^d.toNat)
    (hw : π.mean (fun i => spatialFee (polaronR d U) D₀.C₀ W M (X i) (Y i)) ≤ portion d ζ r)
    (hE : π.mean (fun i => periodicMean d (E i)) ≤ ζ * r^(d.toNat-1))
    (hj : ∀ i, 0 < π.weight i → ∀ t : V d L, ∃ S : Region d L,
      JoinFit D₀ (X i) (Y i) S A (polaronR d U) (JoinDraw.margin a U) ∧
      Seam (potential d U hL) U (m₀ d U - η) (adjusted d D₀ U (m₀ d U - η))
        (polaronR d U) (X i) (Y i) S f (moved g t) (E i t + wallTerm D₀ U η (X i) (Y i))) :
    Offers a s U r ζ η := by
  let Z := potential d U hL
  let p := π.withUniform (V d L)
  let pack (i : ι) (t : V d L) (S : Region d L) : JoinDraw a U A L :=
    ⟨X i,Y i,S,f,moved g t,E i t + wallTerm D₀ U η (X i) (Y i)⟩
  have he (i : ι) (t : V d L) : ∃ S, 0 < π.weight i → (pack i t S).Valid D₀ Z η := by
    by_cases hi : 0 < π.weight i
    · obtain ⟨S,h₁,h₂⟩ := hj i hi t
      exact ⟨S,fun _ => ⟨h₁,hclean,fun _ _ => hno _,h₂⟩⟩
    exact ⟨∅, fun h => (hi h).elim⟩
  choose S hS using he
  let Q := fun z : ι × V d L => pack z.1 (multipleFour d z.2) (S z.1 (multipleFour d z.2))
  refine ⟨A,L,inferInstance,D₀,hL,ι × V d L,inferInstance,p,Q,
    hA,hsize,ha,hc,?_,?_,?_⟩
  · intro z hz
    have hp : 0 < π.weight z.1 := by
      change 0 < π.weight z.1 / Fintype.card (V d L) at hz
      exact (lt_of_not_ge (fun hn => hz.not_ge (div_nonpos_of_nonpos_of_nonneg hn (Nat.cast_nonneg _))))
    exact hS z.1 _ hp
  · let C := fun i t => regionPrice D₀ Z U (m₀ d U) η (X i) (Y i) A f (moved g t)
      (E i t + wallTerm D₀ U η (X i) (Y i))
    refine (product_mean π C).trans_le ?_
    have ht := π.mean_le (fun i _ => price_average hu hM (hJ i) (hd (Y i)) (hf i) (E i))
    rw [Law.mean_add,Law.mean_add,Law.mean_const] at ht
    exact ht.trans ((add_le_add (add_le_add le_rfl hE) hw).trans_eq
      (by unfold thinTarget portion target; ring))
  · refine (product_mean π
      (fun i t => localDeviation (Y i) (r^d.toNat) (moved g t))).trans_le ?_
    exact (π.mean_le fun i _ => hq i).trans_eq (Law.mean_const ..)

end OneDrop.Shell.Joining
#print axioms OneDrop.Shell.Joining.make_offer
