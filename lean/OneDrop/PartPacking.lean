-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.BulkBound
public import WeakExchange.Cut
public import OneDrop.FiniteTorus
public import OneDrop.RawCenter
import Mathlib

@[expose] public section
noncomputable section

namespace OneDrop.Cut
open Filter Topology HubbardCoexistence HubbardCoexistence.Phys HubbardFerro FixedU
open ExactHubbard (Ensemble)
open scoped Classical

variable {d : Dim} {L : ℕ} [NeZero L]

open OneDrop.Torus
variable {U μ C : ℝ}

variable {M r n : ℕ} [NeZero M] {A : SetOfSites d L} {D : ℝ}

open WeakExchange (boundary)

lemma boundary_union (B : Fin r → Finset (V d M))
    (h : ∀ i, (boundary d M (B i)).card ≤ (boundary d L A).card) :
    (boundary d M (Finset.univ.biUnion B)ᶜ).card ≤ r * (boundary d L A).card := by
  rw [WeakExchange.boundary_compl]
  have hsub : boundary d M (Finset.univ.biUnion B) ⊆
      Finset.univ.biUnion (fun i => boundary d M (B i)) := by
    intro e he
    obtain ⟨hxy,hadj⟩ := Finset.mem_filter.mp he
    obtain ⟨hx,hy⟩ := Finset.mem_product.mp hxy
    obtain ⟨i,hi,hm⟩ := Finset.mem_biUnion.mp hx
    have hc : e.2 ∈ (B i)ᶜ := Finset.mem_compl.mpr fun he =>
      Finset.mem_compl.mp hy (Finset.mem_biUnion.mpr ⟨i,hi,he⟩)
    exact Finset.mem_biUnion.mpr ⟨i,hi,Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hm,hc⟩,hadj⟩⟩
  refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)

set_option maxHeartbeats 900000 in
theorem packed_floor (hc : BulkBound d U C) (hl : upperSide M) (hs : 1 ≤ ell d U M)
    (B : Fin r → SetOfSites d M) (hdis : (Set.univ : Set (Fin r)).PairwiseDisjoint B)
    (hsize : ∀ i, (B i).card = A.card)
    (hpart : ∀ i U n, partH (torusGraph d.toNat M) U (B i) n =
      partH (torusGraph d.toNat L) U A n)
    (hn : n ≤ 2*A.card)
    {k : ℕ} (hk : k ≤ 2 * ((Finset.univ.biUnion B)ᶜ).card) :
    rawE d U 0 * (torusSites d M:ℝ) - C / ell d U M * torusSites d M ≤
    (r:ℝ) * rawMin d U (chemical d U) A n +
      rawMin d U (chemical d U) (Finset.univ.biUnion B)ᶜ k := by
  let G := torusGraph d.toNat M
  have hd : (↑(Finset.univ : Finset (Fin r)) : Set (Fin r)).PairwiseDisjoint B := by
    simpa only [Finset.coe_univ] using hdis
  have hn' (i) (_ : i ∈ (Finset.univ : Finset (Fin r))) : n ≤ 2 * (B i).card := by
    rwa [hsize]
  have hB : Finset.univ \ Finset.univ.biUnion B = (Finset.univ.biUnion B)ᶜ := by
    ext; simp
  have hfull : (Finset.univ : SetOfSites d M).card = torusSites d M := by simp [V,Site,torusSites]
  have hcard : (Finset.univ.biUnion B).card = r * A.card := by
    rw [Finset.card_biUnion hd]
    simp [hsize]
  have hrest : (((Finset.univ.biUnion B)ᶜ).card : ℝ) + (r:ℝ)*A.card = (torusSites d M:ℝ) := by
    have hh := Finset.card_compl_add_card (Finset.univ.biUnion B)
    rw [hcard] at hh
    rw [Finset.card_univ] at hfull
    exact_mod_cast hh.trans hfull
  have hpack := pack_hub_with_rest G U B (fun _ => n) Finset.univ hd hn'
    Finset.univ (fun _ _ => Finset.subset_univ _) (r := k) (by rwa [hB])
  simp only [G,hpart,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    smul_eq_mul,nsmul_eq_mul,hB] at hpack
  have hmax := hpack.1
  rw [show Fintype.card (V d M) = torusSites d M by simpa only [Finset.card_univ] using hfull] at hmax
  refine ((hc M hl hs).1 _ hmax).trans ?_
  unfold rawMin
  rw [hfull,Nat.cast_add,Nat.cast_mul]
  linarith only [hpack.2,congrArg (fun x => (chemical d U-U/2)*x) hrest]

end OneDrop.Cut
#print axioms OneDrop.Cut.packed_floor
