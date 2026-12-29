-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.PlaneExchange
import all FixedU.PlanarExchange
import all SquareTJ.ReductionStep1_2D
import Mathlib

@[expose] public section
noncomputable section

namespace SquareTJ.PlanarZ

open SquareTJ.ReductionStep1_2D (partCell_boundary_card_le part_cutZone_card_le step1ExConst2D)
open MeasureTheory WeakExchange WeakExchange.Outside CellSurface
open SquareTJ SquareTJ.Statements2D SquareTJ.NoReadLaw2D
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardDoping HubbardDoping.Body HubbardDoping.Spin
open scoped Classical

variable {L : ℕ} [NeZero L]

/-- Charge each oriented bond by its first site. A site in a cut cell has
at most four outgoing bonds. In a whole cell only the wall bonds cost extra. -/
private lemma singlets_covered {p l : ℕ} [NeZero p] (P : PartDraw .d2 L p l)
    (E C : Region .d2 L) (G : Finset (CellIndex .d2 p))
    (hcover : E = C ∪ G.biUnion (partCell P))
    (hdisj : (G : Set (CellIndex .d2 p)).PairwiseDisjoint (partCell P))
    (f : CWave .d2 L) :
    singlets .d2 E f ≤
      (2 * (C.card : ℝ) + (1 / 2 : ℝ) * ∑ J ∈ G, ((boundary .d2 L (partCell P J)).card : ℝ)) *
        nsq f + ∑ J ∈ G, singlets .d2 (partCell P J) f := by
  let cut := (C ×ˢ Finset.univ).filter fun e : Sites .d2 L × Sites .d2 L =>
    (torusGraph 2 L).Adj e.1 e.2
  let walls := G.biUnion fun J => boundary .d2 L (partCell P J)
  let inside := fun J => bonds .d2 L (partCell P J)
  have hsub : bonds .d2 L E ⊆ (cut ∪ walls) ∪ G.biUnion inside := by
    intro e he
    obtain ⟨hprod, ha⟩ := Finset.mem_filter.mp he
    have hx := (Finset.mem_product.mp hprod).1
    rw [hcover] at hx
    rcases Finset.mem_union.mp hx with hc | hg
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hc, Finset.mem_univ _⟩, ha⟩))
    obtain ⟨J, hJ, h₁⟩ := Finset.mem_biUnion.mp hg
    by_cases h₂ : e.2 ∈ partCell P J
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨J, hJ,
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h₁, h₂⟩, ha⟩⟩)
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨J, hJ,
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h₁, Finset.mem_compl.mpr h₂⟩, ha⟩⟩))
  have hcut : cut.card ≤ C.card * 4 := by
    dsimp only [cut]
    rw [Finset.card_filter, Finset.sum_product]
    calc ∑ x ∈ C, ∑ y : Sites .d2 L, (if (torusGraph 2 L).Adj x y then 1 else 0)
        ≤ ∑ _x ∈ C, 4 := Finset.sum_le_sum fun x _ => by
          have hdeg := torus_degLe 2 L (x : Site 2 L)
          rw [Finset.card_filter] at hdeg
          refine le_trans (le_of_eq (Finset.sum_congr rfl fun y _ => ?_)) hdeg
          split_ifs <;> rfl
      _ = C.card * 4 := by rw [Finset.sum_const, smul_eq_mul]
  have hcard : ((cut ∪ walls).card : ℝ) ≤
      (C.card : ℝ) * 4 + ∑ J ∈ G, ((boundary .d2 L (partCell P J)).card : ℝ) := by
    have hw : walls.card ≤ ∑ J ∈ G, (boundary .d2 L (partCell P J)).card :=
      Finset.card_biUnion_le
    exact_mod_cast (Finset.card_union_le cut walls).trans (Nat.add_le_add hcut hw)
  let t := fun e : Sites .d2 L × Sites .d2 L => qf (singletMat e.1 e.2) f
  have ht (e) : 0 ≤ t e := by
    dsimp only [t]
    rw [Crossover.qf_singletMat]
    exact Crossover.sngl_nonneg _ _ _
  have hbad : ∑ e ∈ cut ∪ walls, t e ≤
      ((C.card : ℝ) * 4 + ∑ J ∈ G, ((boundary .d2 L (partCell P J)).card : ℝ)) * nsq f := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hcard (nsq_nonneg f))
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun e _ => ?_
    dsimp only [t]
    rw [Crossover.qf_singletMat]
    exact Crossover.sngl_le_nsq _ _ _
  have hwhole : ∑ e ∈ G.biUnion inside, t e = 2 * ∑ J ∈ G, singlets .d2 (partCell P J) f := by
    have hd : (G : Set (CellIndex .d2 p)).PairwiseDisjoint inside := by
      intro i hi j hj hij
      refine Finset.disjoint_left.mpr fun e hei hej => Finset.disjoint_left.mp (hdisj hi hj hij)
        (Finset.mem_product.mp (Finset.mem_filter.mp hei).1).1
        (Finset.mem_product.mp (Finset.mem_filter.mp hej).1).1
    rw [Finset.sum_biUnion hd, Finset.mul_sum]
    refine Finset.sum_congr rfl fun J _ => ?_
    unfold singlets
    dsimp only [inside, t]
    ring
  have hsum := Finset.sum_le_sum_of_subset_of_nonneg hsub fun e _ _ => ht e
  have hu := Finset.sum_union_inter (s₁ := cut ∪ walls) (s₂ := G.biUnion inside) (f := t)
  have hi : 0 ≤ ∑ e ∈ (cut ∪ walls) ∩ G.biUnion inside, t e := Finset.sum_nonneg fun e _ => ht e
  change (∑ e ∈ bonds .d2 L E, t e) / 2 ≤ _
  linarith only [hsum, hu, hi, hbad, hwhole]

/-- The cell walls, cut sites and low-flip error fit in the original Step 1 budget. -/
private lemma exchange_error_le {l q τ s v b c : ℝ} (hl : 0 < l) (hq : 0 < q)
    (hτ : 0 ≤ τ) (hs : 0 ≤ s) (hv : v ≤ 9 * q ^ 2 * s) (hb : b ≤ 8 / l * v)
    (hc : c ≤ 1620 * l * q * s + 90 * 12 * l * q * s) :
    3 / 2 * b + 2 * c + 4 * τ * v ≤
      step1ExConst2D * ((τ + 1 / l + l / q) * q ^ 2 * s + 12 * l * q * s) := by
  have hb' := hb.trans (mul_le_mul_of_nonneg_left hv (by positivity))
  have ht := mul_le_mul_of_nonneg_left hv hτ
  rw [show 8 / l = 8 * (1 / l) by ring] at hb'
  rw [step1ExConst2D, add_mul (τ + 1 / l), show l / q * q ^ 2 = l * q by field_simp]
  linarith only [hb', ht, hc, show 0 ≤ τ * q ^ 2 * s by positivity,
    show 0 ≤ 1 / l * q ^ 2 * s by positivity, show 0 ≤ l * q * s by positivity]

set_option maxHeartbeats 1200000 in
/-- The complex single-cell estimate of `FixedU.PlanarExchange` summed over
one partition. With all labels unread the nonvoid zone is the entire torus,
so the cut and whole cells already account for every site in the exterior. -/
private lemma part_exchange_zero {q p l : ℕ} [NeZero p] {τ : ℝ}
    (hL : IsEvenTorusSize L) (D : Grid .d2 L q) (hp : CellParams L p l)
    (h2l : 2 * l ≤ q) (h4l : 4 * l + 1 < L) (hτ : 0 ≤ τ)
    (I S : Region .d2 L) (hS : S ⊆ corners .d2 L q)
    (hcov : Iᶜ ⊆ S.biUnion (enlarged .d2 L q))
    (hrim : ∀ x ∈ rim .d2 I ∪ rim .d2 Iᶜ, siteCorner q x ∈ S)
    (hplanes : ∀ z ∈ S, ∀ j, ((planes .d2 I (cube q z) j).card : ℝ) ≤ 12)
    (P : PartDraw .d2 L p l) (f : CWave .d2 L) :
    (∫ ω, partSpinLabelWeight P f ω *
        (exchangeDensity 2 * (((partNoReadRegion τ P Finset.univ ω) ∩ Iᶜ).card : ℝ))
      ∂allMeasure (Sites .d2 L) (CellIndex .d2 p)) ≤
      exchangeDensity 2 * (Iᶜ.card : ℝ) * nsq f - singlets .d2 Iᶜ f +
        step1ExConst2D * ((τ + 1 / (l : ℝ) + (l : ℝ) / (q : ℝ)) * (q : ℝ) ^ 2 * (S.card : ℝ) +
          12 * (l : ℝ) * (q : ℝ) * (S.card : ℝ)) * nsq f := by
  let E := Iᶜ
  let m := allMeasure (Sites .d2 L) (CellIndex .d2 p)
  let a_ex := exchangeDensity 2
  have hl0 : (0 : ℝ) < l := by exact_mod_cast hp.l_pos
  have hq0 : (0 : ℝ) < q := by exact_mod_cast D.positive
  have h2lL : 2 * l < L := by omega
  have ha_pos : 0 < a_ex := Sec1.exchangeDensity_pos .d2
  have hE : (E.card : ℝ) ≤ 9 * (q : ℝ) ^ 2 * (S.card : ℝ) := by
    have hnat : E.card ≤ S.card * (3 * q) ^ 2 :=
      ((Finset.card_le_card hcov).trans Finset.card_biUnion_le).trans
        ((Finset.sum_le_sum fun z hz => by
          simpa [Dim.toNat] using enlarged_card_le D.positive D.divides (hS hz)).trans
          (by rw [Finset.sum_const, smul_eq_mul]))
    have hr : (E.card : ℝ) ≤ (S.card : ℝ) * (3 * (q : ℝ)) ^ 2 := by exact_mod_cast hnat
    linarith only [hr]
  let cutZone := E.filter fun z => ¬(partCell P (partCellOf P z) ⊆ E)
  let goodCells : Finset (CellIndex .d2 p) := Finset.univ.filter fun J => partCell P J ⊆ E
  have hgood_disj : (goodCells : Set (CellIndex .d2 p)).PairwiseDisjoint (partCell P) := fun J₁ _ J₂ _ hne =>
    partCell_pairwiseDisjoint hp h2lL.le P (Finset.mem_univ J₁) (Finset.mem_univ J₂) hne
  have hpart : E = cutZone ∪ goodCells.biUnion (partCell P) := by
    ext z
    simp only [cutZone, goodCells, Finset.mem_union, Finset.mem_filter, Finset.mem_biUnion,
      Finset.mem_univ, true_and]
    constructor
    · intro hz
      by_cases hsub_c : partCell P (partCellOf P z) ⊆ E
      · exact Or.inr ⟨partCellOf P z, hsub_c, mem_partCell_partCellOf hp h2lL.le P z⟩
      · exact Or.inl ⟨hz, hsub_c⟩
    · rintro (⟨hz, _⟩ | ⟨J, hsub_c, hzJ⟩)
      · exact hz
      · exact hsub_c hzJ
  have hcut_disj : Disjoint cutZone (goodCells.biUnion (partCell P)) := by
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    obtain ⟨J, hJ, hzJ⟩ := Finset.mem_biUnion.mp hz2
    have heq : partCellOf P z = J := (partCellOf_eq_iff hp h2lL.le P z J).mpr hzJ
    exact (Finset.mem_filter.mp hz1).2 (heq ▸ (Finset.mem_filter.mp hJ).2)
  have hcut : (cutZone.card : ℝ) ≤
      1620 * (l : ℝ) * q * S.card + 90 * 12 * (l : ℝ) * q * S.card := by
    have h := part_cutZone_card_le D hp h2l (Nat.le_of_dvd (NeZero.pos L) D.divides)
      h4l (by norm_num : (0 : ℝ) ≤ 12) (u := fun _ => Kind.unread) I S S
      (fun _ hz => Finset.mem_filter.mpr ⟨hS hz, (by decide : Kind.unread ≠ Kind.void)⟩)
      (Finset.inter_subset_left.trans hcov) hS hrim hplanes P
    rw [nonVoidZone_unread D.positive, Finset.inter_univ] at h
    exact h
  have hvol : (E.card : ℝ) = (cutZone.card : ℝ) + ∑ J ∈ goodCells, ((partCell P J).card : ℝ) := by
    rw [hpart, Finset.card_union_of_disjoint hcut_disj, Finset.card_biUnion hgood_disj]
    push_cast
    rfl
  have hsum_good_le : ∑ J ∈ goodCells, ((partCell P J).card : ℝ) ≤ (E.card : ℝ) := by
    rw [hvol]
    exact le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hgood_bd_sum : ∑ J ∈ goodCells, ((boundary .d2 L (partCell P J)).card : ℝ) ≤
      (8 / (l : ℝ)) * (E.card : ℝ) := by
    calc ∑ J ∈ goodCells, ((boundary .d2 L (partCell P J)).card : ℝ)
        ≤ ∑ J ∈ goodCells, (8 / (l : ℝ)) * ((partCell P J).card : ℝ) := by
          refine Finset.sum_le_sum fun J _ => ?_
          have hb : ((boundary .d2 L (partCell P J)).card : ℝ) ≤ 8 * (l : ℝ) := by
            exact_mod_cast partCell_boundary_card_le hp h2lL P J
          have hc : (l : ℝ) ^ 2 ≤ ((partCell P J).card : ℝ) := by
            exact_mod_cast partCell_card_ge hp h2lL.le P J
          have h1 : 8 * (l : ℝ) ≤ (8 / (l : ℝ)) * ((partCell P J).card : ℝ) := by
            rw [div_mul_eq_mul_div, le_div_iff₀ hl0]; nlinarith only [hc]
          exact hb.trans h1
      _ = (8 / (l : ℝ)) * ∑ J ∈ goodCells, ((partCell P J).card : ℝ) := (Finset.mul_sum ..).symm
      _ ≤ (8 / (l : ℝ)) * (E.card : ℝ) := mul_le_mul_of_nonneg_left hsum_good_le (by positivity)
  -- Pointwise bound on `|Ω_ω ∩ E|`
  have hreg_card_le : ∀ ω : CellIndex .d2 p → Label (Sites .d2 L),
      ((partNoReadRegion τ P Finset.univ ω ∩ E).card : ℝ) ≤
        (cutZone.card : ℝ) +
          ∑ J ∈ goodCells,
            if (((ω J).2 ∩ partCell P J).card : ℝ) ≤ τ * ((partCell P J).card : ℝ) then
              ((partCell P J).card : ℝ) else 0 := by
    intro ω
    have hsub_reg : partNoReadRegion τ P Finset.univ ω ∩ E ⊆
        cutZone ∪ (goodCells.filter fun J =>
          (((ω J).2 ∩ partCell P J).card : ℝ) ≤ τ * ((partCell P J).card : ℝ)).biUnion (partCell P) := by
      intro x hx
      obtain ⟨hx_om, hx_E⟩ := Finset.mem_inter.mp hx
      have hlow := ((mem_partNoReadRegion_iff hp h2lL.le).mp hx_om).2
      by_cases hg : partCell P (partCellOf P x) ⊆ E
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨partCellOf P x,
          Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg⟩, hlow⟩,
          mem_partCell_partCellOf hp h2lL.le P x⟩)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx_E, hg⟩)
    have hnat : (partNoReadRegion τ P Finset.univ ω ∩ E).card ≤
        cutZone.card + ∑ J ∈ goodCells.filter (fun J =>
          (((ω J).2 ∩ partCell P J).card : ℝ) ≤ τ * ((partCell P J).card : ℝ)),
          (partCell P J).card := by
      refine ((Finset.card_le_card hsub_reg).trans (Finset.card_union_le _ _)).trans
        (Nat.add_le_add_left ?_ _)
      rw [Finset.card_biUnion (hgood_disj.subset (Finset.filter_subset _ _))]
    have hr : ((partNoReadRegion τ P Finset.univ ω ∩ E).card : ℝ) ≤
        (cutZone.card : ℝ) + ∑ J ∈ goodCells.filter (fun J =>
          (((ω J).2 ∩ partCell P J).card : ℝ) ≤ τ * ((partCell P J).card : ℝ)),
          ((partCell P J).card : ℝ) := by exact_mod_cast hnat
    rwa [Finset.sum_filter] at hr
  -- Integrate `W_ω * a_ex * |Ω_ω ∩ E|`
  have hint_lhs : Integrable (fun ω => partSpinLabelWeight P f ω *
      (a_ex * ((partNoReadRegion τ P Finset.univ ω ∩ E).card : ℝ))) m := by
    refine integrable_part_by_region τ P Finset.univ
      (fun Ω₀ ω => partSpinLabelWeight P f ω * (a_ex * (((Ω₀ ∩ E).card : ℝ)))) fun Ω₀ => ?_
    exact (integral_partSpinLabelWeight P f).1.mul_const _
  have hint_good : ∀ J ∈ goodCells, Integrable (fun ω =>
      a_ex * ((partCell P J).card : ℝ) *
        (if (((ω J).2 ∩ partCell P J).card : ℝ) ≤ τ * ((partCell P J).card : ℝ) then
          partSpinLabelWeight P f ω else 0)) m := fun J _ =>
    (partCell_exchange_lower hL hp h2lL P J hτ f).1.const_mul _
  have hint_rhs : Integrable (fun ω =>
      a_ex * (cutZone.card : ℝ) * partSpinLabelWeight P f ω +
      ∑ J ∈ goodCells, a_ex * ((partCell P J).card : ℝ) *
        (if (((ω J).2 ∩ partCell P J).card : ℝ) ≤ τ * ((partCell P J).card : ℝ) then
          partSpinLabelWeight P f ω else 0)) m :=
    ((integral_partSpinLabelWeight P f).1.const_mul _).add (integrable_finsetSum goodCells hint_good)
  have hint_mono :
      (∫ ω, partSpinLabelWeight P f ω * (a_ex * ((partNoReadRegion τ P Finset.univ ω ∩ E).card : ℝ)) ∂m) ≤
      a_ex * (cutZone.card : ℝ) * nsq f +
      ∑ J ∈ goodCells, a_ex * ((partCell P J).card : ℝ) *
        (∫ ω, (if (((ω J).2 ∩ partCell P J).card : ℝ) ≤ τ * ((partCell P J).card : ℝ) then
          partSpinLabelWeight P f ω else 0) ∂m) := by
    refine (integral_mono hint_lhs hint_rhs fun ω => ?_).trans (le_of_eq ?_)
    · have h1 := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hreg_card_le ω) ha_pos.le)
        (partSpinLabelWeight_nonneg P f ω)
      refine h1.trans (le_of_eq ?_)
      rw [mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]
      congr 1
      · ring
      · refine Finset.sum_congr rfl fun J _ => ?_
        split_ifs <;> ring
    · rw [integral_add ((integral_partSpinLabelWeight P f).1.const_mul _)
        (integrable_finsetSum goodCells hint_good),
        integral_const_mul, (integral_partSpinLabelWeight P f).2,
        integral_finsetSum goodCells hint_good]
      congr 1
      refine Finset.sum_congr rfl fun J _ => integral_const_mul ..
  -- Apply `partCell_exchange_lower` to every `J ∈ goodCells`
  have hgood_sum_ex :
      ∑ J ∈ goodCells, a_ex * ((partCell P J).card : ℝ) *
        (∫ ω, (if (((ω J).2 ∩ partCell P J).card : ℝ) ≤ τ * ((partCell P J).card : ℝ) then
          partSpinLabelWeight P f ω else 0) ∂m) ≤
      a_ex * (∑ J ∈ goodCells, ((partCell P J).card : ℝ)) * nsq f -
        (∑ J ∈ goodCells, singlets .d2 (partCell P J) f) +
        (4 * τ * (E.card : ℝ) + ∑ J ∈ goodCells, ((boundary .d2 L (partCell P J)).card : ℝ)) * nsq f := by
    have hsum := Finset.sum_le_sum fun J (hJ : J ∈ goodCells) =>
      (partCell_exchange_lower hL hp h2lL P J hτ f).2
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul] at hsum
    have hτ_le : 4 * τ * (∑ J ∈ goodCells, ((partCell P J).card : ℝ)) ≤ 4 * τ * (E.card : ℝ) :=
      mul_le_mul_of_nonneg_left hsum_good_le (by positivity)
    have hmul := mul_le_mul_of_nonneg_right hτ_le (nsq_nonneg f)
    linarith only [hsum, hmul]
  have hs := singlets_covered P E cutZone goodCells hpart hgood_disj f
  have herr := mul_le_mul_of_nonneg_right
    (exchange_error_le hl0 hq0 hτ (Nat.cast_nonneg S.card) hE hgood_bd_sum hcut) (nsq_nonneg f)
  have hvol' := congrArg (fun x : ℝ => a_ex * x * nsq f) hvol
  linarith only [hint_mono, hgood_sum_ex, hs, herr, hvol']

end SquareTJ.PlanarZ

namespace ExactHubbard.Coherent.PlanarCost

open MeasureTheory WeakExchange WeakExchange.Outside CellSurface
open SquareTJ SquareTJ.Statements2D SquareTJ.NoReadLaw2D SquareTJ.PlanarZ
open SquareTJ.ReductionStep1_2D (step1ExConst2D step1ExConst2D_pos)
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardDoping.Body HubbardDoping.Spin
open scoped Classical

section Masked
variable {L : ℕ} [NeZero L] {p l q : ℕ} [NeZero p] {τ : ℝ}

/-- Step 1 on the masked exterior, averaged over partition draws. -/
theorem masked_exchange_zero (hL : IsEvenTorusSize L) (D : WeakExchange.Grid .d2 L q)
    (hp : CellParams L p l) (h2l : 2*l ≤ q) (h4l : 4*l+1 < L) (hτ : 0 ≤ τ)
    (B I S : Region .d2 L) (hS : S ⊆ corners .d2 L q)
    (hcov : (I ∪ B)ᶜ ⊆ S.biUnion (enlarged .d2 L q))
    (hrim : ∀ x ∈ rim .d2 (I ∪ B) ∪ rim .d2 (I ∪ B)ᶜ, siteCorner q x ∈ S)
    (hplanes : ∀ z ∈ S, ∀ j, ((planes .d2 (I ∪ B) (cube q z) j).card:ℝ) ≤ 12)
    (f : CWave .d2 L) :
    partSingleMean2DC p l f (fun P ω =>
      exchangeDensity 2 * (((mask τ P Bᶜ ω) ∩ Iᶜ).card : ℝ)) -
      step1ExConst2D * ((τ + 1/(l:ℝ) + (l:ℝ)/(q:ℝ)) * (q:ℝ)^2 * (S.card:ℝ) +
        12 * (l:ℝ) * (q:ℝ) * (S.card:ℝ)) * nsq f ≤
      exchangeDensity 2 * ((Iᶜ ∩ Bᶜ).card:ℝ) * nsq f - singlets .d2 (Iᶜ ∩ Bᶜ) f := by
  have hi : (I ∪ B)ᶜ = Iᶜ ∩ Bᶜ := by ext; simp
  have he (A : Region .d2 L) : A ∩ Bᶜ ∩ Iᶜ = A ∩ (I ∪ B)ᶜ := by
    rw [hi, Finset.inter_assoc, Finset.inter_comm Bᶜ Iᶜ]
  simp only [mask, he, ← hi]
  rw [sub_le_iff_le_add]
  unfold partSingleMean2DC
  refine le_trans ?_ ((uniformLaw (PartDraw .d2 L p l)).mean_const _).le
  exact Law.mean_le _ fun P _ => part_exchange_zero hL D hp h2l h4l hτ
    (I ∪ B) S hS hcov hrim hplanes P f

end Masked

variable {L q : ℕ} [NeZero L]

private lemma one_exchange_zero {p l : ℕ} [NeZero p] {R τ δ N : ℝ} (hR : 0 < R)
    (hL : IsEvenTorusSize L) (D : WeakExchange.Grid .d2 L q) (hp : CellParams L p l)
    (hl : 2*l ≤ q) (hL' : 4*l+1 < L) (hτ : 0 ≤ τ) (hd : 0 ≤ δ) (ht : Thin l q R τ δ)
    (B I S : Region .d2 L) (hS : S ⊆ corners .d2 L q)
    (hcov : (I ∪ B)ᶜ ⊆ S.biUnion (enlarged .d2 L q))
    (hrim : ∀ x ∈ rim .d2 (I ∪ B) ∪ rim .d2 (I ∪ B)ᶜ, siteCorner q x ∈ S)
    (hplanes : ∀ z ∈ S, ∀ j, ((planes .d2 (I ∪ B) (cube q z) j).card:ℝ) ≤ 12)
    (f : CWave .d2 L) (hN : (S.card:ℝ)*nsq f ≤ N) :
    partSingleMean2DC p l f (fun P ω =>
      exchangeDensity 2 * (((mask τ P Bᶜ ω) ∩ Iᶜ).card : ℝ)/R^2) -
      step1ExConst2D * (2*δ) * ((q:ℝ)/R)^2 * N - step1ExConst2D * δ * ((q:ℝ)/R)^2 * N ≤
    exchangeDensity 2 * ((Iᶜ ∩ Bᶜ).card:ℝ)/R^2 * nsq f - singlets .d2 (Iᶜ ∩ Bᶜ) f/R^2 := by
  have he := masked_exchange_zero hL D hp hl hL' hτ B I S hS hcov hrim hplanes f
  let s := (q:ℝ)/R
  let V := partSingleMean2DC p l f (fun P ω =>
    exchangeDensity 2 * (((mask τ P Bᶜ ω) ∩ Iᶜ).card : ℝ))
  let Y := exchangeDensity 2*((Iᶜ ∩ Bᶜ).card:ℝ)*nsq f -
    singlets .d2 (Iᶜ ∩ Bᶜ) f
  have ha := exchange_scale (V := V) (Y := Y) (s := s) hR step1ExConst2D_pos.le
    (mul_nonneg (Nat.cast_nonneg _) (nsq_nonneg f)) hN hd ht.1 ht.2 (by
      unfold V Y s
      rw [div_mul_cancel₀ _ hR.ne',show 12*((l:ℝ)/R)*((q:ℝ)/R)*R^2 = 12*l*q by field_simp]
      linarith only [he])
  simp_rw [show ∀ x:ℝ, x/R^2 = (R^2)⁻¹*x from fun _ => div_eq_inv_mul ..]
  rw [partSingleMean2D_scale]
  unfold V Y s at ha
  rw [div_eq_inv_mul _ (R^2)] at ha
  linarith only [ha]

set_option maxHeartbeats 1800000 in
/-- The two cell sizes have the same scaled error budget. Average their
equal mixture over the given law on regions. -/
theorem averaged_exchange_zero {p p₁ l l₁ : ℕ} [NeZero p] [NeZero p₁] {R τ δ N : ℝ}
    (hR : 0 < R) (hL : IsEvenTorusSize L) (D : WeakExchange.Grid .d2 L q)
    (hp : CellParams L p l) (hp₁ : CellParams L p₁ l₁)
    (hl : 2*l ≤ q) (hl₁ : 2*l₁ ≤ q) (hL' : 4*l+1 < L) (hL₁ : 4*l₁+1 < L)
    (hτ : 0 ≤ τ) (hd : 0 ≤ δ) (ht : Thin l q R τ δ) (ht₁ : Thin l₁ q R τ δ)
    (B S : Region .d2 L) (π : WeakExchange.Law (Region .d2 L)) (hS : S ⊆ corners .d2 L q)
    (hcov : ∀ I, 0 < π.weight I → (I ∪ B)ᶜ ⊆ S.biUnion (enlarged .d2 L q))
    (hgeom : ∀ I, 0 < π.weight I →
      (∀ x ∈ rim .d2 (I ∪ B) ∪ rim .d2 (I ∪ B)ᶜ, siteCorner q x ∈ S) ∧
      (∀ z ∈ S, ∀ j, ((planes .d2 (I ∪ B) (cube q z) j).card:ℝ) ≤ 12))
    (f : CWave .d2 L) (hN : (S.card:ℝ)*nsq f ≤ N) :
    π.mean (twoVolume p p₁ l l₁ R τ Bᶜ f) - step1ExConst2D * (2*δ) * ((q:ℝ)/R)^2 * N -
      step1ExConst2D * δ * ((q:ℝ)/R)^2 * N ≤
    π.mean (fun I => exchangeDensity 2 * ((Iᶜ ∩ Bᶜ).card:ℝ)/R^2 * nsq f -
      singlets .d2 (Iᶜ ∩ Bᶜ) f/R^2) := by
  have h (I) (hi : 0 < π.weight I) :
      twoVolume p p₁ l l₁ R τ Bᶜ f I - step1ExConst2D * (2*δ) * ((q:ℝ)/R)^2 * N -
        step1ExConst2D * δ * ((q:ℝ)/R)^2 * N ≤
      exchangeDensity 2 * ((Iᶜ ∩ Bᶜ).card:ℝ)/R^2 * nsq f - singlets .d2 (Iᶜ ∩ Bᶜ) f/R^2 := by
    obtain ⟨hrim,hpl⟩ := hgeom I hi
    have ha := one_exchange_zero hR hL D hp hl hL' hτ hd ht B I S hS (hcov I hi) hrim hpl f hN
    have hb := one_exchange_zero hR hL D hp₁ hl₁ hL₁ hτ hd ht₁ B I S hS (hcov I hi) hrim hpl f hN
    simp only [twoVolume,noReadLabelMean2DC,selected]
    linarith only [ha,hb]
  have hm := π.mean_le h
  unfold Law.mean at hm ⊢
  simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,π.total,one_mul] at hm ⊢
  exact hm

#print axioms masked_exchange_zero
#print axioms averaged_exchange_zero

end ExactHubbard.Coherent.PlanarCost
