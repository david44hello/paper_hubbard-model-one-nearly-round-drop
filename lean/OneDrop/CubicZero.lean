-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.MaskExchange
import all FixedU.FlexExchangeFixed
import all WeakExchange.Outside
import Mathlib

@[expose] public section
noncomputable section
namespace WeakExchange.Flex
open WeakExchange.Outside
open Filter Topology MeasureTheory HubbardCoexistence HubbardCoexistence.Phys
open HubbardCoexistence.Phys.Measurement HubbardCoexistence.Phys.PhaseMeasure
open HubbardCoexistence.Phys.Plaquette
open HubbardFerro HubbardSurface HubbardDoping HubbardDoping.Spin HubbardDoping.Body
open scoped BigOperators InnerProductSpace Matrix ComplexConjugate ComplexOrder

/-- At a fixed translation, decompose only the bonds of the active set
`X ∩ Z`. Whole cells pay for their walls and cut sites pay individually.
The reading is still the complete smooth reading with mask `Z`. -/
private lemma mask_exchange_fixed_zero [Mesh] {d : Dim} {L l : ℕ} [NeZero L] {τ₀ : ℝ}
    (hl : 1 ≤ l) (h4lL : 4 * l + 1 < L) (hτ₀ : 0 < τ₀)
    (X Z : Region d L) (f : CWave d L) (v : Sites d L) :
    (∑ s : Outcome d L l τ₀ v,
      ∫ ω, spinLabelWeight d L l v (readWave d L l τ₀ v Z s f) ω *
        (exchangeDensity d.toNat * (((lowExchangeRegion d L l τ₀ v Z s) ∩ X).card : ℝ))
        ∂allMeasure (Sites d L) (Sites d L)) ≤
    (exchangeDensity d.toNat * ((X ∩ Z).card : ℝ) * nsq f - singlets d (X ∩ Z) f) +
      nsq f * ((3 / 2) * ((wallBondsFrom d L l v (X ∩ Z)).card : ℝ) +
        d.toReal * (((X ∩ Z).filter fun z =>
          ¬(fullCell l v (cellIdx l v z) ⊆ X ∩ Z)).card : ℝ) +
        d.toReal * τ₀ * ((X ∩ Z).card : ℝ)) := by
  have hd_pos := Sec1.dim_toReal_pos d
  have ha_pos := Sec1.exchangeDensity_pos d
  set a_ex := exchangeDensity d.toNat
  set E := X ∩ Z
  let cutZone := E.filter fun z => ¬(fullCell l v (cellIdx l v z) ⊆ E)
  let goodCells := Finset.univ.filter fun i : Sites d L =>
    (fullCell l v i).Nonempty ∧ fullCell l v i ⊆ E
  have hgood_disj : (goodCells : Set (Sites d L)).PairwiseDisjoint (fullCell l v) := by
    intro i₁ _ i₂ _ hne
    change Disjoint (fullCell l v i₁) (fullCell l v i₂)
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    exact hne ((Finset.mem_filter.mp hx₁).2.symm.trans (Finset.mem_filter.mp hx₂).2)
  -- Exact cardinality partition of `E`
  have hE_part : E = cutZone ∪ goodCells.biUnion (fullCell l v) := by
    ext z
    simp only [cutZone, goodCells, Finset.mem_union, Finset.mem_filter,
      Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · intro hz
      by_cases hsub_c : fullCell l v (cellIdx l v z) ⊆ E
      · exact Or.inr ⟨cellIdx l v z,
          ⟨⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ z, rfl⟩⟩, hsub_c⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ z, rfl⟩⟩
      · exact Or.inl ⟨hz, hsub_c⟩
    · rintro (⟨hz, _⟩ | ⟨i, ⟨_, hsub_c⟩, hzi⟩)
      · exact hz
      · exact hsub_c hzi
  have hcut_disj : Disjoint cutZone (goodCells.biUnion (fullCell l v)) := by
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    obtain ⟨i, hi, hzi⟩ := Finset.mem_biUnion.mp hz2
    have heq : cellIdx l v z = i := (Finset.mem_filter.mp hzi).2
    exact (Finset.mem_filter.mp hz1).2 (heq ▸ (Finset.mem_filter.mp hi).2.2)
  have hE_card_eq : (E.card : ℝ) =
      (cutZone.card : ℝ) + ∑ i ∈ goodCells, ((fullCell l v i).card : ℝ) := by
    have h : E.card = cutZone.card + ∑ i ∈ goodCells, (fullCell l v i).card := by
      rw [hE_part, Finset.card_union_of_disjoint hcut_disj, Finset.card_biUnion hgood_disj]
    exact_mod_cast h
  have hsum_good_le : ∑ i ∈ goodCells, ((fullCell l v i).card : ℝ) ≤ (E.card : ℝ) := by
    rw [hE_card_eq]
    exact le_add_of_nonneg_left (Nat.cast_nonneg _)
  -- Good-cell boundaries are pairwise disjoint subsets of `wallBondsFrom d L l v E`
  have hgood_bd_sum :
      ∑ i ∈ goodCells, ((boundary d L (fullCell l v i)).card : ℝ) ≤
        ((wallBondsFrom d L l v E).card : ℝ) := by
    have hbd_disj :
        (goodCells : Set (Sites d L)).PairwiseDisjoint
          (fun i => boundary d L (fullCell l v i)) := by
      intro i₁ _ i₂ _ hne
      change Disjoint (boundary d L (fullCell l v i₁)) (boundary d L (fullCell l v i₂))
      rw [Finset.disjoint_left]
      intro e he₁ he₂
      have hx₁ := (Finset.mem_product.mp (Finset.mem_filter.mp he₁).1).1
      have hx₂ := (Finset.mem_product.mp (Finset.mem_filter.mp he₂).1).1
      exact hne ((Finset.mem_filter.mp hx₁).2.symm.trans (Finset.mem_filter.mp hx₂).2)
    have hbd_sub :
        goodCells.biUnion (fun i => boundary d L (fullCell l v i)) ⊆
          wallBondsFrom d L l v E := by
      intro e he
      obtain ⟨i, hi, hei⟩ := Finset.mem_biUnion.mp he
      obtain ⟨hprod, hadj⟩ := Finset.mem_filter.mp hei
      obtain ⟨hx, hy⟩ := Finset.mem_product.mp hprod
      have hx_E : e.1 ∈ E := (Finset.mem_filter.mp hi).2.2 hx
      have hxi : cellIdx l v e.1 = i := (Finset.mem_filter.mp hx).2
      have hyi : cellIdx l v e.2 ≠ i := fun h =>
        (Finset.mem_compl.mp hy) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨hx_E, Finset.mem_univ _⟩, hadj, by rw [hxi]; exact hyi.symm⟩
    have hnat : ∑ i ∈ goodCells, (boundary d L (fullCell l v i)).card ≤
        (wallBondsFrom d L l v E).card := by
      rw [← Finset.card_biUnion hbd_disj]
      exact Finset.card_le_card hbd_sub
    exact_mod_cast hnat
  -- The mask is already included in E. Taking the auxiliary zone and cover
  -- to be univ leaves neither outside bonds nor a boundary of the cover.
  have hsing_decomp :
      singlets d E f ≤
        ((1 / 2) * ((wallBondsFrom d L l v E).card : ℝ) +
          d.toReal * (cutZone.card : ℝ)) * nsq f +
        ∑ i ∈ goodCells, singlets d (fullCell l v i) f := by
    have h := exchange_bond_decomposition l E Finset.univ Finset.univ
      (Finset.subset_univ _) (Finset.Subset.refl _) v f
    have hs : singlets d (E \ Finset.univ) f = 0 := by
      have hempty : E \ Finset.univ = ∅ := by ext x; simp
      rw [hempty]
      simp [singlets, bonds]
    have hb : boundary d L Finset.univ = ∅ := by simp [boundary]
    simpa only [Finset.inter_univ, hs, hb, Finset.card_empty, Nat.cast_zero,
      mul_zero, zero_add] using h
  -- Apply the smooth reading estimate on every whole cell.
  have hcell_each : ∀ i ∈ goodCells,
      ∑ s : Outcome d L l τ₀ v,
        ((if fullCell l v i ∈ Reading.lowExchangeCells (parts d L l v) s
            then a_ex * ((fullCell l v i).card : ℝ) else 0) *
          nsq (readWave d L l τ₀ v Z s f)) -
      (d.toReal * τ₀ * ((fullCell l v i).card : ℝ) +
        ((boundary d L (fullCell l v i)).card : ℝ)) * nsq f ≤
      a_ex * ((fullCell l v i).card : ℝ) * nsq f - singlets d (fullCell l v i) f := by
    intro i hi
    exact exchange_fullCell_le hτ₀ hl h4lL v Z (Finset.mem_filter.mp hi).2.1 f
  -- Bound `(lowExchangeRegion ∩ X).card` by `cutZone.card + ∑_{i ∈ goodCells, low} |D_i|`
  have hΩE_le : ∀ s : Outcome d L l τ₀ v,
      (((lowExchangeRegion d L l τ₀ v Z s) ∩ X).card : ℝ) ≤
        (cutZone.card : ℝ) +
          ∑ i ∈ goodCells,
            if fullCell l v i ∈ Reading.lowExchangeCells (parts d L l v) s
                then ((fullCell l v i).card : ℝ) else 0 := by
    intro s
    let lowGood := goodCells.filter fun i =>
      fullCell l v i ∈ Reading.lowExchangeCells (parts d L l v) s
    have hsub_Ω : (lowExchangeRegion d L l τ₀ v Z s) ∩ X ⊆
        cutZone ∪ lowGood.biUnion (fullCell l v) := by
      intro z hz
      obtain ⟨hz_Ω, hz_X⟩ := Finset.mem_inter.mp hz
      have hz_E : z ∈ E :=
        Finset.mem_inter.mpr ⟨hz_X, (Finset.mem_inter.mp hz_Ω).2⟩
      have hlow := low_cell_of_mem hz_Ω
      by_cases hsub_c : fullCell l v (cellIdx l v z) ⊆ E
      · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨cellIdx l v z, ?_,
          Finset.mem_filter.mpr ⟨Finset.mem_univ z, rfl⟩⟩)
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ z, rfl⟩⟩, hsub_c⟩, hlow⟩
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hz_E, hsub_c⟩)
    have hnat : ((lowExchangeRegion d L l τ₀ v Z s) ∩ X).card ≤
        cutZone.card + ∑ i ∈ lowGood, (fullCell l v i).card := by
      refine ((Finset.card_le_card hsub_Ω).trans (Finset.card_union_le _ _)).trans ?_
      refine Nat.add_le_add_left ?_ _
      rw [Finset.card_biUnion (hgood_disj.subset (Finset.filter_subset _ _))]
    have hr : (((lowExchangeRegion d L l τ₀ v Z s) ∩ X).card : ℝ) ≤
        (cutZone.card : ℝ) + ∑ i ∈ lowGood, ((fullCell l v i).card : ℝ) := by
      exact_mod_cast hnat
    refine hr.trans (le_of_eq ?_)
    congr 1
    dsimp only [lowGood]
    rw [Finset.sum_filter]
  -- Integrating the spin labels leaves the squared norm of each branch.
  have hint_lhs : ∀ s : Outcome d L l τ₀ v,
      (∫ ω, spinLabelWeight d L l v (readWave d L l τ₀ v Z s f) ω *
        (a_ex * (((lowExchangeRegion d L l τ₀ v Z s) ∩ X).card : ℝ))
        ∂allMeasure (Sites d L) (Sites d L)) =
      a_ex * (((lowExchangeRegion d L l τ₀ v Z s) ∩ X).card : ℝ) *
        nsq (readWave d L l τ₀ v Z s f) := by
    intro s
    rw [integral_mul_const, (integral_spinLabelWeight v _).2, mul_comm]
  simp_rw [hint_lhs]
  have hlhs_le :
      ∑ s : Outcome d L l τ₀ v,
        a_ex * (((lowExchangeRegion d L l τ₀ v Z s) ∩ X).card : ℝ) *
          nsq (readWave d L l τ₀ v Z s f) ≤
      a_ex * (cutZone.card : ℝ) * nsq f +
        ∑ i ∈ goodCells, ∑ s : Outcome d L l τ₀ v,
          (if fullCell l v i ∈ Reading.lowExchangeCells (parts d L l v) s
              then a_ex * ((fullCell l v i).card : ℝ) else 0) *
            nsq (readWave d L l τ₀ v Z s f) := by
    calc
      ∑ s : Outcome d L l τ₀ v,
          a_ex * (((lowExchangeRegion d L l τ₀ v Z s) ∩ X).card : ℝ) *
            nsq (readWave d L l τ₀ v Z s f)
        ≤ ∑ s : Outcome d L l τ₀ v,
            a_ex * ((cutZone.card : ℝ) +
              ∑ i ∈ goodCells,
                if fullCell l v i ∈ Reading.lowExchangeCells (parts d L l v) s
                    then ((fullCell l v i).card : ℝ) else 0) *
              nsq (readWave d L l τ₀ v Z s f) :=
          Finset.sum_le_sum fun s _ =>
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (hΩE_le s) ha_pos.le) (nsq_nonneg _)
      _ = a_ex * (cutZone.card : ℝ) *
            (∑ s : Outcome d L l τ₀ v, nsq (readWave d L l τ₀ v Z s f)) +
          ∑ s : Outcome d L l τ₀ v, ∑ i ∈ goodCells,
            (if fullCell l v i ∈ Reading.lowExchangeCells (parts d L l v) s
                then a_ex * ((fullCell l v i).card : ℝ) else 0) *
              nsq (readWave d L l τ₀ v Z s f) := by
          simp_rw [mul_add, add_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
            Finset.mul_sum, Finset.sum_mul]
          congr 1
          exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun i _ => by
            split_ifs <;> ring
      _ = _ := by rw [sum_readWave_nsq hτ₀ v Z f, Finset.sum_comm]
  have hsum_cells := Finset.sum_le_sum hcell_each
  simp_rw [Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum] at hsum_cells
  have htau_le : d.toReal * τ₀ *
      (∑ i ∈ goodCells, ((fullCell l v i).card : ℝ)) ≤
      d.toReal * τ₀ * (E.card : ℝ) :=
    mul_le_mul_of_nonneg_left hsum_good_le (by positivity)
  have herr_good_le :
      (d.toReal * τ₀ *
          (∑ i ∈ goodCells, ((fullCell l v i).card : ℝ)) +
        ∑ i ∈ goodCells, ((boundary d L (fullCell l v i)).card : ℝ)) * nsq f ≤
      (d.toReal * τ₀ * (E.card : ℝ) +
        ((wallBondsFrom d L l v E).card : ℝ)) * nsq f :=
    mul_le_mul_of_nonneg_right (add_le_add htau_le hgood_bd_sum) (nsq_nonneg f)
  have hvol_expand : a_ex * (E.card : ℝ) * nsq f =
      a_ex * (cutZone.card : ℝ) * nsq f +
        (a_ex * ∑ i ∈ goodCells, ((fullCell l v i).card : ℝ)) * nsq f := by
    rw [hE_card_eq]; ring
  linarith only [hlhs_le, hsum_cells, herr_good_le, hvol_expand, hsing_decomp]

/-- The masked exchange bound without a torus cut. The active exterior lies
in the non-void zone, so its cut cells obey the non-void and surface estimates. -/
theorem mask_exchange_zero (d : Dim) :
    ∃ C₁ : ℝ, 0 < C₁ ∧
      ∀ [Mesh] (L q l N_read : ℕ) [NeZero L] [NeZero N_read] (_D : Grid d L q)
        {τ₀ A : ℝ} {u : Sites d L → Kind},
        2 ≤ N_read → 1 ≤ l → 2 * l ≤ q → q ≤ L → 4 * l + 1 < L →
        0 < τ₀ → 0 ≤ A →
        ∀ (I B : Region d L) (S₁ S_surf : Finset (Sites d L)),
        Bᶜ ⊆ nonVoidZone d L q u →
        S₁ ⊆ nonVoidCubes d L q u →
        Iᶜ ∩ nonVoidZone d L q u ⊆ S₁.biUnion (enlarged d L q) →
        S_surf ⊆ corners d L q →
        (∀ x ∈ rim d (I ∪ B) ∪ rim d (I ∪ B)ᶜ, siteCorner q x ∈ S_surf) →
        (∀ z ∈ S_surf, ∀ j, ((planes d (I ∪ B) (cube q z) j).card : ℝ) ≤ A) →
        ∀ (f : CWave d L),
        labelMean d L l τ₀ (unifSiteLaw d L) Bᶜ f
          (fun v s _ => exchangeDensity d.toNat *
            (((lowExchangeRegion d L l τ₀ v Bᶜ s) ∩ Iᶜ).card : ℝ)) -
          C₁ * ((τ₀ + 1 / (N_read : ℝ) + 1 / (l : ℝ) + (l : ℝ) / (q : ℝ)) *
            (q : ℝ) ^ d.toNat * (S₁.card : ℝ) +
            A * (l : ℝ) * (q : ℝ) ^ (d.toNat - 1) * (S_surf.card : ℝ)) * nsq f ≤
        exchangeDensity d.toNat * ((Iᶜ ∩ Bᶜ).card : ℝ) * nsq f - singlets d (Iᶜ ∩ Bᶜ) f := by
  have hd := Sec1.dim_toReal_pos d
  let c := (3 : ℝ) ^ d.toNat
  let a := 3 * d.toReal * c
  let b := d.toReal * (c * c * (d.toNat : ℝ) * 10)
  let g := d.toReal * (c * (d.toNat : ℝ) * 5)
  let C := max a (max b g)
  have hC : 0 < C := lt_of_lt_of_le (show 0 < a by unfold a c; positivity) (le_max_left _ _)
  refine ⟨C, hC, ?_⟩
  intro _ L q l N_read _ _ D τ₀ A u _hN hl h2lq hqL h4lL hτ₀ hA
    I B S₁ S_surf hB hS₁ hcov hS_surf hrim hplanes f
  let E := Iᶜ ∩ Bᶜ
  have hzone : (I ∪ B)ᶜ ∩ nonVoidZone d L q u = E := by
    rw [Finset.compl_union, Finset.inter_assoc, Finset.inter_eq_left.mpr hB]
  have hcover : E ⊆ S₁.biUnion (enlarged d L q) :=
    (Finset.inter_subset_inter (Finset.Subset.refl _) hB).trans hcov
  let V := (q : ℝ) ^ d.toNat * (S₁.card : ℝ)
  let P := A * (l : ℝ) * (q : ℝ) ^ (d.toNat - 1) * (S_surf.card : ℝ)
  have hV : 0 ≤ V := by unfold V; positivity
  have hP : 0 ≤ P := by unfold P; positivity
  have hvol : (E.card : ℝ) ≤ c * V := by
    have hn : E.card ≤ S₁.card * (3 * q) ^ d.toNat := by
      calc
        E.card ≤ (S₁.biUnion (enlarged d L q)).card := Finset.card_le_card hcover
        _ ≤ ∑ z ∈ S₁, (enlarged d L q z).card := Finset.card_biUnion_le
        _ ≤ ∑ _z ∈ S₁, (3 * q) ^ d.toNat := Finset.sum_le_sum fun z hz =>
          enlarged_card_le D.positive D.divides (Finset.mem_filter.mp (hS₁ hz)).1
        _ = _ := by rw [Finset.sum_const, smul_eq_mul]
    have hr : (E.card : ℝ) ≤ (S₁.card : ℝ) * (3 * (q : ℝ)) ^ d.toNat := by
      exact_mod_cast hn
    refine hr.trans_eq ?_
    unfold c V
    rw [mul_pow]
    ring
  -- Average the wall cost, and bound the cut sites uniformly in the translation.
  have hwall : (3 / 2) * (unifSiteLaw d L).mean
      (fun v => ((wallBondsFrom d L l v E).card : ℝ)) ≤ a * (1 / (l : ℝ)) * V := by
    have hw := (mean_wallBondsFrom_card_le hl (h2lq.trans hqL) E).trans
      (mul_le_mul_of_nonneg_left hvol (by positivity))
    refine (mul_le_mul_of_nonneg_left hw (by norm_num : (0 : ℝ) ≤ 3 / 2)).trans_eq ?_
    unfold a
    ring
  have hcut : d.toReal * (unifSiteLaw d L).mean (fun v =>
      ((E.filter fun z => ¬(fullCell l v (cellIdx l v z) ⊆ E)).card : ℝ)) ≤
      b * ((l : ℝ) / q) * V + g * P := by
    have hcov' : (I ∪ B)ᶜ ∩ nonVoidZone d L q u ⊆ S₁.biUnion (enlarged d L q) :=
      hzone.symm ▸ hcover
    have hm := (unifSiteLaw d L).mean_le fun v _ =>
      cutZone_card_le D hl h2lq hqL h4lL hA (I ∪ B) S₁ S_surf
        hS₁ hcov' hS_surf hrim hplanes v
    rw [hzone, Law.mean_const] at hm
    refine (mul_le_mul_of_nonneg_left hm hd.le).trans_eq ?_
    have hq : (0 : ℝ) < q := by exact_mod_cast D.positive
    have hpow : (q : ℝ) ^ d.toNat = (q : ℝ) * (q : ℝ) ^ (d.toNat - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel (show 1 ≤ d.toNat by have := dim_two_le d; omega)]
    unfold b g c V P
    rw [hpow]
    field_simp
  have ht : d.toReal * τ₀ * (E.card : ℝ) ≤ a * τ₀ * V := by
    calc
      _ ≤ d.toReal * τ₀ * (c * V) := mul_le_mul_of_nonneg_left hvol (by positivity)
      _ ≤ 3 * (d.toReal * τ₀ * (c * V)) := le_mul_of_one_le_left
        (by unfold c; positivity) (by norm_num)
      _ = _ := by unfold a; ring
  have hm := (unifSiteLaw d L).mean_le fun v _ =>
    mask_exchange_fixed_zero hl h4lL hτ₀ Iᶜ Bᶜ f v
  rw [Law.mean_add, Law.mean_const, Law.mean_scale, Law.mean_add, Law.mean_const,
    Law.mean_add, Law.mean_scale, Law.mean_scale] at hm
  unfold labelMean
  rw [sub_le_iff_le_add]
  refine hm.trans (add_le_add le_rfl ?_)
  rw [mul_comm _ (nsq f)]
  refine mul_le_mul_of_nonneg_left ?_ (nsq_nonneg f)
  refine (add_le_add (add_le_add hwall hcut) ht).trans ?_
  have ha : a ≤ C := le_max_left _ _
  have hb : b ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hg : g ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  have hτ : τ₀ ≤ τ₀ + 1 / (N_read : ℝ) := le_add_of_nonneg_right (by positivity)
  calc
    _ ≤ C * (1 / (l : ℝ)) * V + (C * ((l : ℝ) / q) * V + C * P) +
        C * (τ₀ + 1 / (N_read : ℝ)) * V := by gcongr
    _ = _ := by unfold V P; ring

#print axioms mask_exchange_fixed_zero
#print axioms mask_exchange_zero

end WeakExchange.Flex
