-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.Front
public import FromZero.FilledSector
public import FromZero.LocalColumn
import FixedU.ZPackLocal
import Mathlib

@[expose] public section
noncomputable section
namespace OneDrop.Shell.Front

open HubbardCoexistence HubbardCoexistence.Phys HubbardSurface HubbardFerro
open WeakExchange WeakExchange.JointState FixedU
open ExactHubbard ExactHubbard.Coherent
open FromZero.Clean FromZero.Leaf
open scoped Classical ComplexConjugate InnerProductSpace

variable {d : Dim} {L : ℕ} [NeZero L] {W : Region d L}
    {f f' : Ensemble d L} {n n' : ℕ} {r : Recorded d L n} {r' : Recorded d L n'}
    {g : TJConf (V d L) → ℝ} {col : V d L → Bool} {t : ℝ}
    {ψ : Vec d L}

/-- The physical coefficient in the ordering with all orbitals of W first. -/
def orderedAmp (W : Region d L) (ψ : Vec d L) (a : TJConf ↥W) (u : TJConf ↥Wᶜ) : ℂ :=
  (ordered (d := d) W (emb (splice W a u)) : ℂ) * ψ (emb (splice W a u))

/-- On projected input only the empty doublon record survives. -/
lemma eraseBranch_projected (hp : ψ ∈ projectedSpace (V d L)) (D : Region d L) :
    Ensemble.eraseBranch (d := d) ψ D = if D = ∅ then ψ else 0 := by
  have hw : weighted (d := d) (fun X => if FixedU.doublons (d := d) X = D then 1 else 0) ψ =
      if D = ∅ then ψ else 0 := by
    ext X
    by_cases h : NoDouble X
    · have he : FixedU.doublons (d := d) X = ∅ := by
        ext x
        simp [FixedU.doublons, h x]
      by_cases hd : D = ∅ <;> simp [weighted, he, hd, Ne.symm]
    by_cases hd : D = ∅ <;> simp [weighted, hp X h, hd]
  rw [Ensemble.eraseBranch, hw]
  by_cases hd : D = ∅ <;> simp [hd]

lemma sum_record_projected {α : Type} [AddCommMonoid α]
    (hp : ∀ i, f.v i ∈ projectedSpace (V d L)) (hr : f.RecordedBy r)
    (P : Vec d L → α) (hP : P 0 = 0) :
    ∑ j, P (r.ψ j) = ∑ i, P (f.v i) := by
  rw [sum_record hr P]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single ∅]
  · rw [eraseBranch_projected (hp i), ite_eq_left rfl]
  · intro D _ hD
    rw [eraseBranch_projected (hp i), ite_eq_right hD, hP]
  simp

lemma real_inner_factor (a b : ℝ) (x y : ℂ) :
    ⟪(a : ℂ) * x, (b : ℂ) * y⟫_ℂ = ((a * b : ℝ) : ℂ) * ⟪x, y⟫_ℂ := by
  simp only [RCLike.inner_apply, map_mul, Complex.conj_ofReal, Complex.ofReal_mul]
  ring

lemma projected_inner (hp : ∀ i, f.v i ∈ projectedSpace (V d L)) (hr : f.RecordedBy r)
    (g : TJConf (V d L) → ℝ) (x y : TJConf (V d L)) :
    ⟪projectedFamily r g x, projectedFamily r g y⟫_ℂ =
      ((g x * g y : ℝ) : ℂ) * ∑ i, ⟪f.v i (emb x), f.v i (emb y)⟫_ℂ := by
  rw [PiLp.inner_apply]
  simp only [projectedFamily, WithLp.ofLp_toLp, Recorded.waves, LocalGauge.gauged,
    real_inner_factor, ← Finset.mul_sum]
  rw [sum_record_projected hp hr (fun v => ⟪v (emb x), v (emb y)⟫_ℂ) (by simp)]

lemma row_entry_sum {κ : Type} [Fintype κ] (W : Region d L)
    (F : TJConf (V d L) → EuclideanSpace ℂ κ)
    (a b : TJConf ↥W) (u v : TJConf ↥Wᶜ) :
    (∑ i, ⟪row W F (a,i) u, row W F (b,i) v⟫_ℂ) =
      ((regionGauge W (splice W a u) * regionGauge W (splice W b v) : ℝ) : ℂ) *
        ⟪F (splice W a u), F (splice W b v)⟫_ℂ := by
  rw [PiLp.inner_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => real_inner_factor _ _ _ _

lemma row_entry_zero {κ : Type} [Fintype κ] {F : TJConf (V d L) → EuclideanSpace ℂ κ}
    (hF : SectorMixture F) (a b : TJConf ↥W) (u v : TJConf ↥Wᶜ)
    (hne : (holes a).card + (holes u).card ≠ (holes b).card + (holes v).card) :
    (∑ i, ⟪row W F (a,i) u, row W F (b,i) v⟫_ℂ) = 0 := by
  rw [row_entry_sum, hF.inner, mul_zero]
  simpa only [splice, Tensor.holes_joinT, Tensor.card_joinS] using hne

/-- The two interior configurations may differ. Only the total hole count
has to agree, so this also applies to a transition across the cut. -/
lemma row_entry (hp : ∀ i, f.v i ∈ projectedSpace (V d L)) (hr : f.RecordedBy r)
    (hc : ∀ x y, (torusGraph d.toNat L).Adj x y → col x ≠ col y)
    (ht : t * t = 1) (hL : 1 < L) (hg : IsLocalGauge (torusGraph d.toNat L) g)
    (a b : TJConf ↥W) (u v : TJConf ↥Wᶜ)
    (he : (holes a).card + (holes u).card = (holes b).card + (holes v).card) :
    (∑ i, ⟪row W (projectedFamily r g) (a,i) u, row W (projectedFamily r g) (b,i) v⟫_ℂ) =
      ((interiorSign (d := d) col t W a * interiorSign (d := d) col t W b *
        (outerSign (d := d) col t W u * outerSign (d := d) col t W v) : ℝ) : ℂ) *
        ∑ i, ⟪orderedAmp W (f.v i) a u, orderedAmp W (f.v i) b v⟫_ℂ := by
  have he' : (holes (splice W a u)).card = (holes (splice W b v)).card := by
    simpa only [splice, Tensor.holes_joinT, Tensor.card_joinS] using he
  rw [row_entry_sum, projected_inner hp hr, same_sector_gauge hL hg (single_local W hc ht) _ _ he']
  simp only [orderedAmp, real_inner_factor, ← Finset.mul_sum, ← mul_assoc, ← Complex.ofReal_mul]
  congr 2
  rw [mul_assoc (_ * _), mul_mul_mul_comm (regionGauge W _) (regionGauge W _)]
  unfold splice
  rw [single_factor, single_factor]
  ring

#print axioms row_entry

/-- Signed occupation basis, corresponding to the same block order as orderedAmp. -/
def orderedKet (W : Region d L) (X : FixedU.Occupation d L) : Vec d L :=
  (ordered (d := d) W X : ℂ) • unitVec (d := d) X

variable {X Y Z : FixedU.Occupation d L} {p : V d L × Fin 2}

lemma create_orderedKet (hp : p ∈ Swap.sites (d := d) W) (hx : p ∉ X) :
    create p (orderedKet W X) =
      (jwSign p (X ∩ Swap.sites (d := d) W) : ℂ) • orderedKet W (insert p X) := by
  have h := ratio_agree (order_sq _ _) (order_sq _ _) (order_left hp hx)
  rw [orderedKet, map_smul, creation hx, orderedKet, smul_smul, smul_smul,
    ← Complex.ofReal_mul, ← Complex.ofReal_mul]
  rw [mul_comm, ordered, h, mul_comm]

lemma create_ordered_union (hp : p ∈ Swap.sites (d := d) W) (hx : p ∉ X)
    (hs : X ⊆ Swap.sites (d := d) W) (hy : Disjoint Y (Swap.sites (d := d) W)) :
    create p (orderedKet W (X ∪ Y)) =
      (jwSign p X : ℂ) • orderedKet W (insert p X ∪ Y) := by
  have hne : p ∉ X ∪ Y := fun h => (Finset.mem_union.mp h).elim hx
    (fun h' => Finset.disjoint_left.mp hy h' hp)
  have he : (X ∪ Y) ∩ Swap.sites (d := d) W = X := by
    ext q
    constructor
    · intro h
      obtain ⟨h₁,h₂⟩ := Finset.mem_inter.mp h
      exact (Finset.mem_union.mp h₁).resolve_right (Finset.disjoint_right.mp hy h₂)
    exact fun h => Finset.mem_inter.mpr ⟨Finset.mem_union_left _ h, hs h⟩
  rw [create_orderedKet hp hne, he, Finset.insert_union]

/-- Exterior local operators act on the ordered basis independently of all
occupied interior orbitals. The coefficient may also be zero. -/
lemma ordered_transfer {T : Op d L} {c : ℂ} (hT : LocalOn Wᶜ T)
    (hy : Disjoint Y (Swap.sites (d := d) W)) (hz : Disjoint Z (Swap.sites (d := d) W))
    (he : T (unitVec (d := d) Y) = c • unitVec (d := d) Z)
    (hx : X ⊆ Swap.sites (d := d) W) :
    T (orderedKet W (X ∪ Y)) = c • orderedKet W (X ∪ Z) := by
  induction X using Finset.induction_on with
  | empty =>
    rw [Finset.empty_union, Finset.empty_union, orderedKet, orderedKet, map_smul, he,
      ordered, order_pure (Or.inr hy), order_pure (Or.inr hz), smul_comm]
  | @insert p X hp ih =>
    obtain ⟨hW,hs⟩ := Finset.insert_subset_iff.mp hx
    have hout : p.1 ∉ Wᶜ := fun h => Finset.mem_compl.mp h (Finset.mem_product.mp hW).1
    apply smul_right_injective _ (sign_ne (d := d) p X)
    dsimp only
    rw [← map_smul, ← create_ordered_union hW hp hs hy, hT.comm_create hout, ih hs,
      map_smul, create_ordered_union hW hp hs hz, smul_comm]

lemma exterior_interior (hy : Disjoint Y (Swap.sites (d := d) W)) :
    interior (d := d) Wᶜ Y := by
  intro p hp
  exact Finset.mem_compl.mpr fun h =>
    Finset.disjoint_left.mp hy hp (Finset.mem_product.mpr ⟨h, Finset.mem_univ _⟩)

/-- The ordered matrix unit carrying Y to Z is physical and supported on Wᶜ.
The formula holds on the whole Fock basis, including double occupations. -/
theorem ordered_unit (hy : Disjoint Y (Swap.sites (d := d) W))
    (hz : Disjoint Z (Swap.sites (d := d) W)) (he : Y.card = Z.card) :
    ∃ T : Op d L, LocalOn Wᶜ T ∧
      ∀ X ⊆ Swap.sites (d := d) W, ∀ U, Disjoint U (Swap.sites (d := d) W) →
        T (orderedKet W (X ∪ U)) = if U = Y then orderedKet W (X ∪ Z) else 0 := by
  obtain ⟨B,hB,hb⟩ := transfer_all (exterior_interior hy) (exterior_interior hz) he
  obtain ⟨P,hP,hp⟩ := local_projector (exterior_interior hy)
  refine ⟨B * P, hB.mul hP, fun X hx U hu => ?_⟩
  have hh : (B * P) (unitVec (d := d) U) =
      (if U = Y then (1 : ℂ) else 0) • unitVec (d := d) Z := by
    rw [Module.End.mul_apply, hp U (exterior_interior hu)]
    by_cases h : U = Y
    · subst U
      simp [hb]
    simp [h]
  rw [ordered_transfer (hB.mul hP) hu hz hh hx]
  split <;> simp

#print axioms ordered_unit

lemma emb_splice (W : Region d L) (a : TJConf ↥W) (u : TJConf ↥Wᶜ) :
    emb (splice W a u) = occupy (d := d) W a ∪ occupy (d := d) Wᶜ u := by
  have ha : restrConf W (splice W a u) = a :=
    funext fun x => Tensor.joinT_inl (regionEquiv W) a u x
  have hu : restrConf Wᶜ (splice W a u) = u :=
    funext fun x => Tensor.joinT_inr (regionEquiv W) a u x
  have h₁ := occupy_restrict (d := d) W (splice W a u)
  have h₂ := occupy_restrict (d := d) Wᶜ (splice W a u)
  rw [ha] at h₁
  rw [hu] at h₂
  rw [h₁, h₂]
  ext ⟨x,s⟩
  by_cases hx : x ∈ W <;> simp [Swap.sites_mem, hx]

lemma occupy_card (W : Region d L) (a : TJConf ↥W) :
    (occupy (d := d) W a).card + (holes a).card = W.card := by
  have he : (emb a).card = (occupy (d := d) W a).card := by
    apply Finset.card_bij (fun p _ => (p.1.val, p.2))
    · intro p hp
      exact (occupy_mem p.1.property p.2).mpr ((mem_emb _ _ _).mp hp)
    · intro p _ q _ h
      have h₂ := congrArg Prod.snd h
      exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) h₂
    rintro ⟨x,s⟩ hx
    have hW := (Swap.sites_mem _ _ _).mp (occupy_subset (d := d) a hx)
    refine ⟨(⟨x,hW⟩,s), ?_, rfl⟩
    exact (mem_emb _ _ _).mpr ((occupy_mem hW s).mp hx)
  rw [← he, card_emb, Fintype.card_coe]

lemma projected_expansion (W : Region d L) (hp : ψ ∈ projectedSpace (V d L)) :
    ψ = ∑ a, ∑ u, orderedAmp W ψ a u • orderedKet W (emb (splice W a u)) := by
  have h₁ : ψ = ∑ X, ψ X • unitVec (d := d) X := by
    ext X
    simp [WithLp.ofLp_sum, smul_eq_mul, unitVec_apply, mul_ite]
  have h₂ : (∑ z : TJConf (V d L), ψ (emb z) • unitVec (d := d) (emb z)) =
      ∑ X, ψ X • unitVec (d := d) X := by
    refine Fintype.sum_of_injective emb emb_injective _ _ (fun X hx => ?_) (fun _ => rfl)
    rw [hp X (fun h => hx (exists_emb_of_noDouble h)), zero_smul]
  rw [sum_splice W] at h₂
  refine (h₁.trans h₂.symm).trans (Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun u _ => ?_)
  rw [orderedAmp, orderedKet, smul_smul, mul_right_comm, ← Complex.ofReal_mul, ordered_sq,
    Complex.ofReal_one, one_mul]

lemma inner_orderedKet (W : Region d L) (ψ : Vec d L) (a : TJConf ↥W) (u : TJConf ↥Wᶜ) :
    ⟪ψ, orderedKet W (emb (splice W a u))⟫_ℂ = conj (orderedAmp W ψ a u) := by
  have h (X : FixedU.Occupation d L) : unitVec (d := d) X = EuclideanSpace.single X 1 := by
    ext Y
    simp [unitVec_apply]
  rw [orderedKet, h, inner_smul_right, EuclideanSpace.inner_single_right,
    orderedAmp, map_mul, Complex.conj_ofReal, one_mul]

/-- A number-conserving exterior observable realizes the ordered Gram entry
for every projected vector. Its action takes v to u in the ket. -/
theorem ordered_test (W : Region d L) (u v : TJConf ↥Wᶜ)
    (he : (holes u).card = (holes v).card) :
    ∃ T : Op d L, LocalOn Wᶜ T ∧ ∀ ψ : Vec d L, ψ ∈ projectedSpace (V d L) →
      ⟪ψ, T ψ⟫_ℂ = ∑ a, ⟪orderedAmp W ψ a u, orderedAmp W ψ a v⟫_ℂ := by
  have hcard : (occupy (d := d) Wᶜ v).card = (occupy (d := d) Wᶜ u).card := by
    have hu := occupy_card Wᶜ u
    have hv := occupy_card Wᶜ v
    omega
  obtain ⟨T,hT,h⟩ := ordered_unit (occupy_outside (d := d) v) (occupy_outside (d := d) u) hcard
  refine ⟨T, hT, fun ψ hp => ?_⟩
  have ha (a : TJConf ↥W) (w : TJConf ↥Wᶜ) :
      T (orderedKet W (emb (splice W a w))) =
        if w = v then orderedKet W (emb (splice W a u)) else 0 := by
    rw [emb_splice, emb_splice, h _ (occupy_subset (d := d) a) _ (occupy_outside (d := d) w)]
    simp only [(occupy_injective (d := d) Wᶜ).eq_iff]
  rw [congrArg T (projected_expansion W hp), map_sum, inner_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_sum, inner_sum, Finset.sum_eq_single v]
  · rw [map_smul, ha, ite_eq_left rfl, inner_smul_right, inner_orderedKet, RCLike.inner_apply]
  · intro w _ hw
    rw [map_smul, ha, ite_eq_right hw, smul_zero, inner_zero_right]
  simp

lemma same_complex {A : Region d L} {T : Op d L} (hs : Join.Same A f f') (hT : LocalOn A T) :
    (∑ i, ⟪f.v i, T (f.v i)⟫_ℂ) = ∑ i, ⟪f'.v i, T (f'.v i)⟫_ℂ := by
  apply Complex.ext
  · rw [Complex.re_sum, Complex.re_sum]
    exact hs A (Finset.Subset.refl _) T hT
  have h := hs A (Finset.Subset.refl _) _ (hT.smul Complex.I)
  simp only [Ensemble.avg, expect, LinearMap.smul_apply, inner_smul_right,
    Complex.I_mul_re, Finset.sum_neg_distrib, neg_inj] at h
  rw [Complex.im_sum, Complex.im_sum]
  exact h

theorem same_ordered_gram (hp : ∀ i, f.v i ∈ projectedSpace (V d L))
    (hp' : ∀ i, f'.v i ∈ projectedSpace (V d L)) (hs : Join.Same Wᶜ f f')
    (u v : TJConf ↥Wᶜ) (he : (holes u).card = (holes v).card) :
    (∑ a, ∑ i, ⟪orderedAmp W (f.v i) a u, orderedAmp W (f.v i) a v⟫_ℂ) =
      ∑ a, ∑ i, ⟪orderedAmp W (f'.v i) a u, orderedAmp W (f'.v i) a v⟫_ℂ := by
  obtain ⟨T,hT,h⟩ := ordered_test W u v he
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  exact (Finset.sum_congr rfl fun i _ => (h _ (hp i)).symm).trans
    ((same_complex hs hT).trans (Finset.sum_congr rfl fun i _ => h _ (hp' i)))

#print axioms ordered_test
#print axioms same_ordered_gram

lemma row_gram (hp : ∀ i, f.v i ∈ projectedSpace (V d L)) (hr : f.RecordedBy r)
    (hc : ∀ x y, (torusGraph d.toNat L).Adj x y → col x ≠ col y)
    (ht : t * t = 1) (hL : 1 < L) (hg : IsLocalGauge (torusGraph d.toNat L) g)
    (u v : TJConf ↥Wᶜ) (he : (holes u).card = (holes v).card) :
    (∑ k, ⟪row W (projectedFamily r g) k u, row W (projectedFamily r g) k v⟫_ℂ) =
      ((outerSign (d := d) col t W u * outerSign (d := d) col t W v : ℝ) : ℂ) *
        ∑ a, ∑ i, ⟪orderedAmp W (f.v i) a u, orderedAmp W (f.v i) a v⟫_ℂ := by
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hi : interiorSign (d := d) col t W a * interiorSign (d := d) col t W a = 1 :=
    slice_sq _ (colour_sq ht _ _) _ _
  rw [row_entry hp hr hc ht hL hg a a u v (congrArg ((holes a).card + ·) he), hi, one_mul]

lemma row_gram_zero {κ : Type} [Fintype κ] {F : TJConf (V d L) → EuclideanSpace ℂ κ}
    (hF : SectorMixture F) (u v : TJConf ↥Wᶜ) (hne : (holes u).card ≠ (holes v).card) :
    (∑ k, ⟪row W F k u, row W F k v⟫_ℂ) = 0 := by
  rw [Fintype.sum_prod_type]
  exact Finset.sum_eq_zero fun a _ => row_entry_zero hF a a u v (fun h => hne (Nat.add_left_cancel h))

/-- Equality of the physical states on the exterior gives exactly the outside
field of Matches. The two recording spaces may have different dimensions. -/
theorem outside_of_same (hL : 4 ∣ L) (hg : IsLocalGauge (torusGraph d.toNat L) g)
    (hp : ∀ i, f.v i ∈ projectedSpace (V d L))
    (hp' : ∀ i, f'.v i ∈ projectedSpace (V d L))
    (hd : ∀ i, FromZero.Patch.Definite (d := d) (f.v i))
    (hd' : ∀ i, FromZero.Patch.Definite (d := d) (f'.v i))
    (hr : f.RecordedBy r) (hr' : f'.RecordedBy r') (hs : Join.Same Wᶜ f f') :
    SameForm (row W (projectedFamily r g)) (row W (projectedFamily r' g)) := by
  have hsize : 1 < L := lt_of_lt_of_le (by decide : 1 < 4) (Nat.le_of_dvd (NeZero.pos L) hL)
  have hev : Even L := even_iff_two_dvd.mpr ((by decide : 2 ∣ 4).trans hL)
  obtain ⟨col,hc⟩ := torus_bipartite d.toNat L hev
  apply form_of_entries
  intro u v
  by_cases he : (holes u).card = (holes v).card
  · rw [row_gram hp hr hc (one_mul 1) hsize hg u v he,
      row_gram hp' hr' hc (one_mul 1) hsize hg u v he, same_ordered_gram hp hp' hs u v he]
  rw [row_gram_zero (LiftDensity.sectorMixture hd hr g) u v he,
    row_gram_zero (LiftDensity.sectorMixture hd' hr' g) u v he]

#print axioms row_gram
#print axioms outside_of_same

end OneDrop.Shell.Front
