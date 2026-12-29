-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.LiftOccupation
public import FixedU.ZPackLocal
public import ExactHubbard.Joining
import FixedU.BlockTree
import all OneDrop.DressLift
import HubbardCoexistence.Phys.LocalGauge
import HubbardSurface.CellMeas
import Mathlib

@[expose] public section
noncomputable section

namespace OneDrop.Shell

open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro
open FixedU (LocalOn)
open scoped InnerProductSpace

/-! ### Restriction of a finite ensemble to a set of sites

Split the ambient occupation basis by the entire exterior occupation and
the total number of electrons. Each resulting vector has a definite
interior electron number. Exterior creation operators commute with every
local observable, so we can strip off the occupied exterior orbitals
before using the vacuum embedding. -/

namespace LocalRestrict

variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

private abbrev Label (W : Type) [Fintype W] :=
  Occupation W × Fin (Fintype.card (W × Fin 2) + 1)

private def exterior (A : Finset W) (X : Occupation W) : Occupation W :=
  X.filter fun p => p.1 ∉ A

private def label (A : Finset W) (X : Occupation W) : Label W :=
  (exterior A X, ⟨X.card, Nat.lt_succ_of_le (Finset.card_le_univ X)⟩)

private def block (A : Finset W) (k : Label W) : ElectronOp W where
  toFun := FixedU.Blocks.part (label A) k
  map_add' v w := by
    ext X
    simp only [FixedU.Blocks.part_apply, PiLp.add_apply]
    split <;> simp
  map_smul' c v := by
    ext X
    simp only [FixedU.Blocks.part_apply, PiLp.smul_apply, RingHom.id_apply]
    split <;> simp

private lemma block_apply (A : Finset W) (k : Label W) (v : Fock (W × Fin 2))
    (X : Occupation W) :
    block A k v X = if label A X = k then v X else 0 := rfl

private lemma label_hop {A : Finset W} {a b : W × Fin 2} {X : Occupation W}
    (ha : a.1 ∈ A) (hb : b.1 ∈ A) (haX : a ∈ X) (hbX : b ∉ X) :
    label A (hopTo b a X) = label A X := by
  apply Prod.ext
  · change exterior A (hopTo b a X) = exterior A X
    ext p
    by_cases hp : p.1 ∈ A
    · simp [exterior, hp]
    have hpa : p ≠ a := by rintro rfl; exact hp ha
    have hpb : p ≠ b := by rintro rfl; exact hp hb
    simp [exterior, hopTo, hpa, hpb]
  · apply Fin.ext
    change (insert b (X.erase a) : Occupation W).card = X.card
    rw [Finset.card_insert_of_notMem (fun h => hbX (Finset.mem_of_mem_erase h)),
      Finset.card_erase_add_one haX]

private lemma commute_block {A : Finset W} {T : ElectronOp W} (hT : LocalOn A T)
    (k : Label W) : Commute T (block A k) := by
  induction hT with
  | zero => exact Commute.zero_left _
  | one => exact Commute.one_left _
  | @gen a b ha hb =>
    change _ * block A k = block A k * _
    ext v X
    rw [Module.End.mul_apply, Module.End.mul_apply (block A k), block_apply]
    by_cases hab : a = b
    · subst b
      rw [create_annihilate_self_apply, create_annihilate_self_apply, block_apply]
      split_ifs <;> rfl
    rw [create_annihilate_apply hab, create_annihilate_apply hab, block_apply]
    by_cases hx : a ∈ X ∧ b ∉ X
    · rw [ite_eq_left hx, ite_eq_left hx, label_hop ha hb hx.1 hx.2]
      split <;> simp
    simp [hx]
  | add _ _ h g => exact h.add_left g
  | sub _ _ h g => exact h.sub_left g
  | neg _ h => exact h.neg_left
  | smul c _ h => exact h.smul_left c
  | mul _ _ h g => exact h.mul_left g

private lemma sum_block_expect {A : Finset W} {T : ElectronOp W} (hT : LocalOn A T)
    (v : Fock (W × Fin 2)) :
    ∑ k, expect T (block A k v) = expect T v := by
  have he (k : Label W) : T (block A k v) = block A k (T v) :=
    LinearMap.congr_fun (commute_block hT k).eq v
  simp only [expect, he, PiLp.inner_apply, Complex.re_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun X _ => ?_
  rw [Finset.sum_eq_single (label A X)]
  · simp [block_apply]
  · intro k _ hk
    simp [block_apply, Ne.symm hk]
  · simp

private abbrev spinMap (j : V → W) (p : V × Fin 2) : W × Fin 2 := (j p.1, p.2)

omit [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] in
private lemma spinMap_injective {j : V → W} (hj : Function.Injective j) :
    Function.Injective (spinMap j) := by
  intro p q h
  have h₂ := congrArg Prod.snd h
  exact Prod.ext (hj (congrArg Prod.fst h)) h₂

omit [DecidableEq V] [Fintype W] in
/-- Every occupation avoiding the exterior is an image occupation. -/
private lemma image_occupation (j : V → W) {X : Occupation W}
    (hx : exterior (Finset.univ.image j) X = ∅) :
    ∃ Y : Occupation V, Y.image (spinMap j) = X := by
  refine ⟨Finset.univ.filter (fun p => spinMap j p ∈ X), ?_⟩
  ext p
  constructor
  · intro h
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp h
    exact (Finset.mem_filter.mp hq).2
  · intro hp
    have h : p.1 ∈ Finset.univ.image j := by
      by_contra hn
      have hm : p ∈ exterior (Finset.univ.image j) X := Finset.mem_filter.mpr ⟨hp, hn⟩
      rw [hx] at hm
      exact Finset.notMem_empty _ hm
    obtain ⟨x, _, hx⟩ := Finset.mem_image.mp h
    have he : spinMap j (x, p.2) = p := Prod.ext hx rfl
    exact Finset.mem_image.mpr ⟨(x, p.2), Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, he.symm ▸ hp⟩, he⟩

/-- A vacuum-exterior vector lies in the range with the source ordering
of creation operators, even if the two enumerations differ. -/
private lemma vacuum_range {j : V → W} (hj : Function.Injective j)
    (v : Fock (W × Fin 2))
    (hv : ∀ X, v X ≠ 0 → exterior (Finset.univ.image j) X = ∅) :
    v ∈ LinearMap.range (lift (spinMap j)) := by
  have he : v = ∑ X, v X • EuclideanSpace.single X (1 : ℂ) := by
    ext Y
    rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single Y]
    · simp
    · intro X _ hX
      simp [Ne.symm hX]
    · simp
  rw [he]
  refine Submodule.sum_mem _ fun X _ => ?_
  by_cases hx : v X = 0
  · rw [hx, zero_smul]
    exact Submodule.zero_mem _
  refine Submodule.smul_mem _ _ ?_
  obtain ⟨Y, hY⟩ := image_occupation j (hv X hx)
  obtain ⟨a, ha, h⟩ := liftKet_basis _ (spinMap_injective hj) Y
  have hne : a ≠ 0 := norm_ne_zero_iff.mp (by rw [ha]; exact one_ne_zero)
  refine ⟨a⁻¹ • EuclideanSpace.single Y 1, ?_⟩
  rw [map_smul, lift_single, h, hY, inv_smul_smul₀ hne]

/-- On a vector with a filled exterior orbital, annihilation there
preserves every local expectation, including the mass. -/
private lemma remove_filled {A : Finset W} {p : W × Fin 2} (hp : p.1 ∉ A)
    {v : Fock (W × Fin 2)} (hv : ∀ X, v X ≠ 0 → p ∈ X)
    {T : ElectronOp W} (hT : LocalOn A T) :
    expect T (annihilate p v) = expect T v := by
  have h : create p (annihilate p v) = v := by
    ext X
    rw [← Module.End.mul_apply, create_annihilate_self_apply]
    by_cases hx : v X = 0
    · simp [hx]
    exact ite_eq_left (hv X hx)
  unfold expect
  rw [← LinearMap.adjoint_inner_right (annihilate p)]
  change (⟪v, create p (T (annihilate p v))⟫_ℂ).re = _
  rw [← hT.comm_create hp, h]

private lemma strip_support {A : Finset W} {S : Occupation W} {n : ℕ}
    {p : W × Fin 2} (hp : p ∉ S) (hpA : p.1 ∉ A) {v : Fock (W × Fin 2)}
    (hv : ∀ X, v X ≠ 0 → exterior A X = insert p S ∧ X.card = n) :
    ∀ X, annihilate p v X ≠ 0 → exterior A X = S ∧ X.card = n - 1 := by
  intro X hX
  have hpx : p ∉ X := by
    intro h
    exact hX (by rw [annihilate_apply, ite_eq_left h])
  have hne : v (insert p X) ≠ 0 := by
    intro h
    exact hX (by rw [annihilate_apply, ite_eq_right hpx, h, mul_zero])
  obtain ⟨he, hc⟩ := hv _ hne
  constructor
  · have he' := congrArg (fun Y : Occupation W => Y.erase p) he
    have hn : p ∉ exterior A X := fun h => hpx (Finset.mem_filter.mp h).1
    have hIns : exterior A (insert p X) = insert p (exterior A X) := by
      simp [exterior, Finset.filter_insert, hpA]
    simpa only [hIns, Finset.erase_insert hn, Finset.erase_insert hp] using he'
  · rw [Finset.card_insert_of_notMem hpx] at hc
    omega

/-- Removing the exterior occupation leaves exactly `n - S.card` electrons
in the interior, with all local expectations unchanged. -/
private lemma restrict_supported {j : V → W} (hj : Function.Injective j)
    (S : Occupation W) (n : ℕ) (v : Fock (W × Fin 2))
    (hv : ∀ X, v X ≠ 0 → exterior (Finset.univ.image j) X = S ∧ X.card = n) :
    ∃ u : Fock (V × Fin 2), u ∈ electronSector (V × Fin 2) (n - S.card) ∧
      ∀ T : ElectronOp W, LocalOn (Finset.univ.image j) T →
        expect (pullOp (spinMap j) T) u = expect T v := by
  induction S using Finset.induction_on generalizing n v with
  | empty =>
    obtain ⟨u, rfl⟩ := vacuum_range hj v (fun X hx => (hv X hx).1)
    refine ⟨u, ?_, fun T _ => expect_pullOp _ T u⟩
    intro Y hY
    by_contra hne
    have h := (hv (Y.image (spinMap j))
      ((lift_ne_zero_iff _ (spinMap_injective hj) u _).mpr ⟨Y, rfl, hne⟩)).2
    rw [Finset.card_image_of_injective _ (spinMap_injective hj)] at h
    exact hY (by simpa using h)
  | @insert p S hp ih =>
    have hmem (X : Occupation W) (hx : v X ≠ 0) :
        p ∈ X ∧ p.1 ∉ Finset.univ.image j := by
      apply Finset.mem_filter.mp
      change p ∈ exterior (Finset.univ.image j) X
      rw [(hv X hx).1]
      exact Finset.mem_insert_self _ _
    by_cases hpA : p.1 ∈ Finset.univ.image j
    · have hz : v = 0 := by
        ext X
        by_contra hX
        exact (hmem X hX).2 hpA
      refine ⟨0, Submodule.zero_mem _, fun T _ => ?_⟩
      simp [hz, expect]
    obtain ⟨u, hu, he⟩ := ih (n - 1) (annihilate p v) (strip_support hp hpA hv)
    refine ⟨u, ?_, fun T hT =>
      (he T hT).trans (remove_filled hpA (fun X hx => (hmem X hx).1) hT)⟩
    rw [Finset.card_insert_of_notMem hp, Nat.add_comm S.card, ← Nat.sub_sub]
    exact hu

private lemma block_support (A : Finset W) (k : Label W) (v : Fock (W × Fin 2))
    (X : Occupation W) (hX : block A k v X ≠ 0) :
    exterior A X = k.1 ∧ X.card = k.2.val := by
  have hk : label A X = k := by
    by_contra h
    exact hX (by rw [block_apply, ite_eq_right h])
  subst k
  exact ⟨rfl, rfl⟩

omit [DecidableEq W] in
private lemma expect_id (v : Fock (W × Fin 2)) :
    expect (1 : ElectronOp W) v = ‖v‖ ^ 2 := by
  rw [expect, Module.End.one_apply, inner_self_eq_norm_sq_to_K]
  simp [← Complex.ofReal_pow]

/-- A finite family of vectors with individual definite particle numbers
defines a number-conserving state when its total mass is one. -/
private lemma family_state {I : Type} [Fintype I] (u : I → Fock (V × Fin 2))
    (hu : ∀ i, ∃ n, u i ∈ electronSector (V × Fin 2) n)
    (hm : ∑ i, ‖u i‖ ^ 2 = 1) : IsState (∑ i, pureOp (u i)) := by
  refine ⟨LinearMap.isPositive_sum _ (fun i _ =>
    HubbardSurface.CellMeas.pureOp_isPositive _), ?_, ?_⟩
  · rw [map_sum, ← Complex.ofReal_one, ← hm, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.ofReal_pow]
    simpa only [one_mul, Module.End.one_apply, inner_self_eq_norm_sq_to_K,
      RCLike.ofReal_eq_complex_ofReal] using
      LocalGauge.trace_pureOp (1 : ElectronOp V) (u i)
  · refine Commute.sum_left _ _ _ fun i _ => ?_
    obtain ⟨n, hn⟩ := hu i
    exact pureOp_commute_number hn

/-- Restriction for a normalized family on any finite ambient site set. -/
private theorem restrict_family {I : Type} [Fintype I] {j : V → W}
    (hj : Function.Injective j) (v : I → Fock (W × Fin 2)) (hv : ∑ i, ‖v i‖ ^ 2 = 1) :
    ∃ ρ : ElectronOp V, IsState ρ ∧ ∀ T : ElectronOp W,
      LocalOn (Finset.univ.image j) T →
      stateExpect (pullOp (spinMap j) T) ρ = ∑ i, expect T (v i) := by
  let A := Finset.univ.image j
  have h (a : I × Label W) :=
    restrict_supported hj a.2.1 a.2.2.val (block A a.2 (v a.1)) (block_support A _ _)
  choose u hu he using h
  have hsum (T : ElectronOp W) (hT : LocalOn A T) :
      ∑ a, expect (pullOp (spinMap j) T) (u a) = ∑ i, expect T (v i) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact (Finset.sum_congr rfl fun k _ => he (i, k) T hT).trans (sum_block_expect hT (v i))
  have hm : ∑ a, ‖u a‖ ^ 2 = 1 := by
    have h1 := hsum 1 .one
    simp only [expect_pullOp, expect_id, norm_lift _ (spinMap_injective hj)] at h1
    exact h1.trans hv
  refine ⟨∑ a, pureOp (u a), family_state u (fun a => ⟨_, hu a⟩) hm, ?_⟩
  intro T hT
  rw [stateExpect_sum_pureOp]
  exact hsum T hT

end LocalRestrict

/-- Finite Fock restriction for Lemma 2.4. The same number-conserving
density matrix realizes all observables supported on the image of `j`,
using the pullback on the given torus. -/
theorem local_restrict {V : Type} [Fintype V] [DecidableEq V]
    {d : Dim} {L : ℕ} [NeZero L] {j : V → FixedU.V d L} (hj : Function.Injective j)
    (f : ExactHubbard.Ensemble d L) :
    ∃ ρ : ElectronOp V, IsState ρ ∧ ∀ T : FixedU.Op d L,
      LocalOn (Finset.univ.image j) T →
        stateExpect (pullOp (fun p : V × Fin 2 => (j p.1, p.2)) T) ρ = f.avg T :=
  LocalRestrict.restrict_family hj f.v f.unit

#print axioms local_restrict

end OneDrop.Shell
