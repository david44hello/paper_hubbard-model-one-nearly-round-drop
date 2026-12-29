-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.MainClaims
public import OneDrop.MarkChargeScale

@[expose] public section
noncomputable section

namespace OneDrop.MarkCharge
open Filter Topology HubbardCoexistence HubbardFerro FixedU
open HubbardRegion (Space)
open scoped Classical InnerProductSpace

section Sites
open HubbardRegion (Torus)
variable {d : Dim} {L q : ℕ} [NeZero L]

/-- A real half-open interval of integral length cuts the periodic
lattice at the ceiling of its left endpoint, including across the seam. -/
lemma lattice_arc (a : ℝ) (x : ZMod L) (hq : q ≤ L) :
    ((x.val : ℝ) : AddCircle (period L).val) ∈
      ((↑) : ℝ → AddCircle (period L).val) '' Set.Ico a (a + q) ↔
    (x - (⌈a⌉ : ZMod L)).val < q := by
  let k := (x - (⌈a⌉ : ZMod L)).val
  let b : ℤ := ⌈a⌉ + k
  have hb : (b : ZMod L) = (x.val : ZMod L) := by
    simp only [b, Int.cast_add, Int.cast_natCast, k, ZMod.natCast_zmod_val]
    abel
  have he : ((b : ℝ) : AddCircle (period L).val) = (x.val : ℝ) := by
    have hmod : b ≡ (x.val : ℤ) [ZMOD (L : ℤ)] :=
      (ZMod.intCast_eq_intCast_iff _ _ _).mp (by simpa using hb)
    obtain ⟨j, hj⟩ := Int.modEq_iff_dvd.mp hmod
    apply QuotientAddGroup.eq.mpr
    apply AddSubgroup.mem_zmultiples_iff.mpr
    refine ⟨j, ?_⟩
    rw [zsmul_eq_mul]
    change (j : ℝ) * L = -(b : ℝ) + x.val
    have hcast : (x.val : ℝ) - b = (L : ℝ) * j := by exact_mod_cast hj
    linarith
  have heq : (b : ℝ) = (⌈a⌉ : ℝ) + k := by simp [b]
  have ha : a ≤ (b : ℝ) := by linarith [Int.le_ceil a, Nat.cast_nonneg (α := ℝ) k]
  have hlt (n : ℕ) (hn : k < n) : (b : ℝ) < a + n := by
    have hk : (k : ℝ) + 1 ≤ n := by exact_mod_cast hn
    linarith [Int.ceil_lt_add_one a]
  constructor
  · rintro ⟨u, hu, hu'⟩
    have huL : u ∈ Set.Ico a (a + (period L).val) :=
      ⟨hu.1, hu.2.trans_le (add_le_add_right (Nat.cast_le.mpr hq) _)⟩
    have hbL : (b : ℝ) ∈ Set.Ico a (a + (period L).val) := ⟨ha, hlt L (ZMod.val_lt _)⟩
    have he' := congrArg (fun w => ((AddCircle.equivIco (period L).val a) w).val)
      (he.trans hu'.symm)
    have hu_eq := (AddCircle.equivIco_coe_of_mem hbL).symm.trans
      (he'.trans (AddCircle.equivIco_coe_of_mem huL))
    change k < q
    apply (Nat.cast_lt (α := ℝ)).mp
    linarith [hu.2, Int.le_ceil a]
  · exact fun hk => ⟨b, ⟨ha, hlt q hk⟩, he⟩

def corner (L : ℕ) (z : Space d) : V d L := fun i => (⌈z i⌉ : ZMod L)

lemma sites_eq_cube (z : Space d) (hq : q ≤ L) :
    sitesIn (d := d) (L := L) (cell L z q) = WeakExchange.cube q (corner L z) := by
  change sitesIn (d := d) (L := L) (box L z q) = _
  ext x
  rw [sitesIn, box_pi, WeakExchange.cube, Finset.mem_filter, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, Set.mem_pi,
    Set.mem_univ, forall_const, point, lattice_arc _ _ hq, corner]

variable {D : ℕ}
open WeakExchange (cube)

def face (q : ℕ) (w : Site D L) (j : Fin D) (b : ℕ) :=
  (cube q w).filter fun x => (x j - w j).val = b

lemma face_card (q : ℕ) (w : Site D L) (j : Fin D) (b : ℕ) :
    (face q w j b).card ≤ q ^ (D - 1) := by
  let S := face q w j b
  have hx (x : ↥S) : ∀ i, (x.val i - w i).val < q :=
    (Finset.mem_filter.mp (Finset.mem_filter.mp x.property).1).2
  let f (x : ↥S) (i : {i : Fin D // ¬ i = j}) : Fin q :=
    ⟨(x.val i - w i).val, hx x i⟩
  have hf : Function.Injective f := by
    intro x y hxy
    apply Subtype.ext
    funext i
    refine sub_left_inj.mp (show x.val i - w i = y.val i - w i from ?_)
    apply ZMod.val_injective
    by_cases hi : i = j
    · subst i
      exact (Finset.mem_filter.mp x.property).2.trans
        (Finset.mem_filter.mp y.property).2.symm
    · exact congrArg Fin.val (congrFun hxy ⟨i, hi⟩)
  have h := Fintype.card_le_of_injective f hf
  simpa only [Fintype.card_coe, Fintype.card_fun, Fintype.card_subtype_compl,
    Fintype.card_subtype_eq, Fintype.card_fin, S] using h

lemma exit_plus {w x : Site D L} (hq : q ≤ L) (j : Fin D)
    (hx : x ∈ cube q w) (hy : x + Pi.single j 1 ∉ cube q w) :
    x ∈ face q w j (q - 1) := by
  have h := (Finset.mem_filter.mp hx).2
  refine Finset.mem_filter.mpr ⟨hx, ?_⟩
  by_contra hne
  apply hy
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => ?_⟩
  by_cases hi : i = j
  · subst i
    have hlt : (x j - w j).val + 1 < q := by have := h j; omega
    rw [Pi.add_apply, Pi.single_eq_same, add_sub_right_comm,
      ← ZMod.natCast_zmod_val (x j - w j), ← Nat.cast_one (R := ZMod L), ← Nat.cast_add,
      ZMod.val_natCast_of_lt (hlt.trans_le hq)]
    exact hlt
  · simpa [hi] using h i

lemma exit_minus {w x : Site D L} (hq : q ≤ L) (j : Fin D)
    (hx : x ∈ cube q w) (hy : x - Pi.single j 1 ∉ cube q w) :
    x ∈ face q w j 0 := by
  have h := (Finset.mem_filter.mp hx).2
  refine Finset.mem_filter.mpr ⟨hx, ?_⟩
  by_contra hne
  apply hy
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => ?_⟩
  by_cases hi : i = j
  · subst i
    have hj := h j
    have h1 : (1 : ZMod L).val = 1 :=
      (ZMod.val_one_eq_one_mod L).trans (Nat.mod_eq_of_lt (by omega))
    have hle : (1 : ZMod L).val ≤ (x j - w j).val := by omega
    rw [Pi.sub_apply, Pi.single_eq_same, sub_right_comm, ZMod.val_sub hle]
    omega
  · simpa [hi] using h i

/-- Both endpoints of every crossing edge are included. -/
def changing (S : Finset (Site D L)) : Finset (Site D L) :=
  Finset.univ.filter fun x => ∃ y, (torusGraph D L).Adj x y ∧
    (if y ∈ S then (1 : ℝ) else 0) ≠ (if x ∈ S then (1 : ℝ) else 0)

def wall (q : ℕ) (w : Site D L) (j : Fin D) : Finset (Site D L) :=
  (face q w j (q - 1) ∪
    (face q w j (q - 1)).image (fun x => x + Pi.single j 1)) ∪
  (face q w j 0 ∪ (face q w j 0).image (fun x => x - Pi.single j 1))

lemma wall_card (q : ℕ) (w : Site D L) (j : Fin D) :
    (wall q w j).card ≤ 4 * q ^ (D - 1) := by
  have hp := face_card q w j (q - 1)
  have hm := face_card q w j 0
  refine (Finset.card_union_le _ _).trans ?_
  have hp' := (Finset.card_union_le (face q w j (q-1))
    ((face q w j (q-1)).image (fun x => x + Pi.single j 1))).trans
      (Nat.add_le_add hp (Finset.card_image_le.trans hp))
  have hm' := (Finset.card_union_le (face q w j 0)
    ((face q w j 0).image (fun x => x - Pi.single j 1))).trans
      (Nat.add_le_add hm (Finset.card_image_le.trans hm))
  exact (Nat.add_le_add hp' hm').trans (by omega)

lemma crossing {w x y : Site D L} (hq : q ≤ L)
    (hx : x ∈ cube q w) (hy : y ∉ cube q w) (hxy : (torusGraph D L).Adj x y) :
    ∃ j, x ∈ wall q w j ∧ y ∈ wall q w j := by
  obtain ⟨j, hj | hj⟩ := hxy.2
  · subst y
    have hp := exit_plus hq j hx hy
    exact ⟨j, Finset.mem_union_left _ (Finset.mem_union_left _ hp),
      Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp))⟩
  · have he : y = x - Pi.single j 1 := by rw [hj, add_sub_cancel_right]
    rw [he] at hy ⊢
    have hm := exit_minus hq j hx hy
    exact ⟨j, Finset.mem_union_right _ (Finset.mem_union_left _ hm),
      Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hm))⟩

lemma changing_card (w : Site D L) (hq : q ≤ L) :
    (changing (cube q w)).card ≤ 4 * D * q ^ (D - 1) := by
  have hs : changing (cube q w) ⊆ Finset.univ.biUnion (wall q w) := by
    intro x hx
    obtain ⟨y, hxy, hne⟩ := (Finset.mem_filter.mp hx).2
    by_cases hx : x ∈ cube q w
    · have hy : y ∉ cube q w := fun h => hne (by simp [h, hx])
      obtain ⟨j, hj, _⟩ := crossing hq hx hy hxy
      exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hj⟩
    · have hy : y ∈ cube q w := by by_contra h; exact hne (by simp [h, hx])
      obtain ⟨j, _, hj⟩ := crossing hq hy hx hxy.symm
      exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hj⟩
  refine (Finset.card_le_card hs).trans (Finset.card_biUnion_le.trans ?_)
  calc
    _ ≤ ∑ _j : Fin D, 4 * q ^ (D - 1) :=
      Finset.sum_le_sum fun j _ => wall_card q w j
    _ = _ := by simp [mul_comm, mul_left_comm]

theorem changing_cell (z : Space d) (hq : q ∣ L) :
    (changing (sitesIn (d := d) (L := L) (cell L z q))).card ≤
      4 * d.toNat * q ^ (d.toNat - 1) := by
  have h := Nat.le_of_dvd (NeZero.pos L) hq
  rw [sites_eq_cube z h]
  exact changing_card _ h

end Sites

section Conjugation
open RoundDrop (stretch power surfaceScale)

variable {d : Dim} {U ζ C : ℝ} {L h q : ℕ} [NeZero L] {Z : Finset (Space d)}

def changeNorm {ι : Type} [Fintype ι] (Y : Fiber ι ≃ₗᵢ[ℂ] Fiber ι) (a : ι → ℝ) :=
  ‖(rot Y).comp ((diagOp a).comp (rot Y.symm)) - diagOp a‖

theorem motion_eq_changeNorm {ι : Type} [Fintype ι]
    (Y : Fiber ι ≃ₗᵢ[ℂ] Fiber ι) (a : ι → ℝ) :
    motion (rot Y) a = changeNorm Y a := by
  let A := (rot Y).comp (diagOp a) - (diagOp a).comp (rot Y)
  let B := (rot Y).comp ((diagOp a).comp (rot Y.symm)) - diagOp a
  have he (x : Fiber ι) : A x = B (Y x) := by
    change Y (diagOp a x) - diagOp a (Y x) =
      Y (diagOp a (Y.symm (Y x))) - diagOp a (Y x)
    rw [Y.symm_apply_apply]
  change ‖A‖ = ‖B‖
  apply le_antisymm
  · refine A.opNorm_le_bound (norm_nonneg _) fun x => ?_
    rw [he]
    exact (B.le_opNorm (Y x)).trans (by rw [Y.norm_map])
  · refine B.opNorm_le_bound (norm_nonneg _) fun x => ?_
    have ht := A.le_opNorm (Y.symm x)
    rwa [he, Y.apply_symm_apply, Y.symm.norm_map] at ht

/-- The sharp-indicator instance of the external rotation estimate
[N, (2.2)]. Counts are signed missing electrons on the full Fock space. -/
def ChargeControl (d : Dim) (L : ℕ) [NeZero L] (U C : ℝ)
    (Y : Vec d L ≃ₗᵢ[ℂ] Vec d L) : Prop :=
  ∀ S : SetOfSites d L, changeNorm Y (missing (d := d) S) ≤ C / U * (changing S).card

lemma polaron_bound (d : Dim) (hU : 4 ≤ U) :
    polaronR d U ^ (d.toNat - 1) ≤ U / 4 := by
  have hu : 0 < U := by linarith
  have hJ : 0 < 4 / U := by positivity
  have hJ' : 4 / U ≤ 1 := by rwa [div_le_iff₀ hu, one_mul]
  rw [polaronR, exchangeJ, ← Real.rpow_mul_natCast hJ.le,
    show U / 4 = (4 / U) ^ (-1 : ℝ) by rw [Real.rpow_neg_one, inv_div]]
  exact Real.rpow_le_rpow_of_exponent_ge hJ hJ'
    (by cases d <;> norm_num [Dim.toNat, Dim.toReal])

lemma side_surface (hg : OneDrop.Grid d U h L ζ q Z)
    (hU : 4 ≤ U) (hζ : ζ ≤ 1) :
    (q : ℝ) ^ (d.toNat - 1) ≤ 4 * surfaceScale d h * (U / 4) := by
  have hu : 0 < U := by linarith
  have hr := HubbardSurface.polaronR_pos d hu
  have hs : 0 ≤ stretch d h := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hp : stretch d h ^ (d.toNat - 1) = surfaceScale d h := by
    rw [stretch, ← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
    unfold surfaceScale power
    congr 1
    cases d <;> norm_num [Dim.toReal, Dim.toNat]
  have hq : (q : ℝ) ≤ 2 * (stretch d h * polaronR d U) :=
    hg.2.2.1.2.trans (mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hs hr.le))
  refine (pow_le_pow_left₀ (Nat.cast_nonneg _) hq (d.toNat - 1)).trans ?_
  rw [mul_pow, mul_pow, hp, ← mul_assoc]
  have hp0 : 0 ≤ surfaceScale d h := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have h2 : (2 : ℝ) ^ (d.toNat - 1) ≤ 4 := by cases d <;> norm_num [Dim.toNat]
  exact mul_le_mul (mul_le_mul_of_nonneg_right h2 hp0) (polaron_bound d hU)
    (pow_nonneg hr.le _) (by positivity)

theorem cell_motion (hg : OneDrop.Grid d U h L ζ q Z)
    (hU : 4 ≤ U) (hζ : ζ ≤ 1) (hC : 0 ≤ C)
    {Y : Vec d L ≃ₗᵢ[ℂ] Vec d L} (hy : ChargeControl d L U C Y) (z : Space d) :
    motion (rot Y) (charge d L q z) ≤ (4 * d.toNat * C) * surfaceScale d h := by
  have hu : 0 < U := by linarith
  let S := sitesIn (d := d) (L := L) (cell L z q)
  have hs : ((changing S).card : ℝ) ≤ 4 * d.toNat * (q : ℝ) ^ (d.toNat - 1) := by
    exact_mod_cast changing_cell z hg.2.1
  rw [motion_eq_changeNorm]
  refine (hy S).trans ?_
  calc
    _ ≤ C / U * (4 * d.toNat * (4 * surfaceScale d h * (U / 4))) :=
      mul_le_mul_of_nonneg_left
        (hs.trans (mul_le_mul_of_nonneg_left (side_surface hg hU hζ) (by positivity)))
        (by positivity)
    _ = _ := by field_simp


/-- Same formula as ExactHubbard.variationSet. -/
def variations (d : Dim) (L : ℕ) [NeZero L] (g : V d L → ℝ) :=
  Finset.univ.filter fun x => ∃ y, (torusGraph d.toNat L).Adj x y ∧ g y ≠ g x

/-- Adapter for FromZero.sharp_signed and FromZero.signed_commutator.
The latter is specialized only to the indicator, with edge bound one.
No circuit existence or choice of the Step 3 rotation is assumed here. -/
theorem chargeControl_of_signed {Y : Vec d L ≃ₗᵢ[ℂ] Vec d L}
    (a : (V d L → ℝ) → Config d L → ℝ)
    (ha : ∀ S : SetOfSites d L, ∀ X, missing (d := d) S X =
      a (fun x => if x ∈ S then 1 else 0) X)
    (hb : ∀ (g : V d L → ℝ) (Δ : ℝ), 0 ≤ Δ → (∀ x, g x ∈ Set.Icc (0 : ℝ) 1) →
      (∀ x y, (torusGraph d.toNat L).Adj x y → |g x - g y| ≤ Δ) →
      ∀ x : Vec d L, ‖Y (diagOp (a g) x) - diagOp (a g) (Y x)‖ ≤
        C / U * Δ * (variations d L g).card * ‖x‖)
    (hC : 0 ≤ C) (hU : 0 ≤ U) : ChargeControl d L U C Y := by
  intro S
  let g : V d L → ℝ := fun x => if x ∈ S then 1 else 0
  have hg (x : V d L) : g x ∈ Set.Icc (0 : ℝ) 1 := by
    unfold g
    split <;> simp
  have hl (x y : V d L) (_ : (torusGraph d.toNat L).Adj x y) : |g x - g y| ≤ 1 := by
    rw [abs_sub_le_iff]
    constructor <;> linarith [(hg x).1, (hg x).2, (hg y).1, (hg y).2]
  have he : missing (d := d) S = a g := funext (ha S)
  rw [← motion_eq_changeNorm, he, motion]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
  have ht := hb g 1 zero_le_one hg hl x
  rw [mul_one] at ht
  exact ht

/-- Version with the local estimate [N, (2.2)] as input. Neither the
probability of Step 3 nor this estimate has to hold for other rotations. -/
theorem step_four_local (d : Dim) (hζ : ζ ∈ Set.Ioc (0 : ℝ) 1) (hC : 0 < C) :
    ∃ h₀ : ℕ, 0 < h₀ ∧ ∀ h ≥ h₀, ∀ U : ℝ, 4 ≤ U →
      ∀ L : ℕ, ∀ [NeZero L], sizeCap d U h L →
      ∀ q Z, OneDrop.Grid d U h L ζ q Z →
      ∀ Y : Vec d L ≃ₗᵢ[ℂ] Vec d L, ChargeControl d L U C Y →
      ∀ g : Vec d L, ‖g‖ = 1 →
        1 - ζ / 4 ≤ probability d L (fun X => ‖Y g X‖ ^ 2) (Good d U h L (ζ / 4) q Z) →
        1 - ζ ≤ probability d L (fun X => ‖g X‖ ^ 2) (Good d U h L ζ q Z) := by
  have hd : 0 < d.toNat := by cases d <;> decide
  obtain ⟨m, hm, ha⟩ := step_four d hζ (show 0 < 4 * (d.toNat : ℝ) * C by positivity)
  refine ⟨m, hm, ?_⟩
  intro h hh U hu L inst hcap q Z hg Y hy g hn hf
  exact ha h hh U (by linarith) L hcap q Z hg Y
    (fun z _ => cell_motion hg hu hζ.2 hC.le hy z) g hn hf

/-- The two remaining estimates for the local version of Step 4. -/
def LocalAt (d : Dim) (ζ ε C U : ℝ) (h L : ℕ) [NeZero L] : Prop :=
  sizeCap d U h L → ∀ g ∈ sectorH d L h, ‖g‖ = 1 →
    (⟪g, hamiltonian d U L g⟫_ℂ).re ≤ energy d U h L + ε * price d U h →
    ∀ q Z, OneDrop.Grid d U h L ζ q Z →
      ∃ Y : Vec d L ≃ₗᵢ[ℂ] Vec d L, ChargeControl d L U C Y ∧
        1 - ζ / 4 ≤ probability d L (fun X => ‖Y g X‖ ^ 2) (Good d U h L (ζ / 4) q Z)

def LocalLaw (d : Dim) : Prop :=
  ∀ ζ ∈ Set.Ioc (0 : ℝ) 1, ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧
    large d admissibleSide (LocalAt d ζ ε C)

theorem place_of_local (hr : LocalLaw d) : PlaceLaw d := by
  apply place_of_rotated
  intro ζ hζ
  obtain ⟨ε, C, hε, hC, U₀, hu, k, hk, D, hD, ha⟩ := hr ζ hζ
  have hd : 0 < d.toNat := by cases d <;> decide
  refine ⟨ε, 4 * d.toNat * C, hε, by positivity, max U₀ 4,
    lt_max_of_lt_left hu, k, hk, D, hD, ?_⟩
  intro U hU h hh L inst hL hn hside hcap g hsec hg he q Z hgrid
  obtain ⟨Y, hc, hf⟩ := ha U ((le_max_left _ _).trans hU) h hh L hL hn hside
    hcap g hsec hg he q Z hgrid
  exact ⟨Y, fun z _ => cell_motion hgrid ((le_max_right _ _).trans hU) hζ.2 hC.le hc z, hf⟩

end Conjugation

#print axioms simultaneous
#print axioms transfer
#print axioms grid_count
#print axioms ball_net
#print axioms budget_limit
#print axioms transfer_of_budget
#print axioms step_four
#print axioms place_of_rotated

#print axioms sites_eq_cube
#print axioms changing_cell
#print axioms cell_motion
#print axioms motion_eq_changeNorm
#print axioms chargeControl_of_signed
#print axioms step_four_local
#print axioms place_of_local
end OneDrop.MarkCharge
