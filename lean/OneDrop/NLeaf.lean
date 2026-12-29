-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.Margins
public import OneDrop.MarkSteps

/-!
# Theorem 5.6, Step 2. Full blocks of a leaf of the reading procedure

The index set depends only on the leaf. Its blocks partition the full
base cells, including those never read individually. On the support of
the amplitude each block supplies its own lower bound for the real marks.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OneDrop.NLeaf
open HubbardCoexistence HubbardFerro FixedU HubbardSurface
open WeakExchange WeakExchange.Whitney ExactHubbard FromZero FromZero.Labels
open scoped Classical

variable {d : Dim} {L : ℕ} [NeZero L] (G : Layout d L) {s : G.Record}
  {U b c₅ : ℝ} {X : Occupation d L}

/-- All full labels whose children were never read. At level zero this
includes every read full cube. -/
def terminals (s : G.Record) : Finset (ℕ × V d L) :=
  ((Finset.range (G.k + 1)) ×ˢ (Finset.univ : Finset (V d L))).filter fun t =>
    t.2 ∈ G.centers t.1 ∧ G.tag s t.1 t.2 = .full ∧ ¬ G.expanded s t.1 t.2

def baseCells (t : ℕ × V d L) := G.baseSet t.1 t.2
def block (t : ℕ × V d L) := cube (G.sideAt t.1) t.2
def weight (t : ℕ × V d L) := G.χsq t.1 t.2

theorem mem_terminals {t : ℕ × V d L} :
    t ∈ terminals G s ↔ t.1 ≤ G.k ∧ t.2 ∈ G.centers t.1 ∧
      G.tag s t.1 t.2 = .full ∧ ¬ G.expanded s t.1 t.2 := by
  simp [terminals]

private lemma inner_corner {q m : ℕ} (hq : 0 < q) (hd : q ∣ m) (hm : m ∣ L)
    {a x : V d L} (ha : a ∈ corners d L m) (hx : x ∈ cube m a) :
    cornerOf q x ∈ cube m a := by
  let z := cornerOf q x
  have hz : z ∈ corners d L q := cornerOf_mem_corners x
  have hp := cube_sub_cube_cornerOf hq hd hm hz (mem_cube_cornerOf hq x)
  have he := (eq_cornerOf_of_mem_cube hm ha hx).trans
    (eq_cornerOf_of_mem_cube hm (cornerOf_mem_corners z) hp).symm
  rw [he]
  exact mem_cube_cornerOf (Nat.pos_of_dvd_of_pos hm (NeZero.pos L)) z

/-! ### No read descendant of a terminal block

The reading history is needed here. The sibling property alone only
propagates a read label horizontally. -/

private lemma expanded_read (hs : s ∈ leaves G) {i : ℕ} (hi : i ≤ G.k)
    {a : V d L} (ha : a ∈ G.centers i) (he : G.expanded s i a) :
    G.tag s i a ≠ .none := by
  obtain ⟨hp,y,_,hy,hr⟩ := he
  have hle : i - 1 ≤ G.k := by omega
  rw [Layout.tag, dite_eq_left hle] at hr
  rw [Layout.tag, dite_eq_left hi]
  obtain ⟨t,ht,hpath⟩ := (Finset.mem_filter.mp hs).2.1
  clear hs
  revert hr
  induction hpath with
  | refl =>
    intro hr
    have h := ht ⟨i-1,Nat.lt_succ_of_le hle⟩ y
    split at h
    · rename_i hmem
      have : i - 1 = G.k := hmem.1
      omega
    · exact (hr h).elim
  | tail _ step ih =>
    intro hr
    obtain ⟨j,c,hd,_,hA⟩ := step
    have h := hA ⟨i,Nat.lt_succ_of_le hi⟩ a
    split at h
    · exact not_none h.2
    rw [h]
    have hchild := hA ⟨i-1,Nat.lt_succ_of_le hle⟩ y
    split at hchild
    · rename_i hmem
      have hj : 0 < j := hd.1.2.1
      have hji : j = i := by
        have : i - 1 = j - 1 := hmem.1
        omega
      subst j
      have hc : c ∈ G.centers i := hd.1.2.2.1
      have hyc := (Finset.mem_inter.mp hmem.2).2
      have hca := (eq_cornerOf_of_mem_cube (level_dvd G hi) hc hyc).trans
        (eq_cornerOf_of_mem_cube (level_dvd G hi) ha hy).symm
      rw [← hca]
      simpa only [Layout.tag, dite_eq_left hi] using hd.1.2.2.2.1
    · apply ih
      rwa [hchild] at hr

private lemma ancestor_expanded (hs : s ∈ leaves G) {x : V d L} {i j : ℕ}
    (hj : j ≤ G.k) (hij : i < j)
    (hr : G.tag s i (cornerOf (G.sideAt i) x) ≠ .none) :
    G.expanded s j (cornerOf (G.sideAt j) x) := by
  induction j with
  | zero => omega
  | succ j ih =>
    have hmem := inner_corner (side_pos G j) (side_dvd G (Nat.le_succ j))
      (level_dvd G hj) (cornerOf_mem_corners x) (mem_cube_cornerOf (side_pos G _) x)
    refine ⟨Nat.succ_pos _,cornerOf (G.sideAt j) x,cornerOf_mem_corners x,hmem,?_⟩
    rcases (Nat.le_of_lt_succ hij).eq_or_lt with h|h
    · subst i
      exact hr
    · exact expanded_read G hs (Nat.le_of_succ_le hj) (cornerOf_mem_corners x)
        (ih (Nat.le_of_succ_le hj) h)

theorem blocks_disjoint (hs : s ∈ leaves G) :
    (terminals G s : Set (ℕ × V d L)).PairwiseDisjoint (block G) := by
  rintro ⟨i,a⟩ ht ⟨j,c⟩ ht' hne
  obtain ⟨hi,ha,hf,he⟩ := (mem_terminals G).mp ht
  obtain ⟨hj,hc,hf',he'⟩ := (mem_terminals G).mp ht'
  refine Finset.disjoint_left.mpr fun x hx hx' => ?_
  have hai : a = cornerOf (G.sideAt i) x := eq_cornerOf_of_mem_cube (level_dvd G hi) ha hx
  have hcj : c = cornerOf (G.sideAt j) x := eq_cornerOf_of_mem_cube (level_dvd G hj) hc hx'
  subst a
  subst c
  rcases lt_trichotomy i j with h|h|h
  · exact he' (ancestor_expanded G hs (x := x) hj h (by simp [hf]))
  · subst j
    exact hne rfl
  · exact he (ancestor_expanded G hs (x := x) hi h (by simp [hf']))

private lemma base_mem {t : ℕ × V d L} (ht : t ∈ terminals G s)
    {z : V d L} (hz : z ∈ baseCells G t) :
    z ∈ corners d L G.q ∧ z ∈ block G t := by
  obtain ⟨hi,ha,_,_⟩ := (mem_terminals G).mp ht
  rw [baseCells, block_membership G hi ha] at hz
  exact Finset.mem_filter.mp hz

theorem base_disjoint (hs : s ∈ leaves G) :
    (terminals G s : Set (ℕ × V d L)).PairwiseDisjoint (baseCells G) := by
  intro t ht u hu hne
  refine Finset.disjoint_left.mpr fun z hz hz' => ?_
  exact Finset.disjoint_left.mp (blocks_disjoint G hs ht hu hne)
    (base_mem G ht hz).2 (base_mem G hu hz').2

/-! ### Descending from the top level covers the full cells -/

private lemma descend (hs : s ∈ leaves G) {x : V d L} (hx : x ∈ F G s)
    {i : ℕ} (hi : i ≤ G.k) {a : V d L} (ha : a ∈ G.centers i)
    (hr : G.tag s i a ≠ .none) (hxa : x ∈ G.baseSet i a) :
    ∃ t ∈ terminals G s, x ∈ baseCells G t := by
  induction i generalizing a with
  | zero =>
    rw [base_zero, Finset.mem_singleton] at hxa
    subst a
    have hf : G.tag s 0 x = .full := by
      rcases (tag_legal G hs hr).2.2 with h|h
      · exact h
      · exact ((Finset.mem_sdiff.mp hx).2
          ((in_cells G fine x).mpr ⟨ha,by simpa using h⟩)).elim
    refine ⟨(0,x),(mem_terminals G).mpr ⟨hi,ha,hf,fun he => ?_⟩,?_⟩
    · exact (Nat.lt_irrefl 0 he.1).elim
    · simp [baseCells, base_zero]
  | succ i ih =>
    by_cases he : G.expanded s (i+1) a
    · rw [block_membership G hi ha] at hxa
      obtain ⟨hc,hxa⟩ := Finset.mem_filter.mp hxa
      let y := cornerOf (G.sideAt i) x
      have hy : y ∈ G.centers i := cornerOf_mem_corners x
      have hya := inner_corner (side_pos G i) (side_dvd G (Nat.le_succ i))
        (level_dvd G hi) ha hxa
      refine ih (Nat.le_of_succ_le hi) hy (children_read G hs hi ha he y hy hya) ?_
      rw [block_membership G (Nat.le_of_succ_le hi) hy]
      exact Finset.mem_filter.mpr ⟨hc,mem_cube_cornerOf (side_pos G i) x⟩
    · have hf := (internal_full G hs hi ha hr he).1
      exact ⟨(i+1,a),(mem_terminals G).mpr ⟨hi,ha,hf,he⟩,hxa⟩

theorem base_cover (hs : s ∈ leaves G) :
    F G s = (terminals G s).biUnion (baseCells G) := by
  ext x
  rw [Finset.mem_biUnion]
  constructor
  · intro hx
    have hc := (Finset.mem_sdiff.mp hx).1
    rw [base_corners] at hc
    have ha : cornerOf (G.sideAt G.k) x ∈ G.centers G.k := cornerOf_mem_corners x
    refine descend G hs hx le_rfl ha (top_read G hs ha) ?_
    rw [block_membership G le_rfl ha]
    exact Finset.mem_filter.mpr ⟨hc,mem_cube_cornerOf (side_pos G _) x⟩
  · rintro ⟨⟨i,a⟩,ht,hx⟩
    obtain ⟨hi,ha,hf,he⟩ := (mem_terminals G).mp ht
    change x ∈ G.baseSet i a at hx
    cases i with
    | zero =>
      rw [base_zero, Finset.mem_singleton] at hx
      subst x
      refine Finset.mem_sdiff.mpr ⟨ha,fun hn => ?_⟩
      have h := ((in_cells G (s := s) fine a).mp hn).2
      simp [hf, fine] at h
    | succ i =>
      exact (internal_full G hs hi ha (by simp [hf]) he).2 hx

private lemma cell_subset {t : ℕ × V d L} (ht : t ∈ terminals G s)
    {z : V d L} (hz : z ∈ baseCells G t) : cube G.q z ⊆ block G t := by
  obtain ⟨hi,ha,_,_⟩ := (mem_terminals G).mp ht
  obtain ⟨hc,hz⟩ := base_mem G ht hz
  have hd : G.q ∣ G.sideAt t.1 := dvd_mul_left _ _
  exact (cube_subset_cube_iff hd (level_dvd G hi) ha hc).mpr hz

theorem site_cover (hs : s ∈ leaves G) :
    (F G s).biUnion (cube G.q) = (terminals G s).biUnion (block G) := by
  ext x
  rw [base_cover G hs, Finset.mem_biUnion, Finset.mem_biUnion]
  constructor
  · rintro ⟨z,hz,hx⟩
    obtain ⟨t,ht,hzt⟩ := Finset.mem_biUnion.mp hz
    exact ⟨t,ht,cell_subset G ht hzt hx⟩
  · rintro ⟨t,ht,hx⟩
    obtain ⟨hi,ha,_,_⟩ := (mem_terminals G).mp ht
    refine ⟨cornerOf G.q x,Finset.mem_biUnion.mpr ⟨t,ht,?_⟩,
      mem_cube_cornerOf G.grid.positive x⟩
    rw [baseCells, block_membership G hi ha]
    have hd : G.q ∣ G.sideAt t.1 := dvd_mul_left _ _
    exact Finset.mem_filter.mpr ⟨cornerOf_mem_corners x,
      inner_corner G.grid.positive hd (level_dvd G hi) ha hx⟩

/-! ### Cutoff weights and individual mark counts -/

theorem weight_sum (hs : s ∈ leaves G) (y : V d L) :
    ∑ t ∈ terminals G s, weight G t y = ∑ z ∈ F G s, G.grid.χ z y ^ 2 := by
  rw [base_cover G hs, Finset.sum_biUnion (base_disjoint G hs)]
  rfl

theorem weight_support {t : ℕ × V d L} (ht : t ∈ terminals G s)
    {y : V d L} (hw : weight G t y ≠ 0) :
    ∃ x ∈ block G t, torusMaxDist y x ≤ G.q / 4 := by
  by_contra h
  apply hw
  refine Finset.sum_eq_zero fun z hz => ?_
  by_cases hχ : G.grid.χ z y = 0
  · simp [hχ]
  obtain ⟨x,hx,hd⟩ := G.grid.support z (base_mem G ht hz).1 y hχ
  exact (h ⟨x,cell_subset G ht hz hx,by omega⟩).elim

/-- Every full factor, including one at level zero, forces the sharp
lower bound. The factor acts on the count normalized by the block volume
in units of the polaron radius. -/
theorem full_lower (hu : 0 < U) (hb : b ∈ Set.Ioo (0 : ℝ) (1/8))
    (hX : amp G U b c₅ s X ≠ 0) {i : ℕ} (hi : i ≤ G.k)
    {a : V d L} (ha : a ∈ G.centers i) (hf : G.tag s i a = .full) :
    (1 - 2*b) * MarkCharge.density d U * (cube (G.sideAt i) a).card ≤ n G X i a := by
  have he := factor_ne_zero G hX hi ha
  rw [hf] at he
  have hw := (full_angle_window G (U := U) (c₅ := c₅) (i := i)
    (v := u G U X i a) hb he).1
  have hm : Layout.margin b i ≤ 2*b :=
    mul_le_mul_of_nonneg_right (sub_le_self _ (by positivity)) hb.1.le
  have hp : 0 < G.scale U i := div_pos (Nat.cast_pos.mpr (side_pos G i))
    (HubbardSurface.polaronR_pos d hu)
  have hvol := mul_pos (Sec1.rhoStarConst_pos d) (pow_pos hp d.toNat)
  have hn : (1 - 2*b) * (rhoStarConst d * G.scale U i ^ d.toNat) ≤ n G X i a :=
    (le_div_iff₀ hvol).mp ((sub_le_sub_left hm 1).trans hw)
  refine le_trans (le_of_eq ?_) hn
  rw [Whitney.cube_card (d := d) (Nat.le_of_dvd (NeZero.pos L) (level_dvd G hi)),
    Nat.cast_pow, MarkCharge.density, Layout.scale, div_pow]
  ring

/-- A configuration on the support of the leaf has a concrete block
witness. The sector constraint is needed only to identify the total. -/
theorem blocks (hu : 0 < U) (hb : b ∈ Set.Ioo (0 : ℝ) (1/8))
    (hs : s ∈ leaves G) (hX : amp G U b c₅ s X ≠ 0) :
    Transport.Blocks (terminals G s) (block G) (weight G)
      ((F G s).biUnion (cube G.q))
      (FromZero.Match.markProb (FromZero.Match.bare (d := d)) (FromZero.defects (d := d) X))
      ((1 - 2*b) * MarkCharge.density d U) (G.sideAt G.k - 1) (G.q / 4) := by
  refine ⟨site_cover G hs, ?_, fun _ ht _ hw => weight_support G ht hw,
    fun _ _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _, ?_, ?_, ?_, ?_⟩
  · intro t ht x hx y hy
    have hi := ((mem_terminals G).mp ht).1
    have hle := Nat.le_of_dvd (side_pos G G.k) (side_dvd G hi)
    exact (Transport.cube_diameter (d := d) hx hy).trans (Nat.sub_le_sub_right hle _)
  · intro y
    have hsub : F G s ⊆ corners d L G.q :=
      Finset.sdiff_subset.trans (base_corners G).subset
    rw [weight_sum G hs, ← G.grid.partition y]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)
  · intro y
    unfold FromZero.Match.markProb
    apply bare_mean_nonnegative (d := d) (L := L)
    intro π
    unfold FromZero.Match.ind
    split <;> simp
  · exact mul_nonneg (by linarith only [hb.2])
      (div_nonneg (Sec1.rhoStarConst_pos d).le
        (pow_nonneg (HubbardSurface.polaronR_pos d hu).le _))
  · intro t ht
    obtain ⟨hi,ha,hf,_⟩ := (mem_terminals G).mp ht
    exact full_lower G hu hb hX hi ha hf

/-- Apply the top-level size bound from the compatible layout. The support
radius costs at most one quarter of the top side. -/
theorem covered {h : ℕ} {K : ℝ} (hu : 0 < U) (hb : b ∈ Set.Ioo (0 : ℝ) (1/8))
    (hs : s ∈ leaves G) (hX : amp G U b c₅ s X ≠ 0)
    (hh : h ≤ torusSites d L) (hcard : X.card = torusSites d L - h)
    (htop : G.scale U G.k ≤ K * (1 + Real.log h) ^ 100) :
    MarkSteps.Covered d U h L b (5/4 * K) ((F G s).biUnion (cube G.q))
      (FromZero.Match.markProb (FromZero.Match.bare (d := d)) (FromZero.defects (d := d) X)) := by
  refine ⟨real_hole_total (d := d) (X := X) hh hcard, ℕ × V d L, terminals G s, block G,
    weight G, G.sideAt G.k - 1, G.q / 4, ?_, blocks G hu hb hs hX⟩
  have hr := HubbardSurface.polaronR_pos d hu
  have hq : G.q ≤ G.sideAt G.k := Nat.le_mul_of_pos_left _ (G.positive _)
  have hp := side_pos G G.k
  have hbound : (4 : ℝ) * (((G.sideAt G.k - 1 + G.q / 4 : ℕ) : ℝ) + 1)
      ≤ 5 * (G.sideAt G.k : ℝ) := by
    exact_mod_cast (show 4 * (G.sideAt G.k - 1 + G.q / 4 + 1) ≤ 5 * G.sideAt G.k by omega)
  calc
    _ ≤ (5/4 : ℝ) * G.scale U G.k := by
      rw [Layout.scale, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by linarith only [hbound]) hr.le
    _ ≤ (5/4) * (K * (1 + Real.log h) ^ 100) :=
      mul_le_mul_of_nonneg_left htop (by norm_num)
    _ = _ := (mul_assoc _ _ _).symm

#print axioms blocks_disjoint
#print axioms base_disjoint
#print axioms base_cover
#print axioms site_cover
#print axioms weight_sum
#print axioms weight_support
#print axioms full_lower
#print axioms blocks
#print axioms covered

end OneDrop.NLeaf
