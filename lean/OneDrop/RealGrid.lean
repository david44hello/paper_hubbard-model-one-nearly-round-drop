-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.MainClaims
public import Mathlib

@[expose] public section
noncomputable section

namespace OneDrop.RealGrid
open HubbardCoexistence
open HubbardRegion (Torus Space periodic)
open scoped Classical

variable {d : Dim} {L q : ℕ} [NeZero L]

/-- Represent a point in the half-open fundamental cube based at `a`. -/
def liftIco (a : Space d) (x : Torus d (period L)) : Space d :=
  WithLp.toLp 2 fun i => AddCircle.liftIco (period L).val (a i) id (x i)

theorem liftIco_mem (a : Space d) (x : Torus d (period L)) (i : Fin d.toNat) :
    liftIco a x i ∈ Set.Ico (a i) (a i + L) :=
  ((AddCircle.equivIco (period L).val (a i)) (x i)).property

theorem cover_liftIco (a : Space d) (x : Torus d (period L)) :
    (periodic d (period L)).cover (liftIco a x) = x := by
  funext i
  exact (AddCircle.equivIco (period L).val (a i)).left_inv (x i)

theorem liftIco_cover (a y : Space d) (hy : ∀ i, y i ∈ Set.Ico (a i) (a i + L)) :
    liftIco a ((periodic d (period L)).cover y) = y := by
  ext i
  change ((AddCircle.equivIco (period L).val (a i)) (y i)).val = y i
  exact AddCircle.equivIco_coe_of_mem (hy i)

/-- All choices of one interval along each coordinate. -/
abbrev Index (d : Dim) (L q : ℕ) := Fin d.toNat → Fin (L / q)

/-- Lower vertex of a cube in the grid translated by `a`. -/
def corner (L q : ℕ) (a : Space d) (k : Index d L q) : Space d :=
  WithLp.toLp 2 fun i => a i + ((k i).val : ℝ) * q

def cartesian (L q : ℕ) (a : Space d) : Finset (Space d) :=
  Finset.univ.image (corner L q a)

private theorem side_pos (hd : q ∣ L) : 0 < (q : ℝ) :=
  Nat.cast_pos.mpr (Nat.pos_of_dvd_of_pos hd (NeZero.pos L))

omit [NeZero L] in
private theorem total_width (hd : q ∣ L) : ((L / q : ℕ) : ℝ) * q = L := by
  exact_mod_cast Nat.div_mul_cancel hd

/-- Every box of the grid lies in the chosen fundamental cube, even the
last box in each coordinate, whose upper face is excluded. -/
theorem interval_subset (hd : q ∣ L) (a : Space d) (k : Index d L q) (i : Fin d.toNat) :
    Set.Ico (corner L q a k i) (corner L q a k i + q) ⊆ Set.Ico (a i) (a i + L) := by
  apply Set.Ico_subset_Ico
  · exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  · have hk : ((k i).val : ℝ) + 1 ≤ ((L / q : ℕ) : ℝ) := by
      exact_mod_cast (show (k i).val + 1 ≤ L / q from (k i).isLt)
    change a i + ((k i).val : ℝ) * q + q ≤ a i + L
    have hw := mul_le_mul_of_nonneg_right hk (side_pos hd).le
    rw [total_width hd, add_mul, one_mul] at hw
    rw [add_assoc]
    exact add_le_add_right hw _

/-- In each coordinate take the floor of the distance from the origin
of the fundamental cube in units of the mesh width. -/
def index (hd : q ∣ L) (a : Space d) (x : Torus d (period L)) : Index d L q :=
  fun i => ⟨⌊(liftIco a x i - a i) / q⌋₊, by
    have hx := liftIco_mem a x i
    have hq := side_pos hd
    rw [Nat.floor_lt (div_nonneg (sub_nonneg.mpr hx.1) hq.le), div_lt_iff₀ hq, total_width hd]
    linarith only [hx.2]⟩

theorem index_eq_iff (hd : q ∣ L) (a : Space d) (x : Torus d (period L))
    (k : Index d L q) (i : Fin d.toNat) :
    index hd a x i = k i ↔
      liftIco a x i ∈ Set.Ico (corner L q a k i) (corner L q a k i + q) := by
  have hq := side_pos hd
  have hx := (liftIco_mem a x i).1
  rw [Fin.ext_iff]
  change ⌊(liftIco a x i - a i) / q⌋₊ = (k i).val ↔
    liftIco a x i ∈ Set.Ico (a i + ((k i).val : ℝ) * q) (a i + ((k i).val : ℝ) * q + q)
  rw [Nat.floor_eq_iff (div_nonneg (sub_nonneg.mpr hx) hq.le), le_div_iff₀ hq,
    div_lt_iff₀ hq, add_mul, one_mul, Set.mem_Ico]
  rw [le_sub_iff_add_le', sub_lt_iff_lt_add', add_assoc]

/-- Exact cell membership on the quotient, including points on faces. -/
theorem mem_cell_iff (hd : q ∣ L) (a : Space d) (x : Torus d (period L)) (k : Index d L q) :
    x ∈ cell L (corner L q a k) q ↔ index hd a x = k := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    have hrep := liftIco_cover (L := L) a y (fun i => interval_subset hd a k i (hy i))
    funext i
    rw [index_eq_iff hd a _ k i, hrep]
    exact hy i
  · intro hk
    refine ⟨liftIco a x, ?_, cover_liftIco a x⟩
    exact fun i => (index_eq_iff hd a x k i).mp (congrFun hk i)

/-- The projected lower vertex lies in its own cube. In particular every
index occurs, even for a translate that crosses the seam at zero. -/
theorem index_corner (hd : q ∣ L) (a : Space d) (k : Index d L q) :
    index hd a ((periodic d (period L)).cover (corner L q a k)) = k := by
  apply (mem_cell_iff hd a _ k).mp
  exact ⟨corner L q a k, fun _ => ⟨le_rfl, lt_add_of_pos_right _ (side_pos hd)⟩, rfl⟩

/-- There are exactly `L / q` distinct choices along each axis. -/
theorem card_cartesian (hd : q ∣ L) (a : Space d) :
    (cartesian L q a).card = (L / q) ^ d.toNat := by
  have hleft : Function.LeftInverse (fun z => index hd a ((periodic d (period L)).cover z))
      (corner L q a) := index_corner hd a
  rw [cartesian, Finset.card_image_of_injective _ hleft.injective, Finset.card_univ]
  simp only [Index, Fintype.card_fun, Fintype.card_fin]

/-- The partition needs only divisibility. Positivity of the mesh follows
from divisibility and the nonzero torus side. -/
theorem partition (hd : q ∣ L) (a : Space d) (x : Torus d (period L)) :
    ∃! z, z ∈ cartesian L q a ∧ x ∈ cell L z q := by
  refine ⟨corner L q a (index hd a x), ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _),
    (mem_cell_iff hd a x _).mpr rfl⟩, ?_⟩
  rintro z ⟨hz, hx⟩
  obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hz
  exact congrArg (corner L q a) ((mem_cell_iff hd a x k).mp hx).symm

/-- Every translated Cartesian grid is admissible at the prescribed scale. -/
theorem grid_cartesian (d : Dim) (L h : ℕ) [NeZero L] (U ζ : ℝ) (q : ℕ)
    (hq : dyadic q) (hd : q ∣ L)
    (hb : (q : ℝ) ∈ Set.Icc (ζ * length d U h) (2 * ζ * length d U h)) (a : Space d) :
    Grid d U h L ζ q (cartesian L q a) :=
  ⟨hq, hd, hb, partition hd a⟩

/-- The zero translate witnesses non-vacuity for each allowed side. -/
theorem exists_grid (d : Dim) (L h : ℕ) [NeZero L] (U ζ : ℝ) (q : ℕ)
    (hq : dyadic q) (hd : q ∣ L)
    (hlo : ζ * length d U h ≤ q) (hhi : (q : ℝ) ≤ 2 * ζ * length d U h) :
    ∃ Z, Grid d U h L ζ q Z :=
  ⟨cartesian L q (0 : Space d), grid_cartesian d L h U ζ q hq hd ⟨hlo, hhi⟩ 0⟩

#print axioms mem_cell_iff
#print axioms card_cartesian
#print axioms partition
#print axioms grid_cartesian
#print axioms exists_grid

end OneDrop.RealGrid
