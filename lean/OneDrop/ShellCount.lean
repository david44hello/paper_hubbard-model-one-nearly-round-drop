-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.ShellBox
public import OneDrop.GridPerimeter
public import OneDrop.ScaleTransfer
import all OneDrop.GridPerimeter
import all OneDrop.PolyCover
import all OneDrop.CellRiemann

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OneDrop.Shell

open Filter Topology MeasureTheory HubbardCoexistence OneDrop.Transfer
open HubbardRegion (Space Lattice)
open scoped Classical ENNReal

variable {d : Dim} {c t R : ℝ}

namespace ShellCount

/-- The loss for a translation is at most the volume of the entire grid union. -/
private lemma grid_finite (hc : 0 < c) (b : Space d) (K : Finset (Lattice d)) :
    OptimalBalls.perimeter (Cut.gridUnion d c b K) ≠ ⊤ := by
  have hv : volume (Cut.gridUnion d c b K) ≠ ⊤ :=
    (Cut.isCompact_gridUnion c b K).measure_lt_top.ne
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (PolyCover.perimeter_le hc b K (M := volume.real (Cut.gridUnion d c b K))
      fun _ => measureReal_mono Set.sdiff_subset hv)

private def left (b : Space d) (c : ℝ) (k : Lattice d) (j : Fin d.toNat) : ℝ :=
  b j + c * (k j : ℝ)

/-- The sampled point is the lower corner of its lattice cell. Therefore the
collar lies above the face in either orientation. Allow room for displacement
by one mesh width in every tangential coordinate. -/
private def collar (b : Space d) (c t : ℝ) (i : Fin d.toNat) (s : ℤ)
    (k : Lattice d) : Set (Space d) :=
  PolyCover.strip (WithLp.toLp 2 fun j =>
    if j = i ∧ s = 1 then left b c k j + c else left b c k j) (2 * c) t i 0

private lemma mem_collar {b y : Space d} {i : Fin d.toNat} {s : ℤ} {k : Lattice d}
    (htan : ∀ j, y j ∈ Set.Icc (left b c k j) (left b c k j + 2 * c))
    (hn : let l := if s = 1 then left b c k i + c else left b c k i
          y i ∈ Set.Icc l (l + t)) :
    y ∈ collar b c t i s k := by
  intro j
  by_cases h : j = i
  · subst j
    simpa using hn
  · simpa [h] using htan j

private lemma collar_volume (hc : 0 < c) (ht : 0 < t) (b : Space d)
    (i : Fin d.toNat) (s : ℤ) (k : Lattice d) :
    volume (collar b c t i s k) = ENNReal.ofReal (t * (2 * c) ^ (d.toNat - 1)) := by
  have hv : volume.real (collar b c t i s k) = t * (2 * c) ^ (d.toNat - 1) :=
    PolyCover.strip_volume (by positivity) ht _ i _
  have hf : volume (collar b c t i s k) ≠ ⊤ := by
    intro h
    rw [measureReal_def, h, ENNReal.toReal_top] at hv
    exact (by positivity : 0 < t * (2 * c) ^ (d.toNat - 1)).ne hv
  rw [← hv, measureReal_def, ENNReal.ofReal_toReal hf]

private def directions (d : Dim) : Finset (Fin d.toNat × ℤ) :=
  Finset.univ ×ˢ ({1, -1} : Finset ℤ)

private def boundaryCover (b : Space d) (c t : ℝ) (K : Finset (Lattice d)) :
    Set (Space d) :=
  ⋃ p ∈ directions d, ⋃ k ∈ Cut.edgeCells K p.1 p.2, collar b c t p.1 p.2 k

variable {b x y z : Space d} {K : Finset (Lattice d)}

/-- A single coordinate step leaving the union crosses an exposed face.
The step can reach the next closed cell even when it starts on a corner. -/
private lemma step_exit (htc : t ≤ c) (i : Fin d.toNat)
    (hx : ∀ j, x j ≤ y j ∧ y j ≤ x j + t)
    (hz : ∀ j, z j ≤ y j ∧ y j ≤ z j + t)
    (he : ∀ j, j ≠ i → z j = x j)
    (hin : x ∈ Cut.gridUnion d c b K) (hout : z ∉ Cut.gridUnion d c b K) :
    y ∈ boundaryCover b c t K := by
  obtain ⟨k, hk, hbox⟩ := hin
  have htan (j) : y j ∈ Set.Icc (left b c k j) (left b c k j + 2 * c) := by
    have hj : x j ∈ Set.Icc (left b c k j) (left b c k j + c) := hbox j
    exact ⟨hj.1.trans (hx j).1, by linarith only [hj.2, (hx j).2, htc]⟩
  let l := left b c k i
  have hexit : z i ∉ Set.Icc l (l + c) := by
    intro hi
    refine hout ⟨k, hk, fun j => ?_⟩
    by_cases h : j = i
    · subst j
      exact hi
    · rw [he j h]
      exact hbox j
  have cross (s : ℤ) (hs : s = 1 ∨ s = -1)
      (hnext : z i ∈ Set.Icc (l + c * s) (l + c * s + c))
      (hn : let u := if s = 1 then l + c else l
            y i ∈ Set.Icc u (u + t)) : y ∈ boundaryCover b c t K := by
    have hmiss : k + Pi.single i s ∉ K := by
      intro h
      refine hout ⟨_, h, fun j => ?_⟩
      by_cases hj : j = i
      · subst j
        simpa only [l, left, Pi.add_apply, Pi.single_eq_same, Int.cast_add, mul_add,
          add_assoc] using hnext
      · simpa only [he j hj, Pi.add_apply, Pi.single_eq_of_ne hj, add_zero] using hbox j
    exact Set.mem_iUnion₂.mpr ⟨(i, s), by simpa [directions] using hs,
      Set.mem_iUnion₂.mpr ⟨k, Finset.mem_filter.mpr ⟨hk, hmiss⟩, mem_collar htan hn⟩⟩
  have hi : x i ∈ Set.Icc l (l + c) := hbox i
  by_cases hl : z i < l
  · refine cross (-1) (Or.inr rfl) ?_ ?_ <;> norm_num <;> constructor <;>
      linarith only [hi.1, hl, (hx i).1, (hz i).2, htc]
  · have hu : l + c < z i := lt_of_not_ge fun h => hexit ⟨le_of_not_gt hl, h⟩
    refine cross 1 (Or.inl rfl) ?_ ?_ <;> norm_num <;> constructor <;>
      linarith only [hi.2, hu, (hx i).2, (hz i).1, htc]

/-- Replace coordinates one at a time. If membership changes, one of the
intermediate steps exits through a face in the cover. -/
private lemma path_exit (htc : t ≤ c)
    (hx : ∀ j, x j ≤ y j ∧ y j ≤ x j + t)
    (hz : ∀ j, z j ≤ y j ∧ y j ≤ z j + t)
    (hin : x ∈ Cut.gridUnion d c b K) (hout : z ∉ Cut.gridUnion d c b K) :
    y ∈ boundaryCover b c t K := by
  by_contra h
  let w (I : Finset (Fin d.toNat)) : Space d :=
    WithLp.toLp 2 fun j => if j ∈ I then z j else x j
  have hw (I) (j) : w I j ≤ y j ∧ y j ≤ w I j + t := by
    by_cases hj : j ∈ I
    · simpa [w, hj] using hz j
    · simpa [w, hj] using hx j
  have stay (I) : w I ∈ Cut.gridUnion d c b K := by
    induction I using Finset.induction_on with
    | empty =>
      have he : w ∅ = x := by ext j; simp [w]
      rwa [he]
    | @insert i I _ ih =>
      by_contra hnot
      exact h (step_exit htc i (hw I) (hw (insert i I))
        (fun j hj => by simp [w, hj]) ih hnot)
  have he : w Finset.univ = z := by ext j; simp [w]
  exact hout (he ▸ stay Finset.univ)

private lemma union_bound {ι : Type} (S : Finset ι) (f : ι → Set (Space d)) {v : ℝ}
    (h : ∀ i ∈ S, volume (f i) ≤ ENNReal.ofReal v) :
    volume (⋃ i ∈ S, f i) ≤ ENNReal.ofReal (S.card * v) := by
  refine (measure_biUnion_finset_le S f).trans ((Finset.sum_le_sum h).trans_eq ?_)
  rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ENNReal.ofReal_natCast]

/-- For each signed direction the exposed area is bounded by the perimeter.
The area factor cancels the mesh dependence of the number of faces. -/
private lemma cover_volume (hc : 0 < c) (ht : 0 < t) (b : Space d)
    (K : Finset (Lattice d)) :
    volume (boundaryCover b c t K) ≤ ENNReal.ofReal
      (2 * d.toNat * (2 : ℝ) ^ (d.toNat - 1) *
        (OptimalBalls.perimeter (Cut.gridUnion d c b K)).toReal * t) := by
  let P := (OptimalBalls.perimeter (Cut.gridUnion d c b K)).toReal
  let F (p : Fin d.toNat × ℤ) :=
    ⋃ k ∈ Cut.edgeCells K p.1 p.2, collar b c t p.1 p.2 k
  have hdir (p) (hp : p ∈ directions d) :
      volume (F p) ≤ ENNReal.ofReal (P * (t * 2 ^ (d.toNat - 1))) := by
    have hs : p.2 = 1 ∨ p.2 = -1 := by simpa [directions] using hp
    have hs' : |p.2| = 1 := by rcases hs with h | h <;> simp [h]
    have hface := Cut.grid_face_area hc b K (grid_finite hc b K) p.1 p.2 hs'
    refine (union_bound (Cut.edgeCells K p.1 p.2) (collar b c t p.1 p.2)
      (fun k _ => (collar_volume hc ht b p.1 p.2 k).le)).trans ?_
    apply ENNReal.ofReal_le_ofReal
    rw [mul_pow]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hface
      (by positivity : 0 ≤ t * 2 ^ (d.toNat - 1)))
    ac_rfl
  have hD : (directions d).card = d.toNat * 2 := by
    rw [directions, Finset.card_product, Finset.card_univ, Fintype.card_fin]
    norm_num
  refine (union_bound (directions d) F hdir).trans_eq ?_
  rw [hD, Nat.cast_mul, Nat.cast_ofNat]
  congr 1
  unfold P
  ring

private lemma mismatch_subset {A : Finset (Lattice d)} (hR : 0 < R) (htc : 1 / R ≤ c)
    (hA : IsOmega R (Cut.gridUnion d c b K) A) :
    symmDiff (cells d R A) (Cut.gridUnion d c b K) ⊆ boundaryCover b c (1 / R) K := by
  intro y hy
  have hx (j) : scaledPoint R (siteAt d R y) j ≤ y j ∧
      y j ≤ scaledPoint R (siteAt d R y) j + 1 / R :=
    ⟨(corner_coords hR y j).1, (corner_coords hR y j).2.le⟩
  have hz (j) : y j ≤ y j ∧ y j ≤ y j + 1 / R :=
    ⟨le_rfl, le_add_of_nonneg_right (by positivity)⟩
  rcases Set.mem_symmDiff.mp hy with ⟨hin, hout⟩ | ⟨hin, hout⟩
  · exact path_exit htc hx hz ((hA _).mp hin) hout
  · exact path_exit htc hz hx hin (fun h => hout ((hA _).mpr h))

private lemma volume_difference {S T : Set (Space d)} (hs : volume S ≠ ⊤)
    (ht : volume T ≠ ⊤) :
    |volume.real S - volume.real T| ≤ volume.real (symmDiff S T) := by
  have h₁ := measureReal_symmDiff_le (μ := volume) ∅ hs ht
  have h₂ := measureReal_symmDiff_le (μ := volume) ∅ ht hs
  have he (B : Set (Space d)) : symmDiff B ∅ = B := by ext x; simp [Set.mem_symmDiff]
  rw [he, he] at h₁ h₂
  rw [symmDiff_comm T] at h₂
  exact abs_sub_le_iff.mpr ⟨sub_le_iff_le_add.mpr h₁, sub_le_iff_le_add.mpr h₂⟩

end ShellCount

variable {a : Parameters d} {s : Drop d} {A : Finset (Lattice d)}

/-- Extending the sampled sites by their half-open lattice cells changes
the region only on a set of volume controlled by its perimeter. -/
theorem IsOmega.cells_symmDiff_le (hA : IsOmega R (region a s) A) (hR : 1 / a.c ≤ R) :
    volume.real (symmDiff (cells d R A) (region a s)) ≤
      2 * d.toNat * (2 : ℝ) ^ (d.toNat - 1) *
        (OptimalBalls.perimeter (region a s)).toReal / R := by
  have hr := (one_div_pos.mpr a.mesh_pos).trans_le hR
  have htc : 1 / R ≤ a.c := (div_le_iff₀ hr).mpr ((div_le_iff₀' a.mesh_pos).mp hR)
  rw [← gridUnion_eq_region] at hA ⊢
  have h := (measure_mono (ShellCount.mismatch_subset hr htc hA)).trans
    (ShellCount.cover_volume a.mesh_pos (one_div_pos.mpr hr) s.origin s.cubes)
  rw [← div_eq_mul_one_div] at h
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

/-- Uniform lattice counting for arbitrary finite unions of closed grid cubes. -/
theorem IsOmega.card_div_pow_sub_volume_le (hA : IsOmega R (region a s) A)
    (hR : 1 / a.c ≤ R) :
    |(A.card : ℝ) / R ^ d.toNat - volume.real (region a s)| ≤
      2 * d.toNat * (2 : ℝ) ^ (d.toNat - 1) *
        (OptimalBalls.perimeter (region a s)).toReal / R := by
  have hr := (one_div_pos.mpr a.mesh_pos).trans_le hR
  have hf : volume (region a s) ≠ ⊤ := by
    rw [← gridUnion_eq_region]
    exact (Cut.isCompact_gridUnion _ _ _).measure_lt_top.ne
  have hv : volume.real (cells d R A) = (A.card : ℝ) / R ^ d.toNat := by
    rw [measureReal_def, ScaleTransfer.cells_volume hr, ENNReal.toReal_ofReal (by positivity)]
  rw [← hv]
  exact (ShellCount.volume_difference (ScaleTransfer.cells_finite hr A) hf).trans
    (hA.cells_symmDiff_le hR)

/-- Upper bound with coefficient one on the volume. -/
theorem IsOmega.card_div_pow_le (hA : IsOmega R (region a s) A) (hR : 1 / a.c ≤ R) :
    (A.card : ℝ) / R ^ d.toNat ≤ volume.real (region a s) +
      2 * d.toNat * (2 : ℝ) ^ (d.toNat - 1) *
        (OptimalBalls.perimeter (region a s)).toReal / R :=
  sub_le_iff_le_add'.mp ((le_abs_self _).trans (hA.card_div_pow_sub_volume_le hR))

/-- The count error per unit of surface scale depends only on the fixed
parameters and the lattice scale. -/
def omegaCountError (a : Parameters d) (R : ℝ) : ℝ :=
  2 * d.toNat * (2 : ℝ) ^ (d.toNat - 1) * a.C / R

theorem omegaCountError_nonneg (a : Parameters d) (hR : 0 ≤ R) :
    0 ≤ omegaCountError a R := by
  have := a.bound_pos
  unfold omegaCountError
  positivity

theorem tendsto_omegaCountError (a : Parameters d) :
    Tendsto (omegaCountError a) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop tendsto_id

variable {ζ r : ℝ}

/-- Uniform in the dilation and in the particular drop. -/
theorem SmoothAt.omega_count (hs : SmoothAt ζ a r s) (hA : IsOmega R (region a s) A)
    (hR : 1 / a.c ≤ R) (hr : 0 ≤ r) :
    |(A.card : ℝ) / R ^ d.toNat - volume.real (region a s)| ≤
      omegaCountError a R * r ^ (d.toNat - 1) := by
  have hpos := (one_div_pos.mpr a.mesh_pos).trans_le hR
  have hp : (OptimalBalls.perimeter (region a s)).toReal ≤ a.C * r ^ (d.toNat - 1) :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top hs.boundary).trans_eq
      (ENNReal.toReal_ofReal (mul_nonneg a.bound_pos.le (pow_nonneg hr _)))
  refine (hA.card_div_pow_sub_volume_le hR).trans ?_
  unfold omegaCountError
  rw [div_mul_eq_mul_div, mul_assoc _ a.C]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hp (by positivity)) hpos.le

theorem SmoothAt.omega_count_le (hs : SmoothAt ζ a r s) (hA : IsOmega R (region a s) A)
    (hR : 1 / a.c ≤ R) (hr : 0 ≤ r) :
    (A.card : ℝ) / R ^ d.toNat ≤ volume.real (region a s) +
      omegaCountError a R * r ^ (d.toNat - 1) :=
  sub_le_iff_le_add'.mp ((le_abs_self _).trans (hs.omega_count hA hR hr))

/-- For a prescribed surface tolerance one lattice threshold works for all
smooth drops with the given parameters, including all family dilations. -/
theorem eventually_omega_count (a : Parameters d) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ R : ℝ in atTop, ∀ {ζ r : ℝ} {s : Drop d} {A : Finset (Lattice d)},
      0 ≤ r → SmoothAt ζ a r s → IsOmega R (region a s) A →
      |(A.card : ℝ) / R ^ d.toNat - volume.real (region a s)| ≤ ε * r ^ (d.toNat - 1) := by
  filter_upwards [eventually_ge_atTop (1 / a.c),
    (tendsto_omegaCountError a).eventually_lt_const hε] with R hR he
  intro ζ r s A hr hs hA
  exact (hs.omega_count hA hR hr).trans (mul_le_mul_of_nonneg_right he.le (pow_nonneg hr _))

#print axioms IsOmega.cells_symmDiff_le
#print axioms IsOmega.card_div_pow_sub_volume_le
#print axioms IsOmega.card_div_pow_le
#print axioms omegaCountError_nonneg
#print axioms tendsto_omegaCountError
#print axioms SmoothAt.omega_count
#print axioms SmoothAt.omega_count_le
#print axioms eventually_omega_count

end OneDrop.Shell
