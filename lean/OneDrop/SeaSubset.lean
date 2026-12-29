-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.SeaWindow
public import OneDrop.SeaTorusCost
public import OneDrop.ReadsRegion
import FromZero.FiniteShare
import ExactHubbard.LayerGraph
import ExactHubbard.SurfaceRegister
import ExactHubbard.MeanEnergy
import Mathlib

@[expose] public section
noncomputable section

namespace OneDrop.Shell

open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardRegion (Lattice)
open ExactHubbard FixedU
open ExactHubbard.Coherent (moved)
open ExactHubbard.Restore (projectedEnsemble)
open FixedU.Marginal (amplitudes)
open WeakExchange (Region bonds kinetic occupation)
open scoped Classical

variable {d : Dim} {L n : ℕ} [NeZero L] {U : ℝ}
    {Φ : ElectronOp ↥(window d L)} {g : Ensemble d L} {r : Recorded d L n}
    {h : TJConf (V d L) → ℝ} {A : Finset (Lattice d)} {t : V d L}

/-! ### Measurements of the translated ensemble -/

private lemma sea_moved_record_avg (hg : ∀ i, g.v i ∈ projectedSpace (V d L))
    (hr : (moved g t).RecordedBy r) (T : Op d L) :
    (projectedEnsemble r).avg T = (moved g t).avg T := by
  let s : Recorded d L g.n := ⟨g.v, hg, g.unit⟩
  apply projected_record_avg _ hr T
  exact (Coherent.movedRecord s (t := t) (Coherent.permute_valid _)).projected

/-- The vacancy density is constant for every translation, including across the seam. -/
theorem sea_subset_occupation
    (hv : ∀ x : ↥(window d L), stateExpect (emptyOp x) Φ =
      rhoStarConst d / polaronR d U ^ d.toNat)
    (hg : ∀ i, g.v i ∈ projectedSpace (V d L))
    (havg : ∀ T : Op d L, g.avg T = stateExpect (pullOp (spinMap (windowEquiv d L)) T) Φ)
    (t : V d L) (hr : (moved g t).RecordedBy r) (hh : IsLocalGauge (torusGraph d.toNat L) h)
    (Y : Region d L) :
    occupation d Y (amplitudes h r.ψ) = rhoStarConst d * regionVol (d := d) U Y := by
  have hcount : occupation d Y (amplitudes h r.ψ) =
      (projectedEnsemble r).avg (localVacancies Y) := by
    rw [← Coherent.occupation_register]
    exact Finset.sum_congr rfl fun i _ =>
      (Coherent.occupation_gauge Y (r.projected i) hh.sq_one).symm
  have he (y : V d L) : (moved g t).avg (emptyOp y) =
      rhoStarConst d / polaronR d U ^ d.toNat := by
    rw [FromZero.Patch.moved_empty]
    obtain ⟨x, hx⟩ := (windowEquiv d L).surjective (t + y)
    rw [← hx]
    exact (LiftDensity.avg_emptyOp (windowEquiv d L).injective havg x).trans (hv x)
  rw [hcount, sea_moved_record_avg hg hr, localVacancies, Join.avg_sum]
  simp only [he, Finset.sum_const, nsmul_eq_mul, regionVol]
  ring

/-! ### Internal kinetic energy of a recorded state -/

/-- Restrict the graph to the internal bonds of Y. At zero exchange the graph
identity gives exactly the hopping and two vacancy terms on each unordered bond. -/
private lemma sea_pure_kinetic {ψ : Vec d L} (hp : ψ ∈ projectedSpace (V d L))
    (hh : IsLocalGauge (torusGraph d.toNat L) h) (Y : Region d L) :
    kinetic d Y (LocalGauge.gauged h ψ) =
      (∑ e ∈ bonds d L Y, expect (bondEnergy 0 e.1 e.2) ψ) / 2 := by
  let G : SimpleGraph (V d L) :=
    { Adj := fun x y => (x ∈ Y ∧ y ∈ Y) ∧ (torusGraph d.toNat L).Adj x y
      symm := ⟨fun _ _ a => ⟨a.1.symm, a.2.symm⟩⟩
      loopless := ⟨fun _ a => a.2.ne rfl⟩ }
  let _ : DecidableRel G.Adj := by unfold G; dsimp; infer_instance
  have hG : IsVacancyGauge G h :=
    ⟨hh.sq_one, fun x y η σ a => hh.hop x y η σ a.2,
      fun x y η σ τ a => hh.exchange x y η σ τ a.2⟩
  have hb : bonds d L Y = (Finset.univ ×ˢ Finset.univ).filter
      (fun e : V d L × V d L => G.Adj e.1 e.2) := by
    ext e
    simp [bonds, G]
  have hs (F : V d L → V d L → ℝ) :
      (∑ e ∈ bonds d L Y, F e.1 e.2) = Coherent.graphSum (d := d) G F := by
    rw [hb, Finset.sum_filter, Finset.sum_product]
    rfl
  have he := Coherent.graph_kinetic G 0 hp hG
  rw [exchangeJ, div_zero, zero_mul, sub_zero] at he
  rw [kinetic, hs (fun x y => ordCost (stdSign _) x y (LocalGauge.gauged h ψ)),
    hs (fun x y => expect (bondEnergy 0 x y) ψ)]
  exact he.symm

private lemma sea_record_kinetic (hg : ∀ i, g.v i ∈ projectedSpace (V d L))
    (hr : (moved g t).RecordedBy r) (hh : IsLocalGauge (torusGraph d.toNat L) h)
    (Y : Region d L) :
    kinetic d Y (amplitudes h r.ψ) =
      (∑ e ∈ bonds d L Y, (moved g t).avg (bondEnergy 0 e.1 e.2)) / 2 := by
  rw [← Coherent.kinetic_register]
  calc
    _ = ∑ i, (∑ e ∈ bonds d L Y, expect (bondEnergy 0 e.1 e.2) (r.ψ i)) / 2 :=
      Finset.sum_congr rfl fun i _ => sea_pure_kinetic (r.projected i) hh Y
    _ = _ := by
      rw [← Finset.sum_div, Finset.sum_comm]
      exact congrArg (· / 2) (Finset.sum_congr rfl fun e _ =>
        sea_moved_record_avg hg hr (bondEnergy 0 e.1 e.2))

/-! ### Translation of internal bonds into the window -/

private lemma sea_placed_adj (hsize : 2 * padding A + Cut.s₀ d < L)
    (hgood : ∀ x : ↥A, reprSite (t + wrapSite A L x) = reprSite t + x.val)
    {x y : V d L} (hx : x ∈ placed A L) (hy : y ∈ placed A L)
    (ha : (torusGraph d.toNat L).Adj x y) :
    (latSubGraph (window d L)).Adj (reprWindow (t + x)) (reprWindow (t + y)) := by
  obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨i, hi⟩ := (wrapSite_adj_iff hsize u v).mp ha
  refine ⟨i, ?_⟩
  change reprSite (t + wrapSite A L v) = reprSite (t + wrapSite A L u) + Pi.single i 1 ∨
    reprSite (t + wrapSite A L u) = reprSite (t + wrapSite A L v) + Pi.single i 1
  rw [hgood, hgood]
  rcases hi with hstep | hstep
  · left
    rw [hstep, add_assoc]
  · right
    rw [hstep, add_assoc]

private lemma sea_translated_bond
    (hs : IsState Φ) (hp : LinearMap.range Φ ≤ projectedSpace ↥(window d L))
    (hg : ∀ i, g.v i ∈ projectedSpace (V d L))
    (havg : ∀ T : Op d L, g.avg T = stateExpect (pullOp (spinMap (windowEquiv d L)) T) Φ)
    (t x y : V d L) :
    (moved g t).avg (bondEnergy 0 x y) =
      stateExpect (kineticBond (reprWindow (t + x)) (reprWindow (t + y))) Φ := by
  have he := ShellOperator.avg_kineticBond (windowEquiv d L).injective hs hp hg havg
    (reprWindow (t + x)) (reprWindow (t + y))
  have hj (z : V d L) : windowEquiv d L (reprWindow z) = z := wrapSite_reprWindow z
  rw [hj, hj] at he
  rw [bondEnergy, exchangeJ, div_zero, Complex.ofReal_zero, zero_smul, sub_zero,
    Join.avg_add, Join.avg_add, FromZero.Patch.moved_empty, FromZero.Patch.moved_empty,
    FromZero.Patch.moved_avg t g (FromZero.Patch.shift_pinch (Coherent.permute_valid _) x y)]
  exact he

private lemma sea_bonds_card_le (hL : 3 ≤ L) (Y : Region d L) :
    (bonds d L Y).card ≤ Y.card * (2 * d.toNat) := by
  rw [bonds, Finset.card_filter, Finset.sum_product]
  calc
    _ ≤ ∑ _x ∈ Y, 2 * d.toNat := by
      refine Finset.sum_le_sum fun x _ => ?_
      rw [← Finset.card_filter, ← torus_degree d.toNat L hL x]
      exact Finset.card_le_card fun y hy =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ y, (Finset.mem_filter.mp hy).2⟩
    _ = _ := by rw [Finset.sum_const, smul_eq_mul]

/-- A uniform bound per internal bond, in the normalization of regionVol. -/
private lemma sea_subset_budget (hL : 3 ≤ L) (hu : 0 < U) (Y : Region d L)
    (F : V d L → V d L → ℝ) {K : ℝ} (hK : 0 ≤ K)
    (hF : ∀ x ∈ Y, ∀ y ∈ Y, (torusGraph d.toNat L).Adj x y →
      F x y ≤ K / (d.toNat * polaronR d U ^ (d.toNat + 2))) :
    polaronR d U ^ 2 * ((∑ e ∈ bonds d L Y, F e.1 e.2) / 2) ≤
      K * regionVol (d := d) U Y := by
  have hR := polaronR_pos d hu
  have hd : 0 < (d.toNat : ℝ) := Nat.cast_pos.mpr (by cases d <;> decide)
  let c := K / (d.toNat * polaronR d U ^ (d.toNat + 2))
  have hc : 0 ≤ c := by unfold c; positivity
  have hsum : (∑ e ∈ bonds d L Y, F e.1 e.2) ≤ (Y.card : ℝ) * (2 * d.toNat) * c := by
    calc
      _ ≤ ∑ _e ∈ bonds d L Y, c := by
        refine Finset.sum_le_sum fun e he => ?_
        obtain ⟨hxy, ha⟩ := Finset.mem_filter.mp he
        obtain ⟨hx, hy⟩ := Finset.mem_product.mp hxy
        exact hF _ hx _ hy ha
      _ = ((bonds d L Y).card : ℝ) * c := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast sea_bonds_card_le hL Y) hc
  refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hsum (by norm_num : (0:ℝ) ≤ 2))
    (sq_nonneg (polaronR d U))).trans_eq ?_
  unfold c regionVol
  rw [pow_add]
  field_simp

/-- On every subset of a placement lifting without wrap, the kinetic energy
has the bulk sea bound with no charge for the torus seam. -/
theorem sea_subset_kinetic (hL : 4 ≤ L) (hu : 0 < U)
    (hs : IsState Φ) (hp : LinearMap.range Φ ≤ projectedSpace ↥(window d L))
    (hb : ∀ x y : ↥(window d L), (latSubGraph (window d L)).Adj x y →
      stateExpect (kineticBond x y) Φ ≤ (kappaConst d * rhoStarConst d - RoundDrop.aCost d) /
        (d.toNat * polaronR d U ^ (d.toNat + 2)))
    (hg : ∀ i, g.v i ∈ projectedSpace (V d L))
    (havg : ∀ T : Op d L, g.avg T = stateExpect (pullOp (spinMap (windowEquiv d L)) T) Φ)
    (t : V d L) (hr : (moved g t).RecordedBy r) (hh : IsLocalGauge (torusGraph d.toNat L) h)
    (hsize : 2 * padding A + Cut.s₀ d < L)
    (hgood : ∀ x : ↥A, reprSite (t + wrapSite A L x) = reprSite t + x.val)
    (Y : Region d L) (hY : Y ⊆ placed A L) :
    polaronR d U ^ 2 * kinetic d Y (amplitudes h r.ψ) ≤
      (kappaConst d * rhoStarConst d - RoundDrop.aCost d) * regionVol (d := d) U Y := by
  have hK : 0 ≤ kappaConst d * rhoStarConst d - RoundDrop.aCost d := by
    rw [← sum_waveSlope]
    exact Finset.sum_nonneg fun i _ => waveSlope_nonneg d i
  rw [sea_record_kinetic hg hr hh]
  refine sea_subset_budget (by omega) hu Y (fun x y => (moved g t).avg (bondEnergy 0 x y)) hK ?_
  intro x hx y hy ha
  rw [sea_translated_bond hs hp hg havg]
  exact hb _ _ (sea_placed_adj hsize hgood (hY hx) (hY hy) ha)

/-- The translated sea has uniform occupation everywhere. Only the kinetic
estimate needs the placement and the lift of its translated sites. -/
theorem sea_subset_cost (hL : 4 ≤ L) (hu : 0 < U)
    (hs : IsState Φ) (hp : LinearMap.range Φ ≤ projectedSpace ↥(window d L))
    (hv : ∀ x : ↥(window d L), stateExpect (emptyOp x) Φ =
      rhoStarConst d / polaronR d U ^ d.toNat)
    (hb : ∀ x y : ↥(window d L), (latSubGraph (window d L)).Adj x y →
      stateExpect (kineticBond x y) Φ ≤ (kappaConst d * rhoStarConst d - RoundDrop.aCost d) /
        (d.toNat * polaronR d U ^ (d.toNat + 2)))
    (hg : ∀ i, g.v i ∈ projectedSpace (V d L))
    (havg : ∀ T : Op d L, g.avg T = stateExpect (pullOp (spinMap (windowEquiv d L)) T) Φ)
    (t : V d L) (hr : (moved g t).RecordedBy r) (hh : IsLocalGauge (torusGraph d.toNat L) h) :
    (∀ Y : Region d L, occupation d Y (amplitudes h r.ψ) =
      rhoStarConst d * regionVol (d := d) U Y) ∧
    ∀ {A : Finset (Lattice d)}, 2 * padding A + Cut.s₀ d < L →
      (∀ x : ↥A, reprSite (t + wrapSite A L x) = reprSite t + x.val) →
      ∀ Y : Region d L, Y ⊆ placed A L →
        polaronR d U ^ 2 * kinetic d Y (amplitudes h r.ψ) ≤
          (kappaConst d * rhoStarConst d - RoundDrop.aCost d) * regionVol (d := d) U Y :=
  ⟨sea_subset_occupation hv hg havg t hr hh,
    fun {_} hsize hgood => sea_subset_kinetic hL hu hs hp hb hg havg t hr hh hsize hgood⟩

#print axioms sea_subset_occupation
#print axioms sea_subset_kinetic
#print axioms sea_subset_cost

end OneDrop.Shell
