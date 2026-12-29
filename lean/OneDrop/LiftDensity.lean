-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.StateSplit
public import OneDrop.MatchHops
public import ExactHubbard.Realization
import ExactHubbard.EraseAll
import FromZero.FilledSector
import FixedU.HPad
import FixedU.RemovalLocal
import Mathlib

@[expose] public section
noncomputable section

namespace OneDrop.Shell

open HubbardCoexistence HubbardFerro
open ExactHubbard (Ensemble)

variable {V : Type} [Fintype V] [DecidableEq V] {Φ : ElectronOp V}

namespace LiftDensity

private lemma double_kills {ψ : Fock (V × Fin 2)} (hp : ψ ∈ projectedSpace V) (x : V) :
    doubleOp x ψ = 0 := by
  ext X
  rw [FixedU.HPad.doubleOp_apply_gen]
  split
  · rename_i hx
    exact hp X fun hnd => hnd x hx
  · rfl

/-- A projected range kills every doublon term before taking the trace. -/
lemma double_zero (hp : LinearMap.range Φ ≤ projectedSpace V) (x : V) :
    stateExpect (doubleOp x) Φ = 0 := by
  have hz : doubleOp x * Φ = 0 :=
    LinearMap.ext fun v => double_kills (hp ⟨v, rfl⟩) x
  rw [stateExpect, hz, map_zero, Complex.zero_re]

private lemma projected_of_double_zero {ψ : Fock (V × Fin 2)}
    (hz : ∀ x : V, doubleOp x ψ = 0) : ψ ∈ projectedSpace V := by
  intro X hX
  by_contra h
  apply hX
  intro x hx
  apply h
  have he : doubleOp x ψ X = 0 := by rw [hz x]; rfl
  rwa [FixedU.HPad.doubleOp_apply_gen, ite_eq_left hx] at he

variable {W : Type} [Fintype W] [DecidableEq W] {j : V → W}
    {ψ : Fock (V × Fin 2)}

/-- The exterior vacuum adds no electrons. -/
lemma sector (hj : Function.Injective j) {n : ℕ}
    (hψ : ψ ∈ electronSector (V × Fin 2) n) :
    lift (spinMap j) ψ ∈ electronSector (W × Fin 2) n := by
  intro Y hY
  by_contra hy
  have hi := spinMap_injective j hj
  obtain ⟨X, rfl, hx⟩ := (lift_ne_zero_iff _ hi ψ Y).mp hy
  rw [Finset.card_image_of_injective _ hi] at hY
  exact hx (hψ X hY)

/-- Any double occupation in an image configuration would already
occur at the unique source site of the two spin orbitals. -/
lemma projected (hj : Function.Injective j) (hψ : ψ ∈ projectedSpace V) :
    lift (spinMap j) ψ ∈ projectedSpace W := by
  intro Y hY
  by_contra hy
  have hi := spinMap_injective j hj
  obtain ⟨X, rfl, hx⟩ := (lift_ne_zero_iff _ hi ψ Y).mp hy
  have hnd : NoDouble X := Classical.byContradiction fun hn => hx (hψ X hn)
  apply hY
  rintro y ⟨h₀, h₁⟩
  obtain ⟨p, _, he⟩ := Finset.mem_image.mp h₀
  have he' : j p.1 = y := congrArg Prod.fst he
  subst y
  have hm (σ : Fin 2) : (j p.1, σ) ∈ X.image (spinMap j) ↔ (p.1, σ) ∈ X := by
    change spinMap j (p.1, σ) ∈ X.image (spinMap j) ↔ _
    simp [Finset.mem_image, hi.eq_iff]
  exact hnd p.1 ⟨(hm 0).mp h₀, (hm 1).mp h₁⟩

end LiftDensity

variable {d : Dim} {L : ℕ} [NeZero L] {j : V → FixedU.V d L}

/-- Extend the density matrix by the vacuum. Absorbing square roots of
the probabilities makes every zero-weight vector projected as well.
The same ensemble tests every ambient operator. -/
theorem lift_density (hj : Function.Injective j) (h : IsState Φ)
    (hp : LinearMap.range Φ ≤ projectedSpace V) :
    ∃ f : Ensemble d L,
      (∀ i, f.v i ∈ projectedSpace (FixedU.V d L)) ∧
      (∀ i, ∃ n, f.v i ∈ electronSector (FixedU.V d L × Fin 2) n) ∧
      ∀ T : FixedU.Op d L, f.avg T = stateExpect (pullOp (spinMap j) T) Φ := by
  obtain ⟨ι, inst, w, m, ψ, hw, hsum, hψ, he, -, -, hd⟩ := state_split_with_defects h
  let u : ι → FixedU.Vec d L := fun i =>
    (Real.sqrt (w i) : ℂ) • lift (spinMap j) (ψ i)
  have hu : (∑ i, ‖u i‖ ^ 2) = 1 := by
    refine Eq.trans (Finset.sum_congr rfl ?_) hsum
    intro i _
    dsimp only [u]
    rw [norm_smul, norm_lift _ (spinMap_injective j hj), (hψ i).2, mul_one,
      Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (hw i)]
  have hproj (i : ι) : u i ∈ projectedSpace (FixedU.V d L) := by
    rcases (hw i).eq_or_lt with hz | hi
    · simp [u, ← hz]
    exact Submodule.smul_mem _ _ (LiftDensity.projected hj
      (LiftDensity.projected_of_double_zero fun x => hd x (LiftDensity.double_zero hp x) i hi))
  have hsec (i : ι) : u i ∈ electronSector (FixedU.V d L × Fin 2) (m i) :=
    Submodule.smul_mem _ _ (LiftDensity.sector hj (hψ i).1)
  let e := (Fintype.equivFin ι).symm
  let f : Ensemble d L :=
    ⟨_, fun i => u (e i), (e.sum_comp (fun i => ‖u i‖ ^ 2)).trans hu⟩
  refine ⟨f, fun i => hproj (e i), fun i => ⟨_, hsec (e i)⟩, fun T => ?_⟩
  rw [he]
  refine (e.sum_comp (fun i => expect T (u i))).trans (Finset.sum_congr rfl ?_)
  intro i _
  dsimp only [u]
  rw [FixedU.expect_smul_real (d := d), Real.sq_sqrt (hw i), expect_pullOp]

namespace LiftDensity

variable {f : Ensemble d L}

lemma avg_double_zero (hp : ∀ i, f.v i ∈ projectedSpace (FixedU.V d L))
    (y : FixedU.V d L) : f.avg (doubleOp y) = 0 := by
  refine Finset.sum_eq_zero fun i _ => ?_
  simp [expect, double_kills (hp i) y]

section Occupations

variable (hj : Function.Injective j)
    (he : ∀ T : FixedU.Op d L, f.avg T = stateExpect (pullOp (spinMap j) T) Φ)
include hj he

lemma avg_emptyOp (x : V) : f.avg (emptyOp (j x)) = stateExpect (emptyOp x) Φ := by
  rw [he, pullOp_emptyOp j hj]

lemma avg_doubleOp (x : V) : f.avg (doubleOp (j x)) = stateExpect (doubleOp x) Φ := by
  rw [he, pullOp_doubleOp j hj]

lemma avg_siteNumber (x : V) : f.avg (siteNumber (j x)) = stateExpect (siteNumber x) Φ := by
  rw [he, pullOp_siteNumber j hj]

lemma avg_singleOp (x : V) : f.avg (singleOp (j x)) = stateExpect (singleOp x) Φ := by
  rw [he, pullOp_singleOp j hj]

lemma avg_chargeOp : f.avg (ExactHubbard.chargeOp (d := d) (Finset.univ.image j)) =
    stateExpect (chargeOp V) Φ := by
  rw [he, pullOp_chargeOp_univ hj]

/-- The complementary sites are empty with probability one. -/
lemma avg_emptyOp_outside (h : IsState Φ) {y : FixedU.V d L} (hy : y ∉ Set.range j) :
    f.avg (emptyOp y) = 1 := by
  have hi := spinMap_injective j hj
  have hpull : pullOp (spinMap j) (emptyOp y) = 1 := by
    apply pullOp_eq_of_lift _ hi
    intro ψ
    ext Y
    rw [FixedU.empty_apply (d := d), Module.End.one_apply]
    by_cases hz : lift (spinMap j) ψ Y = 0
    · simp [hz]
    obtain ⟨X, rfl, _⟩ := (lift_ne_zero_iff _ hi ψ Y).mp hz
    have hn (σ : Fin 2) : (y, σ) ∉ X.image (spinMap j) := by
      intro hm
      obtain ⟨p, _, hp⟩ := Finset.mem_image.mp hm
      exact hy ⟨p.1, congrArg Prod.fst hp⟩
    exact ite_eq_left ⟨hn 0, hn 1⟩
  rw [he, hpull, stateExpect, one_mul, h.2.1, Complex.one_re]

end Occupations

open HubbardCoexistence.Phys WeakExchange.JointState ExactHubbard.Coherent

/-- Recording each doublon set preserves a definite electron number
in each branch. The corresponding hole number may vary with the branch. -/
theorem sectorMixture {k : ℕ} {r : FixedU.Recorded d L k}
    (hs : ∀ i, ∃ n, f.v i ∈ electronSector (FixedU.V d L × Fin 2) n)
    (hr : f.RecordedBy r) (g : TJConf (FixedU.V d L) → ℝ) :
    SectorMixture (projectedFamily r g) := by
  obtain ⟨e, he⟩ := hr
  intro i
  have hi : FromZero.Patch.Definite (d := d) (r.ψ i) := by
    rw [he]
    exact FromZero.Patch.erase_definite (d := d) (hs (e i).1) (e i).2
  obtain ⟨n, hn⟩ := hi
  refine ⟨Fintype.card (FixedU.V d L) - n, fun ζ hζ => ?_⟩
  have hne : (emb ζ).card ≠ n := by
    have hc := card_emb ζ
    omega
  change (g ζ : ℂ) * r.ψ i (emb ζ) = 0
  rw [hn _ hne, mul_zero]

/-- One recording works for all gauges, without a second splitting by number. -/
theorem records (hs : ∀ i, ∃ n, f.v i ∈ electronSector (FixedU.V d L × Fin 2) n) :
    ∃ (k : ℕ) (r : FixedU.Recorded d L k), f.RecordedBy r ∧
      ∀ g : TJConf (FixedU.V d L) → ℝ,
        SectorMixture (projectedFamily r g) ∧ Records g f (projectedFamily r g) := by
  obtain ⟨k, r, hr⟩ := ExactHubbard.Leaf.recorded_exists f
  refine ⟨k, r, hr, fun g => ?_⟩
  have hm := sectorMixture hs hr g
  exact ⟨hm, records_fixed hr hm⟩

end LiftDensity

open HubbardCoexistence.Phys WeakExchange.JointState ExactHubbard.Coherent

/-- The lifted ensemble, its occupations, and its recorded family use
the very same density matrix for all tests and all gauges. -/
theorem lift_density_with_records (hj : Function.Injective j) (h : IsState Φ)
    (hp : LinearMap.range Φ ≤ projectedSpace V) :
    ∃ f : Ensemble d L,
      (∀ i, f.v i ∈ projectedSpace (FixedU.V d L)) ∧
      (∀ i, ∃ n, f.v i ∈ electronSector (FixedU.V d L × Fin 2) n) ∧
      (∀ T : FixedU.Op d L, f.avg T = stateExpect (pullOp (spinMap j) T) Φ) ∧
      (∀ x : V, f.avg (emptyOp (j x)) = stateExpect (emptyOp x) Φ) ∧
      (∀ x : V, f.avg (doubleOp (j x)) = stateExpect (doubleOp x) Φ) ∧
      (∀ y : FixedU.V d L, f.avg (doubleOp y) = 0) ∧
      (∀ y ∉ Set.range j, f.avg (emptyOp y) = 1) ∧
      ∃ (k : ℕ) (r : FixedU.Recorded d L k), f.RecordedBy r ∧
        ∀ g : TJConf (FixedU.V d L) → ℝ,
          SectorMixture (projectedFamily r g) ∧ Records g f (projectedFamily r g) := by
  obtain ⟨f, hf, hs, he⟩ := lift_density hj h hp
  exact ⟨f, hf, hs, he, LiftDensity.avg_emptyOp hj he, LiftDensity.avg_doubleOp hj he,
    LiftDensity.avg_double_zero hf, fun _ hy => LiftDensity.avg_emptyOp_outside hj he h hy,
    LiftDensity.records hs⟩

#print axioms LiftDensity.double_zero
#print axioms LiftDensity.sector
#print axioms LiftDensity.projected
#print axioms lift_density
#print axioms LiftDensity.avg_double_zero
#print axioms LiftDensity.avg_emptyOp
#print axioms LiftDensity.avg_doubleOp
#print axioms LiftDensity.avg_siteNumber
#print axioms LiftDensity.avg_singleOp
#print axioms LiftDensity.avg_chargeOp
#print axioms LiftDensity.avg_emptyOp_outside
#print axioms LiftDensity.sectorMixture
#print axioms LiftDensity.records
#print axioms lift_density_with_records

end OneDrop.Shell
