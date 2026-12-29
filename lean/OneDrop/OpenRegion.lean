-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.RegionFloor
public import OneDrop.PartFloor
public import OneDrop.RegionAverage
public import OneDrop.VacuumCircuit
public import OneDrop.EmptyExterior
public import OneDrop.GridPerimeter
public import FromZero.PadEnergy
public import FromZero.InitialLimit
import Mathlib

@[expose] public section
noncomputable section

namespace OneDrop.Cut
open Filter Topology HubbardCoexistence HubbardCoexistence.Phys HubbardFerro FixedU
open ExactHubbard (Ensemble)
open scoped Classical

variable {d : Dim} {L : ℕ} [NeZero L]

open OneDrop.Torus
variable {U μ C : ℝ}


open FromZero (Realization RotationAt Potential)
open WeakExchange (boundary rim)
open ExactHubbard (chargeOp)

theorem chemical_bound (d : Dim) : ∀ᶠ U : ℝ in atTop, |chemical d U| ≤ 10 := by
  filter_upwards [FromZero.Leaf.initial_bounds d,
    (FromZero.Patch.radius_tends d).eventually_ge_atTop (kappaConst d + 1),FromZero.radius_large d]
    with U h hR hr
  have hs : OneDrop.slope d U ≤ 1 := by
    apply le_of_mul_le_mul_left _ (pow_pos (zero_lt_one.trans_le hr) 2)
    rw [mul_one]
    exact h.1.2.trans (hR.trans (le_self_pow₀ hr (by decide : (2:ℕ) ≠ 0)))
  have hp : 0 ≤ OneDrop.slope d U := h.2
  have hd : d.toReal ∈ Set.Icc (0:ℝ) 3 := by cases d <;> norm_num [Dim.toReal,Dim.toNat]
  rw [chemical,abs_le]
  constructor <;> linarith only [hd.1,hd.2,hp,hs]

theorem open_region_floor (d : Dim) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ U : ℝ in atTop,
    ∀ (L : ℕ) [NeZero L], upperSide L →
    ∀ (A : SetOfSites d L), Packable d A →
    ∀ n : ℕ, ∀ ψ ∈ electronSector (V d L × Fin 2) n, ‖ψ‖ = 1 →
      rawE d U 0 * A.card - B/U * (boundary d L A).card ≤
        barePart d U (chemical d U) A ψ := by
  obtain ⟨C,hC,hc⟩ := bulk_bound d
  have hmin : LocalLower d := local_lower d
  obtain ⟨B,hB,hb⟩ := region_average d hmin
  refine ⟨B,hB,?_⟩
  filter_upwards [hc,hb,eventually_gt_atTop (0:ℝ)] with U h₁ h₂ hu
  intro L inst hL A ha
  exact hmin U (chemical d U) A _ (fun _ hn => region_floor hu hC hB h₁ h₂ hL ha hn)

/-- The local inequality needed for the physical drop is unscaled.
Only the explicit circuit on the given torus is undone. -/
def PhysicalFloor (d : Dim) (U B : ℝ) :=
  ∀ (L : ℕ) [NeZero L], ∀ hL : upperSide L,
  ∀ (A : SetOfSites d L), Packable d A →
  ∀ n : ℕ, ∀ ψ ∈ electronSector (V d L × Fin 2) n, ‖ψ‖ = 1 →
    (∀ X, ψ X ≠ 0 → ∀ p ∈ X, p.1 ∈ A) →
    (∀ x ∈ rim d A, ExactHubbard.Join.defect (d := d) x ψ = 0 ∧
      chargeOp (d := d) {x} ψ = 0) →
    let Z := potential d U hL.2
    rawE d U 0 * A.card - B/U * (boundary d L A).card ≤
      expect (Z.ham U) ψ + chemical d U * expect (chargeOp (d := d) A) ψ

theorem physical_floor (d : Dim) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ U : ℝ in atTop, PhysicalFloor d U B := by
  obtain ⟨B,hB,hfloor⟩ := open_region_floor d
  obtain ⟨D,happ⟩ := applies_at d
  have hc : 0 < D.C := lt_of_lt_of_le (by norm_num) D.hu
  refine ⟨B+K d D.C,add_pos_of_pos_of_nonneg hB (K_nonneg _ _),?_⟩
  filter_upwards [hfloor,happ,chemical_bound d,eventually_gt_atTop (0:ℝ)]
    with U hf hD hμ hu
  intro L inst hL A ha n ψ hψ hn hout hr Z
  obtain ⟨Y,hy⟩ := (hD.2 L hL.2).1.2.2.2
  have hs : Y.symm ψ ∈ electronSector (V d L × Fin 2) n := by
    apply (hy.2.2.1 n _).mp
    rwa [Y.apply_symm_apply]
  have hl := hf L hL A ha n (Y.symm ψ) hs ((Y.symm.norm_map ψ).trans hn)
  have ht := empty_exterior hu hc hy hn hout (fun x hx => (hr x hx).2) hμ
  rw [← FromZero.realization_expect hy,Y.apply_symm_apply] at ht
  rw [add_div,add_mul]
  unfold Z
  linarith only [hl,ht]

end OneDrop.Cut
#print axioms OneDrop.Cut.open_region_floor
#print axioms OneDrop.Cut.physical_floor
