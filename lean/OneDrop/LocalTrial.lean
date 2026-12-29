-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.DropEnd
public import OneDrop.LocalSector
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


open ExactHubbard.Join (defect real_scale)
open scoped ENNReal

variable {A : SetOfSites d L} {n : ℤ} {f : Ensemble d L} {B : ℝ}

def costPart (d : Dim) {L : ℕ} [NeZero L] (U : ℝ) (A : SetOfSites d L) (m : ℕ) :=
  polaronR d U ^ 2 * (rawMin d U (chemical d U) A m - rawE d U 0 * A.card)

/-- A full electron sector of a region may leak some particles when
unrotated. Paying for each escaped electron at unit price controls
its contribution to the final charge. -/
def LocalTrial (d : Dim) (U B : ℝ) :=
  ∀ (L : ℕ) [NeZero L], ∀ hL : upperSide L,
  ∀ A : SetOfSites d L, ∀ n : ℕ, ∀ ψ ∈ electronSector (V d L × Fin 2) n,
    ‖ψ‖ = 1 → (∀ X, ψ X ≠ 0 → ∀ p ∈ X, p.1 ∈ A) →
    (∀ x ∈ rim d A, defect (d := d) x ψ = 0 ∧ chargeOp (d := d) {x} ψ = 0) →
    expect (chargeOp (d := d) A) ψ = (A.card:ℝ) - n →
    let Z := potential d U hL.2
    ∃ m ≤ 2*A.card, m ≤ n ∧
    costPart d U A m + polaronR d U^2 * ((n:ℝ)-m) ≤
      polaronR d U^2 * (expect (regionalOp Z U A) ψ -
        OneDrop.slope d U * ((A.card:ℝ)-n) - rawE d U 0 * A.card) +
          polaronR d U^2 * (B/U * (boundary d L A).card)

private lemma upper_arith {V T a q B E X n m r C U W : ℝ} (hr : 0 ≤ r)
    (hval : X + (a+1-U/2)*(q-m) ≤ V + (a+1)*(q-n) + B)
    (hc : V + T*(q-n) ≤ E + C) :
    r * (X + (a-U/2)*(q-m) - W) + r*(n-m) ≤
      r*(E - (T-a)*(q-n) - W) + r*(B + C) := by
  linarith only [mul_le_mul_of_nonneg_left hval hr,mul_le_mul_of_nonneg_left hc hr]

set_option maxHeartbeats 1200000 in
theorem raw_trial (d : Dim) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ U : ℝ in atTop, LocalTrial d U B := by
  obtain ⟨D,happ⟩ := applies_at d
  have hc : 0 < D.C := lt_of_lt_of_le (by norm_num) D.hu
  obtain ⟨T,hT,ht⟩ := region_transform d (by norm_num : (0:ℝ) < 8300) (range_three d)
  have hk := K_nonneg d D.C
  have hk' : 0 < K d D.C := by unfold K; rw [abs_of_pos hc]; positivity
  refine ⟨K d D.C+T,by positivity,?_⟩
  filter_upwards [happ,chemical_bound d,FromZero.Leaf.initial_bounds d,eventually_gt_atTop (0:ℝ)]
    with U hD hμ hs hu
  intro L inst hL A n ψ hψ hn hout hr hcharge Z
  obtain ⟨Y,hy⟩ := (hD.2 L hL.2).1.2.2.2
  have hsec : Y.symm ψ ∈ electronSector (V d L × Fin 2) n := by
    apply (hy.2.2.1 n _).mp
    rwa [Y.apply_symm_apply]
  have hslope : 0 ≤ OneDrop.slope d U := hs.2
  have hd : d.toReal ≤ 3 := by cases d <;> norm_num [Dim.toReal,Dim.toNat]
  have hμ' : |chemical d U + 1| ≤ 10 := by
    rw [abs_le]
    exact ⟨by linarith only [(abs_le.mp hμ).1], by unfold chemical; linarith only [hslope,hd]⟩
  have hv := empty_exterior hu hc hy hn hout (fun x hx => (hr x hx).2) hμ'
  rw [← FromZero.realization_expect hy,Y.apply_symm_apply,hcharge] at hv
  obtain ⟨m,hm,hmn,hpart⟩ := local_sector U (chemical d U + 1) A n _ hsec
    ((Y.symm.norm_map ψ).trans hn)
  have hz := (hD.2 L hL.2).2
  have hreg := ht L hL U hu Z _ hz hD.1.2 A ψ hn hout (fun x hx => (hr x hx).1)
    (fun S hs => exterior_vacuum U hL.2 S hout hs)
  rw [hcharge] at hreg
  refine ⟨m,hm,hmn,?_⟩
  rw [add_div,add_mul,show OneDrop.slope d U = 2*d.toReal - chemical d U by unfold chemical; ring]
  exact upper_arith (sq_nonneg _) (hpart.trans hv) hreg

end OneDrop.Cut
#print axioms OneDrop.Cut.raw_trial
