-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.Rewire
public import OneDrop.PurePack

@[expose] public section
noncomputable section
namespace OneDrop.Patchwork
open Filter Topology HubbardCoexistence HubbardFerro FixedU
open ExactHubbard (Ensemble volume chargeOp smoothCharge variationSet)
open OneDrop.Torus
open FromZero (Potential Realization RotationAt Setup Applies)
open scoped Classical


open OneDrop.Clearing (ratio defects doubles site site_nn site_total)
open WeakExchange (Law Region)
open WeakExchange.Outside (unifSiteLaw)
variable {d : Dim} {L q : ℕ} [NeZero L] [NeZero q] (period : q ∣ L) {U R C ε : ℝ}

open HubbardCoexistence.Phys
open OneDrop.Clearing (seamCost testCost)
variable {n depth : ℕ} {Y : RotationAt d L} {Z : Potential d L} {t : V d q}

variable {a p : ℝ}
def shift (d : Dim) (U a : ℝ) := 2*d.toReal - U/2 - (scaledSlope d U + a)/polaronR d U ^ 2
def base (d : Dim) (U a p : ℝ) (L : ℕ) :=
  (rawE d U 0 - shift d U a) * torusSites d L - p * volume d U L / polaronR d U ^ 2

theorem base_iff (hu : 0 < U) {n : ℕ} (hn : n ≤ 2 * torusSites d L) :
    a * Dense.density d U L n - Dense.cost d U L n ≤ p ↔
    base d U a p L + shift d U a * n ≤ eHub (torusGraph d.toNat L) U n := by
  have hv := FromZero.volume_pos d L hu
  have hr := HubbardSurface.polaronR_pos d hu
  rw [Dense.density,Dense.cost,← mul_div_assoc,← sub_div,div_le_iff₀ hv,
    Clearing.min_center _ _ hn, ← mul_le_mul_iff_right₀ (sq_pos_of_pos hr)]
  simp only [sectorValue, OneDrop.hamiltonian, signedCharge,base,shift]
  field_simp
  constructor <;> intro h <;> linarith only [h]

private lemma base_repeat {m : ℕ} (hm : L = m*q) :
    base d U a p L = ((m ^ d.toNat : ℕ):ℝ) * base d U a p q := by
  simp only [base,volume,torusSites,hm,mul_pow,Nat.cast_mul,Nat.cast_pow]
  ring

private lemma pure_base (hu : 0 < U) (hy : Realization (d := d) Y Z U C depth)
    {ψ : Vec d L} (hψ : ψ ∈ electronSector (V d L × Fin 2) n) (h1 : ‖ψ‖ = 1)
    (h : base d U a p L + shift d U a * n ≤
      expect (hubbardOp (torusGraph d.toNat L) U) (Y.symm ψ) + ε) :
    -p*volume d U L ≤ testCost Z U (scaledSlope d U + a) (FromZero.Patch.pureState (d := d) ψ h1)
      + polaronR d U ^ 2 * ε := by
  have hr := HubbardSurface.polaronR_pos d hu
  have hf : ∀ i, (FromZero.Patch.pureState (d := d) ψ h1).v i ∈ electronSector (V d L × Fin 2) n :=
    fun _ => hψ
  have hφ := (hy.2.2.1 n (Y.symm ψ)).mp (by rwa [Y.apply_symm_apply])
  rw [Clearing.raw_center _ _ hφ ((Y.symm.norm_map ψ).trans h1)] at h
  rw [testCost,Clearing.torusEnergy_pure hu hy hψ h1,Dense.avg_charge_eq_signedCharge hf]
  simp only [base,shift,signedCharge] at h ⊢
  field_simp at h
  linarith only [h]

def copies {r : ℕ} (e : V d L ≃ Fin r × V d q) : SimpleGraph (V d L) where
  Adj x y := (e x).1 = (e y).1 ∧ (torusGraph d.toNat q).Adj (e x).2 (e y).2
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.2.ne rfl⟩

/-- The best small sector bounds the test cost on the large torus after
the crossing bonds are replaced by the periodic bonds of each copy. -/
theorem small_sector (hu : 0 < U) (hc : 0 ≤ C) (hr : 1 ≤ polaronR d U)
    (hy : Realization (d := d) Y Z U C depth)
    (hl : upperSide q) {m : ℕ} (hm : L = m*q)
    (hn : n ≤ 2 * torusSites d L) {ψ : Vec d L}
    (hψ : ψ ∈ electronSector (V d L × Fin 2) n) (h1 : ‖ψ‖ = 1)
    (hq : ∀ x : V d L, (MeanMask.gap t (project period x) : ℝ) ≤ polaronR d U →
      chargeOp (d := d) {x} ψ = 0) (a : ℝ) :
    ∃ j ≤ 2 * torusSites d q,
      -(a * Dense.density d U q j - Dense.cost d U q j)*volume d U L ≤
        testCost Z U (scaledSlope d U + a) (FromZero.Patch.pureState (d := d) ψ h1) +
        polaronR d U ^ 2 * edgeLoss d period U C t := by
  let b := fun j => a * Dense.density d U q j - Dense.cost d U q j
  obtain ⟨j,hj,hmax⟩ := Finset.exists_max_image (Finset.Iic (2 * torusSites d q)) b
    ⟨0,Finset.mem_Iic.mpr (Nat.zero_le _)⟩
  refine ⟨j,Finset.mem_Iic.mp hj,?_⟩
  obtain ⟨e,he,hg⟩ := tile_grid d hl.1 hm period t
  let G := copies e
  let _ : DecidableRel G.Adj := Classical.decRel _
  have hf : ∀ x y, G.Adj x y ↔ (e x).1 = (e y).1 ∧
      (torusGraph d.toNat q).Adj (e x).2 (e y).2 := fun _ _ => Iff.rfl
  have hdeg := deg_product G _ e hf (torus_degLe _ _)
  have hcut := rewire period hu hc hr hy h1 hq G hdeg hg
  have hsmall : ∀ i ≤ 2 * Fintype.card (V d q), base d U a (b j) q +
      shift d U a * i ≤ eHub (torusGraph d.toNat q) U i := by
    rw [card_site]
    intro i hi
    exact (base_iff hu hi).mp (hmax i (Finset.mem_Iic.mpr hi))
  have hlarge := product_floor split_lower G _ e hf _ _ _ hsmall n (by rw [card_site]; exact hn)
  apply pure_base hu hy hψ h1
  rw [base_repeat hm]
  refine hlarge.trans ?_
  rw [← hubbardEnergy_eq,hubbardEnergy]
  have hφ := (hy.2.2.1 n (Y.symm ψ)).mp (by rwa [Y.apply_symm_apply])
  refine (FixedU.variational _ hφ ((Y.symm.norm_map ψ).trans h1)).trans ?_
  rw [Clearing.raw_center _ _ hφ ((Y.symm.norm_map ψ).trans h1),
    Clearing.raw_center _ _ hφ ((Y.symm.norm_map ψ).trans h1),add_right_comm]
  exact add_le_add hcut le_rfl

end OneDrop.Patchwork
#print axioms OneDrop.Patchwork.small_sector
