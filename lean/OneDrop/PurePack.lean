-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.RawPack
public import OneDrop.RawCenter

@[expose] public section
noncomputable section
namespace OneDrop.Clearing
open Filter Topology HubbardCoexistence HubbardFerro FixedU
open ExactHubbard (Ensemble volume chargeOp smoothCharge variationSet)
open OneDrop.Torus
open FromZero (Potential Realization RotationAt Setup Applies)
open scoped Classical

variable {d : Dim} {L n depth : ℕ} [NeZero L] {U μ C ε p : ℝ}
    {Z : Potential d L} {Y : RotationAt d L} {f : Ensemble d L}

open HubbardCoexistence.Phys
open FromZero.Patch (pureState pure_avg)

theorem torusEnergy_pure (hu : 0 < U) (hy : Realization (d := d) Y Z U C depth)
    {ψ : Vec d L} (hψ : ψ ∈ electronSector (V d L × Fin 2) n) (h1 : ‖ψ‖ = 1) :
    Cut.torusEnergy Z U (pureState (d := d) ψ h1) =
      polaronR d U ^ 2 * (expect (hubbardModelOp (torusGraph d.toNat L) U) (Y.symm ψ) -
        rawE d U 0 * torusSites d L + 2*d.toReal*signedCharge d L n) -
        scaledSlope d U * signedCharge d L n := by
  have hs := FromZero.realization_expect hy (Y.symm ψ)
  rw [Y.apply_symm_apply] at hs
  have hr := HubbardSurface.polaronR_pos d hu
  have hf : ∀ i, (pureState (d := d) ψ h1).v i ∈ electronSector (V d L × Fin 2) n :=
    fun _ => hψ
  rw [Cut.torusEnergy,FromZero.tilted,FromZero.Patch.avg_plus,FromZero.Patch.avg_real,
    Dense.avg_charge_eq_signedCharge hf,pure_avg,hs,show Cut.m₀ d U = scaledSlope d U from rfl]
  field_simp
  <;> ring

private lemma count_repeat {m : ℕ} (hn : n ≤ 2 * torusSites d L) :
    m ^ d.toNat * n ≤ 2 * torusSites d (m*L) := by
  unfold torusSites at *
  rw [mul_pow,← mul_assoc,mul_comm 2,mul_assoc]
  exact Nat.mul_le_mul_left _ hn

private lemma charge_repeat (d : Dim) (L n m : ℕ) :
    signedCharge d (m*L) (m ^ d.toNat * n) = (m:ℝ)^d.toNat * signedCharge d L n := by
  simp only [signedCharge,torusSites,mul_pow,Nat.cast_mul,Nat.cast_pow,mul_sub]

/-- The energy of one open cube pays for each identical copy. The electron
number, the centering shift and the reference all scale by the copy count. -/
theorem repeat_pure (hu : 0 < U) (hy : Realization (d := d) Y Z U C depth)
    {D : Setup} (hD : ∀ (M : ℕ) [NeZero M] (hM : 4 ∣ M), Applies D U (Cut.potential d U hM))
    (hl : upperSide L) {ψ : Vec d L} (hn : n ≤ 2 * torusSites d L)
    (hψ : ψ ∈ electronSector (V d L × Fin 2) n) (h1 : ‖ψ‖ = 1)
    {δ : ℝ} (hb : openCubeHub d.toNat L U n ≤
      expect (hubbardOp (torusGraph d.toNat L) U) (Y.symm ψ) + δ)
    (he : polaronR d U ^ 2 * δ ≤ ε * ell d U L ^ (d.toNat-1)) :
    Repeated Z U ε (pureState (d := d) ψ h1) := by
  intro m₀
  let m := m₀ + 2
  have hm : 2 ≤ m := by omega
  let _ : NeZero (m*L) := ⟨(Nat.mul_pos (by omega : 0 < m) (NeZero.pos L)).ne'⟩
  have h4 : 4 ∣ m*L := hl.2.trans (dvd_mul_left L m)
  have hev : IsEvenTorusSize (m*L) :=
    ⟨Nat.le_of_dvd (NeZero.pos _) h4,even_iff_two_dvd.mpr ((by decide : 2 ∣ 4).trans h4)⟩
  have ha := hD _ h4
  obtain ⟨Y',hy'⟩ := ha.2.2.2
  have hn' := count_repeat (m := m) hn
  obtain ⟨g,hg,_,_,heq⟩ := sectorValue_realized hu hy' hn'
  refine ⟨m,by omega,by omega,inferInstance,hev,D,_,ha,g,?_,?_⟩
  · have hf : ∀ i, (pureState (d := d) ψ h1).v i ∈ electronSector (V d L × Fin 2) n :=
      fun _ => hψ
    rw [charge,charge,Dense.avg_charge_eq_signedCharge hg,Dense.avg_charge_eq_signedCharge hf,
      charge_repeat]
  have hφ := (hy.2.2.1 n (Y.symm ψ)).mp (by rwa [Y.apply_symm_apply])
  rw [raw_center _ _ hφ ((Y.symm.norm_map ψ).trans h1)] at hb
  have hp := (raw_pack d U hl.1 hm hn).trans
    (mul_le_mul_of_nonneg_left hb (by positivity))
  rw [min_center _ _ hn',charge_repeat] at hp
  have hN : (torusSites d (m*L) : ℝ) = (m:ℝ)^d.toNat * torusSites d L := by
    simp only [torusSites,mul_pow,Nat.cast_mul,Nat.cast_pow]
  rw [heq,torusEnergy_pure hu hy hψ h1]
  simp only [sectorValue,OneDrop.hamiltonian,charge_repeat,hN]
  linarith only [mul_le_mul_of_nonneg_left hp (sq_nonneg (polaronR d U)),
    mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ (m:ℝ)^d.toNat)]

end OneDrop.Clearing
#print axioms OneDrop.Clearing.repeat_pure
