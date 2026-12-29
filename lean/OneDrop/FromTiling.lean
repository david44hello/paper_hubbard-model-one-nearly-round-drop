-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.PhysicalLimit
public import OneDrop.DensePressure
public import FromZero.Ground
public import FromZero.InitialLimit

@[expose] public section
noncomputable section
namespace OneDrop.Dense

open Filter Topology HubbardCoexistence HubbardFerro FixedU
open OneDrop.Torus
open ExactHubbard (Ensemble volume)
open FromZero (Potential Applies RotationAt Realization setupFor)
open scoped Classical

variable {d : Dim} {L : ℕ} [NeZero L] {Z : Potential d L} {U ν c C a ε : ℝ}

/-- The lower estimate required when a finite torus is cut open and
tiled in larger tori. This finite-volume comparison remains an input. -/
def tiling (d : Dim) (U C ε : ℝ) : Prop :=
  ∀ (L : ℕ) [NeZero L], upperSide L → 1 ≤ ell d U L → ∀ n ≤ torusSites d L,
    (Steep.physical d U (density d U L n) - scaledSlope d U * density d U L n) *
      volume d U L - ε * ell d U L ^ (d.toNat-1) -
      C / ell d U L * signedCharge d L n ≤ sectorValue d U L n

def TilingLaw (d : Dim) :=
  ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ U : ℝ in atTop, tiling d U C ε

theorem density_mem (hu : 0 < U) {n : ℕ} (hn : n ≤ torusSites d L) :
    density d U L n ∈ Steep.domain d U := by
  have hv := FromZero.volume_pos d L hu
  have hp := pow_pos (HubbardSurface.polaronR_pos d hu) d.toNat
  refine ⟨(neg_nonpos.mpr hp.le).trans ((charge_sign hu).mpr hn),?_⟩
  rw [density,div_le_iff₀ hv,volume,mul_div_cancel₀ _ hp.ne',signedCharge]
  exact sub_le_self _ (Nat.cast_nonneg n)

theorem unscale (hu : 0 < U) (hn : 1 ≤ ell d U L) (he : 0 ≤ ε)
    (hl : tiling d U C ε) (hL : upperSide L)
    (h : Steep.Bound d U (Steep.physical d U) (scaledSlope d U) ν c 0) :
    steep d U L ν c C ε := by
  intro n hN
  have hp := FromZero.volume_pos d L hu
  have ht := h _ (density_mem hu hN)
  rw [sub_zero] at ht
  have hb := mul_le_mul_of_nonneg_right ht hp.le
  rw [mul_assoc c, max_mul_of_nonneg _ _ hp.le,zero_mul,sub_mul,density,
    div_mul_cancel₀ _ hp.ne',Steep.edge] at hb
  have hface : ell d U L ^ (d.toNat-1) ≤ volume d U L := by
    rw [volume_eq]
    exact pow_le_pow_right₀ hn (Nat.sub_le _ _)
  exact (sub_le_sub (sub_le_sub hb (mul_le_mul_of_nonneg_left hface he)) le_rfl).trans
    (hl L hL hn n hN)

theorem hole_floor (hu : 0 < U) (hn : 1 ≤ ell d U L) (hl : tiling d U C ε)
    (hL : upperSide L) {h : ℕ} (hh : h ≤ torusSites d L)
    (hs : ∀ x ∈ Steep.domain d U, 0 ≤ Steep.physical d U x - scaledSlope d U * x) :
    -(ε * ell d U L ^ (d.toNat-1)) - C/ell d U L * h ≤
      sectorValue d U L (torusSites d L-h) := by
  have h₁ := Nat.sub_le (torusSites d L) h
  have hf := hl L hL hn _ h₁
  have he : signedCharge d L (torusSites d L - h) = (h:ℝ) := by
    rw [signedCharge,Nat.cast_sub hh,sub_sub_cancel]
  rw [he] at hf
  have hpos := mul_nonneg (hs _ (density_mem hu h₁)) (FromZero.volume_pos d L hu).le
  linarith only [hf,hpos]

end OneDrop.Dense
#print axioms OneDrop.Dense.unscale
#print axioms OneDrop.Dense.hole_floor
