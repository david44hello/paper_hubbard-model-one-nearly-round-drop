-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.LeafMass
public import OneDrop.VoidCharge
public import OneDrop.VoidShift
public import OneDrop.VoidSize
public import OneDrop.SecondLeaf
public import FromZero.ProjectedGain

@[expose] public section
noncomputable section
namespace OneDrop.Boundary
open Filter Topology HubbardCoexistence HubbardFerro FixedU WeakExchange ExactHubbard
open FromZero FromZero.Patch FromZero.Leaf FromZero.Labels OneDrop.Torus
open scoped Classical

variable {d : Dim} {L h k M : ℕ} [NeZero L] {G : Layout d L} {Z : Potential d L}
    {ψ : Vec d L} {t : G.Record} {D₀ : Setup} {U S b c δ ε e C₁ α K γ : ℝ}

def voidRate (d : Dim) (C₁ : ℝ) := 2*C₁ + 2/rhoStarConst d

def voidBand (G : Layout d L) (U : ℝ) :=
  volumeFee G U + collarFactor d G.M (G.scale U 0)

private lemma reference_fraction (hu : 0 < U) (A : SetOfSites d L)
    (he : undopedValue d U L ≤ 1 * ell d U L ^ (d.toNat-1)) :
    ((A.card:ℝ) / (torusSites d L:ℝ)) * undopedValue d U L ≤
      regionVol (d := d) U A / ell d U L := by
  have hv := FromZero.volume_pos d L hu
  have hN := torusSites_pos_real d (L := L)
  have hr := HubbardSurface.polaronR_pos d hu
  have h₁ := (div_le_div_iff_of_pos_right hv).mpr he
  rw [one_mul,Dense.face_div_volume hu] at h₁
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left h₁
    (show 0 ≤ regionVol (d := d) U A by unfold regionVol; positivity)).trans_eq ?_)
  · rw [volume,regionVol]
    field_simp
  ring

def VoidBound (G : Layout d L) (Z : Potential d L) (U b c C₁ δ : ℝ) : Prop :=
  ∀ e : ℝ, Admissible d U L C₁ e →
  ∀ h ≤ torusSites d L, ∀ t ∈ leaves G, ∀ ψ ∈ sectorH d L h,
    Supported G U b c t ψ → ∀ hn : ‖ψ‖ = 1,
    ∃ u : Draw d G.q, e ≤
      FromZero.Patch.energy Z U (mZero d U) (pureState (d := d) ψ hn) (voidSide G t u) +
        voidRate d C₁ * h / ell d U L +
        δ * (area G U t ψ + pairs G U t ψ + path G U b c t ψ)

set_option maxHeartbeats 1100000 in
theorem void_bound (hz : Applies D₀ U Z) (hu : 0 < U) (hc : 0 < C₁) (hd : 0 < δ)
    (hU : 4*d.toReal ≤ U) (hμ : 0 ≤ mZero d U - 2*C₁/ell d U L)
    (he : undopedValue d U L ≤ 1 * ell d U L ^ (d.toNat-1))
    (hg : standard G U) (hb : b ∈ Set.Ioo (0:ℝ) (1/8))
    (hq : Cheap G D₀ U (δ/2)) (hv : voidBand G U / ell d U L ≤ δ/2)
    (hcross : 2*C₁/ell d U L * crossFactor d ≤ δ/2 * (polaronR d U ^ 2 * U)) :
    VoidBound G Z U b c C₁ δ := by
  intro e ha h hh t ht ψ hψ hsup hn
  have hM := hg.2.2.1
  have hscale := hg.2.2.2.1
  have h₄ : 4 ≤ G.q := (Nat.succ_le_succ D₀.hs).trans hq.1
  obtain ⟨s,hs⟩ := shift_floor hz hu ha hU hμ (voidCore G t) (pureState (d := d) ψ hn)
  obtain ⟨u,hu'⟩ := offset_fits h₄ s
  refine ⟨u,?_⟩
  dsimp only at hs
  rw [← hu', patch_shift Z hu] at hs
  have hfee := surface_absorb hu hscale hM hq (half_pos hd) hn t
  have hdef := defects_absorb hu hM hq u hh hψ hn hsup
  have hl : 0 < ell d U L := div_pos (Nat.cast_pos.mpr (NeZero.pos L))
    (HubbardSurface.polaronR_pos d hu)
  have href := (reference_fraction hu (voidCore G t)ᶜ he).trans
    (div_le_div_of_nonneg_right ((void_volume hu hM hscale t hn).trans
      (add_le_add (interior_charge hu hg hb ht hh hψ hn hsup) le_rfl)) hl.le)
  have hpaid := FromZero.avg_nonnegative ψ (f := P G U t) (fun _ => pay_nonnegative G hu t _ _)
  have hsurf : FromZero.avg (d := d) ψ (P G U t) ≤ area G U t ψ :=
    le_mul_of_one_le_left hpaid (one_le_pow₀ hscale)
  have hm := (mul_le_mul_of_nonneg_right hv hpaid).trans
    (mul_le_mul_of_nonneg_left hsurf (half_pos hd).le)
  have hshift := mul_le_mul_of_nonneg_left (void_charge (t := t) hM hh hψ hn u)
    (by positivity : 0 ≤ 2*C₁/ell d U L)
  have hc₁ := mul_le_mul_of_nonneg_right hcross (FromZero.avg_nonnegative ψ (selected_nn (collar G t)))
  have hpath := mul_nonneg hd.le (costs_nonneg G hu b c t ψ).2.1
  unfold voidBand at hm
  simp only [voidSide,Low.translated,pairs,voidRate,div_eq_mul_inv] at hs hfee hdef href hm hshift hc₁ hpath ⊢
  linarith only [hs,hfee,hdef,href,hm,hshift,hc₁,hpath]

end OneDrop.Boundary
#print axioms OneDrop.Boundary.void_bound
