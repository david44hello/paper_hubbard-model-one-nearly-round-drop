-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.LeafMass
public import OneDrop.Replacement
public import OneDrop.FeeTrials

@[expose] public section
noncomputable section
namespace OneDrop.Boundary
open Filter Topology HubbardCoexistence HubbardFerro FixedU WeakExchange ExactHubbard
open FromZero FromZero.Patch FromZero.Leaf FromZero.Labels OneDrop.Torus
open scoped Classical

variable {d : Dim} {L h k M : ℕ} [NeZero L] {G : Layout d L} {Z : Potential d L}
    {ψ : Vec d L} {t : G.Record} {D₀ : Setup} {U S b c δ ε e C₁ α K γ : ℝ}

variable {r : ℕ} {I : Region d L}

theorem interior_le (hu : 0 < U) (hg : standard G U) (hb : b ∈ Set.Ioo (0:ℝ) (1/8))
    (ht : t ∈ leaves G) (hh : h ≤ torusSites d L) (hψ : ψ ∈ sectorH d L h)
    (hn : ‖ψ‖ = 1) (hs : Supported G U b c t ψ)
    (hi : NearDense G t r I) (hr : 10 ≤ r) :
    WeakExchange.vol d (polaronR d U) I ≤ 2/rhoStarConst d * h := by
  refine le_trans ?_ (full_count hu hg hb ht hh hψ hn hs)
  have hR := HubbardSurface.polaronR_pos d hu
  have hc : I.card ≤ (F G t).card * G.q ^ d.toNat := by
    refine (Finset.card_le_card (dense_extent hi hr)).trans (Finset.card_biUnion_le.trans ?_)
    simp only [WeakExchange.Whitney.cube_card (d := d) (Nat.le_of_dvd (NeZero.pos L) G.grid.divides),
      Finset.sum_const,smul_eq_mul,le_refl]
  rw [WeakExchange.vol,div_le_iff₀ (pow_pos hR _)]
  refine (Nat.cast_le.mpr hc).trans_eq ?_
  rw [Nat.cast_mul,Nat.cast_pow,q_scale G hu,mul_pow,mul_assoc]

def rate (d : Dim) (B : ℝ) := B * (2/rhoStarConst d)

theorem mean_fee {B : ℝ} (hB : 0 < B) (hu : 0 < U) (hg : standard G U)
    (hb : b ∈ Set.Ioo (0:ℝ) (1/8)) (ht : t ∈ leaves G) (hh : h ≤ torusSites d L)
    (hψ : ψ ∈ sectorH d L h) (hn : ‖ψ‖ = 1) (hs : Supported G U b c t ψ)
    (hr : 10 ≤ r) (π : Law (Region d L))
    (hπ : ∀ I, 0 < π.weight I → NearDense G t r I) :
    B / ell d U L * π.complRegion.mean (fun I => WeakExchange.vol d (polaronR d U) Iᶜ) ∈
      Set.Icc (0:ℝ) (rate d B * h/ell d U L) := by
  rw [Law.mean_complRegion]
  simp only [compl_compl]
  have hR := HubbardSurface.polaronR_pos d hu
  have hl : 0 < ell d U L := div_pos (Nat.cast_pos.mpr (NeZero.pos L)) hR
  refine ⟨mul_nonneg (by positivity) (π.mean_nonneg fun I => by unfold WeakExchange.vol; positivity),?_⟩
  have hv := π.mean_le fun I hI => interior_le hu hg hb ht hh hψ hn hs (hπ I hI) hr
  rw [Law.mean_const] at hv
  exact (mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ B/ell d U L)).trans_eq
    (by unfold rate; ring)

end OneDrop.Boundary
#print axioms OneDrop.Boundary.mean_fee
