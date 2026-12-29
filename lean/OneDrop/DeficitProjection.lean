-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.ConstantTilt
public import OneDrop.DenseShort
public import FromZero.CollarDefects
import Mathlib

@[expose] public section
noncomputable section
namespace OneDrop.Boundary
open Filter Topology HubbardCoexistence HubbardFerro FixedU WeakExchange ExactHubbard
open FromZero FromZero.Patch FromZero.Leaf FromZero.Labels OneDrop.Torus
open scoped Classical

variable {d : Dim} {L h k M : ℕ} [NeZero L] {G : Layout d L} {Z : Potential d L}
    {ψ : Vec d L} {t : G.Record} {D₀ : Setup} {U S b c δ ε e C₁ α K γ : ℝ}

variable {D z ν p : ℝ}

/-- The excess of the total charge over a proposed upper density
on the full cubes. The real-valued difference can have either sign. -/
def deficit (G : Layout d L) (U ν : ℝ) (h : ℕ) (t : G.Record) :=
  (h:ℝ) - (1+ν) * (rhoStarConst d *
    WeakExchange.vol d (polaronR d U) ((F G t).biUnion (WeakExchange.cube G.q)))

set_option maxHeartbeats 900000 in
theorem tilted_charge {I : SetOfSites d L} {r : ℕ} (hz : Applies D₀ U Z) (hu : 0 < U)
    (hg : standard G U) (hb : b ∈ Set.Ioo (0:ℝ) (1/8))
    (ht : t ∈ leaves G) (hh : h ≤ torusSites d L) (hψ : ψ ∈ sectorH d L h)
    (hn : ‖ψ‖ = 1) (hs : Supported G U b c t ψ)
    (hi : NearDense G t r I) (hr : 10 ≤ r) (hm : r+10 ≤ G.M) (u : Draw d G.q)
    (hα : 0 < α) (hz' : 0 < z) (hν : 0 ≤ ν) (hp : p ≤ (1+ν)*rhoStarConst d*z)
    (hcross : z * crossFactor d ≤ ε * (polaronR d U ^ 2 * U))
    (hband : z * bandCost d G.M (G.scale U 0) ≤ unitPrice d b α)
    (hJ : z * (2 * G.scale U 0 ^ (d.toNat+2)) ≤ ε * (polaronR d U ^ 2 * U)) :
    let f := filled (voidSide G t u) (pureState (d := d) ψ hn)
    box Z U (mZero d U + z) f I + p * regionVol (d := d) U I + z * deficit G U ν h t ≤
      box Z U (mZero d U) f I + unitPrice d b α * area G U t ψ +
        ε * (pairs G U t ψ + path G U b c t ψ) := by
  intro f
  have hgap := void_gap hi hr u
  have hsub : I ⊆ (voidSide G t u)ᶜ := fun _ hx =>
    Finset.mem_compl.mpr (Finset.disjoint_left.mp hgap.disjoint hx)
  have heq : Same I f (pureState (d := d) ψ hn) :=
    fun _ h => filled_same _ _ _ (h.trans hsub)
  rw [box_same hz.2.2.1 heq,box_same hz.2.2.1 heq,
    box_slope Z U (mZero d U) (mZero d U + z), add_sub_cancel_left,pure_avg]
  have hc := mul_le_mul_of_nonneg_left (dense_short hu hg hb ht hh hψ hn hs hi hr hm) hz'.le
  have hρ := HubbardSurface.Sec1.rhoStarConst_pos d
  have hvol : regionVol (d := d) U I ≤
      WeakExchange.vol d (polaronR d U) ((F G t).biUnion (WeakExchange.cube G.q)) :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card (dense_extent hi hr)))
      (pow_nonneg (HubbardSurface.polaronR_pos d hu).le _)
  have hR := HubbardSurface.polaronR_pos d hu
  have hprice := mul_le_mul hp hvol (by unfold regionVol; positivity) (by positivity)
  have hpair := mul_le_mul_of_nonneg_right hcross (avg_nonnegative ψ (selected_nn (collar G t)))
  have hj := mul_le_mul_of_nonneg_right hJ (avg_nonnegative ψ (J_nonnegative G hu b c t))
  have hpay : 0 ≤ FromZero.avg (d := d) ψ (P G U t) :=
    avg_nonnegative ψ (fun X => pay_nonnegative G hu t X _)
  have hbase : 0 < unitPrice d b α := mul_pos hα (Real.rpow_pos_of_pos hb.1 _)
  have hcost := (mul_le_mul_of_nonneg_right hband hpay).trans
    (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hpay (one_le_pow₀
      hg.2.2.2.1 (n := d.toNat-1))) hbase.le)
  unfold deficit area pairs path
  linarith only [hprice,hpair,hj,hcost,hc]

def DeficitProjection (G : Layout d L) (Z : Potential d L) (U b c α D K γ ν z : ℝ) :=
  ∀ h ≤ torusSites d L, ∀ t ∈ leaves G, ∀ ψ ∈ sectorH d L h,
    Supported G U b c t ψ → ∀ hn : ‖ψ‖ = 1, ∀ u : Draw d G.q,
    let A := voidSide G t u
    let f := filled A (pureState (d := d) ψ hn)
    ∀ n : ℕ, ∀ P₀ : Recorded d L n, f.RecordedBy P₀ →
    ∃ g : V d L → ℝ, (∀ a, 0 ≤ g a) ∧
    (∀ a ∈ eligible G t, g a ≤ 2 * G.scale U 0 ^ d.toNat) ∧
    ∀ r : ℕ, 10 ≤ r → r+10 ≤ G.M → ∃ I : SetOfSites d L, NearDense G t r I ∧
      6 * unitPrice d b α * area G U t ψ + z * deficit G U ν h t + γ * ∑ a ∈ earns G t r, g a ≤
      box Z U (mZero d U) f I +
      Restore.projectedEnergy P₀ U (exchangeDensity d.toNat) (mZero d U) (I ∪ A)ᶜ +
      chargePrice G t r U (priceTarget d b α) K g +
      priceSlack d b α / 2 * (pairs G U t ψ + path G U b c t ψ) + D*h/ell d U L

set_option maxHeartbeats 1200000 in
theorem project_deficit (hz : Applies D₀ U Z) (hu : 0 < U) (hg : standard G U)
    (hb : b ∈ Set.Ioo (0:ℝ) (1/8)) (hα : 0 < α) (hz' : 0 < z) (hν : 0 ≤ ν)
    (hp : p ≤ (1+ν)*rhoStarConst d*z)
    (hcross : z * crossFactor d ≤ priceSlack d b α/8 * (polaronR d U ^ 2 * U))
    (hband : z * bandCost d G.M (G.scale U 0) ≤ unitPrice d b α)
    (hJ : z * (2 * G.scale U 0 ^ (d.toNat+2)) ≤ priceSlack d b α/8 * (polaronR d U ^ 2 * U))
    (h : Tilted G Z U b c α D K γ (mZero d U + z) p) :
    DeficitProjection G Z U b c α D K γ ν z := by
  intro i hh t ht ψ hψ hs hn u V f n P₀ hrec
  obtain ⟨g,hg₀,hcap,hg'⟩ := h i hh t ht ψ hψ hs hn u n P₀ hrec
  refine ⟨g,hg₀,hcap,?_⟩
  intro r hr hm
  obtain ⟨I,hi,he⟩ := hg' r hr hm
  refine ⟨I,hi,?_⟩
  have hf := tilted_charge hz hu hg hb ht hh hψ hn hs hi hr hm u hα hz' hν hp hcross hband hJ
  dsimp only [f,V] at *
  linarith only [he,hf]

end OneDrop.Boundary
#print axioms OneDrop.Boundary.project_deficit
