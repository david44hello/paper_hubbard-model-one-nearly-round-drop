-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.FrontPhysical
public import OneDrop.FrontRows
public import OneDrop.BandPrice
import Mathlib

@[expose] public section
noncomputable section
namespace OneDrop.Shell.Front

open HubbardCoexistence HubbardCoexistence.Phys HubbardSurface HubbardFerro
open WeakExchange WeakExchange.JointState
open ExactHubbard ExactHubbard.Coherent
open scoped Classical ComplexConjugate InnerProductSpace

variable {d : Dim} {L : ℕ} [NeZero L] {W : Region d L}
  {κ κ' : Type} [Fintype κ] [Fintype κ']
  {F : TJConf (Sites d L) → EuclideanSpace ℂ κ}
  {G : TJConf (Sites d L) → EuclideanSpace ℂ κ'}

open FixedU (V Recorded)
variable {Y : Region d L} {f f' : Ensemble d L} {n n' : ℕ}
  {u : Recorded d L n} {v : Recorded d L n'} {g : TJConf (V d L) → ℝ}

lemma of_same (hL : 4 ∣ L) (hg : IsLocalGauge (torusGraph d.toNat L) g)
    (hp : ∀ i, f.v i ∈ projectedSpace (V d L))
    (hp' : ∀ i, f'.v i ∈ projectedSpace (V d L))
    (hd : ∀ i, FromZero.Patch.Definite (d := d) (f.v i))
    (hd' : ∀ i, FromZero.Patch.Definite (d := d) (f'.v i))
    (hr : f.RecordedBy u) (hr' : f'.RecordedBy v) (hs : Join.Same Y f f')
    (hout : Wᶜ ⊆ Y) (hin : rim d W ⊆ Y) :
    Matches W (projectedFamily u g) (projectedFamily v g) := by
  have he (A : Region d L) (ha : Aᶜ ⊆ Y) :
      SameForm (row A (projectedFamily u g)) (row A (projectedFamily v g)) :=
    outside_of_same hL hg hp hp' hd hd' hr hr' (fun S hS => hs S (hS.trans ha))
  refine ⟨he W hout, fun x hx => edge_match W x (he _ ?_)⟩
  intro y hy
  by_cases h : y = x.val
  · exact h.symm ▸ hin hx
  exact hout (Finset.mem_compl.mpr fun hm =>
    Finset.mem_compl.mp hy (Finset.mem_erase.mpr ⟨h,hm⟩))

end OneDrop.Shell.Front

namespace OneDrop.Shell.Joining
open HubbardCoexistence HubbardFerro HubbardSurface
open WeakExchange (thicken Region rim)
open HubbardRegion (Lattice)

variable {d : Dim} {L q : ℕ} [NeZero L] {a : Parameters d} {s : Drop d}
  {r ζ R S : ℝ} {A : Finset (Lattice d)} {I : Region d L}

lemma CoreScale.sea_band (e : CoreScale a R r S q) (hs : SmoothAt ζ a r s)
    (hA : IsOmega R (region a s) A) :
    ∀ y ∈ thicken d (20*q) (coreSites a r R (202*S) A L),
      ∃ x : ↥A, wrapSite A L x = y ∧ scaledPoint R x.val ∈ deep a r (a.D + 1) := by
  intro y hy
  have hd : a.D+1 ≤ 202*S-2*(20*q)/R := by
    rw [show 2*(20*(q:ℝ))/R = 40*(q/R) by ring]
    linarith only [e.wide,e.Sge,e.upper,a.mesh_pos]
  obtain ⟨z,hz,hz'⟩ := near_core hs hA e.Rpos ((le_add_of_nonneg_right zero_le_one).trans hd) hy
  refine ⟨z,hz,?_⟩
  rw [deep_eq_offset a r (add_nonneg a.depth_pos.le zero_le_one),← level_gt]
  exact hd.trans_lt hz'

lemma band_boundary {Y : Region d L} (hq : 0 < q)
    (hi : Iᶜ ⊆ thicken d (4*q) Y) :
    Iᶜ ⊆ thicken d (20*q) Y ∧ rim d I ⊆ thicken d (20*q) Y := by
  have h₀ : (1:ℝ) ≤ q := by exact_mod_cast hq
  refine ⟨extend_near hi (by linarith only [h₀]),?_⟩
  refine extend_near ((rim_subset_thicken_compl I).trans
    ((WeakExchange.Crude.thicken_mono le_rfl hi).trans
      (WeakExchange.Crude.thicken_thicken_subset _))) ?_
  linarith only [h₀]

end OneDrop.Shell.Joining
#print axioms OneDrop.Shell.Front.of_same
#print axioms OneDrop.Shell.Joining.CoreScale.sea_band
#print axioms OneDrop.Shell.Joining.band_boundary
