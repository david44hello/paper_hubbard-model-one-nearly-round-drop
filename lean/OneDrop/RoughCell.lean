-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.Shell
public import RoundDrop.FacesPresent
public import RoundDrop.Witness
public import RoundDrop.StateTrace
import Mathlib

@[expose] public section
noncomputable section
namespace OneDrop.Shell

open MeasureTheory Filter Topology HubbardCoexistence HubbardFerro HubbardSurface
open HubbardRegion (Space Spinor Direction Lattice pauliProject)
open RoundDrop RoundDrop.Faces
open scoped Classical ENNReal InnerProductSpace ContDiff

variable {d : Dim} {W : Poly d} {r s : ℝ} {c : Layer d}
/-- The minimum distance to the supporting planes, positive in the polytope. -/
def level (W : Poly d) (r : ℝ) (x : Space d) : ℝ :=
  let _ := W.has_face
  r*W.r - inner ℝ x (W.ν (closest W.ν x))

lemma level_lip (W : Poly d) (r : ℝ) : LipschitzWith 1 (level W r) := by
  let _ := W.has_face
  have upper (x y : Space d) :
      inner ℝ x (W.ν (closest W.ν x)) - inner ℝ y (W.ν (closest W.ν y)) ≤ dist x y := by
    rw [dist_eq_norm]
    exact (sub_le_sub_left (closest_ge W.ν y (closest W.ν x)) _).trans (slab_dist (W.unit _) x y)
  refine lipschitzWith_iff_dist_le_mul.mpr fun x y => ?_
  rw [Real.dist_eq,NNReal.coe_one,one_mul,abs_le]
  unfold level
  have h := upper y x
  rw [dist_comm] at h
  constructor <;> linarith [upper x y]

lemma level_gt (W : Poly d) (r u : ℝ) :
    {x | u < level W r x} = Faces.body W.ν (r*W.r-u) := by
  let _ := W.has_face
  ext x
  change u < r*W.r - inner ℝ x (W.ν (closest W.ν x)) ↔ ∀ k, inner ℝ x (W.ν k) < r*W.r-u
  exact ⟨fun h k => (closest_ge W.ν x k).trans_lt (lt_sub_comm.mp h),
    fun h => lt_sub_comm.mp (h _)⟩

lemma level_mem (W : Poly d) (r : ℝ) :
    {x | 0 < level W r x} = Faces.body W.ν (r*W.r) := by
  rw [level_gt,sub_zero]

lemma poly_lip (W : Poly d) (r : ℝ) {x y : Space d} :
    level W r x - level W r y ≤ dist x y := by
  have h := (level_lip W r).dist_le_mul x y
  rw [NNReal.coe_one,one_mul,Real.dist_eq] at h
  exact (le_abs_self _).trans h

def thickness (d : Dim) (s : ℝ) := 2 + Real.sqrt (d.toNat:ℝ) * s

lemma fits_layer {ι : Type} {q : ι → Tile d} [Nonempty (Fin W.m)]
    (hs : 1 ≤ s) (hf : Fits s q (cutoff W.ν (r*W.r)))
    {x : Space d} (hx : x ∈ covered s q) :
    |level W r x| ≤ thickness d s := by
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hx
  have hr := tile_radius hs hi
  let y := EuclideanSpace.single (firstAxis d) (-(1/2) : ℝ)
  have hy : ‖y‖ = 1/2 := by simp [y]
  have hinside : (q i).place y ∈ (q i).box s := by
    rw [Tile.box,Set.mem_preimage,Tile.coord_place]
    intro j
    have h := PiLp.norm_apply_le y j
    rw [Real.norm_eq_abs,hy] at h
    exact h.trans_lt (by linarith)
  have hw := hf.flat i _ hinside
  rw [Tile.coord_place,show wall y = 1/2 by norm_num [wall,y]] at hw
  change min 1 (max (level W r ((q i).place y)) 0) = 1/2 at hw
  have he : level W r ((q i).place y) = 1/2 := by
    rcases le_total (max (level W r ((q i).place y)) 0) 1 with h|h
    · rw [min_eq_right h] at hw
      rcases le_total (level W r ((q i).place y)) 0 with h'|h'
      · rw [max_eq_right h'] at hw; linarith
      rwa [max_eq_left h'] at hw
    rw [min_eq_left h] at hw; linarith
  have hd : dist x ((q i).place y) ≤ Real.sqrt (d.toNat:ℝ)*s+1/2 := by
    refine (dist_triangle x (q i).p _).trans (add_le_add ?_ ?_)
    · rwa [dist_eq_norm]
    rw [dist_comm,Tile.place,dist_eq_norm,add_sub_cancel_right,LinearIsometryEquiv.norm_map,hy]
  have hb := (level_lip W r).dist_le_mul x ((q i).place y)
  rw [NNReal.coe_one,one_mul,he,Real.dist_eq,abs_le] at hb
  rw [abs_le]
  unfold thickness
  constructor <;> linarith only [hb,hd]

/-- A trial before smoothing. Only the boundary layer is arbitrary. -/
structure Rough (ζ : ℝ) (W : Poly d) (r B : ℝ) (p : Direction) (u : Orbitals d) : Prop where
  state : u.IsState
  unit : ‖p‖ = 1
  cost : u.excess ≤ (surfaceTerm d + ζ) * r^(d.toNat-1)
  empty : ∀ᵐ x ∂volume, level W r x < -B → u.rho x = 0 ∧ u.kineticAt x = 0
  interior : ∀ᵐ x ∂volume, B < level W r x →
    u.rho x = rhoStarConst d ∧
    u.kineticAt x = kappaConst d*rhoStarConst d-aCost d ∧ u.spin x = p

/- In the stronger gluing assertion the state also keeps the spin
of the layer on the plateau of the cut sea. -/
lemma spin_resolution (c : Layer d) (hc : c.Valid) (hcs : HasCompactSupport c.ψ) :
    ∃ u : Orbitals d, u.IsState ∧ u.rho =ᵐ[volume] c.rho ∧
      u.kineticAt =ᵐ[volume] c.kineticAt ∧ u.spin = c.spin ∧ Diagonal c hc u := by
  obtain ⟨F,hF⟩ := presentations d c hc hcs
  obtain ⟨u,hu,_⟩ := RoundDrop.Splice.Frame.diagonalize hF.sobolev
  have hd := hF.diagonal hu
  have hr := density_trace d c hc hcs u hd
  have hs := (hd.state_with_spin hcs hr).1
  have he : {u with spin := c.spin} = u := by rw [← hF.spin,← hu.spin]
  rw [he] at hs
  refine ⟨u,hs,hr,hu.energy.trans ?_,hu.spin.trans hF.spin,hd⟩
  filter_upwards [hu.density.symm.trans hr,hF.grad] with x hx hg
  have ho : x ∈ F.occupied ↔ x ∈ c.occupied := by
    change 0 < F.rho x ↔ _
    rw [hx,positive_layer hc]
  have hp : F.P x = lineAt c x := by simp only [Splice.Frame.P,lineAt,hF.spin,ho]
  rw [Splice.Frame.kinetic,hp]
  exact hg

end OneDrop.Shell
#print axioms OneDrop.Shell.spin_resolution
#print axioms OneDrop.Shell.fits_layer
