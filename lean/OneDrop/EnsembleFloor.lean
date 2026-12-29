-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.StateSplit
public import OneDrop.LiftShell
public import OneDrop.DropEnd
import all OneDrop.LiftShell
import OneDrop.MatchSites
import OneDrop.MatchHops
import FixedU.RemovalLocal
import FromZero.PatchFloor
import HubbardSurface.Sec7TypicalBase
import Mathlib

@[expose] public section
noncomputable section

namespace OneDrop.Shell

open Filter HubbardCoexistence HubbardFerro
open HubbardRegion (Lattice)
open FixedU (V)
open FromZero.Patch (pureState pure_avg)
open scoped Classical

variable {d : Dim} {L : ℕ} [NeZero L] {A : Finset (Lattice d)} {n : ℕ}

private lemma coord_length (a : ZMod L) :
    |torusCoord a| = ((min a.val (L - a.val) : ℕ) : ℤ) := by
  have hv := ZMod.val_lt a
  unfold torusCoord
  split
  · rw [abs_of_nonneg (by omega)]
    omega
  · rw [abs_of_nonpos (by omega)]
    omega

/-- Lift the shortest displacement from an exterior site, even across a seam.
Its lattice endpoint must still be outside the finite region. -/
private lemma near_of_torus_complement {b : ℝ} (x : ↥A) {y : V d L}
    (hy : y ∉ Finset.univ.image (wrapSite A L))
    (hd : torusDist (wrapSite A L x - y) ≤ b) : nearComplement A b x := by
  let v := wrapSite A L x - y
  let z : Lattice d := fun i => x.val i - torusCoord (v i)
  refine ⟨z, ?_, le_trans (le_of_eq ?_) hd⟩
  · intro hz
    apply hy
    refine Finset.mem_image.mpr ⟨⟨z, hz⟩, Finset.mem_univ _, ?_⟩
    funext i
    change ((x.val i - torusCoord (v i) : ℤ) : ZMod L) = y i
    rw [Int.cast_sub, HubbardSurface.Sec7.torusCoord_coe_zmod]
    exact sub_sub_cancel (wrapSite A L x i) (y i)
  · rw [dist_eq_norm, EuclideanSpace.norm_eq, torusDist]
    refine congrArg Real.sqrt (Finset.sum_congr rfl fun i _ => ?_)
    rw [PiLp.sub_apply, Real.norm_eq_abs]
    change |(x.val i : ℝ) - ((x.val i - torusCoord (v i) : ℤ) : ℝ)| ^ 2 = _
    rw [Int.cast_sub, sub_sub_cancel, ← Int.cast_abs, coord_length, Int.cast_natCast]

/-- The vacuum exterior identifies the local count with the total count.
Take the difference in ℤ, allowing either sign of the charge. -/
private lemma signed_charge_of_support {B : Finset (V d L)}
    {φ : Fock (V d L × Fin 2)} (h : φ ∈ electronSector (V d L × Fin 2) n)
    (hs : ∀ X, φ X ≠ 0 → ∀ p ∈ X, p.1 ∈ B) :
    ExactHubbard.chargeOp (d := d) B φ = (((B.card : ℤ) - n : ℤ) : ℂ) • φ := by
  ext X
  rw [ExactHubbard.chargeOp, FixedU.localVacancies_eq (d := d), add_sub_cancel_right,
    LinearMap.sub_apply, PiLp.sub_apply, LinearMap.smul_apply, PiLp.smul_apply,
    Module.End.one_apply, smul_eq_mul, FixedU.localElectrons_apply (d := d),
    ← sub_mul, PiLp.smul_apply, smul_eq_mul, Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
  by_cases hx : φ X = 0
  · simp [hx]
  have hc : X.card = n := Classical.byContradiction fun hne => hx (h X hne)
  rw [Finset.filter_eq_self.mpr (hs X hx), hc]

/-- Use the explicit vacuum lift of `lift_shell` to retain the whole circuit
collar required by `Cut.dropState`, as well as every pulled-back expectation. -/
private lemma lift_shell_drop {ψ : Fock (↥A × Fin 2)}
    (hsize : 2 * padding A + Cut.s₀ d < L)
    (h : ψ ∈ electronSector (↥A × Fin 2) n) (hn : ‖ψ‖ = 1)
    (he : ∀ x : ↥A, nearComplement A (Cut.s₀ d) x → emptyOp x ψ = 0)
    (hd : ∀ x : ↥A, nearComplement A (Cut.s₀ d) x → doubleOp x ψ = 0) :
    let B := Finset.univ.image (wrapSite A L)
    ∃ f : ExactHubbard.Ensemble d L, Cut.dropState B ((B.card : ℤ) - n) f ∧
      ∀ T : FixedU.Op d L, f.avg T = expect (pullOp (spinMap (wrapSite A L)) T) ψ := by
  intro B
  let j := spinMap (wrapSite A L)
  have hj : Function.Injective j := spinMap_injective _ (wrapSite_injective hsize)
  have hφ := lift_sector j hj h
  have hnφ := (norm_lift j hj ψ).trans hn
  have hs : ∀ X, lift j ψ X ≠ 0 → ∀ p ∈ X, p.1 ∈ B := by
    intro Y hY p hp
    obtain ⟨X, rfl, _⟩ := (lift_ne_zero_iff j hj ψ Y).mp hY
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hp
    exact Finset.mem_image_of_mem (wrapSite A L) (Finset.mem_univ q.1)
  refine ⟨pureState (d := d) (lift j ψ) hnφ,
    ⟨fun _ => signed_charge_of_support (d := d) hφ hs, fun _ => hs, ?_⟩,
    fun T => (pure_avg (d := d) hnφ T).trans (expect_pullOp j T ψ).symm⟩
  intro u hu hnear _
  obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hu
  obtain ⟨y, hy, hxy⟩ := hnear
  have hx := near_of_torus_complement x hy hxy
  exact lift_defect (d := d) j hj x (wrapSite A L x) (fun _ => rfl) (he x hx) (hd x hx)

/-- A common lower bound on the positive-weight components survives the
average. The half-filled reference energy is subtracted exactly once. -/
private lemma average_floor {ι : Type} [Fintype ι] {p : ι → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1) (E Q : ι → ℝ) (α μ B H : ℝ)
    (h : ∀ i, 0 < p i → H ≤ α * (E i - μ * Q i - B)) :
    H ≤ α * ((∑ i, p i * E i) - B) - α * μ * (∑ i, p i * Q i) := by
  have hc (c : ℝ) : c = ∑ i, p i * c := by rw [← Finset.sum_mul, hsum, one_mul]
  conv_rhs =>
    rw [hc B, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
  refine (hc H).le.trans (Finset.sum_le_sum fun i _ => ?_)
  rcases (hp i).eq_or_lt with hi | hi
  · simp [← hi]
  exact (mul_le_mul_of_nonneg_left (h i hi) hi.le).trans_eq (by ring)

variable {U : ℝ}

/-- On the defining torus, the charge and the regional Hamiltonian pull
back simultaneously. In particular no error depends on the sector. -/
private lemma lifted_energy (hu : 0 < U) (hL : OneDrop.upperSide L)
    (hsize : 2 * padding A + Cut.s₀ d < L)
    (ψ : Fock (↥A × Fin 2)) (f : ExactHubbard.Ensemble d L)
    (hf : ∀ T : FixedU.Op d L, f.avg T = expect (pullOp (spinMap (wrapSite A L)) T) ψ) :
    let B := Finset.univ.image (wrapSite A L)
    Cut.regionalEnergy (Cut.potential d U hL.2) U B f =
      polaronR d U ^ 2 * (expect (pullOp (spinMap (wrapSite A L)) (regionalOp d U hL.2 B)) ψ -
        OneDrop.slope d U * expect (chargeOp ↥A) ψ - FixedU.rawE d U 0 * A.card) := by
  dsimp only
  rw [Cut.value_drop hu, hf, hf, pullOp_chargeOp_univ (wrapSite_injective hsize),
    Finset.card_image_of_injective _ (wrapSite_injective hsize), Finset.card_univ,
    Fintype.card_coe]
  rfl

/-- Lemma 2.5 for an arbitrary number-conserving state on the physical
region. The threshold is uniform in the dilation, drop and state. -/
theorem ensemble_floor (a : Parameters d) {ε ζ : ℝ} (hε : 0 < ε) (_hζ : 0 < ζ) :
    ∀ᶠ U : ℝ in atTop, ∀ r : ℝ, 1 ≤ r → ∀ s : Drop d, SmoothAt ζ a r s →
      ∀ A : Finset (Lattice d), IsOmega (polaronR d U) (region a s) A →
      ∀ Ξ : ElectronOp ↥A, IsState Ξ → NoBoundaryDefects A (a.c * polaronR d U / 2) Ξ →
        -(ε * r ^ (d.toNat - 1)) ≤ regionalEnergy d U A Ξ := by
  obtain ⟨δ, hδ, hfloor⟩ := Cut.drop_floor d a.c a.C a.mesh_pos a.bound_pos
  have ht := FromZero.Patch.radius_tends d
  filter_upwards [hfloor, eventually_gt_atTop (0 : ℝ),
    ht.eventually_ge_atTop ((Cut.s₀ d : ℝ) * 2 / a.c),
    ht.eventually (hδ.2.eventually_le_const hε)] with U hcut hu hw hsmall
  have hwide : (Cut.s₀ d : ℝ) ≤ a.c * polaronR d U / 2 :=
    (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr ((div_le_iff₀' a.mesh_pos).mp hw)
  intro r hr s hs A hA Ξ hΞ hc
  have hr₀ : 0 < r := zero_lt_one.trans_le hr
  have hgrid := hcut r hr₀ s.origin s.cubes
  dsimp only at hgrid
  rw [gridUnion_eq_region, hA.latticePart_eq] at hgrid
  let L := 4 * (padding A + Cut.s₀ d + 1)
  obtain ⟨hL, hsize⟩ := shell_side (padding A) (Cut.s₀ d)
  let instL : NeZero L := ⟨Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) hsize)⟩
  have hbound := hgrid hs.boundary L hL (fits_of_padding hsize)
  rw [← wrapSite_embedded] at hbound
  have near (x : ↥A) (hx : nearComplement A (Cut.s₀ d) x) :
      nearComplement A (a.c * polaronR d U / 2) x := by
    obtain ⟨y, hy, hxy⟩ := hx
    exact ⟨y, hy, hxy.trans hwide⟩
  obtain ⟨ι, inst, p, m, ψ, hp, hsum, hψ, he, _, h₀, h₂⟩ := state_split_with_defects hΞ
  rw [regionalEnergy, m₀, he, he]
  refine average_floor hp hsum (fun i => expect (finiteRegionalOp d U A) (ψ i))
    (fun i => expect (chargeOp ↥A) (ψ i)) _ _ _ _ ?_
  intro i hi
  obtain ⟨f, hf, htest⟩ := lift_shell_drop (L := L) hsize (hψ i).1 (hψ i).2
    (fun x hx => h₀ x (hc.1 x (near x hx)) i hi)
    (fun x hx => h₂ x (hc.2 x (near x hx)) i hi)
  have hcost := hbound _ f hf
  rw [lifted_energy hu hL hsize (ψ i) f htest, wrapSite_image] at hcost
  exact (neg_le_neg (mul_le_mul_of_nonneg_right hsmall (pow_nonneg hr₀.le _))).trans hcost

#print axioms ensemble_floor

end OneDrop.Shell
