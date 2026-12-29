-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.WallSmooth
public import OneDrop.PolyCover
public import OneDrop.TrialSupport
public import OneDrop.MaskJet
import Mathlib

@[expose] public section
noncomputable section
namespace OneDrop.Shell

open MeasureTheory Filter Topology HubbardCoexistence HubbardFerro HubbardSurface
open HubbardRegion (Space Spinor Direction Lattice pauliProject)
open RoundDrop RoundDrop.Faces
open scoped Classical ENNReal InnerProductSpace ContDiff

open OneDrop.Transfer

variable {d : Dim} {W : Poly d} {r s : ℝ} {c : Layer d}

variable {ζ B D C t : ℝ} {p : Direction} {φ ψ : Space d → ℝ} {w : Layer d} {u v : Orbitals d}

open HubbardSurface.Sec1
variable {M₀ V : ℝ}

open HubbardRegion (alpha alpha_pos alpha_le_one)
open OneDrop.Nodal (HilbertH1 total gradSq)
variable {ι : Type} [Fintype ι] {f : Space d → Bundle ι}
    {g : Fin d.toNat → Space d → Bundle ι} {n : Space d → Direction} {A : Set (Space d)}
    {U δ : ℝ}

open OneDrop.SmoothShift (dir smooth)
variable {K : Space d → ℝ} {G : Space d → Bundle ι} {θ ε t₀ m Λ J : ℝ}

variable {b b₀ c₀ H₀ : ℝ} {O : Set (Space d)} {H : Space d → Bundle ι}

def coated (H : Space d → Bundle ι) (ψ : Space d → ℝ) : Set (Space d) :=
  Function.support H ∪ Function.support ψ

def cubesOf (c : ℝ) (I : Finset (Lattice d)) :=
  ⋃ k ∈ I, closedCell (0 : Space d) c k

lemma compact_cubes (c : ℝ) (I : Finset (Lattice d)) : IsCompact (cubesOf c I) := by
  have he : cubesOf c I = Cut.gridUnion d c 0 I := by
    ext x
    simp only [cubesOf,closedCell,Cut.gridUnion,Set.mem_ofPred_eq,Set.mem_iUnion,exists_prop]
  rw [he]
  exact Cut.isCompact_gridUnion c 0 I

def coreSet (W : Poly d) (r B : ℝ) := {x | B+1 < level W r x}

lemma coreSet_open (W : Poly d) (r B : ℝ) : IsOpen (coreSet W r B) :=
  isOpen_lt continuous_const (level_lip W r).continuous

structure Mesh (W : Poly d) (r B D c₀ b₀ b : ℝ) (G H : Space d → Bundle ι)
    (ψ : Space d → ℝ) (O : Set (Space d)) : Prop where
  compact : IsCompact O
  contains : coated H ψ ⊆ O
  sep : ∀ x ∈ closure (coated H ψ), ∀ y ∉ O, c₀ ≤ dist x y
  near : ∀ x ∈ O, -(5*D+3) < level W r x
  spin : O ⊆ spinRegion b₀ G (coreSet W r B)
  thick : ∀ x ∈ O, x ∉ coreSet W r B → b^2/4 ≤ ‖G x‖^2

lemma mesh_size (hb₀ : 0 < b₀) (hJ : 0 < J) :
    ∃ c : ℝ, 0 < c ∧ 6*c ≤ 1 ∧ J*(6*c) ≤ b₀^2/4 := by
  let c := min (1/6) (b₀^2/(24*J))
  have h₁ : c ≤ 1/6 := min_le_left _ _
  have h₂ : c ≤ b₀^2/(24*J) := min_le_right _ _
  exact ⟨c,by unfold c; positivity,by linarith only [h₁],
    by linarith only [(le_div_iff₀ (by positivity)).mp h₂]⟩

lemma make_mesh (hD : 10 ≤ D) (hB : B+2 < D)
    (hs : SmoothSwitch D t₀ C (level W r) φ ψ)
    (hε : ε ∈ Set.Ioc (0:ℝ) (1/10)) (hb₀ : 0 < b₀) (hb : b₀ ≤ b)
    (hc : 0 < c₀) (hc' : 6*c₀ ≤ 1) (hJ : 0 < J) (hcJ : J*(6*c₀) ≤ b₀^2/4)
    (hG : ContDiff ℝ ∞ G) (hm : ∀ x, ‖iteratedFDeriv ℝ 1 (momentField G) x‖ ≤ J)
    (hoff : ∀ x, 5*D+1 < |level W r x| → G x = 0)
    (hO : IsCompact O)
    (hsep : ∀ x ∈ closure (coated (projected ε b G) ψ), ∀ y ∉ O, c₀ ≤ dist x y)
    (hnear : ∀ x ∈ O, ∃ y ∈ coated (projected ε b G) ψ, dist x y ≤ 6*c₀) :
    Mesh W r B D c₀ b₀ b G (projected ε b G) ψ O := by
  have hsm : ContDiff ℝ ∞ (momentField G) :=
    contDiff_M.comp ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι => Spinor)).contDiff.comp hG)
  have hl : LipschitzWith ⟨J,hJ.le⟩ (momentField G) := by
    refine lipschitzWith_of_nnnorm_fderiv_le (hsm.differentiable (by simp)) fun x => ?_
    change ‖fderiv ℝ (momentField G) x‖ ≤ J
    rw [← norm_iteratedFDeriv_one]
    exact hm x
  have hthick (x) (hx : x ∈ O) (hy : x ∉ coreSet W r B) : b^2/4 ≤ ‖momentField G x‖ := by
    obtain ⟨y,hy',hd⟩ := hnear x hx
    have hh : level W r x ≤ B+1 := le_of_not_gt hy
    have hk : level W r y - level W r x ≤ 6*c₀ :=
      (poly_lip W r).trans ((dist_comm ..).le.trans hd)
    have hne : projected ε b G y ≠ 0 :=
      hy'.resolve_right (fun hz => hz (hs.psi_zero y (by linarith only [hh,hk,hc',hB])))
    have hs' : ‖momentField G y‖ - ‖momentField G x‖ ≤ b₀^2/4 := by
      refine (norm_sub_norm_le _ _).trans ?_
      rw [← dist_eq_norm,dist_comm]
      exact (hl.dist_le_mul x y).trans ((mul_le_mul_of_nonneg_left hd hJ.le).trans hcJ)
    linarith only [hs',pow_le_pow_left₀ hb₀.le hb 2,moment_bound hε hne]
  refine ⟨hO,?_,hsep,?_,?_,fun x hx hy => (hthick x hx hy).trans (norm_M_le_bundle _)⟩
  · intro x hx
    exact by_contra (fun hn => hc.not_ge ((hsep x (subset_closure hx) x hn).trans_eq (dist_self x)))
  · intro x hx
    obtain ⟨y,hy,hd⟩ := hnear x hx
    have hdy : level W r y - level W r x ≤ 1 :=
      (poly_lip W r).trans ((dist_comm ..).le.trans (hd.trans hc'))
    rcases hy with hy|hy
    · have hk : |level W r y| ≤ 5*D+1 := by
        by_contra! hn
        exact hy (norm_le_zero_iff.mp ((norm_maskApply_le hε _ (G y) (G y)).trans_eq
          (norm_eq_zero.mpr (hoff y hn))))
      linarith only [hdy,(abs_le.mp hk).1]
    have hk := lt_of_not_ge fun he => hy (hs.psi_zero y he)
    linarith only [hdy,hk,hD]
  intro x hx
  by_cases he : x ∈ coreSet W r B
  · exact Or.inr he
  exact Or.inl (show b₀^2/8 < ‖momentField G x‖ by
    linarith only [sq_pos_of_pos hb₀,pow_le_pow_left₀ hb₀.le hb 2,hthick x hx he])

lemma Mesh.volume_le (h : Mesh W r B D c₀ b₀ (θ*t) G H ψ O)
    (hu : Rough ζ W r B p u) (hreg : Regular f G A V Λ t θ)
    (ha : ∀ᵐ x ∂volume, x ∈ A → x ∈ u.occupied) :
    volume.real O ≤ volume.real u.occupied + 4*θ^2*V := by
  let a := (θ*t)^2/4
  have hp : 0 < a := div_pos (pow_pos (mul_pos hreg.ratio.1 hreg.radius.1) _) (by norm_num)
  have ho := h.compact.measurableSet
  have h₁ : Integrable (O.indicator fun _ => a) volume :=
    (integrable_indicator_iff ho).mpr (integrableOn_const h.compact.measure_lt_top.ne)
  have h₂ : Integrable (u.occupied.indicator fun _ => a) volume :=
    (integrable_indicator_iff₀ hu.state.occ).mpr (integrableOn_const hu.state.measure)
  have h₃ : Integrable (fun x => ‖G x - f x‖^2) volume :=
    ((hreg.smooth.continuous.memLp_of_hasCompactSupport hreg.compact).sub hreg.square).norm.integrable_sq
  have hh : (∫ x, O.indicator (fun _ => a) x) ≤
      ∫ x, u.occupied.indicator (fun _ => a) x + ‖G x - f x‖^2 := by
    refine integral_mono_ae h₁ (h₂.add h₃) ?_
    filter_upwards [hu.interior,ha] with x hx hy
    by_cases ho' : x ∈ O
    · rw [Set.indicator_of_mem ho']
      by_cases hu' : x ∈ u.occupied
      · rw [Set.indicator_of_mem hu']
        exact le_add_of_nonneg_right (sq_nonneg _)
      have hn : x ∉ coreSet W r B := by
        intro hB
        exact hu' (show 0 < u.rho x from (rhoStarConst_pos d).trans_eq
          (hx ((lt_add_one B).trans hB)).1.symm)
      rw [Set.indicator_of_notMem hu',zero_add,hreg.support x (mt hy hu'),sub_zero]
      exact h.thick x ho' hn
    rw [Set.indicator_of_notMem ho']
    exact add_nonneg (Set.indicator_nonneg (fun _ _ => hp.le) x) (sq_nonneg _)
  rw [integral_add h₂ h₃,integral_indicator ho,integral_indicator₀ hu.state.occ,
    setIntegral_const,setIntegral_const,smul_eq_mul,smul_eq_mul] at hh
  apply le_of_mul_le_mul_right _ hp
  exact hh.trans ((add_le_add le_rfl hreg.residual).trans_eq (by unfold a; ring))

end OneDrop.Shell
#print axioms OneDrop.Shell.make_mesh
#print axioms OneDrop.Shell.Mesh.volume_le
