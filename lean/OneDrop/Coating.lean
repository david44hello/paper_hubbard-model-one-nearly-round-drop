-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.WallCover
public import OneDrop.CoatKernel
public import OneDrop.WallJoin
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

variable {a : Parameters d} {I : Finset (Lattice d)}

lemma cost_eq_net (a : Parameters d) (s : Drop d) (hs : s.u.IsState) :
    continuumCost a s = net s.u + aCost d * volume.real (region a s) := by
  have hi := hs.trial.density_integral.1
  have hk := hs.trial.kinetic_integral.1
  have hO := isCompact_region a s
  have ho : Integrable ((region a s).indicator (fun _ => (1:ℝ))) volume :=
    (integrable_indicator_iff hO.measurableSet).mpr (integrableOn_const hO.measure_lt_top.ne)
  have hp : Integrable (fun x => s.u.kineticAt x - kappaConst d * s.u.rho x) volume :=
    hk.sub (hi.const_mul _)
  unfold continuumCost net
  rw [integral_add hp (ho.const_mul _),integral_const_mul,integral_indicator hO.measurableSet,
    setIntegral_const,smul_eq_mul,mul_one,integral_sub hk (hi.const_mul _),integral_const_mul]

/-- The data kept after constructing the kernel. These permit sampling the
two parts separately so the interior sea has no normalization error. -/
structure Coating (a : Parameters d) (r : ℝ) (s : Drop d)
    (H : Space d → Bundle ι) (ψ : Space d → ℝ) : Prop where
  kernel : s.K = coatKernel H s.p ψ
  density : ∀ᵐ x ∂volume, s.u.rho x = ‖H x‖^2 + rhoStarConst d * ψ x^2
  supported : ∀ x ∈ closure (coated H ψ), ∀ y ∉ region a s, a.c ≤ dist x y
  interior : ∀ x ∈ deep a r a.D, H x = 0 ∧ ψ x = 1
  wall : ∀ x, ∀ i, pauliProject (s.u.spin x) (H x i) = H x i
  overlap : ∀ x, ψ x ≠ 0 → s.u.spin x = s.p
  unit : ∀ x, ‖s.u.spin x‖ = 1

set_option maxHeartbeats 1500000 in
theorem Mesh.realize
    (h : Mesh a.W r B D a.c b₀ (θ*t) G (projected ε (θ*t) G) ψ (cubesOf a.c I))
    (hs : SmoothSwitch D t₀ C (level a.W r) φ ψ)
    (hp : ‖p‖ = 1) (hb : B+2 < D) (hD : 10 ≤ D)
    (hε : ε ∈ Set.Ioc (0:ℝ) (1/10)) (h₀ : 0 < b₀) (h₁ : b₀ ≤ θ*t)
    (hG : ContDiff ℝ ∞ G) (hf : ∀ x ∈ coreSet a.W r B, ∀ j, pauliProject p (G x j) = G x j)
    (hP : ∀ k : ℕ, k ≤ 4 → ∀ x, b₀^2/8 ≤ ‖momentField G x‖ →
      ‖iteratedFDeriv ℝ k (momentLine G) x‖ ≤ J) (hJ : max 1 J ≤ a.C)
    (hdeep : 5*D+3 ≤ a.D)
    (hradius : ∀ x, -(5*D+3) < level a.W r x → Metric.infDist x (body a r) ≤ a.D)
    (hper : OptimalBalls.perimeter (cubesOf a.c I) ≤ ENNReal.ofReal (a.C * r^(d.toNat-1)))
    (hoff : ∀ x, 5*D+1 < |level a.W r x| → G x = 0)
    (hH : ContDiff ℝ ∞ (projected ε (θ*t) G)) (hcH : HasCompactSupport (projected ε (θ*t) G))
    (hK : ContDiff ℝ ∞ (coatKernel (projected ε (θ*t) G) p ψ))
    (hdK : ∀ k : ℕ, k ≤ 4 → ∀ z, ‖iteratedFDeriv ℝ k
      (coatKernel (projected ε (θ*t) G) p ψ) z‖ ≤ a.C)
    {z : Orbitals d} (hz : z.IsState) (hspin : z.spin = (projects ε θ t G p).n)
    (hd : ∀ᵐ x ∂volume, z.rho x = (projects ε θ t G p).rho x + rhoStarConst d * ψ x ^ 2)
    (hq : ∀ v w : Wave d, (∀ᵐ x ∂volume, ψ x • v x = w x) →
       z.gammaForm v = ‖Splice.response (projects ε θ t G p).A v‖^2 + seaForm p w)
    (hprice : net z + aCost d * volume.real (cubesOf a.c I) ≤
      (surfaceTerm d + ζ) * r^(d.toNat-1)) :
    ∃ s : Drop d, SmoothAt ζ a r s ∧ Coating a r s (projected ε (θ*t) G) ψ := by
  let H := projected ε (θ*t) G
  let O := cubesOf a.c I
  let n := patchSpin b₀ G p
  let P := fun x => Splice.line (n x)
  let N := spinRegion b₀ G (coreSet a.W r B)
  have ho : ∀ᵐ x ∂volume, z.rho x = ‖H x‖^2 + rhoStarConst d * ψ x^2 := by
    filter_upwards [hd] with x hx
    rw [hx,projects_rho_eq]
  have hm : ∀ᵐ x ∂volume, x ∈ z.occupied → x ∈ coated H ψ := by
    filter_upwards [ho] with x hx he
    by_contra ha
    have hh : H x = 0 := by_contra fun hh => ha (Or.inl hh)
    have hy : ψ x = 0 := by_contra fun hy => ha (Or.inr hy)
    exact (ne_of_gt (show 0 < z.rho x from he)) (by simpa [hh,hy] using hx)
  have hoc := hm.mono (fun _ hx hy => h.contains (hx hy))
  have hi (x : Space d) (hx : ψ x ≠ 0) : x ∈ coreSet a.W r B :=
    (show B+1 < D by linarith only [hb]).trans (lt_of_not_ge fun hy => hx (hs.psi_zero x hy))
  have hn (x : Space d) (hx : x ∈ coreSet a.W r B) : n x = p :=
    patchSpin_fixed hp (hf x hx) b₀
  have hv : ∀ᵐ x ∂volume, x ∈ z.occupied → n x = z.spin x := by
    filter_upwards [hm] with x hx hy
    rw [hspin]
    rcases hx hy with hh|hh
    · exact patchSpin_occupied hε h₀ h₁ hh p
    rw [hn x (hi x hh)]
    exact (direction_eq_of_fixed hε (hf x (hi x hh))).symm
  have hunit : ∀ x, ‖n x‖ = 1 := patchSpin_unit hp _ _
  obtain ⟨hstate,hform,hkin,horder⟩ := respin_order z hz O h.compact.measurableSet hoc n hv
    (patchSpin_measurable hG b₀ p).aemeasurable (Eventually.of_forall hunit)
  obtain ⟨Γ,he,hγ⟩ := coatKernel_operator (n := spinAt ε (θ*t) G p) hH hcH hs.psi_smooth
    hs.psi_compact hs.psi_range hp hq
  obtain ⟨hsP,hjP⟩ := patchSpin_jets hp hG (coreSet_open a.W r B) hf (contDiffOn_naturalLine hG) hP
  let s : Drop d := ⟨0,I,N,P,{z with spin := n},Γ,coatKernel H p ψ,p⟩
  have hlev (x) (hx : x ∈ deep a r a.D) : a.D < level a.W r x := by
    rw [deep_eq_offset a r a.depth_pos.le,← level_gt] at hx
    exact hx
  have hsea (x) (hx : x ∈ deep a r a.D) : H x = 0 ∧ ψ x = 1 := by
    have hl := hlev x hx
    have he := hoff x (by linarith only [hl,hdeep,le_abs_self (level a.W r x)])
    exact ⟨(maskApply_zero_and_direction hε _ (G x) p).1 he,hs.psi_one x (by linarith)⟩
  refine ⟨s,⟨hstate,⟨spinRegion_open hG (coreSet_open a.W r B) b₀,h.spin⟩,
    fun x _ => hunit x,fun _ _ _ => rfl,hoc,hsP,hK,he,?_,horder,
    ⟨hstate.trial.density_integral.1,hstate.trial.kinetic_integral.1,hstate.normal_integral.1⟩,
    coatKernel_support H p ψ h.sep,fun k hk x hx => (hjP k hk x hx).trans hJ,
    hdK,fun x hx => hradius x (h.near x hx),hper,hp,?_,?_,?_,?_⟩,
    ⟨rfl,ho,h.sep,hsea,?_,fun x hx => hn x (hi x hx),hunit⟩⟩
  · intro v
    exact (hγ v).trans (congrArg Complex.ofReal (congrFun hform v).symm)
  · intro x hx
    exact h.contains (Or.inr (ne_of_eq_of_ne (hsea x hx).2 one_ne_zero))
  · intro x hx v
    change pauliProject (n x) v = pauliProject p v
    rw [hn x (hi x (ne_of_eq_of_ne (hsea x hx).2 one_ne_zero))]
  · intro x hx y hy v
    change coatKernel H p ψ (x,y) v = gammaP p x y v
    rw [coatKernel,Pi.add_apply,ContinuousLinearMap.add_apply,wallKernel_apply,
      seaKernel_eq_gammaP p (hsea x hx).2 (hsea y hy).2]
    simp [(hsea x hx).1]
  · rw [cost_eq_net a s hstate]
    have hnet : net s.u = net z := by
      unfold net
      have hh : s.u.kineticAt =ᵐ[volume] z.kineticAt := hkin
      rw [integral_congr_ae hh]
      rfl
    rw [hnet]
    exact hprice
  intro x j
  by_cases hh : H x = 0
  · change pauliProject (n x) (H x j) = H x j
    simp [hh,SpinFrame.pauliProject_zero_right]
  change pauliProject (patchSpin b₀ G p x) (H x j) = H x j
  rw [patchSpin_occupied hε h₀ h₁ hh]
  exact pauliProject_maskApply hε _ (G x) (G x) p j

end OneDrop.Shell
#print axioms OneDrop.Shell.Mesh.realize
