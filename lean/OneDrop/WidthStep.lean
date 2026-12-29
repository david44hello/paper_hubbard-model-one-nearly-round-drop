-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.MeshScheme
public import OneDrop.MixBills
public import OneDrop.DensePriceShift
public import OneDrop.PlaneSpendCap
public import OneDrop.WideRates
import Mathlib

@[expose] public section
noncomputable section
namespace OneDrop.Pairs
open Filter Topology HubbardCoexistence HubbardFerro FixedU WeakExchange
open FromZero FromZero.Labels FromZero.Patch FromZero.Leaf
open OneDrop.Torus OneDrop.Boundary
open ExactHubbard (Layout Draw)
open scoped Classical

variable {d : Dim} {L : ℕ} [NeZero L] {A : Trial d L} {f : Vec d L}
    {B : GridPlan d} {S c b ε D F : ℝ}

def Trial.Controls (A : Trial d L) (Z : Potential d L) (z C D τ K γ : ℝ) :=
  ∀ f ∈ sectorH d L A.h, ‖f‖ = 1 → ∀ E₀ : Experiment A f, E₀.valid →
    ∃ E : Experiment A f, E.valid ∧
    ∃ Q : E.PairFamily, (∀ s ω, E.positive s ω → E.isCollar s ω (Q s ω)) ∧
      E.atRadiiCost Z z C D τ K γ Q

def WidthStep (d : Dim) : Prop :=
  ∃ J b₀ : ℝ, 0 < J ∧ 0 < b₀ ∧ ∀ b ∈ Set.Ioc (0:ℝ) b₀,
  ∃ w η ζ C₂ K γ : ℝ, 24 ≤ w ∧ 1/b ≤ w ∧ η ∈ Set.Ioc (0:ℝ) b ∧
    ζ ∈ Set.Ioc (0:ℝ) (1/2) ∧ 1 ≤ C₂ ∧ 0 < K ∧ 0 < γ ∧
    ∀ z ∈ Set.Ioo (0:ℝ) (1/2), ∀ C ≥ (2:ℝ), ∀ P : Parameters,
    P.b = b → P.w = w → P.η = η → P.ζc = ζ → P.ς = 1/32 → P.C₂ = C₂ → 20 ≤ P.M →
    ∀ᶠ S : ℝ in atTop, ProjectedAt d P z C S (J*b) K (z*γ)

/-- The only part which depends on the number of outer shells is the
tail allowance. Its leading coefficient is uniform in all leaf parameters. -/
theorem projected_of_width (h : WidthStep d) : ProjectedChoice d := by
  obtain ⟨J,b₀,hJ,hb₀,step⟩ := h
  let C := max 2 (61450*J*gridFactor d+1)
  have hC : 2 ≤ C := le_max_left _ _
  refine ⟨C,min b₀ (1/16),by linarith only [hC],by positivity,?_⟩
  intro η hη b hb _ z hz M₀ cap loss hcap hloss K hK lim hlim
  obtain ⟨hb',hb''⟩ := le_min_iff.mp hb.2
  obtain ⟨w,q,ζ,C₂,J',γ,hw,hw',hq,hζ,h₂,hJ',hγ,go⟩ := step b ⟨hb.1,hb'⟩
  obtain ⟨M,hM,hM',hprice⟩ := ((eventually_ge_atTop M₀).and
    ((eventually_ge_atTop 20).and (Experiment.allowance_small d hb.1 hJ' hJ))).exists
  let c₄ := min cap (b*η)
  have h₄ : 0 < c₄ := lt_min hcap (mul_pos hb.1 hη.1)
  let P : Parameters := ⟨b,w,q,M,c₄,lim c₄,C₂,K,min loss η,1/32,ζ,
    max (4*((M:ℝ)+4)) (100*w)⟩
  have hp : P.valid d η :=
    ⟨⟨hb.1,hb''.trans_lt (by norm_num)⟩,hw',hq,hM',⟨h₄,min_le_right _ _⟩,h₂,hK,
      ⟨lt_min hloss hη.1,min_le_right _ _⟩,⟨by norm_num [P],by norm_num [P]⟩,hζ,
      le_max_left _ _,le_max_right _ _,lim,hlim,(hlim.1 c₄ h₄).1,le_rfl⟩
  exact ⟨P,rfl,hp,hw,hM,min_le_left _ _,min_le_left _ _,rfl,J*b,J',z*γ,
    (mul_pos hJ hb.1).le,hJ',mul_pos hz.1 hγ,
    hprice.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hb.1.le),
    go z hz C hC P rfl rfl rfl rfl rfl rfl hM'⟩

theorem Trial.scale_eq (A : Trial d L) : A.s₁ = (A.G.q:ℝ)/A.R := by
  simp only [s₁, Layout.scale, Layout.sideAt, A.G.base, one_mul, R]

theorem Trial.radius_mem (A : Trial d L) (r : Absorb.Radii A.G.M) :
    10 ≤ r.val ∧ r.val+10 ≤ A.G.M := by
  obtain ⟨hr,hm⟩ := Finset.mem_Icc.mp r.property
  have := A.hM
  omega

theorem Trial.layer_eq (E : Experiment A f) (Z : Potential d L) (s : A.Leaf f)
    (u : Draw d A.G.q) (r : Absorb.Radii A.G.M) :
    let π := A.interiorLaw s.val r
    let V₀ := A.voidSet s.val u
    π.mean (E.layerEnergy Z s u) =
      π.mean (box Z A.U (mZero d A.U) (filled V₀ (pureState (d := d) (A.vector f s) (E.unit s)))) +
      π.mean (fun I => ExactHubbard.Restore.projectedEnergy (E.read s u).register A.U
        (exchangeDensity d.toNat) (mZero d A.U) (I ∪ V₀)ᶜ) := by
  intro π V₀
  rw [← Law.mean_add]
  rfl

end OneDrop.Pairs
#print axioms OneDrop.Pairs.projected_of_width
#print axioms OneDrop.Pairs.Trial.layer_eq
