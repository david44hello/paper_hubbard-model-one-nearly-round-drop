-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.SteepProof
public import OneDrop.SectorComplete
public import FromZero.Ground
public import FromZero.InitialLimit
public import FixedU.Endpoint
public import FixedU.HConvex
public import WeakExchange.Rounding

@[expose] public section
noncomputable section
namespace OneDrop.Steep

open Filter Topology HubbardCoexistence HubbardFerro FixedU
open WeakExchange (side side_top side_size rounded rounded_le density_rounded)
open scoped Classical
variable {d : Dim} {U : ℝ} {E : ℝ → ℝ}

open HubbardSurface.Sec1 (rhoStarConst_pos)
open FromZero (initial mZero)

theorem pos_convex (hu : 0 < U) (hE : Limit d U E) :
    ConvexOn ℝ (Set.Icc 0 (polaronR d U ^ d.toNat)) E := by
  let V := polaronR d U ^ d.toNat
  have hp : 0 < V := pow_pos (HubbardSurface.polaronR_pos d hu) _
  have hcv := (FixedU.thermodynamicH d hu).2.1
  have hm {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) V) :
      x/V ∈ Set.Icc (0:ℝ) 1 := ⟨div_nonneg hx.1 hp.le,(div_le_one hp).mpr hx.2⟩
  refine ⟨convex_Icc _ _,?_⟩
  intro x hx y hy a b ha hb h
  have hxy := convex_Icc (0:ℝ) V hx hy ha hb h
  have he := hcv.2 (hm hx) (hm hy) ha hb h
  rw [ScaleGap.eq_hubEnergy hu hE hxy,ScaleGap.eq_hubEnergy hu hE hx,
    ScaleGap.eq_hubEnergy hu hE hy]
  simp only [smul_eq_mul] at he ⊢
  rw [add_div,mul_div_assoc,mul_div_assoc b]
  exact (mul_le_mul_of_nonneg_left he (pow_nonneg
    (HubbardSurface.polaronR_pos d hu).le (d.toNat+2))).trans_eq (by ring)

theorem pos_nonneg (d : Dim) :
    ∀ᶠ U : ℝ in atTop, ∀ E : ℝ → ℝ, Limit d U E →
      E 0 = 0 ∧ ∀ x ∈ Set.Icc (0:ℝ) (polaronR d U ^ d.toNat), 0 ≤ E x := by
  filter_upwards [FromZero.initial_exists d,FromZero.Leaf.initial_bounds d,
    eventually_gt_atTop (0:ℝ)] with U ht hμ hu
  intro E hE
  have hr := HubbardSurface.polaronR_pos d hu
  have hv := pow_pos hr d.toNat
  have hm : 0 ≤ initial d U := nonneg_of_mul_nonneg_right hμ.1.1 (sq_pos_of_pos hr)
  constructor
  · rw [ScaleGap.eq_hubEnergy hu hE ⟨le_rfl,hv.le⟩,zero_div,
      (FixedU.thermodynamicH d hu).2.2.2,mul_zero]
  · intro x hx
    rw [ScaleGap.eq_hubEnergy hu hE hx]
    have ha := div_nonneg hx.1 hv.le
    exact mul_nonneg (pow_nonneg hr.le _)
      ((mul_nonneg hm ha).trans (FromZero.initial_support hu ht _ ⟨ha,(div_le_one hv).mpr hx.2⟩))

theorem slope_of_zero (hl : FromZero.DensityLaw d) : InitialSlopes d := by
  intro ε hε
  filter_upwards [hl (1/2) (by norm_num) (by norm_num),
    Metric.tendsto_nhds.mp (FromZero.Leaf.initial_limit d) ε hε,
    eventually_gt_atTop (0:ℝ)] with U hb hμ hu
  intro E hE
  have hr := HubbardSurface.polaronR_pos d hu
  have hv := pow_pos hr d.toNat
  let q := (1-1/2) * ExactHubbard.critical d U
  have hq : 0 < q := mul_pos (by norm_num)
    (mul_pos (rhoStarConst_pos d) (Real.rpow_pos_of_pos hr _))
  obtain ⟨m,hm⟩ := hb.2
  have ha : initial d U = m := FromZero.ray_slope hq hm
  rw [Real.dist_eq] at hμ
  refine ⟨mZero d U,⟨min 1 q * polaronR d U ^ d.toNat,
    mul_pos (lt_min one_pos hq) hv,mul_le_of_le_one_left hv.le (min_le_left _ _),?_⟩,hμ.le⟩
  intro x hx
  have h₁ := (div_le_iff₀ hv).mpr hx.2
  have h₂ : x ≤ polaronR d U ^ d.toNat := hx.2.trans
    (mul_le_of_le_one_left hv.le (min_le_left _ _))
  rw [ScaleGap.eq_hubEnergy hu hE ⟨hx.1,h₂⟩,hm _ ⟨div_nonneg hx.1 hv.le,
    h₁.trans (min_le_right _ _)⟩,← ha,pow_add]
  change _ = polaronR d U ^ 2 * initial d U * x
  field_simp

end OneDrop.Steep
#print axioms OneDrop.Steep.pos_convex
#print axioms OneDrop.Steep.pos_nonneg
#print axioms OneDrop.Steep.slope_of_zero
