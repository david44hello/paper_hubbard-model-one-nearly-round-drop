-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.RoughCell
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

/-- In the flat region the new state keeps both the spin and the two
densities. The spectral expansion is chosen only after pasting. -/
lemma layer_trial {ι : Type} [Fintype ι] {q : ι → Tile d}
    {ψ : Space d → ℝ} {W₀ A : Set (Space d)}
    (hw : Skin W₀ A ψ) (hf : Fits s q ψ) (hc : c.IsCell s) :
    ∃ u : Orbitals d, u.IsState ∧ Copies c s q ψ u ∧
      (∀ x, x ∉ covered s q → ψ x ≠ 0 → u.spin x = c.p) ∧
      ∃ w : Layer d, w.Valid ∧ HasCompactSupport w.ψ ∧ w.p = c.p ∧
        u.rho =ᵐ[volume] w.rho ∧ u.kineticAt =ᵐ[volume] w.kineticAt ∧
        ∀ x, x ∉ covered s q → w.ψ x = ψ x := by
  have hoff : ∀ᵐ x ∂volume, x ∉ OptimalBalls.cube d.toNat s → x ∉ c.core.occupied := by
    obtain ⟨_,_,_,hsub,ho,_⟩ := hc
    filter_upwards [ho] with x hx h
    exact hx (fun hk => h (hsub hk))
  obtain ⟨u,hu⟩ := direct_of_motion (rigid_motion d) c.core s hc.1.state hoff ι q hf.disjoint
  obtain ⟨v,hv,hm,he,hspin,_⟩ := spin_resolution _ (hu.valid hf hc hw.lip hw.range)
    (patch_compact hc hw.compact q)
  refine ⟨v,hv,hu.copies hf hc hv hm he,?_,assembled c q ψ u,
    hu.valid hf hc hw.lip hw.range,patch_compact hc hw.compact q,rfl,hm,he,
    fun x hx => (patch_outside hc hx).eq_of_nhds⟩
  intro x hx hp
  have hh : (assembled c q ψ u).ψ x ≠ 0 := by
    change patch c q ψ x ≠ 0
    rwa [(patch_outside hc hx).eq_of_nhds]
  rw [hspin,Layer.spin,ite_eq_left hh]
  rfl

lemma rough_of_price {n : ℕ} [Nonempty (Fin W.m)] {q : Fin n → Tile d}
    {u : Orbitals d} {ζ : ℝ} (hs : 1 ≤ s)
    (hf : Fits s q (cutoff W.ν (r*W.r))) (hc : c.IsCell s)
    (hu : u.IsState) (hp : Copies c s q (cutoff W.ν (r*W.r)) u)
    (hspin : ∀ x, x ∉ covered s q → cutoff W.ν (r*W.r) x ≠ 0 → u.spin x = c.p)
    (hcost : u.price ≤ (surfaceTerm d + ζ) * r ^ (d.toNat-1)) :
    Rough ζ W r (thickness d s) c.p u := by
  let H := thickness d s
  have hH : 1 ≤ H := by
    have hh : 0 ≤ Real.sqrt (d.toNat:ℝ)*s :=
      mul_nonneg (Real.sqrt_nonneg _) (zero_le_one.trans hs)
    unfold H thickness
    linarith only [hh]
  let ψ := cutoff W.ν (r*W.r)
  have hψ : ∀ᵐ x ∂volume, x ∉ covered s q →
    u.rho x = rhoStarConst d * ψ x ^ 2 ∧
      u.kineticAt x = rhoStarConst d * ‖fderiv ℝ ψ x‖ ^ 2 +
        (kappaConst d * rhoStarConst d - aCost d) * ψ x ^ 2 :=
    ae_imp_of_ae_restrict hp.outside
  have hrange (x) : ψ x ∈ Set.Icc (0:ℝ) 1 :=
    ⟨le_min zero_le_one (le_max_right _ _),min_le_left _ _⟩
  refine ⟨hu,hc.1.unit,hu.excess_price.trans_le hcost,?_,?_⟩
  · filter_upwards [hψ] with x hx hy
    have hh : level W r x < -H := hy
    have hn : x ∉ covered s q := fun hc' => hh.not_ge (abs_le.mp (fits_layer hs hf hc')).1
    have h₀ : ψ x = 0 := by
      change min 1 (max (level W r x) 0) = 0
      rw [max_eq_right (by linarith),min_eq_right zero_le_one]
    have hmin : IsLocalMin ψ x := Eventually.of_forall fun y => h₀.trans_le (hrange y).1
    simpa [h₀,hmin.fderiv_eq_zero] using hx hn
  filter_upwards [hψ] with x hx hy
  have hh : H < level W r x := hy
  have hn : x ∉ covered s q := fun hc' => hh.not_ge (abs_le.mp (fits_layer hs hf hc')).2
  have h₁ : ψ x = 1 := min_eq_left (le_max_of_le_left (hH.trans hh.le))
  have hmax : IsLocalMax ψ x := Eventually.of_forall fun y => (hrange y).2.trans_eq h₁.symm
  refine ⟨?_,?_,hspin x hn (by change ψ x ≠ 0; rw [h₁]; norm_num)⟩
  · simpa [h₁] using (hx hn).1
  · simpa [h₁,hmax.fderiv_eq_zero] using (hx hn).2


lemma copy_density_bound {ι : Type} [Fintype ι] {q : ι → Tile d}
    {ψ : Space d → ℝ} {u : Orbitals d} {C : ℝ}
    (hc : c.IsCell s) (hψ : ∀ x, ψ x ∈ Set.Icc (0:ℝ) 1)
    (hp : Copies c s q ψ u) (hC : ∀ᵐ x ∂volume, c.core.rho x ≤ C) :
    ∀ᵐ x ∂volume, u.rho x ≤ max C 0 + rhoStarConst d := by
  have ha (i) : ∀ᵐ x ∂volume, x ∈ (q i).box s →
      u.rho x ≤ max C 0 + rhoStarConst d := by
    filter_upwards [ae_imp_of_ae_restrict (hp.inside i),
      (q i).preserves.quasiMeasurePreserving.ae hC] with x hx hv h
    rw [(hx h).1,Layer.rho]
    have hr := hc.1.range ((q i).coord x)
    exact add_le_add (hv.trans (le_max_left _ _))
      (mul_le_of_le_one_right (Sec1.rhoStarConst_pos d).le (pow_le_one₀ hr.1 hr.2))
  filter_upwards [ae_all_iff.mpr ha,ae_imp_of_ae_restrict hp.outside] with x hx hy
  by_cases hh : x ∈ covered s q
  · obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hh
    exact hx i hi
  rw [(hy hh).1]
  exact (mul_le_of_le_one_right (Sec1.rhoStarConst_pos d).le
    (pow_le_one₀ (hψ x).1 (hψ x).2)).trans (le_add_of_nonneg_left (le_max_right _ _))

lemma select_wall (d : Dim) {ζ : ℝ} (hζ : 0 < ζ) :
    ∃ (c : Layer d) (s : ℝ) (W : Poly d), 1 ≤ s ∧ c.IsCell s ∧
      0 ≤ c.price s ∧ c.price s * W.surface ≤ surfaceTerm d + ζ/2 := by
  have hA : 0 ≤ area d := ENNReal.toReal_nonneg
  let y := (ζ/4)/(1+area d)
  have hy : 0 < y := by unfold y; positivity
  have hcost : sigma d < sigma d + y := lt_add_of_pos_right _ hy
  obtain ⟨_,⟨c,s,hs,hc,rfl⟩,hr⟩ := exists_lt_of_csInf_lt (prices_nonempty d) hcost
  have hn := cell_nonnegative (surface_order d) (glue_cells d) hc hs
  have hp : 0 < c.price s * area d + 1 :=
    add_pos_of_nonneg_of_pos (mul_nonneg hn hA) zero_lt_one
  let t := (ζ/4)/(c.price s * area d + 1)
  have ht : 0 < t := by unfold t; positivity
  obtain ⟨W,hW⟩ := near_ball d ht
  refine ⟨c,s,W,hs,hc,hn,(mul_le_mul_of_nonneg_left hW hn).trans ?_⟩
  have h₁ : t * (c.price s * area d + 1) = ζ/4 := div_mul_cancel₀ _ hp.ne'
  have h₂ : y * (1 + area d) = ζ/4 := div_mul_cancel₀ _ (by positivity)
  unfold surfaceTerm
  linarith only [h₁,h₂,hy,ht,mul_le_mul_of_nonneg_right hr.le hA]

structure Pasted (W : Poly d) (r B : ℝ) (p : Direction) (u : Orbitals d) (w : Layer d) : Prop where
  valid : w.Valid
  compact : HasCompactSupport w.ψ
  spin : w.p = p
  rho : u.rho =ᵐ[volume] w.rho
  kin : u.kineticAt =ᵐ[volume] w.kineticAt
  plateau : ∀ x, B < level W r x → w.ψ x = 1

set_option maxHeartbeats 1200000 in
theorem rough_trials (d : Dim) {ζ : ℝ} (hζ : 0 < ζ) :
    ∃ (W : Poly d) (B M₀ : ℝ) (p : Direction), 1 ≤ B ∧ 0 < M₀ ∧ ‖p‖ = 1 ∧
      ∀ᶠ r : ℝ in atTop, ∃ u : Orbitals d, Rough ζ W r B p u ∧
        (∀ᵐ x ∂volume, u.rho x ≤ M₀) ∧ ∃ w, Pasted W r B p u w := by
  obtain ⟨c,s,W,hs,hc,hn,hsurf⟩ := select_wall d hζ
  let _ := W.has_face
  have hth : 1 ≤ thickness d s :=
    le_trans (by norm_num : (1:ℝ) ≤ 2) (le_add_of_nonneg_right
      (mul_nonneg (Real.sqrt_nonneg _) (zero_le_one.trans hs)))
  obtain ⟨C₀,hC₀⟩ := hc.1.state.bounded
  refine ⟨W,thickness d s,max C₀ 0 + rhoStarConst d,c.p,hth,
    add_pos_of_nonneg_of_pos (le_max_right _ _) (Sec1.rhoStarConst_pos d),hc.1.unit,?_⟩
  obtain ⟨C,hC,hgrid⟩ := W.tiling hs
  let M := (rhoStarConst d + aCost d) * C + c.price s * W.shellError
  filter_upwards [hgrid,eventually_gt_atTop W.r⁻¹,eventually_ge_atTop (M/(ζ/2))]
    with r hg hr he
  have hrp := (inv_pos.mpr W.pos).trans hr
  have hb := bounded_scale hrp W.bounded
  have hw := skin W.unit hb
  obtain ⟨n,q,hf,hcover⟩ := hg
  obtain ⟨u,hu,hp,hspin,w,hwv,hwc,hwp,hwr,hwk,hwψ⟩ := layer_trial hw hf hc
  refine ⟨u,rough_of_price hs hf hc hu hp hspin ?_,copy_density_bound hc hw.range hp hC₀,
    w,hwv,hwc,hwp,hwr,hwk,?_⟩
  case refine_2 =>
    intro x hx
    rw [hwψ x (fun h => hx.not_ge (abs_le.mp (fits_layer hs hf h)).2)]
    exact min_eq_left (le_max_of_le_left (hth.trans hx.le))
  have ht := ((hp.account hc hs hw hf).2)
  rw [Fintype.card_fin] at ht
  have he₁ := (abs_le.mp ht).2
  have hsum := (abs_le.mp (W.shell_volume hr)).2
  have hcount := section_count W.unit hs hb hf
  have h₁ := (le_add_of_nonneg_right
    (show 0 ≤ volume.real (shell W.ν (r*W.r) \ covered s q) from measureReal_nonneg)).trans_eq hcount
  have h₂ := add_pos (Sec1.rhoStarConst_pos d) (Sec1.exchangeDensity_pos d)
  have h₃ : M*r^(d.toNat-2) ≤ ζ/2*r^(d.toNat-1) := by
    have hx : d.toNat-1 = 1+(d.toNat-2) := by cases d <;> decide
    rw [hx,pow_add,pow_one,← mul_assoc (ζ/2)]
    exact mul_le_mul_of_nonneg_right ((div_le_iff₀' (half_pos hζ)).mp he) (pow_pos hrp _).le
  have h₄ := mul_le_mul_of_nonneg_right hsurf (pow_pos hrp (d.toNat-1)).le
  unfold M at h₃
  linarith only [he₁,mul_le_mul_of_nonneg_left h₁ hn,mul_le_mul_of_nonneg_left hcover h₂.le,
    mul_le_mul_of_nonneg_left hsum hn,h₃,h₄]

end OneDrop.Shell
#print axioms OneDrop.Shell.rough_trials
