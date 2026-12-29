-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.PayMean
public import OneDrop.TiltFloor
public import FromZero.CollarDefects
public import FromZero.FirstLaw
import FromZero.DenseFloor
import FromZero.CleaningLaw
import FixedU.Marginals
import FixedU.RemovalOps

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OneDrop.Pairs.Experiment

open HubbardCoexistence HubbardFerro FixedU
open WeakExchange (Law)
open FromZero FromZero.Labels FromZero.Leaf
open scoped Classical

variable {d : Dim} {L : ℕ} [NeZero L] {A : Trial d L} {f : Vec d L}
    {B : GridPlan d} {a : ℝ}

/-- The vacancy part of N's collar estimate on a normalized positive branch.
The common upper width controls both coefficients. -/
theorem collar_vacancies_leaf (hc : A.compatible B a) (hu : 0 < A.U)
    (ha : 1 ≤ a) (hb : A.par.b ∈ Set.Ioo (0 : ℝ) (1/8))
    (hh : A.h ≤ torusSites d L) (hf : f ∈ sectorH d L A.h) (s : A.Leaf f) :
    expect (localVacancies (d := d) (collar A.G s.val)) (A.vector f s) ≤
      bandCost d A.par.M (2*a) * A.pay f s +
      4 * avg (d := d) (A.vector f s) (selected (collar A.G s.val)) +
      2 * (2*a) ^ (d.toNat+2) *
        avg (d := d) (A.vector f s) (Jcost A.G A.U A.par.b A.par.c₅ s.val) := by
  have hg := hc.2.2.2.1
  have h := collar_defect_avg hu hg.1 hb (ReadLaw.mem_leaves s) hh
    (ReadLaw.vector_sector hf s) (ReadLaw.vector_supported s)
  rw [FixedU.Spin.expect_add, hg.2.1] at h
  have hd : 0 ≤ expect (localDoublons (d := d) (collar A.G s.val)) (A.vector f s) := by
    rw [localDoublons, FixedU.Spin.expect_sum]
    exact Finset.sum_nonneg fun x _ => doubleOp_expect_nonneg x _
  have hs : 0 ≤ A.G.scale A.U 0 := zero_le_one.trans (ha.trans hc.2.1.1)
  have ht : A.G.scale A.U 0 ≤ 2*a := hc.2.1.2
  have hp : 0 ≤ A.pay f s :=
    avg_nonnegative (A.vector f s) (f := P A.G A.U s.val)
      (fun X => pay_nonnegative A.G hu s.val X _)
  have hj := avg_nonnegative (A.vector f s) (J_nonnegative A.G hu A.par.b A.par.c₅ s.val)
  exact ((le_add_of_nonneg_right hd).trans h).trans
    (add_le_add (add_le_add (mul_le_mul_of_nonneg_right (band_mono d _ hs ht) hp) le_rfl)
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hs ht _) (by norm_num : (0 : ℝ) ≤ 2)) hj))

/-- Proposition 3.4(d), mean number of vacancies in N's collar, before
the void mask. No reading or mark hypothesis is needed. -/
theorem mean_collar_vacancies (E : Experiment A f) (hc : A.compatible B a)
    (hu : 0 < A.U) (ha : 1 ≤ a) (hb : A.par.b ∈ Set.Ioo (0 : ℝ) (1/8))
    (hh : A.h ≤ torusSites d L) (hf : f ∈ sectorH d L A.h) :
    E.leaves.mean (fun s =>
      expect (localVacancies (d := d) (collar A.G s.val)) (A.vector f s)) ≤
      bandCost d A.par.M (2*a) * E.leaves.mean (A.pay f) +
      4 * E.leaves.mean (fun s =>
        avg (d := d) (A.vector f s) (selected (collar A.G s.val))) +
      2 * (2*a) ^ (d.toNat+2) * E.leaves.mean (fun s =>
        avg (d := d) (A.vector f s) (Jcost A.G A.U A.par.b A.par.c₅ s.val)) := by
  rw [← Law.mean_scale, ← Law.mean_scale, ← Law.mean_scale, ← Law.mean_add, ← Law.mean_add]
  exact E.leaves.mean_le fun s _ => collar_vacancies_leaf hc hu ha hb hh hf s

variable {Z : Potential d L} {μ K C D : ℝ}

private lemma norm_from_weights (E : Experiment A f) : ‖f‖ = 1 := by
  have h := E.leaves.total
  simp_rw [E.weight, PiLp.norm_sq_eq_of_L2] at h
  rw [Finset.sum_comm] at h
  simp_rw [ReadLaw.branch_sum A f] at h
  rw [← PiLp.norm_sq_eq_of_L2] at h
  nlinarith only [h, norm_nonneg f]

/- The charge and both reference energies cancel between normalized
vectors in the same sector. This permits a finite-volume tilt. -/
private lemma defect_difference (Z : Potential d L) (μ : ℝ)
    (hh : A.h ≤ torusSites d L) (hf : f ∈ sectorH d L A.h)
    (hn : ‖f‖ = 1) (s : A.Leaf f) :
    A.R ^ 2 * defectExcess Z A.U μ (A.vector f s) =
      grandCost Z A.U A.h (A.vector f s) - grandCost Z A.U A.h f +
        A.R ^ 2 * defectExcess Z A.U μ f := by
  have haux (ψ : Vec d L) (hp : ψ ∈ sectorH d L A.h) (h1 : ‖ψ‖ = 1) :
      expect (tilted Z A.U μ) ψ =
        expect (Z.ham A.U) ψ + Patch.contactRate d A.U μ * A.h := by
    have hz : ExactHubbard.chargeOp (d := d) Finset.univ ψ = ((A.h : ℝ) : ℂ) • ψ := by
      rw [Complex.ofReal_natCast, chargeOp_univ_sectorH hh hp]
    exact Patch.contact_value hz h1 μ
  unfold Trial.R defectExcess grandCost
  rw [haux _ (ReadLaw.vector_sector hf s) (ReadLaw.vector_norm s), haux _ hf hn,
    ReadLaw.vector_norm s, hn]
  ring

private lemma absorb_paths {p j l e x y z k c r : ℝ}
    (hj : 0 ≤ j) (hl : 0 ≤ l) (hc : (k + 1) * c ≤ 1/20)
    (he : e = x - y + z)
    (h : 1/10 * (l+j) ≤ e + k * (c * (p+j) + r) + 1*p) :
    1/20 * (l+j) ≤ (x - c * (p+j)) + (z - y + k*r) +
      (1 + (k+1)*c) * p := by
  linarith only [h, he, hl, mul_le_mul_of_nonneg_right hc hj]

set_option maxHeartbeats 800000 in
/-- Joint control of selected pairs and paths. The second half of the
chain gives the seed price. Its first half pays for the normalized sum.
The chemical potential is free, subject to the cleaning estimate. -/
theorem mean_selected_path (E : Experiment A f) (hch : A.chain Z)
    (hu : 0 < A.U) (hs : 1 ≤ A.s₁) (hh : A.h ≤ torusSites d L)
    (hf : f ∈ sectorH d L A.h)
    (hK : 0 ≤ K) (hC : 1 ≤ C) (hD : 0 ≤ D) (hd : DiagonalLimit d D)
    (hsmall : (K*C^2+1) * A.par.c₄ ≤ 1/20)
    (hdiag : 2*K*((setupFor d).C/A.U)*D*collarFactor d A.G.M A.s₁ ≤ 1)
    (hgood : ∀ s : A.Leaf f, (joint A.G A.U A.par.b A.par.c₅ s.val).bounded)
    (hclean : ∀ s : A.Leaf f, cleaning Z A.U μ ((setupFor d).C/A.U)
      (C/A.G.q) K (joint A.G A.U A.par.b A.par.c₅ s.val) (A.vector f s)) :
    1/20 * (A.R^2 * A.U) * (E.leaves.mean (fun s =>
        avg (d := d) (A.vector f s) (selected (collar A.G s.val))) +
      E.leaves.mean (fun s =>
        avg (d := d) (A.vector f s) (Jcost A.G A.U A.par.b A.par.c₅ s.val))) ≤
      A.R^2 * defectExcess Z A.U μ f + (K*C^2+1) * (A.levelLoss A.G.k * A.h) +
        (1 + (K*C^2+1)*A.par.c₄) * A.s₁^(d.toNat-1) * E.leaves.mean (A.pay f) := by
  have hn := norm_from_weights E
  have he : 0 ≤ (setupFor d).C / A.U :=
    div_nonneg (by linarith only [(setupFor d).hu]) hu.le
  have hprice : Record.seedPrice A.G A.U A.par.b A.par.c₅ ((setupFor d).C/A.U)
      A.par.c₄ (A.levelLoss A.G.k) := hch.2
  let net (s : A.Leaf f) := grandCost Z A.U A.h (A.vector f s) -
    A.par.c₄ * avg (d := d) (A.vector f s) (penalty A.G A.U A.par.b A.par.c₅ s.val)
  let z := A.R^2 * defectExcess Z A.U μ f - grandCost Z A.U A.h f +
    K*C^2 * (A.levelLoss A.G.k * A.h)
  let t := (1 + (K*C^2+1)*A.par.c₄) * A.s₁^(d.toNat-1)
  calc
    _ ≤ E.leaves.mean (fun s => net s + z + t * A.pay f s) := by
      rw [← Law.mean_add, ← Law.mean_scale]
      refine E.leaves.mean_le fun s _ => ?_
      have hv := ReadLaw.vector_sector hf s
      have h₁ := scaled_gain hu he hK (hgood s) hh hv (E.unit s) (hclean s)
      have h₂ := scaled_single hu he hC hprice (ReadLaw.mem_leaves s) hh hv
        (E.unit s) (ReadLaw.vector_supported s)
      have h₃ := scaled_pair hu he hK hD hd hs (E.unit s) hdiag A.par.b A.par.c₅ s.val
      have h := h₁.trans (add_le_add
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left h₂ hK)) h₃)
      rw [← mul_assoc K (C^2)] at h
      obtain ⟨_, hj, hl⟩ := costs_nonneg A.G hu A.par.b A.par.c₅ s.val (A.vector f s)
      have hb := absorb_paths hj hl hsmall (defect_difference Z μ hh hf hn s) h
      unfold net t z Trial.pay Trial.s₁ Trial.R
      rw [avg_penalty]
      unfold FromZero.Leaf.path pairs area Trial.R at hb
      linarith only [hb]
    _ ≤ _ := by
      rw [Law.mean_add, Law.mean_add, Law.mean_const, Law.mean_scale]
      have h := E.mean_chain hch hh hf hn
      unfold net z t
      linarith only [h]

open Filter FromZero.Contours

set_option maxHeartbeats 1000000 in
/-- Uniform finite-torus estimate for O. The constant precedes both the
collar width and the chemical-potential shift. The threshold for U is
uniform over the additive anchors, the tori and the stopping depths. -/
theorem eventually_mean_selected_path (d : Dim) :
    ∃ H : ℝ, 0 < H ∧ ∀ C₁ : ℝ, 0 < C₁ → ∀ M : ℕ,
    ∀ᶠ a : ℝ in atTop, ∀ᶠ U : ℝ in atTop,
    ∀ L : ℕ, ∀ [NeZero L], ∀ A : Trial d L, A.U = U → A.par.M = M →
    ∀ B : GridPlan d, A.compatible B a →
    A.par.b ∈ Set.Ioo (0 : ℝ) (1/8) → A.par.c₅ ∈ Set.Ioc (0 : ℝ) 1 →
    H * A.par.c₄ ≤ 1/20 → A.h ≤ torusSites d L →
    Torus.Admissible d A.U L C₁ (Torus.undopedValue d A.U L) →
    ∀ Z : Potential d L, Applies (setupFor d) A.U Z → A.chain Z →
    ∀ Y : RotationAt d L, Realization (d := d) Y Z A.U (setupFor d).C (setupFor d).depth →
    ∀ g ∈ sectorH d L A.h, ∀ E : Experiment A (Y g),
    1/20 * (A.R^2 * A.U) * (E.leaves.mean (fun s =>
        avg (d := d) (A.vector (Y g) s) (selected (collar A.G s.val))) +
      E.leaves.mean (fun s =>
        avg (d := d) (A.vector (Y g) s) (Jcost A.G A.U A.par.b A.par.c₅ s.val))) ≤
      stateExcess d A.U A.h L g + 2*C₁ / Torus.ell d A.U L * A.h +
        H * (A.levelLoss A.G.k * A.h) +
        (1 + H*A.par.c₄) * A.s₁^(d.toNat-1) * E.leaves.mean (A.pay (Y g)) := by
  let T := setupFor d
  let C := max (2 : ℝ) (max (kappaConst d + 1) (2^(2*d.toNat+2)*(T.s₀ : ℝ)))
  have hC : 2 ≤ C := le_max_left _ _
  have hC' : 1 ≤ C := by linarith only [hC]
  have hr' : (2 : ℝ)^(2*d.toNat+2) * T.s₀ ≤ C :=
    (le_max_right _ _).trans (le_max_right _ _)
  have hm' : kappaConst d + 1 ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hT : 0 < T.C := by linarith only [T.hu]
  obtain ⟨K,hK,hcl⟩ := cleaning_law d T.s₀ T.hs T.C₀ C T.hc (zero_lt_one.trans_le hC')
  obtain ⟨D,hD,hd⟩ := surface_seed_sum d
  refine ⟨K*C^2+1, by positivity, ?_⟩
  intro C₁ h₁ M
  have hκ := HubbardSurface.Sec1.kappaConst_pos d
  have hlo := (initial_limit d).eventually_const_lt
    (show kappaConst d / 2 < kappaConst d by linarith)
  filter_upwards [eventually_ge_atTop (4 : ℝ), eventually_ge_atTop C,
    eventually_ge_atTop (4*C₁ / kappaConst d)] with a ha haC hal
  filter_upwards [hcl, hlo, initial_bounds d, radius_large d,
    eventually_ge_atTop (4*d.toReal),
    eventually_ge_atTop ((20*(2*a+1)*overlapFactor d)^2),
    eventually_ge_atTop (2*K*T.C*D*collarFactor d M (2*a))] with U hcl hlo hhi hr hU hhigh hdg
  intro L inst A hAU hM B hc hb hc₅ hsmall hh had Z hz hch Y hy g hg E
  subst U
  have hu : 0 < A.U := hT.trans_le hz.1
  have hR := HubbardSurface.polaronR_pos d hu
  have hG := hc.2.2.2.1
  have hs : 1 ≤ A.s₁ := hG.1.2.2.2.1
  have he : T.C/A.U ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hT.le hu.le, (div_le_one hu).mpr hz.1⟩
  have hl : A.s₁ ≤ Torus.ell d A.U L := by
    rw [Trial.s₁, Torus.ell, le_div_iff₀ hR, ← q_scale A.G hu]
    exact_mod_cast Nat.le_of_dvd (NeZero.pos L) A.G.grid.divides
  have hpos := zero_lt_one.trans_le (hs.trans hl)
  have hshift : 2*C₁ / Torus.ell d A.U L ≤ kappaConst d / 2 := by
    rw [div_le_iff₀ hpos]
    linarith only [(div_le_iff₀ hκ).mp (hal.trans (hc.2.1.1.trans hl))]
  let μ := mZero d A.U - 2*C₁ / Torus.ell d A.U L
  have hμ : μ ∈ Set.Icc (0 : ℝ) C :=
    ⟨sub_nonneg.mpr (hshift.trans hlo.le),
      (sub_le_self _ (by positivity : 0 ≤ 2*C₁ / Torus.ell d A.U L)).trans (hhi.1.2.trans hm')⟩
  have hdiag : 2*K*(T.C/A.U)*D*collarFactor d A.G.M A.s₁ ≤ 1 := by
    rw [hG.2.1,hM]
    refine (mul_le_mul_of_nonneg_left (collarFactor_mono d M (zero_le_one.trans hs) hc.2.1.2)
      (by positivity : 0 ≤ 2*K*(T.C/A.U)*D)).trans ?_
    rw [← mul_div_assoc, div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_one hu]
    exact hdg
  have hsize : (20*(B.anchor A.U+1)*overlapFactor d)^2 ≤ A.U := by
    have hp := overlap_pos d
    have hσ : 0 ≤ B.anchor A.U := (show 0 ≤ a by linarith only [ha]).trans hc.1.1
    refine le_trans ?_ hhigh
    gcongr
    exact hc.1.2
  have hgood := seeds_good hu hr hC hr' (ha.trans hc.1.1) (haC.trans hc.1.1)
    hsize hb hc₅ hG.2.2.2
  have hf : Y g ∈ sectorH d L A.h := (hy.2.2.1 _ _).mpr hg
  have hn : ‖g‖ = 1 := (Y.norm_map g).symm.trans (norm_from_weights E)
  have h := E.mean_selected_path hch hu hs hh hf
    hK.le hC' hD.le hd hsmall hdiag (fun s => (hgood s.val).1)
    (fun s => hcl L hz.2.1 _ he Z hz.2.2.1 μ hμ _ _ (hgood s.val)
      A.h hh _ (ReadLaw.vector_sector hf s))
  have ht := TiltFloor.defectExcess_eq hz hy had hU hμ.1 hh hg hn
  exact h.trans_eq (congrArg (fun x => x + (K*C^2+1) * (A.levelLoss A.G.k * A.h) +
    (1 + (K*C^2+1)*A.par.c₄) * A.s₁^(d.toNat-1) * E.leaves.mean (A.pay (Y g))) ht)

private lemma combine_costs {p j l e r t v : ℝ}
    (hr : 0 < r) (ht : 2 ≤ t) (hl : 0 ≤ l)
    (hv : v ≤ p + 4*l + 2*t*j) (he : 1/20 * r * (l+j) ≤ e) :
    v ≤ p + 40*t/r * e := by
  have ht' : 0 ≤ t := by linarith only [ht]
  calc
    _ ≤ p + 2*t*(l+j) := by linarith only [hv, mul_le_mul_of_nonneg_right ht hl]
    _ = p + 40*t/r * (1/20 * r * (l+j)) := by
      field_simp
      ring
    _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left he (by positivity))

/-- Collar bound with both matching terms paid for. The error multiplying
the finite-torus energy budget tends to zero at fixed requested width. -/
theorem eventually_mean_collar_vacancies (d : Dim) :
    ∃ H : ℝ, 0 < H ∧ ∀ C₁ : ℝ, 0 < C₁ → ∀ M : ℕ,
    ∀ᶠ a : ℝ in atTop, ∀ᶠ U : ℝ in atTop,
    ∀ L : ℕ, ∀ [NeZero L], ∀ A : Trial d L, A.U = U → A.par.M = M →
    ∀ B : GridPlan d, A.compatible B a →
    A.par.b ∈ Set.Ioo (0 : ℝ) (1/8) → A.par.c₅ ∈ Set.Ioc (0 : ℝ) 1 →
    H * A.par.c₄ ≤ 1/20 → A.h ≤ torusSites d L →
    Torus.Admissible d A.U L C₁ (Torus.undopedValue d A.U L) →
    ∀ Z : Potential d L, Applies (setupFor d) A.U Z → A.chain Z →
    ∀ Y : RotationAt d L, Realization (d := d) Y Z A.U (setupFor d).C (setupFor d).depth →
    ∀ g ∈ sectorH d L A.h, ∀ E : Experiment A (Y g),
    E.leaves.mean (fun s =>
      expect (localVacancies (d := d) (collar A.G s.val)) (A.vector (Y g) s)) ≤
      bandCost d A.par.M (2*a) * E.leaves.mean (A.pay (Y g)) +
      40*(2*a)^(d.toNat+2)/(A.R^2*A.U) *
        (stateExcess d A.U A.h L g + 2*C₁ / Torus.ell d A.U L * A.h +
          H * (A.levelLoss A.G.k * A.h) +
          (1 + H*A.par.c₄) * A.s₁^(d.toNat-1) * E.leaves.mean (A.pay (Y g))) := by
  obtain ⟨H,hH,h⟩ := eventually_mean_selected_path d
  refine ⟨H,hH,?_⟩
  intro C₁ h₁ M
  filter_upwards [h C₁ h₁ M, eventually_ge_atTop (1 : ℝ)] with a h ha
  filter_upwards [h, eventually_gt_atTop (0 : ℝ)] with U h hu
  intro L inst A hAU hM B hc hb hc₅ hsmall hh had Z hz hch Y hy g hg E
  have he := h L A hAU hM B hc hb hc₅ hsmall hh had Z hz hch Y hy g hg E
  have hu' : 0 < A.U := hAU.symm ▸ hu
  have hr : 0 < A.R^2*A.U := mul_pos (pow_pos (HubbardSurface.polaronR_pos d hu') _) hu'
  have ht : 2 ≤ (2*a)^(d.toNat+2) :=
    (show 2 ≤ 2*a by linarith only [ha]).trans
      (le_self_pow₀ (by linarith only [ha] : 1 ≤ 2*a) (by omega))
  have hl : 0 ≤ E.leaves.mean (fun s =>
      avg (d := d) (A.vector (Y g) s) (selected (collar A.G s.val))) := by
    rw [← E.leaves.mean_const 0]
    exact E.leaves.mean_le fun s _ => avg_nonnegative _ (selected_nn _)
  have hf : Y g ∈ sectorH d L A.h := (hy.2.2.1 _ _).mpr hg
  exact combine_costs hr ht hl (E.mean_collar_vacancies hc hu' ha hb hh hf) he

end OneDrop.Pairs.Experiment

#print axioms OneDrop.Pairs.Experiment.collar_vacancies_leaf
#print axioms OneDrop.Pairs.Experiment.mean_collar_vacancies
#print axioms OneDrop.Pairs.Experiment.mean_selected_path
#print axioms OneDrop.Pairs.Experiment.eventually_mean_selected_path
#print axioms OneDrop.Pairs.Experiment.eventually_mean_collar_vacancies
