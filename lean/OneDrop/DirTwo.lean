-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Adapted planar line and row estimates to a variable transverse coefficient. See third_party/ADAPTATIONS.
module

public import FixedU.Large31LinesBound
import all FixedU.Large31LineGood
import all FixedU.Large31LinesBound

@[expose] public section
noncomputable section

/-! The planar line estimate with a variable transverse coefficient.
The mesh, walls, labels and bad windows are those of `FixedU.Large31LinesBound`. -/

namespace HubbardPlane

open HubbardDoping.Spin HubbardDoping.Body
open scoped Matrix ComplexConjugate

open Classical in
/-- The bounded form with transverse coefficient `α`. -/
def formXYAt (α δ : ℝ) (P P' : Matrix (Fin 2) (Fin 2) ℂ) (v : Fin 2 → ℂ) : ℝ :=
  if projDist P P' ≤ δ ^ 2 then α * sq2 v + (1 - α) / 2 * (sq2 (P *ᵥ v) + sq2 (P' *ᵥ v)) else sq2 v

variable {L : ℕ} [NeZero L]

/-- The directional torus form at distance `s`. -/
def torQAt (α δ : ℝ) (χ F : T2 L → Fin 2 → ℂ) (a : Fin 2) (s : ℕ) : ℝ :=
  1 / (s : ℝ) ^ 2 * ∑ x, formXYAt α δ (chiP (χ x)) (chiP (χ (x + Pi.single a (s : ZMod L)))) (F (x + Pi.single a (s : ZMod L)) - F x)

/-- The dyadic average summed over the two directions. -/
def torQbarAt (α δ : ℝ) (n₀ s₀ : ℕ) (χ F : T2 L → Fin 2 → ℂ) : ℝ := ∑ a, scaleAvg n₀ s₀ (torQAt α δ χ F a)

namespace Ln

/-- The cutoff is independent of `α`, so interpolation also holds outside it. -/
private lemma formXYAt_affine (α δ : ℝ) (P P' : Matrix (Fin 2) (Fin 2) ℂ) (v : Fin 2 → ℂ) :
    (1 - alpha0) * formXYAt α δ P P' v =
      (1 - α) * formXY δ P P' v + (α - alpha0) * sq2 v := by
  unfold formXYAt formXY alpha0 theta0
  split_ifs <;> ring

variable {α : ℝ}

private lemma formXYAt_le (ha' : α ≤ 1) (δ : ℝ) {χ χ' : Fin 2 → ℂ}
    (hχ : ip χ χ = 1) (hχ' : ip χ' χ' = 1) (v : Fin 2 → ℂ) :
    formXYAt α δ (chiP χ) (chiP χ') v ≤ sq2 v := by
  apply le_of_mul_le_mul_left _ (show 0 < 1 - alpha0 by norm_num [alpha0])
  rw [formXYAt_affine]
  refine (add_le_add (mul_le_mul_of_nonneg_left (formXY_le δ hχ hχ' v)
    (sub_nonneg.mpr ha')) le_rfl).trans_eq ?_
  ring

private lemma formXYAt_parts (ha : alpha0 ≤ α) (ha' : α ≤ 1)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) {χ χ' : Fin 2 → ℂ}
    (hχ : ip χ χ = 1) (hχ' : ip χ' χ' = 1) (hclose : ‖ip (perp χ') χ‖ ≤ δ) (v : Fin 2 → ℂ) :
    formXYAt α δ (chiP χ) (chiP χ') v ≤
      (1 + 2 * δ) * (‖ip χ' v‖ ^ 2 + α * ‖ip (perp χ') v‖ ^ 2) := by
  have h₀ := formXY_parts hδ hδ1 hχ hχ' hclose v
  have h₁ : sq2 v ≤ (1 + 2 * δ) * (‖ip χ' v‖ ^ 2 + ‖ip (perp χ') v‖ ^ 2) := by
    rw [sq2_split hχ' v]
    exact le_mul_of_one_le_left (by positivity) (by linarith)
  apply le_of_mul_le_mul_left _ (show 0 < 1 - alpha0 by norm_num [alpha0])
  rw [formXYAt_affine]
  refine (add_le_add (mul_le_mul_of_nonneg_left h₀ (sub_nonneg.mpr ha'))
    (mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr ha))).trans_eq ?_
  ring

/-- Apply the interpolated bound to the parallel and perpendicular components
of the good pair in `HubbardPlane.Ln.good_form`. -/
private lemma good_form_at (ha : alpha0 ≤ α) (ha' : α ≤ 1) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    {χ χ' : Fin 2 → ℂ} (hχ : ip χ χ = 1) (hχ' : ip χ' χ' = 1)
    (hclose : ‖χ - χ'‖ ≤ δ / 2) (g g' n n' j : ℂ) (E : Fin 2 → ℂ)
    (h : psiV χ' g' n' - psiV χ g n = (g' - g) • χ' + j • perp χ' + E) :
    formXYAt α δ (chiP (cj χ)) (chiP (cj χ')) (fun i => cj χ' i * g' - cj χ i * g) ≤
      (1 + 2 * δ) * ((‖g' - g‖ + 2 * ‖E‖ + 2 * ‖n‖) ^ 2 + α * (‖j‖ + 2 * ‖E‖ + 2 * ‖n‖ + ‖n'‖) ^ 2) := by
  have hn : ‖χ‖ ≤ 1 := norm_unit_le hχ
  have hn' : ‖χ'‖ ≤ 1 := norm_unit_le hχ'
  have hp : ‖perp χ‖ ≤ 1 := by rw [norm_perp]; exact hn
  have hp' : ‖perp χ'‖ ≤ 1 := by rw [norm_perp]; exact hn'
  have hself : ip χ' (perp χ') = 0 := by simp only [ip_two, perp_zero, perp_one]; ring
  have hself' : ip (perp χ') χ' = 0 := by simp only [ip_two, perp_zero, perp_one, map_neg, Complex.conj_conj]; ring
  have hpp := ip_perp_unit hχ'
  have hadd : ∀ u v w : Fin 2 → ℂ, ip u (v + w) = ip u v + ip u w := by
    intro u v w; simp only [ip_two, Pi.add_apply]; ring
  have hsub : ∀ u v w : Fin 2 → ℂ, ip u (v - w) = ip u v - ip u w := by
    intro u v w; simp only [ip_two, Pi.sub_apply]; ring
  have hsm : ∀ (u v : Fin 2 → ℂ) (z : ℂ), ip u (z • v) = z * ip u v := by
    intro u v z; simp only [ip_two, Pi.smul_apply, smul_eq_mul]; ring
  -- the two components of the relation
  have c1 := congrArg (ip χ') h
  have c2 := congrArg (ip (perp χ')) h
  simp only [psiV, hadd, hsub, hsm, hself, hself', hχ', hpp] at c1 c2
  have bE1 : ‖ip χ' E‖ ≤ 2 * ‖E‖ := (norm_ip_le _ _).trans (by nlinarith [norm_nonneg E, norm_nonneg χ'])
  have bE2 : ‖ip (perp χ') E‖ ≤ 2 * ‖E‖ := (norm_ip_le _ _).trans (by nlinarith [norm_nonneg E, norm_nonneg (perp χ')])
  have bn1 : ‖n * ip χ' (perp χ)‖ ≤ 2 * ‖n‖ := by
    rw [norm_mul]
    have : ‖ip χ' (perp χ)‖ ≤ 2 := (norm_ip_le _ _).trans (by nlinarith [norm_nonneg χ', norm_nonneg (perp χ)])
    nlinarith [norm_nonneg n]
  have bn2 : ‖n * ip (perp χ') (perp χ)‖ ≤ 2 * ‖n‖ := by
    rw [norm_mul]
    have : ‖ip (perp χ') (perp χ)‖ ≤ 2 := (norm_ip_le _ _).trans (by nlinarith [norm_nonneg (perp χ'), norm_nonneg (perp χ)])
    nlinarith [norm_nonneg n]
  -- the phase of the overlap
  have hph : ‖(1 - ip χ' χ) * g‖ ≤ 2 * ‖E‖ + 2 * ‖n‖ := by
    have e : (1 - ip χ' χ) * g = ip χ' E + n * ip χ' (perp χ) := by linear_combination c1
    rw [e]
    exact (norm_add_le _ _).trans (add_le_add bE1 bn1)
  have hperp : ‖ip (perp χ') χ * g‖ ≤ ‖j‖ + 2 * ‖E‖ + 2 * ‖n‖ + ‖n'‖ := by
    have e : ip (perp χ') χ * g = n' - n * ip (perp χ') (perp χ) - (j + ip (perp χ') E) := by linear_combination -c2
    rw [e]
    calc _ ≤ ‖n'‖ + ‖n * ip (perp χ') (perp χ)‖ + (‖j‖ + ‖ip (perp χ') E‖) :=
          (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) (norm_add_le _ _))
      _ ≤ _ := by linarith
  -- the components of the vector of the form
  set w : Fin 2 → ℂ := fun i => cj χ' i * g' - cj χ i * g with hw
  have w1 : ip (cj χ') w = g' - conj (ip χ' χ) * g := by
    rw [ip_two] at hχ'
    simp only [hw, ip_two, cj, map_add, map_mul, Complex.conj_conj]
    linear_combination g' * hχ'
  have w2 : ip (perp (cj χ')) w = -(conj (ip (perp χ') χ) * g) := by
    simp only [hw, ip_two, cj, perp_zero, perp_one, map_add, map_mul, map_neg, Complex.conj_conj]
    ring
  have b1 : ‖ip (cj χ') w‖ ≤ ‖g' - g‖ + 2 * ‖E‖ + 2 * ‖n‖ := by
    have e : ip (cj χ') w = (g' - g) + conj (1 - ip χ' χ) * g := by rw [w1, map_sub, map_one]; ring
    rw [e]
    calc _ ≤ ‖g' - g‖ + ‖conj (1 - ip χ' χ) * g‖ := norm_add_le _ _
      _ = ‖g' - g‖ + ‖(1 - ip χ' χ) * g‖ := by rw [norm_mul, norm_mul, RCLike.norm_conj]
      _ ≤ _ := by linarith
  have b2 : ‖ip (perp (cj χ')) w‖ ≤ ‖j‖ + 2 * ‖E‖ + 2 * ‖n‖ + ‖n'‖ := by
    rw [w2, norm_neg, norm_mul, RCLike.norm_conj, ← norm_mul]
    exact hperp
  have hcl : ‖ip (perp (cj χ')) (cj χ)‖ ≤ δ := by
    have e : ip (perp (cj χ')) (cj χ) = conj (ip (perp χ') (χ - χ')) := by
      simp only [ip_two, cj, perp_zero, perp_one, map_add, map_mul, map_neg, Complex.conj_conj, Pi.sub_apply, map_sub]
      ring
    rw [e, RCLike.norm_conj]
    calc _ ≤ 2 * ‖perp χ'‖ * ‖χ - χ'‖ := norm_ip_le _ _
      _ ≤ 2 * 1 * (δ / 2) := by gcongr
      _ = δ := by ring
  refine (formXYAt_parts ha ha' hδ hδ1 (cj_unit hχ) (cj_unit hχ') hcl w).trans ?_
  have ha0 : 0 ≤ α := le_trans (by norm_num [alpha0] : 0 ≤ alpha0) ha
  gcongr

end Ln
end HubbardPlane

namespace SquareTJ.Large31

open HubbardDoping.Spin HubbardPlane HubbardPlane.Ln WeakExchange.Flex Finset
open HubbardDoping.Body hiding cellIdx fullCell freeBond weakBond droppedBond bondPhase amplAt
open scoped ComplexConjugate

namespace Ln

variable {α : ℝ}

namespace Dat

variable [Mesh] {L : ℕ} [NeZero L] {d : Dat L}

/-- **The estimate for one pair.** -/
private lemma good_point_at (ha : alpha0 ≤ α) (ha' : α ≤ 1) (hl : 5 ≤ d.l) (hL : 2 * d.l ≤ L) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (x : T2 L) (s : ℕ)
    (hclose : ∀ i ≤ s, ∀ j ≤ s, ∀ e e', ‖d.V x i e - d.V x j e'‖ ≤ δ / 2) :
    formXYAt α δ (chiP (d.cb x)) (chiP (d.cb (stp d.a x s))) (d.Fg (stp d.a x s) - d.Fg x) ≤
      (1 + 2 * δ) * ((∑ i ∈ range s, d.dg (stp d.a x i) +
          (δ * (∑ i ∈ range s, d.dg (stp d.a x i) + ∑ i ∈ range s, d.jn (stp d.a x i) / d.el (stp d.a x i)) +
            2 * ∑ i ∈ range s, d.er (stp d.a x i) + 6 * (d.jn x + d.nn x) + 6 * (d.jn (stp d.a x s) + d.nn (stp d.a x s)))) ^ 2 +
        α * (∑ i ∈ range s, d.jn (stp d.a x i) / d.el (stp d.a x i) +
          (δ * (∑ i ∈ range s, d.dg (stp d.a x i) + ∑ i ∈ range s, d.jn (stp d.a x i) / d.el (stp d.a x i)) +
            2 * ∑ i ∈ range s, d.er (stp d.a x i) + 6 * (d.jn x + d.nn x) + 6 * (d.jn (stp d.a x s) + d.nn (stp d.a x s)))) ^ 2) := by
  have hl1 : 1 ≤ d.l := by omega
  obtain ⟨e0, h01, h02⟩ := own_cell hl1 hL d.v d.ω d.a (stp d.a x 0)
  obtain ⟨es, hs1, hs2⟩ := own_cell hl1 hL d.v d.ω d.a (stp d.a x s)
  choose E hE1 hE2 using fun i => Th_step hl hL x i
  set S1 := ∑ i ∈ range s, d.dg (stp d.a x i) with hS1
  set S2 := ∑ i ∈ range s, d.jn (stp d.a x i) / d.el (stp d.a x i) with hS2
  set S3 := ∑ i ∈ range s, d.er (stp d.a x i) with hS3
  have hS10 : 0 ≤ S1 := sum_nonneg fun _ _ => d.dg_nonneg _
  have hS20 : 0 ≤ S2 := sum_nonneg fun _ _ => div_nonneg (d.jn_nonneg _) (d.el_nonneg _)
  have hS30 : 0 ≤ S3 := sum_nonneg fun _ _ => er_nonneg d _
  set χ' := d.V x s es with hχ'
  set c : ℕ → ℂ := fun i => ((1 / d.el (stp d.a x i) : ℝ) : ℂ) * (d.U x i ^ 3 * d.jl (stp d.a x i)) with hc
  have hcn : ∀ i, ‖c i‖ = d.jn (stp d.a x i) / d.el (stp d.a x i) := by
    intro i
    have := d.el_nonneg (stp d.a x i)
    simp only [hc]
    rw [norm_mul, norm_mul, norm_pow, d.U_unit, jl_norm, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    ring
  set R : ℕ → Fin 2 → ℂ := fun i => (d.gh x (i + 1) - d.gh x i) • (d.U x i • d.av (stp d.a x i) - χ') +
    c i • perp (d.V x i true - χ') + E i with hR
  -- the size of the errors of the steps
  have hRn : ∀ i ∈ range s, ‖R i‖ ≤ δ / 2 * d.dg (stp d.a x i) + δ / 2 * (d.jn (stp d.a x i) / d.el (stp d.a x i)) + d.er (stp d.a x i) := by
    intro i hi
    have hi' : i ≤ s := (mem_range.1 hi).le
    have hth := th_mem hl hL (stp d.a x i)
    refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) (hE1 i))
    · rw [norm_smul, gh_step, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (d.dg_nonneg _)
      have e : d.U x i • d.av (stp d.a x i) - χ' = ((d.th (stp d.a x i) : ℝ) : ℂ) • (d.V x i false - χ') +
          ((1 - d.th (stp d.a x i) : ℝ) : ℂ) • (d.V x i true - χ') := by
        unfold av V; push_cast; module
      rw [e]
      exact convex_norm hth.1 hth.2 (hclose i hi' s le_rfl false es) (hclose i hi' s le_rfl true es)
    · rw [norm_smul, hcn, norm_perp, mul_comm]
      exact mul_le_mul_of_nonneg_right (hclose i hi' s le_rfl true es) (div_nonneg (d.jn_nonneg _) (d.el_nonneg _))
  -- the sum of the steps
  have hsum : d.Th x s - d.Th x 0 = (d.gh x s - d.gh x 0) • χ' + (∑ i ∈ range s, c i) • perp χ' + ∑ i ∈ range s, R i := by
    rw [← sum_range_sub (d.Th x) s, ← sum_range_sub (d.gh x) s, sum_smul, sum_smul, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [hE2 i]
    simp only [hR, hc]
    rw [← perp_sub]
    module
  have hP0 := Th_sub_Ph hl hL x 0 e0
  have hPs := Th_sub_Ph hl hL x s es
  rw [stp_zero] at hP0
  set Et : Fin 2 → ℂ := ∑ i ∈ range s, R i - (d.Th x s - d.Ph x s es) + (d.Th x 0 - d.Ph x 0 e0) with hEt
  have hrel : d.Ph x s es - d.Ph x 0 e0 = (d.gh x s - d.gh x 0) • χ' + (∑ i ∈ range s, c i) • perp χ' + Et := by
    have : d.Ph x s es - d.Ph x 0 e0 = (d.Th x s - d.Th x 0) - (d.Th x s - d.Ph x s es) + (d.Th x 0 - d.Ph x 0 e0) := by abel
    rw [this, hsum, hEt]; abel
  have hEn : ‖Et‖ ≤ δ / 2 * (S1 + S2) + S3 + (2 * d.jn x + 2 * d.nn x) + (2 * d.jn (stp d.a x s) + 2 * d.nn (stp d.a x s)) := by
    have h1 : ‖∑ i ∈ range s, R i‖ ≤ δ / 2 * (S1 + S2) + S3 := by
      refine (norm_sum_le _ _).trans ((sum_le_sum hRn).trans (le_of_eq ?_))
      rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum]; ring
    have h2 := norm_add_le (∑ i ∈ range s, R i - (d.Th x s - d.Ph x s es)) (d.Th x 0 - d.Ph x 0 e0)
    have h3 := norm_sub_le (∑ i ∈ range s, R i) (d.Th x s - d.Ph x s es)
    linarith
  have hj : ‖∑ i ∈ range s, c i‖ ≤ S2 := (norm_sum_le _ _).trans (le_of_eq (sum_congr rfl fun i _ => hcn i))
  have hgd : ‖d.gh x s - d.gh x 0‖ ≤ S1 := by
    have := gh_path (d := d) x (Nat.zero_le s)
    rwa [← range_eq_Ico] at this
  have hn0 : ‖d.U x 0 ^ 3 * d.nl (stp d.a x 0) e0 (stp d.a x 0)‖ ≤ d.nn x := by
    rw [norm_mul, norm_pow, d.U_unit, one_pow, one_mul, stp_zero]; exact d.nl_le x e0
  have hns : ‖d.U x s ^ 3 * d.nl (stp d.a x s) es (stp d.a x s)‖ ≤ d.nn (stp d.a x s) := by
    rw [norm_mul, norm_pow, d.U_unit, one_pow, one_mul]; exact d.nl_le _ es
  have main := good_form_at ha ha' hδ hδ1 (d.V_unit x 0 e0) (d.V_unit x s es) (hclose 0 (Nat.zero_le _) s le_rfl e0 es)
    (d.gh x 0) (d.gh x s) _ _ (∑ i ∈ range s, c i) Et hrel
  obtain ⟨a1, a2⟩ := V_own x 0 e0 h01 h02
  obtain ⟨b1, b2⟩ := V_own x s es hs1 hs2
  rw [stp_zero] at a1 a2
  have hv : (fun i => cj (d.V x s es) i * d.gh x s - cj (d.V x 0 e0) i * d.gh x 0) = d.Fg (stp d.a x s) - d.Fg x := by
    funext i; rw [a2, b2]; rfl
  rw [a1, b1, hv] at main
  refine main.trans ?_
  have ha0 : 0 ≤ α := le_trans (by norm_num [alpha0] : 0 ≤ alpha0) ha
  have p1 := d.jn_nonneg x
  have p2 := d.nn_nonneg x
  have p3 := d.jn_nonneg (stp d.a x s)
  have p4 := d.nn_nonneg (stp d.a x s)
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ (mul_le_mul_of_nonneg_left ?_ ha0)) (by linarith)
  · refine pow_le_pow_left₀ (by positivity) ?_ 2
    linarith
  · refine pow_le_pow_left₀ (by positivity) ?_ 2
    linarith

omit [Mesh] in
/-- Absorb both errors uniformly while keeping the coefficient of the jump square. -/
private lemma absorb_at (ha : alpha0 ≤ α) (ha' : α ≤ 1) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    {p r p' R e : ℝ} (hR0 : 0 ≤ R) (hpp : 0 ≤ p')
    (h : p' + R ≤ 3 * δ * (p + r) + e) :
    (1 + 2 * δ) * ((p + p' + R) ^ 2 + α * (r + R) ^ 2) ≤ (1 + 1000 * δ) * (p ^ 2 + α * r ^ 2) + 100 / δ * e ^ 2 := by
  have h0 : ∀ w y : ℝ, 0 ≤ y → y ≤ 3 * δ * (p + r) + e →
      (w + y) ^ 2 ≤ (1 + δ) * w ^ 2 + 72 * δ * (p ^ 2 + r ^ 2) + 4 / δ * e ^ 2 := by
    intro w y hy hy2
    have h1 : 2 * w * y ≤ δ * w ^ 2 + y ^ 2 / δ := by
      have : 0 ≤ (δ * w - y) ^ 2 / δ := by positivity
      have e1 : (δ * w - y) ^ 2 / δ = δ * w ^ 2 - 2 * w * y + y ^ 2 / δ := by field_simp; ring
      linarith
    have h2 : y ^ 2 ≤ 36 * δ ^ 2 * (p ^ 2 + r ^ 2) + 2 * e ^ 2 := by
      have : y ^ 2 ≤ (3 * δ * (p + r) + e) ^ 2 := pow_le_pow_left₀ hy hy2 2
      nlinarith [sq_nonneg (3 * δ * (p + r) - e), mul_nonneg (sq_nonneg δ) (sq_nonneg (p - r))]
    have h3 : y ^ 2 ≤ y ^ 2 / δ := by rw [le_div_iff₀ hδ]; nlinarith [sq_nonneg y]
    have h4 : y ^ 2 / δ ≤ 36 * δ * (p ^ 2 + r ^ 2) + 2 / δ * e ^ 2 := by
      rw [div_le_iff₀ hδ]
      have : (36 * δ * (p ^ 2 + r ^ 2) + 2 / δ * e ^ 2) * δ = 36 * δ ^ 2 * (p ^ 2 + r ^ 2) + 2 * e ^ 2 := by field_simp
      rw [this]; exact h2
    have e2 : (4 : ℝ) / δ * e ^ 2 = 2 * (2 / δ * e ^ 2) := by ring
    rw [e2]
    nlinarith
  have h1 := h0 p (p' + R) (add_nonneg hpp hR0) h
  have h2 := h0 r R hR0 ((le_add_of_nonneg_left hpp).trans h)
  rw [← add_assoc] at h1
  have hed : 0 ≤ e ^ 2 / δ := by positivity
  have e3 : (4 : ℝ) / δ * e ^ 2 = 4 * (e ^ 2 / δ) := by ring
  have e4 : (100 : ℝ) / δ * e ^ 2 = 100 * (e ^ 2 / δ) := by ring
  rw [e3] at h1 h2
  rw [e4]
  have ha0 : 0 ≤ α := le_trans (by norm_num [alpha0] : 0 ≤ alpha0) ha
  have hP := sq_nonneg p
  have hQ := sq_nonneg r
  -- Both errors have the same bound. Their combined weight is at most two.
  have hcoef : 72 * (1 + α) * (p ^ 2 + r ^ 2) ≤ 320 * (p ^ 2 + α * r ^ 2) := by
    have hpa := mul_le_mul_of_nonneg_right ha' hP
    have hra := mul_le_mul_of_nonneg_right ha hQ
    unfold alpha0 at hra
    linarith only [hpa, hra, hP, hQ]
  have hmain : (p + p' + R) ^ 2 + α * (r + R) ^ 2 ≤
      (1 + 321 * δ) * (p ^ 2 + α * r ^ 2) + 8 * (e ^ 2 / δ) := by
    linarith only [h1, mul_le_mul_of_nonneg_left h2 ha0, mul_le_mul_of_nonneg_left hcoef hδ.le,
      mul_le_mul_of_nonneg_right ha' hed]
  refine (mul_le_mul_of_nonneg_left hmain (show 0 ≤ 1 + 2 * δ by positivity)).trans ?_
  rw [mul_add]
  refine add_le_add ?_ ?_
  · rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by nlinarith only [hδ, hδ1, mul_le_mul_of_nonneg_left hδ1 hδ.le])
      (by positivity)
  · rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith only [hδ1]) hed

/-- The estimate for one pair in a good window, with the local energies. -/
private lemma good_point_two_at (ha : alpha0 ≤ α) (ha' : α ≤ 1) (hl : 5 ≤ d.l) (hL : 2 * d.l ≤ L) (hb : 1 ≤ d.b) (hκ : 0 ≤ d.κ) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hκδ : d.κ ≤ δ) (x : T2 L) (s : ℕ) (hgood : d.Good δ x s) :
    formXYAt α δ (chiP (d.cb x)) (chiP (d.cb (stp d.a x s))) (d.Fg (stp d.a x s) - d.Fg x) ≤
      (1 + 1000 * δ) * ((∑ i ∈ range s, d.gS (stp d.a x i)) ^ 2 + α * (∑ i ∈ range s, d.jW (stp d.a x i)) ^ 2) +
        200000 / δ * ((∑ i ∈ range s, d.gW (stp d.a x i)) ^ 2 + (∑ i ∈ range s, d.tn (stp d.a x i)) ^ 2 +
          (∑ i ∈ range s, d.nS (stp d.a x i)) ^ 2 + (∑ i ∈ range s, d.nK (stp d.a x i)) ^ 2 + d.hW x + d.hW (stp d.a x s)) := by
  obtain ⟨g1, g2, g3⟩ := hgood
  have hdr : ∀ i < s, ¬d.Dr (stp d.a x i) := by
    intro i hi
    have := g1 (4 * d.l + i) (by omega)
    rwa [stp_bk_add] at this
  have hww : ∀ i ≤ s, d.WW (stp d.a x i) := by
    intro i hi
    have := ww_of_window hl hL hb (bk d.a x (4 * d.l)) (s + 8 * d.l) g1 (4 * d.l + i) (by omega) (by omega)
    rwa [stp_bk_add] at this
  have hw0 : d.WW x := by have := hww 0 (Nat.zero_le _); rwa [stp_zero] at this
  refine (good_point_at ha ha' hl hL hδ hδ1 x s g3).trans ?_
  have a1 : ∑ i ∈ range s, d.dg (stp d.a x i) ≤ ∑ i ∈ range s, d.gS (stp d.a x i) + ∑ i ∈ range s, d.gW (stp d.a x i) := by
    rw [← sum_add_distrib]; exact sum_le_sum fun i hi => dg_le (hdr i (mem_range.1 hi))
  have a2 : ∑ i ∈ range s, d.jn (stp d.a x i) / d.el (stp d.a x i) = ∑ i ∈ range s, d.jW (stp d.a x i) := by
    refine sum_congr rfl fun i hi => ?_
    unfold jW; rw [ite_eq_left (hww i (mem_range.1 hi).le)]
  have a3 : ∑ i ∈ range s, d.er (stp d.a x i) ≤ δ * ∑ i ∈ range s, d.jW (stp d.a x i) + 2 * ∑ i ∈ range s, d.tn (stp d.a x i) +
      ∑ i ∈ range s, d.nS (stp d.a x i) + ∑ i ∈ range s, d.nK (stp d.a x i) := by
    rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_le_sum fun i hi => er_le hl hL hκ hκδ (hdr i (mem_range.1 hi)) (hww i (mem_range.1 hi).le)
  have b1 := jn_nn_sq hl hL hw0
  have b2 := jn_nn_sq hl hL (hww s le_rfl)
  have c1 := add_nonneg (d.jn_nonneg x) (d.nn_nonneg x)
  have c2 := add_nonneg (d.jn_nonneg (stp d.a x s)) (d.nn_nonneg (stp d.a x s))
  have c3 : 0 ≤ ∑ i ∈ range s, d.er (stp d.a x i) := sum_nonneg fun _ _ => er_nonneg d _
  have c4 : 0 ≤ ∑ i ∈ range s, d.dg (stp d.a x i) := sum_nonneg fun _ _ => d.dg_nonneg _
  have c5 : 0 ≤ ∑ i ∈ range s, d.gS (stp d.a x i) := sum_nonneg fun _ _ => d.gS_nonneg _
  have c6 : 0 ≤ ∑ i ∈ range s, d.gW (stp d.a x i) := sum_nonneg fun _ _ => d.gW_nonneg _
  have c7 : 0 ≤ ∑ i ∈ range s, d.jW (stp d.a x i) := sum_nonneg fun _ _ => d.jW_nonneg _
  have c8 : 0 ≤ ∑ i ∈ range s, d.tn (stp d.a x i) := sum_nonneg fun _ _ => d.tn_nonneg _
  have c9 : 0 ≤ ∑ i ∈ range s, d.nS (stp d.a x i) := sum_nonneg fun _ _ => d.nS_nonneg _
  have c10 : 0 ≤ ∑ i ∈ range s, d.nK (stp d.a x i) := sum_nonneg fun _ _ => d.nK_nonneg _
  rw [a2]
  generalize ∑ i ∈ range s, d.dg (stp d.a x i) = D at *
  generalize ∑ i ∈ range s, d.er (stp d.a x i) = Er at *
  generalize ∑ i ∈ range s, d.gS (stp d.a x i) = P at *
  generalize ∑ i ∈ range s, d.gW (stp d.a x i) = P' at *
  generalize ∑ i ∈ range s, d.jW (stp d.a x i) = J at *
  generalize ∑ i ∈ range s, d.tn (stp d.a x i) = T at *
  generalize ∑ i ∈ range s, d.nS (stp d.a x i) = NS at *
  generalize ∑ i ∈ range s, d.nK (stp d.a x i) = NK at *
  generalize d.jn x + d.nn x = e0 at *
  generalize d.jn (stp d.a x s) + d.nn (stp d.a x s) = e1 at *
  have hD : δ * (D + J) ≤ δ * (P + J) + P' := by nlinarith
  have habs := absorb_at ha ha' hδ hδ1 (p := P) (r := J) (p' := P') (R := δ * (D + J) + 2 * Er + 6 * e0 + 6 * e1)
    (e := 2 * P' + 4 * T + 2 * NS + 2 * NK + 6 * e0 + 6 * e1) (by positivity) c6
    (by nlinarith [mul_nonneg hδ.le c5, mul_nonneg hδ.le c7])
  have hstep : (1 + 2 * δ) * ((D + (δ * (D + J) + 2 * Er + 6 * e0 + 6 * e1)) ^ 2 + α * (J + (δ * (D + J) + 2 * Er + 6 * e0 + 6 * e1)) ^ 2) ≤
      (1 + 2 * δ) * ((P + P' + (δ * (D + J) + 2 * Er + 6 * e0 + 6 * e1)) ^ 2 +
        α * (J + (δ * (D + J) + 2 * Er + 6 * e0 + 6 * e1)) ^ 2) := by
    gcongr
  refine hstep.trans (habs.trans (add_le_add le_rfl ?_))
  have hsq := six_sq P' T NS NK b1 b2
  calc 100 / δ * _ ≤ 100 / δ * (2000 * (P' ^ 2 + T ^ 2 + NS ^ 2 + NK ^ 2 + d.hW x + d.hW (stp d.a x s))) := by gcongr
    _ = _ := by ring

open Classical in
/-- **The pairs with the distance `s`.** -/
private lemma pairs_sum_at (ha : alpha0 ≤ α) (ha' : α ≤ 1) (hl : 5 ≤ d.l) (hL : 2 * d.l ≤ L) (hb : 1 ≤ d.b) (hκ : 0 ≤ d.κ) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hκδ : d.κ ≤ δ) (s : ℕ) (hs : d.l ≤ s) :
    torQAt α δ d.cb d.Fg d.a s ≤
      (1 + 1000 * δ) * (d.EgS + α * d.EjW) +
        200000 / δ * (3 / d.l * d.EgW + δ ^ 2 / (d.l * s) * d.EnW + d.EnS + 3 / d.l * d.EnK +
          2 / (s : ℝ) ^ 2 * ((d.l : ℝ) ^ 2 * d.EjW + d.EnW)) +
        ∑ x, 4 * ‖d.g x‖ ^ 2 * (if d.Bad δ x s then 1 / (s : ℝ) ^ 2 else 0) := by
  have hl0 : (0 : ℝ) < d.l := by exact_mod_cast (by omega : 0 < d.l)
  have hs0 : (0 : ℝ) < s := by exact_mod_cast (by omega : 0 < s)
  have ha0 : 0 ≤ α := le_trans (by norm_num [alpha0] : 0 ≤ alpha0) ha
  set Rg : T2 L → ℝ := fun x =>
    (1 + 1000 * δ) * ((∑ i ∈ range s, d.gS (stp d.a x i)) ^ 2 + α * (∑ i ∈ range s, d.jW (stp d.a x i)) ^ 2) +
      200000 / δ * ((∑ i ∈ range s, d.gW (stp d.a x i)) ^ 2 + δ ^ 2 / d.l * ∑ i ∈ range s, d.nW (stp d.a x i) ^ 2 +
        (∑ i ∈ range s, d.nS (stp d.a x i)) ^ 2 + (∑ i ∈ range s, d.nK (stp d.a x i)) ^ 2 + d.hW x + d.hW (stp d.a x s)) with hRg
  have hRg0 : ∀ x, 0 ≤ Rg x := by
    intro x
    have h1 := d.hW_nonneg x
    have h2 := d.hW_nonneg (stp d.a x s)
    have h3 : 0 ≤ ∑ i ∈ range s, d.nW (stp d.a x i) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
    simp only [hRg]
    positivity
  set fB : T2 L → ℝ := fun x => if d.Bad δ x s then 2 * ‖d.g x‖ ^ 2 else 0 with hfB
  have hfB0 : ∀ x, 0 ≤ fB x := by intro x; simp only [hfB]; split_ifs <;> positivity
  -- one pair
  have one : ∀ x, formXYAt α δ (chiP (d.cb x)) (chiP (d.cb (stp d.a x s))) (d.Fg (stp d.a x s) - d.Fg x) ≤
      Rg x + fB x + fB (stp d.a x s) := by
    intro x
    by_cases hg : d.Good δ x s
    · have h1 := good_point_two_at ha ha' hl hL hb hκ hδ hδ1 hκδ x s hg
      have h2 : (∑ i ∈ range s, d.tn (stp d.a x i)) ^ 2 ≤ δ ^ 2 / d.l * ∑ i ∈ range s, d.nW (stp d.a x i) ^ 2 := by
        have h3 := tn_window hl hL x (range s)
        have h4 : ∑ i ∈ range s, d.ta (stp d.a x i) ≤ δ ^ 2 := by
          refine le_trans ?_ hg.2.1
          calc _ = ∑ i ∈ range s, d.ta (stp d.a (bk d.a x (4 * d.l)) (4 * d.l + i)) := sum_congr rfl fun i _ => by rw [stp_bk_add]
            _ ≤ ∑ i ∈ range (4 * d.l), d.ta (stp d.a (bk d.a x (4 * d.l)) i) +
                ∑ i ∈ range s, d.ta (stp d.a (bk d.a x (4 * d.l)) (4 * d.l + i)) :=
                le_add_of_nonneg_left (sum_nonneg fun _ _ => d.ta_nonneg _)
            _ = ∑ i ∈ range (4 * d.l + s), d.ta (stp d.a (bk d.a x (4 * d.l)) i) := (sum_range_add _ _ _).symm
            _ ≤ _ := sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (by omega)) fun _ _ _ => d.ta_nonneg _
        have h5 : 0 ≤ ∑ i ∈ range s, d.nW (stp d.a x i) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
        rw [div_mul_eq_mul_div, le_div_iff₀ hl0, mul_comm]
        exact h3.trans (mul_le_mul_of_nonneg_right h4 h5)
      have h6 : formXYAt α δ (chiP (d.cb x)) (chiP (d.cb (stp d.a x s))) (d.Fg (stp d.a x s) - d.Fg x) ≤ Rg x := by
        refine h1.trans ?_
        simp only [hRg]
        gcongr
      linarith [hfB0 x, hfB0 (stp d.a x s)]
    · obtain ⟨b1, b2⟩ := bad_of_pair hg
      have h1 := (formXYAt_le ha' δ (d.cb_unit x) (d.cb_unit (stp d.a x s)) (d.Fg (stp d.a x s) - d.Fg x)).trans (sq2_sub _ _)
      rw [sq2_Fg, sq2_Fg] at h1
      have e1 : fB x = 2 * ‖d.g x‖ ^ 2 := ite_eq_left b1
      have e2 : fB (stp d.a x s) = 2 * ‖d.g (stp d.a x s)‖ ^ 2 := ite_eq_left b2
      linarith [hRg0 x]
  have hsum := sum_le_sum fun x (_ : x ∈ (univ : Finset (T2 L))) => one x
  rw [sum_add_distrib, sum_add_distrib, sum_stp d.a fB s] at hsum
  -- the sums over the torus
  have hRs : ∑ x, Rg x ≤ (s : ℝ) ^ 2 * ((1 + 1000 * δ) * (d.EgS + α * d.EjW) +
        200000 / δ * (3 / d.l * d.EgW + δ ^ 2 / (d.l * s) * d.EnW + d.EnS + 3 / d.l * d.EnK +
          2 / (s : ℝ) ^ 2 * ((d.l : ℝ) ^ 2 * d.EjW + d.EnW))) := by
    have t1 := window_sq d.a d.gS s
    have t2 := window_sq d.a d.jW s
    have t3 := wall_window_sq (by omega) hL d.v d.a d.gW gW_wall s hs
    have t4 := sum_window d.a (fun x => d.nW x ^ 2) s
    have t5 := window_sq d.a d.nS s
    have t6 := wall_window_sq (by omega) hL d.v d.a d.nK nK_wall s hs
    have t7 := sum_stp d.a d.hW s
    have t8 : ∑ x, d.hW x = (d.l : ℝ) ^ 2 * d.EjW + d.EnW := by
      unfold hW EjW EnW; rw [sum_add_distrib, mul_sum]
    have e : ∑ x, Rg x = (1 + 1000 * δ) * (∑ x, (∑ i ∈ range s, d.gS (stp d.a x i)) ^ 2 +
          α * ∑ x, (∑ i ∈ range s, d.jW (stp d.a x i)) ^ 2) +
        200000 / δ * (∑ x, (∑ i ∈ range s, d.gW (stp d.a x i)) ^ 2 + δ ^ 2 / d.l * ∑ x, ∑ i ∈ range s, d.nW (stp d.a x i) ^ 2 +
          ∑ x, (∑ i ∈ range s, d.nS (stp d.a x i)) ^ 2 + ∑ x, (∑ i ∈ range s, d.nK (stp d.a x i)) ^ 2 +
          ∑ x, d.hW x + ∑ x, d.hW (stp d.a x s)) := by
      simp only [hRg, sum_add_distrib, ← mul_sum]
    rw [e, t4, t7, t8]
    calc _ ≤ (1 + 1000 * δ) * ((s : ℝ) ^ 2 * d.EgS + α * ((s : ℝ) ^ 2 * d.EjW)) +
          200000 / δ * (3 * (s : ℝ) ^ 2 / d.l * d.EgW + δ ^ 2 / d.l * (s * d.EnW) + (s : ℝ) ^ 2 * d.EnS +
            3 * (s : ℝ) ^ 2 / d.l * d.EnK + ((d.l : ℝ) ^ 2 * d.EjW + d.EnW) + ((d.l : ℝ) ^ 2 * d.EjW + d.EnW)) := by
          unfold EgS EjW EgW EnW EnS EnK
          gcongr
      _ = _ := by field_simp; ring
  have hfin : torQAt α δ d.cb d.Fg d.a s = 1 / (s : ℝ) ^ 2 *
      ∑ x, formXYAt α δ (chiP (d.cb x)) (chiP (d.cb (stp d.a x s))) (d.Fg (stp d.a x s) - d.Fg x) := rfl
  have hB : ∑ x, 4 * ‖d.g x‖ ^ 2 * (if d.Bad δ x s then 1 / (s : ℝ) ^ 2 else 0) = 1 / (s : ℝ) ^ 2 * (∑ x, fB x + ∑ x, fB x) := by
    rw [← sum_add_distrib, mul_sum]
    refine sum_congr rfl fun x _ => ?_
    simp only [hfB]
    split_ifs <;> ring
  rw [hfin, hB]
  calc _ ≤ 1 / (s : ℝ) ^ 2 * ((s : ℝ) ^ 2 * ((1 + 1000 * δ) * (d.EgS + α * d.EjW) +
        200000 / δ * (3 / d.l * d.EgW + δ ^ 2 / (d.l * s) * d.EnW + d.EnS + 3 / d.l * d.EnK +
          2 / (s : ℝ) ^ 2 * ((d.l : ℝ) ^ 2 * d.EjW + d.EnW))) + (∑ x, fB x + ∑ x, fB x)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        linarith
    _ = _ := by rw [mul_add, ← mul_assoc, one_div, inv_mul_cancel₀ (by positivity), one_mul]

end Dat

open Classical in
/-- The pairs of all distances, before the bad pairs are estimated. -/
private lemma avg_pairs_at (ha : alpha0 ≤ α) (ha' : α ≤ 1) [Mesh] {L : ℕ} [NeZero L] (d : Dat L) (δ : ℝ) (n₀ s₀ : ℕ) (hl : 5 ≤ d.l) (hL : 2 * d.l ≤ L) (hb : 1 ≤ d.b) (hκ : 0 ≤ d.κ)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hκδ' : d.κ ≤ δ) (hn1 : 1 ≤ n₀) (hs5 : 5 * d.l ≤ s₀) (hr : (d.l : ℝ) / s₀ ≤ δ) :
    scaleAvg n₀ s₀ (torQAt α δ d.cb d.Fg d.a) ≤
      ((1 + 1000 * δ) * (d.EgS + α * d.EjW) + 200000 / δ * (3 / d.l * d.EgW + 3 / (s₀ * d.l) * d.EnW + d.EnS + 3 / d.l * d.EnK +
        2 * δ ^ 2 * d.EjW)) +
        ∑ x, 4 * ‖d.g x‖ ^ 2 * scaleAvg n₀ s₀ (fun s => if d.Bad δ x s then 1 / (s : ℝ) ^ 2 else 0) := by
  have hs1 : 1 ≤ s₀ := by omega
  have hl0 : (0 : ℝ) < d.l := by exact_mod_cast (by omega : 0 < d.l)
  have hs0 : (0 : ℝ) < s₀ := by exact_mod_cast hs1
  have hs5' : 5 * (d.l : ℝ) ≤ s₀ := by exact_mod_cast hs5
  have p2 := d.EjW_nonneg
  have p4 := d.EnW_nonneg
  rw [← avg_split n₀ s₀ hn1 hs1]
  refine avg_mono n₀ s₀ fun s h1 _ => ?_
  refine (Dat.pairs_sum_at ha ha' hl hL hb hκ hδ hδ1 hκδ' s (by omega)).trans ?_
  have hss : (s₀ : ℝ) ≤ s := by exact_mod_cast h1
  have hsp : (0 : ℝ) < s := by linarith
  have q1 : δ ^ 2 / (d.l * s) * d.EnW ≤ 1 / (s₀ * d.l) * d.EnW := by
    refine mul_le_mul_of_nonneg_right ?_ p4
    rw [mul_comm (d.l : ℝ)]
    gcongr
    exact pow_le_one₀ hδ.le hδ1
  have q2 : 2 / (s : ℝ) ^ 2 * ((d.l : ℝ) ^ 2 * d.EjW + d.EnW) ≤ 2 * δ ^ 2 * d.EjW + 2 / (s₀ * d.l) * d.EnW := by
    have r1 : 2 / (s : ℝ) ^ 2 * (d.l : ℝ) ^ 2 ≤ 2 * δ ^ 2 := by
      calc _ ≤ 2 / (s₀ : ℝ) ^ 2 * (d.l : ℝ) ^ 2 := by gcongr
        _ = 2 * ((d.l : ℝ) / s₀) ^ 2 := by ring
        _ ≤ _ := by gcongr
    have r2 : 2 / (s : ℝ) ^ 2 ≤ 2 / (s₀ * d.l) := by
      have : (s₀ : ℝ) * d.l ≤ s ^ 2 := by nlinarith
      gcongr
    have r3 := mul_le_mul_of_nonneg_right r1 p2
    have r4 := mul_le_mul_of_nonneg_right r2 p4
    linarith
  have q3 : (3 : ℝ) / (s₀ * d.l) * d.EnW = 1 / (s₀ * d.l) * d.EnW + 2 / (s₀ * d.l) * d.EnW := by ring
  have q4 : 3 / d.l * d.EgW + δ ^ 2 / (d.l * s) * d.EnW + d.EnS + 3 / d.l * d.EnK +
      2 / (s : ℝ) ^ 2 * ((d.l : ℝ) ^ 2 * d.EjW + d.EnW) ≤
      3 / d.l * d.EgW + 3 / (s₀ * d.l) * d.EnW + d.EnS + 3 / d.l * d.EnK + 2 * δ ^ 2 * d.EjW := by
    rw [q3]; linarith
  have q5 := mul_le_mul_of_nonneg_left q4 (show (0 : ℝ) ≤ 200000 / δ by positivity)
  linarith

set_option maxHeartbeats 1000000 in
/-- Proposition A.3 for the lines in one direction. -/
private lemma line_dir_at (ha : alpha0 ≤ α) (ha' : α ≤ 1) : ∃ C : ℝ, 5 ≤ C ∧ ∀ [Mesh] (L : ℕ) [NeZero L] (d : Dat L) (δ : ℝ) (n₀ s₀ : ℕ) (w β₁ : ℝ), 0 < δ → δ < 1 / C →
    1 / δ ^ 3 ≤ n₀ → 5 ≤ d.l → 1 ≤ d.b → 0 < d.κ → d.κ ≤ δ ^ 2 → (d.l : ℝ) / δ ^ 4 ≤ s₀ → 2 ^ (n₀ + 3) * s₀ ≤ L →
    1 / δ ^ 3 ≤ w * d.l → 0 < w → 0 < β₁ → 1 ≤ δ * β₁ * s₀ →
    (∀ x, d.Dr x → (d.g x = 0 ∨ Marked d.b d.κ d.l d.v d.Y d.ω x) ∧
      (d.g (x + ee d.a) = 0 ∨ Marked d.b d.κ d.l d.v d.Y d.ω (x + ee d.a))) →
    scaleAvg n₀ s₀ (torQAt α δ d.cb d.Fg d.a) ≤
      (1 + C * δ) * (d.EgS + α * d.EjW) + C * δ * (w * d.EgW + β₁ * d.Emk) +
        C / δ ^ 2 * (1 / (s₀ * d.l) * d.EnW + d.EnS + 1 / d.l * d.EnK) := by
  classical
  obtain ⟨K, hK, hbad⟩ := Dat.bad_sum
  refine ⟨2000000 + 10 * K, by linarith, ?_⟩
  intro _ L _ d δ n₀ s₀ w β₁ hδ hδC hn hl hb hκ hκδ hls hLL hwl hw hβ hβs hmark
  have hC0 : (0 : ℝ) < 2000000 + 10 * K := by linarith
  have hδ5 : δ < 1 / 5 := hδC.trans_le (one_div_le_one_div_of_le (by norm_num) (by linarith))
  have hδ1 : δ ≤ 1 := by linarith
  have hl0 : (0 : ℝ) < d.l := by exact_mod_cast (by omega : 0 < d.l)
  have hl1 : (1 : ℝ) ≤ d.l := by exact_mod_cast (by omega : 1 ≤ d.l)
  have hls' : (d.l : ℝ) ≤ s₀ * δ ^ 4 := by rwa [div_le_iff₀ (by positivity)] at hls
  have h4 : δ ^ 4 ≤ 1 / 5 := by
    calc δ ^ 4 ≤ (1 / 5) ^ 4 := by gcongr
      _ ≤ _ := by norm_num
  have hs5' : 5 * (d.l : ℝ) ≤ s₀ := by
    have : (s₀ : ℝ) * δ ^ 4 ≤ s₀ * (1 / 5) := by gcongr
    linarith
  have hs5 : 5 * d.l ≤ s₀ := by exact_mod_cast hs5'
  have hs1 : 1 ≤ s₀ := by omega
  have hs0 : (0 : ℝ) < s₀ := by exact_mod_cast hs1
  have hn' : (1 : ℝ) ≤ n₀ := by
    refine le_trans ?_ hn
    rw [le_div_iff₀ (by positivity), one_mul]
    exact pow_le_one₀ hδ.le hδ1
  have hn1 : 1 ≤ n₀ := by exact_mod_cast hn'
  have hn0 : (0 : ℝ) < n₀ := by linarith
  have hκδ' : d.κ ≤ δ := hκδ.trans (by nlinarith)
  have hL : 2 * d.l ≤ L := by
    have : 2 * s₀ ≤ 2 ^ (n₀ + 3) * s₀ := Nat.mul_le_mul_right _ (by
      calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ (n₀ + 3) := Nat.pow_le_pow_right (by norm_num) (by omega))
    omega
  have p1 := d.EgS_nonneg
  have p2 := d.EjW_nonneg
  have p3 := d.EgW_nonneg
  have p4 := d.EnW_nonneg
  have p5 := d.EnS_nonneg
  have p6 := d.EnK_nonneg
  have p7 := d.Emk_nonneg
  have hr : (d.l : ℝ) / s₀ ≤ δ := by
    rw [div_le_iff₀ hs0]
    have : δ ^ 4 ≤ δ := by
      calc δ ^ 4 = δ * δ ^ 3 := by ring
        _ ≤ δ * 1 := by gcongr; exact pow_le_one₀ hδ.le hδ1
        _ = δ := mul_one _
    nlinarith
  have havg := avg_pairs_at ha ha' d δ n₀ s₀ hl hL hb hκ.le hδ hδ1 hκδ' hn1 hs5 hr
  have hb2 := hbad L d δ n₀ s₀ hl hb hκ.le (hκδ'.trans hδ1) hδ hδ1 hn1 hs5 hLL hmark
  refine (havg.trans (add_le_add le_rfl hb2)).trans ?_
  -- the constants
  have k1 : K / (n₀ * δ ^ 2) ≤ K * δ := by
    have : 1 ≤ n₀ * δ ^ 3 := by rwa [div_le_iff₀ (by positivity)] at hn
    rw [div_le_iff₀ (by positivity)]
    calc K = K * 1 := (mul_one K).symm
      _ ≤ K * (n₀ * δ ^ 3) := by gcongr
      _ = _ := by ring
  have k2 : 1 / (d.l : ℝ) ≤ δ ^ 3 * w := by
    rw [div_le_iff₀ (by positivity)] at hwl ⊢
    linarith
  have k3 : 1 / (s₀ : ℝ) ≤ δ * β₁ := by rw [div_le_iff₀ hs0]; exact hβs
  have hnz : 0 ≤ 1 / (s₀ * d.l) * d.EnW := by positivity
  have hkz : 0 ≤ 1 / d.l * d.EnK := by positivity
  set A1 := 1 / (s₀ * d.l) * d.EnW with hA1
  set A2 := 1 / d.l * d.EnK with hA2
  have m1 : 1 / (d.l : ℝ) * d.EgW ≤ δ ^ 2 * (δ * (w * d.EgW)) := by
    calc _ ≤ δ ^ 3 * w * d.EgW := by gcongr
      _ = _ := by ring
  have m2 : 1 / (s₀ : ℝ) * d.Emk ≤ δ * (β₁ * d.Emk) := by
    calc _ ≤ δ * β₁ * d.Emk := by gcongr
      _ = _ := by ring
  have m3 : 1 / (s₀ * d.l) * ((d.l : ℝ) ^ 2 * d.EjW + d.EnW) ≤ d.EjW + A1 := by
    have e : 1 / (s₀ * d.l) * ((d.l : ℝ) ^ 2 * d.EjW + d.EnW) = (d.l : ℝ) / s₀ * d.EjW + A1 := by rw [hA1]; field_simp
    rw [e]
    have := mul_le_mul_of_nonneg_right (hr.trans hδ1) p2
    linarith
  have hWw : 0 ≤ w * d.EgW := by positivity
  have hMm : 0 ≤ β₁ * d.Emk := by positivity
  have hd2 : δ ^ 2 ≤ 1 := pow_le_one₀ hδ.le hδ1
  have z1 : δ ≤ 1 / δ ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    calc δ * δ ^ 2 = δ ^ 3 := by ring
      _ ≤ 1 := pow_le_one₀ hδ.le hδ1
  have z2 : 1 / δ ≤ 1 / δ ^ 2 := one_div_le_one_div_of_le (by positivity) (by nlinarith)
  have hN0 : 0 ≤ A1 + d.EnS + A2 := by positivity
  -- the first part
  have f1 : 200000 / δ * (3 / d.l * d.EgW + 3 / (s₀ * d.l) * d.EnW + d.EnS + 3 / d.l * d.EnK + 2 * δ ^ 2 * d.EjW) ≤
      600000 * (δ * (w * d.EgW)) + 600000 * (1 / δ ^ 2 * (A1 + d.EnS + A2)) + 400000 * (δ * d.EjW) := by
    have e : 200000 / δ * (3 / d.l * d.EgW + 3 / (s₀ * d.l) * d.EnW + d.EnS + 3 / d.l * d.EnK + 2 * δ ^ 2 * d.EjW) =
        600000 * (1 / δ * (1 / (d.l : ℝ) * d.EgW)) + 1 / δ * (600000 * A1 + 200000 * d.EnS + 600000 * A2) + 400000 * (δ * d.EjW) := by
      rw [hA1, hA2]; field_simp; ring
    rw [e]
    have g1 : 1 / δ * (1 / (d.l : ℝ) * d.EgW) ≤ δ * (w * d.EgW) := by
      calc _ ≤ 1 / δ * (δ ^ 2 * (δ * (w * d.EgW))) := by gcongr
        _ = δ * (δ * (w * d.EgW)) := by field_simp
        _ ≤ 1 * (δ * (w * d.EgW)) := by gcongr
        _ = _ := one_mul _
    have g2 : 1 / δ * (600000 * A1 + 200000 * d.EnS + 600000 * A2) ≤ 600000 * (1 / δ ^ 2 * (A1 + d.EnS + A2)) := by
      calc _ ≤ 1 / δ ^ 2 * (600000 * (A1 + d.EnS + A2)) := by gcongr; linarith
        _ = _ := by ring
    linarith
  -- the second part
  have f2 : K / (n₀ * δ ^ 2) * (d.EgS + d.EjW + d.EnS + 1 / d.l * (d.EgW + d.EnK) + 1 / s₀ * d.Emk +
        1 / (s₀ * d.l) * ((d.l : ℝ) ^ 2 * d.EjW + d.EnW)) ≤
      K * (δ * d.EgS + 2 * (δ * d.EjW) + δ * (w * d.EgW) + δ * (β₁ * d.Emk) + 1 / δ ^ 2 * (A1 + d.EnS + A2)) := by
    have g0 : 0 ≤ 1 / (d.l : ℝ) * d.EgW := by positivity
    have g1 : d.EgS + d.EjW + d.EnS + 1 / d.l * (d.EgW + d.EnK) + 1 / s₀ * d.Emk + 1 / (s₀ * d.l) * ((d.l : ℝ) ^ 2 * d.EjW + d.EnW) ≤
        d.EgS + 2 * d.EjW + w * d.EgW + β₁ * d.Emk + (A1 + d.EnS + A2) := by
      have h1 : 1 / (d.l : ℝ) * (d.EgW + d.EnK) = 1 / d.l * d.EgW + A2 := by rw [hA2]; ring
      have h2 : δ ^ 2 * (δ * (w * d.EgW)) ≤ 1 * (1 * (w * d.EgW)) := by gcongr
      have h3 : δ * (β₁ * d.Emk) ≤ 1 * (β₁ * d.Emk) := by gcongr
      rw [h1]; linarith
    have g2 : 0 ≤ d.EgS + 2 * d.EjW + w * d.EgW + β₁ * d.Emk + (A1 + d.EnS + A2) := by positivity
    calc _ ≤ K / (n₀ * δ ^ 2) * (d.EgS + 2 * d.EjW + w * d.EgW + β₁ * d.Emk + (A1 + d.EnS + A2)) := by gcongr
      _ ≤ K * δ * (d.EgS + 2 * d.EjW + w * d.EgW + β₁ * d.Emk + (A1 + d.EnS + A2)) := by gcongr
      _ = K * (δ * d.EgS + 2 * (δ * d.EjW) + δ * (w * d.EgW) + δ * (β₁ * d.Emk) + δ * (A1 + d.EnS + A2)) := by ring
      _ ≤ _ := by gcongr
  refine (add_le_add (add_le_add le_rfl f1) f2).trans ?_
  have e : (2000000 + 10 * K) / δ ^ 2 * (A1 + d.EnS + A2) = (2000000 + 10 * K) * (1 / δ ^ 2 * (A1 + d.EnS + A2)) := by ring
  rw [e]
  have n1 : 0 ≤ 1 / δ ^ 2 * (A1 + d.EnS + A2) := by positivity
  have n2 : 0 ≤ δ * d.EgS := by positivity
  have n3 : 0 ≤ δ * d.EjW := by positivity
  have n4 : 0 ≤ δ * (w * d.EgW) := by positivity
  have n5 : 0 ≤ δ * (β₁ * d.Emk) := by positivity
  have hK0 : 0 ≤ K := by linarith
  have w1 := mul_nonneg hK0 n1
  have w2 := mul_nonneg hK0 n2
  have w3 := mul_nonneg hK0 n3
  have w4 := mul_nonneg hK0 n4
  have w5 := mul_nonneg hK0 n5
  -- The bad-window bound is independent of α. Charge its jump terms using the lower endpoint.
  have a3 := mul_le_mul_of_nonneg_right ha n3
  have b3 := mul_le_mul_of_nonneg_right ha w3
  unfold alpha0 at a3 b3
  linarith only [n1, n2, n3, n4, n5, w1, w2, w3, w4, w5, a3, b3]

end Ln

/-- The two-direction line bound for a variable transverse coefficient.
The data and scale conditions are identical to those of `lines_bound`. -/
theorem lines_bound_at (α : ℝ) (ha : HubbardPlane.alpha0 ≤ α) (ha' : α ≤ 1) : ∃ C : ℝ, 1 ≤ C ∧ ∀ δ : ℝ, 0 < δ → δ < 1 / C →
    ∀ [Mesh] (L : ℕ) [NeZero L] (n₀ s₀ b l : ℕ) (κ w β₁ : ℝ) (v : T2 L) (Y : Finset (T2 L)) (ω : T2 L → Label (T2 L)) (g : T2 L → ℂ)
      (N : T2 L → T2 L → ℂ), 1 ≤ b →
      1 / δ ^ 3 ≤ n₀ → 5 ≤ l → 0 < κ → κ ≤ δ ^ 2 → (l : ℝ) / δ ^ 4 ≤ s₀ → 2 ^ (n₀ + 3) * s₀ ≤ L → 1 / δ ^ 3 ≤ w * l → 0 < w → 0 < β₁ →
      1 ≤ δ * β₁ * s₀ →
      (∀ a x, DropB κ l v Y ω a x → ¬StarB b l v Y ω a x →
        (g x = 0 ∨ Marked b κ l v Y ω x) ∧ (g (x + ee a) = 0 ∨ Marked b κ l v Y ω (x + ee a))) →
      torQbarAt α δ n₀ s₀ (cbar l v ω) (fun x i => cbar l v ω x i * g x) ≤
        (1 + C * δ) * (freeStarE b l v Y ω g + α * jumpSum κ l v Y ω g N) +
          C * δ * (w * weakSum κ l v Y ω g + β₁ * markSum b κ l v Y ω g) + C / δ ^ 2 * noiseSum b κ l s₀ v Y ω N := by
  classical
  obtain ⟨C, hC, hdir⟩ := Ln.line_dir_at ha ha'
  refine ⟨2 * C, by linarith, ?_⟩
  intro δ hδ hδC _ L _ n₀ s₀ b l κ w β₁ v Y ω g N hb hn hl hκ hκδ hls hLL hwl hw hβ hβs hmark
  have hC0 : 0 < C := by linarith
  have hδC' : δ < 1 / C := hδC.trans_le (one_div_le_one_div_of_le hC0 (by linarith))
  set D : Fin 2 → Ln.Dat L := datOf b κ l v Y ω g N with hD
  have h : ∀ a, scaleAvg n₀ s₀ (torQAt α δ (cbar l v ω) (fun x i => cbar l v ω x i * g x) a) ≤
      (1 + C * δ) * ((D a).EgS + α * (D a).EjW) + C * δ * (w * (D a).EgW + β₁ * (D a).Emk) +
        C / δ ^ 2 * (1 / (s₀ * l) * (D a).EnW + (D a).EnS + 1 / l * (D a).EnK) := fun a =>
    hdir L (D a) δ n₀ s₀ w β₁ hδ hδC' hn hl hb hκ hκδ hls hLL hwl hw hβ hβs fun x hx => hmark a x hx.1 hx.2
  -- the bonds of `free*` have the phase one
  have hphase : ∀ a x, StarB b l v Y ω a x → bondPhase l v ω a x = 1 := by
    intro a x hx
    have := Ln.Dat.St_cell (d := D a) hb hx
    unfold bondPhase
    exact ite_eq_left this
  have s1 : ∑ a, (D a).EgS = freeStarE b l v Y ω g := by
    unfold Ln.Dat.EgS freeStarE
    refine sum_congr rfl fun a _ => sum_congr rfl fun x _ => ?_
    unfold Ln.Dat.gS
    rw [ite_sq]
    by_cases hx : StarB b l v Y ω a x
    · rw [ite_eq_left (show (D a).St x from hx), ite_eq_left (by unfold StarB at hx; exact hx)]
      change ‖g (x + ee a) - bondPhase l v ω a x * g x‖ ^ 2 = _
      rw [hphase a x hx, one_mul]
    · rw [ite_eq_right (show ¬(D a).St x from hx), ite_eq_right (by unfold StarB at hx; exact hx)]
  have s2 : ∑ a, (D a).EjW = jumpSum κ l v Y ω g N := by
    unfold Ln.Dat.EjW jumpSum
    refine sum_congr rfl fun a _ => sum_congr rfl fun x _ => ?_
    unfold Ln.Dat.jW
    rw [ite_sq, div_pow]
    rfl
  have s3 : ∑ a, (D a).EgW = weakSum κ l v Y ω g := by
    unfold Ln.Dat.EgW weakSum
    refine sum_congr rfl fun a _ => sum_congr rfl fun x _ => ?_
    unfold Ln.Dat.gW
    rw [ite_sq]
    rfl
  have s4 : ∑ a, (D a).Emk = 2 * markSum b κ l v Y ω g := by
    have : ∀ a, (D a).Emk = markSum b κ l v Y ω g := fun a => rfl
    rw [Fin.sum_univ_two, this, this]; ring
  have hl0 : (0 : ℝ) < l := by exact_mod_cast (by omega : 0 < l)
  have s5 : ∑ a, (1 / ((s₀ : ℝ) * l) * (D a).EnW + (D a).EnS + 1 / l * (D a).EnK) ≤ 2 * noiseSum b κ l s₀ v Y ω N := by
    have t1 : ∑ a, (D a).EnW ≤ 2 * ∑ a, ∑ x, ∑ e : Bool, if WeakWall κ l v Y ω (wallCell l v a x false) (wallCell l v a x true) then
        ‖N (wallCell l v a x e) x‖ ^ 2 else 0 := by
      unfold Ln.Dat.EnW
      rw [mul_sum]
      refine sum_le_sum fun a _ => ?_
      rw [mul_sum]
      refine sum_le_sum fun x _ => ?_
      unfold Ln.Dat.nW
      rw [ite_sq, Fintype.sum_bool]
      change (if WeakWall κ l v Y ω (wallCell l v a x false) (wallCell l v a x true) then
        (‖N (wallCell l v a x false) x‖ + ‖N (wallCell l v a x true) x‖) ^ 2 else 0) ≤ _
      split_ifs
      · exact add_sq_le _ _
      · simp
    have t2 : ∑ a, (D a).EnS ≤ 2 * ∑ a, ∑ x, ∑ e : Bool, if WeakWall κ l v Y ω (wallCell l v a x false) (wallCell l v a x true) ∧
        StarB b l v Y ω a x then ‖N (wallCell l v a x e) (x + ee a) - N (wallCell l v a x e) x‖ ^ 2 else 0 := by
      unfold Ln.Dat.EnS
      rw [mul_sum]
      refine sum_le_sum fun a _ => ?_
      rw [mul_sum]
      refine sum_le_sum fun x _ => ?_
      unfold Ln.Dat.nS
      rw [ite_sq, Fintype.sum_bool]
      change (if WeakWall κ l v Y ω (wallCell l v a x false) (wallCell l v a x true) ∧ StarB b l v Y ω a x then
        (‖N (wallCell l v a x false) (x + ee a) - bondPhase l v ω a x * N (wallCell l v a x false) x‖ +
          ‖N (wallCell l v a x true) (x + ee a) - bondPhase l v ω a x * N (wallCell l v a x true) x‖) ^ 2 else 0) ≤ _
      split_ifs with hx
      · rw [hphase a x hx.2, one_mul, one_mul]; exact add_sq_le _ _
      · simp
    have hL : 2 * l ≤ L := by
      have h1 : (l : ℝ) ≤ s₀ := by
        have hδ1 : δ ≤ 1 := hδC'.le.trans ((div_le_one hC0).2 (by linarith))
        refine le_trans ?_ hls
        rw [le_div_iff₀ (by positivity)]
        nlinarith [pow_le_one₀ hδ.le hδ1 (n := 4)]
      have h2 : l ≤ s₀ := by exact_mod_cast h1
      have : 2 * s₀ ≤ 2 ^ (n₀ + 3) * s₀ := Nat.mul_le_mul_right _ (by
        calc 2 = 2 ^ 1 := rfl
          _ ≤ 2 ^ (n₀ + 3) := Nat.pow_le_pow_right (by norm_num) (by omega))
      omega
    have t3 : ∑ a, (D a).EnK ≤ 2 * ∑ a, ∑ x, ∑ e : Bool, if WeakB κ l v Y ω a x then
        ‖N (cellIdx l v (if e then x + ee a else x)) (x + ee a) -
          bondPhase l v ω a x * N (cellIdx l v (if e then x + ee a else x)) x‖ ^ 2 else 0 := by
      unfold Ln.Dat.EnK
      rw [mul_sum]
      refine sum_le_sum fun a _ => ?_
      rw [mul_sum]
      refine sum_le_sum fun x _ => ?_
      unfold Ln.Dat.nK
      rw [ite_sq, Fintype.sum_bool]
      change (if WeakB κ l v Y ω a x then
        (‖N (wallCell l v a x false) (x + ee a) - bondPhase l v ω a x * N (wallCell l v a x false) x‖ +
          ‖N (wallCell l v a x true) (x + ee a) - bondPhase l v ω a x * N (wallCell l v a x true) x‖) ^ 2 else 0) ≤ _
      simp only [Bool.false_eq_true, ↓reduceIte]
      split_ifs with hx
      · obtain ⟨c1, c2⟩ := Ln.wall_cells hl hL v a x hx.1
        rw [c1, c2]
        exact add_sq_le _ _
      · simp
    unfold noiseSum
    rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum]
    have t1' := mul_le_mul_of_nonneg_left t1 (show (0 : ℝ) ≤ 1 / ((s₀ : ℝ) * l) by positivity)
    have t3' := mul_le_mul_of_nonneg_left t3 (show (0 : ℝ) ≤ 1 / (l : ℝ) by positivity)
    linarith
  have hsum := sum_le_sum fun a (_ : a ∈ (univ : Finset (Fin 2))) => h a
  have e : ∑ a, ((1 + C * δ) * ((D a).EgS + α * (D a).EjW) + C * δ * (w * (D a).EgW + β₁ * (D a).Emk) +
        C / δ ^ 2 * (1 / (s₀ * l) * (D a).EnW + (D a).EnS + 1 / l * (D a).EnK)) =
      (1 + C * δ) * (∑ a, (D a).EgS + α * ∑ a, (D a).EjW) + C * δ * (w * ∑ a, (D a).EgW + β₁ * ∑ a, (D a).Emk) +
        C / δ ^ 2 * ∑ a, (1 / (s₀ * l) * (D a).EnW + (D a).EnS + 1 / l * (D a).EnK) := by
    simp only [Fin.sum_univ_two]; ring
  rw [e, s1, s2, s3, s4] at hsum
  have g1 : 0 ≤ freeStarE b l v Y ω g := by rw [← s1]; exact sum_nonneg fun a _ => (D a).EgS_nonneg
  have g2 : 0 ≤ jumpSum κ l v Y ω g N := by rw [← s2]; exact sum_nonneg fun a _ => (D a).EjW_nonneg
  have g3 : 0 ≤ weakSum κ l v Y ω g := by rw [← s3]; exact sum_nonneg fun a _ => (D a).EgW_nonneg
  have ha0 : 0 ≤ α := le_trans (by norm_num [alpha0] : 0 ≤ alpha0) ha
  unfold torQbarAt
  refine hsum.trans ?_
  have u1 := mul_le_mul_of_nonneg_left s5 (show 0 ≤ C / δ ^ 2 by positivity)
  have u2 : 0 ≤ C * δ * (freeStarE b l v Y ω g + α * jumpSum κ l v Y ω g N) := by positivity
  have u3 : 0 ≤ C * δ * (w * weakSum κ l v Y ω g) := by positivity
  have e2 : 2 * C / δ ^ 2 * noiseSum b κ l s₀ v Y ω N = C / δ ^ 2 * (2 * noiseSum b κ l s₀ v Y ω N) := by ring
  rw [e2]
  linarith

end SquareTJ.Large31

#print axioms SquareTJ.Large31.lines_bound_at
