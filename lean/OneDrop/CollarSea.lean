-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.Pairs
public import WeakExchange.TruncatedPairCollar

/-!
# Proposition 5.2, the finite torus before cutting

Keep the factor and the patch weights of the smooth draw. To get the full
allowance for the sea, apply the collar cap once with every Fourier mode
occupied. Congruence then gives the cap for any complex scalar contraction.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OneDrop.CollarSea

open HubbardCoexistence HubbardFerro WeakExchange WeakExchange.TruncatedPair
open scoped Classical Matrix ComplexOrder

abbrev Scalar (d : Dim) (L : ℕ) := Matrix (Sites d L) (Sites d L) ℂ

variable {d : Dim} {L : ℕ} [NeZero L] {m : ℕ}

/-- Multiplication by a spinor field, from scalar sites to spin sites. -/
def multiplier (v : Sites d L → Spinor) : Matrix (Orb d L) (Sites d L) ℂ :=
  Matrix.of fun p y => if p.1 = y then v p.1 p.2 else 0

/-- Torus analogue of `Transfer.modulated`, with an arbitrary two-site kernel. -/
def modulated (v : Fin m → Sites d L → Spinor) (γ : Scalar d L) : Kernel d L :=
  ∑ k, multiplier (v k) * γ * (multiplier (v k))ᴴ

theorem modulated_apply (v : Fin m → Sites d L → Spinor) (γ : Scalar d L)
    (x y : Sites d L) (i j : Fin 2) :
    modulated v γ (x,i) (y,j) =
      ∑ k, γ x y * v k x i * star (v k y j) := by
  rw [modulated, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.mul_apply, Finset.sum_eq_single y]
  · simp [Matrix.conjTranspose_apply, Matrix.mul_apply, multiplier, mul_comm]
  · intro z _ hz
    simp [Matrix.conjTranspose_apply, multiplier, Ne.symm hz]
  · exact fun hy => (hy (Finset.mem_univ _)).elim

theorem modulated_positive (v : Fin m → Sites d L → Spinor)
    {γ : Scalar d L} (hγ : γ.PosSemidef) : (modulated v γ).PosSemidef := by
  exact Matrix.posSemidef_sum Finset.univ fun k _ =>
    hγ.mul_mul_conjTranspose_same (multiplier (v k))

/-- Only the scalar inequalities are needed once the cap at the identity
has been checked for the fixed remainder and weights. -/
theorem replace_of_identity_cap (v : Fin m → Sites d L → Spinor) {P H : Kernel d L}
    (hH : H.PosSemidef) (hcap : (P - (H + modulated v 1)).PosSemidef)
    (γ : Scalar d L) (hγ : γ.PosSemidef) (hc : (1 - γ).PosSemidef) :
    (H + modulated v γ).PosSemidef ∧ (P - (H + modulated v γ)).PosSemidef := by
  refine ⟨hH.add (modulated_positive v hγ), ?_⟩
  have hdiff : modulated v (1 - γ) = modulated v 1 - modulated v γ := by
    simp only [modulated, Matrix.mul_sub, Matrix.sub_mul, Finset.sum_sub_distrib]
  have h := hcap.add (modulated_positive v hc)
  rw [hdiff, show P - (H + modulated v 1) + (modulated v 1 - modulated v γ) =
    P - (H + modulated v γ) by abel] at h
  exact h

/-- The scalar Fourier matrix in the given torus window. -/
def periodic (d : Dim) (L : ℕ) [NeZero L] (W : Window) (μ : ℝ) : Scalar d L :=
  torusSeaC d L (fermiModes d L W μ)

theorem periodic_apply (W : Window) (μ : ℝ) (x y : Sites d L) :
    periodic d L W μ x y = (torusSeaR d L (fermiModes d L W μ) x y : ℂ) :=
  torusSeaC_eq_ofReal d L (fermiModes_neg d L W μ) x y

private theorem positive_of_real_projection {G : Matrix (Sites d L) (Sites d L) ℝ}
    {γ : Scalar d L} (hG : IsRealProjKernel G) (he : ∀ x y, γ x y = (G x y : ℂ)) :
    γ.PosSemidef := by
  have h : γ * γᴴ = γ := by
    ext x y
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, he, Complex.star_def,
      Complex.conj_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_sum, hG.sum_mul]
  rw [← h]
  exact Matrix.posSemidef_self_mul_conjTranspose γ

theorem periodic_contraction (d : Dim) (L : ℕ) [NeZero L] (W : Window) (μ : ℝ) :
    (periodic d L W μ).PosSemidef ∧ (1 - periodic d L W μ).PosSemidef := by
  have hG := fermiModes_isRealProjKernel d L W μ
  refine ⟨positive_of_real_projection hG (periodic_apply W μ),
    positive_of_real_projection hG.one_sub ?_⟩
  intro x y
  by_cases hxy : x = y <;> simp [periodic_apply, hxy]

/-- With all modes occupied the complementary real projection has zero
diagonal. Each diagonal entry is the squared norm of its row. -/
theorem exists_periodic_one (d : Dim) (L : ℕ) [NeZero L] (W : Window) :
    ∃ μ : ℝ, periodic d L W μ = 1 := by
  let e := fun k : Sites d L => multiW d W.n W.s (Pair.frequency d L k)
  obtain ⟨k, -, hk⟩ := Finset.exists_max_image Finset.univ e Finset.univ_nonempty
  let μ := e k + 1
  have hall : fermiModes d L W μ = Finset.univ := by
    refine Finset.eq_univ_of_forall fun z => Finset.mem_filter.mpr ⟨Finset.mem_univ z, ?_⟩
    exact lt_of_le_of_lt (hk z (Finset.mem_univ z)) (lt_add_one _)
  let G := torusSeaR d L (fermiModes d L W μ)
  have hc : IsRealProjKernel (1 - G) := (fermiModes_isRealProjKernel d L W μ).one_sub
  have hN : (torusSites d L : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (pow_ne_zero _ (NeZero.ne L))
  have hdiag (x : Sites d L) : (1 - G) x x = 0 := by
    have hcard : Fintype.card (Sites d L) = torusSites d L := Phys.card_site _ _
    unfold G
    rw [Matrix.sub_apply, Matrix.one_apply_eq, torusSeaR_diag,
      hall, Finset.card_univ, hcard, div_self hN, sub_self]
  have hG : G = 1 := by
    symm
    apply sub_eq_zero.mp
    ext x y
    have hs : ((1 - G) x y) ^ 2 ≤ (1 - G) x x := by
      rw [hc.diag_eq_sum_sq x]
      exact Finset.single_le_sum (f := fun z => ((1 - G) x z) ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ y)
    rw [hdiag] at hs
    exact sq_eq_zero_iff.mp (le_antisymm hs (sq_nonneg _))
  refine ⟨μ, ?_⟩
  ext x y
  rw [periodic_apply]
  change (G x y : ℂ) = _
  by_cases hxy : x = y <;> simp [hG, Matrix.one_apply, hxy]

section Smooth

variable {w ς R : ℝ} {kc : ℕ} {p : Pair d L} {I : Region d L}
  (C : SmoothDraw w ς kc R p I)

/-- A single enumeration of the patches for every choice of sea. -/
def weights : Fin (Fintype.card ↥C.K_patch) → Sites d L → Spinor :=
  fun k => seaModVec C.ψ C.θ C.χ_patch ((Fintype.equivFin ↥C.K_patch).symm k).val

theorem modulated_weights (γ : Scalar d L) (x y : Sites d L) (i j : Fin 2) :
    modulated (weights C) γ (x,i) (y,j) =
      ∑ k ∈ C.K_patch, γ x y * seaModVec C.ψ C.θ C.χ_patch k x i *
        star (seaModVec C.ψ C.θ C.χ_patch k y j) := by
  rw [modulated_apply, ← Finset.sum_attach C.K_patch]
  exact Equiv.sum_comp (Fintype.equivFin ↥C.K_patch).symm (fun k : C.K_patch =>
    γ x y * seaModVec C.ψ C.θ C.χ_patch k.val x i *
      star (seaModVec C.ψ C.θ C.χ_patch k.val y j))

/-- Exact identification with the original smooth draw, including its
retained factor. This identity needs no divisibility hypothesis. -/
theorem newDensity_eq (W : Window) (μ : ℝ) :
    C.newDensity W μ = C.factorTilde * C.factorTildeᴴ +
      modulated (weights C) (periodic d L W μ) := by
  unfold CollarDatum.newDensity
  congr 1
  ext ⟨x,i⟩ ⟨y,j⟩
  rw [modulated_weights, periodic_apply]
  simp only [CollarDatum.seaDensity, patchedSeaKernel, Matrix.of_apply]
  exact Finset.sum_congr rfl fun k _ => by rw [mul_comm (seaModVec _ _ _ k x i)]

/-- The sharp joint cap for the retained columns and all patch columns.
The auxiliary threshold is used only to prove the cap. -/
theorem identity_cap (hL : 2 ^ kc ∣ L) (W : Window) :
    (spinProjection (d := d) C.newOmega C.newSpinor -
      (C.factorTilde * C.factorTildeᴴ + modulated (weights C) 1)).PosSemidef := by
  obtain ⟨μ, hμ⟩ := exists_periodic_one d L W
  have h := C.newDensity_cap isRadialCutoff_smooth
    (whitneyKernel_isSubMarkovKernel hL ς Iᶜ) W μ
  rwa [newDensity_eq, hμ] at h

theorem smooth_replace (hL : 2 ^ kc ∣ L) (W : Window)
    (γ : Scalar d L) (hγ : γ.PosSemidef) (hc : (1 - γ).PosSemidef) :
    (C.factorTilde * C.factorTildeᴴ + modulated (weights C) γ).PosSemidef ∧
    (spinProjection (d := d) C.newOmega C.newSpinor -
      (C.factorTilde * C.factorTildeᴴ + modulated (weights C) γ)).PosSemidef :=
  replace_of_identity_cap (weights C) (Matrix.posSemidef_self_mul_conjTranspose _)
    (identity_cap C hL W) γ hγ hc

/-- Both the support and the spin direction are the ones of the new pair. -/
theorem weights_carried (k : Fin (Fintype.card ↥C.K_patch)) (x : Sites d L) :
    (if x ∈ C.newOmega then rankOneProj (C.newSpinor x) else 0) *ᵥ weights C k x =
      weights C k x := by
  let t := (Fintype.equivFin ↥C.K_patch).symm k
  unfold weights seaModVec
  by_cases h : C.ψ x * C.θ t.val x = 0
  · dsimp only [t] at h
    simp [h]
  have hx := C.hψ_supp x (left_ne_zero_of_mul h)
  have hΩ : x ∈ C.newOmega := Finset.mem_union_right _ hx
  have hI := Finset.mem_compl.mp (C.hΩ_E_sub hx)
  rw [ite_eq_left hΩ, CollarDatum.newSpinor, ite_eq_right hI, Matrix.mulVec_smul,
    ← C.hχ_patch_align t.val t.property x h, WeakExchange.rankOneProj_mulVec,
    (sq2_eq_one_iff_ip _).mp (C.hχ_patch_unit t.val t.property x h), one_smul]

/-- The uncut site projection on the deep sea uses the very same spinor
as the two-site identity below. -/
theorem siteP_away {Q : Pair d L} (hΩ : Q.Ω = C.newOmega) (hχ : Q.χ = C.newSpinor)
    {x : Sites d L} (hx : x ∈ away d (5 * w * R) I) :
    x ∈ Q.Ω ∧ Q.siteP x = rankOneProj C.χ₀ := by
  have hxΩ : x ∈ Q.Ω := by
    rw [hΩ]
    exact Finset.mem_union_right _ (C.hsea_Ω x hx)
  have hxI := Finset.mem_compl.mp (C.hΩ_E_sub (C.hsea_Ω x hx))
  refine ⟨hxΩ, ?_⟩
  rw [Pair.siteP, ite_eq_left hxΩ, hχ, CollarDatum.newSpinor, ite_eq_right hxI,
    C.hsea_proj x hx]

/-- On the deep sea the same weights transmit the whole replacement kernel. -/
theorem replace_away (γ : Scalar d L) {x y : Sites d L}
    (hx : x ∈ away d (5 * w * R) I) (hy : y ∈ away d (5 * w * R) I)
    (i j : Fin 2) :
    (C.factorTilde * C.factorTildeᴴ + modulated (weights C) γ) (x,i) (y,j) =
      γ x y * rankOneProj C.χ₀ i j := by
  have hf (k : Orb d L) : C.factorTilde (x,i) k = 0 := by
    unfold CollarDatum.factorTilde
    rw [retainedFactor_apply_of_mem_exterior _ I _ C.χ_S C.φ p
      (C.hΩ_E_sub (C.hsea_Ω x hx)) i k, C.hsea_φ x hx, mul_zero, Complex.ofReal_zero, zero_mul]
  have hzero : (C.factorTilde * C.factorTildeᴴ) (x,i) (y,j) = 0 := by
    rw [Matrix.mul_apply]
    exact Finset.sum_eq_zero fun k _ => by rw [hf, zero_mul]
  rw [Matrix.add_apply, hzero, zero_add, modulated_weights,
    Finset.sum_eq_single_of_mem C.k₀ C.hk₀_mem]
  · simp [seaModVec, C.hsea_ψ x hx, C.hsea_ψ y hy, C.hsea_θ₀ x hx, C.hsea_θ₀ y hy,
      C.hsea_χ₀ x hx, C.hsea_χ₀ y hy, rankOneProj, mul_assoc]
  · intro k hk hne
    have hpart := C.hθ_part x (by rw [C.hsea_ψ x hx]; exact one_ne_zero)
    have hs := Finset.add_sum_erase C.K_patch (fun t => C.θ t x ^ 2) C.hk₀_mem
    rw [hpart, C.hsea_θ₀ x hx, one_pow, add_eq_left] at hs
    have hle := Finset.single_le_sum (f := fun t => C.θ t x ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_erase.mpr ⟨hne, hk⟩ : k ∈ C.K_patch.erase C.k₀)
    rw [hs] at hle
    have hz := sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _))
    simp [seaModVec, hz]

end Smooth

/-- A finite decomposition with a fixed factor, fixed weights and a common
site projection, uniform in the replacement matrix. -/
structure Decomposition (Q : Pair d L) (γ₀ : Scalar d L) (F : Kernel d L)
    (v : Fin m → Sites d L → Spinor) : Prop where
  density : Q.Γ = F * Fᴴ + modulated v γ₀
  positive : (F * Fᴴ).PosSemidef
  factor_line : ∀ (x : Sites d L) (k : Orb d L),
    Q.siteP x *ᵥ (fun i => F (x,i) k) = fun i => F (x,i) k
  weight_line : ∀ k x, Q.siteP x *ᵥ v k x = v k x
  full_cap : (spinProjection (d := d) Q.Ω Q.χ - (F * Fᴴ + modulated v 1)).PosSemidef
  replacement : ∀ γ : Scalar d L, γ.PosSemidef → (1 - γ).PosSemidef →
    (F * Fᴴ + modulated v γ).PosSemidef ∧
    (spinProjection (d := d) Q.Ω Q.χ - (F * Fᴴ + modulated v γ)).PosSemidef

variable {A : Pairs.Trial d L} {f : FixedU.Vec d L} {E : Pairs.Experiment A f}
  {s : A.Leaf f} {ω : E.Outcome s} {Q : Pair d L}

/-- The draw witnessing `isCollar` supplies the decomposition, on exactly
the same projection as Q. In particular the witness does not depend on γ. -/
theorem isCollar_decomposition (hL : 2 ^ A.kc ∣ L) (h : E.isCollar s ω Q) :
    ∃ C : SmoothDraw A.par.w A.par.ς A.kc A.R (E.retained s ω) ω.Iᶜ,
      Q.Ω = C.newOmega ∧ Q.χ = C.newSpinor ∧
      Pair.preserves A.R (E.retained s ω) Q ω.Iᶜ ∧
      Decomposition Q (periodic d L A.W A.μ) C.factorTilde (weights C) := by
  obtain ⟨C, hΩ, hχ, hΓ, hp⟩ := h
  have hc := identity_cap C hL A.W
  rw [← hΩ, ← hχ] at hc
  have hF := Matrix.posSemidef_self_mul_conjTranspose C.factorTilde
  refine ⟨C, hΩ, hχ, hp, hΓ.trans (newDensity_eq C A.W A.μ), hF, ?_, ?_, hc,
    replace_of_identity_cap (weights C) hF hc⟩
  · have hcap : (spinProjection (d := d) Q.Ω Q.χ -
        C.factorTilde * C.factorTildeᴴ).PosSemidef := by
      have hsum := hc.add (modulated_positive (weights C)
        (show (1 : Scalar d L).PosSemidef from Matrix.PosSemidef.one))
      rwa [← sub_sub, sub_add_cancel] at hsum
    let r : Pair d L := ⟨Q.Ω, Q.χ, Q.unit, C.factorTilde, hcap⟩
    exact fun x k => siteP_mulVec_row r x k
  · intro k x
    rw [Pair.siteP, hΩ, hχ]
    exact weights_carried C k x

/-- Divisibility needed by the Whitney averaging operator follows from the
compatible grid of Proposition 3.4 and the layout's fit in the torus. -/
theorem compatible_dvd {B : Pairs.GridPlan d} {a : ℝ} (h : A.compatible B a) :
    2 ^ A.kc ∣ L := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hq, _⟩ := h
  exact (pow_dvd_pow 2 (Nat.le_succ A.kc)).trans
    (hq.trans ((dvd_mul_left A.G.q (A.G.mult A.G.k)).trans A.G.fits))

/-- On an actual compatible trial, no additional hypotheses about the draw
or its smoothing parameters are required. -/
theorem compatible_decomposition {B : Pairs.GridPlan d} {a : ℝ}
    (ha : A.compatible B a) (h : E.isCollar s ω Q) :
    ∃ C : SmoothDraw A.par.w A.par.ς A.kc A.R (E.retained s ω) ω.Iᶜ,
      Q.Ω = C.newOmega ∧ Q.χ = C.newSpinor ∧
      Pair.preserves A.R (E.retained s ω) Q ω.Iᶜ ∧
      Decomposition Q (periodic d L A.W A.μ) C.factorTilde (weights C) :=
  isCollar_decomposition (compatible_dvd ha) h

/-! ### Identification with the two-site formula in Lemma 5.1 -/

/-- The periodic Fourier matrix agrees with the transfer kernel for any
integer representative of the torus displacement. -/
theorem periodic_eq_torusSea (W : Window) (μ R : ℝ) (b : Transfer.Scales d)
    (hn : b.n = W.n) (hs : b.s R = W.s) (hμ : b.μ R = μ)
    (x y : Sites d L) (z : Transfer.SiteZ d)
    (hz : (fun a => (z a : ZMod L)) = x - y) :
    periodic d L W μ x y = b.torusSea R L z := by
  rw [periodic, torusSeaC_eq_char, Transfer.Scales.torusSea, hn, hs, hμ]
  unfold fermiModes
  rw [Finset.sum_filter]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  change (if multiW d W.n W.s (Pair.frequency d L k) < μ then torusChar d L k (x-y)
    else 0) = (UnitAddTorus.mFourier z (Pair.frequency d L k) : ℂ) *
      (fermiInd d W.n W.s μ (Pair.frequency d L k) : ℂ)
  rw [mFourier_frequency_eq_torusChar, hz]
  by_cases hk : multiW d W.n W.s (Pair.frequency d L k) < μ <;> simp [fermiInd, hk]

/-- Entrywise interface to `Transfer.modulated`. Only two endpoint values
of each weight and one scalar entry are used, for either sea. -/
theorem modulated_eq_transfer (v : Fin m → Sites d L → Spinor) (γ : Scalar d L)
    (a b : Sites d L) (u : Fin m → Transfer.SiteZ d → HubbardRegion.Spinor)
    (K : Transfer.SiteZ d → ℂ) (x y : Transfer.SiteZ d)
    (hx : ∀ k i, u k x i = v k a i) (hy : ∀ k i, u k y i = v k b i)
    (hγ : γ a b = K (x - y)) (i j : Fin 2) :
    modulated v γ (a,i) (b,j) = Transfer.modulated d u K x y i j := by
  simp only [modulated_apply, Transfer.modulated, Matrix.of_apply, hx, hy, hγ]

/-- The two entries of the sea replacement use a single family u and a
single remainder. The hypotheses here concern just these two endpoints,
so this makes no periodicity assumption on the infinite sea. -/
theorem Decomposition.transfer_entries {γ₀ : Scalar d L} {F : Kernel d L}
    {v : Fin m → Sites d L → Spinor} (D : Decomposition Q γ₀ F v)
    (b : Transfer.Scales d) (R : ℝ) (γ : Scalar d L) (a c : Sites d L)
    (u : Fin m → Transfer.SiteZ d → HubbardRegion.Spinor) (x y : Transfer.SiteZ d)
    (hx : ∀ k i, u k x i = v k a i) (hy : ∀ k i, u k y i = v k c i)
    (h₀ : γ₀ a c = b.torusSea R L (x - y)) (hγ : γ a c = b.infiniteSea R (x - y))
    (i j : Fin 2) :
    Q.Γ (a,i) (c,j) = (F * Fᴴ) (a,i) (c,j) +
      Transfer.modulated d u (b.torusSea R L) x y i j ∧
    (F * Fᴴ + modulated v γ) (a,i) (c,j) = (F * Fᴴ) (a,i) (c,j) +
      Transfer.modulated d u (b.infiniteSea R) x y i j := by
  constructor
  · rw [D.density, Matrix.add_apply,
      modulated_eq_transfer v γ₀ a c u (b.torusSea R L) x y hx hy h₀]
  · rw [Matrix.add_apply,
      modulated_eq_transfer v γ a c u (b.infiniteSea R) x y hx hy hγ]

/-- The selected transfer scales in the trial have the required block count,
step and threshold, and hence exactly the scalar entries used above. -/
theorem trial_periodic {α' : ℝ} (hw : A.windows.valid d α') (hR : 0 < A.R) :
    ∃ b : Transfer.Scales d, Windows.Chosen b ∧ b.n = A.W.n ∧ b.s A.R = A.W.s ∧
      b.μ A.R = A.μ ∧ ∀ (x y : Sites d L) (z : Transfer.SiteZ d),
        (fun a => (z a : ZMod L)) = x - y → periodic d L A.W A.μ x y = b.torusSea A.R L z := by
  obtain ⟨_, _, n, _, hall, _, _, _, b, hb, hbn, hbs⟩ := hw
  have hn : b.n = A.W.n := hbn.trans (hall A.R).2.1.symm
  have hs : b.s A.R = A.W.s := congrFun hbs A.R
  have hμ : b.μ A.R = A.μ := by
    rw [Windows.threshold_eq b hR, hn, hs]
    rfl
  exact ⟨b, hb, hn, hs, hμ, periodic_eq_torusSea A.W A.μ A.R b hn hs hμ⟩

#print axioms newDensity_eq
#print axioms periodic_contraction
#print axioms smooth_replace
#print axioms siteP_away
#print axioms replace_away
#print axioms isCollar_decomposition
#print axioms compatible_decomposition
#print axioms modulated_eq_transfer
#print axioms Decomposition.transfer_entries
#print axioms trial_periodic

end OneDrop.CollarSea
