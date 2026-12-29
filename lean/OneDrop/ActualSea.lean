-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.CollarSea
public import OneDrop.OpenPair

/-!
# Proposition 5.2, replacing the sea in a compatible trial

The scalar compression uses the representatives of the chosen cut. The
remainder and the patch weights come from one smooth draw, before choosing
the cut. Both opened densities have the spin lines of the original pair.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OneDrop.ActualSea

open HubbardCoexistence HubbardFerro OneDrop.Transfer OneDrop.OpenPair
open FixedU (V)
open HubbardRegion (Direction)
open WeakExchange (Pair Kernel Spinor)
open WeakExchange.TruncatedPair (pairOfDensity pairOfDensity_Γ)
open OneDrop.CollarSea (Scalar Decomposition weights)
open scoped Classical Matrix ComplexOrder

variable {d : Dim} {L : ℕ} [NeZero L]

/-- Read the infinite kernel at the difference of two representatives. -/
def compression (w : Scales d) (R : ℝ) (t : V d L) : Scalar d L :=
  Matrix.of fun x y => w.infiniteSea R (rep t x - rep t y)

/-- Restrict the polarized sea to its first spin coordinate. Injectivity
of the representatives makes the compressed spin projection the identity. -/
theorem compression_contraction (w : Scales d) (R : ℝ) (t : V d L) :
    (compression w R t).PosSemidef ∧ (1 - compression w R t).PosSemidef := by
  let S := Finset.univ.image (rep t)
  have hS (x : V d L) : rep t x ∈ S := Finset.mem_image_of_mem _ (Finset.mem_univ x)
  let j : V d L → ↥S := fun x => ⟨rep t x, hS x⟩
  have hj : Function.Injective j := fun _ _ h => rep_injective t (congrArg Subtype.val h)
  let ι : V d L → (Windows.polarized S).Index := fun x => (j x, 0)
  obtain ⟨g, hsub, _, _, hsea⟩ := Windows.exists_seaOn w R S
  have hΓ : g.Γ.submatrix ι ι = compression w R t := by
    ext x y
    have h := hsea (rep t x) (hS x) (rep t y) (hS y)
    rw [LatticePair.kernel, Lines.block, dite_eq_left (hsub (hS x)), dite_eq_left (hsub (hS y)),
      Windows.north_projection] at h
    have h00 := congrArg (fun M => M 0 0) h
    simp [rankOneProj] at h00
    exact h00
  have hp : (projMat S (Windows.polarized S).χ).submatrix ι ι = 1 := by
    ext x y
    simp [projMat, ι, hj.eq_iff, Windows.polarized, rankOneProj, Matrix.one_apply]
  rw [← hΓ]
  refine ⟨g.admissible.1.submatrix ι, ?_⟩
  rw [← hp]
  exact g.admissible.2.submatrix ι

/-- The collar spinor's Bloch vector, in the coordinates used by transfer. -/
def direction (χ : Spinor) : Direction := WithLp.toLp 2 (blochVec χ)

theorem spinor_direction {χ : Spinor} (hχ : ∑ i, ‖χ i‖ ^ 2 = 1) :
    ‖direction χ‖ = 1 ∧ directionP (direction χ) = rankOneProj χ := by
  have hu : HubbardTexture.sq2 χ = 1 := hχ
  constructor
  · have hs : ‖direction χ‖ ^ 2 = 1 := by
      rw [PiLp.norm_sq_eq_of_L2]
      simp only [direction, WithLp.ofLp_toLp, Real.norm_eq_abs, sq_abs,
        WeakExchange.blochVec_norm_sq, hu, one_pow]
    nlinarith [norm_nonneg (direction χ)]
  · rw [WeakExchange.rankOneProj_eq_blochProj hu]
    ext i j
    change (WeakExchange.blochProj (blochVec χ) *ᵥ
      (EuclideanSpace.single j (1 : ℂ)).ofLp) i = _
    simp [Matrix.mulVec, dotProduct, EuclideanSpace.single, PiLp.single_apply]

theorem rep_sub (t x y : V d L) :
    (fun a => ((rep t x - rep t y) a : ZMod L)) = x - y := by
  funext a
  simp [rep]

/-- Transfer uses Euclidean spinors. The two coordinates of each torus
weight are unchanged by this identification. -/
def spinors {m : ℕ} (v : Fin m → V d L → Spinor) : Fin m → V d L → HubbardRegion.Spinor :=
  fun k x => WithLp.toLp 2 (v k x)

/-- Use the decomposition cap for the actual compression. The old pair is
exactly the lift of Q. The entry formula for the new pair also covers the
zero mask and sites outside the spin projection. -/
theorem open_decomposition {Q : Pair d L} {γ₀ : Scalar d L} {F : Kernel d L}
    {m : ℕ} {v : Fin m → V d L → Spinor} (D : Decomposition Q γ₀ F v)
    (w : Scales d) {R : ℝ} (hR : 0 < R) (t : V d L) (ξ : V d L → ℝ)
    (hξ : ∀ x, ξ x ∈ Set.Icc (0 : ℝ) 1) (ha : Away t ξ R)
    (h₀ : ∀ x y, γ₀ x y = w.torusSea R L (rep t x - rep t y)) :
    ∃ g' : LatticePair (lines Q t ξ),
      cubeSupported d R ((L : ℝ) / R) (liftFamily t ξ (spinors v)) ∧
      seaReplacement w R L (liftPair Q t ξ hξ) g'
        (liftMatrix Q t ξ (F * Fᴴ)) (liftFamily t ξ (spinors v)) ∧
      ∀ (x y : V d L) (i j : Fin 2),
        g'.kernel (rep t x) (rep t y) i j =
          (ξ x : ℂ) * (F * Fᴴ + CollarSea.modulated v (compression w R t)) (x,i) (y,j) *
            (ξ y : ℂ) := by
  obtain ⟨hγ, hc⟩ := compression_contraction w R t
  obtain ⟨hpos, hcap⟩ := D.replacement (compression w R t) hγ hc
  let q := pairOfDensity Q.Ω Q.χ Q.unit hpos hcap
  have hq : q.Γ = F * Fᴴ + CollarSea.modulated v (compression w R t) :=
    pairOfDensity_Γ Q.Ω Q.χ Q.unit hpos hcap
  have ht : SeaSum t (spinors v) Q.Γ (F * Fᴴ) (w.torusSea R L) := by
    intro x y i j
    simp only [D.density, Matrix.add_apply, CollarSea.modulated_apply, h₀, spinors,
      WithLp.ofLp_toLp]
  have hi : SeaSum t (spinors v) q.Γ (F * Fᴴ) (w.infiniteSea R) := by
    intro x y i j
    simp only [hq, Matrix.add_apply, CollarSea.modulated_apply, compression, Matrix.of_apply,
      spinors, WithLp.ofLp_toLp]
  obtain ⟨hcube, hsea⟩ :=
    open_seas Q t ξ hξ (spinors v) w hR ha q q.cap (F * Fᴴ) D.positive ht hi
  refine ⟨liftPair q t ξ hξ, hcube, hsea, ?_⟩
  intro x y i j
  have he := kernel_rep q t ξ hξ x y i j
  rw [hq] at he
  exact he

variable {A : Pairs.Trial d L} {B : Pairs.GridPlan d} {a : ℝ}

theorem radius_pos (ha : A.compatible B a) : 0 < A.R := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := ha
  have hp : 0 < A.W.stop := Nat.mul_pos (by positivity) A.W.first
  exact lt_of_lt_of_le (Nat.cast_pos.mpr hp) h

/-- The set S in the proof of Proposition 5.2, in coordinates of the opened period. -/
def interior (A : Pairs.Trial d L) (I : WeakExchange.Region d L)
    (t : V d L) (ξ : V d L → ℝ) : Finset (SiteZ d) :=
  ((A.seaSet I).filter fun x => ξ x = 1).image (rep t)

/-- The chosen scales work for every collar of this trial. A single draw
supplies both the direction and the fixed decomposition for every cut.
The first lattice pair is the actual masked lift of Q. -/
theorem actual_sea {α' : ℝ} (ha : A.compatible B a) (hw : A.windows.valid d α') :
    ∃ w : Scales d, Windows.Chosen w ∧ w.n = A.W.n ∧ w.s A.R = A.W.s ∧
      w.μ A.R = A.μ ∧
      ∀ {f : FixedU.Vec d L} {E : Pairs.Experiment A f} {s : A.Leaf f}
        {ω : E.Outcome s} {Q : Pair d L}, E.isCollar s ω Q →
      ∃ C : WeakExchange.TruncatedPair.SmoothDraw A.par.w A.par.ς A.kc A.R
          (E.retained s ω) ω.Iᶜ,
        Q.Ω = C.newOmega ∧ Q.χ = C.newSpinor ∧
        Decomposition Q (CollarSea.periodic d L A.W A.μ) C.factorTilde (weights C) ∧
        ∀ (t : V d L) (ξ : V d L → ℝ) (hξ : ∀ x, ξ x ∈ Set.Icc (0 : ℝ) 1),
          Away t ξ A.R →
        ∃ g' : LatticePair (lines Q t ξ),
          cubeSupported d A.R ((L : ℝ) / A.R) (liftFamily t ξ (spinors (weights C))) ∧
          seaReplacement w A.R L (liftPair Q t ξ hξ) g'
            (liftMatrix Q t ξ (C.factorTilde * C.factorTildeᴴ))
            (liftFamily t ξ (spinors (weights C))) ∧
          g'.seaOn w A.R (interior A ω.I t ξ) (direction C.χ₀) := by
  have hR := radius_pos ha
  obtain ⟨w, hw', hn, hs, hμ, hper⟩ := CollarSea.trial_periodic hw hR
  refine ⟨w, hw', hn, hs, hμ, ?_⟩
  intro f E s ω Q hQ
  obtain ⟨C, hΩ, hχ, _, D⟩ := CollarSea.compatible_decomposition ha hQ
  refine ⟨C, hΩ, hχ, D, ?_⟩
  intro t ξ hξ haway
  obtain ⟨g', hcube, hsea, hk⟩ := open_decomposition D w hR t ξ hξ haway
    (fun x y => hper x y _ (rep_sub t x y))
  obtain ⟨hu, hp⟩ := spinor_direction C.hχ₀_unit
  have hline (z : SiteZ d) (hz : z ∈ interior A ω.I t ξ) :
      z ∈ (lines Q t ξ).Ω ∧ (lines Q t ξ).siteP z = directionP (direction C.χ₀) := by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hxS, hxξ⟩ := Finset.mem_filter.mp hx
    have hsite := CollarSea.siteP_away C hΩ hχ (Finset.mem_inter.mp hxS).2
    have hnz : ξ x ≠ 0 := by simp [hxξ]
    refine ⟨(mem_lines Q t ξ x).mpr ⟨hsite.1, hnz⟩, ?_⟩
    rw [siteP_rep, ite_eq_left hnz, hsite.2, hp]
  refine ⟨g', hcube, hsea, fun _ hz => (hline _ hz).1, hu, fun z hz => (hline z hz).2, ?_⟩
  intro z hz u hu'
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hu'
  obtain ⟨hxS, hxξ⟩ := Finset.mem_filter.mp hx
  obtain ⟨hyS, hyξ⟩ := Finset.mem_filter.mp hy
  ext i j
  rw [hk, CollarSea.replace_away C _ (Finset.mem_inter.mp hxS).2
    (Finset.mem_inter.mp hyS).2, hxξ, hyξ, Complex.ofReal_one, one_mul, mul_one, hp]
  rfl

#print axioms compression_contraction
#print axioms spinor_direction
#print axioms rep_sub
#print axioms open_decomposition
#print axioms radius_pos
#print axioms actual_sea

end OneDrop.ActualSea
