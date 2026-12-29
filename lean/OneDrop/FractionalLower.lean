-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Version 0.10. Passing from averaged localization to the perimeter bound using the two defect measures.
module

public import OneDrop.FractionalGlobal
public import OneDrop.FractionalMean
public import OneDrop.FractionalAction

@[expose] public section
noncomputable section
namespace OneDrop.Fractional

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff
open Metric RoundDrop RoundDrop.Blowup

variable {d : Dim}

variable {R D C A : ℝ} {N : ℕ → ℕ} {V : ℕ → Orbitals d} {b : ℕ → Space d}
  {p : LimitData d}

/-- A geometric input for the mean of the cutoffs. This statement
contains no states, defects or energies. The meanCut is integrated in
physical radii, without dividing by the length of the interval. Thus the
leading coefficient is δs times the spatial scale. The fixed correction
ψ accounts for the inward displacement of the cutoff at fixed width w.
Only uniform smallness of the remainder and its first derivatives in
physical coordinates is needed. -/
def ProfileExpansion (d : Dim) : Prop :=
  ∃ θ : RoundDrop.Cutoff, ∀ Q : Window d, 0 < Q.s → ∀ δ : ℝ, 0 < δ → δ ≤ 1/8 →
    ∃ (ν : Measure (Space d)) (f : Space d → ℝ),
      IsProbabilityMeasure ν ∧ (∀ᵐ y ∂ν, SmallShift Q δ y) ∧
      Plateau Q f ∧ Smooth f ∧
      ∀ w : ℝ, 1 ≤ w → ∃ ψ : Space d → ℝ, Smooth ψ ∧
        ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ z : Space d,
          ∃ g : Space d → ℝ, Smooth g ∧ (∀ x, |g x| ≤ ε ∧ ∀ a, |dAxis a g x| ≤ ε) ∧
            meanCut θ Q j z δ w ν = fun x =>
              δ*Q.s*stretch d j * f (scaledPoint j z x) + ψ (scaledPoint j z x) + g x


/-- Bounds needed for each fixed test and the varying remainder. -/
def total (v : Orbitals d) := ∫ x, |v.localExcess x| + ∑ a, |v.halfSlope a x|

def VolumeBounds (d : Dim) : Prop :=
  ∀ C : ℝ, 0 < C → ∃ A : ℝ, 0 < A ∧
    ∀ {R D : ℝ} {j : ℕ} {v : Orbitals d} {b : Space d}, Confined R D C j v b →
      bulkSize v ≤ A * j ∧ total v ≤ A * j

theorem remainder_bound {F : Orbitals d} (hf : F.IsState) {B : ℝ} (hu : total F ≤ B)
    {g : Space d → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hg : ∀ x, |g x| ≤ ε ∧ ∀ a, |dAxis a g x| ≤ ε) :
    |F.localEnergy g| ≤ ε * B := by
  have hi : Integrable (fun x => |F.localExcess x| + ∑ a, |F.halfSlope a x|) volume :=
    hf.trial.price_integral.1.abs.add (integrable_finsetSum _ fun a _ => (slope_int hf a).abs)
  unfold total at hu
  rw [← Real.norm_eq_abs]
  apply le_trans _ (mul_le_mul_of_nonneg_left hu hε.le)
  rw [← integral_const_mul]
  apply norm_integral_le_of_norm_le (hi.const_mul ε)
  filter_upwards with x
  rw [Real.norm_eq_abs,mul_add, Finset.mul_sum]
  refine (abs_add_le _ _).trans (add_le_add ?_ ((Finset.abs_sum_le_sum_abs _ _).trans ?_))
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hg x).1 (abs_nonneg _)
  · exact Finset.sum_le_sum fun a _ => by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right ((hg x).2 a) (abs_nonneg _)


private lemma combine {L S s δ w D A E H T : ℝ}
    (hs : 0 < s) (hd : 0 < δ) (hw : 0 < w) (hL : 0 < L) (hS : 0 < S)
    (he : E ≤ 1/w * (A * (L*S))) (hh : H/S/L < 1/w) :
    δ*s*L*T + H + E + (D/w)*(L*S) ≤
      δ*s*L*((T/S + ((1+A+D)/(δ*s))/w)*S) := by
  have hh' := (div_lt_iff₀ hS).mp ((div_lt_iff₀ hL).mp hh)
  calc
    _ ≤ δ*s*L*T + (1/w * L)*S + 1/w * (A * (L*S)) + D/w*(L*S) := by gcongr
    _ = _ := by field_simp; ring


/-- The correction term now tends to zero on the extracted subsequence
itself. Its fixed smooth test has a finite limiting action. -/
theorem comparison (hims : CutoffIdentity d) (hgeom : ProfileExpansion d)
    (ht : Tendsto N atTop atTop)
    (hv : ∀ i, Confined R D C (N i) (V i) (b i))
    (hA : ∀ i, total (V i) ≤ A * N i) (hc : Convergence p N V b) :
    ∃ θ, AverageComparison θ N V b := by
  obtain ⟨θ,hθ⟩ := hgeom
  obtain ⟨K,hK⟩ := cutoff_lip θ
  refine ⟨θ,?_⟩
  intro Q hs δ hd hδ
  obtain ⟨ν,f,hν,hy,hplateau,hsmooth,havg⟩ := hθ Q hs δ hd hδ
  let B := 8*d.toNat*(K:ℝ)^2
  refine ⟨f,(1+A+B)/(δ*Q.s),hplateau,hsmooth.1,hsmooth.2,?_⟩
  intro w hw
  have hw' : 0 < w := zero_lt_one.trans_le hw
  have he : 0 < 1/w := by positivity
  obtain ⟨ψ,hψ,hg⟩ := havg w hw
  have hh := (hc.2.2.2 ψ hψ.1 hψ.2).div_atTop ((stretch_large d).comp ht)
  filter_upwards [ht.eventually (hg _ he),hh.eventually_lt_const he] with i hi htst
  obtain ⟨g,hg',hsmall,heq⟩ := hi (b i)
  have hj := (hv i).pos
  have hf := (hv i).state
  obtain ⟨y,hys,hint,hprice⟩ := pick_shift hims hy hK hw' (N i) hf (b i)
  refine ⟨y,hys,hint,hprice.trans ?_⟩
  rw [heq, test_split hf (δ*Q.s*stretch d (N i))
    (hsmooth.pull hj (b i)) (hψ.pull hj (b i)) hg']
  have hu := (le_abs_self _).trans (remainder_bound hf (hA i) he hsmall)
  have hm : (V i).trace ≤ 2 * (N i:ℝ) := by
    have ha : (1:ℝ) ≤ N i := by exact_mod_cast hj
    linarith only [(hv i).upper,ha]
  have hprice' : (4*d.toNat*(K:ℝ)^2/w)*(V i).trace ≤ (B/w)*(N i:ℝ) :=
    (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 4*d.toNat*(K:ℝ)^2/w)).trans_eq
      (by unfold B; ring)
  apply le_trans (add_le_add le_rfl hprice')
  have hmass : (N i:ℝ) = stretch d (N i) * surfaceScale d (N i) := by
    rw [← stretch_power, ← pow_succ', Nat.sub_add_cancel (show 1 ≤ d.toNat by cases d <;> decide)]
    exact (scale_pow (Nat.cast_nonneg _) d).symm
  rw [hmass] at hu ⊢
  exact combine hs hd hw' (stretch_pos d hj) (scale_pos d hj) hu htst

/-- Localized lower estimate from the cell bound, the defect estimates
and the geometric inputs. The weights of the state are arbitrary. -/
theorem tight_lower (hσ : 0 ≤ sigma d) (hx : ExcessBound d) (hl : LocalRigidity d)
    (hcell : CubeBound d) (hL : FixedTest d) (hgeom : ProfileExpansion d)
    (hims : CutoffIdentity d) (hbudget : VolumeBounds d)
    (hβ : ∀ E, Profile d E → ∃ β, PerimeterMeasure E β)
    (hp : ∀ p : LimitData d, Profile d p.E → PerimeterMeasure p.E p.β → CubePoincare p)
    (htan : ∀ p : LimitData d, Profile d p.E → PerimeterMeasure p.E p.β →
      ∀ᵐ x ∂p.β, Tangent p x) : TightLower d := by
  intro R D C _ hD hC N V b ht hv
  obtain ⟨A,_,hA⟩ := hbudget C hC
  obtain ⟨k,p,hk,hE,hper,hc⟩ := extract hx hl hL hβ hD hC ht hv
    (fun i => (hA (hv i)).1)
  have htk := ht.comp hk.tendsto_atTop
  obtain ⟨θ,ha⟩ := comparison hims hgeom htk (fun i => hv (k i))
    (fun i => (hA (hv (k i))).2) hc
  obtain ⟨M,_,hM⟩ := defect_control hx hC
  have hr (i : ℕ) : Controlled (V i) D :=
    ⟨(hv i).state,(hv i).bounds.rho,(hv i).bounds.kinetic⟩
  have hcube := cubes_of_comparison hσ hcell htk (fun i => (hv (k i)).pos) hc
    (zero_lt_one.trans_le hD) (fun i => hr (k i))
    (fun i => (hv (k i)).state.defects_integrable) (fun i => hM (hv (k i))) ha
  have : IsFiniteMeasure p.β := hper.1
  have : IsFiniteMeasure p.μ₁ := hc.2.1.1
  have : IsFiniteMeasure p.μ₂ := hc.2.2.1.1
  have hdom := dominates_of_cubes hσ hcube (hp p hE hper) (htan p hE hper)
  exact ⟨k,p.E,hk,hE,hc.1,global_bound (fun i => hv (k i)) hc hper hdom⟩

end OneDrop.Fractional
#print axioms OneDrop.Fractional.tight_lower
