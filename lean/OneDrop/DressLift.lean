-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.Shell
public import HubbardRegion.Trial.Hop
public import HubbardDoping.Main.Bridge
public import HubbardCoexistence.Phys.LocalGauge
public import HubbardSurface.Sec5Localize
import HubbardCoexistence.Phys.PinnedLocal.Expect
import HubbardCoexistence.Phys.Exclusion.Sos
import all OneDrop.StateSplit

@[expose] public section
noncomputable section

namespace OneDrop.Shell

open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro
open HubbardRegion (Spinor)
open HubbardRegion.Trial HubbardDoping HubbardDoping.Body
open HubbardSurface.Sec5 (tjToFock tjToFock_mem_projected tjToFock_apply_emb)
open scoped InnerProductSpace

variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} {g : TJConf V → ℝ} {U : Finset V → V → Spinor}
  {f : Finset V → ℂ}

/-- The physical vector for a single hole amplitude, with its mixture weight
already included in the amplitude. -/
def dressLift (g : TJConf V → ℝ) (f : Finset V → ℂ) (U : Finset V → V → Spinor) :
    Fock (V × Fin 2) :=
  tjToFock g (confOf (trialSpin f U))

theorem dressLift_mem (g : TJConf V → ℝ) (f : Finset V → ℂ) (U : Finset V → V → Spinor) :
    dressLift g f U ∈ projectedSpace V :=
  tjToFock_mem_projected _ _

theorem gauged_dressLift (hg : IsVacancyGauge G g) (f : Finset V → ℂ)
    (U : Finset V → V → Spinor) :
    LocalGauge.gauged g (dressLift g f U) = confOf (trialSpin f U) := by
  funext η
  rw [LocalGauge.gauged, dressLift, tjToFock_apply_emb, ← mul_assoc,
    ← Complex.ofReal_mul, hg.sq_one, Complex.ofReal_one, one_mul]

theorem dressLift_sector (g : TJConf V → ℝ) (U : Finset V → V → Spinor)
    {j : ℕ} (hf : ∀ X, X.card ≠ j → f X = 0) :
    dressLift g f U ∈ electronSector (V × Fin 2) (Fintype.card V - j) := by
  intro S hS
  by_cases hd : NoDouble S
  · obtain ⟨η, rfl⟩ := exists_emb_of_noDouble hd
    have hj : (holes η).card ≠ j := by
      have := card_emb η
      omega
    rw [dressLift, tjToFock_apply_emb, confOf, trialSpin, hf _ hj, zero_mul, mul_zero]
  exact dressLift_mem g f U S hd

theorem dressLift_norm_sq (hg : IsVacancyGauge G g) (hu : ∀ X z, ‖U X z‖ = 1)
    (f : Finset V → ℂ) :
    ‖dressLift g f U‖ ^ 2 = ∑ X, ‖f X‖ ^ 2 := by
  rw [← LocalGauge.nsq_gauged hg.sq_one (dressLift_mem g f U), gauged_dressLift hg,
    ← sum_sqn_holeVec, holeVec_confOf _ (trial_dummy f U)]
  exact Finset.sum_congr rfl fun X _ => dressed_norm hu f X

private lemma pureOp_commute_number {v : Fock (V × Fin 2)} {m : ℕ}
    (hv : v ∈ electronSector (V × Fin 2) m) :
    Commute (pureOp v) (∑ x : V, siteNumber x) := by
  have he : (∑ x : V, siteNumber x) v = (m : ℂ) • v := by
    ext S
    rw [total_number_apply, PiLp.smul_apply, smul_eq_mul]
    by_cases h : S.card = m
    · rw [h]
    rw [hv S h, mul_zero, mul_zero]
  change pureOp v * (∑ x : V, siteNumber x) = (∑ x : V, siteNumber x) * pureOp v
  ext1 w
  change ⟪v, (∑ x : V, siteNumber x) w⟫_ℂ • v = (∑ x : V, siteNumber x) (⟪v, w⟫_ℂ • v)
  rw [← total_number_symmetric V v w, map_smul, he, inner_smul_left,
    smul_smul, map_natCast, mul_comm]

/-- A vacancy tests the scalar hole amplitude even when the spin field
depends on the entire set of holes. -/
theorem dressLift_empty (hg : IsVacancyGauge G g) (hu : ∀ X z, ‖U X z‖ = 1)
    (f : Finset V → ℂ) (x : V) :
    expect (emptyOp x) (dressLift g f U) = ∑ Y, ‖amp (stdSign V).sgn f Y x‖ ^ 2 := by
  have he : expect (emptyOp x) (dressLift g f U) =
      vacProb x (LocalGauge.gauged g (dressLift g f U)) :=
    Pinned.expect_vacancy hg.sq_one (dressLift_mem g f U) x
  rw [he, gauged_dressLift hg]
  have hv := sum_sets (confOf (trialSpin f U)) (fun X => x ∈ X)
  rw [holeVec_confOf _ (trial_dummy f U)] at hv
  simp only [Exclusion.mem_holes, dressed_norm hu] at hv
  rw [vacProb, ← hv, ← sum_insert_flip x (fun X => ‖f X‖ ^ 2)]
  refine Finset.sum_congr rfl fun Y _ => ?_
  by_cases hx : x ∈ Y
  · simp [amp, hx]
  rw [amp, ite_eq_right hx, ite_eq_right hx, smul_eq_mul,
    norm_sign_mul (signProd_sq (stdSign V) Y x)]

/-! ### A single physical bond -/

variable {v : Fock (V × Fin 2)} {x y : V}

/-- The output configuration of an electron hop to x has its vacancy at y.
This reverses the site order in the vacancy matrix element. -/
private lemma expect_hop_eq_edgeHop (hg : IsVacancyGauge G g) (hv : v ∈ projectedSpace V)
    (hxy : G.Adj x y) :
    expect (∑ σ : Fin 2, create (x, σ) * annihilate (y, σ)) v =
      Exclusion.edgeHop (stdSign V) (LocalGauge.gauged g v) y x := by
  rw [Pinned.expect_emb _ hv, Exclusion.edgeHop]
  refine Finset.sum_congr rfl fun η _ => ?_
  rw [end_sum_apply, hop_projected hg hv hxy, swapAt_comm x y]
  split
  · simp only [LocalGauge.gauged, Complex.inner, RCLike.inner_apply, map_mul,
      Complex.conj_ofReal, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
    ring
  simp

/-- Both orientations are needed, including two diagonal units for a pair
of vacancies. The one-vacancy edge weights cancel between the orientations. -/
theorem expect_kineticBond_eq_ordCost (hg : IsVacancyGauge G g) (hv : v ∈ projectedSpace V)
    (hxy : G.Adj x y) :
    expect (kineticBond x y) v =
      ordCost (stdSign V) x y (LocalGauge.gauged g v) +
      ordCost (stdSign V) y x (LocalGauge.gauged g v) := by
  have hproj (T : ElectronOp V) :
      expect (projectionOp V * T * projectionOp V) v = expect T v := by
    rw [Pinned.expect_emb _ hv, Pinned.expect_emb T hv]
    exact Finset.sum_congr rfl fun η _ => by rw [projected_apply T hv]
  have hem (z : V) : expect (emptyOp z) v = Exclusion.siteWt (LocalGauge.gauged g v) z :=
    Pinned.expect_vacancy hg.sq_one hv z
  unfold kineticBond
  dsimp only
  rw [Pinned.expect_sub, Pinned.expect_add, hem, hem, hproj, Finset.sum_add_distrib,
    Pinned.expect_add, expect_hop_eq_edgeHop hg hv hxy, expect_hop_eq_edgeHop hg hv hxy.symm,
    Exclusion.ordCost_expand, Exclusion.ordCost_expand]
  ring

theorem dressLift_kineticBond (hg : IsVacancyGauge G g) (f : Finset V → ℂ)
    (U : Finset V → V → Spinor) (hxy : G.Adj x y) :
    expect (kineticBond x y) (dressLift g f U) =
      ∑ Y, hop (stdSign V).sgn f U Y x y := by
  rw [expect_kineticBond_eq_ordCost hg (dressLift_mem g f U) hxy, gauged_dressLift hg]
  have hb := HubbardDoping.bond_eq (stdSign V) (confOf (trialSpin f U)) (G.ne_of_adj hxy)
  rw [holeVec_confOf _ (trial_dummy f U)] at hb
  exact hb.symm

/-! ### Finite mixtures across charge sectors -/

variable {I : Type*} [Fintype I]

private lemma stateExpect_sum_pureOp (T : ElectronOp V) (ξ : I → Fock (V × Fin 2)) :
    stateExpect T (∑ i, pureOp (ξ i)) = ∑ i, expect T (ξ i) := by
  simp only [stateExpect, Finset.mul_sum, map_sum, Complex.re_sum, LocalGauge.trace_pureOp,
    expect]

/-- The amplitudes need only be normalized in total. Each summand conserves
electron number in its own sector, even when the sectors differ. -/
theorem dressLift_state (F : I → Finset V → ℂ) (hm : ∑ i, ∑ X, ‖F i X‖ ^ 2 = 1)
    (hcard : ∀ i, ∃ j : ℕ, ∀ X, X.card ≠ j → F i X = 0)
    (hu : ∀ X z, ‖U X z‖ = 1) (hg : IsVacancyGauge G g) :
    let Φ := ∑ i, pureOp (dressLift g (F i) U)
    IsState Φ ∧ LinearMap.range Φ ≤ projectedSpace V ∧
      (∀ x, stateExpect (emptyOp x) Φ = ∑ i, ∑ Y, ‖amp (stdSign V).sgn (F i) Y x‖ ^ 2) ∧
      (∀ x y, G.Adj x y → stateExpect (kineticBond x y) Φ =
        ∑ i, ∑ Y, hop (stdSign V).sgn (F i) U Y x y) := by
  dsimp only
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · exact LinearMap.isPositive_sum _ fun i _ => HubbardSurface.CellMeas.pureOp_isPositive _
  · rw [map_sum, ← Complex.ofReal_one, ← hm, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← dressLift_norm_sq hg hu, Complex.ofReal_pow]
    simpa only [one_mul, Module.End.one_apply, inner_self_eq_norm_sq_to_K,
      RCLike.ofReal_eq_complex_ofReal] using
      LocalGauge.trace_pureOp (1 : ElectronOp V) (dressLift g (F i) U)
  · refine Commute.sum_left _ _ _ fun i _ => ?_
    obtain ⟨j, hj⟩ := hcard i
    exact pureOp_commute_number (dressLift_sector g U hj)
  · rintro _ ⟨w, rfl⟩
    rw [LinearMap.sum_apply]
    exact (projectedSpace V).sum_mem fun i _ =>
      (projectedSpace V).smul_mem _ (dressLift_mem g (F i) U)
  · intro x
    rw [stateExpect_sum_pureOp]
    exact Finset.sum_congr rfl fun i _ => dressLift_empty hg hu (F i) x
  · intro x y hxy
    rw [stateExpect_sum_pureOp]
    exact Finset.sum_congr rfl fun i _ => dressLift_kineticBond hg (F i) U hxy

/-- Physical realization retaining the gauged vectors for local spin observables. -/
theorem exists_dressLift (F : I → Finset V → ℂ) (hm : ∑ i, ∑ X, ‖F i X‖ ^ 2 = 1)
    (hcard : ∀ i, ∃ j : ℕ, ∀ X, X.card ≠ j → F i X = 0)
    (hu : ∀ X z, ‖U X z‖ = 1) (hg : IsVacancyGauge G g) :
    ∃ ξ : I → Fock (V × Fin 2),
      (∀ i, ξ i ∈ projectedSpace V ∧ LocalGauge.gauged g (ξ i) = confOf (trialSpin (F i) U)) ∧
      let Φ := ∑ i, pureOp (ξ i)
      IsState Φ ∧ LinearMap.range Φ ≤ projectedSpace V ∧
        (∀ x, stateExpect (emptyOp x) Φ = ∑ i, ∑ Y, ‖amp (stdSign V).sgn (F i) Y x‖ ^ 2) ∧
        (∀ x y, G.Adj x y → stateExpect (kineticBond x y) Φ =
          ∑ i, ∑ Y, hop (stdSign V).sgn (F i) U Y x y) :=
  ⟨fun i => dressLift g (F i) U,
    fun i => ⟨dressLift_mem g (F i) U, gauged_dressLift hg (F i) U⟩,
    dressLift_state F hm hcard hu hg⟩

#print axioms dressLift_mem
#print axioms gauged_dressLift
#print axioms dressLift_sector
#print axioms dressLift_norm_sq
#print axioms dressLift_empty
#print axioms expect_kineticBond_eq_ordCost
#print axioms dressLift_kineticBond
#print axioms dressLift_state
#print axioms exists_dressLift

end OneDrop.Shell
