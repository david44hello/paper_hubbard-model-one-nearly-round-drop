-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.RegularSup
public import OneDrop.SmoothSwitch
public import OneDrop.ReserveMask
public import OneDrop.SmoothRows
public import OneDrop.MaskDensity
import Mathlib

@[expose] public section
noncomputable section
namespace OneDrop.Transfer

open MeasureTheory Filter Topology HubbardCoexistence HubbardFerro
open HubbardRegion (Space Spinor Direction axis pauliProject alpha)
open OneDrop.SmoothShift (dir smooth)
open OneDrop.Nodal (normTwo gradSq total)
open scoped Classical ENNReal InnerProductSpace ContDiff

variable {d : Dim} {ι : Type} {K φ ψ : Space d → ℝ} {t : ℝ}

variable [Fintype ι] {G : Space d → Bundle ι} {p₀ : Direction} {b b₀ ε C : ℝ}

open RoundDrop.Splice (line)

def momentField (G : Space d → Bundle ι) (x : Space d) := M (G x).ofLp
def momentLine (G : Space d → Bundle ι) (x : Space d) := line (p (G x).ofLp)

lemma momentField_cont (hs : ContDiff ℝ ∞ G) : Continuous (momentField G) :=
  contDiff_M.continuous.comp ((PiLp.continuous_ofLp 2 _).comp hs.continuous)

lemma moment_bound (hε : ε ∈ Set.Ioc (0:ℝ) (1/10)) {x : Space d}
    (hx : projected ε b G x ≠ 0) :
    b^2 / 2 ≤ ‖momentField G x‖ := by
  have hm : mask ε (chosenRadius b G x) (G x) ≠ 0 := by
    intro hz
    exact hx (by rw [projected,maskApply,hz,zero_smul])
  have he : 1/2 ≤ 1 - ε^2 := by linarith only [pow_le_pow_left₀ hε.1.le hε.2 2]
  have h₁ := le_norm_M_of_mask_ne_zero hε hm
  have h₂ := mul_le_mul_of_nonneg_right he
    (add_nonneg (sq_nonneg (chosenRadius b G x)) (sq_nonneg ‖G x‖))
  have h₃ : 0 ≤ gradSq (dir G) x := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [chosenRadius_sq_eq] at h₁ h₂
  unfold momentField
  linarith only [h₁,h₂,mul_nonneg (sq_nonneg b) h₃,sq_nonneg ‖G x‖]

def patchSpin (b₀ : ℝ) (G : Space d → Bundle ι) (p₀ : Direction) (x : Space d) :=
  if b₀^2/8 < ‖momentField G x‖ then p (G x).ofLp else p₀

def spinRegion (b₀ : ℝ) (G : Space d → Bundle ι) (E : Set (Space d)) :=
  {x | b₀^2/8 < ‖momentField G x‖} ∪ E

lemma patchSpin_unit (hp : ‖p₀‖ = 1) (b₀ : ℝ) (G : Space d → Bundle ι)
    (x : Space d) : ‖patchSpin b₀ G p₀ x‖ = 1 := by
  unfold patchSpin
  split_ifs with ht
  · exact norm_p (lt_of_le_of_lt (by positivity) ht)
  exact hp

lemma patchSpin_measurable (hs : ContDiff ℝ ∞ G) (b₀ : ℝ) (p₀ : Direction) :
    Measurable (patchSpin b₀ G p₀) := by
  have hm := (momentField_cont hs).measurable
  exact Measurable.ite (measurableSet_lt measurable_const hm.norm) (hm.norm.inv.smul hm) measurable_const

lemma patchSpin_fixed (hp : ‖p₀‖ = 1) {x : Space d}
    (hx : ∀ j, pauliProject p₀ (G x j) = G x j) (b₀ : ℝ) :
    patchSpin b₀ G p₀ x = p₀ := by
  unfold patchSpin
  split_ifs with h
  · have hpos := (lt_of_le_of_lt (by positivity) h).trans_le (norm_M_le_bundle (G x))
    rw [p,M_eq_of_fixed hp hx,norm_smul,Real.norm_of_nonneg hpos.le,hp,mul_one,
      inv_smul_smul₀ hpos.ne']
  exact rfl

lemma patchSpin_occupied (hε : ε ∈ Set.Ioc (0:ℝ) (1/10)) (hb₀ : 0 < b₀)
    (hb : b₀ ≤ b) {x : Space d} (hx : projected ε b G x ≠ 0) (p₀ : Direction) :
    patchSpin b₀ G p₀ x = spinAt ε b G p₀ x := by
  have h : b₀^2/8 < ‖momentField G x‖ :=
    lt_of_lt_of_le (by linarith only [sq_pos_of_pos hb₀,pow_le_pow_left₀ hb₀.le hb 2])
      (moment_bound hε hx)
  have hm : mask ε (chosenRadius b G x) (G x) ≠ 0 := by
    intro hz
    exact hx (by rw [projected,maskApply,hz,zero_smul])
  rw [patchSpin,ite_eq_left h,spinAt,direction,ite_eq_right hm]

lemma spinRegion_open (hs : ContDiff ℝ ∞ G) {E : Set (Space d)}
    (hE : IsOpen E) (b₀ : ℝ) : IsOpen (spinRegion b₀ G E) :=
  (isOpen_lt continuous_const (momentField_cont hs).norm).union hE

theorem patchSpin_jets (hp : ‖p₀‖ = 1) (hs : ContDiff ℝ ∞ G)
    {E : Set (Space d)} (hE : IsOpen E) (hf : ∀ x ∈ E, ∀ j, pauliProject p₀ (G x j) = G x j)
    (hsP : ContDiffOn ℝ ∞ (momentLine G) {x | 0 < ‖momentField G x‖})
    (hP : ∀ n : ℕ, n ≤ 4 → ∀ x, b₀^2/8 ≤ ‖momentField G x‖ →
      ‖iteratedFDeriv ℝ n (momentLine G) x‖ ≤ C) :
    let N := spinRegion b₀ G E
    let P := fun x => line (patchSpin b₀ G p₀ x)
    ContDiffOn ℝ ∞ P N ∧ ∀ n : ℕ, n ≤ 4 → ∀ x ∈ N,
      ‖iteratedFDeriv ℝ n P x‖ ≤ max 1 C := by
  intro N P
  have hl : ‖line p₀‖ ≤ 1 := (line p₀).opNorm_le_bound zero_le_one fun z => by
    rw [one_mul]
    exact RoundDrop.SpinFrame.pauliProject_norm_le hp z
  have hall (x : Space d) (hx : x ∈ N) :
      ContDiffAt ℝ ∞ P x ∧ ∀ n : ℕ, n ≤ 4 → ‖iteratedFDeriv ℝ n P x‖ ≤ max 1 C := by
    rcases hx with h | h
    · have ht : b₀^2/8 < ‖momentField G x‖ := h
      have he : P =ᶠ[𝓝 x] momentLine G := by
        filter_upwards [(isOpen_lt continuous_const (momentField_cont hs).norm).mem_nhds ht] with y hy
        exact congrArg line (ite_eq_left hy)
      have ho := (isOpen_lt continuous_const (momentField_cont hs).norm).mem_nhds
        (lt_of_le_of_lt (by positivity) ht)
      exact ⟨(hsP.contDiffAt ho).congr_of_eventuallyEq he,fun n hn =>
        (congrArg norm (he.iteratedFDeriv (𝕜 := ℝ) n).eq_of_nhds).trans_le
          ((hP n hn x ht.le).trans (le_max_right _ _))⟩
    have he : P =ᶠ[𝓝 x] (fun _ => line p₀) := by
      filter_upwards [hE.mem_nhds h] with y hy
      exact congrArg line (patchSpin_fixed hp (hf y hy) b₀)
    refine ⟨contDiffAt_const.congr_of_eventuallyEq he,?_⟩
    intro n _
    rw [(he.iteratedFDeriv (𝕜 := ℝ) n).eq_of_nhds]
    by_cases hz : n = 0
    · rw [hz,norm_iteratedFDeriv_zero]
      exact hl.trans (le_max_left _ _)
    rw [iteratedFDeriv_const_of_ne hz,Pi.zero_apply,norm_zero]
    exact zero_le_one.trans (le_max_left _ _)
  exact ⟨fun x hx => (hall x hx).1.contDiffWithinAt,fun n hn x hx => (hall x hx).2 n hn⟩

end OneDrop.Transfer
#print axioms OneDrop.Transfer.patchSpin_jets
