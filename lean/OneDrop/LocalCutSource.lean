-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Version 0.10 - The weighted countable source frame for the two cuts.
-- Adapted from G's RoundDrop.SpliceOld and RoundDrop.TiltCostLimit (same license).
module

public import OneDrop.MainClaims
public import RoundDrop.SpliceCountable
public import RoundDrop.StateBessel
public import RoundDrop.Tail

@[expose] public section
noncomputable section
namespace OneDrop.LocalCut

open HubbardCoexistence HubbardFerro HubbardRegion MeasureTheory Filter Topology
open RoundDrop (Orbitals)
open RoundDrop.Splice
open scoped ENNReal InnerProductSpace

variable {d : Dim} {u : Orbitals d}

lemma orbital_mass (hu : u.IsState) {i : ℕ} (hi : 0 < u.ν i) :
    (∫ x, ‖u.G i x‖^2) = 1 := by
  have h := integral_re (Ortho.pairing (hu.h1 i).1 (hu.h1 i).1)
  change (∫ x, RCLike.re ⟪u.G i x,u.G i x⟫_ℂ) =
    RCLike.re (∫ x, ⟪u.G i x,u.G i x⟫_ℂ) at h
  rw [hu.gram i i hi hi,ite_eq_left rfl] at h
  simpa only [inner_self_eq_norm_sq_to_K,RCLike.ofReal_eq_complex_ofReal,
    ← Complex.ofReal_pow,RCLike.re_to_complex,Complex.ofReal_re,Complex.one_re] using h

def amp (u : Orbitals d) (i : ℕ) := (Real.sqrt (u.ν i) : ℂ)

lemma amp_sq (hu : u.IsState) (i : ℕ) : ‖amp u i‖^2 = u.ν i := by
  rw [amp,Complex.norm_real,Real.norm_eq_abs,sq_abs,Real.sq_sqrt (hu.weights i).1]

lemma amp_norm (hu : u.IsState) (i : ℕ) (w : Spinor) :
    ‖amp u i • w‖^2 = u.ν i * ‖w‖^2 := by rw [norm_smul,mul_pow,amp_sq hu]

lemma amp_term (hu : u.IsState) (i : ℕ) (P : Line) (w : Spinor) :
    term d P (amp u i • w) = u.ν i * term d P w := by
  simp only [term,map_smul,← smul_sub,amp_norm hu]
  ring

lemma old_grad_sum (hu : u.IsState) (a : Fin d.toNat) :
    Summable (fun i => u.ν i * ∫ x, ‖u.grad i a x‖^2) := by
  refine Summable.of_nonneg_of_le (fun i => mul_nonneg (hu.weights i).1
    (integral_nonneg (fun _ => sq_nonneg _))) (fun i => ?_) hu.grad_sum
  exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun b => ∫ x, ‖u.grad i b x‖^2)
    (fun b _ => integral_nonneg (fun _ => sq_nonneg _)) (Finset.mem_univ a)) (hu.weights i).1

def old (hu : u.IsState) : Columns d where
  f i x := amp u i • u.G i x
  g a i x := amp u i • u.grad i a x
  val := by
    refine ⟨fun i => (hu.h1 i).1.const_smul (amp u i),hu.mass_sum.congr fun i => ?_⟩
    simp_rw [amp_norm hu,integral_const_mul]
    rcases (hu.weights i).1.eq_or_lt with h|h
    · simp [← h]
    rw [orbital_mass hu h,mul_one]
  grad a := by
    refine ⟨fun i => ((hu.h1 i).2 a).1.const_smul (amp u i),?_⟩
    simp_rw [amp_norm hu,integral_const_mul]
    exact old_grad_sum hu a
  h1 i := ⟨(hu.h1 i).1.const_smul (amp u i),fun a =>
    ⟨((hu.h1 i).2 a).1.const_smul (amp u i),Ortho.weak_smul ((hu.h1 i).2 a).2 (amp u i)⟩⟩

def source (hu : u.IsState) (n : Space d → Direction) := (old hu).frame n

lemma source_sobolev (hu : u.IsState) (n : Space d → Direction) :
    (source hu n).Sobolev := (old hu).sobolev n

lemma source_rho (hu : u.IsState) (n : Space d → Direction) :
    (source hu n).rho =ᵐ[volume] u.rho := by
  filter_upwards [(old hu).density n] with x hx
  rw [source,← hx.tsum_eq,Orbitals.rho]
  exact tsum_congr fun i => amp_norm hu i _

lemma source_cost (hu : u.IsState) (n : Space d → Direction) :
    ∀ᵐ x ∂volume, ∀ P : Line, (∑ a, costSq d P ((source hu n).D a x)) =
      ∑' i, u.ν i * ∑ a, term d P (u.grad i a x) := by
  filter_upwards [(old hu).kinetic n] with x hx P
  rw [source,← (hx P).tsum_eq]
  exact tsum_congr fun i => by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => amp_term hu i P _

lemma source_form (hu : u.IsState) (n : Space d → Direction)
    {v : Space d → Spinor} (hv : MemLp v 2 volume) :
    ‖response (source hu n).A v‖^2 = u.gammaForm v := by
  rw [source,← ((old hu).test n hv).tsum_eq,Orbitals.gammaForm]
  refine tsum_congr fun i => ?_
  simp only [old,inner_smul_left,integral_const_mul,norm_mul,mul_pow,
    RCLike.norm_conj,amp_sq hu]

lemma source_range (hu : u.IsState) (n : Space d → Direction)
    (P : Space d → Line) (hp : ∀ᵐ x ∂volume, ∀ v, P x v = u.P x v) :
    ∀ᵐ x ∂volume, ∀ c, P x ((source hu n).A x c) = (source hu n).A x c := by
  apply (old hu).fixes n P
  intro i
  rcases (hu.weights i).1.eq_or_lt with he|he
  · exact Eventually.of_forall fun x => by simp [old,amp,← he]
  filter_upwards [hp,hu.aligned i he] with x hx ha
  simp only [old,map_smul]
  rw [hx,ha]

end OneDrop.LocalCut
