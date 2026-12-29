-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.ClearSelect
public import OneDrop.ClearChannel
public import OneDrop.ClearBond
public import OneDrop.ClearTerms
public import OneDrop.LowDoubles
public import OneDrop.ClearBand
public import FromZero.InitialLimit

@[expose] public section
noncomputable section
namespace OneDrop.Clearing

open Filter Topology HubbardCoexistence HubbardFerro FixedU
open ExactHubbard (Ensemble)
open WeakExchange (Law Region)
open WeakExchange.Outside (unifSiteLaw)
open FromZero (Potential)
open scoped Classical

variable {d : Dim} {L : ℕ} [NeZero L] {U R C ε : ℝ}

open ExactHubbard.Join
open FromZero.Patch
open OneDrop.Torus
variable {f : Ensemble d L} {Z : Potential d L} {K μ : ℝ}

def constant (d : Dim) (M C : ℝ) :=
  M + 14 * (4 * d.toNat) + 6 * localRate d C + 2

private theorem costs {p j v r c m α b : ℝ}
    (hp : 0 ≤ p) (hj : 0 ≤ j) (hv : 0 ≤ v) (hr : 0 ≤ r)
    (hc : 0 ≤ c) (hm : 0 ≤ m) (ha : 0 ≤ α) (hb : 0 ≤ b) :
    m*r*p + 14*r*(b*(p+j)) + (6*c*r*p + 2*α*r*v) ≤
      (m + 14*b + 6*c + 2)*r*(p+j+α*v) := by
  have he := mul_nonneg ha hv
  have h₁ := mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right (add_nonneg hj he) : p ≤ p+(j+α*v))
    (mul_nonneg (add_nonneg hm (mul_nonneg (by norm_num : (0:ℝ) ≤ 6) hc)) hr)
  have h₂ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right he : p+j ≤ p+j+α*v)
    (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 14) hr) hb)
  have h₃ := mul_nonneg hr (add_nonneg hp hj)
  linarith only [h₁,h₂,h₃]

set_option maxHeartbeats 900000 in
theorem mean_box {M : ℝ} {r : ℕ} (hz : Z.good U C ε r) (hc : 0 < C)
    (he : 0 ≤ ε) (hu : 0 < U) (hU : 2*d.toReal ≤ U) (hr : 1 ≤ polaronR d U)
    (hm : μ ∈ Set.Icc (0:ℝ) M) (f : Ensemble d L) :
    let R := polaronR d U
    (unifSiteLaw d L).mean (fun t => box Z U μ (clear R t f) Finset.univ) ≤
      box Z U μ f Finset.univ +
        constant d M C * ratio d R L * (defects f + R^2*doubles f + ε*ExactHubbard.volume d U L) := by
  intro R
  have hpos := HubbardSurface.polaronR_pos d hu
  have hrat : 0 ≤ ratio d R L := by unfold ratio R; positivity
  have h₁ := mean_atom_sum_le hr hU hm f (background d U)
  have h₂ := link_sum_bound (U := U) (R := R) (Y := fun t => clear R t f)
    (f := f) (by positivity : 0 ≤ 14*ratio d R L)
    (fun x y hxy => (mean_link_le hu hr f hxy).trans_eq (by unfold site R; ring))
  have h₃ := mean_terms hz hc he hu rfl hr f
  rw [add_assoc] at h₃
  have hdef : 0 ≤ defects f := Finset.sum_nonneg fun x _ => count_nonneg f x
  have hd : 0 ≤ doubles f := Finset.sum_nonneg fun x _ => avg_double f x
  have hloc : 0 ≤ localRate d C := by unfold localRate; positivity
  have ht := costs hdef (mul_nonneg (sq_nonneg R) hd) (FromZero.volume_pos d L hu).le
    hrat hloc (hm.1.trans hm.2) he (by positivity : (0:ℝ) ≤ 4*d.toNat)
  simp only [box,Finset.powerset_univ,Law.mean_add]
  unfold constant
  refine (add_le_add (add_le_add h₁ h₂) h₃).trans ?_
  linarith only [ht]

set_option maxHeartbeats 750000 in
theorem choose_box {M B : ℝ} {r h : ℕ} (hz : Z.good U C ε r)
    (hc : 0 < C) (hb : 0 ≤ B) (he : ε ∈ Set.Icc (0:ℝ) 1) (hsmall : ε ≤ B/U)
    (hu : 36 ≤ U) (hr : 1 ≤ polaronR d U) (hL : 3 ≤ L)
    (hm : μ ∈ Set.Icc (0:ℝ) M)
    (hh : h ≤ torusSites d L) (hf : ∀ i, f.v i ∈ sectorH d L h)
    (hl : box Z U μ f Finset.univ ≤ 0) :
    let K := constant d M C
    let A := doublesConst d M C
    ∃ t : V d L, box Z U μ (clear (polaronR d U) t f) Finset.univ ≤
      box Z U μ f Finset.univ + sitePrice d K A / ell d U L * h +
        facePrice d K A B / U * ell d U L ^ (d.toNat-1) := by
  intro K A
  have hp : 0 < U := by linarith only [hu]
  have hU : 2*d.toReal ≤ U := by
    have hd : d.toReal ≤ 3 := by cases d <;> norm_num [Dim.toReal,Dim.toNat]
    linarith only [hu,hd]
  have hz' := doubles_le_box hz hu hL he.2 hm.2 hh hf
  have hdb := hz'.trans (add_le_of_nonpos_left hl)
  have ha := (doublesConst_pos d M C).le
  have hm₀ := hm.1.trans hm.2
  have hk : 0 ≤ K := by unfold K constant localRate; positivity
  have est := surface_price (by linarith only [hu] : 1 ≤ U) hr ha hb hk hsmall
    (defects_eq hh hf) hdb
  obtain ⟨t,_,h⟩ := WeakExchange.TruncatedPair.Law.exists_le_mean (unifSiteLaw d L)
    (fun t => box Z U μ (clear (polaronR d U) t f) Finset.univ)
  refine ⟨t,h.trans ((mean_box hz hc he.1 hp hU hr hm f).trans ?_)⟩
  rw [add_assoc (box Z U μ f Finset.univ)]
  exact add_le_add le_rfl est

end OneDrop.Clearing
#print axioms OneDrop.Clearing.mean_box
#print axioms OneDrop.Clearing.choose_box
