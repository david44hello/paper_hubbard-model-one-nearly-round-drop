-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.RenderPiece
public import OneDrop.SelectState
public import OneDrop.ShellFees
public import OneDrop.LiftShell
public import OneDrop.JoinPieces
public import OneDrop.FillPieces
public import OneDrop.PieceFinish
import Mathlib

@[expose] public section
noncomputable section

namespace OneDrop.Shell

open Filter Topology MeasureTheory HubbardCoexistence HubbardFerro FixedU
open RoundDrop (stretch power surfaceScale surfaceTerm)
open HubbardRegion (Space Lattice)
open OneDrop.Cut (openCost costPart)
open WeakExchange (boundary)
open scoped Classical ENNReal

variable {d : Dim} {m n q : ℕ} {U τ δ r R K C E X : ℝ}

open OneDrop.Cut (LocalTrial BulkBound RegionAverage embedded Piece)
variable {F G D H : ℝ}

private lemma side_room {x y z : ℕ} (hz : z = 4*(x+y+1)) : 2*x+y < z := by omega

set_option maxHeartbeats 1600000 in
theorem place_one (hs : 0 ≤ surfaceTerm d) (ht : τ ∈ Set.Ioo (0:ℝ) (1/8)) (hm : 1 ≤ m)
    (hr : 1 ≤ r) (hvol : r^d.toNat = (1-2*τ)*m)
    (hK : 0 < K) (hk : K*τ = surfaceTerm d+2) (hkr : K ≤ r)
    (hδ : 0 < δ) (hδτ : (6+K)*δ ≤ τ) (hu : 0 < U) (hR : 1 ≤ polaronR d U)
    (hC : 0 < C) (hG : 0 < G) (hD : 0 < D) (hH : 0 < H)
    (hCf : C ≤ F) (hGf : G ≤ F) (hDf : D ≤ F)
    (htrial : LocalTrial d U G) (hbulk : BulkBound d U H) (havg : RegionAverage d U D)
    (a : Parameters d) (s : Drop d) (hwide : 2/a.c ≤ polaronR d U)
    (ha : JoinedAt δ a s U r)
    (W : ℝ) (hw : 0 < W)
    (hfee : ∀ {A : Finset (Lattice d)}, IsOmega (polaronR d U) (region a s) A →
      ∀ q : ℕ, ∀ [NeZero q], q = 4*(padding A + OneDrop.Cut.s₀ d + 1) →
      let R := polaronR d U
      let Y := embedded d q (A : Set (Offset d))
      (q:ℝ) ≤ W*r*R ∧ R^2 * (F/U * (((boundary d q Y).card:ℝ) + (Y.card:ℝ)/q)) ≤ δ*r^(d.toNat-1))
    (hrm : r ≤ stretch d m) (hsm : r^(d.toNat-1) ≤ surfaceScale d m) :
    ∃ q h : ℕ, (q:ℝ) ≤ W * OneDrop.length d U m ∧
      (1-4*τ)*m ≤ (h:ℝ) ∧ h ≤ m ∧
      Piece d U C q h ((surfaceTerm d + τ) * surfaceScale d m) := by
  obtain ⟨A,hA,n,ψ,hψ,hn,he,hd,hval⟩ := select_state hr hK hwide ha
  let q := 4*(padding A + OneDrop.Cut.s₀ d + 1)
  have hfit : 2*padding A + OneDrop.Cut.s₀ d < q := side_room rfl
  obtain ⟨inst,hq,φ,hφ,hφ₁,hout,hc,hcharge,hE⟩ := lift_shell (U := U) hψ hn he hd
  obtain ⟨hsize,hprice⟩ := hfee hA q rfl
  rw [← hE] at hval
  obtain ⟨k,hlo,hhi,hpiece⟩ := render_piece hs ht hm hr hvol hK hk hkr hδ hδτ hu hR
    hC hG hD hH hCf hGf hDf htrial hbulk havg hq A hfit φ hφ hφ₁ hout hc hcharge hprice hval
  refine ⟨q,k,hsize.trans ?_,hlo,hhi,hpiece.mono (mul_le_mul_of_nonneg_left hsm (add_nonneg hs ht.1.le))⟩
  rw [OneDrop.length,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrm hw.le) (zero_le_one.trans hR)

set_option maxHeartbeats 1800000 in
theorem approximate (h : lemma_2_4) (hs : 0 ≤ surfaceTerm d)
    (hC : 0 < C) : OneDrop.Cut.ApproxPieces d C := by
  intro τ ht
  have ht₀ := ht.1
  let K := (surfaceTerm d + 2)/τ
  have hK : 0 < K := by unfold K; positivity
  have hk : K*τ = surfaceTerm d+2 := div_mul_cancel₀ _ ht₀.ne'
  let δ := τ / (6+K)
  have hδ : 0 < δ := by unfold δ; positivity
  have hδτ : (6+K)*δ ≤ τ := (mul_div_cancel₀ _ (by positivity : 6+K ≠ 0)).le
  obtain ⟨G,hG,trial⟩ := OneDrop.Cut.raw_trial d
  obtain ⟨H,hH,bulk⟩ := OneDrop.Cut.bulk_bound d
  obtain ⟨D,hD,avg⟩ := OneDrop.Cut.region_average d (OneDrop.Cut.local_lower d)
  let F := max C (max G D)
  have hF : 0 < F := hC.trans_le (le_max_left _ _)
  obtain ⟨a,U₀,t,_,_,make⟩ := h d δ hδ
  obtain ⟨W,hW,fee⟩ := shell_fees a hF hδ
  obtain ⟨N,pick⟩ := eventually_atTop.mp (choose_scale d ht (max K t))
  refine ⟨W,hW,max 1 N,le_max_left _ _,?_⟩
  filter_upwards [trial,bulk,avg,fee,eventually_ge_atTop U₀,eventually_gt_atTop (0:ℝ),
    FromZero.radius_large d,(FromZero.Patch.radius_tends d).eventually_ge_atTop (2/a.c)]
    with U ht₁ hb ha hf hU hu hR hwide
  intro m hm
  obtain ⟨hm₁,hm₂⟩ := max_le_iff.mp hm
  obtain ⟨r,hr,hsize,hvol,hrm,hsm⟩ := pick m hm₂
  obtain ⟨hkr,ht'⟩ := max_le_iff.mp hsize
  obtain ⟨s,hsmooth,hjoined⟩ := make U hU r ht'
  exact place_one hs ht hm₁ hr hvol hK hk hkr hδ hδτ hu hR hC hG hD hH
    (le_max_left _ _) ((le_max_left _ _).trans (le_max_right _ _))
    ((le_max_right _ _).trans (le_max_right _ _)) ht₁ hb ha a s hwide hjoined W hW
    (fun hA => hf hr hsmooth hA) hrm hsm

theorem upper_of_joined (d : Dim) (h : lemma_2_4) (hs : 0 < surfaceTerm d) :
    OneDrop.UpperLaw d := by
  have har : 0 < RoundDrop.area d := by
    have hn : 0 ≤ RoundDrop.area d := ENNReal.toReal_nonneg
    by_contra! hneg
    rw [surfaceTerm,le_antisymm hneg hn,mul_zero] at hs
    exact lt_irrefl _ hs
  exact OneDrop.Cut.upper_of_pieces hs.le har (fun _ hC => approximate h hs.le hC)
    Piece.add (Piece.zero d) Piece.mono (OneDrop.Cut.piece_finish d)
    (fun _ hC => OneDrop.Cut.piece_one d hC)

end OneDrop.Shell
#print axioms OneDrop.Shell.upper_of_joined
