-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.RoundedChain
public import OneDrop.TableLeaf
public import OneDrop.UniformLevel
public import OneDrop.MarkChargeScale

@[expose] public section
noncomputable section
namespace OneDrop.Pairs

open Filter Topology HubbardCoexistence HubbardFerro FixedU
open ExactHubbard (Layout)
open RoundDrop (surfaceTerm surfaceScale stretch power)
open Torus
open scoped Classical

variable {d : Dim} {L : ℕ} [NeZero L] {P : Parameters} {U S η : ℝ}

namespace GridPlan

def orderAt (d : Dim) (L : ℕ) [NeZero L] : ℕ × V d L → ℕ :=
  let _ : Encodable (ℕ × V d L) := Encodable.ofCountable _
  Encodable.encode

theorem ordered (d : Dim) (L : ℕ) [NeZero L] : Function.Injective (orderAt d L) := by
  let _ : Encodable (ℕ × V d L) := Encodable.ofCountable _
  unfold orderAt
  exact Encodable.encode_injective

/-- Exact integer sides recovered from the real scale sequence. -/
def sides (d : Dim) (U : ℝ) (l : ℕ → ℝ) (i : ℕ) : ℕ :=
  ⌊l i * polaronR d U⌋₊

def reached (d : Dim) (P : Parameters) (l : ℕ → ℝ) (h k : ℕ) :=
  FromZero.ChainRate.a d P.rateConst P.b P.c₅ (l 0) k (l k) * h ≤
    P.loss * surfaceScale d h

def first (d : Dim) (P : Parameters) (l : ℕ → ℝ) (h : ℕ) :=
  if he : ∃ i, reached d P l h i then Nat.find he else 0

lemma first_eq {l : ℕ → ℝ} {h k : ℕ} (hk : reached d P l h k)
    (hmin : ∀ i < k, ¬reached d P l h i) : first d P l h = k := by
  have he : ∃ i, reached d P l h i := ⟨k,hk⟩
  rw [first,dite_eq_left he]
  exact le_antisymm (Nat.find_min' he hk)
    (le_of_not_gt fun h => hmin _ h (Nat.find_spec he))

def cellsAt (R w : ℝ) : ℕ :=
  if h : 8 ≤ w * R then 2 ^ ((WeakExchange.CellSurface.exists_dyadic_cellSide h).choose + 1)
  else 1

omit [NeZero L] in
lemma cellsAt_valid {R w : ℝ} {q : ℕ} (hw : 8 ≤ w * R)
    (hq : w * R ≤ (q:ℝ)) (hd : dyadic q) (hf : q ∣ L) :
    ∃ K : WeakExchange.Cells d L R w, K.k = cellsAt R w ∧ dyadic K.k ∧ K.k ∣ q ∧ K.offset = 0 := by
  let k := (WeakExchange.CellSurface.exists_dyadic_cellSide hw).choose
  obtain ⟨_,hl,hu⟩ := (WeakExchange.CellSurface.exists_dyadic_cellSide hw).choose_spec
  have he : (2 : ℕ)^(k+1) ∣ q := by
    obtain ⟨n,rfl⟩ := hd
    have hle : (2 : ℕ)^(k+1) ≤ 2^n := (Nat.cast_le (α := ℝ)).mp (hu.trans (by linarith))
    apply pow_dvd_pow
    by_contra! hh
    exact hle.not_gt (pow_lt_pow_right₀ (by norm_num) hh)
  exact ⟨⟨2^(k+1),by positivity,he.trans hf,⟨hl,hu⟩,0⟩,by simp [cellsAt,hw,k],
    ⟨k+1,rfl⟩,he,rfl⟩

/-- Every layout under this witness is measured on the fixed real
sequence at every level, including levels below the terminal one. -/
def Works (d : Dim) (P : Parameters) (S U : ℝ) (l : ℕ → ℝ) : Prop :=
  Hierarchy S l ∧
  ∀ k L : ℕ, ∀ [NeZero L], admissibleSide L → 8 * l k ≤ ell d U L →
    ∃ G : Layout d L, ProductLayout G U S (P.ς * P.ζc) P.M k ∧
      (∀ i, G.scale U i = l i) ∧ G.order = orderAt d L

def sequence (d : Dim) (P : Parameters) (S U : ℝ) : ℕ → ℝ :=
  if he : ∃ l, Works d P S U l then he.choose else 0

theorem works (hp : P.valid d η) (hs : P.sMin ≤ S) (hu : 0 < U)
    (hr : 1 ≤ P.ς * P.ζc * polaronR d U) :
    Works d P S U (sequence d P S U) := by
  obtain ⟨_,_,_,hm,_,_,_,_,hς,hζ,hmin,_⟩ := hp
  have hδ : P.ς * P.ζc ∈ Set.Ioc (0:ℝ) (1/2) :=
    ⟨mul_pos hς.1 hζ.1,(mul_le_of_le_one_left hζ.1.le hς.2).trans hζ.2⟩
  obtain ⟨l,hinit,hstep,fit⟩ := TableLeaf.hierarchy d hm (hmin.trans hs) hδ hu hr
  have hex : ∃ l, Works d P S U l := by
    refine ⟨l,⟨hinit,hstep⟩,?_⟩
    intro k L inst hL hf
    obtain ⟨G,hg,hscale⟩ := fit k L hL hf
    let G' : Layout d L := {G with order := orderAt d L, ordered := ordered d L}
    obtain ⟨hp,hχ,hs',hm',hk,hd,h0,hq,hf'⟩ := hg
    exact ⟨G',⟨hp,hχ,hs',hm',hk,hd,h0,hq,hf'⟩,hscale,rfl⟩
  rw [sequence,dite_eq_left hex]
  exact hex.choose_spec

/-- All of these choices precede the variable coefficient and spin windows. -/
def fixed (d : Dim) (P : Parameters) (S : ℝ) : GridPlan d where
  anchor U := OneDrop.anchor S (sequence d P S U 0)
  side U := sides d U (sequence d P S U)
  depth U := first d P (sequence d P S U)
  cellSide U := cellsAt (polaronR d U) P.w
  order := fun L => by
    by_cases h : L = 0
    · exact 0
    · let _ : NeZero L := ⟨h⟩
      exact orderAt d L
  topConst := uniformCap S P.loss

theorem fixed_order : (fixed d P S).order L = orderAt d L := by
  simp only [fixed,dite_eq_right (NeZero.ne L)]

theorem side_eq {G : Layout d L} (hu : 0 < U)
    (hg : ∀ i, G.scale U i = sequence d P S U i) (i : ℕ) :
    G.sideAt i = (fixed d P S).side U i := by
  change G.sideAt i = ⌊sequence d P S U i * polaronR d U⌋₊
  rw [← hg i,Layout.scale,div_mul_cancel₀ _ (HubbardSurface.polaronR_pos d hu).ne',
    Nat.floor_natCast]

end GridPlan
end OneDrop.Pairs
#print axioms OneDrop.Pairs.GridPlan.works
#print axioms OneDrop.Pairs.GridPlan.fixed_order
#print axioms OneDrop.Pairs.GridPlan.cellsAt_valid
