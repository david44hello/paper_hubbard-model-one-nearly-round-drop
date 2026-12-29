-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.GridPrice
public import SquareTJ.CollarGridPrice2D

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OneDrop.CollarSample

open HubbardCoexistence HubbardFerro HubbardSurface WeakExchange
open WeakExchange.TruncatedPair WeakExchange.HotNearQ WeakExchange.JointState
open scoped Classical

/-- Both cell theorems have the same finite spatial conclusion. -/
private theorem spatial (d : Dim) :
  ∃ c : ℝ, 24 ≤ c ∧ hotNearFactorConst d ≤ c ∧ ∀ w : ℝ, c ≤ w →
    ∀ ζ : ℝ, 0 < ζ → ζ*w ≤ 1/100 → ζ ≤ 1/200 →
    ∃ η₀ δ : ℝ, 0 < η₀ ∧ 0 < δ ∧ ∀ η : ℝ, 0 < η → η ≤ η₀ →
    ∃ b R₀ : ℝ, 0 ≤ b ∧ 1 ≤ R₀ ∧
    ∀ {R μ : ℝ} {L q kc : ℕ} [NeZero L], R₀ ≤ R → 2/ζ ≤ R → 64 ≤ w*R →
      1000*w*R ≤ q → q ∣ L → 2*q < L →
      0 < μ → |R^2*μ - kappaConst d| ≤ δ → SpinScales d L R w (1/32) ζ η kc →
    ∀ (K : Cells d L R w), K.k ∣ q → K.offset = 0 →
    ∀ (O I H : Region d L), I.Nonempty → H ⊆ surfaceCubes d q O →
      (∀ z : Sites d L, ∀ j, ((planes d I (cube q z) j).card:ℝ) ≤ 10) →
      (∀ z ∈ corners d L q,
        (cube q z ∩ thicken d (10*w*R) (rim d I ∪ rim d Iᶜ)).Nonempty →
          z ∈ surfaceCubes d q O) →
    ∀ p : Pair d L, ∃ v : Sites d L → Fin 3 → ℝ,
      ∀ i : SpinGrid.Index w, SpatialPrice K μ η (1/32) ζ kc q O I H p c b v i := by
  cases d
  · exact SquareTJ.Collar2D.TruncatedPair.cell_estimate
  · exact WeakExchange.TruncatedPair.cell_estimate

/-- A finite version of the exterior estimate. The scalar density is tested
on this torus. There is no eventual-in-L threshold at fixed R. -/
def ExteriorAt (d : Dim) (w ζ η c b R₀ τ : ℝ) : Prop :=
  ∀ {R μ : ℝ} {L q kc : ℕ} [NeZero L], R₀ ≤ R →
    1000*w*R ≤ q → q ∣ L → 2*q < L → 2^kc ∣ L →
    ((2^kc : ℕ) : ℝ) ≤ (1/32)*ζ*R → (1/32)*ζ*R < ((2^(kc+1) : ℕ) : ℝ) →
    ∀ W : Window, (W.stop:ℝ)/R ≤ τ → balanced d R μ W.n W.s →
    ((fermiModes d L W μ).card:ℝ)/(torusSites d L:ℝ) ≤ densityCap d / R^d.toNat →
    ∀ K : Cells d L R w, K.k ∣ q → K.offset = 0 →
    ∀ O : Region d L, ∀ π : Law (Region d L), SurfaceLaw d R w 10 q O π →
    ∀ p : Pair d L, ∃ v, ∀ i I, 0 < π.weight I →
      ExteriorDraw W K μ η (1/32) ζ kc q O p c b v i Iᶜ

set_option maxHeartbeats 800000 in
/-- Constants for the exterior draw, in the order required by the paper.
The cell and spin estimates fix c before w and b before the window. -/
theorem exterior_scales (d : Dim) :
    ∃ c : ℝ, 24 ≤ c ∧ ∀ w : ℝ, c ≤ w →
    ∀ ζ : ℝ, 0 < ζ → ζ*w ≤ 1/100 → ζ ≤ 1/200 →
    ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η : ℝ, 0 < η → η ≤ η₀ →
    ∃ b R₀ τ : ℝ, 0 ≤ b ∧ 2 ≤ R₀ ∧ 0 < τ ∧ τ ≤ (1/32)*ζ ∧
      ExteriorAt d w ζ η c b R₀ τ := by
  obtain ⟨c, hc, hc', hcell⟩ := spatial d
  refine ⟨c, hc, ?_⟩
  intro w hw ζ hζ hzw hz
  obtain ⟨η₁, δ, he, hδ, hh⟩ := hcell w hw ζ hζ hzw hz
  obtain ⟨η₂, rA, ha, _, hsc⟩ := spinScales_large d (hc.trans hw)
    (by norm_num : (0:ℝ) < 1/32) (by norm_num) hζ (by linarith)
  obtain ⟨rB, u, _, hu, hbal⟩ := Balanced.balanced_rescaled_approx d hδ
  refine ⟨min η₁ η₂, lt_min he ha, ?_⟩
  intro η hη he'
  obtain ⟨b, rC, hb, _, h⟩ := hh η hη (le_min_iff.mp he').1
  let T := max 2 (max (max rA rB) (max rC (2/ζ)))
  refine ⟨b, T, min u (1/32*ζ), hb, le_max_left _ _, lt_min hu (by positivity),
    min_le_right _ _, ?_⟩
  intro R μ L q kc _ hR h1000 hd h2q hkc hlo hhi W hstop hbal' hρ K hk hk₀ O π hπ p
  unfold T at hR
  simp only [max_le_iff] at hR
  obtain ⟨hr, ⟨hA, hB⟩, hC, ht⟩ := hR
  have hrp : 0 < R := by linarith
  have hμ := Balanced.pos_of_balanced d hrp hbal'
  have hstop' : (W.stop:ℝ) ≤ ζ*R/2 := by
    have hs := (div_le_iff₀ hrp).mp (le_min_iff.mp hstop).2
    linarith only [hs, mul_pos hζ hrp]
  have hζW : 4*ζ*R+(W.stop:ℝ) ≤ R := by
    linarith only [hstop',mul_le_mul_of_nonneg_right hz hrp.le,hrp]
  have hm := (hbal R μ W.n W.s hB W.blocks W.first (le_min_iff.mp hstop).1 hbal').le
  obtain ⟨hwR,hscale⟩ := hsc hA (le_min_iff.mp he').2
  have hwL : w*R ≤ 32*L := by
    have hqL : (q:ℝ) ≤ L := by exact_mod_cast (show q ≤ L by omega)
    linarith only [hqL,h1000,Nat.cast_nonneg (α := ℝ) L]
  have hsc' : SpinScales d L R w (1/32) ζ η kc := by
    rw [unique_cutoff hlo hhi] at hkc ⊢
    exact hscale hkc
  have hq : 0 < q := by
    have hqp : (0 : ℝ) < q := by linarith only [hwR, h1000]
    exact_mod_cast hqp
  have hcomp := CellSurface.surfaceLaw_complRegion hπ
  have hdraw (I : Region d L) (hi : 0 < π.complRegion.weight I) :
      ∃ v : Sites d L → Fin 3 → ℝ, ∀ i,
        ExteriorDraw W K μ η (1/32) ζ kc q O p c b (fun _ => v) i I := by
    obtain ⟨_, _, hplanes, hloc⟩ := hcomp.1 I hi
    exact draw_at_surface W K p hsc' hwR hwL hμ hstop' hζW hq hloc
      hρ hc' hb (fun hI H hH => h hC ht hwR h1000 hd h2q hμ hm hsc'
        K hk hk₀ O I H hI hH hplanes hloc p)
  choose! v hv using hdraw
  exact ⟨v, fun i I hi => hv Iᶜ (by simpa only [Law.complRegion, compl_compl] using hi) i⟩

#print axioms exterior_scales

end OneDrop.CollarSample
