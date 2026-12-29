-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.SteepProof
public import OneDrop.SectorComplete
public import FixedU.Endpoint
public import FixedU.HConvex
public import WeakExchange.Rounding

@[expose] public section
noncomputable section
namespace OneDrop.Steep

open Filter Topology HubbardCoexistence HubbardFerro FixedU
open WeakExchange (side side_top side_size rounded rounded_le density_rounded)
open scoped Classical
variable {d : Dim} {U : ℝ} {E : ℝ → ℝ}

def signedEnergy (d : Dim) (U : ℝ) (L n : ℕ) [NeZero L] :=
  let N := torusSites d L
  polaronR d U ^ 2 * (minimum d U L n - minimum d U L N +
    2 * d.toReal * ((N:ℝ) - n)) / volume d U L

theorem converge (hE : Limit d U E) {x : ℝ} (hx : x ∈ domain d U) (n : ℕ → ℕ)
    (hn : ∀ j, n j ≤ 2 * torusSites d (side j))
    (hq : Tendsto (fun j => ((torusSites d (side j):ℝ) - n j) /
      volume d U (side j)) atTop (𝓝 x)) :
    Tendsto (fun j => signedEnergy d U (side j) (n j)) atTop (𝓝 (E x)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨τ,hτ,h⟩ := hE x hx (ε/2) (half_pos hε)
  filter_upwards [side_top.eventually h,Metric.tendsto_nhds.mp hq τ hτ] with j h₁ h₂
  rw [Real.dist_eq] at h₂ ⊢
  exact (h₁ (side_size j) (n j) (hn j) h₂).trans_lt (half_lt_self hε)

lemma electron_hole (d : Dim) (U : ℝ) {L : ℕ} [NeZero L] (hL : IsEvenTorusSize L)
    {h : ℕ} (hh : h ≤ torusSites d L) :
    signedEnergy d U L (torusSites d L + h) = signedEnergy d U L (torusSites d L - h) +
      polaronR d U ^ 2 * (U - 4*d.toReal) * ((h:ℝ)/volume d U L) := by
  have hp : minimum d U L (torusSites d L + h) =
      minimum d U L (torusSites d L - h) + U * h := Torus.energy_above_half U hL hh
  simp only [signedEnergy,hp,Nat.cast_add,Nat.cast_sub hh]
  ring

theorem symmetry_at (hu : 0 < U) (hE : Limit d U E)
    {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) (polaronR d U ^ d.toNat)) :
    E (-x) = E x + polaronR d U ^ 2 * (U - 4*d.toReal) * x := by
  let V := polaronR d U ^ d.toNat
  have hv : 0 < V := pow_pos (HubbardSurface.polaronR_pos d hu) _
  have hδ : x/V ∈ Set.Icc (0:ℝ) 1 :=
    ⟨div_nonneg hx.1 hv.le,(div_le_one hv).mpr hx.2⟩
  let k := rounded d (x/V)
  let n j := torusSites d (side j)
  have hk (j) : k j ≤ n j := rounded_le d hδ j
  have hm : Tendsto (fun j => (k j:ℝ)/volume d U (side j)) atTop (𝓝 x) := by
    have h := (density_rounded d hδ.1).mul_const V
    rw [div_mul_cancel₀ _ hv.ne'] at h
    refine h.congr' (Eventually.of_forall fun j => ?_)
    change holeDensity d (side j) (k j) * V = (k j:ℝ) / Steep.volume d U (side j)
    rw [holeDensity,Steep.volume,div_div_eq_mul_div,div_mul_eq_mul_div]
  have hx' : x ∈ domain d U := ⟨(neg_nonpos.mpr hv.le).trans hx.1,hx.2⟩
  have hnx : -x ∈ domain d U :=
    ⟨neg_le_neg hx.2,(neg_nonpos.mpr hx.1).trans hv.le⟩
  have h₁ := converge hE hx' (fun j => n j - k j) (by intro j; unfold n; omega)
    (hm.congr' (Eventually.of_forall fun j => by
      change (k j:ℝ) / _ = ((n j:ℝ) - (↑(n j-k j):ℝ)) / _
      rw [Nat.cast_sub (hk j),sub_sub_cancel]))
  have h₂ := converge hE hnx (fun j => n j + k j) (by intro j; change n j+k j ≤ 2*n j; have := hk j; omega)
    (by simpa only [n,Nat.cast_add,← sub_sub,sub_self,zero_sub,neg_div] using hm.neg)
  exact tendsto_nhds_unique h₂ ((h₁.add (hm.const_mul
    (polaronR d U ^ 2 * (U - 4*d.toReal)))).congr'
      (Eventually.of_forall fun j => (electron_hole d U (side_size j) (hk j)).symm))

theorem symmetry (d : Dim) : Symmetry d := by
  filter_upwards [eventually_gt_atTop (0:ℝ)] with U hu
  exact fun _ hE _ hx => symmetry_at hu hE hx

end OneDrop.Steep
#print axioms OneDrop.Steep.symmetry
