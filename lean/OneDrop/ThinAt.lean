-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.SumShell
public import OneDrop.ShellBill
public import OneDrop.PriceOffer
public import OneDrop.BandPrice
public import OneDrop.SeedPrice
import Mathlib

@[expose] public section
noncomputable section
namespace OneDrop.Shell.Joining

open Filter Topology HubbardCoexistence HubbardFerro HubbardSurface
open WeakExchange WeakExchange.GlueAverage WeakExchange.JointState
open ExactHubbard ExactHubbard.Coherent
open FixedU (V SetOfSites)
open FromZero (Potential Setup Applies)
open FromZero.Patch (periodicMean multipleFour box adjusted spatialFee wallRate boundaryVolume)
open scoped Classical

variable {d : Dim} {L q : ℕ} [NeZero L] {U μ R c η W M δ ζ r : ℝ} {D₀ : Setup}
    {Z : Potential d L} {I J Ω S : SetOfSites d L} {f g : Ensemble d L}
    {a : Parameters d} {s : Drop d} {A : Finset (HubbardRegion.Lattice d)}
    {ι : Type} [Fintype ι] {π : Law ι}

open HubbardRegion (Space)
open OneDrop.Transfer (Bundle SmoothKernel)
open FromZero.Patch (background localRate TrialData Definite)
open HubbardRegion.Trial (Profile)
variable {Φ : ElectronOp ↥A} {K ψ φ : Space d → ℝ}
    {F H : Space d → Bundle ι} {m t ξ J₀ C S₁ h M₀ j₀ : ℝ} {P : Profile d} {l : ℕ}

def ThinAt (a : Parameters d) (U r S ζ η : ℝ) (q : ℕ) (A : Finset (HubbardRegion.Lattice d))
    (D₀ : Setup) (Φ : ElectronOp ↥A) : Prop :=
  ∀ {L : ℕ} [NeZero L] (hL : 4 ∣ L), 2*padding A+Cut.s₀ d < L →
    ∀ {p₀ : ℝ}, TrialData D₀ (potential d U hL) U (m₀ d U) p₀ →
    ∀ f : Ensemble d L, (∀ i, f.v i ∈ projectedSpace (V d L)) →
      (∀ T : FixedU.Op d L, f.avg T = stateExpect (pullOp (spinMap (wrapSite A L)) T) Φ) →
    ∀ I J : Region d L, Disjoint I J →
      Iᶜ ⊆ thicken d (4*q) (coreSites a r (polaronR d U) (202*S) A L) →
      Jᶜ ⊆ thicken d (4*q) (coreSites a r (polaronR d U) (202*S) A L)ᶜ →
      shellTerm (potential d U hL) U η f A I ≤ thinTarget d ζ r

def thinError (a : Parameters d) (D₀ : Setup) (U η h j : ℝ) :=
  let R := polaronR d U
  j + kappaConst d * (h * a.C ^ 2) +
    (|m₀ d U - η - kappaConst d| + localRate d D₀.C₀ / R ^ d.toNat) * massCap a + 2*(D₀.C/U)

set_option maxHeartbeats 2200000 in
theorem thin_at (e : CoreScale a (polaronR d U) r S₁ q)
    {hs : SmoothAt ζ a r s} {hA : IsOmega (polaronR d U) (region a s) A}
    (hu : 0 < U) (hR : 1 / a.c ≤ polaronR d U)
    (hR' : seaSamplingThreshold d ≤ polaronR d U)
    (hrow : SamplePlan a r s K m t F H φ ψ) (hΦ : Sampled P hs hA H ψ h l M₀ Φ)
    (hJ : 0 < J₀) (hρ : LipschitzWith ⟨J₀,hJ.le⟩ (rawRho H ψ))
    (hb : LipschitzWith ⟨J₀,hJ.le⟩ (lineBill s H ψ 0))
    (hC : ∀ x, |lineBill s H ψ 1 x| ≤ C)
    (hξ : 0 ≤ ξ) (hh : 0 ≤ h)
    (hk : ∀ z : ↥A, polaronR d U ^ d.toNat * (polaronR d U ^ 2 * rightKineticAt A Φ z) ≤
      lineBill s H ψ ξ (scaledPoint (polaronR d U) z.val) + j₀)
    (hcost : meshFee a S₁ J₀ (polaronR d U) +
      max (ξ*C + thinError a D₀ U η h j₀) 0 * (bandCost a*S₁) ≤ ζ) :
    ThinAt a U r S₁ ζ η q A D₀ Φ := by
  intro L inst hL hsize p₀ hZ f hf havg I J hd hi hj
  let B := Finset.univ.filter fun z : ↥A => wrapSite A L z ∈ I
  let R := polaronR d U
  have he : B.image (wrapSite A L) = I ∩ placed A L := by
    ext y
    simp only [B,placed,Finset.mem_inter,Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨hx,x,rfl⟩
    rintro ⟨hx,x,rfl⟩
    exact ⟨x,hx,rfl⟩
  have hm := e.sum_shell hs hA hR hrow hJ hρ hb hC
    (B := B) (fun z hz => e.removed_deep hs hA hsize hi z
      (fun h => hz (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))) hξ
  have ht : thicken d q Jᶜ ⊇ I ∩ placed A L := by
    intro y hy
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,y,
      Finset.mem_compl.mpr (Finset.disjoint_left.mp hd (Finset.mem_inter.mp hy).1),?_⟩
    simp [WeakExchange.Geometry.torusMaxDist_self]
  have hvol := e.shell_count hs hA hj Finset.inter_subset_right ht
  rw [WeakExchange.vol,← he,Finset.card_image_of_injective _ (wrapSite_injective hsize)] at hvol
  have hc : 0 ≤ D₀.C/U := div_nonneg (by linarith only [D₀.hu]) hu.le
  have hbox := hΦ.box_bill hrow rfl hsize hf havg hZ.applies.2.2.1 D₀.hc hc hu
    e.Rge hR' hh hk B (m₀ d U-η)
  have hedge : chargeEdge U f I = 0 := by
    simp only [chargeEdge,FixedU.localDoublons,ExactHubbard.Join.avg_sum,
      LiftDensity.avg_double_zero hf,Finset.sum_const_zero,mul_zero]
  rw [shellTerm,hedge,add_zero,← he]
  let err := thinError a D₀ U η h j₀
  have hv : 0 ≤ (B.card:ℝ)/R^d.toNat :=
    div_nonneg (Nat.cast_nonneg _) (pow_pos e.Rpos _).le
  have he₁ := mul_le_mul_of_nonneg_right (le_max_left (ξ*C+err) 0) hv
  have he₂ := mul_le_mul_of_nonneg_left hvol (le_max_right (ξ*C+err) 0)
  have he₃ := mul_le_mul_of_nonneg_right hcost (pow_pos e.rpos (d.toNat-1)).le
  have he₄ := mul_le_mul_of_nonneg_right hZ.close hv
  dsimp only [err,thinError,thinTarget,R] at *
  linarith only [hm,hbox,he₁,he₂,he₃,he₄]

end OneDrop.Shell.Joining
#print axioms OneDrop.Shell.Joining.thin_at
