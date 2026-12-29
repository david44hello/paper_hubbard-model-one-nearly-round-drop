-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.LimitGrid
public import OneDrop.CubeSchedule
public import OneDrop.PlanarSchedule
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

open WeakExchange.CellSurface WeakExchange.HotCubes
open FromZero.Patch (TrialData spatial_average walls)
open scoped Classical
variable {p l : ℕ} {B w b α : ℝ} {hL : 4 ∣ L}
    {Φ : ElectronOp ↥A} {hq : 2 ≤ q}


open FromZero.Patch (samples)
open FixedU (Recorded)
open HubbardCoexistence.Phys
open OneDrop.Transfer (SmoothKernel)
variable {ν ε : ℝ}

theorem schedule (d : Dim) (D₀ : Setup) : Schedule d D₀ := by
  cases d
  · exact schedule_two D₀
  · exact schedule_three D₀

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
/-- The core and the shell share a single tolerance. The true dense
bulk accuracy is chosen only after the dilation, while the projected
accuracy and shifted slope are chosen before the repulsion. -/
theorem interface (d : Dim) : Interface d := by
  intro ζ hζ a G K m hK hm hG hready
  obtain ⟨D₀,W,hW,hdense⟩ := actual_dense d
  have hb := gridPrice_pos a hζ
  obtain ⟨w,hw,_,hsched⟩ := schedule d D₀ (gridPrice a ζ) hb 0
  obtain ⟨ν₀,hν₀,hν16,hcharge⟩ := small_charge d ζ hζ
  obtain ⟨ν,hν,hν',hwider⟩ := hsched ν₀ hν₀
  obtain ⟨δq,S₀,hδq,hδq1,hS₀,hpay⟩ := hcharge ν ⟨hν,hν'⟩
  obtain ⟨S,ε,δ,hS,hsc,hε,hδ,hrule⟩ := hwider (max S₀ (a.D+a.c))
  obtain ⟨hSq,hSw⟩ := max_le_iff.mp hS
  obtain ⟨η₀,M,hη₀,hM,hwall⟩ := wall_choice_U d D₀ hW hb hw hδ
  obtain ⟨η,hη,hη',hthin⟩ := thin_uniform a G hK hm hG hready D₀ S hζ hη₀
  obtain ⟨C,hlarge⟩ := eventually_atTop.mp (large_scales a hζ (hS₀.trans hSq) hSw)
  refine ⟨η,hη,C,?_⟩
  have hR := FromZero.Patch.radius_tends d
  filter_upwards [eventually_gt_atTop (0:ℝ),hR.eventually_ge_atTop 2,
    hR.eventually_ge_atTop (D₀.s₀:ℝ), hR.eventually_ge_atTop (seaSamplingThreshold d),
    hdense ν ⟨hν,hν'.trans hν16⟩ ε hε, hthin,hrule,hpay,hwall η ⟨hη,hη'⟩]
    with U hu hr₂ hs₀ hsampling hdU htU hscU hpU hwU
  intro r hr
  let R := polaronR d U
  let l := Exterior.side R
  obtain ⟨hr₀,hrp,hdeep,hsmall,hband,hcore⟩ := hlarge r hr
  obtain ⟨q,hq,hdy,hwidth⟩ := pick_period hr₂ (hS₀.trans hSq)
  have e := hcore R (by exact one_le_two.trans hr₂) q hwidth
  obtain ⟨A,hA,Φ,hΦ,hproj,hholes,hsea,ht⟩ := htU r hr₀ q e
  have hs := hG r hr₀
  obtain ⟨hl,hlR,htrial⟩ := hscU
  obtain ⟨hμ,hprice,hbulk⟩ := hwU
  let ξ := min δq (ζ/2/(ballScale d*r))
  have hξ : 0 < ξ := lt_min hδq (div_pos (half_pos hζ) (mul_pos (ballScale_pos d) hrp))
  have hξq : ξ ≤ δq := min_le_left _ _
  have hside := (hdU ξ ⟨hξ,hξq.trans hδq1⟩).and
    ((htrial q hq hdy hwidth).and (hbulk.and
      (eventually_sea_arrival d U hu hsampling ν hν ε hε _ hs.unit A)))
  obtain ⟨L,inst,hdata,hL,h4,hd,h8,hsize,hcard,p,instp,hp⟩ :=
    pick_torus d A q hdy l hl hside
  letI := inst
  letI := instp
  obtain ⟨hdL,hTL,hBL,hsL⟩ := hdata
  obtain ⟨ha,h,hh,Y,hY,hlo,hhi,hbox,hdmean,k,φ,v,hv,hrec⟩ := hdL h4
  have hqL : 2*q < L := by omega
  have hqR : S₀ ≤ (q:ℝ)/R := hSq.trans hwidth.1
  have hbox' := hbox.trans (mul_le_mul_of_nonneg_right hξq (FromZero.volume_pos d L hu).le)
  have hcharge' := hpU L q h4 hd hqL hqR h hh hlo hhi Y hY hbox'
    a S r (G r) A e hs hA hsize hsmall hband
  obtain ⟨X,hX,hdef,havg,hvac,_,hdouble,_,n,ψ,hψ,_⟩ :=
    lift_density_with_records (wrapSite_injective hsize) hΦ hproj
  obtain ⟨u,hsign⟩ := pick_shift_signs d L
  obtain ⟨F,j,χ,T,hhalf,hF,hprojF,hkin,hmatch⟩ := hsL h4 v hv u hsign
  let Y₀ := coreSites a r R (202*S) A L
  have hlq : 2*l ≤ q := by
    have ht : 1000*w*R ≤ q := (le_div_iff₀ e.Rpos).mp (hsc.trans hwidth.1)
    have h₁ := mul_le_mul_of_nonneg_right hw e.Rpos.le
    exact_mod_cast (show 2*(l:ℝ) ≤ q by linarith only [ht,h₁,hlR,e.Rpos])
  have hin := SeamInputs.of_guard (Y₀ := Y₀) hsign h4 hv hψ hX hdef hprojF hrec hF hhalf hu hd hp hlq
    (fun t ht' => hmatch t ht' a r Φ hsea X havg _ (e.sea_band hs hA))
    (fun t ht' E hE => hkin t ht' E (hE.trans (e.inside_margin hs hA hsize).1))
  obtain ⟨ho,ho'⟩ := e.placement_nonempty hs hA hsize hcard hdeep
  have hcharged := hTL hL h4 hd h8 p hp (shellCorners q Y₀) (shellCorners_subset q Y₀)
    ho ho' (trialData_change_mu ha (m₀ d U-η)) hμ hin
  have hclean : ClearRim A (JoinDraw.margin a U) X := by
    intro z hz
    exact ⟨(hvac z).trans (hholes z hz),hdouble _⟩
  exact offer_of_grid hu hw hζ e hs hA hsize hcard hdeep hs₀ hsc hd hqL hp hlR
    ha hW.le hM hprice hBL ht hX havg hclean
    (dense_budget e hs hA hsize hsmall hξ (min_le_right _ _)) hdmean hcharge' hcharged

end OneDrop.Shell.Joining

namespace OneDrop.Results
theorem lemma_2_4 : Shell.lemma_2_4 :=
  Shell.Joining.joined_of_interface Shell.Joining.interface
end OneDrop.Results

#print axioms OneDrop.Shell.Joining.schedule
#print axioms OneDrop.Shell.Joining.interface
#print axioms OneDrop.Results.lemma_2_4
