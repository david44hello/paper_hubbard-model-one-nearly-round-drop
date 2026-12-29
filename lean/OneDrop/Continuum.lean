-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.Passage
public import OneDrop.SeaProof
public import HubbardCoexistence.Phys.CrossoverScalar

@[expose] public section
noncomputable section
namespace OneDrop.Pairs

open Filter Topology MeasureTheory HubbardCoexistence HubbardFerro FixedU
open HubbardRegion (Space)
open RoundDrop (Orbitals surfaceTerm surfaceScale stretch)
open OneDrop.Transfer OneDrop.ScaleTransfer
open scoped Classical InnerProductSpace ENNReal

variable {d : Dim} {L : ℕ} [NeZero L] {A : Trial d L} {f : Vec d L}

lemma Parameters.weaken {P : Parameters} {η ζ : ℝ}
    (hp : P.valid d η) (he : η ≤ ζ) : P.valid d ζ := by
  obtain ⟨hb,hw,hη,hM,h₄,hC,hk,hl,rest⟩ := hp
  exact ⟨hb,hw,hη,hM,⟨h₄.1,h₄.2.trans (mul_le_mul_of_nonneg_left he hb.1.le)⟩,
    hC,hk,⟨hl.1,hl.2.trans he⟩,rest⟩

theorem Experiment.increase {E : Experiment A f} {X ζ C D : ℝ}
    (he : E.continuumBounds X ζ C) (hc : C ≤ D) : E.continuumBounds X ζ D := by
  obtain ⟨u,G,hmean,hh,hprob,hgood⟩ := he
  refine ⟨u,G,hmean,?_,hprob,hgood⟩
  intro s ω ho t
  obtain ⟨hu,hv⟩ := hh s ω ho t
  exact ⟨hu,hv.mono (fun _ h => h.trans hc)⟩

theorem alpha_eq (d : Dim) : alpha₀ d = Transfer.alpha0 d := by
  cases d <;> norm_num [alpha₀,alphaMinus,Transfer.alpha0,thetaVal]

/-- The lattice estimates still required in Proposition 5.2. The
infinitely extended pairs and their errors are the only objects in
the conclusion. D precedes the width, ξ follows the surface coefficient
Cstar, and the final coefficient and window are chosen last. -/
def Opening (d : Dim) : Prop :=
  ∀ C Carea Cpay : ℝ, 0 < C → 0 < Carea → 0 < Cpay →
  ∀ ζ ∈ Set.Ioc (0:ℝ) 1, ∃ η ∈ Set.Ioc (0:ℝ) (ζ/2),
  ∀ P : Parameters, P.valid d η →
  ∃ D ≥ (10:ℝ), ∃ s ≥ P.sMin,
  ∀ B : GridPlan d, ∀ Cstar : ℝ, 0 < Cstar →
  ∃ ξ ∈ Set.Ioc (0:ℝ) 1, ∀ α' ∈ Set.Ico (alpha₀ d) (HubbardRegion.alpha d),
  ∀ H : Windows, H.valid d α' →
  ∀ w : Scales d, OneDrop.Windows.Chosen w →
    w.s = (fun R => (H.test R).s) → (∀ R, w.n = (H.test R).n) →
    (∃ K : ℝ, 0 < K ∧ Transfer.seaEstimate d K w) →
    ∃ R₀ : ℝ, ∃ m : ℕ, ∃ c : ℝ,
    ∀ (L : ℕ) [NeZero L] (A : Trial d L) (f : Vec d L) (E : Experiment A f),
      A.par = P → A.windows = H → A.compatible B s →
      0 < A.U → R₀ ≤ A.R → m ≤ A.h → 1 ≤ A.h →
      admissibleSide L → A.h ≤ torusSites d L → c * stretch d A.h ≤ (L:ℝ)/A.R →
      ∀ X ≤ (surfaceTerm d + 1) * surfaceScale d A.h, E.valid →
      E.pairBounds X η Cstar Carea Cpay →
        ∃ Q : E.Sample → Opened d, E.OpenBounds w Q X η ζ α' ξ D C

set_option maxHeartbeats 650000 in
theorem states_of_opening (pairs : proposition_3_4)
    (transfer : ∀ d, Transfer.proposition_4_1 d)
    (hs : ∀ d, 0 < surfaceTerm d)
    (hpos : ∀ d, ∀ u : Orbitals d, u.IsState → 0 ≤ u.excess)
    (ho : ∀ d, Opening d) : proposition_5_2 := by
  intro d ζ hζ
  obtain ⟨_,C,hC,act⟩ := transfer d
  obtain ⟨Ca,hCa,choose⟩ := pairs d
  obtain ⟨Cp,hCp,select⟩ := choose (surfaceTerm d + 1) (by linarith [hs d])
  obtain ⟨η,hη,setup⟩ := ho d C Ca Cp hC hCa hCp ζ hζ
  obtain ⟨bmax,hbmax,hb⟩ := select η ⟨hη.1,by linarith [hη.2,hζ.2]⟩
  refine ⟨bmax,hbmax,?_⟩
  intro b h
  obtain ⟨P,hPb,hpar,pick⟩ := hb b h
  obtain ⟨D,hD,s,hwidth,prepare⟩ := setup P hpar
  obtain ⟨B,Cstar,hstar,hwork⟩ := pick s hwidth
  obtain ⟨ξ,hξ,bounds⟩ := prepare B Cstar hstar
  obtain ⟨a,ha,C₀,_,htrans⟩ := act ξ hξ D hD
  obtain ⟨α,hα,hm,_⟩ := OneDrop.Windows.common_coefficient (d := d) ha.2
  rw [← alpha_eq] at hm
  refine ⟨P,hPb,Parameters.weaken hpar (by linarith [hη.1,hη.2]),s,hwidth,B,max 1 C₀,
    le_max_left _ _,α,hm,?_⟩
  obtain ⟨H,hH,R₁,hR₁,n,hn,c₁,hc₁,build⟩ := hwork α hm
  have hvalid := hH
  obtain ⟨_,_,k,_,hW,_,hw,_,w,hchosen,hwk,hws⟩ := hvalid
  obtain ⟨e,he,henv⟩ := OneDrop.Windows.exists_envelope w
  obtain ⟨R₂,_,ht⟩ := htrans e he
  obtain ⟨K,hK,hsea⟩ := OneDrop.Results.lemma_5_1 d
  obtain ⟨R₃,m,c₃,openPair⟩ := bounds α hm H hH w hchosen hws
    (fun R => hwk.trans (hW R).2.1.symm) ⟨K,hK,hsea w hchosen hchosen.first_tendsto⟩
  refine ⟨H,hH,max R₁ (max R₂ R₃),hR₁.trans (le_max_left _ _),
    max n m,hn.trans (le_max_left _ _),max c₁ c₃,lt_max_of_lt_left hc₁,?_⟩
  intro U hu hr h hh L inst hL hhN hside
  have hpow := (RoundDrop.stretch_pos d (hn.trans ((le_max_left _ _).trans hh))).le
  obtain ⟨h₁,h₂,h₃⟩ := (show R₁ ≤ polaronR d U ∧ R₂ ≤ polaronR d U ∧ R₃ ≤ polaronR d U by
    simpa only [max_le_iff] using hr)
  obtain ⟨hh₁,hh₂⟩ := max_le_iff.mp hh
  obtain ⟨A,hU,hA,hP,hwin,hcomp,Z,Y,hZ,hY,chain,produce⟩ :=
    build U hu h₁ h hh₁ L hL hhN ((mul_le_mul_of_nonneg_right (le_max_left _ _) hpow).trans hside)
  refine ⟨A,hU,hA,hP,hwin,hcomp,Z,Y,hZ,hY,chain,?_⟩
  intro g hg hnorm X hX
  obtain ⟨E,hE,hpair⟩ := produce g hg hnorm hX
  have hR : A.R = polaronR d U := by rw [Trial.R,hU]
  have hlarge := hn.trans hh₁
  obtain ⟨Q,hQ⟩ := openPair L A (Y g) E hP hwin hcomp (by rwa [hU]) (h₃.trans_eq hR.symm)
    (hh₂.trans_eq hA.symm) (hlarge.trans_eq hA.symm) hL (hA.trans_le hhN)
    (by rw [hR,hA]; exact (mul_le_mul_of_nonneg_right (le_max_right _ _) hpow).trans hside)
    X (by rwa [hA]) hE hpair
  have ht' : TransferAt w A.R α ξ D C C₀ :=
    ht A.R (h₂.trans_eq hR.symm) w (henv _).1 (henv _).2 α hα
  exact ⟨E,hE,Experiment.increase (E.passage (by rw [hR]; exact HubbardSurface.polaronR_pos d hu)
    (hlarge.trans_eq hA.symm) hζ.1 hη.2 (hpos d) ht' hQ) (le_max_right _ _)⟩

end OneDrop.Pairs
#print axioms OneDrop.Pairs.states_of_opening
