-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.MomentLocal
public import OneDrop.SeaWindow
public import ExactHubbard.TwoSides
public import FromZero.FilledSector
import all OneDrop.MomentLocal
import all OneDrop.SeaWindow
import FromZero.FiniteShare
import Mathlib

@[expose] public section
noncomputable section

namespace OneDrop.Shell

open HubbardCoexistence HubbardFerro
open HubbardRegion (Direction Lattice)
open FixedU (V Op LocalOn)
open FixedU.Spin
open ExactHubbard (Ensemble)
open ExactHubbard.Coherent

variable {d : Dim} {L : ℕ} [NeZero L] {f g : Ensemble d L}

/-- Translation preserves the exclusion of double occupations on each branch. -/
theorem moved_projected (t : V d L) (hg : ∀ i, g.v i ∈ projectedSpace (V d L)) :
    ∀ i, (moved g t).v i ∈ projectedSpace (V d L) := by
  intro i X hX
  have hn : ¬ NoDouble (X.map (shiftO (d := d) t).toEmbedding) := by
    intro hd
    apply hX
    intro x hx
    exact hd (t + x) ⟨Finset.mem_map_of_mem _ hx.1, Finset.mem_map_of_mem _ hx.2⟩
  change pull (shiftO (d := d) t) (canonical t) (g.v i) X = 0
  rw [pull_apply, hg i _ hn, mul_zero]

/-- The translated branch has the very same electron number. -/
theorem moved_sector (t : V d L) {i : Fin g.n} {n : ℕ}
    (hi : g.v i ∈ electronSector (V d L × Fin 2) n) :
    (moved g t).v i ∈ electronSector (V d L × Fin 2) n := by
  intro X hX
  change pull (shiftO (d := d) t) (canonical t) (g.v i) X = 0
  rw [pull_apply, hi _ (by rw [Finset.card_map]; exact hX), mul_zero]

theorem moved_definite (t : V d L)
    (hg : ∀ i, FromZero.Patch.Definite (d := d) (g.v i)) :
    ∀ i, FromZero.Patch.Definite (d := d) ((moved g t).v i) := by
  intro i
  obtain ⟨n, hn⟩ := hg i
  exact ⟨n, moved_sector (g := g) t hn⟩

/-- Transport a local test while keeping its compression to the source sites
fixed. The support of the translated test is needed in the product step. -/
private lemma transport_pullOp {X : Type} [Fintype X] [DecidableEq X]
    (t : V d L) {i j : X → V d L} (hi : Function.Injective i) (hj : Function.Injective j)
    (hij : ∀ x, t + i x = j x) {T : Op d L} (hT : LocalOn (Finset.univ.image i) T) :
    ∃ Q : Op d L, LocalOn (Finset.univ.image j) Q ∧
      Transports (shiftO (d := d) t) (canonical t) T Q ∧
      pullOp (spinMap i) T = pullOp (spinMap j) Q := by
  have hi' := spinMap_injective i hi
  have hj' := spinMap_injective j hj
  have pre (a : V d L × Fin 2) (ha : a.1 ∈ Finset.univ.image i) :
      ∃ x, spinMap i x = a := by
    obtain ⟨x, _, hx⟩ := Finset.mem_image.mp ha
    exact ⟨(x, a.2), Prod.ext hx rfl⟩
  have he (x : X × Fin 2) : shiftO (d := d) t (spinMap i x) = spinMap j x :=
    Prod.ext (hij x.1) rfl
  induction hT with
  | zero => exact ⟨0, .zero, .zero _ _, by rw [pullOp_zero, pullOp_zero]⟩
  | one => exact ⟨1, .one, .one _ _, by rw [pullOp_one _ hi', pullOp_one _ hj']⟩
  | @gen a b ha hb =>
    obtain ⟨x, rfl⟩ := pre a ha
    obtain ⟨y, rfl⟩ := pre b hb
    refine ⟨create (spinMap j x) * annihilate (spinMap j y),
      .gen (Finset.mem_image_of_mem j (Finset.mem_univ x.1))
        (Finset.mem_image_of_mem j (Finset.mem_univ y.1)), ?_, ?_⟩
    · rw [← he, ← he]
      exact transport_bilinear (permute_valid _) _ _
    · rw [pullOp_create_annihilate _ hi', pullOp_create_annihilate _ hj']
  | add _ _ ih₁ ih₂ =>
    obtain ⟨P, hP, hp, ep⟩ := ih₁
    obtain ⟨Q, hQ, hq, eq⟩ := ih₂
    exact ⟨P + Q, hP.add hQ, hp.add hq, by rw [pullOp_add, pullOp_add, ep, eq]⟩
  | sub _ _ ih₁ ih₂ =>
    obtain ⟨P, hP, hp, ep⟩ := ih₁
    obtain ⟨Q, hQ, hq, eq⟩ := ih₂
    exact ⟨P - Q, hP.sub hQ, hp.sub hq, by rw [pullOp_sub, pullOp_sub, ep, eq]⟩
  | neg _ ih =>
    obtain ⟨Q, hQ, hq, eq⟩ := ih
    refine ⟨-Q, hQ.neg, ?_, by rw [pullOp_neg, pullOp_neg, eq]⟩
    simpa only [neg_one_smul] using hq.smul (-1)
  | smul c _ ih =>
    obtain ⟨Q, hQ, hq, eq⟩ := ih
    exact ⟨c • Q, .smul c hQ, hq.smul c, by rw [pullOp_smul, pullOp_smul, eq]⟩
  | mul _ hB ih₁ ih₂ =>
    obtain ⟨P, hP, hp, ep⟩ := ih₁
    obtain ⟨Q, hQ, hq, eq⟩ := ih₂
    refine ⟨P * Q, hP.mul hQ, hp.mul hq, ?_⟩
    rw [pullOp_mul_of_localOn_right i hi _ _ hB,
      pullOp_mul_of_localOn_right j hj _ _ hQ, ep, eq]

variable {Ψ : ElectronOp ↥(window d L)}

/-- The moved ensemble reads the original window at the site translated by
`+t`, so the embedding of the window into the test torus subtracts `t`. -/
theorem moved_window_avg (t : V d L)
    (hg : ∀ T : Op d L, g.avg T = stateExpect (pullOp (spinMap (windowEquiv d L)) T) Ψ)
    {S : Finset (V d L)} {T : Op d L} (hT : LocalOn S T) :
    (moved g t).avg T =
      stateExpect (pullOp (spinMap (fun x => windowEquiv d L x - t)) T) Ψ := by
  let e := (windowEquiv d L).trans (Equiv.subRight t)
  have he (x) : t + e x = windowEquiv d L x := by
    change t + (windowEquiv d L x - t) = _
    rw [add_comm, sub_add_cancel]
  have hs : S ⊆ Finset.univ.image e :=
    fun y _ => Finset.mem_image.mpr ⟨e.symm y, Finset.mem_univ _, e.apply_symm_apply y⟩
  obtain ⟨Q, _, hq, eq⟩ := transport_pullOp (d := d) t e.injective
    (windowEquiv d L).injective he (hT.mono hs)
  rw [FromZero.Patch.moved_avg t g hq, hg, ← eq]
  rfl

variable {a : Parameters d} {r R : ℝ} {p : Direction}
    {A : Finset (Lattice d)} {Φ : ElectronOp ↥A}

/-- Deep wrapped sites and their representatives in the translated window
have the same lattice displacements. This identifies the whole local algebra. -/
theorem SameSea.same_moved_window (hΦ : SameSea a r R p A Φ)
    (hsize : 2 * padding A + Cut.s₀ d < L) (t : V d L)
    (ht : ∀ x : ↥A, reprSite (t + wrapSite A L x) = reprSite t + x.val)
    (hf : ∀ T : Op d L, f.avg T = stateExpect (pullOp (spinMap (wrapSite A L)) T) Φ)
    (hg : ∀ T : Op d L, g.avg T = stateExpect (pullOp (spinMap (windowEquiv d L)) T) Ψ)
    (hΨ : ∀ n : ℕ, ∀ i j : Fin n → ↥(window d L) × Fin 2, moment Ψ i j =
      Matrix.det (Matrix.of fun k l : Fin n =>
        seaCovariance p R (i k).1.val (j l).1.val (i k).2 (j l).2)) :
    ∀ Y : Finset (V d L), (∀ y ∈ Y, ∃ x : ↥A, wrapSite A L x = y ∧
      scaledPoint R x.val ∈ deep a r (a.D + 1)) →
      ExactHubbard.Join.Same Y f (moved g t) := by
  intro Y hY
  choose u hu hdeep using fun y : ↥Y => hY y.val y.property
  let v : ↥Y → ↥(window d L) := fun y => reprWindow (t + y.val)
  let j : ↥(window d L) → V d L := fun x => windowEquiv d L x - t
  have hj : Function.Injective j :=
    ((windowEquiv d L).trans (Equiv.subRight t)).injective
  have hv (y : ↥Y) : j (v y) = y.val := by
    change wrapSite (window d L) L (reprWindow (t + y.val)) - t = y.val
    rw [wrapSite_reprWindow, add_sub_cancel_left]
  have he (y : ↥Y) : (v y).val = reprSite t + (u y).val := by
    change reprSite (t + y.val) = _
    rw [← hu y, ht]
  have hsub (y z : ↥Y) : (u y).val - (u z).val = (v y).val - (v z).val := by
    rw [he, he, add_sub_add_left_eq_sub]
  intro S hS T hT
  rw [hf, moved_window_avg t hg hT]
  refine stateExpect_pullOp_eq_of_moments (wrapSite_injective hsize) hj hu hv ?_ T (hT.mono hS)
  intro n b c
  rw [hΦ.2 n (spinMap u ∘ b) (spinMap u ∘ c) (fun k => ⟨hdeep (b k).1, hdeep (c k).1⟩),
    hΨ n (spinMap v ∘ b) (spinMap v ∘ c)]
  apply congrArg Matrix.det
  ext k l
  exact seaCovariance_of_sub_eq (hsub (b k).1 (c l).1) (b k).2 (c l).2

#print axioms moved_projected
#print axioms moved_sector
#print axioms moved_definite
#print axioms moved_window_avg
#print axioms SameSea.same_moved_window

end OneDrop.Shell
