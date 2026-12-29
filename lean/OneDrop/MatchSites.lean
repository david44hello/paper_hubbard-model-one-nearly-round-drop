-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.ShellBox
public import FromZero.FiniteColors
import all OneDrop.PackRegion

@[expose] public section
noncomputable section

namespace OneDrop.Shell

open HubbardCoexistence HubbardFerro
open HubbardRegion (Lattice)
open HubbardSurface (latSubGraph)
open FixedU (V Offset place)
open FromZero.Circuit (siteModFour)

variable {d : Dim} {A : Finset (Lattice d)} {L M : ℕ}

/-- The site map underlying the orbital map in `finiteRegionalOp`. -/
def wrapSite (A : Finset (Lattice d)) (L : ℕ) (x : ↥A) : V d L :=
  fun i => (x.val i : ZMod L)

/-- The two projections agree even for negative lattice coordinates. -/
theorem siteModFour_wrapSite (hL : 4 ∣ L) (hM : 4 ∣ M) (x : ↥A) :
    siteModFour (d := d) hL (wrapSite A L x) =
      siteModFour (d := d) hM (wrapSite A M x) := by
  funext i
  simp only [siteModFour, wrapSite, map_intCast]

/-- The image used by `pullOp` is the image in `finiteRegionalOp`. -/
theorem wrapSite_image (A : Finset (Lattice d)) (L : ℕ) :
    Finset.univ.image (wrapSite A L) =
      A.image (fun x i => (x i : ZMod L)) := by
  ext y
  unfold wrapSite
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Subtype.exists, exists_prop]

variable [NeZero L]

theorem wrapSite_eq_place (x : ↥A) :
    wrapSite A L x = place (d := d) (L := L) 0 x.val := by
  funext i
  exact (zero_add _).symm

/-- The cut uses exactly the same sites, without a translation. -/
theorem wrapSite_embedded (A : Finset (Lattice d)) (L : ℕ) [NeZero L] :
    Finset.univ.image (wrapSite A L) = Cut.embedded d L (A : Set (Offset d)) := by
  ext y
  simp only [Cut.embedded, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_image, Subtype.exists, exists_prop, Finset.mem_coe, wrapSite_eq_place]

theorem wrapSite_injective (hsize : 2 * padding A + Cut.s₀ d < L) :
    Function.Injective (wrapSite A L) := by
  intro x y he
  rw [wrapSite_eq_place, wrapSite_eq_place] at he
  exact Subtype.ext (Cut.place_inj (fits_of_padding hsize) le_rfl (0 : V d L)
    x.property y.property he)

/-- The clearance excludes additional bonds across the periodic seam. -/
theorem wrapSite_adj_iff (hsize : 2 * padding A + Cut.s₀ d < L) (x y : ↥A) :
    (torusGraph d.toNat L).Adj (wrapSite A L x) (wrapSite A L y) ↔
      (latSubGraph A).Adj x y := by
  rw [wrapSite_eq_place, wrapSite_eq_place]
  refine (Cut.place_adj_iff (fits_of_padding hsize) le_rfl (0 : V d L)
    x.property y.property).trans ?_
  exact ⟨fun h => h.2, fun h => ⟨fun he => h.ne (Subtype.ext he), h⟩⟩

/-- The two induced graphs agree through the common lattice region. -/
theorem wrapSite_adj_iff_wrapSite [NeZero M]
    (hsizeL : 2 * padding A + Cut.s₀ d < L) (hsizeM : 2 * padding A + Cut.s₀ d < M)
    (x y : ↥A) :
    (torusGraph d.toNat L).Adj (wrapSite A L x) (wrapSite A L y) ↔
      (torusGraph d.toNat M).Adj (wrapSite A M x) (wrapSite A M y) :=
  (wrapSite_adj_iff hsizeL x y).trans (wrapSite_adj_iff hsizeM x y).symm

#print axioms wrapSite
#print axioms siteModFour_wrapSite
#print axioms wrapSite_eq_place
#print axioms wrapSite_image
#print axioms wrapSite_embedded
#print axioms wrapSite_injective
#print axioms wrapSite_adj_iff
#print axioms wrapSite_adj_iff_wrapSite

end OneDrop.Shell
