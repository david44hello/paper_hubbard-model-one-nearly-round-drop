-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.PhysicalLimit
public import OneDrop.NeutralEnergy
public import OneDrop.DenseShift
public import OneDrop.DenseTrial
public import FromZero.TiltedFloor
public import FromZero.PatchFloor

@[expose] public section
noncomputable section
namespace OneDrop.Clearing

open Filter Topology HubbardCoexistence HubbardFerro FixedU
open OneDrop.Torus
open OneDrop.Dense (density press)
open ExactHubbard (Ensemble volume)
open FromZero (Applies Potential Setup)
open scoped Classical

variable {d : Dim} {U ε : ℝ} {M n : ℕ} [NeZero M]

/-! ## The thermodynamic comparison after periodic replication in Lemma 2.6 -/

/-- A sequence of bad sectors at arbitrarily large sides would have a
convergent density subsequence. Both energies then have the same limit. -/
private lemma uniform_hub (d : Dim) (hu : 0 < U) (hε : 0 < ε) :
    ∀ᶠ M : ℕ in atTop, IsEvenTorusSize M → ∀ k ≤ torusSites d M,
      |hubExcess d U M k - hubEnergy d U (holeDensity d M k)| ≤ ε := by
  by_contra hc
  have bad (j : ℕ) : ∃ M k : ℕ, j + 1 ≤ M ∧ IsEvenTorusSize M ∧ k ≤ torusSites d M ∧
      ε < |hubExcess d U M k - hubEnergy d U (holeDensity d M k)| := by
    by_contra hn
    apply hc
    filter_upwards [eventually_ge_atTop (j + 1)] with M hM hev k hk
    exact le_of_not_gt fun h => hn ⟨M, k, hM, hev, hk, h⟩
  choose L k hL hev hk hbad using bad
  let x (j : ℕ) := holeDensity d (L j) (k j)
  have hx (j : ℕ) : x j ∈ Set.Icc (0 : ℝ) 1 := by
    let _ : NeZero (L j) := ⟨by have := hL j; omega⟩
    exact holeDensity_mem_Icc d (hk j)
  obtain ⟨y, hy, φ, hφ, hlim⟩ := isCompact_Icc.tendsto_subseq hx
  have htop : Tendsto (fun j => L (φ j)) atTop atTop :=
    tendsto_atTop_mono (fun j => (show j ≤ φ j from hφ.le_apply).trans
      ((Nat.le_succ _).trans (hL (φ j)))) tendsto_id
  have he := thermoH d U hu y hy (fun j => L (φ j)) (fun j => k (φ j))
    (fun j => ⟨hev (φ j), hk (φ j)⟩) htop hlim
  have hw : Tendsto (x ∘ φ) atTop (𝓝[Set.Icc (0 : ℝ) 1] y) :=
    tendsto_nhdsWithin_iff.mpr ⟨hlim, Eventually.of_forall fun j => hx (φ j)⟩
  have hf := ((thermodynamicH d hu).2.2.1 y hy).tendsto.comp hw
  have hle := ge_of_tendsto (he.sub hf).abs (Eventually.of_forall fun j => (hbad (φ j)).le)
  rw [sub_self, abs_zero] at hle
  exact hε.not_ge hle

/-- The finite charge density lies in the full signed physical interval. -/
theorem signed_density_mem (hu : 0 < U) (hn : n ≤ 2 * torusSites d M) :
    density d U M n ∈ Steep.domain d U := by
  have hv := FromZero.volume_pos d M hu
  have hr := pow_pos (HubbardSurface.polaronR_pos d hu) d.toNat
  have hn' : (n : ℝ) ≤ 2 * (torusSites d M : ℝ) := by exact_mod_cast hn
  rw [Steep.domain, Set.mem_Icc, density, le_div_iff₀ hv, div_le_iff₀ hv, neg_mul,
    volume, mul_div_cancel₀ _ hr.ne', signedCharge]
  exact ⟨by linarith only [hn'], sub_le_self _ (Nat.cast_nonneg n)⟩

/-- Separate the finite half-filled reference from the bulk reference. -/
private lemma cost_split (d : Dim) (U : ℝ) (M n : ℕ) [NeZero M] :
    Dense.cost d U M n = Steep.signedEnergy d U M n - scaledSlope d U * density d U M n +
      polaronR d U ^ (d.toNat + 2) * (rawHub d U M 0 - rawE d U 0) := by
  have hzero : undopedValue d U M / volume d U M =
      polaronR d U ^ (d.toNat + 2) * (rawHub d U M 0 - rawE d U 0) := by
    have hN := (torusSites_pos_real d (L := M)).ne'
    rw [undopedValue_eq_rawHub, volume, div_div_eq_mul_div, pow_add]
    field_simp
  rw [← hzero]
  simp only [Dense.cost, undopedValue, sectorValue, Steep.signedEnergy, Steep.minimum,
    OneDrop.hamiltonian, density, signedCharge, Steep.volume, volume]
  ring

/-- Uniform two-sided control at the actual density of every signed sector.
The particle-hole correction in the physical energy cancels exactly. -/
theorem sectorValue_uniform (d : Dim) (hu : 0 < U) (hε : 0 < ε) :
    ∀ᶠ M : ℕ in atTop, ∀ [NeZero M], IsEvenTorusSize M → ∀ n ≤ 2 * torusSites d M,
      |Dense.cost d U M n - (Steep.physical d U (density d U M n) -
        scaledSlope d U * density d U M n)| ≤ ε := by
  let G := polaronR d U ^ (d.toNat + 2)
  have hg : 0 < G := pow_pos (HubbardSurface.polaronR_pos d hu) _
  have hδ := half_pos (div_pos hε hg)
  filter_upwards [uniform_hub d hu hδ, FromZero.bulk_zero_limit d hu hδ] with M hc hb
  intro inst hev n hn
  obtain ⟨k, hk, hd, he⟩ := Steep.absolute_charge hu hev hn
  change holeDensity d M k = |density d U M n| / polaronR d U ^ d.toNat at hd
  change Steep.signedEnergy d U M n = G * hubExcess d U M k +
    polaronR d U ^ 2 * (U - 4 * d.toReal) * max (-density d U M n) 0 at he
  have hid : Dense.cost d U M n - (Steep.physical d U (density d U M n) -
      scaledSlope d U * density d U M n) =
      G * ((hubExcess d U M k - hubEnergy d U (holeDensity d M k)) +
        (rawHub d U M 0 - rawE d U 0)) := by
    rw [cost_split, he, Steep.physical, hd]
    unfold G
    ring
  rw [hid, abs_mul, abs_of_pos hg, ← le_div_iff₀' hg]
  exact (abs_add_le _ _).trans ((add_le_add (hc hev k hk) (hb hev)).trans_eq (add_halves _))

/-- Minimize the tilted Hamiltonian on the whole Fock space using a
common bound on the electron sectors. -/
private lemma press_of_sectors {D : Setup} {Z : Potential d M} {μ b : ℝ}
    (hu : 0 < U) (ha : Applies D U Z)
    (h : ∀ n ≤ 2 * torusSites d M,
      (μ - scaledSlope d U) * density d U M n - Dense.cost d U M n ≤ b) :
    press Z U μ ≤ b := by
  have hr := pow_pos (HubbardSurface.polaronR_pos d hu) 2
  have hv := FromZero.volume_pos d M hu
  rw [press, div_le_iff₀ hv, neg_le, ← div_le_iff₀' hr, le_sub_iff_add_le]
  refine FromZero.le_groundEnergy_tilted_of_electronSectors ha ?_
  intro n hn ψ hψ h1
  let g := FromZero.Patch.pureState (d := d) ψ h1
  have hs : ∀ i, g.v i ∈ electronSector (V d M × Fin 2) n := fun _ => hψ
  obtain ⟨Y, hy⟩ := ha.2.2.2
  have ht := sectorValue_le_torusEnergy hu hy hn hs
  have hf := h n hn
  rw [density, Dense.cost, ← mul_div_assoc, ← sub_div, div_le_iff₀ hv] at hf
  rw [← le_sub_iff_add_le, div_le_iff₀' hr, ← FromZero.Patch.pure_avg (d := d) h1,
    Dense.tilted_energy_eq_torusEnergy_sub hu hs]
  linarith only [hf, ht]

/-- One side threshold works for every supporting affine minorant
and every applicable potential. The pressure convention is μ x − p. -/
theorem press_le_of_support (d : Dim) (hu : 0 < U) (hε : 0 < ε) :
    ∀ᶠ M : ℕ in atTop, ∀ [NeZero M], IsEvenTorusSize M →
      ∀ μ p : ℝ, (∀ x ∈ Steep.domain d U, μ * x - p ≤ Steep.physical d U x) →
      ∀ D : Setup, ∀ Z : Potential d M, Applies D U Z → press Z U μ ≤ p + ε := by
  filter_upwards [sectorValue_uniform d hu hε] with M hM
  intro inst hev μ p hp D Z ha
  apply press_of_sectors hu ha
  intro n hn
  linarith only [(abs_le.mp (hM hev n hn)).1, hp _ (signed_density_mem hu hn)]

/-- The affine comparison for arbitrary ensembles uses their mean
signed charge, including superpositions of different electron numbers. -/
theorem torusEnergy_affine (d : Dim) (hu : 0 < U) (hε : 0 < ε) :
    ∀ᶠ M : ℕ in atTop, ∀ [NeZero M], IsEvenTorusSize M →
      ∀ μ p : ℝ, (∀ x ∈ Steep.domain d U, μ * x - p ≤ Steep.physical d U x) →
      ∀ D : Setup, ∀ Z : Potential d M, Applies D U Z → ∀ f : Ensemble d M,
        (μ - scaledSlope d U) * f.avg (ExactHubbard.chargeOp (d := d) Finset.univ) -
          (p + ε) * volume d U M ≤ Cut.torusEnergy Z U f := by
  filter_upwards [press_le_of_support d hu hε] with M hM
  intro inst hev μ p hp D Z ha f
  have h := Dense.ensemble_le_press_mul (Z := Z) hu (μ - scaledSlope d U) f
  rw [show scaledSlope d U + (μ - scaledSlope d U) = μ by ring] at h
  exact sub_le_comm.mp (h.trans (mul_le_mul_of_nonneg_right (hM hev μ p hp D Z ha)
    (FromZero.volume_pos d M hu).le))

/-- Lemma 2.6 after tiling, at fixed positive repulsion. The threshold
precedes the setup, the potential and the unrestricted ensemble. -/
theorem torusEnergy_lower (hu : 0 < U)
    (hmin : ∀ x ∈ Steep.domain d U, 0 ≤ Steep.physical d U x - scaledSlope d U * x) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ M : ℕ in atTop, ∀ [NeZero M], IsEvenTorusSize M →
      ∀ D : Setup, ∀ Z : Potential d M, Applies D U Z → ∀ f : Ensemble d M,
        -ε * volume d U M ≤ Cut.torusEnergy Z U f := by
  intro ε hε
  filter_upwards [torusEnergy_affine d hu hε] with M hM
  intro inst hev D Z ha f
  have hs : ∀ x ∈ Steep.domain d U, scaledSlope d U * x - 0 ≤ Steep.physical d U x :=
    fun x hx => by rw [sub_zero]; exact sub_nonneg.mp (hmin x hx)
  simpa only [sub_self, zero_mul, zero_add, zero_sub, neg_mul] using
    hM hev (scaledSlope d U) 0 hs D Z ha f

end OneDrop.Clearing

#print axioms OneDrop.Clearing.signed_density_mem
#print axioms OneDrop.Clearing.sectorValue_uniform
#print axioms OneDrop.Clearing.press_le_of_support
#print axioms OneDrop.Clearing.torusEnergy_affine
#print axioms OneDrop.Clearing.torusEnergy_lower
