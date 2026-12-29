-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.MainClaims
public import OneDrop.Steep
import HubbardCoexistence.Phys.Bridge.Lattice

@[expose] public section
noncomputable section

namespace OneDrop.ScaleGap
open Filter Topology HubbardCoexistence HubbardFerro FixedU
open scoped InnerProductSpace

/-! ## Removing the centering on a physical hole sector

The occupation calculation follows FixedU.Sectors. We use only the lattice
formulas here so the endpoint obstruction remains a typed input. -/

section Centering
open HubbardCoexistence.Phys
variable {d : Dim} {L h : ℕ} [NeZero L]

private lemma local_shift (x : V d L) (ψ : Vec d L) (X : Config d L) :
    ((siteNumber x - 1)^2 : Op d L) ψ X =
      2 * doubleOp x ψ X + (1 - siteOcc X x) * ψ X := by
  rw [onSite_apply, doubleOp, Module.End.mul_apply, create_annihilate_self_apply,
    create_annihilate_self_apply]
  unfold siteOcc IsDefect
  rw [Fin.sum_univ_two]
  by_cases h0 : (x, (0 : Fin 2)) ∈ X <;> by_cases h1 : (x, (1 : Fin 2)) ∈ X <;>
    simp [h0, h1]
  ring

private lemma sum_occupations (X : Config d L) :
    ∑ x : V d L, siteOcc X x = X.card := by
  have h : ∑ p : V d L × Fin 2, (if p ∈ X then (1 : ℂ) else 0) = X.card := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    simp
  rw [Fintype.sum_prod_type] at h
  exact h

private lemma sector_shift (U : ℝ) (hh : h ≤ torusSites d L) {ψ : Vec d L}
    (hp : ψ ∈ sectorH d L h) :
    hubbardOp (torusGraph d.toNat L) U ψ =
      hubbardModelOp (torusGraph d.toNat L) U ψ + ((U / 2 * (h : ℝ) : ℝ) : ℂ) • ψ := by
  have hn : Fintype.card (V d L) = torusSites d L := by simp [V, Site, torusSites]
  ext X
  unfold hubbardOp hubbardModelOp
  simp only [LinearMap.add_apply, LinearMap.smul_apply, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul, end_sum_apply]
  simp_rw [local_shift (d := d)]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_sub_distrib,
    sum_occupations (d := d), Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hn]
  by_cases hX : X.card = torusSites d L - h
  · rw [hX, Nat.cast_sub hh]
    push_cast
    ring
  · rw [hp X hX]
    push_cast
    ring

/-- The common sector has a unit vector. In particular the infima below
are taken over nonempty sets even at the two extreme hole counts. -/
private lemma sector_unit (d : Dim) (L h : ℕ) [NeZero L] :
    ∃ ψ ∈ sectorH d L h, ‖ψ‖ = 1 := by
  have hc : torusSites d L - h ≤ (Finset.univ : Finset (V d L × Fin 2)).card := by
    simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      show Fintype.card (V d L) = torusSites d L by simp [V, Site, torusSites]]
    omega
  obtain ⟨X, -, hX⟩ := Finset.exists_subset_card_eq hc
  refine ⟨EuclideanSpace.single X 1, fun Y hY => ?_, by simp⟩
  have : Y ≠ X := fun he => hY (he ▸ hX)
  simp [this]

/-- Translation of the two variational minima on the same unit sphere. -/
private lemma ground_shift {ι : Type} [Fintype ι] (A B : Module.End ℂ (Fock ι))
    (K : Submodule ℂ (Fock ι)) (c : ℝ) (hne : ∃ ψ ∈ K, ‖ψ‖ = 1)
    (hs : ∀ ψ ∈ K, A ψ = B ψ + (c : ℂ) • ψ) :
    groundEnergy A K = groundEnergy B K + c := by
  let S := Metric.sphere (0 : Fock ι) 1 ∩ (K : Set (Fock ι))
  have hc : IsCompact S := (isCompact_sphere _ _).inter_right K.closed_of_finiteDimensional
  obtain ⟨χ, hχ, hχ1⟩ := hne
  have hn : S.Nonempty := ⟨χ, mem_sphere_zero_iff_norm.mpr hχ1, hχ⟩
  have hb : Continuous (fun ψ => (⟪ψ, B ψ⟫_ℂ).re) :=
    Complex.continuous_re.comp (continuous_id.inner B.continuous_of_finiteDimensional)
  obtain ⟨φ, ⟨hφ1, hφ⟩, hmin⟩ := hc.exists_isMinOn hn hb.continuousOn
  have h1 := mem_sphere_zero_iff_norm.mp hφ1
  have he (ψ : Fock ι) (hp : ψ ∈ K) (hu : ‖ψ‖ = 1) :
      (⟪ψ, A ψ⟫_ℂ).re = (⟪ψ, B ψ⟫_ℂ).re + c := by
    rw [hs ψ hp, inner_add_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hu]
    simp
  have hB : IsLeast {r : ℝ | ∃ ψ ∈ K, ‖ψ‖ = 1 ∧ r = (⟪ψ, B ψ⟫_ℂ).re}
      (⟪φ, B φ⟫_ℂ).re := by
    refine ⟨⟨φ, hφ, h1, rfl⟩, ?_⟩
    rintro _ ⟨ψ, hp, hu, rfl⟩
    exact hmin ⟨mem_sphere_zero_iff_norm.mpr hu, hp⟩
  have hA : IsLeast {r : ℝ | ∃ ψ ∈ K, ‖ψ‖ = 1 ∧ r = (⟪ψ, A ψ⟫_ℂ).re}
      ((⟪φ, B φ⟫_ℂ).re + c) := by
    refine ⟨⟨φ, hφ, h1, (he φ hφ h1).symm⟩, ?_⟩
    rintro _ ⟨ψ, hp, hu, rfl⟩
    rw [he ψ hp hu]
    exact add_le_add_left (hB.2 ⟨ψ, hp, hu, rfl⟩) _
  exact hA.csInf_eq.trans (congrArg (· + c) hB.csInf_eq.symm)

/-- Centering adds exactly U h / 2 at N - h electrons. -/
theorem torusE_eq_minimum (U : ℝ) (hh : h ≤ torusSites d L) :
    torusE d L U h = Steep.minimum d U L (torusSites d L - h) + U / 2 * h :=
  ground_shift _ _ (sectorH d L h) _ (sector_unit d L h) (fun _ => sector_shift U hh)

/-- In the finite excess the charge shift cancels exactly. -/
theorem hubExcess_eq_minimum (U : ℝ) (hh : h ≤ torusSites d L) :
    hubExcess d U L h =
      (Steep.minimum d U L (torusSites d L - h) - Steep.minimum d U L (torusSites d L)
        + 2 * d.toReal * h) / (torusSites d L : ℝ) := by
  rw [hubExcess, dite_eq_right (NeZero.ne L), torusX, HubbardCoexistence.excessX,
    torusE_eq_minimum U hh, torusE_eq_minimum U (Nat.zero_le _), Nat.sub_zero, Nat.cast_zero]
  ring

end Centering


/-! ## The limit on the closed nonnegative density interval -/

variable {d : Dim} {U : ℝ} {E : ℝ → ℝ}

/-- Convert the signed charge in the limit definition to a physical hole count. -/
private lemma finite_bound (hE : Steep.Limit d U E)
    {ρ : ℝ} (hρ : ρ ∈ Steep.domain d U) {ε : ℝ} (hε : 0 < ε) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ᶠ L : ℕ in atTop, IsEvenTorusSize L →
      ∀ h ≤ torusSites d L, |holeDensity d L h * polaronR d U ^ d.toNat - ρ| < τ →
        |polaronR d U ^ (d.toNat + 2) * hubExcess d U L h - E ρ| ≤ ε := by
  obtain ⟨τ, hτ, H⟩ := hE ρ hρ ε hε
  refine ⟨τ, hτ, ?_⟩
  filter_upwards [H] with L hL
  intro hsize h hh hnear
  have : NeZero L := ⟨by have := hsize.1; omega⟩
  specialize hL hsize (torusSites d L - h) (by omega)
  dsimp only at hL
  rw [Nat.cast_sub hh, sub_sub_cancel] at hL
  have hvol : (h : ℝ) / Steep.volume d U L = holeDensity d L h * polaronR d U ^ d.toNat := by
    rw [Steep.volume, holeDensity, div_div_eq_mul_div, div_mul_eq_mul_div]
  rw [hvol] at hL
  have heq : polaronR d U ^ (d.toNat + 2) * hubExcess d U L h =
      polaronR d U ^ 2 * (Steep.minimum d U L (torusSites d L - h)
        - Steep.minimum d U L (torusSites d L) + 2 * d.toReal * h) / Steep.volume d U L := by
    rw [hubExcess_eq_minimum U hh, pow_add, Steep.volume, div_div_eq_mul_div]
    ring
  rw [heq]
  exact hL hnear

/-- Every physical sequence in the sense of FixedU has the unscaled limit
given by E. This does not require an independent convergence theorem. -/
theorem hasLimit_of_limit (hU : 0 < U) (hE : Steep.Limit d U E) :
    FixedU.HasLimit d (hubExcess d U)
      (fun δ => E (δ * polaronR d U ^ d.toNat) / polaronR d U ^ (d.toNat + 2)) := by
  intro δ hδ L h hsize hL hdens
  have hR := HubbardSurface.polaronR_pos d hU
  have hD := pow_pos hR d.toNat
  have hρ : δ * polaronR d U ^ d.toNat ∈ Steep.domain d U :=
    ⟨(neg_nonpos.mpr hD.le).trans (mul_nonneg hδ.1 hD.le), mul_le_of_le_one_left hD.le hδ.2⟩
  have ht : Tendsto (fun i => polaronR d U ^ (d.toNat + 2) * hubExcess d U (L i) (h i))
      atTop (𝓝 (E (δ * polaronR d U ^ d.toNat))) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨τ, hτ, H⟩ := finite_bound hE hρ (half_pos hε)
    have hd := Metric.tendsto_nhds.mp (hdens.mul_const (polaronR d U ^ d.toNat)) τ hτ
    filter_upwards [hL.eventually H, hd] with i hi hi'
    rw [Real.dist_eq] at hi' ⊢
    exact (hi (hsize i).1 (h i) (hsize i).2 hi').trans_lt (half_lt_self hε)
  simpa only [mul_div_cancel_left₀ _ (pow_pos hR (d.toNat + 2)).ne'] using
    ht.div_const (polaronR d U ^ (d.toNat + 2))

open WeakExchange in
/-- The canonical rounded sequence converges, so its limsup agrees with
the physical energy throughout [0,1]. -/
theorem scaled_hubEnergy (hU : 0 < U) (hE : Steep.Limit d U E)
    {δ : ℝ} (hδ : δ ∈ Set.Icc (0 : ℝ) 1) :
    E (δ * polaronR d U ^ d.toNat) = polaronR d U ^ (d.toNat + 2) * hubEnergy d U δ := by
  have he : hubEnergy d U δ =
      E (δ * polaronR d U ^ d.toNat) / polaronR d U ^ (d.toNat + 2) :=
    (hasLimit_of_limit hU hE δ hδ side (rounded d δ)
      (fun n => ⟨side_size n, rounded_le d hδ n⟩) side_top (density_rounded d hδ.1)).limsup_eq
  rw [he, mul_div_cancel₀ _ (pow_pos (HubbardSurface.polaronR_pos d hU) (d.toNat + 2)).ne']

/-- Identification in scaled units, including zero and the empty lattice. -/
theorem eq_hubEnergy (hU : 0 < U) (hE : Steep.Limit d U E)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) (polaronR d U ^ d.toNat)) :
    E x = polaronR d U ^ (d.toNat + 2) * hubEnergy d U (x / polaronR d U ^ d.toNat) := by
  have hD := pow_pos (HubbardSurface.polaronR_pos d hU) d.toNat
  have hδ : x / polaronR d U ^ d.toNat ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hx.1 hD.le, (div_le_one hD).mpr hx.2⟩
  simpa only [div_mul_cancel₀ _ hD.ne'] using scaled_hubEnergy hU hE hδ


/-! ## Transfer of the supercritical obstruction -/

private lemma dim_real (d : Dim) : (d.toNat : ℝ) = d.toReal := by
  cases d <;> norm_num [Dim.toReal, Dim.toNat]

private lemma volume_top (d : Dim) :
    Tendsto (fun U => polaronR d U ^ d.toNat) atTop atTop := by
  have hJ : Tendsto exchangeJ atTop (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.div_atTop tendsto_id, ?_⟩
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with U hU
    exact div_pos (by norm_num) hU
  have hn : -(1 : ℝ) / (d.toReal + 2) < 0 := by cases d <;> norm_num [Dim.toReal]
  have hR : Tendsto (polaronR d) atTop atTop :=
    (tendsto_rpow_neg_nhdsGT_zero hn).comp hJ
  exact (tendsto_pow_atTop (by cases d <;> decide : d.toNat ≠ 0)).comp hR

theorem scale_exchange (d : Dim) (hU : 0 < U) :
    polaronR d U ^ (d.toNat + 2) * exchangeJ U = 1 := by
  have hJ : 0 < exchangeJ U := div_pos (by norm_num) hU
  have he : -(1 : ℝ) / (d.toReal + 2) * (d.toReal + 2) = -1 := by
    cases d <;> norm_num [Dim.toReal]
  rw [polaronR, ← Real.rpow_natCast, Nat.cast_add, Nat.cast_ofNat, dim_real,
    ← Real.rpow_mul hJ.le, he, Real.rpow_neg_one, inv_mul_cancel₀ hJ.ne']

/-- The input to the convexity argument for (2.4). A single positive gap
works against every scaled slope for all sufficiently large U. -/
theorem scaled_gap {d : Dim} (hl : FixedU.EndpointLaw d) {t : ℝ} (ht : rhoStarConst d < t) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ U : ℝ in atTop, t ≤ polaronR d U ^ d.toNat ∧
      ∀ E, OneDrop.Steep.Limit d U E → ∀ m : ℝ,
        ∃ x ∈ Set.Icc (0 : ℝ) t, b ≤ |E x - m*x| := by
  obtain ⟨b, hb, H⟩ := hl t ht
  refine ⟨b, hb, ?_⟩
  filter_upwards [H, (volume_top d).eventually_ge_atTop t, eventually_gt_atTop (0 : ℝ)]
    with U hgap htU hU
  refine ⟨htU, ?_⟩
  intro E hE m
  have hR := HubbardSurface.polaronR_pos d hU
  have hD := pow_pos hR d.toNat
  have hS := pow_pos hR (d.toNat + 2)
  obtain ⟨δ, hδ, hbound⟩ := hgap (m / polaronR d U ^ 2)
  rw [Real.rpow_neg hR.le, ← dim_real d, Real.rpow_natCast, ← div_eq_mul_inv] at hδ
  have hphys : δ ∈ Set.Icc (0 : ℝ) 1 := ⟨hδ.1, hδ.2.trans ((div_le_one hD).mpr htU)⟩
  refine ⟨δ * polaronR d U ^ d.toNat, ⟨mul_nonneg hδ.1 hD.le, (le_div_iff₀ hD).mp hδ.2⟩, ?_⟩
  have hs : polaronR d U ^ (d.toNat + 2) * (m / polaronR d U ^ 2 * δ) =
      m * (δ * polaronR d U ^ d.toNat) := by
    rw [pow_add, mul_assoc, ← mul_assoc (polaronR d U ^ 2), mul_div_cancel₀ _ (pow_pos hR 2).ne']
    ring
  calc
    b = polaronR d U ^ (d.toNat + 2) * (b * exchangeJ U) := by
      rw [mul_left_comm, scale_exchange d hU, mul_one]
    _ ≤ polaronR d U ^ (d.toNat + 2) * |hubEnergy d U δ - m / polaronR d U ^ 2 * δ| :=
      mul_le_mul_of_nonneg_left hbound hS.le
    _ = |E (δ * polaronR d U ^ d.toNat) - m * (δ * polaronR d U ^ d.toNat)| := by
      rw [← abs_of_pos hS, ← abs_mul, mul_sub, hs, scaled_hubEnergy hU hE hphys]

end OneDrop.ScaleGap

#print axioms OneDrop.ScaleGap.torusE_eq_minimum
#print axioms OneDrop.ScaleGap.hubExcess_eq_minimum
#print axioms OneDrop.ScaleGap.hasLimit_of_limit
#print axioms OneDrop.ScaleGap.scaled_hubEnergy
#print axioms OneDrop.ScaleGap.eq_hubEnergy
#print axioms OneDrop.ScaleGap.scale_exchange
#print axioms OneDrop.ScaleGap.scaled_gap
