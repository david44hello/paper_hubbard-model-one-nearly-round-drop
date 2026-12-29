-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.DrawPrice

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OneDrop.CollarSample

open WeakExchange WeakExchange.TruncatedPair HubbardCoexistence HubbardFerro HubbardSurface
open HubbardTexture (sq2)
open scoped BigOperators Matrix ComplexConjugate ComplexOrder

variable {d : Dim} {L : ℕ} [NeZero L]

/- Adapted from WeakExchange.TruncatedPair.toPair_excess_le in
WeakExchange/TruncatedPairCollar.lean (Dave Goel, revision d85a6538, see LICENSE and third_party/NOTICE-N).
Keep the sea mass on Ω_E ⊆ Iᶜ in the bulk estimate. This is essential for
O, where the torus volume can be arbitrarily large at fixed charge. -/

set_option maxHeartbeats 1600000 in
/-- The sea bulk defect is charged only on the side receiving the sea.
Here I is the retained side in Section 15.3, hence Iᶜ is O's sampled interior. -/
theorem toPair_excess_le_local {ι : Type*} {R w : ℝ} {I : Region d L} {ϑ : ℝ → ℝ} {Lϑ : ℝ}
    {S : Sites d L → Sites d L → ℝ} {p : Pair d L}
    (C : CollarDatum (ι := ι) d L R w I ϑ S p)
    (hϑ : IsRadialCutoff ϑ Lϑ) (hS : IsSubMarkovKernel Iᶜ S)
    (W : Window) (μ : ℝ) (hR : 0 < R) :
    let r := C.toPair hϑ hS W μ
    let ρ_sea := ((fermiModes d L W μ).card : ℝ) / (torusSites d L : ℝ)
    r.excess W R μ Finset.univ ≤
      (truncateKeep p C.χ_S C.hχ_S).excess W R μ I +
      exteriorTouchQ W R C.factorTilde Iᶜ -
      R ^ 2 * μ * factorTrace C.factorTilde Iᶜ +
      exchangeDensity d.toNat * (∑ x ∈ C.Ω_E, (1 - (C.ψ x) ^ 2)) / R ^ d.toNat +
      ρ_sea * seaMultiscaleGrad W R C.K_patch C.ψ C.ξ_E C.θ +
      seaBulkDefect d L W R μ * vol d R Iᶜ := by
  intro r ρ_sea
  have hRd_pos : 0 < R ^ d.toNat := pow_pos hR d.toNat
  -- 1. Exact column-combination decomposition of `r.qbar` and `r.localTrace`
  have hqbar_split : r.qbar W R Finset.univ =
      factorQbar W R r C.factorTilde Finset.univ +
        kernelQbar W R r (C.seaDensity W μ) Finset.univ := by
    dsimp only [r]
    rw [pair_qbar_eq_kernelQbar, C.toPair_Γ, kernelQbar_add, ← factorQbar_eq_kernelQbar]
  have htrace_split : r.localTrace Finset.univ =
      factorTrace C.factorTilde I + factorTrace C.factorTilde Iᶜ +
        kernelTrace (C.seaDensity W μ) Finset.univ := by
    dsimp only [r]
    rw [localTrace_eq_kernelTrace, C.toPair_Γ, kernelTrace_add, ← factorTrace_eq_kernelTrace]
    have huniv : factorTrace C.factorTilde Finset.univ =
        factorTrace C.factorTilde I + factorTrace C.factorTilde Iᶜ := by
      unfold factorTrace
      exact (Finset.sum_add_sum_compl I _).symm
    rw [huniv]
  -- 2. Match interior `factorTrace C.factorTilde I` to `(truncateKeep p C.χ_S C.hχ_S).localTrace I`
  have htrace_I : factorTrace C.factorTilde I =
      (truncateKeep p C.χ_S C.hχ_S).localTrace I := by
    rw [localTrace_eq_kernelTrace]
    unfold Pair.Γ
    rw [← factorTrace_eq_kernelTrace]
    unfold factorTrace
    refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun k _ => ?_
    congr 1; funext i
    rw [CollarDatum.factorTilde,
      retainedFactor_apply_of_mem_interior ϑ I S C.χ_S C.φ p hx i k,
      truncateKeep_F_apply]
  -- 3. Disjoint volume decomposition `|r.Ω| = |p.Ω ∩ I| + |Ω_E|`
  have hΩ_card : ((r.Ω ∩ Finset.univ).card : ℝ) =
      (((truncateKeep p C.χ_S C.hχ_S).Ω ∩ I).card : ℝ) + (C.Ω_E.card : ℝ) := by
    dsimp only [r]
    rw [Finset.inter_univ, C.toPair_Ω, truncateKeep_Ω]
    have hdisj : Disjoint (p.Ω ∩ I) C.Ω_E := by
      rw [Finset.disjoint_left]
      intro x hxI hxE
      exact (Finset.mem_compl.mp (C.hΩ_E_sub hxE)) (Finset.mem_inter.mp hxI).2
    exact_mod_cast Finset.card_union_of_disjoint hdisj
  -- 4. Interior/exterior split of `factorQbar W R r C.factorTilde Finset.univ`
  have hqbar_tilde : factorQbar W R r C.factorTilde Finset.univ ≤
      (truncateKeep p C.χ_S C.hχ_S).qbar W R I + exteriorTouchQ W R C.factorTilde Iᶜ :=
    factorQbar_univ_le_interior_add_exterior (C.toPair_preserves hϑ hS W μ) C.χ_S C.hχ_S
      C.factorTilde
      (fun x hx i k => retainedFactor_apply_of_mem_interior ϑ I S C.χ_S C.φ p hx i k) W
  -- 5. Patched Fermi-sea energy bound
  let M := fermiModes d L W μ
  let G := torusSeaR d L M
  have hG : IsRealProjKernel G := fermiModes_isRealProjKernel d L W μ
  have hdiag : ∀ z : Sites d L, G z z = ρ_sea := torusSeaR_diag d L M
  have hsea_trace : kernelTrace (C.seaDensity W μ) Finset.univ =
      ρ_sea * ∑ x : Sites d L, (C.ψ x) ^ 2 := by
    unfold kernelTrace CollarDatum.seaDensity
    calc (∑ x : Sites d L, ∑ i : Fin 2,
          (patchedSeaKernel C.K_patch G (seaModVec C.ψ C.θ C.χ_patch) (x, i) (x, i)).re)
        = ∑ x : Sites d L, (C.ψ x) ^ 2 * ρ_sea := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [patchedSeaKernel_siteTrace C.K_patch G C.ψ C.θ C.χ_patch x
            (C.hθ_part x) (fun k hk => C.hχ_patch_unit k hk x), hdiag x]
      _ = ρ_sea * ∑ x : Sites d L, (C.ψ x) ^ 2 := by
          rw [← Finset.sum_mul, mul_comm]
  have hsea_qbar_le : kernelQbar W R r (C.seaDensity W μ) Finset.univ ≤
      kernelQ W R (C.seaDensity W μ) Finset.univ :=
    kernelQbar_le_kernelQ (C.seaDensity_posSemidef W μ) W R r Finset.univ
  have hsea_q_le : kernelQ W R (C.seaDensity W μ) Finset.univ ≤
      (∑ a : Fin d.toNat, scaleAvg W.n W.s fun t =>
        (R / (t : ℝ)) ^ 2 * (2 * (ρ_sea - G 0 (Pi.single a (t : ZMod L))))) *
          (∑ x : Sites d L, (C.ψ x) ^ 2) +
        ρ_sea * seaMultiscaleGrad W R C.K_patch C.ψ C.ξ_E C.θ := by
    unfold kernelQ seaMultiscaleGrad
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun a _ => ?_
    have hmul_c : ∀ (c : ℝ) (φ : ℕ → ℝ),
        scaleAvg W.n W.s φ * c = scaleAvg W.n W.s (fun t => φ t * c) := by
      intro c φ
      simp_rw [mul_comm _ c]
      exact (scaleAvg_const_mul W.n W.s c φ).symm
    rw [hmul_c, ← scaleAvg_const_mul, ← scaleAvg_add]
    refine scaleAvg_mono_all W.n W.s fun t => ?_
    let s_vec : Sites d L := Pi.single a (t : ZMod L)
    have hshift_psi : (∑ x : Sites d L, ((C.ψ x) ^ 2 + (C.ψ (x + s_vec)) ^ 2)) =
        2 * ∑ x : Sites d L, (C.ψ x) ^ 2 := by
      rw [Finset.sum_add_distrib]
      have heq : (∑ x : Sites d L, (C.ψ (x + s_vec)) ^ 2) = ∑ x : Sites d L, (C.ψ x) ^ 2 :=
        Fintype.sum_equiv (Equiv.addRight s_vec) _ _ (fun _ => rfl)
      rw [heq]; ring
    have hsum_x : (∑ x : Sites d L,
        if x + s_vec ∈ (Finset.univ : Finset (Sites d L)) then
          ∑ i : Fin 2, (diffGram (C.seaDensity W μ) x (x + s_vec) i i).re
        else 0) ≤
        2 * (ρ_sea - G 0 s_vec) * (∑ x : Sites d L, (C.ψ x) ^ 2) +
          ρ_sea * ∑ x : Sites d L,
            ((C.ψ (x + s_vec) - C.ψ x) ^ 2 +
              (1 / 6 : ℝ) * (C.ψ x ^ 2 + C.ψ (x + s_vec) ^ 2) *
                (∑ b : Fin 3, (blochVec (C.ξ_E (x + s_vec)) b - blochVec (C.ξ_E x) b) ^ 2) +
              (1 / 2 : ℝ) * (C.ψ x ^ 2 + C.ψ (x + s_vec) ^ 2) *
                (∑ k ∈ C.K_patch, (C.θ k (x + s_vec) - C.θ k x) ^ 2)) := by
      calc (∑ x : Sites d L,
            if x + s_vec ∈ (Finset.univ : Finset (Sites d L)) then
              ∑ i : Fin 2, (diffGram (C.seaDensity W μ) x (x + s_vec) i i).re
            else 0)
          ≤ ∑ x : Sites d L,
              (((C.ψ x) ^ 2 + (C.ψ (x + s_vec)) ^ 2) * (ρ_sea - G 0 s_vec) +
                ρ_sea * ((C.ψ (x + s_vec) - C.ψ x) ^ 2 +
                  (1 / 6 : ℝ) * (C.ψ x ^ 2 + C.ψ (x + s_vec) ^ 2) *
                    (∑ b : Fin 3, (blochVec (C.ξ_E (x + s_vec)) b - blochVec (C.ξ_E x) b) ^ 2) +
                  (1 / 2 : ℝ) * (C.ψ x ^ 2 + C.ψ (x + s_vec) ^ 2) *
                    (∑ k ∈ C.K_patch, (C.θ k (x + s_vec) - C.θ k x) ^ 2))) := by
            refine Finset.sum_le_sum fun x _ => ?_
            rw [ite_eq_left (Finset.mem_univ _)]
            have hdt : (∑ i : Fin 2, (diffGram (C.seaDensity W μ) x (x + s_vec) i i).re) =
                ∑ k ∈ C.K_patch, ∑ z : Sites d L,
                  sq2 ((G (x + s_vec) z : ℂ) • seaModVec C.ψ C.θ C.χ_patch k (x + s_vec) -
                    (G x z : ℂ) • seaModVec C.ψ C.θ C.χ_patch k x) :=
              patchedSeaKernel_diff_trace C.K_patch hG (seaModVec C.ψ C.θ C.χ_patch) x (x + s_vec)
            rw [hdt]
            have hxy : G x (x + s_vec) = G 0 s_vec := by
              have h1 := torusSeaR_translate d L M 0 s_vec x
              simpa only [G, zero_add, add_comm s_vec x] using h1
            have hbd := lattice_sea_modulated_bound C.K_patch hG hdiag C.ψ C.θ C.χ_patch
              (fun z => blochVec (C.ξ_E z)) (show (0 : ℝ) ≤ 1 / 3 by norm_num)
              C.hθ_part C.hχ_patch_unit C.hχ_patch_lip x (x + s_vec)
            rw [hxy] at hbd
            exact hbd.trans (le_of_eq (by ring))
        _ = 2 * (ρ_sea - G 0 s_vec) * (∑ x : Sites d L, (C.ψ x) ^ 2) +
              ρ_sea * ∑ x : Sites d L,
                ((C.ψ (x + s_vec) - C.ψ x) ^ 2 +
                  (1 / 6 : ℝ) * (C.ψ x ^ 2 + C.ψ (x + s_vec) ^ 2) *
                    (∑ b : Fin 3, (blochVec (C.ξ_E (x + s_vec)) b - blochVec (C.ξ_E x) b) ^ 2) +
                  (1 / 2 : ℝ) * (C.ψ x ^ 2 + C.ψ (x + s_vec) ^ 2) *
                    (∑ k ∈ C.K_patch, (C.θ k (x + s_vec) - C.θ k x) ^ 2)) := by
            rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hshift_psi]
            ring
    have hm := mul_le_mul_of_nonneg_left hsum_x (sq_nonneg (R / (t : ℝ)))
    refine hm.trans (le_of_eq ?_)
    ring
  -- 6. Combine sea bulk identity with exterior exchange volume `a |Ω_E| / R^d`
  have hbulk := torusSeaR_fermiModes_bulk d L W R μ
  have hψ_sum_Ω : (∑ x : Sites d L, (C.ψ x) ^ 2) = ∑ x ∈ C.Ω_E, (C.ψ x) ^ 2 := by
    refine (Finset.sum_subset (Finset.subset_univ C.Ω_E) fun x _ hx => ?_).symm
    have h0 : C.ψ x = 0 := by
      by_contra hne
      exact hx (C.hψ_supp x hne)
    simp [h0]
  have hψ_sum_le : (∑ x ∈ C.Ω_E, (C.ψ x) ^ 2) ≤ ((Iᶜ : Region d L).card : ℝ) := by
    calc (∑ x ∈ C.Ω_E, (C.ψ x) ^ 2)
        ≤ ∑ _x ∈ C.Ω_E, (1 : ℝ) := by
          refine Finset.sum_le_sum fun x hx => ?_
          have h := C.hpart_le x (C.hΩ_E_sub hx)
          nlinarith [sq_nonneg (C.φ x)]
      _ = (C.Ω_E.card : ℝ) := by simp
      _ ≤ ((Iᶜ : Region d L).card : ℝ) := by
          exact_mod_cast Finset.card_le_card C.hΩ_E_sub
  let e_tor := R ^ 2 * (∑ k : Sites d L, negPartE d W.n W.s μ (Pair.frequency d L k)) /
    (torusSites d L : ℝ)
  have hsea_vol :
      ((∑ a : Fin d.toNat, scaleAvg W.n W.s fun t =>
        (R / (t : ℝ)) ^ 2 * (2 * (ρ_sea - G 0 (Pi.single a (t : ZMod L))))) - R ^ 2 * μ * ρ_sea) *
          (∑ x : Sites d L, (C.ψ x) ^ 2) +
        exchangeDensity d.toNat * (C.Ω_E.card : ℝ) / R ^ d.toNat ≤
      exchangeDensity d.toNat * (∑ x ∈ C.Ω_E, (1 - (C.ψ x) ^ 2)) / R ^ d.toNat +
        seaBulkDefect d L W R μ * vol d R Iᶜ := by
    have hbulk_eq :
        ((∑ a : Fin d.toNat, scaleAvg W.n W.s fun t =>
          (R / (t : ℝ)) ^ 2 * (2 * (ρ_sea - G 0 (Pi.single a (t : ZMod L))))) -
            R ^ 2 * μ * ρ_sea) = -e_tor := by
      simpa only [M, G, ρ_sea, e_tor, neg_div, neg_mul] using hbulk
    rw [hbulk_eq, hψ_sum_Ω]
    have hΩ_ones : (C.Ω_E.card : ℝ) = ∑ _x ∈ C.Ω_E, (1 : ℝ) := by simp
    have hsplit_vol :
        -e_tor * (∑ x ∈ C.Ω_E, (C.ψ x) ^ 2) +
          exchangeDensity d.toNat * (C.Ω_E.card : ℝ) / R ^ d.toNat =
        exchangeDensity d.toNat * (∑ x ∈ C.Ω_E, (1 - (C.ψ x) ^ 2)) / R ^ d.toNat +
          ((exchangeDensity d.toNat - R ^ d.toNat * e_tor) / R ^ d.toNat) *
            (∑ x ∈ C.Ω_E, (C.ψ x) ^ 2) := by
      rw [hΩ_ones, Finset.sum_sub_distrib, ← hΩ_ones]
      field_simp [hRd_pos.ne']
      ring
    rw [hsplit_vol]
    refine add_le_add le_rfl ?_
    have habs : (exchangeDensity d.toNat - R ^ d.toNat * e_tor) / R ^ d.toNat ≤
        seaBulkDefect d L W R μ / R ^ d.toNat :=
      div_le_div_of_nonneg_right (le_abs_self _) hRd_pos.le
    have hψ_nn : 0 ≤ ∑ x ∈ C.Ω_E, (C.ψ x) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    calc ((exchangeDensity d.toNat - R ^ d.toNat * e_tor) / R ^ d.toNat) *
            (∑ x ∈ C.Ω_E, (C.ψ x) ^ 2)
        ≤ (seaBulkDefect d L W R μ / R ^ d.toNat) * (∑ x ∈ C.Ω_E, (C.ψ x) ^ 2) :=
          mul_le_mul_of_nonneg_right habs hψ_nn
      _ ≤ (seaBulkDefect d L W R μ / R ^ d.toNat) * ((Iᶜ : Region d L).card : ℝ) :=
          mul_le_mul_of_nonneg_left hψ_sum_le
            (div_nonneg (abs_nonneg _) hRd_pos.le)
      _ = seaBulkDefect d L W R μ * vol d R Iᶜ := by
          unfold vol
          ring
  -- 7. Assemble `r.excess W R μ Finset.univ`
  have h_rearrange :
      r.excess W R μ Finset.univ =
        (truncateKeep p C.χ_S C.hχ_S).excess W R μ I +
        (factorQbar W R r C.factorTilde Finset.univ - (truncateKeep p C.χ_S C.hχ_S).qbar W R I) -
        R ^ 2 * μ * factorTrace C.factorTilde Iᶜ +
        (kernelQbar W R r (C.seaDensity W μ) Finset.univ -
          R ^ 2 * μ * (ρ_sea * ∑ x : Sites d L, (C.ψ x) ^ 2) +
          exchangeDensity d.toNat * (C.Ω_E.card : ℝ) / R ^ d.toNat) := by
    unfold Pair.excess
    rw [hqbar_split, htrace_split, htrace_I, hsea_trace, hΩ_card]
    ring
  rw [h_rearrange]
  have hsea_comb :
      kernelQbar W R r (C.seaDensity W μ) Finset.univ -
          R ^ 2 * μ * (ρ_sea * ∑ x : Sites d L, (C.ψ x) ^ 2) +
          exchangeDensity d.toNat * (C.Ω_E.card : ℝ) / R ^ d.toNat ≤
        exchangeDensity d.toNat * (∑ x ∈ C.Ω_E, (1 - (C.ψ x) ^ 2)) / R ^ d.toNat +
          ρ_sea * seaMultiscaleGrad W R C.K_patch C.ψ C.ξ_E C.θ +
          seaBulkDefect d L W R μ * vol d R Iᶜ := by
    have h1 := hsea_qbar_le.trans hsea_q_le
    have h2 :
        ((∑ a : Fin d.toNat, scaleAvg W.n W.s fun t =>
          (R / (t : ℝ)) ^ 2 * (2 * (ρ_sea - G 0 (Pi.single a (t : ZMod L))))) *
            (∑ x : Sites d L, (C.ψ x) ^ 2)) -
          R ^ 2 * μ * (ρ_sea * ∑ x : Sites d L, (C.ψ x) ^ 2) =
        ((∑ a : Fin d.toNat, scaleAvg W.n W.s fun t =>
          (R / (t : ℝ)) ^ 2 * (2 * (ρ_sea - G 0 (Pi.single a (t : ZMod L))))) -
            R ^ 2 * μ * ρ_sea) *
          (∑ x : Sites d L, (C.ψ x) ^ 2) := by ring
    linarith [h1, h2, hsea_vol]
  linarith [hqbar_tilde, hsea_comb]

#print axioms toPair_excess_le_local

end OneDrop.CollarSample
