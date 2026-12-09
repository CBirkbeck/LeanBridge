import LeanBridge.ForMathlib.NumberTheory.LocalField.RamificationPolynomial

/-!
# Heiermann's indices of inseparability do not depend on the uniformiser

Let `L / K` be a finite extension of `p`-adic fields, `K'` its maximal unramified subextension,
`n = [L : K'] = u p ^ ν` with `p ∤ u`, and `π` a uniformiser of `L` with minimal polynomial
`f = X ^ n + c_{n - 1} X ^ (n - 1) + ⋯ + c_0` over `K'`. Heiermann's indices of inseparability
(LMFDB `lf.indices_of_inseparability`) are
`i_j = min_{j ≤ j' ≤ ν} (i_{j'} ^ π + (j' - j) e_L)`, for
`i_{j'} ^ π = min {n v_{K'}(c_h) + h - n : 0 ≤ h < n, v̄_p(h) ≤ j'}`
(`IsNonarchimedeanLocalField.inseparabilityIndex`). This file proves Heiermann's theorem that `i_j`
does not depend on `π`, for every `j`, and the chain `0 = i_ν < i_{ν - 1} ≤ ⋯ ≤ i_0`.

The proof goes through the ramification polynomial `ρ(x) = π ^ (-n) f(π x + π)`: for `j ≤ ν`, the
minimum defining `i_j` is the least valuation `min_{1 ≤ t ≤ p ^ j} v_L(ρ_t)` of the coefficients
`ρ_1, …, ρ_{p ^ j}`. The terms of `π ^ n ρ_t = ∑_h binom(h, t) c_h π ^ h` have distinct valuations,
so `v_L(π ^ n ρ_t)` is the least of them, and the binomial coefficients `binom(h, p ^ ℓ)` have the
valuations `v_p(h) - ℓ`, which turns the minimum over `t` into the minimum over `j'` and `h`. The
least valuation of `ρ_1, …, ρ_N` does not depend on the uniformiser: if `π' = π u`, with
`u = V(π)` for a polynomial `V` over `𝒪_{K'}`, then the minimal polynomial `f'` of `π'` satisfies
`f'(X V(X)) = f(X) H(X)`, with `H(0)` a unit since `f` and `f'` are Eisenstein. Substituting
`X = π + π x` gives `π ^ n ρ'(Ω(x)) = π ^ n ρ(x) H(π + π x)` with `Ω(0) = 0`, so that, by induction
on `t`, a power of `π` dividing `ρ'_1, …, ρ'_N` divides `ρ_1, …, ρ_N`. Since `i_j` does not depend
on `π`, it bounds `i_j ^ π` and each of the terms `n v_{K'}(c_h) + h - n` defining it, for every
uniformiser `π`.

## Main results

* `IsNonarchimedeanLocalField.dvd_coeff_of_comp_eq_mul`: the divisibility of the first
  coefficients is preserved by such a factorisation.
* `IsNonarchimedeanLocalField.inf_addVal_coeff_mongeShift_eq`: the least valuation of the first
  coefficients of `f(π + π x)` does not depend on the uniformiser `π`.
* `IsNonarchimedeanLocalField.inf_inf_eq_inf_addVal_coeff_mongeShift`: the minimum defining the
  index of inseparability is the least valuation of the coefficients of `f(π + π x)` of degree
  at most `p ^ j`.
* `IsNonarchimedeanLocalField.inf_addValuation_coeff_ramificationPolynomial_eq` (LMFDB
  `lf.indices_of_inseparability`): the least valuation of `ρ_1, …, ρ_N` does not depend on the
  uniformiser.
* `IsNonarchimedeanLocalField.inf_inf_eq_inf_addValuation_coeff`: the minimum defining the index
  of inseparability is the least valuation of `ρ_1, …, ρ_{p ^ j}`.
* `IsNonarchimedeanLocalField.inseparabilityIndex_eq_inf_addValuation_coeff` (LMFDB
  `lf.indices_of_inseparability`): `i_j = min_{1 ≤ t ≤ p ^ j} v_L(ρ_t)` for every uniformiser.
* `IsNonarchimedeanLocalField.inseparabilityIndex_eq_inf_inseparabilityIndexOf` (Heiermann's
  theorem, LMFDB `lf.indices_of_inseparability`): `i_j` does not depend on the uniformiser.
* `IsNonarchimedeanLocalField.inseparabilityIndex_padicValNat`,
  `IsNonarchimedeanLocalField.inseparabilityIndex_pos` and
  `IsNonarchimedeanLocalField.antitoneOn_inseparabilityIndex` (LMFDB
  `lf.indices_of_inseparability`): `0 = i_ν < i_{ν - 1} ≤ ⋯ ≤ i_0`.
* `IsNonarchimedeanLocalField.inseparabilityIndex_le_inseparabilityIndexOf` and
  `IsNonarchimedeanLocalField.inseparabilityIndex_le_nsmul_addValuation_coeff_add` (LMFDB
  `lf.indices_of_inseparability`): `i_j ≤ i_j ^ π` for every uniformiser `π`, so `i_j` bounds the
  valuations of the coefficients of the minimal polynomial of `π`.

## References

* V. Heiermann, *De nouveaux invariants numériques pour les extensions totalement ramifiées de
  corps locaux*, J. Number Theory 59 (1996), 159–202.
-/

open Finset IntermediateField IsDiscreteValuationRing Polynomial TauCeti ValuativeRel

attribute [local instance] finiteIntermediateFieldValuativeRel finiteIntermediateFieldTopology
  finiteIntermediateField_isNonarchimedeanLocalField finiteIntermediateField_valuativeExtension

namespace IsNonarchimedeanLocalField

open HerbrandInvariant

variable {T R S : Type*} [CommRing T] [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [CommRing S] [IsDomain S] [IsDiscreteValuationRing S] [Algebra R S] {c : T} {P Q Ω H : T[X]}
  {g : R[X]} {π : S} {p e₀ i j t N : ℕ} {K F L : Type*} [Field K] [ValuativeRel K]
  [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Field F] [ValuativeRel F]
  [TopologicalSpace F] [IsNonarchimedeanLocalField F] [Field L] [ValuativeRel L]
  [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra K F] [Algebra K L]
  [ValuativeExtension K L] [Algebra F L] [ValuativeExtension F L] {ϖ ϖ' : 𝒪[L]}

lemma dvd_coeff_comp (hΩ : X ∣ Ω) (ht : t ≠ 0) (hP : ∀ s ∈ Icc 1 t, c ∣ P.coeff s) :
    c ∣ (P.comp Ω).coeff t := by
  rw [comp_eq_sum_left, Polynomial.sum_def, finsetSum_coeff]
  refine dvd_sum fun s _ ↦ ?_
  rw [coeff_C_mul]
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · rw [pow_zero, coeff_one, ite_eq_right ht, mul_zero]
    exact dvd_zero c
  rcases le_or_gt s t with hst | hst
  · exact (hP s (mem_Icc.mpr ⟨hs, hst⟩)).mul_right _
  · rw [X_pow_dvd_iff.mp (pow_dvd_pow_of_dvd hΩ s) t hst, mul_zero]
    exact dvd_zero c

/-- **The divisibility of the first coefficients is preserved by a factorisation**: if
`P(Ω(x)) = Q(x) H(x)` with `Ω(0) = 0`, `H(0)` a unit and `Q(0) = 0`, then every element dividing the
coefficients of `P` of degrees `1` to `N` divides those of `Q`. -/
lemma dvd_coeff_of_comp_eq_mul (hΩ : X ∣ Ω) (hH : IsUnit (H.coeff 0)) (hQ : Q.coeff 0 = 0)
    (heq : P.comp Ω = Q * H) (hP : ∀ s ∈ Icc 1 N, c ∣ P.coeff s) (ht : t ∈ Icc 1 N) :
    c ∣ Q.coeff t := by
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    rcases mem_Icc.mp ht with ⟨ht₁, htN⟩
    have h₁ : c ∣ (Q * H).coeff t :=
      heq ▸ dvd_coeff_comp hΩ (by omega) fun s hs ↦
        hP s (mem_Icc.mpr ⟨(mem_Icc.mp hs).1, (mem_Icc.mp hs).2.trans htN⟩)
    rw [coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range_succ, Nat.sub_self] at h₁
    have h₂ : c ∣ ∑ k ∈ range t, Q.coeff k * H.coeff (t - k) := by
      refine dvd_sum fun k hk ↦ ?_
      rcases Nat.eq_zero_or_pos k with rfl | hk₀
      · rw [hQ, zero_mul]
        exact dvd_zero c
      · exact (ih k (mem_range.mp hk)
          (mem_Icc.mpr ⟨hk₀, (mem_range.mp hk).le.trans htN⟩)).mul_right _
    exact hH.dvd_mul_right.mp ((dvd_add_right h₂).mp h₁)

variable [IsDomain T] [IsDiscreteValuationRing T] in
lemma inf_addVal_coeff_le_of_comp_eq_mul (hΩ : X ∣ Ω) (hH : IsUnit (H.coeff 0)) (hQ : Q.coeff 0 = 0)
    (heq : P.comp Ω = Q * H) :
    (Icc 1 N).inf (fun s ↦ addVal T (P.coeff s)) ≤ (Icc 1 N).inf fun t ↦ addVal T (Q.coeff t) := by
  rcases exists_irreducible T with ⟨ϖ, hϖ⟩
  refine Finset.le_inf fun t ht ↦ ENat.forall_natCast_le_iff_le.mp fun a ha ↦
    (pow_dvd_iff_le_addVal hϖ).mp ?_
  exact dvd_coeff_of_comp_eq_mul hΩ hH hQ heq
    (fun s hs ↦ (pow_dvd_iff_le_addVal hϖ).mpr (ha.trans (inf_le hs))) ht

lemma exists_comp_mongeShift_eq_mul (htr : IsTotallyRamified F L) (hϖ : Irreducible ϖ)
    (hϖ' : Irreducible ϖ') : ∃ Ω H : 𝒪[L][X], X ∣ Ω ∧ IsUnit (H.coeff 0) ∧
      (mongeShift (minpoly 𝒪[F] ϖ') ϖ' 0).comp Ω = mongeShift (minpoly 𝒪[F] ϖ) ϖ 0 * H := by
  rcases associated_of_irreducible 𝒪[L] hϖ hϖ' with ⟨u, hu⟩
  have hV : ∃ V : 𝒪[F][X], aeval ϖ V = u := by
    rw [← AlgHom.mem_range, ← Algebra.adjoin_singleton_eq_range_aeval,
      htr.adjoin_eq_top_of_irreducible hϖ]
    exact Algebra.mem_top
  rcases hV with ⟨V, hV⟩
  have hint : IsIntegral 𝒪[F] ϖ :=
    IsIntegral.of_finite 𝒪[F] ϖ
  have hint' : IsIntegral 𝒪[F] ϖ' :=
    IsIntegral.of_finite 𝒪[F] ϖ'
  rcases minpoly.isIntegrallyClosed_dvd hint (p := (minpoly 𝒪[F] ϖ').comp (X * V))
    (by rw [aeval_comp, map_mul, aeval_X, hV, hu, minpoly.aeval]) with ⟨H, hH⟩
  have h₀ : (minpoly 𝒪[F] ϖ').coeff 0 = (minpoly 𝒪[F] ϖ).coeff 0 * H.coeff 0 := by
    rw [← mul_coeff_zero, ← hH, coeff_zero_eq_eval_zero, coeff_zero_eq_eval_zero, eval_comp,
      eval_mul, eval_X, zero_mul]
  have hH₀ : IsUnit (H.coeff 0) :=
    (((isMongeStage_minpoly htr hϖ').isEisensteinAt.irreducible_coeff_zero
      (minpoly.natDegree_pos hint')).isUnit_or_isUnit h₀).resolve_left
      ((isMongeStage_minpoly htr hϖ).isEisensteinAt.irreducible_coeff_zero
        (minpoly.natDegree_pos hint)).not_isUnit
  refine ⟨C ((u⁻¹ : 𝒪[L]ˣ) : 𝒪[L]) *
    ((1 + X) * (V.map (algebraMap 𝒪[F] 𝒪[L])).comp (C ϖ + C (ϖ ^ (0 + 1)) * X)) - 1,
    (H.map (algebraMap 𝒪[F] 𝒪[L])).comp (C ϖ + C (ϖ ^ (0 + 1)) * X), ?_, ?_, ?_⟩
  · rw [X_dvd_iff, coeff_zero_eq_eval_zero]
    simp only [eval_sub, eval_mul, eval_C, eval_add, eval_one, eval_X, eval_comp, mul_zero,
      add_zero, eval_map_algebraMap, hV, one_mul, Units.inv_mul, sub_self]
  · rw [coeff_zero_eq_eval_zero, eval_comp, eval_add, eval_C, eval_mul, eval_C, eval_X, mul_zero,
      add_zero]
    have h₁ : eval ϖ (H.map (algebraMap 𝒪[F] 𝒪[L])) - eval 0 (H.map (algebraMap 𝒪[F] 𝒪[L])) ∈
        IsLocalRing.maximalIdeal 𝒪[L] := by
      rcases sub_dvd_eval_sub ϖ 0 (H.map (algebraMap 𝒪[F] 𝒪[L])) with ⟨z, hz⟩
      rw [hz, sub_zero]
      exact Ideal.mul_mem_right z _ hϖ.not_isUnit
    have h₂ : IsUnit (eval 0 (H.map (algebraMap 𝒪[F] 𝒪[L]))) := by
      rw [← coeff_zero_eq_eval_zero, coeff_map]
      exact hH₀.map _
    refine IsLocalRing.notMem_maximalIdeal.mp fun hx ↦ IsLocalRing.notMem_maximalIdeal.mpr h₂ ?_
    simpa using Ideal.sub_mem _ hx h₁
  · have hC : C ϖ' * C ((u⁻¹ : 𝒪[L]ˣ) : 𝒪[L]) = C ϖ := by
      rw [← C_mul, ← hu, mul_assoc, Units.mul_inv, mul_one]
    have hcomp : (C ϖ' + C (ϖ' ^ (0 + 1)) * X).comp (C ((u⁻¹ : 𝒪[L]ˣ) : 𝒪[L]) *
        ((1 + X) * (V.map (algebraMap 𝒪[F] 𝒪[L])).comp (C ϖ + C (ϖ ^ (0 + 1)) * X)) - 1) =
          ((X * V).map (algebraMap 𝒪[F] 𝒪[L])).comp (C ϖ + C (ϖ ^ (0 + 1)) * X) := by
      rw [add_comp, C_comp, mul_comp, C_comp, X_comp, Polynomial.map_mul, map_X, mul_comp, X_comp]
      simp only [zero_add, pow_one]
      linear_combination (1 + X) * (V.map (algebraMap 𝒪[F] 𝒪[L])).comp (C ϖ + C ϖ * X) * hC
    rw [mongeShift, mongeShift, comp_assoc, hcomp, ← comp_assoc, ← map_comp, hH,
      Polynomial.map_mul, mul_comp]

lemma inf_addVal_coeff_mongeShift_le (htr : IsTotallyRamified F L) (hϖ : Irreducible ϖ)
    (hϖ' : Irreducible ϖ') :
    (Icc 1 N).inf (fun t ↦ addVal 𝒪[L] ((mongeShift (minpoly 𝒪[F] ϖ') ϖ' 0).coeff t)) ≤
      (Icc 1 N).inf fun t ↦ addVal 𝒪[L] ((mongeShift (minpoly 𝒪[F] ϖ) ϖ 0).coeff t) := by
  rcases exists_comp_mongeShift_eq_mul htr hϖ hϖ' with ⟨Ω, H, hΩ, hH, heq⟩
  refine inf_addVal_coeff_le_of_comp_eq_mul hΩ hH ?_ heq
  rw [coeff_zero_eq_eval_zero, eval_mongeShift, mul_zero, add_zero, minpoly.aeval]

/-- **The least valuation of the first coefficients of `f(π + π x)` does not depend on the
uniformiser**: for a totally ramified extension `L / F` of nonarchimedean local fields, two
uniformisers `ϖ`, `ϖ'` of `L` with minimal polynomials `f`, `f'` over `𝒪[F]`, and `N ≥ 0`, the
least valuation of the coefficients of `f(ϖ + ϖ x)` of degrees `1` to `N` is that of
`f'(ϖ' + ϖ' x)`. -/
lemma inf_addVal_coeff_mongeShift_eq (htr : IsTotallyRamified F L) (hϖ : Irreducible ϖ)
    (hϖ' : Irreducible ϖ') :
    (Icc 1 N).inf (fun t ↦ addVal 𝒪[L] ((mongeShift (minpoly 𝒪[F] ϖ) ϖ 0).coeff t)) =
      (Icc 1 N).inf fun t ↦ addVal 𝒪[L] ((mongeShift (minpoly 𝒪[F] ϖ') ϖ' 0).coeff t) :=
  le_antisymm (inf_addVal_coeff_mongeShift_le htr hϖ' hϖ)
    (inf_addVal_coeff_mongeShift_le htr hϖ hϖ')

variable [Fact p.Prime] in
/-- **The minimum defining the index of inseparability is a least valuation of coefficients**: let
`g` be a polynomial of degree `n = u p ^ ν` over `R`, `p ∤ u`, with a root `π` and the hypotheses of
Monge's reduction, `v_R(g_0) = 1` and `e₀ = v_R(p)`. For `j ≤ ν`, the minimum over `j ≤ j' ≤ ν` and
`0 ≤ i < n` with `v̄_p(i) ≤ j'` of `n v_R(g_i) + i + (j' - j) n e₀` is the least valuation of the
coefficients of `g(π + π x)` of degrees `1` to `p ^ j`. -/
lemma inf_inf_eq_inf_addVal_coeff_mongeShift (he₀ : addVal R (p : R) = e₀) (h : IsMongeRoot g π p)
    (h₀ : addVal R (g.coeff 0) = 1) (hj : j ≤ padicValNat p g.natDegree) :
    letI ν : ℕ := padicValNat p g.natDegree
    (Icc j ν).inf (fun j' ↦ ((range g.natDegree).filter fun i ↦
      (if i = 0 then ν else min (padicValNat p i) ν) ≤ j').inf (fun i ↦
        g.natDegree • addVal R (g.coeff i) + i) + ((j' - j) * (g.natDegree * e₀) : ℕ)) =
      (Icc 1 (p ^ j)).inf fun t ↦ addVal S ((mongeShift g π 0).coeff t) := by
  have hp : p.Prime :=
    Fact.out
  have htop : g.natDegree • (⊤ : ℕ∞) = ⊤ := by
    rw [nsmul_eq_mul, ENat.mul_top (mod_cast h.natDegree_pos.ne')]
  refine le_antisymm (Finset.le_inf fun t ht ↦ ?_) (Finset.le_inf fun j' hj' ↦ ?_)
  · rcases mem_Icc.mp ht with ⟨ht₁, htp⟩
    have htv : padicValNat p t ≤ j :=
      (Nat.pow_le_pow_iff_right hp.one_lt).mp
        ((Nat.le_of_dvd (by omega) (Nat.padicValNat_def ▸ pow_multiplicity_dvd p t)).trans htp)
    rcases exists_mem_Icc_addVal_coeff_taylor_add_eq h (by omega : t ≠ 0) with ⟨i, hi, heq⟩
    rw [addVal_coeff_mongeShift t h.irreducible, zero_add, one_mul, heq,
      addVal_algebraMap_mul_pow h, addVal_mul]
    rcases lt_or_ge i t with hit | hti
    · rw [Nat.choose_eq_zero_of_lt hit, Nat.cast_zero, addVal_zero, top_add, htop, top_add]
      exact le_top
    have hb : padicValNat p i ≤ padicValNat p (i.choose t) + padicValNat p t :=
      padicValNat_le_padicValNat_choose_add hti (by omega)
    rw [addVal_natCast_eq h he₀ (Nat.choose_ne_zero hti)]
    rcases (mem_Icc.mp hi).2.lt_or_eq with hin | rfl
    · rcases eq_or_ne (addVal R (g.coeff i)) ⊤ with hc | hc
      · rw [hc, add_top, htop, top_add]
        exact le_top
      rcases ENat.ne_top_iff_exists.mp hc with ⟨a, ha⟩
      refine (inf_le (mem_Icc.mpr ⟨le_max_right (min (padicValNat p i)
        (padicValNat p g.natDegree)) j, max_le (min_le_right _ _) hj⟩)).trans ?_
      refine (add_le_add_left (inf_le (mem_filter.mpr ⟨mem_range.mpr hin, ?_⟩)) _).trans ?_
      · rw [ite_eq_right (by omega : i ≠ 0)]
        exact le_max_left _ _
      have hmul : (max (min (padicValNat p i) (padicValNat p g.natDegree)) j - j) *
          (g.natDegree * e₀) ≤ padicValNat p (i.choose t) * (g.natDegree * e₀) :=
        Nat.mul_le_mul_right _ (by omega)
      rw [← ha, nsmul_eq_mul, nsmul_eq_mul]
      exact_mod_cast (by nlinarith : g.natDegree * a + i + (max (min (padicValNat p i)
        (padicValNat p g.natDegree)) j - j) * (g.natDegree * e₀) ≤
          g.natDegree * (padicValNat p (i.choose t) * e₀ + a) + i)
    · refine (inf_le (mem_Icc.mpr ⟨hj, le_rfl⟩)).trans ((add_le_add_left (inf_le
        (mem_filter.mpr ⟨mem_range.mpr h.natDegree_pos, by simp⟩)) _).trans ?_)
      have hmul : (padicValNat p g.natDegree - j) * (g.natDegree * e₀) ≤
          padicValNat p (g.natDegree.choose t) * (g.natDegree * e₀) :=
        Nat.mul_le_mul_right _ (by omega)
      rw [h₀, h.monic.coeff_natDegree, addVal_one, add_zero, nsmul_eq_mul, nsmul_eq_mul, mul_one,
        Nat.cast_zero, add_zero]
      exact_mod_cast (by nlinarith : g.natDegree + (padicValNat p g.natDegree - j) *
        (g.natDegree * e₀) ≤ g.natDegree * (padicValNat p (g.natDegree.choose t) * e₀) +
          g.natDegree)
  · rcases mem_Icc.mp hj' with ⟨-, hj'ν⟩
    rcases ((range g.natDegree).filter fun i ↦ (if i = 0 then padicValNat p g.natDegree else
      min (padicValNat p i) (padicValNat p g.natDegree)) ≤ j').eq_empty_or_nonempty with he | hne
    · rw [he, inf_empty, top_add]
      exact le_top
    rcases exists_mem_eq_inf _ hne (fun i ↦ g.natDegree • addVal R (g.coeff i) + i) with
      ⟨i, hi, hinf⟩
    rw [hinf]
    rcases mem_filter.mp hi with ⟨hi₁, hb⟩
    rcases eq_or_ne (addVal R (g.coeff i)) ⊤ with hc | hc
    · rw [hc, htop, top_add, top_add]
      exact le_top
    rcases ENat.ne_top_iff_exists.mp hc with ⟨a, ha⟩
    have hle : (g.natDegree : ℕ∞) ≤ g.natDegree • addVal R (g.coeff i) + i :=
      natDegree_le_nsmul_addVal_add h (mem_range.mp hi₁)
    rw [← ha, nsmul_eq_mul] at hle ⊢
    have hle' : g.natDegree ≤ g.natDegree * a + i :=
      mod_cast hle
    rcases hj'ν.lt_or_eq with hlt | rfl
    · have hi₀ : i ≠ 0 := by
        rintro rfl
        rw [ite_eq_left rfl] at hb
        omega
      rw [ite_eq_right hi₀] at hb
      rcases exists_addVal_natCast_choose_pow h he₀ (mem_Icc.mpr ⟨Nat.pos_of_ne_zero hi₀,
        (mem_range.mp hi₁).le⟩) ha.symm (min_le_left (padicValNat p i) j) with ⟨v, hv, hvle⟩
      refine (inf_le (mem_Icc.mpr ⟨Nat.one_le_pow _ _ hp.pos,
        Nat.pow_le_pow_right hp.pos (min_le_right (padicValNat p i) j)⟩)).trans ?_
      have hmul : (padicValNat p i - min (padicValNat p i) j) * e₀ ≤ (j' - j) * e₀ :=
        Nat.mul_le_mul_right _ (by omega)
      rw [addVal_coeff_mongeShift _ h.irreducible, hv]
      exact_mod_cast (by nlinarith : v + (0 + 1) * p ^ min (padicValNat p i) j ≤
        g.natDegree * a + i + (j' - j) * (g.natDegree * e₀))
    · rcases exists_addVal_natCast_choose_pow h he₀ (mem_Icc.mpr ⟨h.natDegree_pos, le_rfl⟩)
        (by rw [h.monic.coeff_natDegree, addVal_one]; rfl) hj with ⟨v, hv, hvle⟩
      refine (inf_le (mem_Icc.mpr ⟨Nat.one_le_pow _ _ hp.pos, le_rfl⟩)).trans ?_
      rw [addVal_coeff_mongeShift _ h.irreducible, hv]
      exact_mod_cast (by nlinarith : v + (0 + 1) * p ^ j ≤
        g.natDegree * a + i + (padicValNat p g.natDegree - j) * (g.natDegree * e₀))

lemma natDegree_lt_nsmul_addVal_add (h : IsMongeRoot g π p) (hi₀ : i ≠ 0) (hi : i < g.natDegree) :
    (g.natDegree : ℕ∞) < g.natDegree • addVal R (g.coeff i) + i := by
  have hle : (g.natDegree : ℕ∞) ≤ g.natDegree • addVal R (g.coeff i) + i :=
    natDegree_le_nsmul_addVal_add h hi
  rcases eq_or_ne (addVal R (g.coeff i)) ⊤ with hc | hc
  · rw [hc, nsmul_eq_mul, ENat.mul_top (mod_cast h.natDegree_pos.ne'), top_add]
    exact ENat.natCast_lt_top _
  rcases ENat.ne_top_iff_exists.mp hc with ⟨a, ha⟩
  rw [← ha, nsmul_eq_mul] at hle ⊢
  have hle' : g.natDegree ≤ g.natDegree * a + i :=
    mod_cast hle
  have hlt : g.natDegree < g.natDegree * a + i := by
    rcases Nat.eq_zero_or_pos a with rfl | ha₀
    · omega
    · have hna : g.natDegree ≤ g.natDegree * a :=
        Nat.le_mul_of_pos_right _ ha₀
      omega
  exact_mod_cast hlt

variable [Fact p.Prime] in
lemma inf_addVal_coeff_mongeShift_pow_padicValNat (he₀ : addVal R (p : R) = e₀)
    (h : IsMongeRoot g π p) (h₀ : addVal R (g.coeff 0) = 1) :
    (Icc 1 (p ^ padicValNat p g.natDegree)).inf (fun t ↦ addVal S ((mongeShift g π 0).coeff t)) =
      g.natDegree := by
  rw [← inf_inf_eq_inf_addVal_coeff_mongeShift he₀ h h₀ le_rfl, Icc_self, inf_singleton,
    Nat.sub_self, zero_mul, Nat.cast_zero, add_zero]
  refine le_antisymm ((inf_le (mem_filter.mpr ⟨mem_range.mpr h.natDegree_pos, by simp⟩)).trans_eq
    ?_) (Finset.le_inf fun i hi ↦
      natDegree_le_nsmul_addVal_add h (mem_range.mp (mem_filter.mp hi).1))
  rw [h₀, nsmul_one, Nat.cast_zero, add_zero]

variable [Fact p.Prime] in
lemma lt_inf_addVal_coeff_mongeShift (he₀ : addVal R (p : R) = e₀) (he : e₀ ≠ 0)
    (h : IsMongeRoot g π p) (h₀ : addVal R (g.coeff 0) = 1) (hj : j < padicValNat p g.natDegree) :
    (g.natDegree : ℕ∞) < (Icc 1 (p ^ j)).inf fun t ↦ addVal S ((mongeShift g π 0).coeff t) := by
  rw [← inf_inf_eq_inf_addVal_coeff_mongeShift he₀ h h₀ hj.le]
  refine (Finset.lt_inf_iff (ENat.natCast_lt_top _)).mpr fun j' hj' ↦ ?_
  rcases (mem_Icc.mp hj').2.lt_or_eq with hlt | rfl
  · refine ((Finset.lt_inf_iff (ENat.natCast_lt_top _)).mpr fun i hi ↦ ?_).trans_le le_self_add
    rcases mem_filter.mp hi with ⟨hi₁, hb⟩
    refine natDegree_lt_nsmul_addVal_add h (fun hi₀ ↦ ?_) (mem_range.mp hi₁)
    rw [hi₀, ite_eq_left rfl] at hb
    omega
  · have hpos : 0 < (padicValNat p g.natDegree - j) * (g.natDegree * e₀) :=
      Nat.mul_pos (by omega) (Nat.mul_pos h.natDegree_pos (Nat.pos_of_ne_zero he))
    refine (mod_cast Nat.lt_add_of_pos_right hpos : (g.natDegree : ℕ∞) <
      g.natDegree + ((padicValNat p g.natDegree - j) * (g.natDegree * e₀) : ℕ)).trans_le
        (add_le_add_left (Finset.le_inf fun i hi ↦ natDegree_le_nsmul_addVal_add h
          (mem_range.mp (mem_filter.mp hi).1)) _)

lemma addValuation_algebraMap (y : 𝒪[F]) :
    addValuation F (algebraMap 𝒪[F] F y) = (addVal 𝒪[F] y).map (↑) := by
  rcases eq_or_ne y 0 with rfl | hy
  · rw [map_zero, addValuation_zero, addVal_zero, ENat.map_top]
  rcases ENat.ne_top_iff_exists.mp (mt addVal_eq_top_iff.mp hy) with ⟨a, ha⟩
  rw [← ha, ENat.map_natCast]
  exact addValuation_coe ha.symm

lemma map_natCast_add (x y : ℕ∞) : (x + y).map ((↑) : ℕ → ℤ) = x.map (↑) + y.map (↑) :=
  map_add (AddMonoidHom.withTopMap (Nat.castAddMonoidHom ℤ)) x y

lemma map_natCast_nsmul (k : ℕ) (x : ℕ∞) : (k • x).map ((↑) : ℕ → ℤ) = k • x.map (↑) :=
  map_nsmul (AddMonoidHom.withTopMap (Nat.castAddMonoidHom ℤ)) k x

lemma inf_map_natCast_add {ι : Type*} (s : Finset ι) (a : ι → ℕ∞) (z : ℤ) :
    s.inf (fun i ↦ (a i).map ((↑) : ℕ → ℤ) + (z : WithTop ℤ)) = (s.inf a).map ((↑) : ℕ → ℤ) +
      (z : WithTop ℤ) :=
  (apply_inf_eq_inf_comp_of_linearOrder (fun x : ℕ∞ ↦ x.map ((↑) : ℕ → ℤ) + (z : WithTop ℤ))
    (fun _ _ hxy ↦ add_le_add_left (ENat.monotone_map_iff.mpr Nat.mono_cast hxy) _)
    (by rw [ENat.map_top, top_add])).symm

lemma pos_map_natCast_add_neg {x : ℕ∞} (hx : (N : ℕ∞) < x) :
    0 < x.map ((↑) : ℕ → ℤ) + ((-N : ℤ) : WithTop ℤ) := by
  induction x with
  | top =>
    rw [ENat.map_top, top_add]
    exact WithTop.coe_lt_top 0
  | coe m =>
    have hm : N < m :=
      mod_cast hx
    rw [ENat.map_natCast, ← WithTop.coe_add]
    exact WithTop.coe_lt_coe.mpr (by omega)

lemma inf_addValuation_coeff_ramificationPolynomial (htr : IsTotallyRamified F L)
    (hϖ : Irreducible ϖ) : (Icc 1 N).inf (fun t ↦
      addValuation L ((ramificationPolynomial (minpoly F (ϖ : L)) (ϖ : L)).coeff t)) =
        ((Icc 1 N).inf fun t ↦ addVal 𝒪[L] ((mongeShift (minpoly 𝒪[F] ϖ) ϖ 0).coeff t)).map
          ((↑) : ℕ → ℤ) + ((-Module.finrank F L : ℤ) : WithTop ℤ) := by
  have hϖ₀ : (ϖ : L) ≠ 0 :=
    fun h ↦ hϖ.ne_zero (Subtype.ext h)
  have hint : IsIntegral 𝒪[F] ϖ :=
    IsIntegral.of_finite 𝒪[F] ϖ
  have hdeg : (minpoly 𝒪[F] ϖ).natDegree = Module.finrank F L := by
    rw [(isMongeStage_minpoly htr hϖ).natDegree_eq,
      (isTotallyRamified_iff_ramificationIndex_eq_finrank F L).mp htr]
  have hmin : minpoly F (ϖ : L) = (minpoly 𝒪[F] ϖ).map (algebraMap 𝒪[F] F) :=
    minpoly.isIntegrallyClosed_eq_field_fractions F L hint
  rw [← inf_map_natCast_add, ← hdeg, hmin]
  refine Finset.inf_congr rfl fun t _ ↦ ?_
  have hc : algebraMap 𝒪[L] L ((mongeShift (minpoly 𝒪[F] ϖ) ϖ 0).coeff t) =
      (ϖ : L) ^ ((minpoly 𝒪[F] ϖ).natDegree : ℤ) * (ramificationPolynomial
        ((minpoly 𝒪[F] ϖ).map (algebraMap 𝒪[F] F)) (ϖ : L)).coeff t := by
    rw [zpow_natCast, ← coeff_C_mul, ← map_mongeShift_zero (minpoly.monic hint) hϖ.ne_zero,
      coeff_map]
  rw [← addValuation_algebraMap, hc]
  rcases eq_or_ne ((ramificationPolynomial ((minpoly 𝒪[F] ϖ).map (algebraMap 𝒪[F] F))
    (ϖ : L)).coeff t) 0 with h₀ | h₀
  · rw [h₀, mul_zero, addValuation_zero, top_add]
  · rw [addValuation_mul (zpow_ne_zero _ hϖ₀) h₀, addValuation_zpow hϖ, add_right_comm,
      ← WithTop.coe_add, add_neg_cancel, WithTop.coe_zero, zero_add]

/-- **The least valuation of the first coefficients of the ramification polynomial does not depend
on the uniformiser** (LMFDB `lf.indices_of_inseparability`): for a totally ramified extension
`L / F` of nonarchimedean local fields and two uniformisers `ϖ` and `ϖ'` of `L`, with ramification
polynomials `ρ` and `ρ'` over `F`, `min_{1 ≤ t ≤ N} v_L(ρ_t) = min_{1 ≤ t ≤ N} v_L(ρ'_t)`. -/
lemma inf_addValuation_coeff_ramificationPolynomial_eq (htr : IsTotallyRamified F L)
    (hϖ : Irreducible ϖ) (hϖ' : Irreducible ϖ') : (Icc 1 N).inf (fun t ↦
      addValuation L ((ramificationPolynomial (minpoly F (ϖ : L)) (ϖ : L)).coeff t)) =
        (Icc 1 N).inf fun t ↦
          addValuation L ((ramificationPolynomial (minpoly F (ϖ' : L)) (ϖ' : L)).coeff t) := by
  rw [inf_addValuation_coeff_ramificationPolynomial htr hϖ,
    inf_addValuation_coeff_ramificationPolynomial htr hϖ',
    inf_addVal_coeff_mongeShift_eq htr hϖ hϖ']

variable (K) [CharZero K] in
lemma inf_addValuation_coeff_ramificationPolynomial_pow_padicValNat (htr : IsTotallyRamified F L)
    (hϖ : Irreducible ϖ) :
    (Icc 1 (ringChar 𝓀[K] ^ padicValNat (ringChar 𝓀[K]) (Module.finrank F L))).inf (fun t ↦
      addValuation L ((ramificationPolynomial (minpoly F (ϖ : L)) (ϖ : L)).coeff t)) = 0 := by
  have hfact : Fact (ringChar 𝓀[K]).Prime :=
    ⟨CharP.prime_ringChar _⟩
  have hcL : CharP 𝓀[L] (ringChar 𝓀[K]) :=
    charP_of_injective_algebraMap (algebraMap 𝓀[K] 𝓀[L]).injective _
  have hst : IsMongeStage (minpoly 𝒪[F] ϖ) ϖ :=
    isMongeStage_minpoly htr hϖ
  have h : IsMongeRoot (minpoly 𝒪[F] ϖ) ϖ (ringChar 𝓀[K]) :=
    hst.isMongeRoot
  rcases exists_addVal_natCast_eq K F hfact.out.ne_zero with ⟨e₀, he₀⟩
  have hdeg : (minpoly 𝒪[F] ϖ).natDegree = Module.finrank F L := by
    rw [hst.natDegree_eq, (isTotallyRamified_iff_ramificationIndex_eq_finrank F L).mp htr]
  rw [inf_addValuation_coeff_ramificationPolynomial htr hϖ, ← hdeg,
    inf_addVal_coeff_mongeShift_pow_padicValNat he₀ h
      (addVal_uniformizer (hst.isEisensteinAt.irreducible_coeff_zero h.natDegree_pos)),
    ENat.map_natCast, ← WithTop.coe_add, add_neg_cancel, WithTop.coe_zero]

variable (K) [CharZero K] in
lemma inf_addValuation_coeff_ramificationPolynomial_pos (htr : IsTotallyRamified F L)
    (hϖ : Irreducible ϖ) (hj : j < padicValNat (ringChar 𝓀[K]) (Module.finrank F L)) :
    0 < (Icc 1 (ringChar 𝓀[K] ^ j)).inf fun t ↦
      addValuation L ((ramificationPolynomial (minpoly F (ϖ : L)) (ϖ : L)).coeff t) := by
  have hfact : Fact (ringChar 𝓀[K]).Prime :=
    ⟨CharP.prime_ringChar _⟩
  have hcL : CharP 𝓀[L] (ringChar 𝓀[K]) :=
    charP_of_injective_algebraMap (algebraMap 𝓀[K] 𝓀[L]).injective _
  have hst : IsMongeStage (minpoly 𝒪[F] ϖ) ϖ :=
    isMongeStage_minpoly htr hϖ
  have h : IsMongeRoot (minpoly 𝒪[F] ϖ) ϖ (ringChar 𝓀[K]) :=
    hst.isMongeRoot
  rcases exists_addVal_natCast_eq K F hfact.out.ne_zero with ⟨e₀, he₀⟩
  have hdeg : (minpoly 𝒪[F] ϖ).natDegree = Module.finrank F L := by
    rw [hst.natDegree_eq, (isTotallyRamified_iff_ramificationIndex_eq_finrank F L).mp htr]
  have he : e₀ ≠ 0 := by
    rintro rfl
    have hu : IsUnit (algebraMap 𝒪[F] 𝒪[L] (ringChar 𝓀[K] : 𝒪[F])) :=
      addVal_eq_zero_iff.mp (by rw [h.addVal_algebraMap, he₀, Nat.cast_zero, smul_zero])
    have hr : IsUnit (IsLocalRing.residue 𝒪[L] (algebraMap 𝒪[F] 𝒪[L] (ringChar 𝓀[K] : 𝒪[F]))) :=
      hu.map _
    rw [map_natCast, map_natCast, CharP.cast_eq_zero] at hr
    exact not_isUnit_zero hr
  rw [inf_addValuation_coeff_ramificationPolynomial htr hϖ, ← hdeg]
  exact pos_map_natCast_add_neg (lt_inf_addVal_coeff_mongeShift he₀ he h
    (addVal_uniformizer (hst.isEisensteinAt.irreducible_coeff_zero h.natDegree_pos)) (hdeg ▸ hj))

variable (K) [CharZero K] in
/-- **The minimum defining the index of inseparability is the least valuation of the first
coefficients of the ramification polynomial**: let `L / F` be a totally ramified extension of
`p`-adic fields over `K`, `ϖ` a uniformiser of `L` with minimal polynomial `f` over `F`, of degree
`n = u p ^ ν` with `p ∤ u`, and `ρ` its ramification polynomial `ϖ ^ (-n) f(ϖ x + ϖ)`. For
`j ≤ ν`, `min_{j ≤ j' ≤ ν} (i_{j'} ^ ϖ + (j' - j) e_L) = min_{1 ≤ t ≤ p ^ j} v_L(ρ_t)`. -/
lemma inf_inf_eq_inf_addValuation_coeff (htr : IsTotallyRamified F L) (hϖ : Irreducible ϖ)
    (hj : j ≤ padicValNat (ringChar 𝓀[K]) (Module.finrank F L)) :
    letI n : ℕ := Module.finrank F L
    letI ν : ℕ := padicValNat (ringChar 𝓀[K]) n
    (Icc j ν).inf (fun j' ↦ ((range n).filter fun h ↦
      (if h = 0 then ν else min (padicValNat (ringChar 𝓀[K]) h) ν) ≤ j').inf (fun h ↦
        n • addValuation F ((minpoly F (ϖ : L)).coeff h) + ((h - n : ℤ) : WithTop ℤ)) +
      (j' - j) • addValuation L (ringChar 𝓀[K] : L)) =
      (Icc 1 (ringChar 𝓀[K] ^ j)).inf fun t ↦
        addValuation L ((ramificationPolynomial (minpoly F (ϖ : L)) (ϖ : L)).coeff t) := by
  have hfact : Fact (ringChar 𝓀[K]).Prime :=
    ⟨CharP.prime_ringChar _⟩
  have hcL : CharP 𝓀[L] (ringChar 𝓀[K]) :=
    charP_of_injective_algebraMap (algebraMap 𝓀[K] 𝓀[L]).injective _
  have hst : IsMongeStage (minpoly 𝒪[F] ϖ) ϖ :=
    isMongeStage_minpoly htr hϖ
  have h : IsMongeRoot (minpoly 𝒪[F] ϖ) ϖ (ringChar 𝓀[K]) :=
    hst.isMongeRoot
  rcases exists_addVal_natCast_eq K F hfact.out.ne_zero with ⟨e₀, he₀⟩
  have hdeg : (minpoly 𝒪[F] ϖ).natDegree = Module.finrank F L := by
    rw [hst.natDegree_eq, (isTotallyRamified_iff_ramificationIndex_eq_finrank F L).mp htr]
  have hint : IsIntegral 𝒪[F] ϖ :=
    IsIntegral.of_finite 𝒪[F] ϖ
  have hmin : minpoly F (ϖ : L) = (minpoly 𝒪[F] ϖ).map (algebraMap 𝒪[F] F) :=
    minpoly.isIntegrallyClosed_eq_field_fractions F L hint
  have hp : addValuation L ((ringChar 𝓀[K] : ℕ) : L) =
      ((Module.finrank F L * e₀ : ℕ) : ℕ∞).map (↑) := by
    have h₁ : addVal 𝒪[L] ((ringChar 𝓀[K] : ℕ) : 𝒪[L]) = ((Module.finrank F L * e₀ : ℕ) : ℕ∞) := by
      rw [← map_natCast (algebraMap 𝒪[F] 𝒪[L]), h.addVal_algebraMap, he₀, hdeg, nsmul_eq_mul,
        Nat.cast_mul]
    rw [← h₁, ← addValuation_algebraMap, map_natCast]
  have hterm (i : ℕ) : Module.finrank F L • addValuation F ((minpoly F (ϖ : L)).coeff i) +
      ((i - Module.finrank F L : ℤ) : WithTop ℤ) =
        (Module.finrank F L • addVal 𝒪[F] ((minpoly 𝒪[F] ϖ).coeff i) + i).map (↑) +
          ((-Module.finrank F L : ℤ) : WithTop ℤ) := by
    rw [hmin, coeff_map, addValuation_algebraMap, map_natCast_add, map_natCast_nsmul,
      ENat.map_natCast, add_assoc, ← WithTop.coe_add, sub_eq_add_neg]
  rw [inf_addValuation_coeff_ramificationPolynomial htr hϖ, ← hdeg,
    ← inf_inf_eq_inf_addVal_coeff_mongeShift he₀ h
      (addVal_uniformizer (hst.isEisensteinAt.irreducible_coeff_zero h.natDegree_pos)) (hdeg ▸ hj),
    ← inf_map_natCast_add]
  rw [← hdeg] at hp hterm
  refine Finset.inf_congr rfl fun j' _ ↦ ?_
  rw [map_natCast_add, add_right_comm, ← inf_map_natCast_add, hp, ← map_natCast_nsmul,
    nsmul_eq_mul, ← Nat.cast_mul]
  exact congrArg (· + _) (Finset.inf_congr rfl fun i _ ↦ hterm i)

variable (K) [CharZero K] in
lemma inf_inseparabilityIndexOf_eq_inf_addValuation_coeff (hϖ : Irreducible ϖ)
    (hj : j ≤ padicValNat (ringChar 𝓀[K])
      (Module.finrank (unramifiedExtension K L (inertiaDegree K L)) L)) :
    (Icc j (padicValNat (ringChar 𝓀[K])
      (Module.finrank (unramifiedExtension K L (inertiaDegree K L)) L))).inf (fun j' ↦
        inseparabilityIndexOf K L (ϖ : L) j' + (j' - j) • addValuation L (ringChar 𝓀[K] : L)) =
      (Icc 1 (ringChar 𝓀[K] ^ j)).inf fun t ↦ addValuation L ((ramificationPolynomial
        (minpoly (unramifiedExtension K L (inertiaDegree K L)) (ϖ : L)) (ϖ : L)).coeff t) :=
  inf_inf_eq_inf_addValuation_coeff K (isTotallyRamified_unramifiedExtension_inertiaDegree K L) hϖ
    hj

variable (K) [CharZero K] in
/-- **The indices of inseparability are least valuations of coefficients of the ramification
polynomial** (LMFDB `lf.indices_of_inseparability`): let `L / K` be a finite extension of `p`-adic
fields with maximal unramified subextension `K'`, `n = [L : K'] = u p ^ ν` with `p ∤ u`, and `ϖ`
any uniformiser of `L`, with minimal polynomial `f` over `K'` and ramification polynomial
`ρ(x) = ϖ ^ (-n) f(ϖ x + ϖ)`. For `j ≤ ν`, `i_j = min_{1 ≤ t ≤ p ^ j} v_L(ρ_t)`. -/
lemma inseparabilityIndex_eq_inf_addValuation_coeff (hϖ : Irreducible ϖ)
    (hj : j ≤ padicValNat (ringChar 𝓀[K])
      (Module.finrank (unramifiedExtension K L (inertiaDegree K L)) L)) :
    inseparabilityIndex K L j = (Icc 1 (ringChar 𝓀[K] ^ j)).inf fun t ↦ addValuation L
      ((ramificationPolynomial (minpoly (unramifiedExtension K L (inertiaDegree K L)) (ϖ : L))
        (ϖ : L)).coeff t) := by
  rcases (isUniformizer_iff_exists_irreducible L _).mp
    (exists_isUniformizer (K := L)).choose_spec with ⟨ϖ₀, hϖ₀, hϖπ⟩
  rw [inseparabilityIndex, ← hϖπ, inf_inseparabilityIndexOf_eq_inf_addValuation_coeff K hϖ₀ hj]
  exact inf_addValuation_coeff_ramificationPolynomial_eq
    (isTotallyRamified_unramifiedExtension_inertiaDegree K L) hϖ₀ hϖ

variable (K) [CharZero K] in
/-- **Heiermann's theorem: the indices of inseparability do not depend on the uniformiser** (LMFDB
`lf.indices_of_inseparability`): for a finite extension `L / K` of `p`-adic fields, every
uniformiser `ϖ` of `L` and every `j`, `i_j = min_{j ≤ j' ≤ ν} (i_{j'} ^ ϖ + (j' - j) e_L)`, while
`IsNonarchimedeanLocalField.inseparabilityIndex` takes this minimum at a chosen uniformiser. -/
lemma inseparabilityIndex_eq_inf_inseparabilityIndexOf (hϖ : Irreducible ϖ) :
    inseparabilityIndex K L j = (Icc j (padicValNat (ringChar 𝓀[K])
      (Module.finrank (unramifiedExtension K L (inertiaDegree K L)) L))).inf fun j' ↦
        inseparabilityIndexOf K L (ϖ : L) j' + (j' - j) • addValuation L (ringChar 𝓀[K] : L) := by
  rcases le_or_gt j (padicValNat (ringChar 𝓀[K])
    (Module.finrank (unramifiedExtension K L (inertiaDegree K L)) L)) with hj | hj
  · rw [inseparabilityIndex_eq_inf_addValuation_coeff K hϖ hj,
      inf_inseparabilityIndexOf_eq_inf_addValuation_coeff K hϖ hj]
  · rw [inseparabilityIndex, Icc_eq_empty_of_lt hj, inf_empty, inf_empty]

variable (K L) [CharZero K] in
/-- **The last index of inseparability is zero** (LMFDB `lf.indices_of_inseparability`): for a
finite extension `L / K` of `p`-adic fields with maximal unramified subextension `K'` and
`[L : K'] = u p ^ ν`, `p ∤ u`, `i_ν = 0`. -/
lemma inseparabilityIndex_padicValNat :
    inseparabilityIndex K L (padicValNat (ringChar 𝓀[K])
      (Module.finrank (unramifiedExtension K L (inertiaDegree K L)) L)) = 0 := by
  rcases exists_irreducible 𝒪[L] with ⟨ϖ₀, hϖ₀⟩
  rw [inseparabilityIndex_eq_inf_addValuation_coeff K hϖ₀ le_rfl]
  exact inf_addValuation_coeff_ramificationPolynomial_pow_padicValNat K
    (isTotallyRamified_unramifiedExtension_inertiaDegree K L) hϖ₀

variable (K) [CharZero K] in
/-- **The indices of inseparability before the last are positive** (LMFDB
`lf.indices_of_inseparability`): for a finite extension `L / K` of `p`-adic fields with maximal
unramified subextension `K'` and `[L : K'] = u p ^ ν`, `p ∤ u`, `0 < i_j` for `j < ν`. -/
lemma inseparabilityIndex_pos (hj : j < padicValNat (ringChar 𝓀[K])
    (Module.finrank (unramifiedExtension K L (inertiaDegree K L)) L)) :
    0 < inseparabilityIndex K L j := by
  rcases exists_irreducible 𝒪[L] with ⟨ϖ₀, hϖ₀⟩
  rw [inseparabilityIndex_eq_inf_addValuation_coeff K hϖ₀ hj.le]
  exact inf_addValuation_coeff_ramificationPolynomial_pos K
    (isTotallyRamified_unramifiedExtension_inertiaDegree K L) hϖ₀ hj

variable (K L) [CharZero K] in
/-- **The indices of inseparability decrease** (LMFDB `lf.indices_of_inseparability`): for a
finite extension `L / K` of `p`-adic fields with maximal unramified subextension `K'` and
`[L : K'] = u p ^ ν`, `p ∤ u`, `i_ν ≤ i_{ν - 1} ≤ ⋯ ≤ i_0`. -/
lemma antitoneOn_inseparabilityIndex :
    AntitoneOn (inseparabilityIndex K L) (Set.Iic (padicValNat (ringChar 𝓀[K])
      (Module.finrank (unramifiedExtension K L (inertiaDegree K L)) L))) := by
  intro j₁ hj₁ j₂ hj₂ hj
  rcases exists_irreducible 𝒪[L] with ⟨ϖ₀, hϖ₀⟩
  rw [inseparabilityIndex_eq_inf_addValuation_coeff K hϖ₀ hj₁,
    inseparabilityIndex_eq_inf_addValuation_coeff K hϖ₀ hj₂]
  exact inf_mono (Icc_subset_Icc_right (Nat.pow_le_pow_right (CharP.prime_ringChar _).pos hj))

variable (K) [CharZero K] in
/-- **Every uniformiser bounds the indices of inseparability** (LMFDB
`lf.indices_of_inseparability`): for a finite extension `L / K` of `p`-adic fields, every
uniformiser `ϖ` of `L` and `j ≤ ν`, `i_j ≤ i_j ^ ϖ`. -/
lemma inseparabilityIndex_le_inseparabilityIndexOf (hϖ : Irreducible ϖ)
    (hj : j ≤ padicValNat (ringChar 𝓀[K])
      (Module.finrank (unramifiedExtension K L (inertiaDegree K L)) L)) :
    inseparabilityIndex K L j ≤ inseparabilityIndexOf K L (ϖ : L) j := by
  rw [inseparabilityIndex_eq_inf_inseparabilityIndexOf K hϖ]
  refine (inf_le (mem_Icc.mpr ⟨le_rfl, hj⟩)).trans_eq ?_
  rw [Nat.sub_self, zero_smul, add_zero]

variable (K) [CharZero K] in
/-- **The indices of inseparability constrain the coefficients of the minimal polynomial of every
uniformiser** (LMFDB `lf.indices_of_inseparability`): for a finite extension `L / K` of `p`-adic
fields with maximal unramified subextension `K'` and `n = [L : K'] = u p ^ ν`, `p ∤ u`, every
uniformiser `ϖ` of `L`, with minimal polynomial `∑_h c_h X ^ h` over `K'`, satisfies
`i_{v̄_p(h)} ≤ n v_{K'}(c_h) + h - n` for `0 ≤ h < n`, where `v̄_p(h) = min(v_p(h), ν)` and
`v̄_p(0) = ν`. -/
lemma inseparabilityIndex_le_nsmul_addValuation_coeff_add (hϖ : Irreducible ϖ)
    (hi : i < Module.finrank (unramifiedExtension K L (inertiaDegree K L)) L) :
    letI n : ℕ := Module.finrank (unramifiedExtension K L (inertiaDegree K L)) L
    letI ν : ℕ := padicValNat (ringChar 𝓀[K]) n
    inseparabilityIndex K L (if i = 0 then ν else min (padicValNat (ringChar 𝓀[K]) i) ν) ≤
      n • addValuation (unramifiedExtension K L (inertiaDegree K L))
        ((minpoly (unramifiedExtension K L (inertiaDegree K L)) (ϖ : L)).coeff i) +
          ((i - n : ℤ) : WithTop ℤ) := by
  refine (inseparabilityIndex_le_inseparabilityIndexOf K hϖ ?_).trans ?_
  · split_ifs
    exacts [le_rfl, min_le_right _ _]
  · unfold inseparabilityIndexOf
    exact inf_le (mem_filter.mpr ⟨mem_range.mpr hi, le_rfl⟩)

end IsNonarchimedeanLocalField
