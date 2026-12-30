import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Siegel.DiagonalInduction
import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Siegel.IbukiyamaLevelThreeElliptic
import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Siegel.IbukiyamaLevelThreeParity
import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Siegel.ModularFormsGraded
import LeanBridge.ForMathlib.NumberTheory.ModularForms.EtaQuotientGamma1
import LeanBridge.ForMathlib.NumberTheory.ModularForms.Gamma1TwoGenerators
import LeanBridge.ForMathlib.NumberTheory.ModularForms.QExpansionOrder

/-!
# Ibukiyama's structure theorems on `Γ₀(3)`

This file proves Ibukiyama's structure theorems for Siegel modular forms of degree 2 on `Γ₀(3)`,
with the trivial character and with `ψ₃`, by the induction along the diagonal
(`SiegelUpperHalfSpace.Ibukiyama.DiagonalData.Generators`) in the families `M_k = M_k(Γ₀(3), ψ₃^k)`
and `M′_k = M_k(Γ₀(3), ψ₃^{k + 1})`, `k ∈ ℤ`. Along the diagonal, `α₁`, `E = (β₃ + 10α₁³ + δ₃)/2`
and `F = (β₃ + 10α₁³ - δ₃)/18` restrict to `p ⊗ p`, `θ_{E₆} ⊗ θ_{E₆}` and `θ_{E₆^*} ⊗ θ_{E₆^*}`,
where `p = θ_{A₂}`, so that these theta series are modular forms on `Γ₁(3)`. The monomials in `p`
and `c = θ_{E₆} - θ_{A₂}³`, of `q`-orders 0 and 1, span the modular forms on `Γ₁(3)`, and comparing
the limits at `i∞` gives `θ_{E₆^*} = p³ + tc` with `t = -3r_{A₂}(2) / (r_{E₆}(2) - 3r_{A₂}(2))`. So
`V = (F - α₁³ - t(E - α₁³)) / (t(t - 1))` and `S = (t²(E - α₁³) - (F - α₁³)) / (t(t - 1))` restrict
to `c ⊗ c` and `p³ ⊗ c + c ⊗ p³`, and `α₁, V, S, γ₄` generate the same algebra as `α₁, β₃, γ₄, δ₃`,
since `β₃ = (1 + 9t)S + (1 + 9t²)V` and `δ₃ = (1 - 9t)S + (1 - 9t²)V - 8α₁³`. By the induction, the
forms of even type lie in `ℂ[α₁, β₃, γ₄, δ₃]` and those of odd type in `χ₁₄ ℂ[α₁, β₃, γ₄, δ₃]`;
sorted by weight (`IbukiyamaLevelThreeParity.lean`), these are the inclusions of the modules of
forms in the sums of `IbukiyamaDirectSum.lean`.

## Main definitions

* `SiegelUpperHalfSpace.IbukiyamaThree.diagonalDataThree`: the elliptic data of the induction at
  level 3, `p = θ_{A₂}`, `c = θ_{E₆} - θ_{A₂}³` and a nowhere vanishing eta quotient of weight 6.
* `SiegelUpperHalfSpace.IbukiyamaThree.generatorsThree`: the generators `α₁`, `V`, `S`, `γ₄`, `χ₁₄`
  of the induction at level 3.

## Main results

* `SiegelUpperHalfSpace.IbukiyamaThree.gramTheta_E6dual_eq`: `θ_{E₆^*} = θ_{A₂}³ + tc`.
* `SiegelUpperHalfSpace.IbukiyamaThree.gamma0ThreeStructure` (LMFDB `mf.siegel.family.gamma0_3`):
  Ibukiyama's structure theorem on `Γ₀(3)`.
* `SiegelUpperHalfSpace.IbukiyamaThree.gamma0ThreePsi3Structure` (LMFDB
  `mf.siegel.family.gamma0_3_psi_3`): Ibukiyama's structure theorem on `Γ₀(3)` with the character
  `ψ₃`.

## References

* T. Ibukiyama, *On Siegel modular varieties of level 3*, Internat. J. Math. 2 (1991), 17–35.
* H. Aoki and T. Ibukiyama, *Simple graded rings of Siegel modular forms, differential operators and
  Borcherds products*, Internat. J. Math. 16 (2005), 249–279.
-/

open CongruenceSubgroup Complex Filter ModularForm Real Submodule SymplecticGroup Topology
  UpperHalfPlane

namespace SiegelUpperHalfSpace.IbukiyamaThree

variable {F : SiegelUpperHalfSpace (Fin 2) → ℂ} {k : ℤ} {τ ω : ℍ}

/-- The character `ψ₃` of `Γ₀(3)` is through `det D (mod 3)`. -/
lemma isDetModCharacter_psi3Rat : Ibukiyama.IsDetModCharacter (psi3Rat (Fin 2)) :=
  pow_one (psi3Rat (Fin 2)) ▸ Ibukiyama.isDetModCharacter_psi3Rat_pow 1

private lemma exists_coe_eq {ψ : Ibukiyama.gamma0 3 →* ℂˣ} (hψ : Ibukiyama.IsDetModCharacter ψ)
    (hF : F ∈ modularForms (TauCeti.detPowerRep ℂ 2 k) (Ibukiyama.gamma0 3) ψ) {g : ℍ → ℂ}
    (hg : ∀ τ ω, taylorCoeff F 0 τ ω = g τ * g ω) (h : g ≠ 0) :
    ∃ f : ModularForm (Gamma1 3) k, ⇑f = g := by
  rcases Function.ne_iff.mp h with ⟨τ₀, hτ₀⟩
  refine ⟨(Ibukiyama.pureFactor hψ hF (ν := 0) (by simp) g τ₀).mcast (by simp), ?_⟩
  rw [coe_mcast, Ibukiyama.coe_pureFactor hψ hF _ hg hτ₀]

private lemma alpha1_pow_three_mem_zpow : alpha1 ^ 3 ∈
    modularForms (TauCeti.detPowerRep ℂ 2 3) (Ibukiyama.gamma0 3) (psi3Rat (Fin 2) ^ (3 : ℤ)) :=
  pow_three alpha1 ▸ (mul_mem_modularForms_zpow alpha1_mem_zpow
    (mul_mem_modularForms_zpow alpha1_mem_zpow alpha1_mem_zpow) :)

/-- The form `(β₃ + 10α₁³ + δ₃)/2`, which restricts to `θ_{E₆} ⊗ θ_{E₆}` along the diagonal. -/
private noncomputable def formE : SiegelUpperHalfSpace (Fin 2) → ℂ :=
  (2⁻¹ : ℂ) • (beta3 + (10 : ℂ) • alpha1 ^ 3 + delta3)

/-- The form `(β₃ + 10α₁³ - δ₃)/18`, which restricts to `θ_{E₆^*} ⊗ θ_{E₆^*}` along the diagonal. -/
private noncomputable def formF : SiegelUpperHalfSpace (Fin 2) → ℂ :=
  (18⁻¹ : ℂ) • (beta3 + (10 : ℂ) • alpha1 ^ 3 - delta3)

private lemma formE_mem : formE ∈
    modularForms (TauCeti.detPowerRep ℂ 2 3) (Ibukiyama.gamma0 3) (psi3Rat (Fin 2) ^ (3 : ℤ)) :=
  smul_mem _ _ (add_mem (add_mem beta3_mem_zpow (smul_mem _ _ alpha1_pow_three_mem_zpow))
    delta3_mem_zpow)

private lemma formF_mem : formF ∈
    modularForms (TauCeti.detPowerRep ℂ 2 3) (Ibukiyama.gamma0 3) (psi3Rat (Fin 2) ^ (3 : ℤ)) :=
  smul_mem _ _ (sub_mem (add_mem beta3_mem_zpow (smul_mem _ _ alpha1_pow_three_mem_zpow))
    delta3_mem_zpow)

private lemma taylorCoeff_zero_formE :
    taylorCoeff formE 0 τ ω = gramTheta E6 τ * gramTheta E6 ω := by
  rw [taylorCoeff_zero, formE]
  simp only [Pi.smul_apply, Pi.add_apply, Pi.pow_apply,
    taylorCoeff_zero.symm.trans taylorCoeff_zero_alpha1,
    taylorCoeff_zero.symm.trans taylorCoeff_zero_beta3,
    taylorCoeff_zero.symm.trans taylorCoeff_zero_delta3]
  ring1

private lemma taylorCoeff_zero_formF :
    taylorCoeff formF 0 τ ω = gramTheta E6dual τ * gramTheta E6dual ω := by
  rw [taylorCoeff_zero, formF]
  simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, Pi.pow_apply,
    taylorCoeff_zero.symm.trans taylorCoeff_zero_alpha1,
    taylorCoeff_zero.symm.trans taylorCoeff_zero_beta3,
    taylorCoeff_zero.symm.trans taylorCoeff_zero_delta3]
  ring1

private lemma exists_coe_eq_pThree : ∃ f : ModularForm (Gamma1 3) (1 : ℕ), ⇑f = pThree :=
  exists_coe_eq isDetModCharacter_psi3Rat alpha1_mem_modularForms
    (fun _ _ ↦ taylorCoeff_zero_alpha1) pThree_ne_zero

private lemma exists_coe_eq_gramTheta_E6 :
    ∃ f : ModularForm (Gamma1 3) (3 : ℕ), ⇑f = gramTheta E6 :=
  exists_coe_eq (isDetModCharacter_psi3Rat.zpow 3) formE_mem (fun _ _ ↦ taylorCoeff_zero_formE)
    fun h ↦ one_ne_zero (tendsto_nhds_unique (h ▸ tendsto_gramTheta_atImInfty posDef_E6 E6_eq)
      tendsto_const_nhds)

private lemma exists_coe_eq_gramTheta_E6dual :
    ∃ f : ModularForm (Gamma1 3) (3 : ℕ), ⇑f = gramTheta E6dual :=
  exists_coe_eq (isDetModCharacter_psi3Rat.zpow 3) formF_mem (fun _ _ ↦ taylorCoeff_zero_formF)
    fun h ↦ one_ne_zero (tendsto_nhds_unique (h ▸ tendsto_gramTheta_E6dual) tendsto_const_nhds)

private lemma exists_coe_eq_cThree : ∃ f : ModularForm (Gamma1 3) (3 : ℕ), ⇑f = cThree := by
  rcases exists_coe_eq_pThree with ⟨P, hP⟩
  rcases exists_coe_eq_gramTheta_E6 with ⟨E, hE⟩
  refine ⟨E - (P.pow 3).mcast (by norm_num), ?_⟩
  rw [FunLike.coe_sub, coe_mcast, coe_pow, hP, hE]
  rfl

private lemma ofReal_rootCount_sub_ne_zero : (rootCount E6 - 3 * rootCount A2 : ℂ) ≠ 0 :=
  mod_cast rootCount_E6_sub_three_mul_rootCount_A2_ne_zero

/-- The modular forms of weight `w` on `Γ₁(3)` are combinations of the monomials `p^a c^i` with
`a + 3i = w`, for `p = θ_{A₂}` and `c = θ_{E₆} - θ_{A₂}³`. -/
lemma mem_span_pThree_cThree (w : ℕ) (f : ModularForm (Gamma1 3) w) :
    ⇑f ∈ span ℂ {h | ∃ a i, a + 3 * i = w ∧ h = pThree ^ a * cThree ^ i} := by
  rcases exists_coe_eq_pThree with ⟨_, hP⟩
  rcases exists_coe_eq_cThree with ⟨_, hC⟩
  rw [← hP, ← hC]
  simpa using mem_span_pow_mul_pow (by decide)
    (qExpansion_order_eq_zero_of_tendsto (TauCeti.one_mem_strictPeriods_Gamma1_map 3)
      (hP ▸ tendsto_pThree) one_ne_zero)
    (qExpansion_order_eq_one_of_tendsto (TauCeti.one_mem_strictPeriods_Gamma1_map 3)
      (hC ▸ tendsto_cThree_div_exp) ofReal_rootCount_sub_ne_zero)
    (one_dvd 3) (one_dvd w) (sturmBoundGamma0_three w).le f

variable (τ) in
/-- **`θ_{E₆^*} = θ_{A₂}³ + tc`** for `c = θ_{E₆} - θ_{A₂}³` and
`t = -3r_{A₂}(2) / (r_{E₆}(2) - 3r_{A₂}(2))`, where `r_Q(2)` is the number of vectors of norm 2: as
a modular form of weight 3 on `Γ₁(3)`, `θ_{E₆^*}` is a combination of `θ_{A₂}³` and `c`, whose
coefficients are found from the limits at `i∞`. -/
lemma gramTheta_E6dual_eq : gramTheta E6dual τ = pThree τ ^ 3 -
    3 * rootCount A2 / (rootCount E6 - 3 * rootCount A2) * cThree τ := by
  rcases exists_coe_eq_gramTheta_E6dual with ⟨f, hf⟩
  have hs : {h | ∃ a i, a + 3 * i = 3 ∧ h = pThree ^ a * cThree ^ i} ⊆ {pThree ^ 3, cThree} := by
    rintro _ ⟨a, i, hai, rfl⟩
    rcases (by omega : a = 3 ∧ i = 0 ∨ a = 0 ∧ i = 1) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  rcases mem_span_pair.mp (span_mono hs (mem_span_pThree_cThree 3 f)) with ⟨l, m, h⟩
  have hθ (τ : ℍ) : gramTheta E6dual τ = l * pThree τ ^ 3 + m * cThree τ := by
    simp [← hf, ← h]
  have h₁ : Tendsto (gramTheta E6dual) atImInfty (𝓝 (l * 1 ^ 3 + m * 0)) :=
    (((tendsto_pThree.pow 3).const_mul l).add (tendsto_cThree.const_mul m)).congr fun τ ↦
      (hθ τ).symm
  have hl : l = 1 := by
    simpa using tendsto_nhds_unique h₁ tendsto_gramTheta_E6dual
  subst hl
  have h₂ : Tendsto (fun τ : ℍ ↦ (gramTheta E6dual τ - 1) / cexp (2 * π * I * τ)) atImInfty
      (𝓝 (3 * rootCount A2 + m * (rootCount E6 - 3 * rootCount A2))) :=
    (tendsto_pThree_pow_three_sub_one_div_exp.add (tendsto_cThree_div_exp.const_mul m)).congr
      fun τ ↦ by
        rw [hθ τ]
        ring1
  have hm : m * (rootCount E6 - 3 * rootCount A2) = -3 * rootCount A2 := by
    linear_combination tendsto_nhds_unique h₂ tendsto_gramTheta_E6dual_sub_one_div_exp
  rw [hθ τ, eq_div_of_mul_eq ofReal_rootCount_sub_ne_zero hm]
  ring1

/-- The ratio `t = -3r_{A₂}(2) / (r_{E₆}(2) - 3r_{A₂}(2))` in `θ_{E₆^*} = θ_{A₂}³ + tc`. -/
private noncomputable def ratio : ℂ :=
  -3 * rootCount A2 / (rootCount E6 - 3 * rootCount A2)

private lemma ratio_ne_zero : ratio ≠ 0 :=
  div_ne_zero (by simpa using rootCount_A2_ne_zero) ofReal_rootCount_sub_ne_zero

private lemma ratio_sub_one_ne_zero : ratio - 1 ≠ 0 := by
  rw [ratio, div_sub_one ofReal_rootCount_sub_ne_zero]
  refine div_ne_zero (fun h ↦ rootCount_E6_ne_zero ?_) ofReal_rootCount_sub_ne_zero
  exact_mod_cast (by linear_combination -h : (rootCount E6 : ℂ) = 0)

private lemma gramTheta_E6dual_eq_ratio : gramTheta E6dual τ = pThree τ ^ 3 + ratio * cThree τ := by
  rw [gramTheta_E6dual_eq, ratio]
  ring1

/-- The form `V = (F - α₁³ - t(E - α₁³)) / (t(t - 1))`, which restricts to `c ⊗ c` along the
diagonal. -/
private noncomputable def formV : SiegelUpperHalfSpace (Fin 2) → ℂ :=
  (ratio * (ratio - 1))⁻¹ • (formF - alpha1 ^ 3 - ratio • (formE - alpha1 ^ 3))

/-- The form `S = (t²(E - α₁³) - (F - α₁³)) / (t(t - 1))`, which restricts to `p³ ⊗ c + c ⊗ p³`
along the diagonal. -/
private noncomputable def formS : SiegelUpperHalfSpace (Fin 2) → ℂ :=
  (ratio * (ratio - 1))⁻¹ • (ratio ^ 2 • (formE - alpha1 ^ 3) - (formF - alpha1 ^ 3))

private lemma formV_mem : formV ∈
    modularForms (TauCeti.detPowerRep ℂ 2 3) (Ibukiyama.gamma0 3) (psi3Rat (Fin 2) ^ (3 : ℤ)) :=
  smul_mem _ _ (sub_mem (sub_mem formF_mem alpha1_pow_three_mem_zpow)
    (smul_mem _ _ (sub_mem formE_mem alpha1_pow_three_mem_zpow)))

private lemma formS_mem : formS ∈
    modularForms (TauCeti.detPowerRep ℂ 2 3) (Ibukiyama.gamma0 3) (psi3Rat (Fin 2) ^ (3 : ℤ)) :=
  smul_mem _ _ (sub_mem (smul_mem _ _ (sub_mem formE_mem alpha1_pow_three_mem_zpow))
    (sub_mem formF_mem alpha1_pow_three_mem_zpow))

private lemma taylorCoeff_zero_formV : taylorCoeff formV 0 τ ω = cThree τ * cThree ω := by
  rw [taylorCoeff_zero, formV]
  simp only [Pi.smul_apply, Pi.sub_apply, Pi.pow_apply, smul_eq_mul,
    taylorCoeff_zero.symm.trans taylorCoeff_zero_formE,
    taylorCoeff_zero.symm.trans taylorCoeff_zero_formF,
    taylorCoeff_zero.symm.trans taylorCoeff_zero_alpha1, gramTheta_E6dual_eq_ratio, cThree, pThree]
  rw [inv_mul_eq_iff_eq_mul₀ (mul_ne_zero ratio_ne_zero ratio_sub_one_ne_zero)]
  ring1

private lemma taylorCoeff_zero_formS :
    taylorCoeff formS 0 τ ω = pThree τ ^ 3 * cThree ω + cThree τ * pThree ω ^ 3 := by
  rw [taylorCoeff_zero, formS]
  simp only [Pi.smul_apply, Pi.sub_apply, Pi.pow_apply, smul_eq_mul,
    taylorCoeff_zero.symm.trans taylorCoeff_zero_formE,
    taylorCoeff_zero.symm.trans taylorCoeff_zero_formF,
    taylorCoeff_zero.symm.trans taylorCoeff_zero_alpha1, gramTheta_E6dual_eq_ratio, cThree, pThree]
  rw [inv_mul_eq_iff_eq_mul₀ (mul_ne_zero ratio_ne_zero ratio_sub_one_ne_zero)]
  ring1

private lemma adjoin_eq_adjoin_of_eq {A : Type*} [CommRing A] [Algebra ℂ A] {a b d v s g : A}
    {t : ℂ} (ht₀ : t ≠ 0) (ht₁ : t - 1 ≠ 0)
    (hv : v = (t * (t - 1))⁻¹ • ((18⁻¹ : ℂ) • (b + (10 : ℂ) • a ^ 3 - d) - a ^ 3 -
      t • ((2⁻¹ : ℂ) • (b + (10 : ℂ) • a ^ 3 + d) - a ^ 3)))
    (hs : s = (t * (t - 1))⁻¹ • (t ^ 2 • ((2⁻¹ : ℂ) • (b + (10 : ℂ) • a ^ 3 + d) - a ^ 3) -
      ((18⁻¹ : ℂ) • (b + (10 : ℂ) • a ^ 3 - d) - a ^ 3))) :
    Algebra.adjoin ℂ {a, v, s, g} = Algebra.adjoin ℂ (Set.range ![a, b, g, d]) := by
  have hb : b = (1 + 9 * t) • s + (1 + 9 * t ^ 2) • v := by
    rw [hv, hs]
    match_scalars <;> field_simp <;> ring1
  have hd : d = (1 - 9 * t) • s + (1 - 9 * t ^ 2) • v - (8 : ℂ) • a ^ 3 := by
    rw [hv, hs]
    match_scalars <;> field_simp <;> ring1
  refine eq_of_forall_ge_iff fun _ ↦ ?_
  simp only [Algebra.adjoin_le_iff, Matrix.range_cons, Matrix.range_empty, Set.union_empty,
    Set.singleton_union, Set.insert_subset_iff, Set.singleton_subset_iff]
  refine and_congr_right fun _ ↦ ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩
  · rw [hb, hd]
    aesop (config := { enableSimp := false })
  · rw [hv, hs]
    aesop (config := { enableSimp := false })

private lemma adjoin_eq : Algebra.adjoin ℂ {alpha1, formV, formS, gamma4} =
    Algebra.adjoin ℂ (Set.range ![alpha1, beta3, gamma4, delta3]) :=
  adjoin_eq_adjoin_of_eq ratio_ne_zero ratio_sub_one_ne_zero rfl rfl

/-- The elliptic data of the induction along the diagonal at level 3: the functions `p = θ_{A₂}` and
`c = θ_{E₆} - θ_{A₂}³` of weights 1 and 3, whose monomials of weight `w` span the modular forms of
weight `w` on `Γ₁(3)` (their `q`-expansions have orders 0 and 1, and the Sturm bound of weight `w`
on `Γ₀(3)` is `⌊w/3⌋`), and the eta quotient `D = η(τ)⁶ η(3τ)⁶` of weight `6 = 4 + 2`, which
vanishes nowhere on `ℍ`. -/
noncomputable def diagonalDataThree : Ibukiyama.DiagonalData 3 where
  wp := 1
  wc := 3
  e := 3
  wG := 4
  p := pThree
  c := cThree
  D := etaQuotientLevelThree
  wp_pos := one_pos
  e_pos := three_pos
  wG_pos := four_pos
  wc_eq := rfl
  mem_span w f := by simpa using mem_span_pThree_cThree w f
  D_ne_zero := etaQuotientLevelThree_apply_ne_zero
  isBigO_D := isBigO_etaQuotientLevelThree_slash

private lemma exists_taylorCoeff_two_gamma4_eq : ∃ a ≠ 0, ∀ τ ω, taylorCoeff gamma4 2 τ ω =
    a * diagonalDataThree.D τ * diagonalDataThree.D ω := by
  rcases diagonalDataThree.exists_taylorCoeff_two_eq (isDetModCharacter_psi3Rat.zpow _)
    gamma4_mem_zpow (Ibukiyama.zpow_reflectionGamma0_mul_neg_one_zpow psi3Rat_reflectionGamma0)
    fun _ _ ↦ taylorCoeff_zero_gamma4 with ⟨a, ha⟩
  refine ⟨a, fun h ↦ ?_, ha⟩
  rcases exists_taylorCoeff_two_gamma4_ne_zero with ⟨T, hT⟩
  exact hT T T le_rfl le_rfl (by simp [ha, h])

private lemma exists_taylorCoeff_one_chi14_eq : ∃ b ≠ 0, ∀ τ ω, taylorCoeff chi14 1 τ ω =
    b * (diagonalDataThree.D τ * diagonalDataThree.D ω) ^ 2 * diagonalDataThree.anti τ ω := by
  rcases diagonalDataThree.exists_taylorCoeff_one_eq (isDetModCharacter_psi3Rat.zpow _)
    chi14_mem_zpow_add_one
    (Ibukiyama.zpow_add_one_reflectionGamma0_mul_neg_one_zpow psi3Rat_reflectionGamma0)
    with ⟨b, hb⟩
  refine ⟨b, fun h ↦ ?_, hb⟩
  rcases exists_taylorCoeff_one_chi14_ne_zero with ⟨τ, ω, hτω⟩
  exact hτω (by simp [hb, h])

/-- Ibukiyama's generators on `Γ₀(3)` along the diagonal, with the spaces `M_k(Γ₀(3), ψ₃^k)` and
`M_k(Γ₀(3), ψ₃^{k + 1})` for the forms of even and odd type: `α₁`, and the combinations `V` and `S`
of `α₁³`, `β₃` and `δ₃`, which restrict to `p ⊗ p`, `c ⊗ c` and `p³ ⊗ c + c ⊗ p³` on the diagonal,
`γ₄` with `f₀(γ₄) = f₁(γ₄) = 0` and `f₂(γ₄) = a D ⊗ D`, and `χ₁₄` with `f₀(χ₁₄) = 0` and
`f₁(χ₁₄) = b (D ⊗ D)² (p³ ⊗ c - c ⊗ p³)`. Here `a ≠ 0` and `b ≠ 0`, as `f₂(γ₄)` and `f₁(χ₁₄)` are
not identically zero. -/
noncomputable def generatorsThree : diagonalDataThree.Generators
    (fun k ↦ modularForms (TauCeti.detPowerRep ℂ 2 k) (Ibukiyama.gamma0 3) (psi3Rat (Fin 2) ^ k))
    (fun k ↦ modularForms (TauCeti.detPowerRep ℂ 2 k) (Ibukiyama.gamma0 3)
      (psi3Rat (Fin 2) ^ (k + 1))) where
  ψ k := psi3Rat (Fin 2) ^ k
  ψ' k := psi3Rat (Fin 2) ^ (k + 1)
  le_modularForms _ := le_rfl
  le_modularForms' _ := le_rfl
  isDetModCharacter k := isDetModCharacter_psi3Rat.zpow k
  isDetModCharacter' k := isDetModCharacter_psi3Rat.zpow (k + 1)
  mul_mem := mul_mem_modularForms_zpow_add_one
  U := alpha1
  V := formV
  S := formS
  G := gamma4
  χ := chi14
  a := exists_taylorCoeff_two_gamma4_eq.choose
  b := exists_taylorCoeff_one_chi14_eq.choose
  U_mem := alpha1_mem_zpow
  V_mem := formV_mem
  S_mem := formS_mem
  G_mem := gamma4_mem_zpow
  χ_mem := chi14_mem_zpow_add_one
  a_ne_zero := exists_taylorCoeff_two_gamma4_eq.choose_spec.1
  b_ne_zero := exists_taylorCoeff_one_chi14_eq.choose_spec.1
  taylorCoeff_zero_U _ _ := taylorCoeff_zero_alpha1
  taylorCoeff_zero_V _ _ := taylorCoeff_zero_formV
  taylorCoeff_zero_S _ _ := taylorCoeff_zero_formS
  taylorCoeff_G_of_lt_two i hi _ _ := by
    interval_cases i
    exacts [taylorCoeff_zero_gamma4, taylorCoeff_one_gamma4]
  taylorCoeff_two_G := exists_taylorCoeff_two_gamma4_eq.choose_spec.2
  taylorCoeff_zero_χ _ _ := Ibukiyama.taylorCoeff_eq_zero_of_mem_modularForms
    chi14_mem_cuspForms.1 (by norm_num [psi3Rat_reflectionGamma0])
  taylorCoeff_one_χ := exists_taylorCoeff_one_chi14_eq.choose_spec.2

private lemma mem_adjoin_of_mem
    (hF : F ∈ modularForms (TauCeti.detPowerRep ℂ 2 k) (Ibukiyama.gamma0 3) (psi3Rat (Fin 2) ^ k)) :
    F ∈ Algebra.adjoin ℂ (Set.range ![alpha1, beta3, gamma4, delta3]) :=
  adjoin_eq.le (generatorsThree.mem_adjoin_of_even hF
    (Ibukiyama.zpow_reflectionGamma0_mul_neg_one_zpow psi3Rat_reflectionGamma0))

private lemma exists_eq_chi14_mul_of_mem (hF : F ∈
    modularForms (TauCeti.detPowerRep ℂ 2 k) (Ibukiyama.gamma0 3) (psi3Rat (Fin 2) ^ (k + 1))) :
    ∃ H ∈ Algebra.adjoin ℂ (Set.range ![alpha1, beta3, gamma4, delta3]), F = chi14 * H := by
  rcases generatorsThree.exists_eq_mul_of_odd hF
    (Ibukiyama.zpow_add_one_reflectionGamma0_mul_neg_one_zpow psi3Rat_reflectionGamma0)
    with ⟨H, hH, rfl⟩
  exact ⟨H, adjoin_eq.le hH, rfl⟩

/-- **Ibukiyama's theorem on `Γ₀(3)`** (LMFDB `mf.siegel.family.gamma0_3`): `α₁`, `β₃`, `δ₃` are
modular forms on `Γ₀(3)` of weights 1, 3, 3 and character `ψ₃`, `γ₄` is a cusp form of weight 4,
`χ₁₄` is a cusp form of weight 14 and character `ψ₃`, and `α₁`, `β₃`, `γ₄`, `δ₃` are algebraically
independent; and with `C = ℂ[α₁², β₃², γ₄, δ₃²]`, the graded ring `M_*(Γ₀(3))` is the free
`C`-module with basis `1, α₁β₃, α₁δ₃, β₃δ₃, α₁χ₁₄, β₃χ₁₄, δ₃χ₁₄, α₁β₃δ₃χ₁₄`. It comes down to the
inclusion of `M_*(Γ₀(3))` in the sum
(`SiegelUpperHalfSpace.IbukiyamaThree.gamma0ThreeStructure_iff_le_iSup`), which the induction along
the diagonal proves. -/
lemma gamma0ThreeStructure : Gamma0ThreeStructure :=
  gamma0ThreeStructure_iff_le_iSup.mpr <| iSup_le fun k F hF ↦ by
    rcases Nat.even_or_odd k with hk | hk
    · have hFk : F ∈ modularForms (TauCeti.detPowerRep ℂ 2 k) (Ibukiyama.gamma0 3)
          (psi3Rat (Fin 2) ^ (k : ℤ)) := by
        rwa [psi3Rat_zpow_of_even (Fin 2) ((Int.even_natCast k).mpr hk)]
      exact mem_iSup_gamma0Three hFk (.inl ⟨hk, mem_adjoin_of_mem hFk⟩)
    · have hFk : F ∈ modularForms (TauCeti.detPowerRep ℂ 2 k) (Ibukiyama.gamma0 3)
          (psi3Rat (Fin 2) ^ ((k : ℤ) + 1)) := by
        rwa [psi3Rat_zpow_of_even (Fin 2) ((Int.odd_natCast k).mpr hk).add_one]
      exact mem_iSup_gamma0Three hFk (.inr ⟨hk, exists_eq_chi14_mul_of_mem hFk⟩)

/-- **Ibukiyama's theorem on `Γ₀(3)` with the character `ψ₃`** (LMFDB
`mf.siegel.family.gamma0_3_psi_3`): the generators are as in `Gamma0ThreeGenerators`, and with
`C = ℂ[α₁², β₃², γ₄, δ₃²]`, the module `⊕_k M_k(Γ₀(3), ψ₃)` is the free `C`-module with basis
`α₁, β₃, δ₃, α₁β₃δ₃, χ₁₄, α₁β₃χ₁₄, α₁δ₃χ₁₄, β₃δ₃χ₁₄`. It comes down to the inclusion of
`⊕_k M_k(Γ₀(3), ψ₃)` in the sum
(`SiegelUpperHalfSpace.IbukiyamaThree.gamma0ThreePsi3Structure_iff_le_iSup`), which the induction
along the diagonal proves. -/
lemma gamma0ThreePsi3Structure : Gamma0ThreePsi3Structure :=
  gamma0ThreePsi3Structure_iff_le_iSup.mpr <| iSup_le fun k F hF ↦ by
    rcases Nat.even_or_odd k with hk | hk
    · have hFk : F ∈ modularForms (TauCeti.detPowerRep ℂ 2 k) (Ibukiyama.gamma0 3)
          (psi3Rat (Fin 2) ^ ((k : ℤ) + 1)) := by
        rwa [psi3Rat_zpow_of_odd (Fin 2) ((Int.even_natCast k).mpr hk).add_one]
      exact mem_iSup_gamma0ThreePsi3 hFk (.inr ⟨hk, exists_eq_chi14_mul_of_mem hFk⟩)
    · have hFk : F ∈ modularForms (TauCeti.detPowerRep ℂ 2 k) (Ibukiyama.gamma0 3)
          (psi3Rat (Fin 2) ^ (k : ℤ)) := by
        rwa [psi3Rat_zpow_of_odd (Fin 2) ((Int.odd_natCast k).mpr hk)]
      exact mem_iSup_gamma0ThreePsi3 hFk (.inl ⟨hk, mem_adjoin_of_mem hFk⟩)

end SiegelUpperHalfSpace.IbukiyamaThree
