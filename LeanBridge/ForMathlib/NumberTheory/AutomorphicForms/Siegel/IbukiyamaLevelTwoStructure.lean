import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Siegel.DiagonalInduction
import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Siegel.IbukiyamaDirectSum
import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Siegel.IgusaFiltration
import LeanBridge.ForMathlib.NumberTheory.ModularForms.EtaQuotientLevelTwo
import LeanBridge.ForMathlib.NumberTheory.ModularForms.Gamma1TwoGenerators
import LeanBridge.ForMathlib.NumberTheory.ModularForms.QExpansionOrder

/-!
# Ibukiyama's structure theorem on `Γ₀(2)`

This file proves Ibukiyama's theorem on `Γ₀(2)` (LMFDB `mf.siegel.family.gamma0_2`),
`M_*(Γ₀(2)) = ℂ[X, Y, Z, K] ⊕ χ₁₉ ℂ[X, Y, Z, K]`, by the induction along the diagonal of
`DiagonalInduction.lean`. At the diagonal points `(τ, 0; 0, ω)` of `ℋ₂`, the forms `X` and `Z` are
`a(τ)a(ω)` and `c(τ)c(ω)` for `a = θ₃⁴(2 - λ)/2` and `c = θ₃⁸λ²/128`, so `a` and `c` are modular
forms of weights 2 and 4 on `Γ₁(2)`. As `a → 1` and `c(τ)/e^{2πiτ} → 2` at `i∞`, their q-orders are
0 and 1, and the Sturm bound gives `M_*(Γ₁(2)) = ℂ[a, c]`. On the diagonal, `(X² + 1024Z - Y)/32` is
`a² ⊗ c + c ⊗ a²`, the coefficients of `1` and `z` in `K` vanish and that of `z²` is a nonzero
multiple of `D ⊗ D` for the eta quotient `D = (η(τ)η(2τ))⁸`, and the coefficient of `z` in `χ₁₉` is
a nonzero multiple of `(D ⊗ D)² (a² ⊗ c - c ⊗ a²)`. So every form of even weight on `Γ₀(2)` is a
polynomial in `X`, `Z`, `(X² + 1024Z - Y)/32` and `K`, and every form of odd weight is `χ₁₉` times
one. With the algebraic independence of `X`, `Y`, `Z`, `K` and the directness of the sum, proved in
`IbukiyamaLevelTwoGenerators.lean` and `IbukiyamaDirectSum.lean`, this is the theorem.

## Main definitions

* `SiegelUpperHalfSpace.Ibukiyama.diagonalDataTwo`: the elliptic data of level 2, `a`, `c`, the
  exponent `e = 2` and the eta quotient `D`.
* `SiegelUpperHalfSpace.Ibukiyama.generatorsTwo`: the forms `X`, `Z`, `(X² + 1024Z - Y)/32`, `K` and
  `χ₁₉` for the induction along the diagonal.

## Main results

* `SiegelUpperHalfSpace.Ibukiyama.mem_span_factorX_pow_mul_factorZ_pow`: the modular forms on
  `Γ₁(2)` are polynomials in `a` and `c`.
* `SiegelUpperHalfSpace.Ibukiyama.gamma0TwoStructure` (LMFDB `mf.siegel.family.gamma0_2`):
  Ibukiyama's theorem on `Γ₀(2)`.
* `SiegelUpperHalfSpace.Ibukiyama.scalarModularForms_nineteen_gamma0_two_eq_span`:
  `M₁₉(Γ₀(2)) = ℂ χ₁₉`.

## References

* T. Ibukiyama, *On Siegel modular varieties of level 3*, Internat. J. Math. 2 (1991), 17–35.
* H. Aoki and T. Ibukiyama, *Simple graded rings of Siegel modular forms, differential operators and
  Borcherds products*, Internat. J. Math. 16 (2005), 249–279.
-/

open CongruenceSubgroup Complex Filter Real Topology UpperHalfPlane TauCeti ModularForm

namespace SiegelUpperHalfSpace.Ibukiyama

/-! ### The forms `a` and `c` on `Γ₁(2)` -/

/-- `a = θ₃⁴(2 - λ)/2 → 1` at `i∞`, as `θ₃ → 1` and `λ → 0`. -/
lemma tendsto_factorX : Tendsto (fun τ : ℍ ↦ factorX τ) atImInfty (𝓝 1) :=
  ((((tendsto_jacobiTheta_comap_im_atTop.pow 4).mul (tendsto_modularLambda.const_sub 2)).div_const
    2).comp tendsto_coe_atImInfty).mono_right (by norm_num)

/-- `c(τ)/e^{2πiτ} → 2` at `i∞` for `c = θ₃⁸λ²/128`, as `θ₃ → 1` and `λ(τ)/e^{πiτ} → 16`. -/
lemma tendsto_factorZ_div_exp :
    Tendsto (fun τ : ℍ ↦ factorZ τ / cexp (2 * π * I * τ)) atImInfty (𝓝 2) :=
  ((((tendsto_jacobiTheta_comap_im_atTop.pow 8).mul (tendsto_modularLambda_div_exp.pow 2)).div_const
    128).comp tendsto_coe_atImInfty |>.congr fun τ ↦ by
      simp only [Function.comp_apply, factorZ]
      rw [show (2 * π * I * τ : ℂ) = π * I * τ + π * I * τ by ring1, Complex.exp_add]
      ring1).mono_right (by norm_num)

/-- A form of weight `w` on `Γ₀(2)` that is `g(τ)g(ω)` on the diagonal, with `g(τ₀) ≠ 0`, makes `g`
a modular form of weight `w` on `Γ₁(2)`. -/
private lemma exists_coe_eq {w : ℕ} {F : SiegelUpperHalfSpace (Fin 2) → ℂ}
    (hF : F ∈ scalarModularForms w (gamma0 2)) {g : ℍ → ℂ}
    (hg : ∀ τ ω, taylorCoeff F 0 τ ω = g τ * g ω) {τ₀ : ℍ} (h : g τ₀ ≠ 0) :
    ∃ P : ModularForm (Gamma1 2) w, ⇑P = g :=
  ⟨pureFactor isDetModCharacter_one hF (fun _ hi ↦ absurd hi (Nat.not_lt_zero _)) g τ₀,
    coe_pureFactor isDetModCharacter_one hF _ hg h⟩

/-- **The modular forms on `Γ₁(2)` are polynomials in `a = θ₃⁴(2 - λ)/2` and `c = θ₃⁸λ²/128`**, of
weights 2 and 4: they are modular forms on `Γ₁(2)` as `X` and `Z` are `a(τ)a(ω)` and `c(τ)c(ω)` on
the diagonal, their q-orders are 0 and 1 by their limits at `i∞`, and the Sturm bound gives the
rest. The forms of odd weight vanish, as `-1 ∈ Γ₁(2)`. -/
lemma mem_span_factorX_pow_mul_factorZ_pow (w : ℕ) (f : ModularForm (Gamma1 2) w) : ⇑f ∈
    Submodule.span ℂ {h | ∃ a i, 2 * a + 4 * i = w ∧
      h = (fun τ : ℍ ↦ factorX τ) ^ a * (fun τ : ℍ ↦ factorZ τ) ^ i} := by
  rcases Nat.even_or_odd w with hw | hw
  · rcases ((tendsto_factorX.eventually_ne one_ne_zero).and
      (tendsto_factorZ_div_exp.eventually_ne two_ne_zero)).exists with ⟨τ₀, hX, hZ⟩
    rcases exists_coe_eq X_mem_gamma0_two (fun _ _ ↦ taylorCoeff_zero_X) hX with ⟨_, hP⟩
    rcases exists_coe_eq Z_mem_gamma0_two (fun _ _ ↦ taylorCoeff_zero_Z) (div_ne_zero_iff.mp hZ).1
      with ⟨_, hC⟩
    rw [← hP, ← hC]
    exact mem_span_pow_mul_pow (by decide)
      (qExpansion_order_eq_zero_of_tendsto (one_mem_strictPeriods_Gamma1_map 2)
        (tendsto_factorX.congr (congrFun hP.symm)) one_ne_zero)
      (qExpansion_order_eq_one_of_tendsto (one_mem_strictPeriods_Gamma1_map 2)
        (tendsto_factorZ_div_exp.congr fun τ ↦ by rw [hC]) two_ne_zero)
      (by norm_num) (even_iff_two_dvd.mp hw) (sturmBoundGamma0_two w).le f
  · simp [eq_zero_of_odd_of_dvd_two dvd_rfl hw.natCast f]

/-- The elliptic data of level 2 for the induction along the diagonal: the forms `a = θ₃⁴(2 - λ)/2`
and `c = θ₃⁸λ²/128` of weights 2 and 4 on `Γ₁(2)`, the exponent `e = 2`, and the eta quotient
`D = (η(τ)η(2τ))⁸` of weight 8. -/
noncomputable def diagonalDataTwo : DiagonalData 2 where
  wp := 2
  wc := 4
  e := 2
  wG := 6
  p τ := factorX τ
  c τ := factorZ τ
  D := etaQuotientLevelTwo
  wp_pos := two_pos
  e_pos := two_pos
  wG_pos := by norm_num
  wc_eq := rfl
  mem_span := mem_span_factorX_pow_mul_factorZ_pow
  D_ne_zero := etaQuotientLevelTwo_apply_ne_zero
  isBigO_D := isBigO_etaQuotientLevelTwo_slash

/-! ### Ibukiyama's generators along the diagonal -/

/-- On the diagonal, `(X² + 1024Z - Y)/32` is `a² ⊗ c + c ⊗ a²`, as `θ₃⁸(1 - λ) = a² - 32c`. -/
lemma taylorCoeff_zero_X_sq_add_Z_sub_Y {τ ω : ℍ} :
    taylorCoeff ((32⁻¹ : ℂ) • (X ^ 2 + (1024 : ℂ) • Z - Y)) 0 τ ω = factorX τ ^ 2 * factorZ ω +
      factorZ τ * factorX ω ^ 2 := by
  rw [taylorCoeff_zero]
  simp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply, Pi.pow_apply]
  rw [← taylorCoeff_zero (F := X), ← taylorCoeff_zero (F := Z), ← taylorCoeff_zero (F := Y),
    taylorCoeff_zero_X, taylorCoeff_zero_Z, taylorCoeff_zero_Y]
  simp only [factorX, factorZ, factorY]
  ring1

/-- The coefficient of `z²` in `K` along the diagonal is a nonzero multiple of `D ⊗ D`, as it does
not vanish at `(i, i)` (`SiegelUpperHalfSpace.Ibukiyama.taylorCoeff_two_K`). -/
private lemma exists_taylorCoeff_two_K_eq :
    ∃ a ≠ 0, ∀ τ ω : ℍ, taylorCoeff K 2 τ ω = a * diagonalDataTwo.D τ * diagonalDataTwo.D ω := by
  rcases diagonalDataTwo.exists_taylorCoeff_two_eq isDetModCharacter_one K_mem_gamma0_two
    (by norm_num [diagonalDataTwo]) fun _ _ ↦ taylorCoeff_zero_K with ⟨a, ha⟩
  refine ⟨a, fun h ↦ ?_, ha⟩
  simpa [taylorCoeff_two_K, h, sub_eq_zero, jacobiTheta_ne_zero (τ := I) (by simp)] using
    ha UpperHalfPlane.I UpperHalfPlane.I

/-- The coefficient of `z` in `χ₁₉` along the diagonal is a nonzero multiple of
`(D ⊗ D)² (a² ⊗ c - c ⊗ a²)`, as it does not vanish everywhere. -/
private lemma exists_taylorCoeff_one_chi19_eq : ∃ b ≠ 0, ∀ τ ω : ℍ, taylorCoeff chi19 1 τ ω =
    b * (diagonalDataTwo.D τ * diagonalDataTwo.D ω) ^ 2 * diagonalDataTwo.anti τ ω := by
  rcases diagonalDataTwo.exists_taylorCoeff_one_eq isDetModCharacter_one
    chi19_mem_scalarModularForms (by norm_num [diagonalDataTwo]) with ⟨b, hb⟩
  refine ⟨b, fun h ↦ ?_, hb⟩
  rcases exists_taylorCoeff_one_chi19_ne_zero with ⟨τ, ω, hτω⟩
  exact hτω (by simp [hb, h])

/-- Ibukiyama's generators on `Γ₀(2)` for the induction along the diagonal, with trivial characters:
`U = X`, `V = Z`, `S = (X² + 1024Z - Y)/32`, `G = K` and `χ = χ₁₉`. -/
noncomputable def generatorsTwo : diagonalDataTwo.Generators
    (fun k ↦ scalarModularForms k (gamma0 2)) fun k ↦ scalarModularForms k (gamma0 2) where
  ψ _ := 1
  ψ' _ := 1
  le_modularForms _ := le_rfl
  le_modularForms' _ := le_rfl
  isDetModCharacter _ := isDetModCharacter_one
  isDetModCharacter' _ := isDetModCharacter_one
  mul_mem := mul_mem_scalarModularForms
  U := X
  V := Z
  S := (32⁻¹ : ℂ) • (X ^ 2 + (1024 : ℂ) • Z - Y)
  G := K
  χ := chi19
  a := exists_taylorCoeff_two_K_eq.choose
  b := exists_taylorCoeff_one_chi19_eq.choose
  U_mem := X_mem_gamma0_two
  V_mem := Z_mem_gamma0_two
  S_mem := Submodule.smul_mem _ _ (sub_mem (add_mem (pow_mem_scalarModularForms X_mem_gamma0_two 2)
    (Submodule.smul_mem _ _ Z_mem_gamma0_two)) Y_mem_gamma0_two)
  G_mem := K_mem_gamma0_two
  χ_mem := chi19_mem_scalarModularForms
  a_ne_zero := exists_taylorCoeff_two_K_eq.choose_spec.1
  b_ne_zero := exists_taylorCoeff_one_chi19_eq.choose_spec.1
  taylorCoeff_zero_U _ _ := taylorCoeff_zero_X
  taylorCoeff_zero_V _ _ := taylorCoeff_zero_Z
  taylorCoeff_zero_S _ _ := taylorCoeff_zero_X_sq_add_Z_sub_Y
  taylorCoeff_G_of_lt_two i hi _ _ := by
    interval_cases i
    exacts [taylorCoeff_zero_K,
      taylorCoeff_eq_zero_of_odd_of_mem_gamma0 K_mem_gamma0_two (by decide)]
  taylorCoeff_two_G := exists_taylorCoeff_two_K_eq.choose_spec.2
  taylorCoeff_zero_χ _ _ :=
    taylorCoeff_eq_zero_of_odd_of_mem_gamma0 chi19_mem_scalarModularForms (by decide)
  taylorCoeff_one_χ := exists_taylorCoeff_one_chi19_eq.choose_spec.2

/-! ### The structure theorem -/

/-- **Ibukiyama's theorem on `Γ₀(2)`** (LMFDB `mf.siegel.family.gamma0_2`): `X`, `Y`, `Z`, `K` are
modular forms of weights 2, 4, 4, 6 on `Γ₀(2)` and `χ₁₉` is a cusp form of weight 19, the forms `X`,
`Y`, `Z`, `K` are algebraically independent, and `M_*(Γ₀(2)) = ℂ[X, Y, Z, K] ⊕ χ₁₉ ℂ[X, Y, Z, K]`.
By the induction along the diagonal, a form of even weight is a polynomial in `X`, `Z`,
`(X² + 1024Z - Y)/32` and `K`, and a form of odd weight is `χ₁₉` times one. -/
lemma gamma0TwoStructure : Gamma0TwoStructure := by
  have h (i : Fin 4) : ![X, Y, Z, K] i ∈ Algebra.adjoin ℂ (Set.range ![X, Y, Z, K]) :=
    Algebra.subset_adjoin (Set.mem_range_self i)
  have hS : Algebra.adjoin ℂ {generatorsTwo.U, generatorsTwo.V, generatorsTwo.S, generatorsTwo.G} ≤
      Algebra.adjoin ℂ (Set.range ![X, Y, Z, K]) :=
    Algebra.adjoin_le (Set.insert_subset (h 0) (Set.insert_subset (h 2) (Set.insert_subset
      (Subalgebra.smul_mem _ (sub_mem (add_mem (pow_mem (h 0) 2) (Subalgebra.smul_mem _ (h 2) _))
        (h 1)) _) (Set.singleton_subset_iff.mpr (h 3)))))
  refine gamma0TwoStructure_iff_le_iSup.mpr (iSup_le fun k F hF ↦ ?_)
  rcases Nat.even_or_odd k with hk | hk
  · exact Submodule.mem_iSup_of_mem 0 ⟨F, hS (generatorsTwo.mem_adjoin_of_even hF
      (by simp [generatorsTwo, hk.neg_one_pow])), by simp⟩
  · rcases generatorsTwo.exists_eq_mul_of_odd hF (by simp [generatorsTwo, hk.neg_one_pow]) with
      ⟨H, hH, rfl⟩
    exact Submodule.mem_iSup_of_mem 1 ⟨H, hS hH, rfl⟩

/-- **The modular forms of weight 19 on `Γ₀(2)` are the multiples of `χ₁₉`**: for `F` of weight 19,
`f₁(F)` is a multiple of `f₁(χ₁₉)`, and the other Taylor coefficients of `F` minus that multiple of
`χ₁₉` vanish, by parity for the even ones and by weight for `f_{2j + 1}`, `j ≥ 1`, whose polynomial
has weight `-6j`. -/
lemma scalarModularForms_nineteen_gamma0_two_eq_span :
    scalarModularForms 19 (gamma0 2) = Submodule.span ℂ {chi19} := by
  refine le_antisymm (fun F hF ↦ ?_)
    ((Submodule.span_singleton_le_iff_mem _ _).mpr chi19_mem_scalarModularForms)
  rcases exists_taylorCoeff_one_chi19_eq with ⟨b, _, hχ⟩
  rcases diagonalDataTwo.exists_taylorCoeff_one_eq isDetModCharacter_one hF
    (by norm_num [diagonalDataTwo]) with ⟨c, hc⟩
  have hG : F - (c / b) • chi19 ∈ scalarModularForms 19 (gamma0 2) :=
    sub_mem hF (Submodule.smul_mem _ _ chi19_mem_scalarModularForms)
  refine Submodule.mem_span_singleton.mpr ⟨c / b, (sub_eq_zero.mp ?_).symm⟩
  refine eq_zero_of_taylorCoeff hG.1 fun i ↦ Nat.strong_induction_on i fun i ih ↦ ?_
  rcases Nat.even_or_odd' i with ⟨j, rfl | rfl⟩
  · exact fun _ _ ↦ taylorCoeff_eq_zero_of_odd_of_mem_gamma0 hG ⟨9 + j, by omega⟩
  · rcases j with _ | _
    · intro τ ω
      rw [mul_zero, zero_add, taylorCoeff_sub hF.1 (chi19_mem_scalarModularForms.1.const_smul _),
        taylorCoeff_const_smul, hc, hχ, sub_eq_zero]
      field_simp
    · rcases diagonalDataTwo.exists_taylorCoeff_eq_of_odd isDetModCharacter_one hG (by norm_num) ih
        with ⟨P, hP, h⟩
      have hP₀ : P = 0 := hP.eq_zero_of_no_monomials fun _ hn ↦ by
        simp [diagonalDataTwo, Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_three] at hn
        omega
      exact fun τ ω ↦ by rw [h, hP₀, map_zero, mul_zero]

end SiegelUpperHalfSpace.Ibukiyama
