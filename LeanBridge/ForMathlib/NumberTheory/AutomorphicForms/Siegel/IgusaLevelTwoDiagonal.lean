import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Siegel.IgusaLevelTwoLeadingForm
import LeanBridge.ForMathlib.NumberTheory.ModularForms.GammaTwoForms
import LeanBridge.ForMathlib.NumberTheory.ModularForms.NonvanishingDivision
import LeanBridge.ForMathlib.NumberTheory.ModularForms.SymmetricTensors
import TauCeti.NumberTheory.ModularForms.FiniteDimensional

/-!
# Modular forms on `Γ(2)` from Siegel modular forms on `Γ[2]`

At the diagonal points `diag(τ, ω)` of `ℋ₂`, the theta constants of characteristics `[00; 00]` and
`[00; 01]` are `θ₃(τ)θ₃(ω)` and `θ₃(τ)θ₄(ω)`. So the leading forms at `ν = 0` and `τ₀ = i` of the
Siegel modular forms `x 0` and `x 1` of weight 2 on `Γ[2]`, the fourth powers of these theta
constants, are `θ₃(i)⁴ θ₃⁴` and `θ₃(i)⁴ θ₄⁴`, and dividing by `θ₃(i)⁴ ≠ 0` makes `θ₃⁴` and `θ₄⁴`
modular forms of weight 2 on `Γ(2)`. As `θ₃⁴ → 1` and `(θ₃⁴ - θ₄⁴)(τ) = θ₃(τ)⁴ λ(τ)` with
`λ(τ) / e^{πiτ} → 16` at `i∞`, Sturm's bound on `Γ(2)` makes the monomials `θ₃^{4a} θ₄^{4i}` with
`2a + 2i = w` span the forms of weight `w` on `Γ(2)`. Let `F` be a Siegel modular form of weight `k`
on `Γ[2]` whose Taylor coefficients `f_i` along the diagonal vanish for `i < ν`, and let
`n = ⌈ν / 4⌉`, or `⌈(ν + 3) / 4⌉` if `k` is odd. Then `f_ν(τ, ·) ∣_{k + ν} σ = O(e^{-πn Im(ω)})` at
`i∞` for every `σ ∈ SL(2, ℤ)`, which is `O((η¹² ∣_6 σ)^n)`, so `f_ν(τ, ·) / η¹²ⁿ` is a modular form
of weight `k + ν - 6n` on `Γ(2)`. If `k + ν < 6n`, it is zero, and so is `f_ν`. Otherwise, if
`k + ν = 6n + 2j`, then `f_ν(τ, ω) / (η(τ)¹² η(ω)¹²)^n` is a modular form of weight `2j` on `Γ(2)`
in `ω`, and in `τ` as well by the swap of the variables, so it is a homogeneous polynomial of degree
`j` in the four Segre products `θ₃⁴(τ) θ₃⁴(ω)`, `θ₃⁴(τ) θ₄⁴(ω)`, `θ₄⁴(τ) θ₃⁴(ω)` and
`θ₄⁴(τ) θ₄⁴(ω)`. If `2k < ν`, then `k + i < 6n` holds at every `i ≥ ν` as well, so every `f_i`
vanishes and `F = 0`.

## Main definitions

* `SiegelUpperHalfSpace.IgusaLevelTwo.thetaThreeFourth`: `θ₃⁴`, a modular form of weight 2 on
  `Γ(2)`.
* `SiegelUpperHalfSpace.IgusaLevelTwo.thetaFourFourth`: `θ₄⁴`, a modular form of weight 2 on `Γ(2)`.
* `SiegelUpperHalfSpace.IgusaLevelTwo.segre`: the four Segre products of `θ₃⁴` and `θ₄⁴`.

## Main results

* `SiegelUpperHalfSpace.IgusaLevelTwo.mem_span_thetaThreeFourth_pow_mul_thetaFourFourth_pow`: the
  forms of weight `w` on `Γ(2)` are combinations of the monomials `θ₃^{4a} θ₄^{4i}` with
  `2a + 2i = w`.
* `SiegelUpperHalfSpace.IgusaLevelTwo.taylorCoeff_eq_zero_of_lt`: `f_ν = 0` if `k + ν < 6n`.
* `SiegelUpperHalfSpace.IgusaLevelTwo.exists_taylorCoeff_eq_pow_mul_aeval`: if `k + ν = 6n + 2j`,
  then `f_ν` is `(η(τ)¹² η(ω)¹²)^n` times a homogeneous polynomial of degree `j` in the Segre
  products.
* `SiegelUpperHalfSpace.IgusaLevelTwo.eq_zero_of_two_mul_lt`: `F = 0` if `f_i = 0` for every `i < ν`
  and `2k < ν`.

## References

* J.-I. Igusa, *On Siegel modular forms of genus two (II)*, Amer. J. Math. 86 (1964), 392–412.
-/

open Filter Real Topology UpperHalfPlane TauCeti

open MvPolynomial (aeval)

open scoped MatrixGroups ModularForm

variable {k : ℤ} {ν n j : ℕ} (σ : SL(2, ℤ)) {F : SiegelUpperHalfSpace (Fin 2) → ℂ} {τ ω : ℍ}

namespace SiegelUpperHalfSpace.IgusaLevelTwo

/-- **`θ₃⁴`**, a modular form of weight 2 on `Γ(2)`: the leading form of `x 0` at `ν = 0` and
`τ₀ = i` is `θ₃(i)⁴ θ₃⁴`. -/
noncomputable def thetaThreeFourth : ModularForm (CongruenceSubgroup.Gamma 2) 2 :=
  (((jacobiTheta UpperHalfPlane.I ^ 4)⁻¹ • leadingFormGamma2 (x_mem_scalarModularForms 0)
    (ν := 0) nofun UpperHalfPlane.I).mcast (by simp)).copy (fun τ ↦ jacobiTheta τ ^ 4) <|
      funext fun τ ↦ by
        rw [ModularForm.mcast_apply, smul_apply, leadingFormGamma2_apply, taylorCoeff_zero,
          smul_eq_mul, eq_inv_mul_iff_mul_eq₀ <| pow_ne_zero 4 <|
            jacobiTheta_ne_zero UpperHalfPlane.I.im_pos]
        simp [x, thetaEven, evenChar, Ibukiyama.theta_diagonalPoint,
          Ibukiyama.thetaDiag_zero_zero, mul_pow]

/-- **`θ₄⁴`**, a modular form of weight 2 on `Γ(2)`: the leading form of `x 1` at `ν = 0` and
`τ₀ = i` is `θ₃(i)⁴ θ₄⁴`. -/
noncomputable def thetaFourFourth : ModularForm (CongruenceSubgroup.Gamma 2) 2 :=
  (((jacobiTheta UpperHalfPlane.I ^ 4)⁻¹ • leadingFormGamma2 (x_mem_scalarModularForms 1)
    (ν := 0) nofun UpperHalfPlane.I).mcast (by simp)).copy (fun τ ↦ jacobiThetaFour 0 τ ^ 4) <|
      funext fun τ ↦ by
        rw [ModularForm.mcast_apply, smul_apply, leadingFormGamma2_apply, taylorCoeff_zero,
          smul_eq_mul, eq_inv_mul_iff_mul_eq₀ <| pow_ne_zero 4 <|
            jacobiTheta_ne_zero UpperHalfPlane.I.im_pos]
        simp [x, thetaEven, evenChar, Ibukiyama.theta_diagonalPoint,
          Ibukiyama.thetaDiag_zero_zero, Ibukiyama.thetaDiag_zero_one, mul_pow]

/-- The form `thetaThreeFourth` is `θ₃⁴`. -/
@[simp]
lemma coe_thetaThreeFourth : ⇑thetaThreeFourth = fun τ : ℍ ↦ jacobiTheta τ ^ 4 :=
  rfl

/-- The form `thetaFourFourth` is `θ₄⁴`. -/
@[simp]
lemma coe_thetaFourFourth : ⇑thetaFourFourth = fun τ : ℍ ↦ jacobiThetaFour 0 τ ^ 4 :=
  rfl

/-- **The forms on `Γ(2)` are polynomials in `θ₃⁴` and `θ₄⁴`**: every form of weight `w` on `Γ(2)`
is a combination of the monomials `θ₃^{4a} θ₄^{4i}` with `2a + 2i = w`, by Sturm's bound, as
`θ₃⁴ → 1` and `(θ₃⁴ - θ₄⁴)(τ) / e^{πiτ} = θ₃(τ)⁴ λ(τ) / e^{πiτ} → 16` at `i∞`. -/
lemma mem_span_thetaThreeFourth_pow_mul_thetaFourFourth_pow (w : ℕ)
    (f : ModularForm (CongruenceSubgroup.Gamma 2) w) :
    ⇑f ∈ Submodule.span ℂ {h | ∃ a i, 2 * a + 2 * i = w ∧
      h = (fun τ : ℍ ↦ jacobiTheta τ ^ 4) ^ a * (fun τ : ℍ ↦ jacobiThetaFour 0 τ ^ 4) ^ i} := by
  have hθ : Tendsto (fun τ : ℍ ↦ jacobiTheta τ ^ 4) atImInfty (𝓝 1) := by
    simpa using (tendsto_jacobiTheta_comap_im_atTop.comp tendsto_coe_atImInfty).pow 4
  refine ModularForm.mem_span_pow_mul_pow_of_Gamma_two thetaThreeFourth thetaFourFourth
    (ModularForm.qExpansion_order_eq_zero_of_tendsto_of_Gamma_two hθ one_ne_zero)
    (ModularForm.qExpansion_order_eq_one_of_tendsto_of_Gamma_two ((hθ.mul
      (ModularForm.tendsto_modularLambda_div_exp.comp tendsto_coe_atImInfty)).congr fun τ ↦ ?_)
      (by norm_num)) w f
  simp only [Function.comp_apply, FunLike.coe_sub, Pi.sub_apply, coe_thetaThreeFourth,
    coe_thetaFourFourth, Ibukiyama.jacobiThetaFour_pow_four]
  ring1

variable (τ) in
/-- The bound of `ModularForm.divPow` for the leading form of `F` and `η¹²`: if `f_i = 0` for every
`i < ν` and `n = ⌈ν / 4⌉`, or `⌈(ν + 3) / 4⌉` if `k` is odd, then
`f_ν(τ, ·) ∣_{k + ν} σ = O((η¹² ∣_6 σ)^n)` at `i∞`. -/
lemma isBigO_taylorCoeff_slash_etaTwelve_pow (hF : F ∈ scalarModularForms k principal)
    (hν : ∀ i < ν, ∀ τ ω, taylorCoeff F i τ ω = 0)
    (hn : n = if Even k then (ν + 3) / 4 else (ν + 6) / 4) :
    (taylorCoeff F ν τ ∣[k + ν] σ) =O[atImInfty]
      fun ω ↦ (⇑ModularForm.etaTwelve ∣[(6 : ℤ)] σ) ω ^ n := by
  refine (?_ : _ =O[atImInfty] fun ω : ℍ ↦ rexp (-π * n * ω.im)).trans <|
    ((ModularForm.isBigO_etaTwelve_slash σ).pow n).congr_left fun ω ↦ by
      rw [← Real.exp_natCast_mul]
      congr 1
      ring1
  split_ifs at hn with hk
  · rw [hn]
    exact IgusaLevelTwo.isBigO_taylorCoeff_slash σ τ hF hν
  · rw [hn]
    exact IgusaLevelTwo.isBigO_taylorCoeff_slash_of_odd σ τ hF (Int.not_even_iff_odd.mp hk) hν

/-- **The leading Taylor coefficient vanishes in low weight**: if `f_i = 0` for every `i < ν`,
`n = ⌈ν / 4⌉`, or `⌈(ν + 3) / 4⌉` if `k` is odd, and `k + ν < 6n`, then `f_ν = 0`, as
`f_ν(τ, ·) / η¹²ⁿ` is a modular form of negative weight `k + ν - 6n` on `Γ(2)`. -/
lemma taylorCoeff_eq_zero_of_lt (hF : F ∈ scalarModularForms k principal)
    (hν : ∀ i < ν, ∀ τ ω, taylorCoeff F i τ ω = 0)
    (hn : n = if Even k then (ν + 3) / 4 else (ν + 6) / 4) (h : k + ν < 6 * n) :
    taylorCoeff F ν τ ω = 0 := by
  have h₁ : taylorCoeff F ν τ ω / ModularForm.etaTwelve ω ^ n = 0 :=
    congr_fun (ModularForm.coe_eq_zero_of_neg_weight (by omega)
      (ModularForm.divPow (Subgroup.map_le_range _ _) ModularForm.etaTwelve_apply_ne_zero
        (f := leadingFormGamma2 hF hν τ) fun σ ↦
          isBigO_taylorCoeff_slash_etaTwelve_pow σ τ hF hν hn)) ω
  exact (div_eq_zero_iff.mp h₁).resolve_right
    (pow_ne_zero _ (ModularForm.etaTwelve_apply_ne_zero ω))

variable (τ ω) in
/-- **The Segre products** `θ₃⁴(τ) θ₃⁴(ω)`, `θ₃⁴(τ) θ₄⁴(ω)`, `θ₄⁴(τ) θ₃⁴(ω)` and `θ₄⁴(τ) θ₄⁴(ω)` of
`θ₃⁴` and `θ₄⁴`. -/
noncomputable def segre : Fin 4 → ℂ :=
  ![jacobiTheta τ ^ 4 * jacobiTheta ω ^ 4, jacobiTheta τ ^ 4 * jacobiThetaFour 0 ω ^ 4,
    jacobiThetaFour 0 τ ^ 4 * jacobiTheta ω ^ 4, jacobiThetaFour 0 τ ^ 4 * jacobiThetaFour 0 ω ^ 4]

variable (τ) in
/-- The leading form `f_ν(τ, ·)` divided by `(η(τ)¹² η¹²)^n`, a modular form of weight `2j` on
`Γ(2)` if `k + ν = 6n + 2j`. -/
private noncomputable def leadingQuotient (hF : F ∈ scalarModularForms k principal)
    (hν : ∀ i < ν, ∀ τ ω, taylorCoeff F i τ ω = 0)
    (hn : n = if Even k then (ν + 3) / 4 else (ν + 6) / 4) (hj : k + ν = 6 * n + 2 * j) :
    ModularForm (CongruenceSubgroup.Gamma 2) (2 * j : ℕ) :=
  ((ModularForm.etaTwelve τ ^ n)⁻¹ • ModularForm.divPow (Subgroup.map_le_range _ _)
    ModularForm.etaTwelve_apply_ne_zero (f := leadingFormGamma2 hF hν τ) fun σ ↦
      (isBigO_taylorCoeff_slash_etaTwelve_pow σ τ hF hν hn).congr_left fun _ ↦ rfl).mcast (by omega)

/-- The value `f_ν(τ, ω) / (η(τ)¹² η(ω)¹²)^n` of `leadingQuotient`. -/
private lemma leadingQuotient_apply (hF : F ∈ scalarModularForms k principal)
    (hν : ∀ i < ν, ∀ τ ω, taylorCoeff F i τ ω = 0)
    (hn : n = if Even k then (ν + 3) / 4 else (ν + 6) / 4) (hj : k + ν = 6 * n + 2 * j) :
    leadingQuotient τ hF hν hn hj ω =
      taylorCoeff F ν τ ω / (ModularForm.etaTwelve τ ^ n * ModularForm.etaTwelve ω ^ n) := by
  simp [leadingQuotient]
  ring1

/-- **The leading Taylor coefficient is a polynomial in the Segre products**: if `f_i = 0` for every
`i < ν`, `n = ⌈ν / 4⌉`, or `⌈(ν + 3) / 4⌉` if `k` is odd, and `k + ν = 6n + 2j`, then `f_ν(τ, ω)` is
`(η(τ)¹² η(ω)¹²)^n` times a homogeneous polynomial of degree `j` in the four Segre products of `θ₃⁴`
and `θ₄⁴`, as `f_ν(τ, ω) / (η(τ)¹² η(ω)¹²)^n` is a modular form of weight `2j` on `Γ(2)` in each
variable. -/
lemma exists_taylorCoeff_eq_pow_mul_aeval (hF : F ∈ scalarModularForms k principal)
    (hν : ∀ i < ν, ∀ τ ω, taylorCoeff F i τ ω = 0)
    (hn : n = if Even k then (ν + 3) / 4 else (ν + 6) / 4) (hj : k + ν = 6 * n + 2 * j) :
    ∃ P : MvPolynomial (Fin 4) ℂ, P.IsHomogeneous j ∧
      ∀ τ ω, taylorCoeff F ν τ ω = (η τ ^ 12 * η ω ^ 12) ^ n * aeval (segre τ ω) P := by
  have hg (ω : ℍ) : ∃ f : ModularForm (CongruenceSubgroup.Gamma 2) (2 * j : ℕ), ∀ τ,
      f τ = leadingQuotient τ hF hν hn hj ω := by
    refine ⟨(-1 : ℂ) ^ k • leadingQuotient ω (slash_mem_scalarModularForms_principal
      SymplecticGroup.coordSwap hF) (fun i hi _ _ ↦ by
        rw [taylorCoeff_slash_coordSwap, hν i hi, mul_zero]) hn hj, fun τ ↦ ?_⟩
    rw [smul_apply, leadingQuotient_apply, leadingQuotient_apply, taylorCoeff_slash_coordSwap,
      smul_eq_mul, ← mul_div_assoc, ← mul_assoc, ← mul_zpow]
    simp [mul_comm]
  rcases ModularForm.exists_isHomogeneous_forall_apply_eq_aeval_segre two_pos
    (mem_span_thetaThreeFourth_pow_mul_thetaFourFourth_pow (2 * j)) hg with ⟨P, hP, hPg⟩
  refine ⟨P, by simpa using hP, fun τ ω ↦ ?_⟩
  have h : taylorCoeff F ν τ ω / (ModularForm.etaTwelve τ ^ n * ModularForm.etaTwelve ω ^ n) =
      aeval (segre τ ω) P :=
    (leadingQuotient_apply hF hν hn hj).symm.trans (hPg τ ω)
  rw [div_eq_iff (mul_ne_zero (pow_ne_zero n (ModularForm.etaTwelve_apply_ne_zero τ))
    (pow_ne_zero n (ModularForm.etaTwelve_apply_ne_zero ω)))] at h
  rw [h, ModularForm.etaTwelve_apply, ModularForm.etaTwelve_apply]
  ring1

/-- The case `j = 0` of `exists_taylorCoeff_eq_pow_mul_aeval`: if `f_i = 0` for every `i < ν`,
`n = ⌈ν / 4⌉`, or `⌈(ν + 3) / 4⌉` if `k` is odd, and `k + ν = 6n`, then `f_ν(τ, ω)` is a constant
times `(η(τ)¹² η(ω)¹²)^n`. -/
lemma exists_taylorCoeff_eq_mul_pow (hF : F ∈ scalarModularForms k principal)
    (hν : ∀ i < ν, ∀ τ ω, taylorCoeff F i τ ω = 0)
    (hn : n = if Even k then (ν + 3) / 4 else (ν + 6) / 4) (hk : k + ν = 6 * n) :
    ∃ c : ℂ, ∀ τ ω, taylorCoeff F ν τ ω = c * (η τ ^ 12 * η ω ^ 12) ^ n := by
  rcases exists_taylorCoeff_eq_pow_mul_aeval hF hν hn (j := 0) (by omega) with ⟨P, hP, hPF⟩
  refine ⟨P.coeff 0, fun τ ω ↦ ?_⟩
  rw [hPF, MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (Nat.le_zero.mp hP.totalDegree_le)]
  simp [mul_comm]

/-- **A form on `Γ[2]` that vanishes to an order greater than twice its weight along the diagonal is
zero**: if `f_i = 0` for every `i < ν` and `2k < ν`, then `F = 0`, as `k + i < 6n` at every `i ≥ ν`
and `taylorCoeff_eq_zero_of_lt` makes every `f_i` vanish in turn. -/
lemma eq_zero_of_two_mul_lt (hF : F ∈ scalarModularForms k principal)
    (hν : ∀ i < ν, ∀ τ ω, taylorCoeff F i τ ω = 0) (h : 2 * k < ν) : F = 0 :=
  eq_zero_of_taylorCoeff hF.1 fun i ↦ i.strong_induction_on fun m ih ↦ (lt_or_ge m ν).elim (hν m)
    fun _ _ _ ↦ taylorCoeff_eq_zero_of_lt hF ih rfl (by split_ifs <;> omega)

end SiegelUpperHalfSpace.IgusaLevelTwo
