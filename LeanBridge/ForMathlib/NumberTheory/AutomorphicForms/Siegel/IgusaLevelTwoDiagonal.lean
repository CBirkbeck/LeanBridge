import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Siegel.IgusaLevelTwoLeadingForm
import LeanBridge.ForMathlib.NumberTheory.ModularForms.GammaTwoForms
import LeanBridge.ForMathlib.NumberTheory.ModularForms.NonvanishingDivision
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
of weight `k + ν - 6n` on `Γ(2)`. If `k + ν < 6n`, it is zero, and so is `f_ν`.

## Main definitions

* `SiegelUpperHalfSpace.IgusaLevelTwo.thetaThreeFourth`: `θ₃⁴`, a modular form of weight 2 on
  `Γ(2)`.
* `SiegelUpperHalfSpace.IgusaLevelTwo.thetaFourFourth`: `θ₄⁴`, a modular form of weight 2 on `Γ(2)`.

## Main results

* `SiegelUpperHalfSpace.IgusaLevelTwo.mem_span_thetaThreeFourth_pow_mul_thetaFourFourth_pow`: the
  forms of weight `w` on `Γ(2)` are combinations of the monomials `θ₃^{4a} θ₄^{4i}` with
  `2a + 2i = w`.
* `SiegelUpperHalfSpace.IgusaLevelTwo.taylorCoeff_eq_zero_of_lt`: `f_ν = 0` if `k + ν < 6n`.

## References

* J.-I. Igusa, *On Siegel modular forms of genus two (II)*, Amer. J. Math. 86 (1964), 392–412.
-/

open Filter Real Topology UpperHalfPlane TauCeti

open scoped MatrixGroups ModularForm

variable {k : ℤ} {ν n : ℕ} (σ : SL(2, ℤ)) {F : SiegelUpperHalfSpace (Fin 2) → ℂ} {τ ω : ℍ}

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

end SiegelUpperHalfSpace.IgusaLevelTwo
