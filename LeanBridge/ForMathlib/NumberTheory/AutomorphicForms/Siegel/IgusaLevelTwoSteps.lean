import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Siegel.IgusaLevelTwoDiagonal
import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Siegel.ModularFormsMul

/-!
# The step forms of Igusa's structure theorem on `Γ[2]` along the diagonal

The forms `x₁₀ = ϑ₁₀⁴`, the minor `x₁x₄ - x₂x₃` and `χ₅ = ϑ₁ ⋯ ϑ₁₀` on `Γ[2]`, of weights 2, 4 and
5, vanish to the orders 4, 2 and 1 along the diagonal of `ℋ₂`, and their leading Taylor coefficients
are nonzero multiples of `η(τ)¹² η(ω)¹²`. The theta constant `ϑ₁₀ = θ₁₁₁₁` vanishes on the diagonal,
where its characteristic splits into two odd characteristics of degree 1, and its coefficient of `z`
at the points `(τ, z; z, ω)` is `-2πi η(τ)³ η(ω)³`, by `θ₁′(0|τ) = 2η(τ)³`. So the coefficient of
`z⁴` in `x₁₀` is `16π⁴ η(τ)¹² η(ω)¹²`, and as the nine other factors of `χ₅` are
`(θ₂θ₃θ₄)(τ)³ (θ₂θ₃θ₄)(ω)³ = 64 η(τ)⁹ η(ω)⁹` on the diagonal, the coefficient of `z` in `χ₅` is
`-128πi η(τ)¹² η(ω)¹²`. On the diagonal, `x₁, …, x₄` are the Segre products of `θ₃⁴` and `θ₄⁴`, so
the minor vanishes there, and its coefficient of `z²` is `λ′(τ) λ′(ω) θ₃(τ)⁸ θ₃(ω)⁸ / 2`, by
differentiating `θ₄⁴ = (1 - λ) θ₃⁴` for the modular lambda function `λ`. As the weight 4 and the
order 2 add up to 6, the weight of `η¹²`, this coefficient divided by `η(τ)¹² η(ω)¹²` is a modular
form of weight 0 on `Γ(2)` in each variable, hence a constant, and the constant is not zero, as `λ′`
does not vanish everywhere.

## Main definitions

* `SiegelUpperHalfSpace.IgusaLevelTwo.minor`: the minor `x₁x₄ - x₂x₃`, a form of weight 4 on `Γ[2]`.

## Main results

* `SiegelUpperHalfSpace.IgusaLevelTwo.taylorCoeff_four_x_nine`: the coefficient of `z⁴` in `x₁₀` is
  `16π⁴ η(τ)¹² η(ω)¹²`.
* `SiegelUpperHalfSpace.IgusaLevelTwo.taylorCoeff_two_minor`: the coefficient of `z²` in the minor
  is `λ′(τ) λ′(ω) θ₃(τ)⁸ θ₃(ω)⁸ / 2`.
* `SiegelUpperHalfSpace.IgusaLevelTwo.exists_taylorCoeff_two_minor`: the coefficient of `z²` in the
  minor is `c η(τ)¹² η(ω)¹²` for some `c ≠ 0`.
* `SiegelUpperHalfSpace.Ibukiyama.taylorCoeff_one_chi5`: the coefficient of `z` in `χ₅` is
  `-128πi η(τ)¹² η(ω)¹²`.
* `SiegelUpperHalfSpace.Ibukiyama.chi5_ne_zero`: `χ₅ ≠ 0`.

## References

* J.-I. Igusa, *On Siegel modular forms of genus two (II)*, Amer. J. Math. 86 (1964), 392–412.
-/

open Complex Real UpperHalfPlane TauCeti ModularForm

open MvPolynomial (aeval)

variable {τ ω : ℍ}

namespace SiegelUpperHalfSpace

/-! ### The theta constant `θ₁₁₁₁` -/

variable (τ) in
/-- `θ₁′(0|τ) = 2η(τ)³`: a copy of Tau Ceti's `TauCeti.deriv_jacobiThetaOne_zero_eq_eta` and its
proof, as its module `TauCeti.Analysis.SpecialFunctions.JacobiTheta.DerivativeFormula` has no build
files at the pinned revision. -/
private lemma deriv_jacobiThetaOne_zero_eq_eta : deriv (jacobiThetaOne · τ) 0 = 2 * η τ ^ 3 := by
  rw [(hasDerivAt_jacobiThetaOne_zero τ.im_pos).deriv, eta_eq_exp_mul_tprod, mul_pow,
    ← Complex.exp_natCast_mul, ← mul_assoc]
  congr 3
  ring1

/-- `θ₁₁₁₁` vanishes on the diagonal. -/
private lemma taylorCoeff_thetaConstant_one_one_of_lt :
    ∀ i < 1, taylorCoeff (thetaConstant ![1, 1] ![1, 1]) i τ ω = 0 :=
  fun _ hi ↦ by simp [Nat.lt_one_iff.mp hi, taylorCoeff_zero, thetaConstant_one_one_diagonalPoint]

namespace IgusaLevelTwo

/-! ### The forms `x₁, …, x₄` and `x₁₀` -/

/-- On the diagonal, `x₁, …, x₄` are the Segre products of `θ₃⁴` and `θ₄⁴`. -/
lemma taylorCoeff_zero_x (i : Fin 4) :
    taylorCoeff (x (Fin.castLE (by norm_num) i)) 0 τ ω = segre τ ω i := by
  fin_cases i <;> simp [taylorCoeff_zero, x, thetaEven, evenChar, Ibukiyama.theta_diagonalPoint,
    Ibukiyama.thetaDiag_zero_zero, Ibukiyama.thetaDiag_zero_one, mul_pow, segre]

/-- On the diagonal, a polynomial in `x₁, …, x₄` is the same polynomial in the Segre products. -/
lemma taylorCoeff_zero_aeval (P : MvPolynomial (Fin 4) ℂ) :
    taylorCoeff (aeval (fun i : Fin 4 ↦ x (Fin.castLE (by norm_num) i)) P) 0 τ ω =
      aeval (segre τ ω) P := by
  have h : segre τ ω = fun i ↦ x (Fin.castLE (by norm_num) i) (diagonalPoint τ ω) :=
    funext fun i ↦ (taylorCoeff_zero_x i).symm.trans taylorCoeff_zero
  rw [taylorCoeff_zero, h]
  exact MvPolynomial.comp_aeval_apply _ (Pi.evalAlgHom ℂ (fun _ ↦ ℂ) (diagonalPoint τ ω)) P

/-- `x₁₀ = ϑ₁₀⁴` vanishes to order 4 along the diagonal, as `ϑ₁₀ = θ₁₁₁₁` vanishes there. -/
lemma taylorCoeff_x_nine_of_lt : ∀ i < 4, ∀ τ ω, taylorCoeff (x 9) i τ ω = 0 :=
  fun _ hi _ _ ↦ taylorCoeff_pow_eq_zero_of_lt_mul (isHolomorphic_thetaConstant _ _)
    taylorCoeff_thetaConstant_one_one_of_lt hi

/-- **The leading Taylor coefficient of `x₁₀` along the diagonal**: at the points `(τ, z; z, ω)`,
the coefficient of `z⁴` in `x₁₀ = ϑ₁₀⁴` is `16π⁴ η(τ)¹² η(ω)¹²`, as the coefficient of `z` in
`ϑ₁₀ = θ₁₁₁₁` is `-(πi/2) θ₁′(0|τ) θ₁′(0|ω)` and `θ₁′(0|τ) = 2η(τ)³`. -/
lemma taylorCoeff_four_x_nine : taylorCoeff (x 9) 4 τ ω = 16 * π ^ 4 * (η τ ^ 12 * η ω ^ 12) := by
  refine (taylorCoeff_pow_mul_eq_pow (isHolomorphic_thetaConstant _ _)
    taylorCoeff_thetaConstant_one_one_of_lt).trans ?_
  rw [taylorCoeff_one_thetaConstant_one_one, deriv_jacobiThetaOne_zero_eq_eta,
    deriv_jacobiThetaOne_zero_eq_eta]
  linear_combination 16 * π ^ 4 * (η τ ^ 12 * η ω ^ 12) * I_pow_four

/-! ### The minor `x₁x₄ - x₂x₃` -/

/-- **The minor `x₁x₄ - x₂x₃`** of the forms `x₁, …, x₄` of weight 2 on `Γ[2]`. -/
noncomputable def minor : SiegelUpperHalfSpace (Fin 2) → ℂ :=
  x 0 * x 3 - x 1 * x 2

/-- The minor is a form of weight 4 on `Γ[2]`. -/
lemma minor_mem_scalarModularForms : minor ∈ scalarModularForms 4 principal := by
  simpa [minor, mul_one (1 : principal →* ℂˣ)] using sub_mem
    (mul_mem_modularForms (x_mem_scalarModularForms 0) (x_mem_scalarModularForms 3))
    (mul_mem_modularForms (x_mem_scalarModularForms 1) (x_mem_scalarModularForms 2))

/-- The minor vanishes to order 2 along the diagonal: there `x₁x₄ = x₂x₃ = θ₃⁴θ₄⁴ ⊗ θ₃⁴θ₄⁴`, and
`f₁ = 0` as the weight 4 is even. -/
lemma taylorCoeff_minor_of_lt : ∀ i < 2, ∀ τ ω, taylorCoeff minor i τ ω = 0 := by
  intro i hi τ ω
  interval_cases i
  · simp [taylorCoeff_zero, minor, x, thetaEven, evenChar, Ibukiyama.theta_diagonalPoint]
    ring1
  · exact IgusaLevelTwo.taylorCoeff_eq_zero_of_odd minor_mem_scalarModularForms ⟨2, by norm_num⟩

/-- On the diagonal, `θ[00; cd]⁴` is `θ(c/2, τ)⁴ θ(d/2, ω)⁴`, for `θ = jacobiTheta₂`. -/
private lemma taylorCoeff_zero_thetaConstant_pow_four (c d : ℤ) :
    taylorCoeff (thetaConstant ![0, 0] ![c, d] ^ 4) 0 τ ω =
      jacobiTheta₂ (c / 2) τ ^ 4 * jacobiTheta₂ (d / 2) ω ^ 4 := by
  rw [taylorCoeff_zero, Pi.pow_apply, thetaConstant_diagonalPoint
    (hasSum_cexp_jacobiTheta₂ 0 c τ.im_pos) (hasSum_cexp_jacobiTheta₂ 0 d ω.im_pos)]
  simp [mul_pow]

/-- The coefficient of `z²` of `θ[00; cd]⁴` along the diagonal is
`8 θ(c/2, τ)³ ∂_τθ(c/2, τ) θ(d/2, ω)³ ∂_ωθ(d/2, ω)`, for `θ = jacobiTheta₂`. -/
private lemma taylorCoeff_two_thetaConstant_pow_four (c d : ℤ) :
    taylorCoeff (thetaConstant ![0, 0] ![c, d] ^ 4) 2 τ ω =
      8 * (jacobiTheta₂ (c / 2) τ ^ 3 * deriv (jacobiTheta₂ (c / 2)) τ) *
        (jacobiTheta₂ (d / 2) ω ^ 3 * deriv (jacobiTheta₂ (d / 2)) ω) := by
  rw [taylorCoeff_two_pow (isHolomorphic_thetaConstant _ _) taylorCoeff_one_thetaConstant_zero_zero,
    taylorCoeff_zero, thetaConstant_diagonalPoint (hasSum_cexp_jacobiTheta₂ 0 c τ.im_pos)
    (hasSum_cexp_jacobiTheta₂ 0 d ω.im_pos), taylorCoeff_two_thetaConstant_zero_zero]
  simp
  ring1

variable (τ) in
/-- `θ₄⁴ = (1 - λ) θ₃⁴` for `θ₃ = θ(0, ·)`, `θ₄ = θ(1/2, ·)` and the modular lambda function `λ`. -/
private lemma jacobiTheta₂_one_half_pow_four :
    jacobiTheta₂ (1 / 2) τ ^ 4 = (1 - modularLambda τ) * jacobiTheta₂ 0 τ ^ 4 := by
  simpa [jacobiThetaFour_def, jacobiTheta_eq_jacobiTheta₂] using
    Ibukiyama.jacobiThetaFour_pow_four τ

variable (τ) in
/-- `θ₄³ θ₄′ = (1 - λ) θ₃³ θ₃′ - λ′ θ₃⁴ / 4`, by differentiating `θ₄⁴ = (1 - λ) θ₃⁴`. -/
private lemma jacobiTheta₂_one_half_pow_three_mul_deriv :
    jacobiTheta₂ (1 / 2) τ ^ 3 * deriv (jacobiTheta₂ (1 / 2)) τ =
      (1 - modularLambda τ) * (jacobiTheta₂ 0 τ ^ 3 * deriv (jacobiTheta₂ 0) τ) -
        deriv modularLambda τ * jacobiTheta₂ 0 τ ^ 4 / 4 := by
  have h : deriv (fun v ↦ jacobiTheta₂ (1 / 2) v ^ 4) τ =
      deriv (fun v ↦ (1 - modularLambda v) * jacobiTheta₂ 0 v ^ 4) τ :=
    (Filter.eventuallyEq_of_mem (isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos) fun v hv ↦
      jacobiTheta₂_one_half_pow_four ⟨v, hv⟩).deriv_eq
  rw [((differentiableAt_jacobiTheta₂_snd (1 / 2) τ.im_pos).hasDerivAt.fun_pow 4).deriv,
    (((differentiableAt_modularLambda τ.im_pos).hasDerivAt.const_sub 1).fun_mul
      ((differentiableAt_jacobiTheta₂_snd 0 τ.im_pos).hasDerivAt.fun_pow 4)).deriv] at h
  linear_combination h / 4

/-- **The coefficient of `z²` of the minor along the diagonal** is `λ′(τ) λ′(ω) θ₃(τ)⁸ θ₃(ω)⁸ / 2`:
it is `8 W(τ) W(ω)` for `W = θ₃⁴ θ₄³ θ₄′ - θ₄⁴ θ₃³ θ₃′`, and `W = -λ′ θ₃⁸ / 4` by differentiating
`θ₄⁴ = (1 - λ) θ₃⁴`. -/
lemma taylorCoeff_two_minor : taylorCoeff minor 2 τ ω =
    deriv modularLambda τ * deriv modularLambda ω * (jacobiTheta τ * jacobiTheta ω) ^ 8 / 2 := by
  have hG : minor = thetaConstant ![0, 0] ![0, 0] ^ 4 * thetaConstant ![0, 0] ![1, 1] ^ 4 -
      thetaConstant ![0, 0] ![0, 1] ^ 4 * thetaConstant ![0, 0] ![1, 0] ^ 4 :=
    rfl
  have hF (c d : ℤ) : IsHolomorphic (thetaConstant ![0, 0] ![c, d] ^ 4) :=
    (isHolomorphic_thetaConstant _ _).pow 4
  have h₁ (c d : ℤ) : taylorCoeff (thetaConstant ![0, 0] ![c, d] ^ 4) 1 τ ω = 0 :=
    taylorCoeff_one_pow_eq_zero (isHolomorphic_thetaConstant _ _)
      taylorCoeff_one_thetaConstant_zero_zero
  rw [hG, taylorCoeff_sub ((hF 0 0).mul (hF 1 1)) ((hF 0 1).mul (hF 1 0)), taylorCoeff_two_mul
    (hF 0 0) (hF 1 1) (h₁ 1 1), taylorCoeff_two_mul (hF 0 1) (hF 1 0) (h₁ 1 0)]
  simp only [taylorCoeff_zero_thetaConstant_pow_four, taylorCoeff_two_thetaConstant_pow_four,
    Int.cast_zero, Int.cast_one, zero_div, jacobiTheta₂_one_half_pow_four,
    jacobiTheta₂_one_half_pow_three_mul_deriv, jacobiTheta_eq_jacobiTheta₂]
  ring1

/-- **The minor vanishes to order exactly 2 along the diagonal**: its coefficient of `z²` is
`c η(τ)¹² η(ω)¹²` for some `c ≠ 0`, by `exists_taylorCoeff_eq_mul_pow`, as `taylorCoeff_two_minor`
does not vanish at `(τ, τ)` if `λ′(τ) ≠ 0`. -/
lemma exists_taylorCoeff_two_minor :
    ∃ c ≠ 0, ∀ τ ω, taylorCoeff minor 2 τ ω = c * (η τ ^ 12 * η ω ^ 12) := by
  rcases exists_taylorCoeff_eq_mul_pow minor_mem_scalarModularForms taylorCoeff_minor_of_lt (n := 1)
    (by decide) (by norm_num) with ⟨c, hc⟩
  refine ⟨c, fun h ↦ ?_, fun τ ω ↦ by simpa using hc τ ω⟩
  rcases Ibukiyama.exists_deriv_modularLambda_ne_zero with ⟨τ, hτ⟩
  simpa [h, taylorCoeff_two_minor, hτ, jacobiTheta_ne_zero τ.im_pos] using hc τ τ

end IgusaLevelTwo

namespace Ibukiyama

/-! ### The form `χ₅` -/

/-- **The leading Taylor coefficient of `χ₅` along the diagonal**: at the points `(τ, z; z, ω)`, the
coefficient of `z` in `χ₅` is `-128πi η(τ)¹² η(ω)¹²`, as the coefficient of `z` in `θ₁₁₁₁` is
`-(πi/2) θ₁′(0|τ) θ₁′(0|ω)`, the nine other factors are `(θ₂θ₃θ₄)(τ)³ (θ₂θ₃θ₄)(ω)³` on the diagonal,
and `θ₁′(0|τ) = (θ₂θ₃θ₄)(τ) = 2η(τ)³`. -/
lemma taylorCoeff_one_chi5 : taylorCoeff chi5 1 τ ω = -(128 * π * I) * (η τ ^ 12 * η ω ^ 12) := by
  let P : SiegelUpperHalfSpace (Fin 2) → ℂ := theta 0 0 0 0 * theta 0 0 0 1 * theta 0 0 1 0 *
    theta 0 0 1 1 * theta 0 1 0 0 * theta 0 1 1 0 * theta 1 0 0 0 * theta 1 0 0 1 * theta 1 1 0 0
  have hP : IsHolomorphic P :=
    ((((((((isHolomorphic_theta 0 0 0 0).mul (isHolomorphic_theta 0 0 0 1)).mul
      (isHolomorphic_theta 0 0 1 0)).mul (isHolomorphic_theta 0 0 1 1)).mul
        (isHolomorphic_theta 0 1 0 0)).mul (isHolomorphic_theta 0 1 1 0)).mul
          (isHolomorphic_theta 1 0 0 0)).mul (isHolomorphic_theta 1 0 0 1)).mul
            (isHolomorphic_theta 1 1 0 0)
  have hχ : chi5 = P * theta 1 1 1 1 :=
    rfl
  have h₀ : P (diagonalPoint τ ω) =
      (deriv (jacobiThetaOne · τ) 0 * deriv (jacobiThetaOne · ω) 0) ^ 3 := by
    simp [P, theta_diagonalPoint, thetaDiag_zero_zero, thetaDiag_zero_one, thetaDiag_one_zero,
      deriv_jacobiThetaOne_zero, jacobiThetaThree_zero]
    ring1
  rw [hχ, taylorCoeff_mul_add_eq_mul (p := 0) hP (isHolomorphic_theta 1 1 1 1) nofun
    taylorCoeff_thetaConstant_one_one_of_lt, taylorCoeff_zero, h₀,
    taylorCoeff_one_thetaConstant_one_one, deriv_jacobiThetaOne_zero_eq_eta,
    deriv_jacobiThetaOne_zero_eq_eta]
  ring1

/-- **`χ₅ ≠ 0`**, as its coefficient of `z` along the diagonal does not vanish. -/
lemma chi5_ne_zero : chi5 ≠ 0 := by
  intro h
  have h₁ : taylorCoeff chi5 1 UpperHalfPlane.I UpperHalfPlane.I = 0 := by
    simpa [h] using taylorCoeff_const_smul 0 (F := chi5) (i := 1) (τ := UpperHalfPlane.I)
      (ω := UpperHalfPlane.I)
  simp [taylorCoeff_one_chi5, eta_ne_zero (z := I) UpperHalfPlane.I.im_pos] at h₁

end Ibukiyama

end SiegelUpperHalfSpace
