import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Siegel.IbukiyamaLevelFourGenerators
import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Siegel.IbukiyamaPsiFour

/-!
# Ibukiyama's generators on `Γ₀(4)` with the character `ψ₄`

The forms `f₁(2Ω) = θ₀₀₀₀(2Ω)²`, `X`, `X(2Ω)` and `f₃(2Ω) = (θ₀₀₀₁ θ₀₀₁₀ θ₀₀₁₁)²(2Ω)` (LMFDB
`mf.siegel.family.gamma0_4_psi_4`) have weights `1, 2, 2, 3` on the kernel `Γ₀^{ψ₄}(4)` of the
character `ψ₄` of `Γ₀(4)`, an arithmetic group since `ψ₄` has finite image. This file proves that
their Jacobian `det(kᵢFᵢ, ∂Fᵢ/∂τ, ∂Fᵢ/∂z, ∂Fᵢ/∂ω)`, a form of weight `11`, is nonzero, so that the
Jacobian criterion makes them algebraically independent.

At the points `(τ, z; z, ω)` of `ℋ₂` none of the four forms has a term in `z`, since the theta
constants `θ₀₀cd` have none, so the coefficient of `z` in their Jacobian comes from their values on
the diagonal, their derivatives there and their coefficients of `z²`
(`SiegelUpperHalfSpace.taylorCoeff_one_jacobianDet`). In terms of Jacobi's theta constants `θ₃`,
`θ₄` and the modular lambda function `λ`, the four forms are `a(2τ)a(2ω)` on the diagonal for
`a = θ₃²`, `θ₃⁴(1 + λ)`, `θ₃⁴(2 - λ)/2` and `θ₃⁶(1 - λ)`, by the step `θ₃(τ)² + θ₄(τ)² = 2θ₃(2τ)²`,
`θ₃(τ)θ₄(τ) = θ₄(2τ)²` of the arithmetic-geometric mean for `X`, and their coefficients of `z²` come
from those of the theta constants, `2θ_c′(τ)θ_d′(ω)` with `θ_0 = θ₃` and `θ_1 = θ₄`. All the terms
in `θ₃′` cancel, and the coefficient of `z` in the Jacobian is
`6 (θ₃(2τ)θ₃(2ω))¹⁶ λ′(2τ)² λ′(2ω)² (λ(2τ) - λ(2ω))`. It is not identically zero: `θ₃` has no zeros
on `ℍ`, `λ′(τ) ≠ 0` at some point `τ`, and then `λ′(ω) ≠ 0` and `λ(ω) ≠ λ(τ)` at some `ω` near `τ`.

## Main results

* `SiegelUpperHalfSpace.Ibukiyama.jacobianDet_f1_comp_double_X_X_comp_double_f3_comp_double_ne_zero`
  (LMFDB `mf.siegel.family.gamma0_4_psi_4`): the Jacobian of `f₁(2Ω)`, `X`, `X(2Ω)`, `f₃(2Ω)` is
  nonzero.

By the Jacobian criterion, `f₁(2Ω)`, `X`, `X(2Ω)`, `f₃(2Ω)` are then algebraically independent
(LMFDB `mf.siegel.family.gamma0_4_psi_4`):
`SiegelUpperHalfSpace.Ibukiyama.algebraicIndependent_f1_comp_double_X_X_comp_double_f3_comp_double`.

## References

* H. Aoki and T. Ibukiyama, *Simple graded rings of Siegel modular forms, differential operators and
  Borcherds products*, Internat. J. Math. 16 (2005), 249–279.
-/

open Matrix SymplecticGroup Topology UpperHalfPlane TauCeti ModularForm

namespace SiegelUpperHalfSpace.Ibukiyama

variable {τ ω : ℍ} {w : ℂ}

/-! ### The group `ker ψ₄` -/

lemma isArithmetic_gamma0Psi4 : IsArithmetic gamma0Psi4 := by
  have h : Finite (psi4Rat (Fin 2)).range := by
    refine ((Set.finite_range (Units.map (Int.castRingHom ℂ).toMonoidHom)).subset ?_).to_subtype
    rintro _ ⟨_, rfl⟩
    exact ⟨_, rfl⟩
  exact (isArithmetic_Gamma0 4).map_subtype _

/-! ### Theta constants on the diagonal -/

private lemma jacobiTheta₂_zero_eq : jacobiTheta₂ 0 = jacobiTheta :=
  funext fun w ↦ (jacobiTheta_eq_jacobiTheta₂ w).symm

private lemma jacobiTheta₂_inv_two : jacobiTheta₂ 2⁻¹ = jacobiThetaFour 0 :=
  funext fun _ ↦ by simp [jacobiThetaFour_def]

variable (w) in
/-- The function `θ₃(w)²`, for Jacobi's theta constant `θ₃`: `f₁(2Ω)` is
`factorB (2 * τ) * factorB (2 * ω)` at the diagonal points `(τ, 0; 0, ω)` of `ℋ₂`
(`SiegelUpperHalfSpace.Ibukiyama.taylorCoeff_zero_f1_comp_double`). -/
noncomputable def factorB : ℂ :=
  jacobiTheta w ^ 2

variable (w) in
/-- The function `θ₃(w)⁶(1 - λ(w))`, for Jacobi's theta constant `θ₃` and the modular lambda
function `λ`: `f₃(2Ω)` is `factorF (2 * τ) * factorF (2 * ω)` at the diagonal points `(τ, 0; 0, ω)`
of `ℋ₂` (`SiegelUpperHalfSpace.Ibukiyama.taylorCoeff_zero_f3_comp_double`). -/
noncomputable def factorF : ℂ :=
  jacobiTheta w ^ 6 * (1 - modularLambda w)

variable (w) in
private noncomputable def factorQ : ℂ :=
  jacobiThetaFour 0 w ^ 4

/-- On the diagonal, `f₁(2Ω) = θ₀₀₀₀(2Ω)²` is `θ₃(2τ)²θ₃(2ω)²`. -/
lemma taylorCoeff_zero_f1_comp_double :
    taylorCoeff (f1 ∘ double) 0 τ ω = factorB (2 * τ) * factorB (2 * ω) := by
  rw [taylorCoeff_comp_double, pow_zero, one_mul, taylorCoeff_zero]
  simp [f1, theta_diagonalPoint, thetaDiag_zero_zero, mul_pow, factorB, twice]

/-- On the diagonal, `f₃(2Ω) = (θ₀₀₀₁ θ₀₀₁₀ θ₀₀₁₁)²(2Ω)` is `a(2τ)a(2ω)` for `a = θ₃⁶(1 - λ)`, as
`θ₄⁴ = (1 - λ)θ₃⁴`. -/
lemma taylorCoeff_zero_f3_comp_double :
    taylorCoeff (f3 ∘ double) 0 τ ω = factorF (2 * τ) * factorF (2 * ω) := by
  have h (v : ℍ) : jacobiTheta (2 * v) ^ 2 * factorQ (2 * v) = factorF (2 * v) := by
    have h₁ : factorQ (2 * v) = (1 - modularLambda (2 * v)) * jacobiTheta (2 * v) ^ 4 :=
      jacobiThetaFour_pow_four (twice v)
    rw [factorF, h₁]
    ring1
  rw [taylorCoeff_comp_double, pow_zero, one_mul, taylorCoeff_zero, ← h, ← h]
  simp [f3, theta_diagonalPoint, thetaDiag_zero_zero, thetaDiag_zero_one, factorQ, twice]
  ring1

/-! ### Derivatives on the diagonal -/

variable (τ) in
private lemma hasDerivAt_jacobiThetaFour :
    HasDerivAt (jacobiThetaFour 0) (deriv (jacobiThetaFour 0) τ) τ :=
  jacobiTheta₂_inv_two ▸ (differentiableAt_jacobiTheta₂_snd 2⁻¹ τ.im_pos).hasDerivAt

variable (τ) in
private lemma deriv_factorB : deriv factorB τ = 2 * jacobiTheta τ * deriv jacobiTheta τ :=
  ((differentiableAt_jacobiTheta τ.im_pos).hasDerivAt.fun_pow 2).deriv.trans (by ring1)

variable (τ) in
private lemma deriv_factorF : deriv factorF τ =
    6 * jacobiTheta τ ^ 5 * deriv jacobiTheta τ * (1 - modularLambda τ) -
      jacobiTheta τ ^ 6 * deriv modularLambda τ :=
  (((differentiableAt_jacobiTheta τ.im_pos).hasDerivAt.fun_pow 6).fun_mul
    ((differentiableAt_modularLambda τ.im_pos).hasDerivAt.const_sub 1)).deriv.trans (by ring1)

variable (τ) in
private lemma deriv_factorQ_eq :
    deriv factorQ τ = 4 * jacobiThetaFour 0 τ ^ 3 * deriv (jacobiThetaFour 0) τ :=
  ((hasDerivAt_jacobiThetaFour τ).fun_pow 4).deriv.trans (by ring1)

variable (τ) in
private lemma deriv_factorQ : deriv factorQ τ =
    4 * jacobiTheta τ ^ 3 * deriv jacobiTheta τ * (1 - modularLambda τ) -
      jacobiTheta τ ^ 4 * deriv modularLambda τ := by
  have h : factorQ =ᶠ[𝓝 (τ : ℂ)] fun w ↦ (1 - modularLambda w) * jacobiTheta w ^ 4 := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos] with w hw
    exact jacobiThetaFour_pow_four ⟨w, hw⟩
  rw [h.deriv_eq]
  exact (((differentiableAt_modularLambda τ.im_pos).hasDerivAt.const_sub 1).fun_mul
    ((differentiableAt_jacobiTheta τ.im_pos).hasDerivAt.fun_pow 4)).deriv.trans (by ring1)

variable (τ) in
private lemma deriv_factorX_eq_factorA : deriv factorX τ = 2 * deriv factorA (twice τ) := by
  have h : factorX =ᶠ[𝓝 (τ : ℂ)] fun w ↦ factorA (2 * w) := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos] with w hw
    exact factorX_eq_factorA ⟨w, hw⟩
  rw [h.deriv_eq]
  exact deriv_comp_mul_left 2 factorA τ

variable (τ) in
private lemma deriv_factorX_eq_add : deriv factorX τ = 2 * jacobiTheta τ ^ 3 * deriv jacobiTheta τ +
    2 * jacobiThetaFour 0 τ ^ 3 * deriv (jacobiThetaFour 0) τ := by
  have h : factorX =ᶠ[𝓝 (τ : ℂ)] fun w ↦ (jacobiTheta w ^ 4 + jacobiThetaFour 0 w ^ 4) / 2 := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos] with w hw
    have h₁ : jacobiThetaFour 0 w ^ 4 = (1 - modularLambda w) * jacobiTheta w ^ 4 :=
      jacobiThetaFour_pow_four ⟨w, hw⟩
    rw [factorX, h₁]
    ring1
  rw [h.deriv_eq]
  exact ((((differentiableAt_jacobiTheta τ.im_pos).hasDerivAt.fun_pow 4).fun_add
    ((hasDerivAt_jacobiThetaFour τ).fun_pow 4)).div_const 2).deriv.trans (by ring1)

/-! ### The coefficients of `z` and `z²` -/

private lemma isHolomorphic_theta_mul_theta : IsHolomorphic (theta 0 0 0 1 * theta 0 0 1 0) :=
  (isHolomorphic_theta 0 0 0 1).mul (isHolomorphic_theta 0 0 1 0)

private lemma taylorCoeff_one_theta_mul_theta :
    taylorCoeff (theta 0 0 0 1 * theta 0 0 1 0) 1 τ ω = 0 :=
  taylorCoeff_one_mul_eq_zero (isHolomorphic_theta 0 0 0 1) (isHolomorphic_theta 0 0 1 0)
    taylorCoeff_one_thetaConstant_zero_zero taylorCoeff_one_thetaConstant_zero_zero

private lemma taylorCoeff_one_theta_mul_theta_mul_theta :
    taylorCoeff (theta 0 0 0 1 * theta 0 0 1 0 * theta 0 0 1 1) 1 τ ω = 0 :=
  taylorCoeff_one_mul_eq_zero isHolomorphic_theta_mul_theta (isHolomorphic_theta 0 0 1 1)
    taylorCoeff_one_theta_mul_theta taylorCoeff_one_thetaConstant_zero_zero

private lemma taylorCoeff_one_f1_comp_double : taylorCoeff (f1 ∘ double) 1 τ ω = 0 :=
  taylorCoeff_comp_double.trans <| mul_eq_zero_of_right _ <| taylorCoeff_one_pow_eq_zero
    (isHolomorphic_theta 0 0 0 0) taylorCoeff_one_thetaConstant_zero_zero

private lemma taylorCoeff_one_f3_comp_double : taylorCoeff (f3 ∘ double) 1 τ ω = 0 :=
  taylorCoeff_comp_double.trans <| mul_eq_zero_of_right _ <| taylorCoeff_one_pow_eq_zero
    (isHolomorphic_theta_mul_theta.mul (isHolomorphic_theta 0 0 1 1))
    taylorCoeff_one_theta_mul_theta_mul_theta

private lemma taylorCoeff_two_f1 : taylorCoeff f1 2 τ ω = deriv factorB τ * deriv factorB ω := by
  rw [f1, taylorCoeff_two_pow (isHolomorphic_theta 0 0 0 0) taylorCoeff_one_thetaConstant_zero_zero]
  simp [taylorCoeff_zero, theta_diagonalPoint, thetaDiag_zero_zero,
    taylorCoeff_two_thetaConstant_zero_zero, jacobiTheta₂_zero_eq, deriv_factorB]
  ring1

private lemma taylorCoeff_two_X : taylorCoeff X 2 τ ω = deriv factorX τ * deriv factorX ω / 2 := by
  have hX : X = (4 : ℂ)⁻¹ •
      (theta 0 0 0 0 ^ 4 + theta 0 0 0 1 ^ 4 + theta 0 0 1 0 ^ 4 + theta 0 0 1 1 ^ 4) :=
    funext fun _ ↦ div_eq_inv_mul _ _
  have h (a b : ℤ) : IsHolomorphic (theta 0 0 a b ^ 4) := (isHolomorphic_theta 0 0 a b).pow 4
  rw [hX, taylorCoeff_const_smul, taylorCoeff_add (((h 0 0).add (h 0 1)).add (h 1 0)) (h 1 1),
    taylorCoeff_add ((h 0 0).add (h 0 1)) (h 1 0), taylorCoeff_add (h 0 0) (h 0 1)]
  simp [taylorCoeff_two_pow (isHolomorphic_theta _ _ _ _) taylorCoeff_one_thetaConstant_zero_zero,
    taylorCoeff_zero, theta_diagonalPoint, thetaDiag_zero_zero, thetaDiag_zero_one,
    taylorCoeff_two_thetaConstant_zero_zero, jacobiTheta₂_zero_eq, jacobiTheta₂_inv_two,
    deriv_factorX_eq_add]
  ring1

private lemma taylorCoeff_two_f3 : taylorCoeff f3 2 τ ω =
    deriv factorB τ * factorQ τ * (factorB ω * deriv factorQ ω) / 2 +
      factorB τ * deriv factorQ τ * (deriv factorB ω * factorQ ω) / 2 +
      factorB τ * deriv factorQ τ * (factorB ω * deriv factorQ ω) / 4 := by
  rw [f3, taylorCoeff_two_pow (isHolomorphic_theta_mul_theta.mul (isHolomorphic_theta 0 0 1 1))
    taylorCoeff_one_theta_mul_theta_mul_theta, taylorCoeff_two_mul isHolomorphic_theta_mul_theta
    (isHolomorphic_theta 0 0 1 1) taylorCoeff_one_thetaConstant_zero_zero, taylorCoeff_two_mul
    (isHolomorphic_theta 0 0 0 1) (isHolomorphic_theta 0 0 1 0)
    taylorCoeff_one_thetaConstant_zero_zero]
  simp [taylorCoeff_zero, theta_diagonalPoint, thetaDiag_zero_zero, thetaDiag_zero_one,
    taylorCoeff_two_thetaConstant_zero_zero, jacobiTheta₂_zero_eq, jacobiTheta₂_inv_two,
    deriv_factorB, deriv_factorQ_eq, factorB, factorQ]
  ring1

private lemma taylorCoeff_two_X_eq :
    taylorCoeff X 2 τ ω = 2 * deriv factorA (twice τ) * deriv factorA (twice ω) := by
  rw [taylorCoeff_two_X, deriv_factorX_eq_factorA, deriv_factorX_eq_factorA]
  ring1

private lemma taylorCoeff_two_X_comp_double : taylorCoeff (X ∘ double) 2 τ ω =
    2 ^ 2 * (deriv factorX (twice τ) * deriv factorX (twice ω) / 2) :=
  taylorCoeff_comp_double.trans <| congrArg _ taylorCoeff_two_X

/-! ### The coefficient of `z` in the Jacobian -/

private lemma taylorCoeff_one_jacobianDet_psi4 : taylorCoeff
    (jacobianDet ![f1 ∘ double, X, X ∘ double, f3 ∘ double] ![1, 2, 2, 3]) 1 τ ω = 6 *
    (jacobiTheta (2 * τ) * jacobiTheta (2 * ω)) ^ 16 * deriv modularLambda (2 * τ) ^ 2 *
    deriv modularLambda (2 * ω) ^ 2 * (modularLambda (2 * τ) - modularLambda (2 * ω)) := by
  have hF (j : Fin 4) : IsHolomorphic (![f1 ∘ double, X, X ∘ double, f3 ∘ double] j) := by
    fin_cases j
    exacts [isHolomorphic_f1.comp_double, isHolomorphic_X, isHolomorphic_X.comp_double,
      isHolomorphic_f3.comp_double]
  have h (j : Fin 4) : taylorCoeff (![f1 ∘ double, X, X ∘ double, f3 ∘ double] j) 1 τ ω = 0 := by
    fin_cases j
    exacts [taylorCoeff_one_f1_comp_double,
      taylorCoeff_eq_zero_of_odd_of_mem_gamma0 X_mem_gamma0_four (by decide),
      taylorCoeff_eq_zero_of_odd_of_mem_gamma0 X_comp_double_mem_gamma0_four (by decide),
      taylorCoeff_one_f3_comp_double]
  rw [taylorCoeff_one_jacobianDet hF h, det_succ_row_zero]
  simp [Fin.sum_univ_succ, det_fin_three, Fin.succAbove, taylorCoeff_zero_f1_comp_double,
    taylorCoeff_zero_X, factorX_eq_factorA, taylorCoeff_zero_X_comp_double,
    taylorCoeff_zero_f3_comp_double, taylorCoeff_comp_double (F := f1) (i := 2), taylorCoeff_two_f1,
    taylorCoeff_two_X_eq, taylorCoeff_two_X_comp_double, taylorCoeff_comp_double (F := f3) (i := 2),
    taylorCoeff_two_f3, normalizedDerivOfComplex_mul_const_two_mul,
    normalizedDerivOfComplex_const_mul_two_mul, deriv_factorA, deriv_factorB, deriv_factorF,
    deriv_factorQ, deriv_factorX, factorQ, jacobiThetaFour_pow_four]
  simp [factorA, factorB, factorF, factorX, twice]
  field_simp
  ring1

/-! ### Points where the coefficient of `z` does not vanish -/

private lemma exists_taylorCoeff_one_jacobianDet_psi4_ne_zero : ∃ τ ω : ℍ, taylorCoeff
    (jacobianDet ![f1 ∘ double, X, X ∘ double, f3 ∘ double] ![1, 2, 2, 3]) 1 τ ω ≠ 0 := by
  rcases exists_modularLambda_ne_and_deriv_ne_zero with ⟨τ, ω, h, h₁, h₂⟩
  refine ⟨⟨τ / 2, by simpa using τ.im_pos⟩, ⟨ω / 2, by simpa using ω.im_pos⟩, ?_⟩
  simp [taylorCoeff_one_jacobianDet_psi4, mul_div_cancel₀ _ (two_ne_zero' ℂ), sub_eq_zero,
    jacobiTheta_ne_zero τ.im_pos, jacobiTheta_ne_zero ω.im_pos, h₁, h₂, h.symm]

/-! ### The main results -/

/-- **The Jacobian of `f₁(2Ω)`, `X`, `X(2Ω)`, `f₃(2Ω)` is nonzero** (LMFDB
`mf.siegel.family.gamma0_4_psi_4`): its coefficient of `z` along the diagonal does not vanish at
some point `(τ, ω)`. -/
lemma jacobianDet_f1_comp_double_X_X_comp_double_f3_comp_double_ne_zero :
    jacobianDet ![f1 ∘ double, X, X ∘ double, f3 ∘ double] ![1, 2, 2, 3] ≠ 0 :=
  fun h ↦ by simpa [h, taylorCoeff, extend] using exists_taylorCoeff_one_jacobianDet_psi4_ne_zero

/-- **`f₁(2Ω)`, `X`, `X(2Ω)`, `f₃(2Ω)` are algebraically independent** (LMFDB
`mf.siegel.family.gamma0_4_psi_4`), by the Jacobian criterion on the arithmetic group
`Γ₀^{ψ₄}(4) = ker ψ₄`, on which they have weights `1, 2, 2, 3`: their Jacobian is nonzero. -/
lemma algebraicIndependent_f1_comp_double_X_X_comp_double_f3_comp_double :
    AlgebraicIndependent ℂ ![f1 ∘ double, X, X ∘ double, f3 ∘ double] := by
  refine algebraicIndependent_of_jacobianDet_ne_zero isArithmetic_gamma0Psi4 (fun j ↦ ?_)
    jacobianDet_f1_comp_double_X_X_comp_double_f3_comp_double_ne_zero
  fin_cases j
  exacts [modularForms_le_modularForms_ker f1_comp_double_mem_gamma0_four,
    modularForms_anti (Subgroup.map_subtype_le _) X_mem_gamma0_four,
    modularForms_anti (Subgroup.map_subtype_le _) X_comp_double_mem_gamma0_four,
    modularForms_le_modularForms_ker f3_comp_double_mem_gamma0_four]

end SiegelUpperHalfSpace.Ibukiyama
