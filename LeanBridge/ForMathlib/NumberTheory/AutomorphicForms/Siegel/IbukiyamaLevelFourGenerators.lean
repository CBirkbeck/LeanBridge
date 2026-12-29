import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Siegel.IbukiyamaChi19NeZero
import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Siegel.JacobianCriterion

/-!
# Ibukiyama's generators on `Γ₀(4)`

The forms `X`, `X(2Ω)`, `f₂(2Ω)`, `K(2Ω)` on `Γ₀(4)` (LMFDB `mf.siegel.family.gamma0_4`,
`mf.siegel.family.gamma0_4_psi_4`) have weights `2, 2, 2, 6`. This file proves that their Jacobian
`det(kᵢFᵢ, ∂Fᵢ/∂τ, ∂Fᵢ/∂z, ∂Fᵢ/∂ω)`, a form of weight `15`, is nonzero, so that the Jacobian
criterion makes them algebraically independent.

As in `IbukiyamaChi19NeZero.lean` for `Γ₀(2)`, the four forms have even weights on `Γ₀(4)`, so they
are even in `z` at the points `(τ, z; z, ω)` of `ℋ₂`, and the coefficient of `z` in their Jacobian
comes from their values on the diagonal, where `K(2Ω)` vanishes, and from the coefficient of `z²` in
`K(2Ω)`. On the diagonal, in terms of Jacobi's theta constant `θ₃` and the modular lambda function
`λ`, the forms `X`, `X(2Ω)`, `f₂(2Ω)` are `a(2τ)a(2ω)` for `a = θ₃⁴(1 + λ)`, `θ₃⁴(2 - λ)/2` and
`θ₃⁴`: for `X` this is the step `θ₃(τ)² + θ₄(τ)² = 2θ₃(2τ)²`, `θ₃(τ)θ₄(τ) = θ₄(2τ)²` of the
arithmetic-geometric mean. The coefficient of `z` in the Jacobian is then
`3π²/2¹⁰ (θ₃(2τ)θ₃(2ω))²⁸ g(2τ)g(2ω) (λ(2τ) - λ(2ω))`, with `g = λ²(1 - λ)λ′`. It is not identically
zero: `θ₃`, `λ` and `1 - λ` have no zeros on `ℍ`, and at a point `τ` with `λ′(τ) ≠ 0` (`λ` is not
constant), `λ′(ω) ≠ 0` and `λ(ω) ≠ λ(τ)` for all `ω ≠ τ` near `τ`.

## Main results

* `SiegelUpperHalfSpace.Ibukiyama.jacobianDet_X_X_comp_double_f2_comp_double_K_comp_double_ne_zero`
  (LMFDB `mf.siegel.family.gamma0_4`, `mf.siegel.family.gamma0_4_psi_4`): the Jacobian of `X`,
  `X(2Ω)`, `f₂(2Ω)`, `K(2Ω)` is nonzero.
* `SiegelUpperHalfSpace.Ibukiyama.algebraicIndependent_X_X_comp_double_f2_comp_double_K_comp_double`
  (LMFDB `mf.siegel.family.gamma0_4`, `mf.siegel.family.gamma0_4_psi_4`): `X`, `X(2Ω)`, `f₂(2Ω)`,
  `K(2Ω)` are algebraically independent.

## References

* H. Aoki and T. Ibukiyama, *Simple graded rings of Siegel modular forms, differential operators and
  Borcherds products*, Internat. J. Math. 16 (2005), 249–279.
-/

open Complex Derivative Matrix Real Topology UpperHalfPlane TauCeti ModularForm

namespace SiegelUpperHalfSpace.Ibukiyama

variable {F : SiegelUpperHalfSpace (Fin 2) → ℂ} {i : ℕ} {τ ω : ℍ} {g : ℂ → ℂ} {c w : ℂ}

/-! ### Doubling on the diagonal -/

variable (τ) in
/-- The point `2τ` of `ℍ`: along the diagonal, the Taylor coefficients of `F(2Ω)` at `(τ, ω)` are
`2ⁱ` times those of `F` at `(2τ, 2ω)` (`SiegelUpperHalfSpace.Ibukiyama.taylorCoeff_comp_double`). -/
def twice : ℍ :=
  ⟨2 * τ, by simpa using τ.im_pos⟩

lemma taylorCoeff_comp_double :
    taylorCoeff (F ∘ double) i τ ω = 2 ^ i * taylorCoeff F i (twice τ) (twice ω) := by
  have h : (fun z ↦ extend (F ∘ double) !![(τ : ℂ), z; z, ω]) =ᶠ[𝓝 0] fun z ↦ extend F
      !![(twice τ : ℂ), 2 * z; 2 * z, twice ω] := by
    filter_upwards [(isOpen_lt (by fun_prop) continuous_const).mem_nhds
      (by simpa using mul_pos τ.im_pos ω.im_pos : (0 : ℂ) ∈ {z : ℂ | z.im ^ 2 < τ.im * ω.im})]
      with z hz
    rw [← ofEntries_val τ z ω τ.im_pos hz, extend_val, Function.comp_apply, ← extend_val F,
      double_val]
    congr 1
    ext a b
    fin_cases a <;> fin_cases b <;> rfl
  rw [taylorCoeff, h.iteratedDeriv_eq i, iteratedDeriv_comp_mul_left i 2 fun z ↦ extend F
    !![(twice τ : ℂ), z; z, twice ω]]
  simp [mul_div_assoc, taylorCoeff]

/-! ### The forms on the diagonal -/

variable (w) in
/-- The function `θ₃(w)⁴(1 + λ(w))`, for Jacobi's theta constant `θ₃` and the modular lambda
function `λ`: `factorX τ = factorA (2 * τ)` by a step of the arithmetic-geometric mean
(`SiegelUpperHalfSpace.Ibukiyama.factorX_eq_factorA`). -/
noncomputable def factorA : ℂ :=
  jacobiTheta w ^ 4 * (1 + modularLambda w)

variable (w) in
/-- The function `θ₃(w)⁴`, for Jacobi's theta constant `θ₃`: on the diagonal, `f₂(2Ω)` is
`θ₃(2τ)⁴θ₃(2ω)⁴`. -/
noncomputable def factorC : ℂ :=
  jacobiTheta w ^ 4

variable (τ) in
lemma factorX_eq_factorA : factorX τ = factorA (2 * τ) := by
  have h₁ : (jacobiTheta τ ^ 2 + jacobiThetaFour 0 τ ^ 2) ^ 2 = 4 * jacobiTheta (2 * τ) ^ 4 := by
    rw [← jacobiThetaThree_zero, ← jacobiThetaThree_zero,
      jacobiThetaThree_zero_sq_add_jacobiThetaFour_zero_sq]
    ring1
  have h₂ : (jacobiTheta τ * jacobiThetaFour 0 τ) ^ 2 = jacobiThetaFour 0 (2 * τ) ^ 4 := by
    rw [← jacobiThetaThree_zero, jacobiThetaThree_zero_mul_jacobiThetaFour_zero]
    ring1
  have h₃ : jacobiThetaFour 0 (2 * τ) ^ 4 = (1 - modularLambda (2 * τ)) * jacobiTheta (2 * τ) ^ 4 :=
    jacobiThetaFour_pow_four (twice τ)
  rw [factorA, factorX]
  linear_combination (h₁ - 2 * h₂ - 2 * h₃ - jacobiThetaFour_pow_four τ) / 2

lemma taylorCoeff_zero_X_comp_double :
    taylorCoeff (X ∘ double) 0 τ ω = factorX (2 * τ) * factorX (2 * ω) :=
  taylorCoeff_comp_double.trans <| (one_mul _).trans taylorCoeff_zero_X

private lemma taylorCoeff_zero_f2_comp_double :
    taylorCoeff (f2 ∘ double) 0 τ ω = factorC (2 * τ) * factorC (2 * ω) := by
  rw [taylorCoeff_comp_double, pow_zero, one_mul, taylorCoeff_zero]
  simp [f2, theta_diagonalPoint, thetaDiag_zero_zero, mul_pow, factorC, twice]

private lemma taylorCoeff_zero_K_comp_double : taylorCoeff (K ∘ double) 0 τ ω = 0 :=
  taylorCoeff_comp_double.trans <| mul_eq_zero_of_right _ taylorCoeff_zero_K

private lemma taylorCoeff_two_K_comp_double : taylorCoeff (K ∘ double) 2 τ ω = -(π ^ 2 / 4096) *
    (modularLambda (twice τ) ^ 2 * (1 - modularLambda (twice τ)) * jacobiTheta (twice τ) ^ 16) *
    (modularLambda (twice ω) ^ 2 * (1 - modularLambda (twice ω)) * jacobiTheta (twice ω) ^ 16) :=
  taylorCoeff_comp_double.trans <| (congrArg (2 ^ 2 * ·) taylorCoeff_two_K).trans (by ring1)

/-! ### Derivatives on the diagonal -/

variable (τ) in
lemma deriv_factorA : deriv factorA τ =
    4 * jacobiTheta τ ^ 3 * deriv jacobiTheta τ * (1 + modularLambda τ) +
      jacobiTheta τ ^ 4 * deriv modularLambda τ :=
  ((((differentiableAt_jacobiTheta τ.im_pos).hasDerivAt).fun_pow 4).fun_mul
    ((differentiableAt_modularLambda τ.im_pos).hasDerivAt.const_add 1)).deriv.trans (by ring1)

variable (τ) in
private lemma deriv_factorC : deriv factorC τ = 4 * jacobiTheta τ ^ 3 * deriv jacobiTheta τ :=
  (((differentiableAt_jacobiTheta τ.im_pos).hasDerivAt).fun_pow 4).deriv.trans (by ring1)

lemma normalizedDerivOfComplex_mul_const_two_mul :
    D (fun v : ℍ ↦ g (2 * v) * c) τ = 2 * deriv g (twice τ) * c / (2 * π * I) := by
  rw [normalizedDerivOfComplex, div_eq_inv_mul]
  exact congrArg _ <| ((eventuallyEq_coe_comp_ofComplex τ.im_pos).fun_comp
    fun v ↦ g (2 * v) * c).deriv_eq.trans <| (deriv_mul_const_field c).trans <| congrArg (· * c)
      (deriv_comp_mul_left 2 g τ)

lemma normalizedDerivOfComplex_const_mul_two_mul :
    D (fun v : ℍ ↦ c * g (2 * v)) τ = c * (2 * deriv g (twice τ)) / (2 * π * I) := by
  rw [normalizedDerivOfComplex, div_eq_inv_mul]
  exact congrArg _ <| ((eventuallyEq_coe_comp_ofComplex τ.im_pos).fun_comp
    fun v ↦ c * g (2 * v)).deriv_eq.trans <| (deriv_const_mul_field c).trans <| congrArg (c * ·)
      (deriv_comp_mul_left 2 g τ)

/-! ### The coefficient of `z` in the Jacobian -/

private lemma taylorCoeff_one_jacobianDet_gamma0_four : taylorCoeff
    (jacobianDet ![X, X ∘ double, f2 ∘ double, K ∘ double] ![2, 2, 2, 6]) 1 τ ω = 3 * π ^ 2 *
    (jacobiTheta (2 * τ) * jacobiTheta (2 * ω)) ^ 28 *
    (modularLambda (2 * τ) ^ 2 * (1 - modularLambda (2 * τ)) * deriv modularLambda (2 * τ)) *
    (modularLambda (2 * ω) ^ 2 * (1 - modularLambda (2 * ω)) * deriv modularLambda (2 * ω)) *
    (modularLambda (2 * τ) - modularLambda (2 * ω)) / 2 ^ 10 := by
  have hF (j : Fin 4) : IsHolomorphic (![X, X ∘ double, f2 ∘ double, K ∘ double] j) := by
    fin_cases j
    exacts [isHolomorphic_X, isHolomorphic_X.comp_double, isHolomorphic_f2.comp_double,
      isHolomorphic_K.comp_double]
  have h (j : Fin 4) : taylorCoeff (![X, X ∘ double, f2 ∘ double, K ∘ double] j) 1 τ ω = 0 := by
    fin_cases j
    exacts [taylorCoeff_eq_zero_of_odd_of_mem_gamma0 X_mem_gamma0_four (by decide),
      taylorCoeff_eq_zero_of_odd_of_mem_gamma0 X_comp_double_mem_gamma0_four (by decide),
      taylorCoeff_eq_zero_of_odd_of_mem_gamma0 f2_comp_double_mem_gamma0_four (by decide),
      taylorCoeff_eq_zero_of_odd_of_mem_gamma0 K_comp_double_mem_gamma0_four (by decide)]
  rw [taylorCoeff_one_jacobianDet hF h, det_succ_row _ 3]
  simp [Fin.sum_univ_succ, det_fin_three, Fin.succAbove, taylorCoeff_zero_X, factorX_eq_factorA,
    taylorCoeff_zero_X_comp_double, taylorCoeff_zero_f2_comp_double, taylorCoeff_zero_K_comp_double,
    taylorCoeff_two_K_comp_double, normalizedDerivOfComplex_mul_const_two_mul,
    normalizedDerivOfComplex_const_mul_two_mul, deriv_factorA, deriv_factorX, deriv_factorC]
  simp [factorA, factorX, factorC, twice]
  field_simp
  ring1

/-! ### Points where the coefficient of `z` does not vanish -/

private lemma exists_taylorCoeff_one_ne_zero : ∃ τ ω : ℍ, taylorCoeff
    (jacobianDet ![X, X ∘ double, f2 ∘ double, K ∘ double] ![2, 2, 2, 6]) 1 τ ω ≠ 0 := by
  rcases exists_modularLambda_ne_and_deriv_ne_zero with ⟨τ, ω, h, h₁, h₂⟩
  refine ⟨⟨τ / 2, by simpa using τ.im_pos⟩, ⟨ω / 2, by simpa using ω.im_pos⟩, ?_⟩
  simp [taylorCoeff_one_jacobianDet_gamma0_four, mul_div_cancel₀ _ (two_ne_zero' ℂ), sub_eq_zero,
    jacobiTheta_ne_zero τ.im_pos, jacobiTheta_ne_zero ω.im_pos, modularLambda_ne_zero τ.im_pos,
    (modularLambda_ne_one τ.im_pos).symm, h₁, modularLambda_ne_zero ω.im_pos,
    (modularLambda_ne_one ω.im_pos).symm, h₂, h.symm]

/-! ### The main results -/

/-- **The Jacobian of `X`, `X(2Ω)`, `f₂(2Ω)`, `K(2Ω)` is nonzero** (LMFDB
`mf.siegel.family.gamma0_4`, `mf.siegel.family.gamma0_4_psi_4`): its coefficient of `z` along the
diagonal does not vanish at some point `(τ, ω)`. -/
lemma jacobianDet_X_X_comp_double_f2_comp_double_K_comp_double_ne_zero :
    jacobianDet ![X, X ∘ double, f2 ∘ double, K ∘ double] ![2, 2, 2, 6] ≠ 0 :=
  fun h ↦ by simpa [h, taylorCoeff, extend] using exists_taylorCoeff_one_ne_zero

/-- **`X`, `X(2Ω)`, `f₂(2Ω)`, `K(2Ω)` are algebraically independent** (LMFDB
`mf.siegel.family.gamma0_4`, `mf.siegel.family.gamma0_4_psi_4`), by the Jacobian criterion on the
arithmetic group `Γ₀(4)`: their Jacobian is nonzero. -/
lemma algebraicIndependent_X_X_comp_double_f2_comp_double_K_comp_double :
    AlgebraicIndependent ℂ ![X, X ∘ double, f2 ∘ double, K ∘ double] := by
  refine algebraicIndependent_of_jacobianDet_ne_zero (isArithmetic_Gamma0 4) (fun j ↦ ?_)
    jacobianDet_X_X_comp_double_f2_comp_double_K_comp_double_ne_zero
  fin_cases j
  exacts [X_mem_gamma0_four, X_comp_double_mem_gamma0_four, f2_comp_double_mem_gamma0_four,
    K_comp_double_mem_gamma0_four]

end SiegelUpperHalfSpace.Ibukiyama
