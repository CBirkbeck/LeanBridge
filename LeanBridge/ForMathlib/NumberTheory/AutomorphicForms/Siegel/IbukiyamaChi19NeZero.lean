import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Siegel.IbukiyamaChi19
import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Siegel.JacobianDiagonal
import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Siegel.ThetaConstantDiagonal
import TauCeti.NumberTheory.ModularForms.ModularLambda.ImaginaryAxis

/-!
# The form `χ₁₉` on `Γ₀(2)` is nonzero

Ibukiyama's form `χ₁₉` (LMFDB `mf.siegel.family.gamma0_2`) is the Jacobian of the forms `X`, `Y`,
`Z`, `K` of weights `2`, `4`, `4`, `6` on `Γ₀(2)`. This file proves that it is nonzero, from the
coefficient of `z` in its Taylor expansion `∑ f_i(τ, ω) z^i` at the points `(τ, z; z, ω)` of `ℋ₂`.

The element `(U, 0; 0, U)` of `Γ₀(N)`, `U = diag(1, -1)`, maps `(τ, z; z, ω)` to `(τ, -z; -z, ω)`
with automorphy factor `det U = -1`, so the coefficient `f_i` of a form of weight `k` on `Γ₀(N)`
vanishes when `k + i` is odd. So `X`, `Y`, `Z`, `K` are even in `z`, and the coefficient of `z` in
their Jacobian comes from their values on the diagonal and the coefficient of `z²` in `K`
(`SiegelUpperHalfSpace.taylorCoeff_one_jacobianDet`). On the diagonal the theta constants of degree
`2` are products of Jacobi's theta constants `θ₂`, `θ₃`, `θ₄`, and `θ₁₁₁₁` vanishes, with
coefficient of `z` equal to `-(πi/2) θ₁′(0|τ) θ₁′(0|ω)`, where `θ₁′(0) = θ₂θ₃θ₄`. In terms of the
modular lambda function `λ = θ₂⁴/θ₃⁴`, for which `1 - λ = θ₄⁴/θ₃⁴`, the forms `X`, `Y`, `Z` are
`a(τ)a(ω)` on the diagonal for `a = θ₃⁴(2 - λ)/2`, `θ₃⁸(1 - λ)` and `θ₃⁸λ²/128`, `K` vanishes there,
and the coefficient of `z` in `χ₁₉` is
`π²/2²⁶ (θ₃(τ)θ₃(ω))³⁶ g(τ)g(ω) (λ(ω) - λ(τ))(λ(τ) + λ(ω) - λ(τ)λ(ω))`, with `g = λ³(1 - λ)λ′`. It
does not vanish everywhere: `λ′` is not identically zero, since `λ(i) = 1/2` and `λ(it) → 0` as
`t → ∞`, and near a point `τ` with `λ′(τ) ≠ 0` neither of the last two factors vanishes at `ω ≠ τ`.

## Main results

* `SiegelUpperHalfSpace.Ibukiyama.taylorCoeff_eq_zero_of_odd_of_mem_gamma0`: `f_i = 0` for a Siegel
  modular form of weight `k` on `Γ₀(N)` when `k + i` is odd.
* `SiegelUpperHalfSpace.Ibukiyama.taylorCoeff_eq_zero_of_mem_modularForms`: the same with a
  character `ψ`: `f_i = 0` unless `(-1)^i = ψ(U, 0; 0, U) (-1)^k`.
* `SiegelUpperHalfSpace.Ibukiyama.taylorCoeff_comm_of_mem_modularForms`:
  `f_i(ω, τ) = ψ(V, 0; 0, V) (-1)^k f_i(τ, ω)`, for `V = (0, 1; 1, 0)`.
* `SiegelUpperHalfSpace.Ibukiyama.taylorCoeff_one_chi19`: the coefficient of `z` in `χ₁₉` along the
  diagonal.
* `SiegelUpperHalfSpace.Ibukiyama.chi19_ne_zero` (LMFDB `mf.siegel.family.gamma0_2`): `χ₁₉ ≠ 0`.

## References

* T. Ibukiyama, *On Siegel modular varieties of level 3*, Internat. J. Math. 2 (1991), 17–35.
* H. Aoki and T. Ibukiyama, *Simple graded rings of Siegel modular forms, differential operators and
  Borcherds products*, Internat. J. Math. 16 (2005), 249–279.
-/

open Complex Derivative Filter Matrix Real SymplecticGroup Topology UpperHalfPlane TauCeti
  ModularForm

namespace SiegelUpperHalfSpace.Ibukiyama

variable {k : ℤ} {i : ℕ} {τ ω : ℍ} {g : ℂ → ℂ} {c w : ℂ} {F : SiegelUpperHalfSpace (Fin 2) → ℂ}
    {N : ℕ} {ψ : gamma0 N →* ℂˣ}

/-! ### Odd Taylor coefficients of forms on `Γ₀(N)` -/

/-- The element `(U, 0; 0, U)` of the Siegel parabolic subgroup of `Sp(4, ℤ)`, `U = diag(1, -1)`,
which acts on `ℋ₂` by `(τ, z; z, ω) ↦ (τ, -z; -z, ω)`. -/
def reflection : symplecticGroup (Fin 2) ℤ :=
  ⟨fromBlocks !![1, 0; 0, -1] 0 0 !![1, 0; 0, -1], fromBlocks_mem_iff.mpr ⟨by simp, by simp, by
    ext a b
    fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply]⟩⟩

lemma reflection_mem_siegelParabolic : reflection ∈ siegelParabolic (Fin 2) ℤ :=
  toBlocks_fromBlocks₂₁ _ _ _ _

private lemma eq_zero_of_neg_one_pow_mul (h : Odd (k + i)) (hc : (-1) ^ i * c = (-1) ^ k * c) :
    c = 0 := by
  have h₁ : (-1 : ℂ) ^ k * (-1) ^ i = -1 := by
    rw [← zpow_natCast, ← zpow_add₀ (neg_ne_zero.mpr one_ne_zero), h.neg_one_zpow]
  have h₂ : (-1 : ℂ) ^ i * (-1) ^ i = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  linear_combination ((-1) ^ i * hc + c * h₁ - c * h₂) / 2

variable (N) in
/-- The element `(U, 0; 0, U)` of `Γ₀(N)`, `U = diag(1, -1)`
(`SiegelUpperHalfSpace.Ibukiyama.reflection`). -/
def reflectionGamma0 : gamma0 N :=
  ⟨_, reflection, siegelParabolic_le_Gamma0 reflection_mem_siegelParabolic, rfl⟩

variable (N) in
/-- The element `(V, 0; 0, V)` of `Γ₀(N)`, `V = (0, 1; 1, 0)` (`SymplecticGroup.coordSwap`). -/
def coordSwapGamma0 : gamma0 N :=
  ⟨_, coordSwap, siegelParabolic_le_Gamma0 coordSwap_mem_siegelParabolic, rfl⟩

/-- The transformation law of a Siegel modular form `F` of weight `k` on `Γ₀(N)` with character `ψ`:
`F(γZ) = ψ(γ) det(CZ + D)^k F(Z)` for `γ = (A, B; C, D) ∈ Γ₀(N)`. -/
lemma apply_smul_of_mem_modularForms
    (hF : F ∈ modularForms (TauCeti.detPowerRep ℂ 2 k) (gamma0 N) ψ) {γ : symplecticGroup (Fin 2) ℤ}
    (hγ : γ ∈ Gamma0 (Fin 2) N) (Z : SiegelUpperHalfSpace (Fin 2)) :
    F (map (Int.castRingHom ℝ) γ • Z) =
      ψ ⟨_, γ, hγ, rfl⟩ * ((denom (map (Int.castRingHom ℝ) γ) Z.val).det ^ k * F Z) := by
  simpa [map_algebraMap_map_intCast] using hF.2 ⟨_, γ, hγ, rfl⟩ Z

/-- **The Taylor coefficients `f_i` along the diagonal of a Siegel modular form of weight `k` on
`Γ₀(N)` with character `ψ` vanish unless `(-1)^i = ψ(U, 0; 0, U) (-1)^k`**, `U = diag(1, -1)`: this
element maps `(τ, z; z, ω)` to `(τ, -z; -z, ω)` with automorphy factor `det U = -1`. -/
lemma taylorCoeff_eq_zero_of_mem_modularForms
    (hF : F ∈ modularForms (TauCeti.detPowerRep ℂ 2 k) (gamma0 N) ψ)
    (hi : (-1) ^ i ≠ (ψ (reflectionGamma0 N) : ℂ) * (-1) ^ k) : taylorCoeff F i τ ω = 0 := by
  have h₁ : (fun z ↦ extend F !![(τ : ℂ), -z; -z, ω]) =ᶠ[𝓝 0]
      fun z ↦ (ψ (reflectionGamma0 N) : ℂ) * (-1) ^ k * extend F !![(τ : ℂ), z; z, ω] := by
    filter_upwards [(isOpen_lt (by fun_prop) continuous_const).mem_nhds
      (by simpa using mul_pos τ.im_pos ω.im_pos : (0 : ℂ) ∈ {z : ℂ | z.im ^ 2 < τ.im * ω.im})]
      with z hz
    have h₂ : (map (Int.castRingHom ℝ) reflection • ofEntries τ z ω τ.im_pos hz).val =
        !![(τ : ℂ), -z; -z, ω] := by
      rw [val_smul_of_mem_siegelParabolic _ reflection_mem_siegelParabolic]
      ext a b
      fin_cases a <;> fin_cases b <;> simp [reflection, ofEntries, Matrix.mul_apply]
    have h₃ : (denom (map (Int.castRingHom ℝ) reflection) (ofEntries τ z ω τ.im_pos hz).val).det =
        -1 := by
      rw [denom_of_mem_siegelParabolic _ reflection_mem_siegelParabolic]
      simp [reflection, det_fin_two]
    rw [← h₂, extend_val, apply_smul_of_mem_modularForms hF
      (siegelParabolic_le_Gamma0 reflection_mem_siegelParabolic), h₃,
      ← extend_val F (ofEntries τ z ω τ.im_pos hz), mul_assoc]
    rfl
  have h₂ : (-1 : ℂ) ^ i * iteratedDeriv i (fun z ↦ extend F !![(τ : ℂ), z; z, ω]) 0 =
      (ψ (reflectionGamma0 N) : ℂ) * (-1) ^ k *
        iteratedDeriv i (fun z ↦ extend F !![(τ : ℂ), z; z, ω]) 0 := by
    simpa using (iteratedDeriv_comp_neg i (fun z ↦ extend F !![(τ : ℂ), z; z, ω]) 0).symm.trans
      ((h₁.iteratedDeriv_eq i).trans (iteratedDeriv_const_mul_field _ _))
  rw [taylorCoeff, div_eq_zero_iff]
  exact .inl <| not_not.mp fun hD ↦ hi (mul_right_cancel₀ hD h₂)

/-- **The Taylor coefficients `f_i` along the diagonal of a Siegel modular form of weight `k` on
`Γ₀(N)` vanish for `k + i` odd**: `(U, 0; 0, U) ∈ Γ₀(N)`, `U = diag(1, -1)`, maps `(τ, z; z, ω)` to
`(τ, -z; -z, ω)` with automorphy factor `det U = -1`. -/
lemma taylorCoeff_eq_zero_of_odd_of_mem_gamma0 (hF : F ∈ scalarModularForms k (gamma0 N))
    (h : Odd (k + i)) : taylorCoeff F i τ ω = 0 := by
  refine taylorCoeff_eq_zero_of_mem_modularForms hF fun hi ↦ ?_
  exact one_ne_zero (eq_zero_of_neg_one_pow_mul (c := 1) h (by simpa using hi))

/-- **The Taylor coefficients `f_i` along the diagonal of a Siegel modular form of weight `k` on
`Γ₀(N)` with character `ψ` satisfy `f_i(ω, τ) = ψ(V, 0; 0, V) (-1)^k f_i(τ, ω)`**,
`V = (0, 1; 1, 0)`: this element maps `(τ, z; z, ω)` to `(ω, z; z, τ)` with automorphy factor
`det V = -1`. -/
lemma taylorCoeff_comm_of_mem_modularForms
    (hF : F ∈ modularForms (TauCeti.detPowerRep ℂ 2 k) (gamma0 N) ψ) :
    taylorCoeff F i ω τ = (ψ (coordSwapGamma0 N) : ℂ) * (-1) ^ k * taylorCoeff F i τ ω := by
  have h₁ : (fun z ↦ extend F !![(ω : ℂ), z; z, τ]) =ᶠ[𝓝 0]
      fun z ↦ (ψ (coordSwapGamma0 N) : ℂ) * (-1) ^ k * extend F !![(τ : ℂ), z; z, ω] := by
    filter_upwards [(isOpen_lt (by fun_prop) continuous_const).mem_nhds
      (by simpa using mul_pos τ.im_pos ω.im_pos : (0 : ℂ) ∈ {z : ℂ | z.im ^ 2 < τ.im * ω.im})]
      with z hz
    have h₂ : (map (Int.castRingHom ℝ) coordSwap • ofEntries τ z ω τ.im_pos hz).val =
        !![(ω : ℂ), z; z, τ] := by
      rw [val_smul_of_mem_siegelParabolic _ coordSwap_mem_siegelParabolic]
      ext a b
      fin_cases a <;> fin_cases b <;> simp [coordSwap, ofEntries, Matrix.mul_apply]
    have h₃ : (denom (map (Int.castRingHom ℝ) coordSwap) (ofEntries τ z ω τ.im_pos hz).val).det =
        -1 := by
      rw [denom_of_mem_siegelParabolic _ coordSwap_mem_siegelParabolic]
      simp [coordSwap, det_fin_two]
    rw [← h₂, extend_val, apply_smul_of_mem_modularForms hF
      (siegelParabolic_le_Gamma0 coordSwap_mem_siegelParabolic), h₃,
      ← extend_val F (ofEntries τ z ω τ.im_pos hz), mul_assoc]
    rfl
  rw [taylorCoeff, taylorCoeff, h₁.iteratedDeriv_eq i, iteratedDeriv_const_mul_field, mul_div_assoc]

/-! ### The theta constants and the forms on the diagonal -/

variable (w) in
/-- The theta constant `θ_{μν}(w) = ∑_{n ∈ ℤ} e^{πi((n + μ/2)²w + (n + μ/2)ν)}` of degree 1 and
characteristic `(μ, ν)`, written with `jacobiTheta₂`. At the diagonal points of `ℋ₂`, the theta
constants of degree 2 are products of two of them
(`SiegelUpperHalfSpace.Ibukiyama.theta_diagonalPoint`). -/
noncomputable def thetaDiag (μ ν : ℤ) : ℂ :=
  cexp (π * I * (μ ^ 2 * w / 4 + μ * ν / 2)) * jacobiTheta₂ ((μ * w + ν) / 2) w

lemma theta_diagonalPoint (μ₁ μ₂ ν₁ ν₂ : ℤ) :
    theta μ₁ μ₂ ν₁ ν₂ (diagonalPoint τ ω) = thetaDiag τ μ₁ ν₁ * thetaDiag ω μ₂ ν₂ :=
  thetaConstant_diagonalPoint (hasSum_cexp_jacobiTheta₂ μ₁ ν₁ τ.im_pos)
    (hasSum_cexp_jacobiTheta₂ μ₂ ν₂ ω.im_pos)

lemma thetaDiag_zero_zero : thetaDiag w 0 0 = jacobiTheta w := by
  simp [thetaDiag, jacobiTheta_eq_jacobiTheta₂]

lemma thetaDiag_zero_one : thetaDiag w 0 1 = jacobiThetaFour 0 w := by
  simp [thetaDiag, jacobiThetaFour_def]

private lemma thetaDiag_one_zero : thetaDiag w 1 0 = jacobiThetaTwo 0 w := by
  rw [thetaDiag, jacobiThetaTwo_def, thetaMultiplier_def]
  push_cast
  congr 2 <;> ring1

variable (τ) in
private lemma jacobiThetaTwo_pow_four :
    jacobiThetaTwo 0 τ ^ 4 = modularLambda τ * jacobiTheta τ ^ 4 := by
  rw [modularLambda_eq_jacobiThetaTwo_div_jacobiThetaThree_pow_four τ.im_pos, jacobiThetaThree_zero,
    div_pow, div_mul_cancel₀ _ (pow_ne_zero 4 (jacobiTheta_ne_zero τ.im_pos))]

variable (τ) in
lemma jacobiThetaFour_pow_four :
    jacobiThetaFour 0 τ ^ 4 = (1 - modularLambda τ) * jacobiTheta τ ^ 4 := by
  rw [one_sub_modularLambda_eq_jacobiThetaFour_div_jacobiThetaThree_pow_four τ.im_pos,
    jacobiThetaThree_zero, div_pow,
    div_mul_cancel₀ _ (pow_ne_zero 4 (jacobiTheta_ne_zero τ.im_pos))]

variable (τ) in
private lemma jacobiThetaTwo_pow_eight_mul : (jacobiThetaTwo 0 τ ^ 4) ^ 2 * jacobiTheta τ ^ 4 *
    jacobiThetaFour 0 τ ^ 4 = modularLambda τ ^ 2 * (1 - modularLambda τ) * jacobiTheta τ ^ 16 := by
  rw [jacobiThetaTwo_pow_four, jacobiThetaFour_pow_four]
  ring1

variable (w) in
/-- The function `θ₃(w)⁴(2 - λ(w))/2`, for Jacobi's theta constant `θ₃` and the modular lambda
function `λ`: `X(τ, 0; 0, ω) = factorX τ * factorX ω` at the diagonal points of `ℋ₂`
(`SiegelUpperHalfSpace.Ibukiyama.taylorCoeff_zero_X`). -/
noncomputable def factorX : ℂ :=
  jacobiTheta w ^ 4 * (2 - modularLambda w) / 2

variable (w) in
/-- The function `θ₃(w)⁸(1 - λ(w))`: `Y(τ, 0; 0, ω) = factorY τ * factorY ω` at the diagonal points
of `ℋ₂` (`SiegelUpperHalfSpace.Ibukiyama.taylorCoeff_zero_Y`). -/
noncomputable def factorY : ℂ :=
  jacobiTheta w ^ 8 * (1 - modularLambda w)

variable (w) in
/-- The function `θ₃(w)⁸λ(w)²/128`: `Z(τ, 0; 0, ω) = factorZ τ * factorZ ω` at the diagonal points
of `ℋ₂` (`SiegelUpperHalfSpace.Ibukiyama.taylorCoeff_zero_Z`). -/
noncomputable def factorZ : ℂ :=
  jacobiTheta w ^ 8 * modularLambda w ^ 2 / 128

lemma taylorCoeff_zero_X : taylorCoeff X 0 τ ω = factorX τ * factorX ω := by
  rw [taylorCoeff_zero]
  simp [X, theta_diagonalPoint, thetaDiag_zero_zero, thetaDiag_zero_one, mul_pow,
    jacobiThetaFour_pow_four, factorX]
  ring1

/-- On the diagonal, `Y` is `factorY ⊗ factorY`, by `θ₄⁴ = (1 - λ)θ₃⁴`. -/
lemma taylorCoeff_zero_Y : taylorCoeff Y 0 τ ω = factorY τ * factorY ω := by
  rw [taylorCoeff_zero]
  simp [Y, theta_diagonalPoint, thetaDiag_zero_zero, thetaDiag_zero_one, factorY]
  linear_combination jacobiTheta τ ^ 4 * jacobiTheta ω ^ 4 * (jacobiThetaFour 0 ω ^ 4 *
    jacobiThetaFour_pow_four τ + (1 - modularLambda τ) * jacobiTheta τ ^ 4 *
    jacobiThetaFour_pow_four ω)

/-- On the diagonal, `Z` is `factorZ ⊗ factorZ`, by `θ₂⁴ = λθ₃⁴` and `θ₄⁴ = (1 - λ)θ₃⁴`. -/
lemma taylorCoeff_zero_Z : taylorCoeff Z 0 τ ω = factorZ τ * factorZ ω := by
  rw [taylorCoeff_zero]
  simp [Z, theta_diagonalPoint, thetaDiag_zero_zero, thetaDiag_zero_one, thetaDiag_one_zero,
    mul_pow, jacobiThetaTwo_pow_four, jacobiThetaFour_pow_four, factorZ]
  ring1

lemma taylorCoeff_zero_K : taylorCoeff K 0 τ ω = 0 := by
  simp [taylorCoeff_zero, K, thetaConstant_one_one_diagonalPoint]

lemma taylorCoeff_two_K : taylorCoeff K 2 τ ω = -(π ^ 2 / 16384) *
    (modularLambda τ ^ 2 * (1 - modularLambda τ) * jacobiTheta τ ^ 16) *
    (modularLambda ω ^ 2 * (1 - modularLambda ω) * jacobiTheta ω ^ 16) := by
  let P : SiegelUpperHalfSpace (Fin 2) → ℂ :=
    theta 0 1 0 0 * theta 0 1 1 0 * theta 1 0 0 0 * theta 1 0 0 1 * theta 1 1 0 0
  have hP : IsHolomorphic P :=
    ((((isHolomorphic_theta 0 1 0 0).mul (isHolomorphic_theta 0 1 1 0)).mul
      (isHolomorphic_theta 1 0 0 0)).mul (isHolomorphic_theta 1 0 0 1)).mul
        (isHolomorphic_theta 1 1 0 0)
  have hK : K = (4096 : ℂ)⁻¹ • (P * theta 1 1 1 1) ^ 2 :=
    funext fun _ ↦ div_eq_inv_mul _ _
  have h₁ : ∀ j < 1, taylorCoeff (theta 1 1 1 1) j τ ω = 0 := fun j hj ↦ by
    simp [Nat.lt_one_iff.mp hj, taylorCoeff_zero, thetaConstant_one_one_diagonalPoint]
  have h₂ : ∀ j < 1, taylorCoeff (P * theta 1 1 1 1) j τ ω = 0 := fun j hj ↦ by
    simp [Nat.lt_one_iff.mp hj, taylorCoeff_zero, thetaConstant_one_one_diagonalPoint]
  rw [hK, taylorCoeff_const_smul, taylorCoeff_pow_mul_eq_pow (hP.mul (isHolomorphic_theta 1 1 1 1))
    h₂, taylorCoeff_mul_add_eq_mul hP (isHolomorphic_theta 1 1 1 1)
    (fun j hj ↦ absurd hj j.not_lt_zero) h₁, taylorCoeff_zero,
    taylorCoeff_one_thetaConstant_one_one, deriv_jacobiThetaOne_zero, deriv_jacobiThetaOne_zero,
    ← jacobiThetaTwo_pow_eight_mul, ← jacobiThetaTwo_pow_eight_mul]
  simp [P, theta_diagonalPoint, thetaDiag_zero_zero, thetaDiag_zero_one, thetaDiag_one_zero,
    jacobiThetaThree_zero]
  linear_combination π ^ 2 / 16384 * ((jacobiThetaTwo 0 τ ^ 4) ^ 2 * jacobiTheta τ ^ 4 *
    jacobiThetaFour 0 τ ^ 4) * ((jacobiThetaTwo 0 ω ^ 4) ^ 2 * jacobiTheta ω ^ 4 *
    jacobiThetaFour 0 ω ^ 4) * I_sq

/-! ### Derivatives on the diagonal -/

variable (τ) in
private lemma hasDerivAt_jacobiTheta : HasDerivAt jacobiTheta (deriv jacobiTheta τ) τ :=
  (differentiableAt_jacobiTheta τ.im_pos).hasDerivAt

variable (τ) in
private lemma hasDerivAt_modularLambda : HasDerivAt modularLambda (deriv modularLambda τ) τ :=
  (differentiableAt_modularLambda τ.im_pos).hasDerivAt

variable (τ) in
lemma deriv_factorX : deriv factorX τ =
    (4 * jacobiTheta τ ^ 3 * deriv jacobiTheta τ * (2 - modularLambda τ) -
      jacobiTheta τ ^ 4 * deriv modularLambda τ) / 2 :=
  ((((hasDerivAt_jacobiTheta τ).fun_pow 4).fun_mul
    ((hasDerivAt_modularLambda τ).const_sub 2)).div_const 2).deriv.trans (by ring1)

variable (τ) in
private lemma deriv_factorY : deriv factorY τ =
    8 * jacobiTheta τ ^ 7 * deriv jacobiTheta τ * (1 - modularLambda τ) -
      jacobiTheta τ ^ 8 * deriv modularLambda τ :=
  (((hasDerivAt_jacobiTheta τ).fun_pow 8).fun_mul
    ((hasDerivAt_modularLambda τ).const_sub 1)).deriv.trans (by ring1)

variable (τ) in
private lemma deriv_factorZ : deriv factorZ τ =
    (8 * jacobiTheta τ ^ 7 * deriv jacobiTheta τ * modularLambda τ ^ 2 +
      2 * jacobiTheta τ ^ 8 * modularLambda τ * deriv modularLambda τ) / 128 :=
  ((((hasDerivAt_jacobiTheta τ).fun_pow 8).fun_mul
    ((hasDerivAt_modularLambda τ).fun_pow 2)).div_const 128).deriv.trans (by ring1)

private lemma normalizedDerivOfComplex_mul_const_coe :
    D (fun v : ℍ ↦ g v * c) τ = deriv g τ * c / (2 * π * I) := by
  rw [normalizedDerivOfComplex, div_eq_inv_mul]
  exact congrArg _ <| ((eventuallyEq_coe_comp_ofComplex τ.im_pos).fun_comp
    fun v ↦ g v * c).deriv_eq.trans (deriv_mul_const_field c)

private lemma normalizedDerivOfComplex_const_mul_coe :
    D (fun v : ℍ ↦ c * g v) τ = c * deriv g τ / (2 * π * I) := by
  rw [normalizedDerivOfComplex, div_eq_inv_mul]
  exact congrArg _ <| ((eventuallyEq_coe_comp_ofComplex τ.im_pos).fun_comp
    fun v ↦ c * g v).deriv_eq.trans (deriv_const_mul_field c)

/-! ### The coefficient of `z` in `χ₁₉` -/

/-- **The coefficient of `z` in `χ₁₉` along the diagonal**: at the points `(τ, z; z, ω)` it is
`π²/2²⁶ (θ₃(τ)θ₃(ω))³⁶ g(τ)g(ω) (λ(ω) - λ(τ))(λ(τ) + λ(ω) - λ(τ)λ(ω))`, where `g = λ³(1 - λ)λ′` for
the modular lambda function `λ = θ₂⁴/θ₃⁴`. -/
lemma taylorCoeff_one_chi19 : taylorCoeff chi19 1 τ ω = π ^ 2 / 2 ^ 26 *
    (jacobiTheta τ * jacobiTheta ω) ^ 36 *
    (modularLambda τ ^ 3 * (1 - modularLambda τ) * deriv modularLambda τ) *
    (modularLambda ω ^ 3 * (1 - modularLambda ω) * deriv modularLambda ω) *
    (modularLambda ω - modularLambda τ) *
    (modularLambda τ + modularLambda ω - modularLambda τ * modularLambda ω) := by
  have hF (j : Fin 4) : IsHolomorphic (![X, Y, Z, K] j) := by
    fin_cases j
    exacts [isHolomorphic_X, isHolomorphic_Y, isHolomorphic_Z, isHolomorphic_K]
  have h (j : Fin 4) : taylorCoeff (![X, Y, Z, K] j) 1 τ ω = 0 := by
    fin_cases j
    exacts [taylorCoeff_eq_zero_of_odd_of_mem_gamma0 X_mem_gamma0_two (by decide),
      taylorCoeff_eq_zero_of_odd_of_mem_gamma0 Y_mem_gamma0_two (by decide),
      taylorCoeff_eq_zero_of_odd_of_mem_gamma0 Z_mem_gamma0_two (by decide),
      taylorCoeff_eq_zero_of_odd_of_mem_gamma0 K_mem_gamma0_two (by decide)]
  rw [chi19, taylorCoeff_one_jacobianDet hF h, det_succ_row _ 3]
  simp [Fin.sum_univ_succ, det_fin_three, Fin.succAbove, taylorCoeff_zero_X, taylorCoeff_zero_Y,
    taylorCoeff_zero_Z, taylorCoeff_zero_K, taylorCoeff_two_K,
    normalizedDerivOfComplex_mul_const_coe, normalizedDerivOfComplex_const_mul_coe, deriv_factorX,
    deriv_factorY, deriv_factorZ]
  simp [factorX, factorY, factorZ]
  field_simp
  ring1

/-! ### Points where the coefficient of `z` in `χ₁₉` does not vanish -/

lemma differentiableOn_modularLambda : DifferentiableOn ℂ modularLambda upperHalfPlaneSet :=
  fun _ hv ↦ (differentiableAt_modularLambda hv).differentiableWithinAt

lemma exists_deriv_modularLambda_ne_zero : ∃ τ : ℍ, deriv modularLambda τ ≠ 0 := by
  by_contra! h
  have hc (v : ℂ) (hv : 0 < v.im) : modularLambda v = 1 / 2 :=
    (isOpen_upperHalfPlaneSet.is_const_of_deriv_eq_zero (convex_halfSpace_im_gt 0).isPreconnected
      differentiableOn_modularLambda (fun u hu ↦ h ⟨u, hu⟩) hv (by simp : (0 : ℝ) < I.im)).trans
      modularLambda_I
  refine one_div_ne_zero two_ne_zero <| tendsto_nhds_unique (tendsto_const_nhds.congr' ?_)
    tendsto_modularLambda_I_mul_atTop
  filter_upwards [eventually_gt_atTop 0] with _ ht
  exact (hc _ (by simpa using ht)).symm

lemma exists_modularLambda_ne_and_deriv_ne_zero : ∃ τ ω : ℍ, modularLambda ω ≠ modularLambda τ ∧
    deriv modularLambda τ ≠ 0 ∧ deriv modularLambda ω ≠ 0 := by
  rcases exists_deriv_modularLambda_ne_zero with ⟨τ, h⟩
  have h₁ : ∀ᶠ v in 𝓝[≠] (τ : ℂ), modularLambda v ≠ modularLambda τ :=
    (hasDerivAt_modularLambda τ).eventually_ne h
  have h₂ : ∀ᶠ v in 𝓝 (τ : ℂ), deriv modularLambda v ≠ 0 ∧ 0 < v.im :=
    ((differentiableOn_modularLambda.analyticAt (isOpen_upperHalfPlaneSet.mem_nhds
      τ.im_pos)).deriv.continuousAt.eventually_ne h).and
      (isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos)
  rcases (h₁.and (h₂.filter_mono nhdsWithin_le_nhds)).exists with ⟨v, h₃, h₄, hv⟩
  exact ⟨τ, ⟨v, hv⟩, h₃, h, h₄⟩

private lemma pow_mul_deriv_modularLambda_ne_zero (hw : 0 < w.im) (h : deriv modularLambda w ≠ 0) :
    modularLambda w ^ 3 * (1 - modularLambda w) * deriv modularLambda w ≠ 0 :=
  mul_ne_zero (mul_ne_zero (pow_ne_zero 3 (modularLambda_ne_zero hw))
    (sub_ne_zero.mpr (modularLambda_ne_one hw).symm)) h

/-- The coefficient of `z` in `χ₁₉` along the diagonal does not vanish at some point `(τ, ω)`: near
a point `τ` with `λ′(τ) ≠ 0`, neither `λ(ω) - λ(τ)` nor `λ(τ) + λ(ω) - λ(τ)λ(ω)` vanishes at
`ω ≠ τ`. -/
lemma exists_taylorCoeff_one_chi19_ne_zero : ∃ τ ω : ℍ, taylorCoeff chi19 1 τ ω ≠ 0 := by
  rcases exists_deriv_modularLambda_ne_zero with ⟨τ, h⟩
  have h₁ : ∀ᶠ v in 𝓝[≠] (τ : ℂ), modularLambda v ≠ modularLambda τ :=
    (hasDerivAt_modularLambda τ).eventually_ne h
  have h₂ : ∀ᶠ v in 𝓝[≠] (τ : ℂ), modularLambda τ + modularLambda v -
      modularLambda τ * modularLambda v ≠ 0 :=
    (((hasDerivAt_modularLambda τ).const_add _).sub
      ((hasDerivAt_modularLambda τ).const_mul _)).eventually_ne <| by
      rw [← one_sub_mul]
      exact mul_ne_zero (sub_ne_zero.mpr (modularLambda_ne_one τ.im_pos).symm) h
  have h₃ : ∀ᶠ v in 𝓝 (τ : ℂ), deriv modularLambda v ≠ 0 ∧ 0 < v.im :=
    ((differentiableOn_modularLambda.analyticAt (isOpen_upperHalfPlaneSet.mem_nhds
      τ.im_pos)).deriv.continuousAt.eventually_ne h).and
      (isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos)
  rcases ((h₁.and h₂).and (h₃.filter_mono nhdsWithin_le_nhds)).exists with ⟨v, ⟨h₄, h₅⟩, h₆, hv⟩
  refine ⟨τ, ⟨v, hv⟩, ?_⟩
  rw [taylorCoeff_one_chi19]
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_)
    (pow_mul_deriv_modularLambda_ne_zero τ.im_pos h))
    (pow_mul_deriv_modularLambda_ne_zero hv h₆)) (sub_ne_zero.mpr h₄)) h₅
  · exact div_ne_zero (pow_ne_zero 2 (ofReal_ne_zero.mpr pi_ne_zero)) (pow_ne_zero 26 two_ne_zero)
  · exact pow_ne_zero 36 (mul_ne_zero (jacobiTheta_ne_zero τ.im_pos) (jacobiTheta_ne_zero hv))

/-- **`χ₁₉` is nonzero** (LMFDB `mf.siegel.family.gamma0_2`): its coefficient of `z` along the
diagonal does not vanish at some point `(τ, ω)`. -/
lemma chi19_ne_zero : chi19 ≠ 0 :=
  fun h ↦ by simpa [h, taylorCoeff, extend] using exists_taylorCoeff_one_chi19_ne_zero

end SiegelUpperHalfSpace.Ibukiyama
