import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Siegel.IbukiyamaLevelFourGrading

/-!
# Ibukiyama's generators on `Γ₀(4)` along the diagonal

On the diagonal `diag(τ, ω)` of `ℋ₂`, the forms `f₁(2Ω)`, `X`, `X(2Ω)`, `f₃(2Ω)` of weights
`1, 2, 2, 3` on the kernel `Γ₀^{ψ₄}(4)` of `ψ₄` (LMFDB `mf.siegel.family.gamma0_4_psi_4`) are
polynomials in the products `u = p ⊗ p`, `s = p² ⊗ c + c ⊗ p²` and `v = c ⊗ c` of two functions on
`ℍ`: the diagonal factor `p(τ) = θ₃(2τ)²` of `f₁(2Ω)`, of weight 1, and
`c = (a - p²)/16 = θ₃(2τ)⁴λ(2τ)/16`, of weight 2, where `a` is the diagonal factor of `X`, for
Jacobi's theta constant `θ₃` and the modular lambda function `λ`. By the step
`θ₃(τ)⁴(2 - λ(τ))/2 = θ₃(2τ)⁴(1 + λ(2τ))` of the arithmetic-geometric mean,
`f₀(X) = u² + 16s + 256v`, `f₀(X(2Ω)) = u² - 8s + 64v` and `f₀(f₃(2Ω)) = u(u² - 16s + 256v)` for the
restrictions `f₀` to the diagonal. So `u`, `s`, `v` are the restrictions of `f₁(2Ω)`,
`(X - 4X(2Ω) + 3f₁(2Ω)²)/48` and `(X + 2X(2Ω) - 3f₁(2Ω)²)/384`, and
`G₃ = f₃(2Ω) + 2f₁(2Ω)³ - f₁(2Ω)X/3 - 8f₁(2Ω)X(2Ω)/3` vanishes on the diagonal; it is nonzero, as
the four forms are algebraically independent. At `i∞`, `p → 1` and `c(τ)/e^{2πiτ} → 1`, as
`λ(τ)/e^{πiτ} → 16`; and `p`, `c` have no zeros on `ℍ`.

The form `f₁₁(2Ω)` is nonzero. As `f₁₁ = f₆χ₅` and the factor `θ₁₁₁₁` of `χ₅` vanishes on the
diagonal, the coefficient of `z` in `f₁₁` at `(τ, z; z, ω)` is the product of `f₆(τ, 0; 0, ω)`, of
the other nine theta constants of `χ₅` there, which are products of `θ₂`, `θ₃`, `θ₄` at `τ` and `ω`,
and of the coefficient `-(πi/2)θ₁′(τ)θ₁′(ω)` of `z` in `θ₁₁₁₁`. By `θ₄⁴ = (1 - λ)θ₃⁴`, the first is
`(θ₃(τ)θ₃(ω))¹²(λ(τ) - λ(ω))λ(τ)(1 - λ(ω))(1 - λ(τ))λ(ω)`, which does not vanish where
`λ(τ) ≠ λ(ω)`, and `θ₂`, `θ₃`, `θ₄`, `θ₁′` have no zeros on `ℍ`.

A form `F` of weight `k` on the kernel `Γ₀^{ψ₄}(4)` of `ψ₄` is the sum of a form of character `ψ₄^k`
and one of character `ψ₄^{k + 1}` on `Γ₀(4)`: for `r = (V, 0; 0, V)`, `V = (0, 1; 1, 0)`, with
`ψ₄(r) = -1`, the form `F + (-1)^j F ∣_k r` has the character `ψ₄^j`.

## Main definitions

* `SiegelUpperHalfSpace.Ibukiyama.pFour`: the function `p(τ) = θ₃(2τ)²`.
* `SiegelUpperHalfSpace.Ibukiyama.cFour`: the function `c = (a - p²)/16`.

## Main results

* `SiegelUpperHalfSpace.Ibukiyama.taylorCoeff_zero_f3_comp_double_add_eq_zero`: `G₃` vanishes on the
  diagonal.
* `SiegelUpperHalfSpace.Ibukiyama.f11_comp_double_ne_zero`: `f₁₁(2Ω) ≠ 0`.
* `SiegelUpperHalfSpace.Ibukiyama.mem_modularForms_gamma0Psi4_iff`:
  `M_k(Γ₀^{ψ₄}(4)) = M_k(Γ₀(4), ψ₄^k) + M_k(Γ₀(4), ψ₄^{k + 1})`.
* `SiegelUpperHalfSpace.Ibukiyama.tendsto_cFour_div_exp`: `c(τ)/e^{2πiτ} → 1` at `i∞`.

## References

* H. Aoki and T. Ibukiyama, *Simple graded rings of Siegel modular forms, differential operators and
  Borcherds products*, Internat. J. Math. 16 (2005), 249–279.
-/

open Complex Filter Real SymplecticGroup Topology UpperHalfPlane TauCeti ModularForm

namespace SiegelUpperHalfSpace.Ibukiyama

variable {F : SiegelUpperHalfSpace (Fin 2) → ℂ} {k : ℕ} {τ ω : ℍ} {w : ℂ}

/-! ### The elliptic generators -/

variable (τ) in
/-- The function `p(τ) = θ₃(2τ)²` on `ℍ`, of weight 1, for Jacobi's theta constant `θ₃`: `f₁(2Ω)` is
`p(τ)p(ω)` on the diagonal (`SiegelUpperHalfSpace.Ibukiyama.taylorCoeff_zero_f1_comp_double`). -/
noncomputable def pFour : ℂ :=
  factorB (2 * τ)

variable (τ) in
/-- The function `c = (a - p²)/16` on `ℍ`, of weight 2, where `a` is the diagonal factor of `X` and
`p(τ) = θ₃(2τ)²`: `c(τ) = θ₃(2τ)⁴λ(2τ)/16` for the modular lambda function `λ`
(`SiegelUpperHalfSpace.Ibukiyama.cFour_eq`), and `c(τ)/e^{2πiτ} → 1` at `i∞`
(`SiegelUpperHalfSpace.Ibukiyama.tendsto_cFour_div_exp`). -/
noncomputable def cFour : ℂ :=
  (factorX τ - pFour τ ^ 2) / 16

variable (τ) in
/-- `c(τ) = θ₃(2τ)⁴λ(2τ)/16`, by the step `θ₃(τ)⁴(2 - λ(τ))/2 = θ₃(2τ)⁴(1 + λ(2τ))` of the
arithmetic-geometric mean. -/
lemma cFour_eq : cFour τ = factorC (2 * τ) * modularLambda (2 * τ) / 16 := by
  rw [cFour, factorX_eq_factorA, pFour, factorA, factorB, factorC]
  ring1

variable (τ) in
/-- `p` has no zeros on `ℍ`, as `θ₃` has none. -/
lemma pFour_ne_zero : pFour τ ≠ 0 :=
  pow_ne_zero 2 (jacobiTheta_ne_zero (twice τ).im_pos)

variable (τ) in
/-- `c` has no zeros on `ℍ`, as `θ₃` and `λ` have none. -/
lemma cFour_ne_zero : cFour τ ≠ 0 :=
  (cFour_eq τ).trans_ne <| div_ne_zero (mul_ne_zero (pow_ne_zero 4 <|
    jacobiTheta_ne_zero (twice τ).im_pos) (modularLambda_ne_zero (twice τ).im_pos)) (by norm_num)

/-! ### The restrictions to the diagonal -/

/-- On the diagonal, `X` is `u² + 16s + 256v` in the products `u = p ⊗ p`, `s = p² ⊗ c + c ⊗ p²` and
`v = c ⊗ c`, as its diagonal factor is `p² + 16c`. -/
lemma taylorCoeff_zero_X_eq : taylorCoeff X 0 τ ω = (pFour τ * pFour ω) ^ 2 +
    16 * (pFour τ ^ 2 * cFour ω + cFour τ * pFour ω ^ 2) + 256 * (cFour τ * cFour ω) := by
  rw [taylorCoeff_zero_X, cFour, cFour]
  ring1

/-- On the diagonal, `X(2Ω)` is `u² - 8s + 64v`, as its diagonal factor is `p² - 8c`. -/
lemma taylorCoeff_zero_X_comp_double_eq : taylorCoeff (X ∘ double) 0 τ ω = (pFour τ * pFour ω) ^ 2 -
    8 * (pFour τ ^ 2 * cFour ω + cFour τ * pFour ω ^ 2) + 64 * (cFour τ * cFour ω) := by
  rw [taylorCoeff_zero_X_comp_double]
  simp only [cFour_eq, factorX, pFour, factorB, factorC]
  ring1

/-- On the diagonal, `f₃(2Ω)` is `u(u² - 16s + 256v)`, as its diagonal factor is `p(p² - 16c)`. -/
lemma taylorCoeff_zero_f3_comp_double_eq : taylorCoeff (f3 ∘ double) 0 τ ω = pFour τ * pFour ω *
    ((pFour τ * pFour ω) ^ 2 - 16 * (pFour τ ^ 2 * cFour ω + cFour τ * pFour ω ^ 2) +
      256 * (cFour τ * cFour ω)) := by
  rw [taylorCoeff_zero_f3_comp_double]
  simp only [cFour_eq, factorF, pFour, factorB, factorC]
  ring1

/-- On the diagonal, `(X + 2X(2Ω) - 3f₁(2Ω)²)/384` is `v = c ⊗ c`. -/
lemma taylorCoeff_zero_X_add_X_comp_double_sub_f1_comp_double_sq : taylorCoeff
    ((384⁻¹ : ℂ) • (X + (2 : ℂ) • X ∘ double - (3 : ℂ) • (f1 ∘ double) ^ 2)) 0 τ ω =
      cFour τ * cFour ω := by
  rw [taylorCoeff_zero]
  simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, Pi.pow_apply]
  rw [← taylorCoeff_zero (F := X), ← taylorCoeff_zero (F := X ∘ double),
    ← taylorCoeff_zero (F := f1 ∘ double), taylorCoeff_zero_X_eq, taylorCoeff_zero_X_comp_double_eq,
    taylorCoeff_zero_f1_comp_double, pFour, pFour]
  ring1

/-- On the diagonal, `(X - 4X(2Ω) + 3f₁(2Ω)²)/48` is `s = p² ⊗ c + c ⊗ p²`. -/
lemma taylorCoeff_zero_X_sub_X_comp_double_add_f1_comp_double_sq : taylorCoeff
    ((48⁻¹ : ℂ) • (X - (4 : ℂ) • X ∘ double + (3 : ℂ) • (f1 ∘ double) ^ 2)) 0 τ ω =
      pFour τ ^ 2 * cFour ω + cFour τ * pFour ω ^ 2 := by
  rw [taylorCoeff_zero]
  simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, Pi.pow_apply]
  rw [← taylorCoeff_zero (F := X), ← taylorCoeff_zero (F := X ∘ double),
    ← taylorCoeff_zero (F := f1 ∘ double), taylorCoeff_zero_X_eq, taylorCoeff_zero_X_comp_double_eq,
    taylorCoeff_zero_f1_comp_double, pFour, pFour]
  ring1

/-! ### The fourth generator -/

/-- **`G₃ = f₃(2Ω) + 2f₁(2Ω)³ - f₁(2Ω)X/3 - 8f₁(2Ω)X(2Ω)/3` vanishes on the diagonal**: in the
products `u`, `s`, `v`, the restriction of `f₃(2Ω)` is `u(u² - 16s + 256v)`, that of `X` is
`u² + 16s + 256v` and that of `X(2Ω)` is `u² - 8s + 64v`. -/
lemma taylorCoeff_zero_f3_comp_double_add_eq_zero : taylorCoeff (f3 ∘ double +
    (2 : ℂ) • (f1 ∘ double) ^ 3 + (-1 / 3 : ℂ) • (f1 ∘ double * X) +
      (-8 / 3 : ℂ) • (f1 ∘ double * X ∘ double)) 0 τ ω = 0 := by
  rw [taylorCoeff_zero]
  simp only [Pi.smul_apply, Pi.add_apply, Pi.pow_apply, Pi.mul_apply]
  rw [← taylorCoeff_zero (F := f3 ∘ double), ← taylorCoeff_zero (F := f1 ∘ double),
    ← taylorCoeff_zero (F := X), ← taylorCoeff_zero (F := X ∘ double),
    taylorCoeff_zero_f3_comp_double_eq, taylorCoeff_zero_f1_comp_double, taylorCoeff_zero_X_eq,
    taylorCoeff_zero_X_comp_double_eq, pFour, pFour]
  ring1

/-- `G₃ = f₃(2Ω) + 2f₁(2Ω)³ - f₁(2Ω)X/3 - 8f₁(2Ω)X(2Ω)/3` is nonzero, as `f₁(2Ω)`, `X`, `X(2Ω)`,
`f₃(2Ω)` are algebraically independent. -/
lemma f3_comp_double_add_ne_zero : f3 ∘ double + (2 : ℂ) • (f1 ∘ double) ^ 3 +
    (-1 / 3 : ℂ) • (f1 ∘ double * X) + (-8 / 3 : ℂ) • (f1 ∘ double * X ∘ double) ≠ 0 :=
  fun h ↦ absurd (congrArg (MvPolynomial.eval ![0, 0, 0, 1])
    (algebraicIndependent_f1_comp_double_X_X_comp_double_f3_comp_double.eq_zero_of_aeval_eq_zero
      (MvPolynomial.X 3 + (2 : ℂ) • MvPolynomial.X 0 ^ 3 +
        (-1 / 3 : ℂ) • (MvPolynomial.X 0 * MvPolynomial.X 1) +
          (-8 / 3 : ℂ) • (MvPolynomial.X 0 * MvPolynomial.X 2)) (by simpa using h))) (by simp)

/-! ### `f₁₁(2Ω)` is nonzero -/

private lemma thetaDiag_one_zero_ne_zero (hw : 0 < w.im) : thetaDiag w 1 0 ≠ 0 := by
  have h : jacobiThetaTwo 0 w ≠ 0 := jacobiThetaTwo_zero_ne_zero hw
  rw [jacobiThetaTwo_def, zero_div, zero_add] at h
  simpa [thetaDiag] using right_ne_zero_of_mul h

private lemma taylorCoeff_zero_f6 : taylorCoeff f6 0 τ ω = (jacobiTheta τ * jacobiTheta ω) ^ 12 *
    (modularLambda τ - modularLambda ω) * (modularLambda τ * (1 - modularLambda ω)) *
    ((1 - modularLambda τ) * modularLambda ω) := by
  rw [taylorCoeff_zero]
  simp only [f6, Pi.mul_apply, Pi.sub_apply, Pi.pow_apply, theta_diagonalPoint, thetaDiag_zero_zero,
    thetaDiag_zero_one, mul_pow, jacobiThetaFour_pow_four]
  ring1

private lemma taylorCoeff_one_f11_ne_zero (h : modularLambda τ ≠ modularLambda ω) :
    taylorCoeff f11 1 τ ω ≠ 0 := by
  let P : SiegelUpperHalfSpace (Fin 2) → ℂ := theta 0 0 0 0 * theta 0 0 0 1 * theta 0 0 1 0 *
    theta 0 0 1 1 * theta 0 1 0 0 * theta 0 1 1 0 * theta 1 0 0 0 * theta 1 0 0 1 * theta 1 1 0 0
  have hP : IsHolomorphic P := ((((((((isHolomorphic_theta 0 0 0 0).mul
    (isHolomorphic_theta 0 0 0 1)).mul (isHolomorphic_theta 0 0 1 0)).mul
      (isHolomorphic_theta 0 0 1 1)).mul (isHolomorphic_theta 0 1 0 0)).mul
        (isHolomorphic_theta 0 1 1 0)).mul (isHolomorphic_theta 1 0 0 0)).mul
          (isHolomorphic_theta 1 0 0 1)).mul (isHolomorphic_theta 1 1 0 0)
  have h₁ : ∀ j < 1, taylorCoeff (theta 1 1 1 1) j τ ω = 0 := fun j hj ↦ by
    simp [Nat.lt_one_iff.mp hj, taylorCoeff_zero, thetaConstant_one_one_diagonalPoint]
  have h₂ : ∀ j < 1, taylorCoeff chi5 j τ ω = 0 := fun j hj ↦ by
    simp [Nat.lt_one_iff.mp hj, taylorCoeff_zero, chi5, thetaConstant_one_one_diagonalPoint]
  have hχ : chi5 = P * theta 1 1 1 1 := rfl
  rw [f11, taylorCoeff_mul_add_eq_mul isHolomorphic_f6 isHolomorphic_chi5
    (fun j hj ↦ absurd hj j.not_lt_zero) h₂, hχ, taylorCoeff_mul_add_eq_mul hP
    (isHolomorphic_theta 1 1 1 1) (fun j hj ↦ absurd hj j.not_lt_zero) h₁, taylorCoeff_zero_f6,
    taylorCoeff_zero, taylorCoeff_one_thetaConstant_one_one]
  simp [P, theta_diagonalPoint, thetaDiag_zero_zero, thetaDiag_zero_one, sub_eq_zero, h,
    jacobiTheta_ne_zero τ.im_pos, jacobiTheta_ne_zero ω.im_pos, modularLambda_ne_zero τ.im_pos,
    modularLambda_ne_zero ω.im_pos, (modularLambda_ne_one τ.im_pos).symm,
    (modularLambda_ne_one ω.im_pos).symm, jacobiThetaFour_zero_ne_zero τ.im_pos,
    jacobiThetaFour_zero_ne_zero ω.im_pos, thetaDiag_one_zero_ne_zero τ.im_pos,
    thetaDiag_one_zero_ne_zero ω.im_pos, deriv_jacobiThetaOne_zero_ne_zero τ.im_pos,
    deriv_jacobiThetaOne_zero_ne_zero ω.im_pos]

/-- On the diagonal, the coefficient of `z` in `f₁₁(2Ω)` does not vanish at some point `(τ, ω)`: it
is twice that of `f₁₁` at `(2τ, 2ω)`, which is nonzero where `λ(2τ) ≠ λ(2ω)`. -/
lemma exists_taylorCoeff_one_f11_comp_double_ne_zero :
    ∃ τ ω : ℍ, taylorCoeff (f11 ∘ double) 1 τ ω ≠ 0 := by
  rcases exists_modularLambda_ne_and_deriv_ne_zero with ⟨τ, ω, h, -, -⟩
  refine ⟨⟨τ / 2, by simpa using τ.im_pos⟩, ⟨ω / 2, by simpa using ω.im_pos⟩, ?_⟩
  rw [taylorCoeff_comp_double]
  refine mul_ne_zero (pow_ne_zero 1 two_ne_zero) (taylorCoeff_one_f11_ne_zero ?_)
  simpa [twice, mul_div_cancel₀ _ (two_ne_zero' ℂ)] using h.symm

/-- **`f₁₁(2Ω)` is nonzero**: its coefficient of `z` along the diagonal does not vanish at some
point `(τ, ω)`. -/
lemma f11_comp_double_ne_zero : f11 ∘ double ≠ 0 := by
  intro h
  rcases exists_taylorCoeff_one_f11_comp_double_ne_zero with ⟨τ, ω, h₁⟩
  rw [h] at h₁
  simp [taylorCoeff, extend] at h₁

/-! ### Splitting the forms on `ker ψ₄` -/

private lemma psi4Rat_coordSwapGamma0 : (psi4Rat (Fin 2) (coordSwapGamma0 4) : ℂ) = -1 :=
  (psi4Rat_map_of_mem_siegelParabolic coordSwap_mem_siegelParabolic (coordSwapGamma0 4).2).trans
    (by norm_num [coordSwap])

private lemma psi4Rat_eq_one_or_eq_neg_one (γ : gamma0 4) :
    (psi4Rat (Fin 2) γ : ℂ) = 1 ∨ (psi4Rat (Fin 2) γ : ℂ) = -1 :=
  sq_eq_one_iff.mp <| by rw [← Units.val_pow_eq_pow_val, psi4Rat_sq, Units.val_one]

private lemma slash_eq_slash (hF : F ∈ scalarModularForms k gamma0Psi4) {γ δ : gamma0 4}
    (h : (psi4Rat (Fin 2) γ : ℂ) = psi4Rat (Fin 2) δ) :
    slash (TauCeti.detPowerRep ℂ 2 k) (SymplecticGroup.map (algebraMap ℚ ℝ) γ) F =
      slash (TauCeti.detPowerRep ℂ 2 k) (SymplecticGroup.map (algebraMap ℚ ℝ) δ) F := by
  have hγ : γ * δ⁻¹ ∈ (psi4Rat (Fin 2)).ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, mul_inv_eq_one]
    exact Units.val_injective h
  rw [← inv_mul_cancel_right γ δ, Subgroup.coe_mul, map_mul, slash_mul]
  congr 1
  simpa using ((mem_modularForms_iff_slash _ _ _ _).mp hF).2 ⟨_, Subgroup.mem_map_of_mem _ hγ⟩

variable (F k) in
private noncomputable def charPart (j : ℕ) : SiegelUpperHalfSpace (Fin 2) → ℂ :=
  F + (-1 : ℂ) ^ j • slash (TauCeti.detPowerRep ℂ 2 k)
    (SymplecticGroup.map (algebraMap ℚ ℝ) (coordSwapGamma0 4)) F

private lemma charPart_mem (hF : F ∈ scalarModularForms k gamma0Psi4) (j : ℕ) :
    charPart F k j ∈ modularForms (TauCeti.detPowerRep ℂ 2 k) (gamma0 4) (psi4Rat (Fin 2) ^ j) := by
  refine (mem_modularForms_iff_slash _ _ _ _).mpr
    ⟨hF.1.add ((hF.1.slash_detPowerRep _ k).const_smul _), fun γ ↦ ?_⟩
  rw [charPart, slash_add, slash_smul, ← slash_mul, ← map_mul, ← Subgroup.coe_mul,
    MonoidHom.pow_apply, Units.val_pow_eq_pow_val]
  rcases psi4Rat_eq_one_or_eq_neg_one γ with h | h
  · rw [slash_eq_slash hF (δ := 1) (by simp [h]), slash_eq_slash hF (γ := coordSwapGamma0 4 * γ)
      (δ := coordSwapGamma0 4) (by simp [h]), h, Subgroup.coe_one, map_one, slash_one, one_pow,
      one_smul]
  · rw [slash_eq_slash hF (δ := coordSwapGamma0 4) (by rw [h, psi4Rat_coordSwapGamma0]),
      slash_eq_slash hF (γ := coordSwapGamma0 4 * γ) (δ := 1)
        (by simp [h, psi4Rat_coordSwapGamma0]), h, Subgroup.coe_one, map_one, slash_one, smul_add,
      smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul, add_comm]

/-- **The forms of weight `k` on `ker ψ₄` are the sums of forms of characters `ψ₄^k` and
`ψ₄^{k + 1}` on `Γ₀(4)`**: for `F` on `ker ψ₄` and `r = (V, 0; 0, V)`, `V = (0, 1; 1, 0)`, with
`ψ₄(r) = -1`, the form `F + (-1)^j F ∣_k r` has the character `ψ₄^j`, and `F` is half the sum of
these for `j = k` and `j = k + 1`. -/
lemma mem_modularForms_gamma0Psi4_iff : F ∈ scalarModularForms k gamma0Psi4 ↔
    F ∈ modularForms (TauCeti.detPowerRep ℂ 2 k) (gamma0 4) (psi4Rat (Fin 2) ^ k) ⊔
      modularForms (TauCeti.detPowerRep ℂ 2 k) (gamma0 4) (psi4Rat (Fin 2) ^ (k + 1)) := by
  refine ⟨fun hF ↦ Submodule.mem_sup.mpr ⟨_, Submodule.smul_mem _ 2⁻¹ (charPart_mem hF k), _,
    Submodule.smul_mem _ 2⁻¹ (charPart_mem hF (k + 1)), ?_⟩,
      fun hF ↦ sup_le modularForms_le_scalarModularForms modularForms_le_scalarModularForms hF⟩
  rw [charPart, charPart, pow_succ]
  module

/-! ### The leading terms at `i∞` -/

private lemma tendsto_two_mul_atImInfty :
    Tendsto (fun τ : ℍ ↦ (2 * τ : ℂ)) atImInfty (comap Complex.im atTop) :=
  tendsto_comap_iff.mpr <| (tendsto_comap.const_mul_atTop two_pos).congr fun τ ↦ by simp

/-- `p → 1` at `i∞`. -/
lemma tendsto_pFour : Tendsto pFour atImInfty (𝓝 1) :=
  ((tendsto_jacobiTheta_comap_im_atTop.comp tendsto_two_mul_atImInfty).pow 2).mono_right
    (by norm_num)

/-- `c → 0` at `i∞`. -/
lemma tendsto_cFour : Tendsto cFour atImInfty (𝓝 0) :=
  (((((tendsto_jacobiTheta_comap_im_atTop.comp tendsto_two_mul_atImInfty).pow 4).mul
    (tendsto_modularLambda.comp tendsto_two_mul_atImInfty)).div_const 16).congr
      fun τ ↦ (cFour_eq τ).symm).mono_right (by norm_num)

/-- **`c(τ)/e^{2πiτ} → 1` at `i∞`**, as `θ₃ → 1` and `λ(τ)/e^{πiτ} → 16`. -/
lemma tendsto_cFour_div_exp :
    Tendsto (fun τ : ℍ ↦ cFour τ / cexp (2 * π * I * τ)) atImInfty (𝓝 1) :=
  (((((tendsto_jacobiTheta_comap_im_atTop.comp tendsto_two_mul_atImInfty).pow 4).mul
    (tendsto_modularLambda_div_exp.comp tendsto_two_mul_atImInfty)).div_const 16).congr
      fun τ ↦ by
        simp only [Function.comp_apply, cFour_eq, factorC]
        rw [show (2 * π * I * τ : ℂ) = π * I * (2 * τ) by ring1]
        ring1).mono_right (by norm_num)

end SiegelUpperHalfSpace.Ibukiyama
