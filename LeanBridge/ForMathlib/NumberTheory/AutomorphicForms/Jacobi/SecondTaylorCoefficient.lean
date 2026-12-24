import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Jacobi.WeightTwoVanishing
import Mathlib.NumberTheory.ModularForms.Derivative

/-!
# The second Taylor coefficient of a Jacobi form

For a Jacobi form `φ ∈ J_{k,N}` with Fourier coefficients `c(n, r)`, put `f(τ) = φ(τ, 0)`,
`g(τ) = ∂²φ/∂z²(τ, 0)` and `D = (2πi)⁻¹ d/dτ`. Differentiating the transformation law
`φ(γτ, z/(cτ + d)) = (cτ + d)^k e^{2πiNcz²/(cτ + d)} φ(τ, z)` twice at `z = 0` gives
`g(γτ) = (cτ + d)^{k+2} g(τ) + 4πiNc (cτ + d)^{k+1} f(τ)`, and differentiating
`f(γτ) = (cτ + d)^k f(τ)` gives `Df(γτ) = (cτ + d)^{k+2} Df(τ) + kc/(2πi) (cτ + d)^{k+1} f(τ)`. In
`D₂φ = k (2πi)⁻² g - 2N Df` the terms in `f(τ)` cancel, so `D₂φ` is a cusp form of weight `k + 2` on
`SL(2, ℤ)`, with `q`-expansion `∑_n (∑_r (k r² - 2Nn) c(n, r)) qⁿ` (Eichler and Zagier, §3). For
`k < 10` it is `0`, so that `∑_r (k r² - 2Nn) c(n, r) = 0` for every `n`.

## Main definitions

* `ModularForm.jacobiTaylorTwo`: the cusp form `D₂φ` of weight `k + 2`.

## Main results

* `ModularForm.jacobiSecondDeriv_smul_eq_add`: the transformation law of `∂²φ/∂z²(τ, 0)`.
* `ModularForm.coeff_qExpansion_eq_tsum_jacobiCoeff`: the `q`-expansion of `φ(τ, 0)`.
* `ModularForm.hasSum_normalizedDerivOfComplex_apply_zero`: the `q`-expansion of its derivative.
* `ModularForm.hasSum_jacobiTaylorTwo`: the `q`-expansion of `D₂φ`.
* `ModularForm.tsum_sub_mul_jacobiCoeff_eq_zero`: `∑_r (k r² - 2Nn) c(n, r) = 0` for `k < 10`.

## References

* M. Eichler and D. Zagier, *The Theory of Jacobi Forms*, Progress in Mathematics 55, Birkhäuser,
  1985, §3.
-/

open Complex Derivative Filter Function Real Topology

open UpperHalfPlane hiding I

open scoped Manifold MatrixGroups

namespace ModularForm

variable {k : ℤ} {N : ℕ} {φ : ℍ × ℂ → ℂ} (γ : SL(2, ℤ)) (τ : ℍ)

private lemma contDiff_apply_mk (hφ : φ ∈ jacobiFormSpace k N) : ContDiff ℂ 2 fun z ↦ φ (τ, z) :=
  (mdifferentiable_iff_differentiable.mp <| hφ.1.comp <|
    mdifferentiable_const.prodMk mdifferentiable_id).contDiff

private lemma jacobiSecondDeriv_eq_iteratedDeriv :
    jacobiSecondDeriv φ τ = iteratedDeriv 2 (fun z ↦ φ (τ, z)) 0 := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, jacobiSecondDeriv]

/-- **The transformation law of `∂²φ/∂z²(τ, 0)`** for a Jacobi form `φ ∈ J_{k,N}`:
`g(τ) = ∂²φ/∂z²(τ, 0)` satisfies
`g(γτ) = (cτ + d)^{k+2} g(τ) + 4πiNc (cτ + d)^{k+1} φ(τ, 0)` for `γ = (a, b; c, d) ∈ SL(2, ℤ)`. -/
lemma jacobiSecondDeriv_smul_eq_add (hφ : φ ∈ jacobiFormSpace k N) : jacobiSecondDeriv φ (γ • τ) =
    denom γ τ ^ (k + 2) * jacobiSecondDeriv φ τ +
      4 * π * I * N * γ 1 0 * denom γ τ ^ (k + 1) * φ (τ, 0) := by
  have hD : denom γ τ ≠ 0 := denom_ne_zero γ τ
  let E : ℂ → ℂ := fun z ↦ denom γ τ ^ k * cexp (2 * π * I * N * γ 1 0 * z ^ 2 / denom γ τ)
  have hE (z : ℂ) : HasDerivAt E (E z * (4 * π * I * N * γ 1 0 / denom γ τ * z)) z := by
    refine ((((hasDerivAt_pow 2 z).const_mul (2 * π * I * N * γ 1 0)).div_const
      (denom γ τ)).cexp.const_mul (denom γ τ ^ k)).congr_deriv ?_
    simp only [E]
    push_cast
    ring1
  have hE₀ : E 0 = denom γ τ ^ k := by
    simp [E]
  have hE₁ : deriv E 0 = 0 := by
    simpa using (hE 0).deriv
  have hE₂ : iteratedDeriv 2 E 0 = denom γ τ ^ k * (4 * π * I * N * γ 1 0 / denom γ τ) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, funext fun z ↦ (hE z).deriv]
    refine ((hE 0).mul ((hasDerivAt_id (0 : ℂ)).const_mul
      (4 * π * I * N * γ 1 0 / denom γ τ))).deriv.trans ?_
    simp [hE₀]
  have hEc : ContDiff ℂ 2 E := by
    fun_prop
  have hlaw : (fun z ↦ φ (γ • τ, (denom γ τ)⁻¹ * z)) = E * fun z ↦ φ (τ, z) := funext fun z ↦ by
    rw [inv_mul_eq_div]
    exact hφ.2.1 γ (τ, z)
  have h : iteratedDeriv 2 (fun z ↦ φ (γ • τ, (denom γ τ)⁻¹ * z)) 0 =
      iteratedDeriv 2 (E * fun z ↦ φ (τ, z)) 0 := by
    rw [hlaw]
  rw [iteratedDeriv_comp_const_mul (contDiff_apply_mk _ hφ),
    iteratedDeriv_mul hEc.contDiffAt (contDiff_apply_mk τ hφ).contDiffAt] at h
  have h' : (denom γ τ)⁻¹ ^ 2 * jacobiSecondDeriv φ (γ • τ) =
      denom γ τ ^ k * jacobiSecondDeriv φ τ +
        denom γ τ ^ k * (4 * π * I * N * γ 1 0 / denom γ τ) * φ (τ, 0) := by
    simpa [Finset.sum_range_succ, ← jacobiSecondDeriv_eq_iteratedDeriv, hE₀, hE₁, hE₂] using h
  rw [zpow_add₀ hD, zpow_add₀ hD, zpow_one, zpow_ofNat]
  field_simp at h' ⊢
  linear_combination h'

private lemma slash_apply_zero (hφ : φ ∈ jacobiFormSpace k N) :
    (fun τ : ℍ ↦ φ (τ, 0)) ∣[k] γ = fun τ ↦ φ (τ, 0) := by
  ext τ
  have h : φ (γ • τ, 0) = denom γ τ ^ k * φ (τ, 0) := by
    simpa [jacobiFactor] using hφ.2.1 γ (τ, 0)
  rw [SL_slash_apply, h, zpow_neg, mul_comm,
    inv_mul_cancel_left₀ (zpow_ne_zero k (denom_ne_zero _ τ))]

private lemma mdifferentiable_apply_zero (hφ : φ ∈ jacobiFormSpace k N) :
    MDiff fun τ : ℍ ↦ φ (τ, 0) :=
  hφ.1.comp (mdifferentiable_id.prodMk mdifferentiable_const)

variable {τ} in
private lemma norm_mul_jacobiFourierExp_le (hφ : φ ∈ jacobiFormSpace k N) (p : ℤ × ℤ) {τ' : ℍ}
    (h : τ'.im ≤ τ.im) : ‖jacobiCoeff φ p * jacobiFourierExp p (τ, 0)‖ ≤
      ‖jacobiCoeff φ p * jacobiFourierExp p (τ', 0)‖ := by
  rcases eq_or_ne (jacobiCoeff φ p) 0 with hp | hp
  · simp [hp]
  · have hp₁ : (0 : ℝ) ≤ p.1 := Int.cast_nonneg <| not_not.mp fun h' ↦ hp <|
      jacobiCoeff_eq_zero_of_mem_jacobiFourierSupported hφ.2.2 fun hp' ↦ h' hp'.1
    rw [norm_mul, norm_mul, norm_jacobiFourierExp, norm_jacobiFourierExp]
    gcongr

private lemma isBoundedAtImInfty_apply_zero (hφ : φ ∈ jacobiFormSpace k N) :
    IsBoundedAtImInfty fun τ : ℍ ↦ φ (τ, 0) := by
  have hc : HasJacobiFourierExpansion φ (jacobiCoeff φ) :=
    hasJacobiFourierExpansion_jacobiCoeff_of_mem_jacobiFormSpace hφ
  refine isBoundedAtImInfty_iff.mpr
    ⟨∑' p, ‖jacobiCoeff φ p * jacobiFourierExp p (UpperHalfPlane.I, 0)‖, 1, fun τ hτ ↦ ?_⟩
  exact (hc (τ, 0)).tsum_eq ▸ tsum_of_norm_bounded (hc _).summable.norm.hasSum fun p ↦
    norm_mul_jacobiFourierExp_le hφ p hτ

/-- **The `q`-expansion of `φ(τ, 0)`** is `∑_n (∑_r c(n, r)) qⁿ`, for a Jacobi form `φ ∈ J_{k,N}`
with Fourier coefficients `c(n, r)`. For `N = 1` the modular form `f(τ) = φ(τ, 0)` is
`ModularForm.jacobiRestrictZero`. -/
lemma coeff_qExpansion_eq_tsum_jacobiCoeff (hφ : φ ∈ jacobiFormSpace k N) {f : ModularForm 𝒮ℒ k}
    (hf : ∀ τ, f τ = φ (τ, 0)) (n : ℕ) :
    (qExpansion 1 f).coeff n = ∑' r : ℤ, jacobiCoeff φ (n, r) := by
  refine (ModularFormClass.qExpansion_coeff_unique (c := fun n : ℕ ↦ ∑' r : ℤ, jacobiCoeff φ (n, r))
    one_pos one_mem_strictPeriods_SL (fun τ ↦ ?_) n).symm
  have hc : HasSum (fun p ↦ jacobiCoeff φ p * jacobiFourierExp p (τ, 0)) (φ (τ, 0)) :=
    hasJacobiFourierExpansion_jacobiCoeff_of_mem_jacobiFormSpace hφ (τ, 0)
  have he (p : ℤ × ℤ) : jacobiFourierExp p (τ, 0) = cexp (2 * π * I * (p.1 * τ)) := by
    simp [jacobiFourierExp]
  have h : HasSum (fun n : ℤ ↦ (∑' r : ℤ, jacobiCoeff φ (n, r)) * cexp (2 * π * I * (n * τ)))
      (φ (τ, 0)) := by
    refine hc.prod_fiberwise fun m ↦ ?_
    have hs : Summable fun r : ℤ ↦ jacobiCoeff φ (m, r) * cexp (2 * π * I * (m * τ)) := by
      simpa only [he] using hc.summable.prod_factor m
    simpa only [he] using
      ((summable_mul_right_iff (Complex.exp_ne_zero _)).mp hs).hasSum.mul_right _
  rw [hf]
  refine ((Nat.cast_injective.hasSum_iff fun m hm ↦ ?_).mpr h).congr_fun fun m ↦ ?_
  · have h₀ (r : ℤ) : jacobiCoeff φ (m, r) = 0 :=
      jacobiCoeff_eq_zero_of_mem_jacobiFourierSupported hφ.2.2 fun h ↦
        hm ⟨m.toNat, Int.toNat_of_nonneg h.1⟩
    simp [h₀]
  · rw [Function.comp_apply, smul_eq_mul, Periodic.qParam, ← Complex.exp_natCast_mul]
    congr 2
    push_cast
    ring1

/-- **The derivative of `φ(τ, 0)` as a `q`-series**: `(2πi)⁻¹ d/dτ φ(τ, 0) = ∑_{n, r} n c(n, r) qⁿ`
for a Jacobi form `φ ∈ J_{k,N}` with Fourier coefficients `c(n, r)`. -/
lemma hasSum_normalizedDerivOfComplex_apply_zero (hφ : φ ∈ jacobiFormSpace k N) :
    HasSum (fun p : ℤ × ℤ ↦ p.1 * jacobiCoeff φ p * jacobiFourierExp p (τ, 0))
      (D (fun τ ↦ φ (τ, 0)) τ) := by
  have hc : HasJacobiFourierExpansion φ (jacobiCoeff φ) :=
    hasJacobiFourierExpansion_jacobiCoeff_of_mem_jacobiFormSpace hφ
  let τ₀ : ℍ := ⟨(τ.im / 2 : ℝ) * I, by simpa using τ.im_pos⟩
  let e (p : ℤ × ℤ) (w : ℂ) : ℂ := jacobiCoeff φ p * cexp (2 * π * I * (p.1 * w + p.2 * (0 : ℂ)))
  have he (p : ℤ × ℤ) (w : ℂ) : HasDerivAt (e p) (2 * π * I * (p.1 * e p w)) w := by
    refine ((((hasDerivAt_id w).const_mul (p.1 : ℂ)).add_const _).const_mul
      (2 * π * I)).cexp.const_mul (jacobiCoeff φ p) |>.congr_deriv ?_
    rw [id]
    ring1
  have hU : IsOpen {w : ℂ | τ.im / 2 < w.im} := isOpen_lt continuous_const continuous_im
  have h : HasSum (fun p ↦ deriv (e p) τ) (deriv (fun w ↦ ∑' p, e p w) τ) :=
    hasSum_deriv_of_summable_norm (hc (τ₀, 0)).summable.norm
      (fun p w _ ↦ (he p w).differentiableAt.differentiableWithinAt) hU
      (fun p w hw ↦ norm_mul_jacobiFourierExp_le (τ := ⟨w, (half_pos τ.im_pos).trans hw⟩) hφ p
        (by simpa [τ₀] using le_of_lt hw)) (half_lt_self τ.im_pos)
  have h' : (fun τ : ℍ ↦ φ (τ, 0)) ∘ ofComplex =ᶠ[𝓝 (τ : ℂ)] fun w ↦ ∑' p, e p w := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos] with w hw
    rw [Function.comp_apply, ofComplex_apply_of_im_pos hw]
    exact (hc (⟨w, hw⟩, 0)).tsum_eq.symm
  rw [normalizedDerivOfComplex, h'.deriv_eq]
  refine (h.mul_left (2 * π * I)⁻¹).congr_fun fun p ↦ ?_
  rw [(he p τ).deriv, inv_mul_cancel_left₀ two_pi_I_ne_zero, mul_assoc]
  rfl

private lemma slash_jacobiTaylorTwo (hφ : φ ∈ jacobiFormSpace k N) :
    ((k * (2 * π * I)⁻¹ ^ 2 : ℂ) • jacobiSecondDeriv φ -
      (2 * N : ℂ) • D fun τ ↦ φ (τ, 0)) ∣[k + 2] γ =
      (k * (2 * π * I)⁻¹ ^ 2 : ℂ) • jacobiSecondDeriv φ - (2 * N : ℂ) • D fun τ ↦ φ (τ, 0) := by
  ext τ
  have hD : denom γ τ ≠ 0 := denom_ne_zero γ τ
  have h₁ : D (fun τ ↦ φ (τ, 0)) τ = D (fun τ ↦ φ (τ, 0)) (γ • τ) * denom γ τ ^ (-(k + 2)) -
      k * (2 * π * I)⁻¹ * (γ 1 0 / denom γ τ) * φ (τ, 0) := by
    nth_rw 1 [← slash_apply_zero γ hφ]
    rw [normalizedDerivOfComplex_SL_slash (mdifferentiable_apply_zero hφ), slash_apply_zero γ hφ,
      Pi.sub_apply, SL_slash_apply]
  have h₂ : jacobiSecondDeriv φ (γ • τ) * denom γ τ ^ (-(k + 2)) = jacobiSecondDeriv φ τ +
      4 * π * I * N * (γ 1 0 / denom γ τ) * φ (τ, 0) := by
    rw [jacobiSecondDeriv_smul_eq_add γ τ hφ, zpow_neg, zpow_add₀ hD, zpow_add₀ hD, zpow_one,
      zpow_ofNat]
    field_simp
  have h₃ : (2 * π * I)⁻¹ * (2 * π * I) = 1 := inv_mul_cancel₀ two_pi_I_ne_zero
  rw [SL_slash_apply]
  simp only [Pi.sub_apply, Pi.smul_apply]
  linear_combination k * (2 * π * I)⁻¹ ^ 2 * h₂ + 2 * N * h₁ +
    2 * N * k * (2 * π * I)⁻¹ * (γ 1 0 / denom γ τ) * φ (τ, 0) * h₃

private lemma isZeroAtImInfty_jacobiTaylorTwo (hφ : φ ∈ jacobiFormSpace k N) : IsZeroAtImInfty
    ((k * (2 * π * I)⁻¹ ^ 2 : ℂ) • jacobiSecondDeriv φ - (2 * N : ℂ) • D fun τ ↦ φ (τ, 0)) := by
  rw [sub_eq_add_neg]
  exact (ZeroAtFilter.smul _ (isZeroAtImInfty_jacobiSecondDeriv hφ)).add <|
    (ZeroAtFilter.smul _ (isZeroAtImInfty_normalizedDerivOfComplex (mdifferentiable_apply_zero hφ)
      (isBoundedAtImInfty_apply_zero hφ))).neg

/-- **The second development coefficient** `D₂φ = k (2πi)⁻² ∂²φ/∂z²(τ, 0) - 2N (2πi)⁻¹ d/dτ φ(τ, 0)`
of a Jacobi form `φ ∈ J_{k,N}`, a cusp form of weight `k + 2` on `SL(2, ℤ)` (Eichler and Zagier,
Theorem 3.1). -/
noncomputable def jacobiTaylorTwo (hφ : φ ∈ jacobiFormSpace k N) : CuspForm 𝒮ℒ (k + 2) where
  toFun := (k * (2 * π * I)⁻¹ ^ 2 : ℂ) • jacobiSecondDeriv φ - (2 * N : ℂ) • D fun τ ↦ φ (τ, 0)
  slash_action_eq' := fun _ ⟨γ, hγ⟩ ↦ hγ ▸ slash_jacobiTaylorTwo γ hφ
  holo' := ((mdifferentiable_jacobiSecondDeriv hφ).const_smul _).sub <|
    (normalizedDerivOfComplex_mdifferentiable (mdifferentiable_apply_zero hφ)).const_smul _
  zero_at_cusps' hc := (OnePoint.isZeroAt_iff_forall_SL2Z hc).mpr fun γ _ ↦
    (slash_jacobiTaylorTwo γ hφ).symm ▸ isZeroAtImInfty_jacobiTaylorTwo hφ

lemma jacobiTaylorTwo_apply (hφ : φ ∈ jacobiFormSpace k N) : jacobiTaylorTwo hφ τ =
    k * (2 * π * I)⁻¹ ^ 2 * jacobiSecondDeriv φ τ - 2 * N * D (fun τ ↦ φ (τ, 0)) τ :=
  rfl

/-- **The `q`-expansion of `D₂φ`**: `D₂φ = ∑_n (∑_r (k r² - 2Nn) c(n, r)) qⁿ` for a Jacobi form
`φ ∈ J_{k,N}` with Fourier coefficients `c(n, r)`. -/
lemma hasSum_jacobiTaylorTwo (hφ : φ ∈ jacobiFormSpace k N) : HasSum (fun p : ℤ × ℤ ↦
    (k * p.2 ^ 2 - 2 * N * p.1) * jacobiCoeff φ p * jacobiFourierExp p (τ, 0))
      (jacobiTaylorTwo hφ τ) := by
  refine (((hasSum_jacobiSecondDeriv τ hφ).mul_left _).sub <|
    (hasSum_normalizedDerivOfComplex_apply_zero τ hφ).mul_left _).congr_fun fun p ↦ ?_
  have h : (2 * π * I)⁻¹ * (2 * π * I) = 1 := inv_mul_cancel₀ two_pi_I_ne_zero
  linear_combination (-(k * p.2 ^ 2 * jacobiCoeff φ p * jacobiFourierExp p (τ, 0)) *
    ((2 * π * I)⁻¹ * (2 * π * I) + 1)) * h

/-- **The second development coefficient vanishes for small weights**: for a Jacobi form
`φ ∈ J_{k,N}` with `k < 10` and Fourier coefficients `c(n, r)`, `∑_r (k r² - 2Nn) c(n, r) = 0` for
every `n`, as there are no nonzero cusp forms of weight `k + 2 < 12` on `SL(2, ℤ)`. -/
lemma tsum_sub_mul_jacobiCoeff_eq_zero (hφ : φ ∈ jacobiFormSpace k N) (hk : k < 10) (n : ℤ) :
    ∑' r : ℤ, (k * r ^ 2 - 2 * N * n) * jacobiCoeff φ (n, r) = 0 := by
  have h : jacobiTaylorTwo hφ = 0 :=
    rank_zero_iff_forall_zero.mp (CuspForm.rank_eq_zero_of_weight_lt_twelve (by omega)) _
  exact tsum_eq_zero_of_hasSum_jacobiFourierExp (c := fun p ↦
    (k * p.2 ^ 2 - 2 * N * p.1) * jacobiCoeff φ p) (fun τ ↦ by
      simpa [h] using hasSum_jacobiTaylorTwo τ hφ) n

end ModularForm
