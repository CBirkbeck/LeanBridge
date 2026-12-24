import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Siegel.DegreeTwoTaylor
import TauCeti.Analysis.SpecialFunctions.JacobiTheta.Basic

/-!
# Theta constants of degree 2 along the diagonal

At the points `diag(τ, ω)` of `ℋ₂` the theta constant of degree `2` and characteristic
`((a, b), (c, d))` is the product `J_{a,c}(τ) J_{b,d}(ω)` of two series in one variable,
`J_{a,c}(w) = ∑ₘ e^{πi((m + a/2)²w + (m + a/2)c)} = e^{πi(a²w/4 + ac/2)} θ((aw + c)/2, w)` for
Jacobi's theta function `θ = jacobiTheta₂`. Along the line `(τ, z; z, ω)` the terms of the theta
series are bounded by `e^{-πδ(x₁² + x₂²)}` on the strip `|Im z| < δ`, for `2δ ≤ min(Im τ, Im ω)`,
so the series can be differentiated term by term in `z`, and the coefficient of `z` at `z = 0` is
`2πi K_{a,c}(τ) K_{b,d}(ω)`, with `K_{a,c}(w) = ∑ₘ (m + a/2) e^{πi((m + a/2)²w + (m + a/2)c)}`.

For the odd characteristic `((1, 1), (1, 1))`, `J_{1,1} = 0` and `K_{1,1}(w) = (i/2) θ₁′(0|w)`, so
this theta constant vanishes on the diagonal and its coefficient of `z` is
`-(πi/2) θ₁′(0|τ) θ₁′(0|ω)`, where `θ₁ = TauCeti.jacobiThetaOne`.

## Main results

* `SiegelUpperHalfSpace.hasSum_cexp_jacobiTheta₂`: the series `J_{a,c}` in terms of `jacobiTheta₂`.
* `SiegelUpperHalfSpace.hasSum_mul_cexp_jacobiTheta₂`: the series `K_{a,c}` in terms of
  `jacobiTheta₂` and its derivative `jacobiTheta₂'`.
* `SiegelUpperHalfSpace.thetaConstant_diagonalPoint`: the theta constants on the diagonal.
* `SiegelUpperHalfSpace.taylorCoeff_one_thetaConstant`: their coefficient of `z` along the diagonal.
* `SiegelUpperHalfSpace.thetaConstant_one_one_diagonalPoint`: `θ₁₁₁₁` vanishes on the diagonal.
* `SiegelUpperHalfSpace.taylorCoeff_one_thetaConstant_one_one`: the coefficient of `z` of `θ₁₁₁₁`.
-/

open Complex Filter Matrix Real Topology UpperHalfPlane TauCeti

namespace SiegelUpperHalfSpace

variable {τ ω : ℍ} {a b c d : ℤ} {s t w : ℂ}

/-! ### One-variable series -/

private lemma hasSum_fin_two_mul {f g : ℤ → ℂ} (hf : HasSum f s) (hg : HasSum g t) :
    HasSum (fun n : Fin 2 → ℤ ↦ f (n 0) * g (n 1)) (s * t) :=
  (finTwoArrowEquiv ℤ).hasSum_iff.mpr <| hf.mul hg <| summable_mul_of_summable_norm
    (summable_norm_iff.mpr hf.summable) (summable_norm_iff.mpr hg.summable)

private lemma cexp_eq_mul_jacobiTheta₂_term (m : ℤ) :
    cexp (π * I * ((m + a / 2 : ℂ) ^ 2 * w + (m + a / 2 : ℂ) * c)) =
    cexp (π * I * (a ^ 2 * w / 4 + a * c / 2)) * jacobiTheta₂_term m ((a * w + c) / 2) w := by
  rw [jacobiTheta₂_term, ← Complex.exp_add]
  congr 1
  ring1

variable (a c) in
/-- **The series `J_{a,c}` in terms of Jacobi's theta function**:
`∑ₘ e^{πi((m + a/2)²w + (m + a/2)c)} = e^{πi(a²w/4 + ac/2)} θ((aw + c)/2, w)`. -/
lemma hasSum_cexp_jacobiTheta₂ (hw : 0 < w.im) : HasSum
    (fun m : ℤ ↦ cexp (π * I * ((m + a / 2 : ℂ) ^ 2 * w + (m + a / 2 : ℂ) * c)))
    (cexp (π * I * (a ^ 2 * w / 4 + a * c / 2)) * jacobiTheta₂ ((a * w + c) / 2) w) :=
  ((hasSum_jacobiTheta₂_term _ hw).mul_left _).congr_fun cexp_eq_mul_jacobiTheta₂_term

variable (a c) in
/-- **The series `K_{a,c}` in terms of Jacobi's theta function**:
`∑ₘ (m + a/2) e^{πi((m + a/2)²w + (m + a/2)c)}` is `e^{πi(a²w/4 + ac/2)}` times
`θ′((aw + c)/2, w)/(2πi) + (a/2) θ((aw + c)/2, w)`, where `θ′ = jacobiTheta₂'` is the derivative of
`θ = jacobiTheta₂` in its first variable. -/
lemma hasSum_mul_cexp_jacobiTheta₂ (hw : 0 < w.im) : HasSum
    (fun m : ℤ ↦ (m + a / 2 : ℂ) * cexp (π * I * ((m + a / 2 : ℂ) ^ 2 * w + (m + a / 2 : ℂ) * c)))
    (cexp (π * I * (a ^ 2 * w / 4 + a * c / 2)) * (jacobiTheta₂' ((a * w + c) / 2) w / (2 * π * I) +
      a / 2 * jacobiTheta₂ ((a * w + c) / 2) w)) := by
  refine (((hasSum_jacobiTheta₂'_term _ hw).div_const _).add
    ((hasSum_jacobiTheta₂_term _ hw).mul_left _) |>.mul_left _).congr_fun fun _ ↦ ?_
  rw [cexp_eq_mul_jacobiTheta₂_term, jacobiTheta₂'_term]
  field_simp

/-! ### Theta constants on the diagonal -/

/-- **Theta constants of degree 2 on the diagonal**: `θ_{(a,b),(c,d)}(diag(τ, ω))` is the product of
the series `J_{a,c}(τ) = ∑ₘ e^{πi((m + a/2)²τ + (m + a/2)c)}` and `J_{b,d}(ω)`. -/
lemma thetaConstant_diagonalPoint
    (hs : HasSum (fun m : ℤ ↦ cexp (π * I * ((m + a / 2 : ℂ) ^ 2 * τ + (m + a / 2 : ℂ) * c))) s)
    (ht : HasSum (fun m : ℤ ↦ cexp (π * I * ((m + b / 2 : ℂ) ^ 2 * ω + (m + b / 2 : ℂ) * d))) t) :
    thetaConstant ![a, b] ![c, d] (diagonalPoint τ ω) = s * t := by
  rw [thetaConstant, ← (hasSum_fin_two_mul hs ht).tsum_eq]
  refine tsum_congr fun _ ↦ ?_
  rw [← Complex.exp_add]
  congr 1
  simp [diagonalPoint_val, dotProduct]
  ring1

private lemma norm_cexp_le {x y δ : ℝ} (hτ : 2 * δ ≤ τ.im) (hω : 2 * δ ≤ ω.im) (hw : |w.im| < δ) :
    ‖cexp (π * I * ((x : ℂ) ^ 2 * τ + x * c) + π * I * ((y : ℂ) ^ 2 * ω + y * d) +
      2 * π * I * x * y * w)‖ ≤ rexp (-(π * δ * x ^ 2)) * rexp (-(π * δ * y ^ 2)) := by
  rw [Complex.norm_exp, ← Real.exp_add, Real.exp_le_exp]
  have h : (π * I * ((x : ℂ) ^ 2 * τ + x * c) + π * I * ((y : ℂ) ^ 2 * ω + y * d) +
      2 * π * I * x * y * w).re = -(π * (x ^ 2 * τ.im + y ^ 2 * ω.im + 2 * x * y * w.im)) := by
    simp [sq]
    ring1
  rcases abs_lt.mp hw with ⟨h₁, h₂⟩
  rw [h]
  nlinarith [Real.pi_pos, mul_nonneg (sub_nonneg.mpr hτ) (sq_nonneg x),
    mul_nonneg (sub_nonneg.mpr hω) (sq_nonneg y), mul_nonneg (by linarith : 0 ≤ δ + w.im)
      (sq_nonneg (x + y)), mul_nonneg (by linarith : 0 ≤ δ - w.im) (sq_nonneg (x - y))]

/-- **The coefficient of `z` of a theta constant of degree 2 along the diagonal**: at the points
`(τ, z; z, ω)`, the coefficient of `z` in `θ_{(a,b),(c,d)}` is `2πi K_{a,c}(τ) K_{b,d}(ω)`, where
`K_{a,c}(τ) = ∑ₘ (m + a/2) e^{πi((m + a/2)²τ + (m + a/2)c)}`: the theta series is differentiated
term by term on the strip `|Im z| < δ`, `δ = min(Im τ, Im ω)/2`, where the terms are bounded by
`e^{-πδ(x₁² + x₂²)}`. -/
lemma taylorCoeff_one_thetaConstant (hs : HasSum (fun m : ℤ ↦ (m + a / 2 : ℂ) *
      cexp (π * I * ((m + a / 2 : ℂ) ^ 2 * τ + (m + a / 2 : ℂ) * c))) s)
    (ht : HasSum (fun m : ℤ ↦ (m + b / 2 : ℂ) *
      cexp (π * I * ((m + b / 2 : ℂ) ^ 2 * ω + (m + b / 2 : ℂ) * d))) t) :
    taylorCoeff (thetaConstant ![a, b] ![c, d]) 1 τ ω = 2 * π * I * (s * t) := by
  let x (n : Fin 2 → ℤ) : ℝ := n 0 + a / 2
  let y (n : Fin 2 → ℤ) : ℝ := n 1 + b / 2
  let F (n : Fin 2 → ℤ) (z : ℂ) : ℂ := cexp (π * I * ((x n : ℂ) ^ 2 * τ + x n * c) +
    π * I * ((y n : ℂ) ^ 2 * ω + y n * d) + 2 * π * I * x n * y n * z)
  let δ : ℝ := min τ.im ω.im / 2
  have hδ : 0 < δ := half_pos (lt_min τ.im_pos ω.im_pos)
  have hτ : 2 * δ ≤ τ.im := (mul_div_cancel₀ _ two_ne_zero).trans_le (min_le_left _ _)
  have hω : 2 * δ ≤ ω.im := (mul_div_cancel₀ _ two_ne_zero).trans_le (min_le_right _ _)
  have hF (n : Fin 2 → ℤ) (z : ℂ) : HasDerivAt (F n) (F n z * (2 * π * I * x n * y n)) z := by
    simpa using (((hasDerivAt_id z).const_mul (2 * π * I * x n * y n)).const_add
      (π * I * ((x n : ℂ) ^ 2 * τ + x n * c) + π * I * ((y n : ℂ) ^ 2 * ω + y n * d))).cexp
  have hU : IsOpen {z : ℂ | |z.im| < δ} :=
    isOpen_lt (continuous_abs.comp continuous_im) continuous_const
  have hsum : Summable fun n : Fin 2 → ℤ ↦ rexp (-(π * δ * x n ^ 2)) * rexp (-(π * δ * y n ^ 2)) :=
    (finTwoArrowEquiv ℤ).summable_iff.mpr <|
      (summable_rexp_neg_mul_add_sq hδ _).mul_of_nonneg (summable_rexp_neg_mul_add_sq hδ _)
        (fun _ ↦ (Real.exp_pos _).le) fun _ ↦ (Real.exp_pos _).le
  have h₁ : HasSum (fun n ↦ deriv (F n) 0) (deriv (fun z ↦ ∑' n, F n z) 0) :=
    hasSum_deriv_of_summable_norm hsum
      (fun n z _ ↦ (hF n z).differentiableAt.differentiableWithinAt) hU
      (fun _ _ hz ↦ norm_cexp_le hτ hω hz) (by simpa using hδ)
  have h₂ : (fun z ↦ extend (thetaConstant ![a, b] ![c, d]) !![(τ : ℂ), z; z, ω]) =ᶠ[𝓝 0]
      fun z ↦ ∑' n, F n z := by
    filter_upwards [(isOpen_lt (by fun_prop) continuous_const).mem_nhds
      (by simpa using mul_pos τ.im_pos ω.im_pos : (0 : ℂ) ∈ {z : ℂ | z.im ^ 2 < τ.im * ω.im})]
      with z hz
    refine (extend_val _ (ofEntries τ z ω τ.im_pos hz)).trans <| tsum_congr fun _ ↦ ?_
    congr 1
    simp [ofEntries, dotProduct, x, y]
    ring1
  have h₃ : HasSum (fun n ↦ deriv (F n) 0) (2 * π * I * (s * t)) := by
    refine ((hasSum_fin_two_mul hs ht).mul_left _).congr_fun fun n ↦ ?_
    rw [(hF n 0).deriv]
    simp [F, Complex.exp_add, x, y]
    ring1
  rw [taylorCoeff, iteratedDeriv_one, h₂.deriv_eq, Nat.factorial_one, Nat.cast_one, div_one]
  exact h₁.unique h₃

/-! ### The odd characteristic `((1, 1), (1, 1))` -/

private lemma jacobiTheta₂_add_one_div_two : jacobiTheta₂ ((w + 1) / 2) w = 0 := by
  rw [show (w + 1) / 2 = 0 / π + 1 / 2 + w / 2 by ring1]
  simpa using (jacobiThetaOne_def 0 w).symm.trans (jacobiThetaOne_zero w)

private lemma deriv_jacobiThetaOne_zero_eq (hw : 0 < w.im) : deriv (jacobiThetaOne · w) 0 =
    -I * cexp (π * I * w / 4) * jacobiTheta₂' ((w + 1) / 2) w / π := by
  have h₁ : HasDerivAt (fun z ↦ thetaMultiplier z w) (thetaMultiplier 0 w * I) 0 := by
    simpa [thetaMultiplier_def] using
      (((hasDerivAt_id (0 : ℂ)).const_mul I).add_const (π * I * w / 4)).cexp
  have h₂ : HasDerivAt (fun z : ℂ ↦ jacobiTheta₂ (z / π + 1 / 2 + w / 2) w)
      (jacobiTheta₂' (0 / π + 1 / 2 + w / 2) w * (1 / π)) 0 :=
    (hasDerivAt_jacobiTheta₂_fst _ hw).comp 0 <| by
      simpa using (((hasDerivAt_id (0 : ℂ)).div_const (π : ℂ)).add_const (1 / 2)).add_const (w / 2)
  have h₃ : (jacobiThetaOne · w) =
      fun z ↦ -I * thetaMultiplier z w * jacobiTheta₂ (z / π + 1 / 2 + w / 2) w :=
    funext fun z ↦ jacobiThetaOne_def z w
  rw [h₃, ((h₁.const_mul (-I)).fun_mul h₂).deriv,
    show 0 / π + 1 / 2 + w / 2 = (w + 1) / 2 by ring1, jacobiTheta₂_add_one_div_two,
    thetaMultiplier_def]
  simp
  ring1

/-- **The theta constant `θ₁₁₁₁` vanishes on the diagonal**, since `J_{1,1} = 0`. -/
lemma thetaConstant_one_one_diagonalPoint :
    thetaConstant ![1, 1] ![1, 1] (diagonalPoint τ ω) = 0 := by
  rw [thetaConstant_diagonalPoint (hasSum_cexp_jacobiTheta₂ 1 1 τ.im_pos)
    (hasSum_cexp_jacobiTheta₂ 1 1 ω.im_pos)]
  simp [jacobiTheta₂_add_one_div_two]

private lemma hasSum_mul_cexp_one_one (ha : a = 1) (hc : c = 1) (hw : 0 < w.im) : HasSum
    (fun m : ℤ ↦ (m + a / 2 : ℂ) * cexp (π * I * ((m + a / 2 : ℂ) ^ 2 * w + (m + a / 2 : ℂ) * c)))
    (I / 2 * deriv (jacobiThetaOne · w) 0) := by
  subst ha hc
  convert hasSum_mul_cexp_jacobiTheta₂ 1 1 hw using 1
  rw [deriv_jacobiThetaOne_zero_eq hw]
  simp only [Int.cast_one, one_pow, one_mul, jacobiTheta₂_add_one_div_two]
  rw [show (π : ℂ) * I * (w / 4 + 1 / 2) = π * I * w / 4 + π / 2 * I by ring1, Complex.exp_add,
    exp_pi_div_two_mul_I]
  field_simp
  linear_combination (-jacobiTheta₂' ((w + 1) / 2) w) * I_sq

/-- **The coefficient of `z` of `θ₁₁₁₁` along the diagonal**: at the points `(τ, z; z, ω)` it is
`-(πi/2) θ₁′(0|τ) θ₁′(0|ω)`, since `K_{1,1}(τ) = (i/2) θ₁′(0|τ)`. -/
lemma taylorCoeff_one_thetaConstant_one_one : taylorCoeff (thetaConstant ![1, 1] ![1, 1]) 1 τ ω =
    -(π * I / 2) * (deriv (jacobiThetaOne · τ) 0 * deriv (jacobiThetaOne · ω) 0) := by
  rw [taylorCoeff_one_thetaConstant (hasSum_mul_cexp_one_one rfl rfl τ.im_pos)
    (hasSum_mul_cexp_one_one rfl rfl ω.im_pos)]
  linear_combination (π * I / 2 * (deriv (jacobiThetaOne · τ) 0 *
    deriv (jacobiThetaOne · ω) 0)) * I_sq

end SiegelUpperHalfSpace
