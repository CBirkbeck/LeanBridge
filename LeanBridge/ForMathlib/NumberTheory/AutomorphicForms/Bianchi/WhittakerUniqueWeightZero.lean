import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Bianchi.MaassPicardFourierCoeff
import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Bianchi.WhittakerRadial

/-!
# The Fourier–Bessel functions of weight `0`

In weight `0` a Fourier mode `F(x, y) = ψ(μx) f(y)` of frequency `μ ∈ ℂ` (`bianchiFourierMode`,
`ψ(z) = e^{2πi(z + z̄)}`) takes values in `ℂ¹`, and its radial function of index `0` is `f` itself.
As the Casimir operators act on harmonic functions of weight `0` by `(0² - 4) / 8 = -1/2`, the first
Casimir equation of `F` is `y² f'' - y f' + (1 - 16π²|μ|²y²) f = 0`
(`bianchiRadialOperator_eq_zero_of_casimirOne`).

* For `μ ≠ 0`, this is the equation of the Fourier coefficients of a Maass form on `PSL(2, ℤ[i])`
  with spectral parameter `0`, for `κ = 4π|μ|`, whose solutions are `y K₀(4π|μ|y)` and
  `y I₀(4π|μ|y)`. A solution of moderate growth is integrable against a power of `y` at `∞`, hence a
  multiple of `y K₀(4π|μ|y)` (`Complex.eq_div_mul_mul_besselK_of_ode_of_integrableOn`). As the
  Whittaker vector of weight `0` is `W₀(u, t) = K₀(t)`, the harmonic Fourier modes of moderate
  growth are the multiples of the Fourier–Bessel function `y K₀(4π|μ|y) ψ(μx)`: this is the weight
  `0` case of the uniqueness of the Fourier–Bessel functions, which
  `LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Bianchi.WhittakerUnique` proves in every
  weight (`bianchiFourierMode_eq_smul_bianchiWhittakerFunction`).
* For `μ = 0`, it is the Euler equation `y² f'' - y f' + f = 0`, with the double exponent `1`, whose
  solutions are `c₁ y + c₂ y log y`: `g = y f' - f` solves `y g' = g`, so it is `g(1) y`, and then
  `f - f(1) y - g(1) y log y` solves the same equation and vanishes at `1`. So the constant term of
  a harmonic function of weight `0` is `c₁ y + c₂ y log y`.

## Main results

* `HyperbolicThreeSpace.bianchiWhittakerVector_zero`: the Whittaker vector of weight `0` is `K₀(t)`.
* `HyperbolicThreeSpace.IsBianchiHarmonic.apply_zero_eq_div_mul_mul_besselK`: a harmonic Fourier
  mode of weight `0`, frequency `μ ≠ 0` and moderate growth is a multiple of `y K₀(4π|μ|y)`.
* `HyperbolicThreeSpace.eq_zero_of_mul_eq_mul`: a solution of `y g' = c g` vanishing at `1`
  vanishes.
* `HyperbolicThreeSpace.IsBianchiHarmonic.apply_zero_eq_mul_add_mul_log`: a harmonic Fourier mode of
  weight `0` and frequency `0` is `c₁ y + c₂ y log y`.
-/

open Complex MeasureTheory Set

open scoped Real

namespace HyperbolicThreeSpace

variable {μ : ℂ} {f : ℝ → Fin 1 → ℂ} {y : ℝ}

/-- **The Whittaker vector of weight `0` is `K₀`**: `W₀(u, t) = K₀(t)`, so that the Fourier–Bessel
function of weight `0` and frequency `μ` (`bianchiWhittakerFunction`) is `y K₀(4π|μ|y) ψ(μx)`. -/
lemma bianchiWhittakerVector_zero (u : ℂ) (t : ℝ) (j : Fin 1) :
    bianchiWhittakerVector 0 u t j = besselK 0 t := by
  simp [bianchiWhittakerVector]

private lemma fourierModeRadial_zero_eq : fourierModeRadial f 0 = fun t ↦ f t 0 := by
  funext t
  rw [fourierModeRadial, pow_zero, one_mul, Fin.fin_one_eq_zero (Fin.ofNat 1 0)]

private lemma harmonicEigenvalue_zero : harmonicEigenvalue 0 = -2⁻¹ := by
  norm_num [harmonicEigenvalue]

/-- **The harmonic Fourier modes of weight `0` and moderate growth are multiples of `y K₀(4π|μ|y)`**
(LMFDB `mf.bianchi`): for `μ ≠ 0`, if the Fourier mode `ψ(μx) f(y)` of weight `0`
(`bianchiFourierMode`), with `f` of class `C²` on `(0, ∞)` and of moderate growth (`‖f(y)‖ ≤ C yⁿ`
for `y ≥ 1`), is harmonic, then `f(y) = f(1) / K₀(4π|μ|) · y K₀(4π|μ|y)`. Its first Casimir equation
is `y² f'' - y f' + (1 - 16π²|μ|²y²) f = 0`, whose solutions integrable against a power of `y` at
`∞` are the multiples of `y K₀(4π|μ|y)` (`Complex.eq_div_mul_mul_besselK_of_ode_of_integrableOn`).
-/
lemma IsBianchiHarmonic.apply_zero_eq_div_mul_mul_besselK
    (h : IsBianchiHarmonic 0 (bianchiFourierMode μ f)) (hμ : μ ≠ 0) (hf : ContDiffOn ℝ 2 f (Ioi 0))
    (hgrowth : ∃ (C : ℝ) (n : ℕ), ∀ y, 1 ≤ y → ‖f y‖ ≤ C * y ^ n) (hy : 0 < y) :
    f y 0 = f 1 0 / besselK 0 (4 * π * ‖μ‖) * (y * besselK 0 (4 * π * ‖μ‖ * y)) := by
  have hα : 0 < 4 * π * ‖μ‖ := mul_pos (by positivity) (norm_pos_iff.mpr hμ)
  have hv : ContDiffOn ℝ 2 (fun t ↦ f t 0) (Ioi 0) := contDiffOn_pi.mp hf 0
  have hode (t : ℝ) (ht : 0 < t) : (t : ℂ) ^ 2 * deriv (deriv fun t ↦ f t 0) t -
      t * deriv (fun t ↦ f t 0) t + (1 + 0 ^ 2 - ((4 * π * ‖μ‖ * t : ℝ) : ℂ) ^ 2) * f t 0 = 0 := by
    have h₁ : bianchiRadialOperator μ 0 (fourierModeRadial f) 0 t = 0 :=
      bianchiRadialOperator_eq_zero_of_casimirOne hf h.1 le_rfl ht
    rw [bianchiRadialOperator, fourierModeRadial_zero_eq, normSq_eq_norm_sq] at h₁
    push_cast at h₁ ⊢
    linear_combination 2 * h₁ + 2 * f t 0 * harmonicEigenvalue_zero
  rcases hgrowth with ⟨C, n, hC⟩
  have hint : IntegrableOn (fun t ↦ ‖f t 0‖ / t ^ (n + 2)) (Ioi 1) := by
    refine ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) one_pos).const_mul C).mono'
      (ContinuousOn.aestronglyMeasurable (fun t ht ↦ ?_) measurableSet_Ioi)
      ((ae_restrict_iff' measurableSet_Ioi).mpr (.of_forall fun t ht ↦ ?_))
    · have ht₀ : 0 < t := one_pos.trans ht
      exact ((hasDerivAt_of_contDiffOn_Ioi hv ht₀).continuousAt.norm.div
        (continuous_pow _).continuousAt (pow_ne_zero _ ht₀.ne')).continuousWithinAt
    · have ht₀ : 0 < t := one_pos.trans ht
      have e : C * t ^ (-2 : ℝ) * t ^ (n + 2) = C * t ^ n := by
        rw [Real.rpow_neg ht₀.le, Real.rpow_two, pow_add]
        field_simp
      rw [Real.norm_of_nonneg (div_nonneg (norm_nonneg _) (pow_nonneg ht₀.le _)),
        div_le_iff₀ (pow_pos ht₀ _), e]
      exact (norm_le_pi_norm (f t) 0).trans (hC t (mem_Ioi.mp ht).le)
  have hK : besselK (I * 0) (4 * π * ‖μ‖ * 1) ≠ 0 := by
    simpa using besselK_ofReal_ne_zero 0 (mul_pos hα one_pos)
  simpa using eq_div_mul_mul_besselK_of_ode_of_integrableOn hα
    (fun t ht ↦ hasDerivAt_of_contDiffOn_Ioi hv ht)
    (fun t ht ↦ hasDerivAt_deriv_of_contDiffOn_Ioi hv ht) hode hint one_pos hK hy

/-- **A solution of `y g' = c g` vanishing at `1` vanishes**: if `g : (0, ∞) → ℂ` has derivative
`g'` with `y g'(y) = c g(y)` and `g(1) = 0`, then `g = 0` on `(0, ∞)`, as `e^{-ct} g(e^t)` is
constant. -/
lemma eq_zero_of_mul_eq_mul {g g' : ℝ → ℂ} {c : ℂ} (hg : ∀ t, 0 < t → HasDerivAt g (g' t) t)
    (h : ∀ t : ℝ, 0 < t → t * g' t = c * g t) (h₁ : g 1 = 0) (hy : 0 < y) : g y = 0 := by
  have hd (t : ℝ) : HasDerivAt (fun t : ℝ ↦ cexp (-c * t) * g (Real.exp t)) 0 t := by
    have h₂ : HasDerivAt (fun t : ℝ ↦ cexp (-c * t)) (cexp (-c * t) * (-c * 1)) t :=
      ((hasDerivAt_id t).ofReal_comp.const_mul (-c)).cexp
    have h₃ : HasDerivAt (fun t : ℝ ↦ g (Real.exp t)) (Real.exp t • g' (Real.exp t)) t :=
      (hg _ (Real.exp_pos t)).scomp t (Real.hasDerivAt_exp t)
    convert h₂.mul h₃ using 1
    rw [real_smul, h _ (Real.exp_pos t)]
    ring1
  have h₂ : cexp (-c * (Real.log y : ℝ)) * g (Real.exp (Real.log y)) =
      cexp (-c * (0 : ℝ)) * g (Real.exp 0) :=
    is_const_of_deriv_eq_zero (fun t ↦ (hd t).differentiableAt) (fun t ↦ (hd t).deriv) _ _
  rw [Real.exp_log hy, Real.exp_zero, h₁, mul_zero] at h₂
  exact (mul_eq_zero.mp h₂).resolve_left (exp_ne_zero _)

/-- **The constant term of a harmonic function of weight `0` is `c₁ y + c₂ y log y`** (LMFDB
`mf.bianchi`): if the Fourier mode `f(y)` of frequency `0` and weight `0`, with `f` of class `C²` on
`(0, ∞)`, is harmonic, then `f(y) = f(1) y + (f'(1) - f(1)) y log y`. Its first Casimir equation is
the Euler equation `y² f'' - y f' + f = 0`, with the double exponent `1`: `y f' - f` is
`(f'(1) - f(1)) y`, and then `f(y) - f(1) y - (f'(1) - f(1)) y log y` vanishes, both functions
solving `y g' = g` with `g(1) = 0`. -/
lemma IsBianchiHarmonic.apply_zero_eq_mul_add_mul_log
    (h : IsBianchiHarmonic 0 (bianchiFourierMode 0 f)) (hf : ContDiffOn ℝ 2 f (Ioi 0))
    (hy : 0 < y) : f y 0 = f 1 0 * y + (deriv f 1 0 - f 1 0) * (y * Real.log y) := by
  have hv : ContDiffOn ℝ 2 (fun t ↦ f t 0) (Ioi 0) := contDiffOn_pi.mp hf 0
  have hd : deriv (fun t ↦ f t 0) 1 = deriv f 1 0 :=
    (hasDerivAt_pi.mp (((hf.contDiffAt (Ioi_mem_nhds one_pos)).differentiableAt
      two_ne_zero).hasDerivAt) 0).deriv
  have hode (t : ℝ) (ht : 0 < t) :
      (t : ℂ) ^ 2 * deriv (deriv fun t ↦ f t 0) t - t * deriv (fun t ↦ f t 0) t + f t 0 = 0 := by
    have h₁ : bianchiRadialOperator 0 0 (fourierModeRadial f) 0 t = 0 :=
      bianchiRadialOperator_eq_zero_of_casimirOne hf h.1 le_rfl ht
    rw [bianchiRadialOperator, fourierModeRadial_zero_eq, map_zero] at h₁
    push_cast at h₁
    linear_combination 2 * h₁ + 2 * f t 0 * harmonicEigenvalue_zero
  have hS (t : ℝ) (ht : 0 < t) :
      (t : ℂ) * deriv (fun t ↦ f t 0) t - f t 0 = (deriv (fun t ↦ f t 0) 1 - f 1 0) * t := by
    refine sub_eq_zero.mp (eq_zero_of_mul_eq_mul (g := fun t : ℝ ↦ (t : ℂ) *
      deriv (fun t ↦ f t 0) t - f t 0 - (deriv (fun t ↦ f t 0) 1 - f 1 0) * t)
      (g' := fun s ↦ s * deriv (deriv fun t ↦ f t 0) s - (deriv (fun t ↦ f t 0) 1 - f 1 0)) (c := 1)
      (fun s hs ↦ ?_) (fun s hs ↦ ?_) (by simp) ht)
    · have h₂ : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 s := (hasDerivAt_id s).ofReal_comp
      refine (((h₂.fun_mul (hasDerivAt_deriv_of_contDiffOn_Ioi hv hs)).fun_sub
        (hasDerivAt_of_contDiffOn_Ioi hv hs)).fun_sub
          (h₂.const_mul (deriv (fun t ↦ f t 0) 1 - f 1 0))).congr_deriv ?_
      ring1
    · linear_combination hode s hs
  have h₂ : f y 0 - f 1 0 * y - (deriv (fun t ↦ f t 0) 1 - f 1 0) * (y * Real.log y) = 0 := by
    refine eq_zero_of_mul_eq_mul (g := fun t : ℝ ↦ f t 0 - f 1 0 * t -
      (deriv (fun t ↦ f t 0) 1 - f 1 0) * (t * Real.log t)) (g' := fun s ↦
        deriv (fun t ↦ f t 0) s - f 1 0 - (deriv (fun t ↦ f t 0) 1 - f 1 0) * (Real.log s + 1))
      (c := 1) (fun s hs ↦ ?_) (fun s hs ↦ ?_) (by simp) hy
    · have h₃ : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 s := (hasDerivAt_id s).ofReal_comp
      have h₄ : HasDerivAt (fun s : ℝ ↦ (Real.log s : ℂ)) (s : ℂ)⁻¹ s := by
        simpa using (Real.hasDerivAt_log hs.ne').ofReal_comp
      refine (((hasDerivAt_of_contDiffOn_Ioi hv hs).fun_sub (h₃.const_mul (f 1 0))).fun_sub
        ((h₃.fun_mul h₄).const_mul (deriv (fun t ↦ f t 0) 1 - f 1 0))).congr_deriv ?_
      rw [mul_inv_cancel₀ (ofReal_ne_zero.mpr hs.ne')]
      ring1
    · linear_combination hS s hs
  rw [← hd]
  linear_combination h₂

end HyperbolicThreeSpace
