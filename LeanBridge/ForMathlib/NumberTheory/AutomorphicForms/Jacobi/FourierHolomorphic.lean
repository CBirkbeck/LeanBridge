import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Jacobi.WeightTwoVanishing
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc

/-!
# Holomorphy and derivatives of Fourier series on `ℍ × ℂ`

A Fourier series `f(τ, z) = ∑ c(n, r) e^{2πi(nτ + rz)}` which converges absolutely at every point of
`ℍ × ℂ`, with `c(n, r) = 0` for `n < 0`, is holomorphic: where `Im τ > v` and `|Im z| < δ`, it is
dominated by the sum of the series at `(iv, iδ)` and at `(iv, -iδ)`. So the holomorphy of a Jacobi
form follows from its Fourier expansion. Every derivative in `z` can be taken termwise.

## Main results

* `ModularForm.HasJacobiFourierExpansion.mdifferentiable`: a function on `ℍ × ℂ` with a Fourier
  expansion supported on `n ≥ 0` is holomorphic.
* `ModularForm.HasJacobiFourierExpansion.hasSum_iteratedDeriv`:
  `∂ⁱf/∂zⁱ(τ, z) = ∑ c(n, r) (2πir)ⁱ e^{2πi(nτ + rz)}`.
-/

open Complex Real TauCeti

open scoped Manifold

open UpperHalfPlane hiding I

namespace ModularForm

variable {f : ℍ × ℂ → ℂ} {c : ℤ × ℤ → ℂ}

/-- **Fourier series on `ℍ × ℂ` are holomorphic**: if `f(τ, z) = ∑ c(n, r) e^{2πi(nτ + rz)}` for
every `(τ, z) ∈ ℍ × ℂ`, the sum converging unconditionally, and `c(n, r) = 0` for `n < 0`, then `f`
is holomorphic. -/
lemma HasJacobiFourierExpansion.mdifferentiable (hc : HasJacobiFourierExpansion f c)
    (h₀ : ∀ p, c p ≠ 0 → 0 ≤ p.1) : MDiff f := fun x ↦ by
  let U : Set (ℂ × ℂ) := {w | x.1.im / 2 < w.1.im ∧ |w.2.im| < |x.2.im| + 1}
  let y (ε : ℝ) : ℍ × ℂ := (UpperHalfPlane.mk ((x.1.im / 2 : ℝ) * I) (by simpa using x.1.im_pos),
    (ε * (|x.2.im| + 1) : ℝ) * I)
  have hU : IsOpen U :=
    (isOpen_lt continuous_const <| Complex.continuous_im.comp continuous_fst).inter <|
      isOpen_lt (Complex.continuous_im.comp continuous_snd).abs continuous_const
  have hs :
      Summable fun p ↦ ‖c p * jacobiFourierExp p (y (-1))‖ + ‖c p * jacobiFourierExp p (y 1)‖ :=
    (hc _).summable.norm.add (hc _).summable.norm
  have hF : AnalyticOnNhd ℂ (fun w ↦ ∑' p : ℤ × ℤ, c p * cexp (2 * π * I * (p.1 * w.1 + p.2 * w.2)))
      U := by
    refine analyticOnNhd_tsum_of_summable_norm_of_finiteDimensional hs (fun p ↦ by fun_prop) hU
      fun p w hw ↦ ?_
    rcases eq_or_ne (c p) 0 with hp | hp
    · simp [hp]
    have h₁ : (p.1 : ℝ) * (x.1.im / 2) ≤ p.1 * w.1.im :=
      mul_le_mul_of_nonneg_left hw.1.le <| mod_cast h₀ p hp
    have h₂ {ε : ℝ} (hε : p.2 * (ε * (|x.2.im| + 1)) ≤ p.2 * w.2.im) :
        ‖c p * cexp (2 * π * I * (p.1 * w.1 + p.2 * w.2))‖ ≤ ‖c p * jacobiFourierExp p (y ε)‖ := by
      rw [norm_mul, norm_mul, jacobiFourierExp, Complex.norm_exp, Complex.norm_exp]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
      simpa [y, pi_pos] using add_le_add h₁ hε
    rcases abs_lt.mp hw.2 with ⟨h₃, h₄⟩
    rcases le_total 0 (p.2 : ℝ) with hr | hr
    · exact le_add_of_le_of_nonneg (h₂ <| by nlinarith) (norm_nonneg _)
    · exact le_add_of_nonneg_of_le (norm_nonneg _) (h₂ <| by nlinarith)
  have hf : f = (fun w : ℂ × ℂ ↦ ∑' p : ℤ × ℤ, c p * cexp (2 * π * I * (p.1 * w.1 + p.2 * w.2))) ∘
      fun x : ℍ × ℂ ↦ ((x.1 : ℂ), x.2) :=
    funext fun x ↦ (hc x).tsum_eq.symm
  rw [hf]
  exact (hF _ ⟨half_lt_self x.1.im_pos, lt_add_one _⟩).differentiableAt.mdifferentiableAt.comp x
    ((mdifferentiable_coe.mdifferentiableAt.comp x mdifferentiableAt_fst).prodMk_space
      mdifferentiableAt_snd)

/-- **The derivatives in `z` of a Fourier series on `ℍ × ℂ`**: if
`f(τ, z) = ∑ c(n, r) e^{2πi(nτ + rz)}` for every `(τ, z) ∈ ℍ × ℂ`, the sum converging
unconditionally, then `∂ⁱf/∂zⁱ(τ, z) = ∑ c(n, r) (2πir)ⁱ e^{2πi(nτ + rz)}`. -/
lemma HasJacobiFourierExpansion.hasSum_iteratedDeriv (hc : HasJacobiFourierExpansion f c) (τ : ℍ)
    (z : ℂ) (i : ℕ) : HasSum (fun p ↦ c p * (2 * π * I * p.2) ^ i * jacobiFourierExp p (τ, z))
      (iteratedDeriv i (fun z ↦ f (τ, z)) z) := by
  induction i generalizing z with
  | zero => simpa using hc (τ, z)
  | succ i ih =>
    rw [iteratedDeriv_succ]
    refine (hasSum_deriv_of_hasSum_jacobiFourierExp τ ih z).congr_fun fun p ↦ ?_
    rw [pow_succ, ← mul_assoc]

end ModularForm
