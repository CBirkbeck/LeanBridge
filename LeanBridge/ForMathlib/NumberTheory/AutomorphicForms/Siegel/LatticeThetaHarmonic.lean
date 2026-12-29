import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Siegel.LatticeThetaInversion
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Fourier.Poisson.Lattice
import TauCeti.Analysis.SpecialFunctions.Gaussian.Harmonic

/-!
# Theta series of degree 2 with a harmonic coefficient under the partial inversion

For skew maps `Aᵢ` of a real inner product space `E` and real `cᵢ`, the coefficient
`H(x, y) = ∑ᵢ cᵢ ⟪x, Aᵢ y⟫²` is a quadratic form in the alternating forms `⟪x, Aᵢ y⟫`, that is in
the `2 × 2` minors of `(x, y)`, and it is harmonic in `x` when `∑ᵢ cᵢ ‖Aᵢ y‖² = 0`. For
`ℤ`-submodules `L₁, L₂` of `E` and vectors `μ, ν`, the theta series of degree 2 of the pair of
cosets with this coefficient is
`Θ(Ω) = ∑_{(u, v) ∈ L₁ × L₂} H(μ + u, ν + v) e^{πi(τ‖μ+u‖² + 2z⟪μ+u, ν+v⟫ + ω‖ν+v‖²)}` for
`Ω = (τ, z; z, ω) ∈ ℋ₂`.

The directional derivative of `⟪x, v⟫ e^{-b‖x‖²}` along `v` is `(‖v‖² - 2b⟪x, v⟫²) e^{-b‖x‖²}`, so
for `∑ cᵢ ‖vᵢ‖² = 0` the function `(∑ cᵢ ⟪x, vᵢ⟫²) e^{-b‖x‖²}` is a combination of such derivatives,
and its Fourier transform on a space of dimension `2k` is
`-(π/b)^{k+2} (∑ cᵢ ⟪ξ, vᵢ⟫²) e^{-π²‖ξ‖²/b}`. For a lattice `L` of rank `2k`, Poisson summation over
the first column, at the real translates `μ + s(ν + v)` (where `H(x + sy, y) = H(x, y)`), followed
by the identity theorem in the complex parameter `z/τ` as in
`SiegelUpperHalfSpace.latticePairTheta_eq_partialInversion`, gives the law under the partial
inversion `J₁`: `Θ_{L,L;H}(μ, ν)(Ω) = -(covol L)⁻¹ (i/τ)^{k+2} Θ_{L^∨,L;e(⟪μ, ·⟫)H}(0, ν)(J₁Ω)`.

## Main definitions

* `SiegelUpperHalfSpace.wedgeQuadForm`: the coefficient `H(x, y) = ∑ᵢ cᵢ ⟪x, Aᵢ y⟫²`.
* `SiegelUpperHalfSpace.cosetPairTheta`: the theta series of a pair of cosets with a coefficient.

## Main results

* `fourier_sum_mul_inner_sq_mul_cexp_neg_mul_norm_sq`: the Fourier transform of a harmonic quadratic
  form times a Gaussian.
* `SiegelUpperHalfSpace.summable_cosetPairTheta`: the series converges absolutely.
* `SiegelUpperHalfSpace.cosetPairTheta_eq_partialInversion`: the law under `J₁`.

## References

* E. Freitag, *Siegelsche Modulfunktionen*, Grundlehren der mathematischen Wissenschaften 254,
  Springer, 1983.
* A. N. Andrianov, *Quadratic Forms and Hecke Operators*, Grundlehren der mathematischen
  Wissenschaften 286, Springer, 1987.
-/

open Complex Module Real SymplecticGroup ZLattice

open scoped FourierTransform LineDeriv RealInnerProductSpace SchwartzMap Topology UpperHalfPlane

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K : Type*} [Fintype K] {b : ℂ}
    {k : ℕ} (L₁ L₂ L : Submodule ℤ E) (H : E → E → ℂ) (μ ν : E) (Ω : SiegelUpperHalfSpace (Fin 2))
    {c : K → ℝ} {A : K → E →L[ℝ] E} (v : K → E) (x y : E) (β γ : ℝ) {α C R : ℝ} {σ t : ℂ}

namespace SchwartzMap

lemma lineDerivOp_innerMulGaussian_apply (hb : 0 < b.re) (u : E) : ∂_{u} (innerMulGaussian hb u) x =
    ((‖u‖ ^ 2 : ℝ) - 2 * b * (⟪x, u⟫ : ℂ) ^ 2) * cexp (-b * ‖x‖ ^ 2) := by
  have hl : DifferentiableAt ℝ (fun z : E ↦ (⟪z, u⟫ : ℂ)) x :=
    ofRealCLM.differentiableAt.comp x (differentiableAt_id.inner ℝ (differentiableAt_const u))
  have hG : DifferentiableAt ℝ (fun z : E ↦ cexp (-b * ‖z‖ ^ 2)) x :=
    coe_gaussian (V := E) hb ▸ (gaussian hb).differentiableAt
  have h : fderiv ℝ (fun z : E ↦ cexp (-b * ‖z‖ ^ 2)) x u = -2 * b * ⟪x, u⟫ * cexp (-b * ‖x‖ ^ 2) :=
    TauCeti.fderiv_cexp_neg_mul_norm_sq b x u
  simp only [neg_mul] at h
  rw [lineDerivOp_apply_eq_fderiv, funext (innerMulGaussian_apply hb u), fderiv_fun_mul hl hG]
  simp [h, fderiv_inner_apply]
  ring1

end SchwartzMap

variable (c) in
/-- The Schwartz function `-(2b)⁻¹ ∑ᵢ cᵢ ∂_{vᵢ}(⟪x, vᵢ⟫ e^{-b‖x‖²})`, which is
`(∑ᵢ cᵢ ⟪x, vᵢ⟫²) e^{-b‖x‖²}` when `∑ᵢ cᵢ ‖vᵢ‖² = 0`. -/
private noncomputable def harmonicGaussian (hb : 0 < b.re) : 𝓢(E, ℂ) :=
  ∑ i, (-(c i : ℂ) / (2 * b)) • ∂_{v i} (SchwartzMap.innerMulGaussian hb (v i))

private lemma coe_harmonicGaussian (hb : 0 < b.re) (hcv : ∑ i, c i * ‖v i‖ ^ 2 = 0) :
    (harmonicGaussian c v hb : E → ℂ) =
      fun z ↦ (∑ i, c i * ⟪z, v i⟫ ^ 2 : ℝ) * cexp (-b * ‖z‖ ^ 2) := by
  ext z
  have hb0 : b ≠ 0 := fun h ↦ by simp [h] at hb
  have hcv' : ∑ i, ((c i * ‖v i‖ ^ 2 : ℝ) : ℂ) = 0 := by
    rw [← ofReal_sum, hcv, ofReal_zero]
  have h (i : K) : -(c i : ℂ) / (2 * b) * ((((‖v i‖ ^ 2 : ℝ) : ℂ) - 2 * b * (⟪z, v i⟫ : ℂ) ^ 2) *
      cexp (-b * ‖z‖ ^ 2)) = (((c i * ⟪z, v i⟫ ^ 2 : ℝ) : ℂ) -
        (2 * b)⁻¹ * ((c i * ‖v i‖ ^ 2 : ℝ) : ℂ)) * cexp (-b * ‖z‖ ^ 2) := by
    push_cast
    field_simp
    ring1
  simp only [harmonicGaussian, sum_apply, smul_apply,
    SchwartzMap.lineDerivOp_innerMulGaussian_apply, smul_eq_mul, h]
  rw [← Finset.sum_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hcv', mul_zero, sub_zero,
    ofReal_sum]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- **The Fourier transform of a harmonic quadratic form times a Gaussian** on a real inner product
space of dimension `2k`, for `Re b > 0` and `∑ᵢ cᵢ ‖vᵢ‖² = 0`:
`𝓕((∑ᵢ cᵢ ⟪x, vᵢ⟫²) e^{-b‖x‖²})(ξ) = -(π/b)^{k+2} (∑ᵢ cᵢ ⟪ξ, vᵢ⟫²) e^{-π²‖ξ‖²/b}`. -/
lemma fourier_sum_mul_inner_sq_mul_cexp_neg_mul_norm_sq (hb : 0 < b.re) (hk : finrank ℝ E = 2 * k)
    (hcv : ∑ i, c i * ‖v i‖ ^ 2 = 0) (ξ : E) :
    𝓕 (fun x : E ↦ ((∑ i, c i * ⟪x, v i⟫ ^ 2 : ℝ) : ℂ) * cexp (-b * ‖x‖ ^ 2)) ξ =
      -(π / b) ^ (k + 2) * (∑ i, c i * ⟪ξ, v i⟫ ^ 2 : ℝ) * cexp (-π ^ 2 * ‖ξ‖ ^ 2 / b) := by
  have hb0 : b ≠ 0 := fun h ↦ by simp [h] at hb
  have hexp : (π / b : ℂ) ^ (finrank ℝ E / 2 + 1 : ℂ) = (π / b) ^ (k + 1) := by
    rw [hk, ← cpow_natCast]
    congr 1
    push_cast
    ring1
  have hF (i : K) : 𝓕 (SchwartzMap.innerMulGaussian hb (v i)) ξ =
      (π / b) ^ (k + 1) * (-I) * ⟪ξ, v i⟫ * cexp (-π ^ 2 * ‖ξ‖ ^ 2 / b) := by
    rw [SchwartzMap.fourier_coe, funext (SchwartzMap.innerMulGaussian_apply hb (v i)),
      TauCeti.fourier_inner_mul_cexp_neg_mul_norm_sq hb, hexp]
  rw [← coe_harmonicGaussian v hb hcv, ← SchwartzMap.fourier_coe, harmonicGaussian,
    FourierTransform.fourier_sum]
  simp only [FourierTransform.fourier_smul, sum_apply, smul_apply,
    SchwartzMap.fourier_lineDerivOp_apply, hF]
  rw [ofReal_sum, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [pow_succ]
  push_cast
  linear_combination (c i * π * ⟪ξ, v i⟫ ^ 2 * (π / b) ^ (k + 1) *
    cexp (-π ^ 2 * ‖ξ‖ ^ 2 / b) / b) * I_sq

namespace SiegelUpperHalfSpace

variable (c A) in
/-- The coefficient `H(x, y) = ∑ᵢ cᵢ ⟪x, Aᵢ y⟫²` of a theta series of degree 2. For skew `Aᵢ`
(`⟪y, Aᵢ y⟫ = 0`) it is a quadratic form in the alternating forms `⟪x, Aᵢ y⟫`, that is in the
`2 × 2` minors of `(x, y)`, and it is pluriharmonic when `∑ᵢ cᵢ ‖Aᵢ y‖² = 0` for every `y`. -/
def wedgeQuadForm : ℝ :=
  ∑ i, c i * ⟪x, A i y⟫ ^ 2

variable {x y} in
lemma wedgeQuadForm_add_smul (hA : ∀ i y, ⟪y, A i y⟫ = 0) (s : ℝ) :
    wedgeQuadForm c A (x + s • y) y = wedgeQuadForm c A x y := by
  simp [wedgeQuadForm, inner_add_left, inner_smul_left, hA]

lemma abs_wedgeQuadForm_le :
    |wedgeQuadForm c A x y| ≤ (∑ i, |c i| * ‖A i‖ ^ 2) * (‖x‖ ^ 2 * ‖y‖ ^ 2) := by
  rw [wedgeQuadForm, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  have h : |⟪x, A i y⟫| ≤ ‖x‖ * (‖A i‖ * ‖y‖) :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ((A i).le_opNorm y)
      (norm_nonneg x))
  rw [abs_mul, abs_pow, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  nlinarith [pow_le_pow_left₀ (abs_nonneg _) h 2]

/-- The **theta series of degree 2 of a pair of cosets with a coefficient**: for `ℤ`-submodules
`L₁, L₂` of `E`, vectors `μ, ν` and `H : E → E → ℂ`,
`Θ(Ω) = ∑_{(u, v) ∈ L₁ × L₂} H(μ + u, ν + v) e^{πi(τ‖μ+u‖² + 2z⟪μ+u, ν+v⟫ + ω‖ν+v‖²)}` for
`Ω = (τ, z; z, ω) ∈ ℋ₂`, with the junk value `0` where the series diverges. -/
noncomputable def cosetPairTheta : ℂ :=
  ∑' p : L₁ × L₂, H (μ + p.1) (ν + p.2) * cexp (π * I * (Ω.val 0 0 * (‖μ + p.1‖ ^ 2 : ℝ) +
    2 * Ω.val 0 1 * ⟪μ + p.1, ν + p.2⟫ + Ω.val 1 1 * (‖ν + p.2‖ ^ 2 : ℝ)))

private lemma sq_mul_rexp_le (hα : 0 < α) (r : ℝ) :
    r ^ 2 * rexp (-α * r ^ 2 + β * r + γ) ≤ 2 / α * rexp (-(α / 2) * r ^ 2 + β * r + γ) := by
  have h : α / 2 * r ^ 2 * rexp (-(α / 2) * r ^ 2) ≤ 1 := by
    have h₁ : α / 2 * r ^ 2 + 1 ≤ rexp (α / 2 * r ^ 2) := Real.add_one_le_exp _
    rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
    linarith
  have e : rexp (-α * r ^ 2 + β * r + γ) =
      rexp (-(α / 2) * r ^ 2) * rexp (-(α / 2) * r ^ 2 + β * r + γ) := by
    rw [← Real.exp_add]
    congr 1
    ring1
  refine Eq.trans_le ?_ (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity) h)
    (Real.exp_nonneg _))
  rw [e]
  field_simp

variable [FiniteDimensional ℝ E] [DiscreteTopology L₁] [DiscreteTopology L₂] in
/-- **The theta series of degree 2 of a pair of discrete cosets with a coefficient of quartic growth
converges absolutely** on `ℋ₂`. -/
lemma summable_cosetPairTheta (hH : ∀ x y, ‖H x y‖ ≤ C * (‖x‖ ^ 2 * ‖y‖ ^ 2)) :
    Summable fun p : L₁ × L₂ ↦ H (μ + p.1) (ν + p.2) * cexp (π * I *
      (Ω.val 0 0 * (‖μ + p.1‖ ^ 2 : ℝ) + 2 * Ω.val 0 1 * ⟪μ + p.1, ν + p.2⟫ +
        Ω.val 1 1 * (‖ν + p.2‖ ^ 2 : ℝ))) := by
  have hε : 0 < π * decay Ω := mul_pos Real.pi_pos (decay_pos Ω)
  have h₁ : Summable fun u : L₁ ↦ rexp (-(π * decay Ω / 2) * ‖μ + u‖ ^ 2) :=
    summable_exp_neg_mul_norm_add_sq L₁ (half_pos hε) μ
  have h₂ : Summable fun v : L₂ ↦ rexp (-(π * decay Ω / 2) * ‖ν + v‖ ^ 2) :=
    summable_exp_neg_mul_norm_add_sq L₂ (half_pos hε) ν
  refine ((h₁.mul_of_nonneg h₂ (fun _ ↦ Real.exp_nonneg _) fun _ ↦ Real.exp_nonneg _).mul_left
    (|C| * (2 / (π * decay Ω)) ^ 2)).of_norm_bounded fun p ↦ ?_
  have hx : ‖μ + p.1‖ ^ 2 * rexp (-(π * decay Ω) * ‖μ + p.1‖ ^ 2) ≤
      2 / (π * decay Ω) * rexp (-(π * decay Ω / 2) * ‖μ + p.1‖ ^ 2) := by
    simpa using sq_mul_rexp_le 0 0 hε ‖μ + p.1‖
  have hy : ‖ν + p.2‖ ^ 2 * rexp (-(π * decay Ω) * ‖ν + p.2‖ ^ 2) ≤
      2 / (π * decay Ω) * rexp (-(π * decay Ω / 2) * ‖ν + p.2‖ ^ 2) := by
    simpa using sq_mul_rexp_le 0 0 hε ‖ν + p.2‖
  have hC : ‖H (μ + p.1) (ν + p.2)‖ ≤ |C| * (‖μ + p.1‖ ^ 2 * ‖ν + p.2‖ ^ 2) :=
    (hH _ _).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
  rw [norm_mul]
  refine (mul_le_mul hC (norm_cexp_latticePairTheta_le Ω (μ + p.1) (ν + p.2)) (norm_nonneg _)
    (by positivity)).trans (Eq.trans_le (by ring1) ((mul_le_mul_of_nonneg_left
      (mul_le_mul hx hy (by positivity) (by positivity)) (abs_nonneg C)).trans_eq (by ring1)))

variable [FiniteDimensional ℝ E] [DiscreteTopology L₁] [DiscreteTopology L₂] in
private lemma cosetPairTheta_eq_tsum_tsum (hH : ∀ x y, ‖H x y‖ ≤ C * (‖x‖ ^ 2 * ‖y‖ ^ 2)) :
    cosetPairTheta L₁ L₂ H μ ν Ω = ∑' v : L₂, ∑' u : L₁, H (μ + u) (ν + v) *
      cexp (π * I * (Ω.val 0 0 * (‖μ + u‖ ^ 2 : ℝ) + 2 * Ω.val 0 1 * ⟪μ + u, ν + v⟫ +
        Ω.val 1 1 * (‖ν + v‖ ^ 2 : ℝ))) := by
  rw [cosetPairTheta, (summable_cosetPairTheta L₁ L₂ H μ ν Ω hH).tsum_prod]
  exact (summable_cosetPairTheta L₁ L₂ H μ ν Ω hH).tsum_comm.symm

lemma norm_wedgeQuadForm_le :
    ‖(wedgeQuadForm c A x y : ℂ)‖ ≤ (∑ i, |c i| * ‖A i‖ ^ 2) * (‖x‖ ^ 2 * ‖y‖ ^ 2) := by
  rw [norm_real, Real.norm_eq_abs]
  exact abs_wedgeQuadForm_le x y

private lemma norm_cexp_shift_le (ht : ‖t‖ ≤ R) :
    ‖cexp (π * I * σ * ((‖x‖ ^ 2 : ℝ) + 2 * t * ⟪x, y⟫ + t ^ 2 * (‖y‖ ^ 2 : ℝ)))‖ ≤
      rexp (-(π * σ.im) * ‖x‖ ^ 2 + 2 * π * ‖σ‖ * R * ‖y‖ * ‖x‖ + π * ‖σ‖ * R ^ 2 * ‖y‖ ^ 2) := by
  have hb : ‖t‖ * |⟪x, y⟫| ≤ R * (‖x‖ * ‖y‖) :=
    mul_le_mul ht (abs_real_inner_le_norm _ _) (abs_nonneg _) ((norm_nonneg t).trans ht)
  have ht₂ : ‖t‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg t) ht 2
  have hπσ : 0 ≤ π * ‖σ‖ := by positivity
  have e₁ : (π * I * σ * ((‖x‖ ^ 2 : ℝ) : ℂ)).re = -(π * σ.im) * ‖x‖ ^ 2 := by
    simp only [mul_re, mul_im, I_re, I_im, ofReal_re, ofReal_im]
    ring1
  have e₂ : (π * I * σ * (2 * t * ⟪x, y⟫)).re ≤ 2 * π * ‖σ‖ * R * ‖y‖ * ‖x‖ := by
    refine (re_le_norm _).trans ?_
    simp
    nlinarith [mul_le_mul_of_nonneg_left hb hπσ]
  have e₃ : (π * I * σ * (t ^ 2 * (‖y‖ ^ 2 : ℝ))).re ≤ π * ‖σ‖ * R ^ 2 * ‖y‖ ^ 2 := by
    refine (re_le_norm _).trans ?_
    simp
    nlinarith [mul_le_mul_of_nonneg_left ht₂ (mul_nonneg hπσ (sq_nonneg ‖y‖))]
  rw [Complex.norm_exp, Real.exp_le_exp, mul_add, mul_add, add_re, add_re, e₁]
  linarith

private lemma norm_cexp_dual_le (ht : ‖t‖ ≤ R) :
    ‖cexp (2 * π * I * t * ⟪y, x⟫) * cexp (π * I * (‖x‖ ^ 2 : ℝ) * σ)‖ ≤
      rexp (-(π * σ.im) * ‖x‖ ^ 2 + 2 * π * R * ‖y‖ * ‖x‖ + 0) := by
  have hb : ‖t‖ * |⟪y, x⟫| ≤ R * (‖y‖ * ‖x‖) :=
    mul_le_mul ht (abs_real_inner_le_norm _ _) (abs_nonneg _) ((norm_nonneg t).trans ht)
  have e₁ : (2 * π * I * t * ⟪y, x⟫).re ≤ 2 * π * R * ‖y‖ * ‖x‖ := by
    refine (re_le_norm _).trans ?_
    simp
    nlinarith [mul_le_mul_of_nonneg_left hb Real.pi_pos.le]
  have e₂ : (π * I * ((‖x‖ ^ 2 : ℝ) : ℂ) * σ).re = -(π * σ.im) * ‖x‖ ^ 2 := by
    simp only [mul_re, mul_im, I_re, I_im, ofReal_re, ofReal_im]
    ring1
  rw [norm_mul, Complex.norm_exp, Complex.norm_exp, ← Real.exp_add, Real.exp_le_exp, e₂]
  linarith

variable [FiniteDimensional ℝ E] [DiscreteTopology L] in
private lemma differentiable_tsum_wedge_shift (hσ : 0 < σ.im) :
    Differentiable ℂ fun t : ℂ ↦ ∑' x : L, (wedgeQuadForm c A (μ + x) y : ℂ) *
      cexp (π * I * σ * ((‖μ + x‖ ^ 2 : ℝ) + 2 * t * ⟪μ + x, y⟫ + t ^ 2 * (‖y‖ ^ 2 : ℝ))) := by
  intro t₀
  have hR : t₀ ∈ Metric.ball (0 : ℂ) (‖t₀‖ + 1) := mem_ball_zero_iff.mpr (lt_add_one _)
  have hα : 0 < π * σ.im := mul_pos Real.pi_pos hσ
  refine (differentiableOn_tsum_of_summable_norm ((summable_exp_neg_quadratic_norm_add L
    (half_pos hα) (2 * π * ‖σ‖ * (‖t₀‖ + 1) * ‖y‖) (π * ‖σ‖ * (‖t₀‖ + 1) ^ 2 * ‖y‖ ^ 2) μ).mul_left
      ((∑ i, |c i| * ‖A i‖ ^ 2) * ‖y‖ ^ 2 * (2 / (π * σ.im)))) (fun _ ↦ by fun_prop)
        Metric.isOpen_ball fun z _ ht ↦ ?_).differentiableAt (Metric.isOpen_ball.mem_nhds hR)
  rw [norm_mul]
  refine (mul_le_mul (norm_wedgeQuadForm_le (μ + z) y)
    (norm_cexp_shift_le (μ + z) y (mem_ball_zero_iff.mp ht).le (σ := σ)) (norm_nonneg _)
      (by positivity)).trans (Eq.trans_le (by ring1) ((mul_le_mul_of_nonneg_left
        (sq_mul_rexp_le (2 * π * ‖σ‖ * (‖t₀‖ + 1) * ‖y‖) (π * ‖σ‖ * (‖t₀‖ + 1) ^ 2 * ‖y‖ ^ 2) hα
          ‖μ + z‖) (by positivity : 0 ≤ (∑ i, |c i| * ‖A i‖ ^ 2) * ‖y‖ ^ 2)).trans_eq (by ring1)))

variable [FiniteDimensional ℝ E] [DiscreteTopology L] in
private lemma differentiable_tsum_wedge_dual (hσ : 0 < σ.im) :
    Differentiable ℂ fun t : ℂ ↦ ∑' m : L, cexp (2 * π * I * ⟪μ, m⟫) * wedgeQuadForm c A m y *
      (cexp (2 * π * I * t * ⟪y, (m : E)⟫) * cexp (π * I * (‖(m : E)‖ ^ 2 : ℝ) * σ)) := by
  intro t₀
  have hR : t₀ ∈ Metric.ball (0 : ℂ) (‖t₀‖ + 1) := mem_ball_zero_iff.mpr (lt_add_one _)
  have hα : 0 < π * σ.im := mul_pos Real.pi_pos hσ
  have h : Summable fun m : L ↦
      rexp (-(π * σ.im / 2) * ‖(m : E)‖ ^ 2 + 2 * π * (‖t₀‖ + 1) * ‖y‖ * ‖(m : E)‖ + 0) := by
    simpa only [zero_add] using summable_exp_neg_quadratic_norm_add L (half_pos hα)
      (2 * π * (‖t₀‖ + 1) * ‖y‖) 0 0
  refine (differentiableOn_tsum_of_summable_norm (h.mul_left
    ((∑ i, |c i| * ‖A i‖ ^ 2) * ‖y‖ ^ 2 * (2 / (π * σ.im)))) (fun _ ↦ by fun_prop)
      Metric.isOpen_ball fun m _ ht ↦ ?_).differentiableAt (Metric.isOpen_ball.mem_nhds hR)
  rw [norm_mul, norm_mul, norm_exp_two_pi_mul_I_mul_ofReal, one_mul]
  refine (mul_le_mul (norm_wedgeQuadForm_le (m : E) y)
    (norm_cexp_dual_le (m : E) y (mem_ball_zero_iff.mp ht).le (σ := σ)) (norm_nonneg _)
      (by positivity)).trans (Eq.trans_le (by ring1) ((mul_le_mul_of_nonneg_left
        (sq_mul_rexp_le (2 * π * (‖t₀‖ + 1) * ‖y‖) 0 hα ‖(m : E)‖)
          (by positivity : 0 ≤ (∑ i, |c i| * ‖A i‖ ^ 2) * ‖y‖ ^ 2)).trans_eq (by ring1)))

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [DiscreteTopology L]
  [IsZLattice ℝ L] (t) in
private lemma tsum_wedge_shift_eq (hk : finrank ℝ E = 2 * k) (hA : ∀ i y, ⟪y, A i y⟫ = 0)
    (hH : ∀ y, ∑ i, c i * ‖A i y‖ ^ 2 = 0) (τ : ℍ) :
    ∑' x : L, (wedgeQuadForm c A (μ + x) y : ℂ) *
      cexp (π * I * τ * ((‖μ + x‖ ^ 2 : ℝ) + 2 * t * ⟪μ + x, y⟫ + t ^ 2 * (‖y‖ ^ 2 : ℝ))) =
        (covolume L : ℂ)⁻¹ * (-(I / τ) ^ (k + 2) * ∑' m : dual L, cexp (2 * π * I * ⟪μ, m⟫) *
          wedgeQuadForm c A m y * (cexp (2 * π * I * t * ⟪y, (m : E)⟫) *
            cexp (π * I * (‖(m : E)‖ ^ 2 : ℝ) * (ModularGroup.S • τ : ℍ)))) := by
  have hT : Filter.Tendsto ((↑) : ℝ → ℂ) (𝓝[≠] 0) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((continuous_ofReal.tendsto' 0 0 ofReal_zero).mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun _ hs ↦ ofReal_ne_zero.mpr hs)
  refine congrFun (AnalyticOnNhd.eq_of_frequently_eq
    (fun t _ ↦ (differentiable_tsum_wedge_shift L μ y τ.im_pos).analyticAt t)
    (fun t _ ↦ (((differentiable_tsum_wedge_dual (dual L) μ y
      (ModularGroup.S • τ).im_pos).const_mul _).const_mul _).analyticAt t)
        (hT.frequently (.of_forall fun s ↦ ?_))) t
  have hτ : (τ : ℂ) ≠ 0 := τ.ne_zero
  have hb : 0 < (-(π * I * (τ : ℂ))).re := by simpa using mul_pos Real.pi_pos τ.im_pos
  have hσ : ((ModularGroup.S • τ : ℍ) : ℂ) = -(τ : ℂ)⁻¹ := by
    rw [UpperHalfPlane.modular_S_smul]
    simp
  have hf (z : E) : harmonicGaussian c (fun i ↦ A i y) hb z =
      (wedgeQuadForm c A z y : ℂ) * cexp (π * I * τ * (‖z‖ ^ 2 : ℝ)) := by
    rw [coe_harmonicGaussian _ hb (hH y), wedgeQuadForm, neg_neg]
    push_cast
    rfl
  have h₁ : (π : ℂ) / -(π * I * τ) = I / τ := by
    rw [div_neg, mul_assoc, div_mul_cancel_left₀ (ofReal_ne_zero.mpr pi_ne_zero), mul_inv, inv_I,
      neg_mul, neg_neg, div_eq_mul_inv]
  have hF (m : E) : 𝓕 (harmonicGaussian c (fun i ↦ A i y) hb : E → ℂ) m = -(I / τ) ^ (k + 2) *
      wedgeQuadForm c A m y * cexp (π * I * (‖m‖ ^ 2 : ℝ) * (ModularGroup.S • τ : ℍ)) := by
    rw [coe_harmonicGaussian _ hb (hH y),
      fourier_sum_mul_inner_sq_mul_cexp_neg_mul_norm_sq _ hb hk (hH y), hσ, wedgeQuadForm, h₁]
    congr 2
    push_cast
    field_simp
    linear_combination (‖m‖ ^ 2 : ℂ) * I_sq
  have e (z : E) : ‖μ + z + s • y‖ ^ 2 = ‖μ + z‖ ^ 2 + 2 * s * ⟪μ + z, y⟫ + s ^ 2 * ‖y‖ ^ 2 := by
    rw [norm_add_sq_real, norm_smul, real_inner_smul_right, Real.norm_eq_abs, mul_pow, sq_abs]
    ring1
  refine (tsum_congr fun _ ↦ ?_).trans ((SchwartzMap.tsum_eq_tsum_dual_fourier
    (harmonicGaussian c (fun i ↦ A i y) hb) L (μ + s • y)).trans (congrArg _ ?_))
  · rw [add_right_comm μ (s • y), hf, wedgeQuadForm_add_smul hA, e]
    push_cast
    rfl
  · rw [← tsum_mul_left]
    refine tsum_congr fun m ↦ ?_
    have h : cexp (2 * π * I * ⟪μ + s • y, (m : E)⟫) =
        cexp (2 * π * I * ⟪μ, (m : E)⟫) * cexp (2 * π * I * s * ⟪y, (m : E)⟫) := by
      rw [← Complex.exp_add, inner_add_left, real_inner_smul_left]
      congr 1
      push_cast
      ring1
    rw [hF, h]
    ring1

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [DiscreteTopology L]
  [IsZLattice ℝ L] in
/-- **The law of the theta series of degree 2 of a pair of cosets with a pluriharmonic coefficient
under the partial inversion** `J₁`: for a lattice `L` of rank `2k`, skew `Aᵢ` with
`∑ᵢ cᵢ ‖Aᵢ y‖² = 0` for every `y`, and `H(x, y) = ∑ᵢ cᵢ ⟪x, Aᵢ y⟫²`,
`Θ_{L,L;H}(μ, ν)(Ω) = -(covol L)⁻¹ (i/τ)^{k+2} Θ_{L^∨,L;H'}(0, ν)(J₁Ω)` with
`H'(m, y) = e^{2πi⟪μ, m⟫} H(m, y)` and `J₁Ω = (-1/τ, z/τ; z/τ, ω - z²/τ)`, by Poisson summation over
the first column. -/
lemma cosetPairTheta_eq_partialInversion (hk : finrank ℝ E = 2 * k) (hA : ∀ i y, ⟪y, A i y⟫ = 0)
    (hH : ∀ y, ∑ i, c i * ‖A i y‖ ^ 2 = 0) :
    cosetPairTheta L L (fun x y ↦ wedgeQuadForm c A x y) μ ν Ω = (covolume L : ℂ)⁻¹ *
        -(I / Ω.val 0 0) ^ (k + 2) * cosetPairTheta (dual L) L
          (fun m y ↦ cexp (2 * π * I * ⟪μ, m⟫) * wedgeQuadForm c A m y) 0 ν
            (map (Int.castRingHom ℝ) partialInversion • Ω) := by
  have hτ : Ω.val 0 0 ≠ 0 := val_zero_zero_ne_zero Ω
  have hσ :
      ((ModularGroup.S • (⟨Ω.val 0 0, im_zero_zero_pos Ω⟩ : ℍ) : ℍ) : ℂ) = -(Ω.val 0 0)⁻¹ := by
    rw [UpperHalfPlane.modular_S_smul]
    simp
  have hD (m y : E) : ‖cexp (2 * π * I * ⟪μ, m⟫) * (wedgeQuadForm c A m y : ℂ)‖ ≤
      (∑ i, |c i| * ‖A i‖ ^ 2) * (‖m‖ ^ 2 * ‖y‖ ^ 2) := by
    rw [norm_mul, norm_exp_two_pi_mul_I_mul_ofReal, one_mul]
    exact norm_wedgeQuadForm_le m y
  rw [cosetPairTheta_eq_tsum_tsum L L _ μ ν Ω norm_wedgeQuadForm_le,
    cosetPairTheta_eq_tsum_tsum (dual L) L _ 0 ν _ hD, val_partialInversion_smul, ← tsum_mul_left]
  refine tsum_congr fun v ↦ ?_
  have h : ∑' x : L, (wedgeQuadForm c A (μ + x) (ν + v) : ℂ) * cexp (π * I * Ω.val 0 0 *
      ((‖μ + x‖ ^ 2 : ℝ) + 2 * (Ω.val 0 1 / Ω.val 0 0) * ⟪μ + x, ν + v⟫ +
        (Ω.val 0 1 / Ω.val 0 0) ^ 2 * (‖ν + v‖ ^ 2 : ℝ))) = (covolume L : ℂ)⁻¹ *
          (-(I / Ω.val 0 0) ^ (k + 2) * ∑' m : dual L, cexp (2 * π * I * ⟪μ, m⟫) *
            wedgeQuadForm c A m (ν + v) * (cexp (2 * π * I * (Ω.val 0 1 / Ω.val 0 0) *
              ⟪ν + v, (m : E)⟫) * cexp (π * I * (‖(m : E)‖ ^ 2 : ℝ) * -(Ω.val 0 0)⁻¹))) := by
    rw [← hσ]
    exact tsum_wedge_shift_eq L μ (ν + v) (Ω.val 0 1 / Ω.val 0 0) hk hA hH
      ⟨Ω.val 0 0, im_zero_zero_pos Ω⟩
  have hX (x : L) : (wedgeQuadForm c A (μ + x) (ν + v) : ℂ) * cexp (π * I *
      (Ω.val 0 0 * (‖μ + x‖ ^ 2 : ℝ) + 2 * Ω.val 0 1 * ⟪μ + x, ν + v⟫ +
        Ω.val 1 1 * (‖ν + v‖ ^ 2 : ℝ))) =
          cexp (π * I * (Ω.val 1 1 - Ω.val 0 1 ^ 2 / Ω.val 0 0) * (‖ν + v‖ ^ 2 : ℝ)) *
            ((wedgeQuadForm c A (μ + x) (ν + v) : ℂ) * cexp (π * I * Ω.val 0 0 *
              ((‖μ + x‖ ^ 2 : ℝ) + 2 * (Ω.val 0 1 / Ω.val 0 0) * ⟪μ + x, ν + v⟫ +
                (Ω.val 0 1 / Ω.val 0 0) ^ 2 * (‖ν + v‖ ^ 2 : ℝ)))) := by
    rw [mul_left_comm, ← Complex.exp_add]
    congr 2
    field_simp
    ring1
  have hG (m : dual L) : cexp (2 * π * I * ⟪μ, (m : E)⟫) * wedgeQuadForm c A m (ν + v) *
      cexp (π * I * (-(Ω.val 0 0)⁻¹ * (‖(m : E)‖ ^ 2 : ℝ) +
        2 * (Ω.val 0 1 / Ω.val 0 0) * ⟪(m : E), ν + v⟫ +
          (Ω.val 1 1 - Ω.val 0 1 ^ 2 / Ω.val 0 0) * (‖ν + v‖ ^ 2 : ℝ))) =
            cexp (π * I * (Ω.val 1 1 - Ω.val 0 1 ^ 2 / Ω.val 0 0) * (‖ν + v‖ ^ 2 : ℝ)) *
              (cexp (2 * π * I * ⟪μ, (m : E)⟫) * wedgeQuadForm c A m (ν + v) *
                (cexp (2 * π * I * (Ω.val 0 1 / Ω.val 0 0) * ⟪ν + v, (m : E)⟫) *
                  cexp (π * I * (‖(m : E)‖ ^ 2 : ℝ) * -(Ω.val 0 0)⁻¹))) := by
    rw [mul_left_comm (cexp _), ← Complex.exp_add, ← Complex.exp_add,
      real_inner_comm (ν + v : E)]
    congr 2
    ring1
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, zero_add]
  rw [tsum_congr hX, tsum_mul_left, h, tsum_congr hG, tsum_mul_left]
  ring1

end SiegelUpperHalfSpace
