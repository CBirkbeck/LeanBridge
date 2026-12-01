import LeanBridge.ForMathlib.Analysis.Fourier.LatticeFourierSeries
import LeanBridge.ForMathlib.Analysis.SpecialFunctions.BesselKUniqueIntegrable
import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Bianchi.MaassPicardSpectral
import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Maass.FourierCoefficientODE

/-!
# The Fourier coefficients of a Maass form on the Picard group

Let `f` be a smooth function on hyperbolic 3-space `ℋ₃ = {(x, y) ∈ ℂ × ℝ | y > 0}` which is
periodic under the translations `x ↦ x + 1` and `x ↦ x + i`, such as a Maass form on the Picard
group `PSL(2, ℤ[i])` (`HyperbolicThreeSpace.IsPicardMaassForm`, LMFDB `mf.maass.picard`). At every
height `y > 0` it is the sum of its Fourier series on the torus `ℂ / ℤ[i]`,
`f(x, y) = ∑_{n ∈ ℤ[i]} a_n(y) e^{2πi Re(nx)}`, the characters `x ↦ e^{2πi Re(nx)}` being those
of `ℂ / ℤ[i]` (`ℤ[i]` is self-dual for `(n, x) ↦ Re(nx)`), with the coefficients
`a_n(y) = ∫_{[0,1)²} e^{-2πi Re(nx)} f(x, y) dx` (`picardFourierCoeff`).

If moreover `(Δ + λ) f = 0` for the hyperbolic Laplacian `Δ = y² (∂₁² + ∂₂² + ∂_y²) - y ∂_y`
(LMFDB `mf.maass.picard.laplacian`), then, differentiating under the integral sign in `y` and
integrating by parts twice in each of `x₁` and `x₂`, the coefficient `a_n` solves
`y² a_n'' - y a_n' + (λ - 4π²|n|²y²) a_n = 0`. For `λ = 1 + r²`, `r` the spectral parameter of
LMFDB `mf.maass.picard.eigenvalue`, the function `a_n(y) / y`, as a function of `2π|n|y`, solves
the modified Bessel equation of order `ir`, so for `n ≠ 0` a solution `a_n` integrable against a
power of `y` at `∞` is a multiple of `y K_{ir}(2π|n|y)`: the shape of the terms of the Fourier
expansion of LMFDB `mf.maass.picard.fourierexpansion`.

## Main definitions

* `HyperbolicThreeSpace.picardFourierCoeff` (LMFDB `mf.maass.picard.fourierexpansion`): the Fourier
  coefficients `a_n(y)` on `ℂ / ℤ[i]`.

## Main results

* `Complex.eq_div_mul_mul_besselK_of_ode_of_integrableOn`: the solutions of
  `y² v'' - y v' + (1 + r² - κ²y²) v = 0` integrable against a power at `∞` are the multiples of
  `y K_{ir}(κy)`.
* `HyperbolicThreeSpace.hasSum_picardFourierCoeff_mul_exp`: Fourier inversion on `ℂ / ℤ[i]`.
* `HyperbolicThreeSpace.integral_exp_mul_secondDeriv`: integration by parts along a period.
* `HyperbolicThreeSpace.picardFourierCoeff_ode`: the differential equation of `a_n`.
* `HyperbolicThreeSpace.picardFourierCoeff_eq_div_mul_mul_besselK`: for `n ≠ 0`, `a_n(y)` is a
  multiple of `y K_{ir}(2π|n|y)` when it is integrable against a power at `∞`.
-/

open Complex MeasureTheory Real Set

open scoped ContDiff

variable {f g : ℂ × ℝ → ℂ} {v v' v'' : ℝ → ℂ} {k : ℂ → ℂ} {r x w : ℂ} {n : GaussianInt}
  {κ a y y₀ : ℝ} {N : ℕ} (s t : ℝ) (u : ℂ × ℝ)

namespace Complex

/-- **The solutions of the Picard Maass equation integrable against a power are the multiples of
`y K_{ir}(κy)`**: for `κ > 0` and `r ∈ ℂ`, a solution `v` of `y² v'' - y v' + (1 + r² - κ²y²) v = 0`
on `(0, ∞)` (the equation of the `n`-th Fourier coefficient of a Maass form on `PSL(2, ℤ[i])` with
spectral parameter `r`, for `κ = 2π|n|`) such that `|v(y)| / y^N` is integrable on `(a, ∞)` is
`v(y₀) / (y₀ K_{ir}(κy₀)) · y K_{ir}(κy)` for every `y₀ > 0` with `K_{ir}(κy₀) ≠ 0`. The function
`t ↦ v(t/κ) / (t/κ)` solves the modified Bessel equation of order `ir` and inherits the
integrability (`eq_div_mul_besselK_of_ode_of_integrableOn`). -/
lemma eq_div_mul_mul_besselK_of_ode_of_integrableOn (hκ : 0 < κ)
    (hv : ∀ y, 0 < y → HasDerivAt v (v' y) y) (hv' : ∀ y, 0 < y → HasDerivAt v' (v'' y) y)
    (hode : ∀ y : ℝ, 0 < y →
      (y : ℂ) ^ 2 * v'' y - y * v' y + (1 + r ^ 2 - ((κ * y : ℝ) : ℂ) ^ 2) * v y = 0)
    (hint : IntegrableOn (fun y ↦ ‖v y‖ / y ^ N) (Ioi a)) (hy₀ : 0 < y₀)
    (hK : besselK (I * r) (κ * y₀) ≠ 0) (hy : 0 < y) :
    v y = v y₀ / (y₀ * besselK (I * r) (κ * y₀)) * (y * besselK (I * r) (κ * y)) := by
  let u : ℝ → ℂ := fun t ↦ ((κ * t⁻¹ : ℝ) : ℂ) * v (t / κ)
  let u' : ℝ → ℂ := fun t ↦ ((-κ * t⁻¹ ^ 2 : ℝ) : ℂ) * v (t / κ) + ((t⁻¹ : ℝ) : ℂ) * v' (t / κ)
  let u'' : ℝ → ℂ := fun t ↦ ((2 * κ * t⁻¹ ^ 3 : ℝ) : ℂ) * v (t / κ) -
    ((2 * t⁻¹ ^ 2 : ℝ) : ℂ) * v' (t / κ) + ((κ⁻¹ * t⁻¹ : ℝ) : ℂ) * v'' (t / κ)
  have hs (t : ℝ) : HasDerivAt (fun t : ℝ ↦ t / κ) κ⁻¹ t := by
    simpa using (hasDerivAt_id t).div_const κ
  have hκ' : (κ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hκ.ne'
  have hu (t : ℝ) (ht : 0 < t) : HasDerivAt u (u' t) t := by
    have ht' : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.ne'
    refine (((hasDerivAt_inv ht.ne').const_mul κ).ofReal_comp.mul
      ((hv (t / κ) (div_pos ht hκ)).scomp t (hs t))).congr_deriv ?_
    simp only [u', Function.comp_apply, real_smul]
    push_cast
    field_simp
  have hu' (t : ℝ) (ht : 0 < t) : HasDerivAt u' (u'' t) t := by
    have ht' : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.ne'
    have hinv : HasDerivAt (fun t : ℝ ↦ t⁻¹) (-(t ^ 2)⁻¹) t := hasDerivAt_inv ht.ne'
    refine ((((hinv.pow 2).const_mul (-κ)).ofReal_comp.mul
      ((hv (t / κ) (div_pos ht hκ)).scomp t (hs t))).add (hinv.ofReal_comp.mul
        ((hv' (t / κ) (div_pos ht hκ)).scomp t (hs t)))).congr_deriv ?_
    simp only [u'', Function.comp_apply, real_smul, Pi.pow_apply]
    push_cast
    field_simp
    ring1
  have hode' (t : ℝ) (ht : 0 < t) :
      (t : ℂ) ^ 2 * u'' t + t * u' t - ((t : ℂ) ^ 2 + (I * r) ^ 2) * u t = 0 := by
    have ht' : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.ne'
    have h : ((t / κ : ℝ) : ℂ) ^ 2 * v'' (t / κ) - ((t / κ : ℝ) : ℂ) * v' (t / κ) +
        (1 + r ^ 2 - ((κ * (t / κ) : ℝ) : ℂ) ^ 2) * v (t / κ) = 0 :=
      hode (t / κ) (div_pos ht hκ)
    simp only [u, u', u'', mul_pow, I_sq]
    push_cast at h ⊢
    field_simp at h ⊢
    linear_combination h
  have hb : 0 < κ * max a 1 := mul_pos hκ (lt_max_of_lt_right one_pos)
  have hint' :
      IntegrableOn (fun t ↦ (κ ^ N)⁻¹ * (‖v (κ⁻¹ * t)‖ / (κ⁻¹ * t) ^ N)) (Ioi (κ * max a 1)) := by
    refine ((integrableOn_Ioi_comp_mul_left_iff (fun y ↦ ‖v y‖ / y ^ N) _
      (inv_pos.mpr hκ)).mpr ?_).const_mul _
    rw [← mul_assoc, inv_mul_cancel₀ hκ.ne', one_mul]
    exact hint.mono_set (Ioi_subset_Ioi (le_max_left a 1))
  have hU : IntegrableOn (fun t ↦ ‖u t‖ / t ^ N) (Ioi (κ * max a 1)) := by
    refine hint'.mono' (ContinuousOn.aestronglyMeasurable (fun t ht ↦ ?_) measurableSet_Ioi)
      ((ae_restrict_iff' measurableSet_Ioi).mpr (.of_forall fun t ht ↦ ?_))
    · have ht0 : 0 < t := hb.trans ht
      exact ((hu t ht0).continuousAt.norm.div (continuous_pow N).continuousAt
        (pow_ne_zero N ht0.ne')).continuousWithinAt
    · have ht0 : 0 < t := hb.trans ht
      have hκt : κ ≤ t :=
        (le_mul_of_one_le_right hκ.le (le_max_right a 1)).trans (mem_Ioi.mp ht).le
      have hρ : κ * t⁻¹ ≤ 1 := by
        rw [← div_eq_mul_inv, div_le_one ht0]
        exact hκt
      have e : (κ ^ N)⁻¹ * (‖v (κ⁻¹ * t)‖ / (κ⁻¹ * t) ^ N) = ‖v (t / κ)‖ / t ^ N := by
        rw [← div_eq_inv_mul t κ, div_pow]
        field_simp
      rw [Real.norm_of_nonneg (div_nonneg (norm_nonneg _) (pow_nonneg ht0.le N)), e]
      refine div_le_div_of_nonneg_right ?_ (pow_nonneg ht0.le N)
      simp only [u]
      rw [norm_mul, norm_real, Real.norm_of_nonneg (by positivity)]
      exact mul_le_of_le_one_left (norm_nonneg _) hρ
  have key : u (κ * y) = u (κ * y₀) / besselK (I * r) (κ * y₀) * besselK (I * r) (κ * y) :=
    eq_div_mul_besselK_of_ode_of_integrableOn hu hu' hode' hU (mul_pos hκ hy₀) hK (mul_pos hκ hy)
  have hy' : (y : ℂ) ≠ 0 := ofReal_ne_zero.mpr hy.ne'
  have hy₀' : (y₀ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hy₀.ne'
  simp only [u] at key
  push_cast at key ⊢
  field_simp at key ⊢
  linear_combination key

end Complex

namespace HyperbolicThreeSpace

variable (n x) in
lemma re_gaussianInt_mul : ((n : ℂ) * x).re = n.re * x.re - n.im * x.im := by
  simp only [GaussianInt.toComplex_def, add_mul, add_re, mul_re, mul_im, intCast_re, intCast_im,
    I_re, I_im]
  ring1

lemma toComplex_ne_zero (hn : n ≠ 0) : (n : ℂ) ≠ 0 :=
  GaussianInt.toComplex_eq_zero.not.mpr hn

lemma two_pi_mul_norm_pos (hn : n ≠ 0) : 0 < 2 * π * ‖(n : ℂ)‖ :=
  mul_pos two_pi_pos (norm_pos_iff.mpr (toComplex_ne_zero hn))

lemma isOpen_setOf_snd_pos : IsOpen {p : ℂ × ℝ | 0 < p.2} :=
  isOpen_lt continuous_const continuous_snd

lemma re_ofReal_add_ofReal_mul_I : ((s : ℂ) + t * I).re = s := by
  simp

lemma im_ofReal_add_ofReal_mul_I : ((s : ℂ) + t * I).im = t := by
  simp

lemma norm_cexp_neg_two_pi_I_mul : ‖cexp (-(2 * π * I * t))‖ = 1 := by
  rw [norm_exp]
  simp

lemma continuous_comp_prodMk (hg : ContinuousOn g {p | 0 < p.2}) (hy : 0 < y) :
    Continuous fun x : ℂ ↦ g (x, y) :=
  hg.comp_continuous (continuous_id.prodMk continuous_const) fun _ ↦ hy

lemma reProdIm_Ico_subset_Icc : Ico (0 : ℝ) 1 ×ℂ Ico 0 1 ⊆ Icc 0 1 ×ℂ Icc 0 1 :=
  fun _ hx ↦ ⟨Ico_subset_Icc_self hx.1, Ico_subset_Icc_self hx.2⟩

lemma measurableSet_reProdIm_Ico : MeasurableSet (Ico (0 : ℝ) 1 ×ℂ Ico 0 1) :=
  (measurableSet_Ico.preimage measurable_re).inter (measurableSet_Ico.preimage measurable_im)

lemma isBounded_reProdIm_Ico : Bornology.IsBounded (Ico (0 : ℝ) 1 ×ℂ Ico 0 1) :=
  (isCompact_Icc.reProdIm isCompact_Icc).isBounded.subset reProdIm_Ico_subset_Icc

lemma integrableOn_reProdIm_Ico (hk : Continuous k) : IntegrableOn k (Ico 0 1 ×ℂ Ico 0 1) :=
  (hk.continuousOn.integrableOn_compact (isCompact_Icc.reProdIm isCompact_Icc)).mono_set
    reProdIm_Ico_subset_Icc

private lemma setIntegral_Ico_zero_one_eq (h : ℝ → ℂ) :
    ∫ s in Ico (0 : ℝ) 1, h s = ∫ s in (0 : ℝ)..1, h s := by
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ico_eq_integral_Ioo,
    integral_Ioc_eq_integral_Ioo]

lemma setIntegral_reProdIm_Ico_eq (hk : Continuous k) :
    ∫ x in Ico 0 1 ×ℂ Ico 0 1, k x = ∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, k (s + t * I) := by
  have h : ∫ x in Ico 0 1 ×ℂ Ico 0 1, k (measurableEquivRealProd.symm (measurableEquivRealProd x)) =
      ∫ p in Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1, k (measurableEquivRealProd.symm p) :=
    volume_preserving_equiv_real_prod.setIntegral_preimage_emb
      measurableEquivRealProd.measurableEmbedding (fun p ↦ k (measurableEquivRealProd.symm p))
        (Ico 0 1 ×ˢ Ico 0 1)
  simp only [MeasurableEquiv.symm_apply_apply] at h
  rw [h, Measure.volume_eq_prod, setIntegral_prod, setIntegral_Ico_zero_one_eq]
  · refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [setIntegral_Ico_zero_one_eq]
    simp only [measurableEquivRealProd_symm_apply, mk_eq_add_mul_I]
  · exact ((hk.comp equivRealProdCLM.symm.continuous).continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)).mono_set
        (prod_mono Ico_subset_Icc_self Ico_subset_Icc_self)

lemma setIntegral_reProdIm_Ico_eq' (hk : Continuous k) :
    ∫ x in Ico 0 1 ×ℂ Ico 0 1, k x = ∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1, k (s + t * I) := by
  rw [setIntegral_reProdIm_Ico_eq hk, intervalIntegral_intervalIntegral_swap]
  rw [uIoc_of_le zero_le_one]
  have hc : Continuous fun q : ℝ × ℝ ↦ k (q.1 + q.2 * I) :=
    hk.comp ((continuous_ofReal.comp continuous_fst).add
      ((continuous_ofReal.comp continuous_snd).mul continuous_const))
  exact (hc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)

variable (f n y) in
/-- The `n`-th **Fourier coefficient** `a_n(y) = ∫_{[0,1)²} e^{-2πi Re(nx)} f(x, y) dx` (LMFDB
`mf.maass.picard.fourierexpansion`) at height `y` of a function `f` on `ℂ × ℝ`, for `n ∈ ℤ[i]`: for
`f` periodic under `x ↦ x + 1` and `x ↦ x + i`, such as a Maass form on `PSL(2, ℤ[i])`, it is the
coefficient of `e^{2πi Re(nx)}` in the Fourier series of `x ↦ f(x, y)` on the torus `ℂ / ℤ[i]`
(`hasSum_picardFourierCoeff_mul_exp`), whose fundamental domain `[0,1)²` has area `1`. -/
noncomputable def picardFourierCoeff : ℂ :=
  ∫ x in Ico 0 1 ×ℂ Ico 0 1, cexp (-(2 * π * I * ((n : ℂ) * x).re)) * f (x, y)

lemma continuous_cexp_mul_comp_prodMk (hg : ContinuousOn g {p | 0 < p.2}) (hy : 0 < y) :
    Continuous fun x : ℂ ↦ cexp (-(2 * π * I * ((n : ℂ) * x).re)) * g (x, y) :=
  (by fun_prop : Continuous fun x : ℂ ↦ cexp (-(2 * π * I * ((n : ℂ) * x).re))).mul
    (continuous_comp_prodMk hg hy)

lemma picardFourierCoeff_eq_iterated (hg : ContinuousOn g {p | 0 < p.2}) (hy : 0 < y) :
    picardFourierCoeff g n y = ∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1,
      cexp (-(2 * π * I * ((n : ℂ) * (s + t * I)).re)) * g (s + t * I, y) :=
  setIntegral_reProdIm_Ico_eq (continuous_cexp_mul_comp_prodMk hg hy)

lemma contDiff_ofReal_add_ofReal_mul_I_prodMk :
    ContDiff ℝ ∞ fun q : ℝ × ℝ ↦ ((q.1 : ℂ) + q.2 * I, y) :=
  ((ofRealCLM.contDiff.comp contDiff_fst).add
    ((ofRealCLM.contDiff.comp contDiff_snd).mul contDiff_const)).prodMk contDiff_const

variable (x) in
/-- **Fourier inversion on `ℂ / ℤ[i]`**: a smooth function `f` on `ℋ₃` with `f(x + 1, y) = f(x, y)`
and `f(x + i, y) = f(x, y)` is, at every height `y > 0`, the sum of its Fourier series
`f(x, y) = ∑_{n ∈ ℤ[i]} a_n(y) e^{2πi Re(nx)}` (`picardFourierCoeff`), which converges absolutely.
The frequencies `n = m - k i` of the characters `e^{2πi Re(nx)} = e^{2πi (m x₁ + k x₂)}` run over
`ℤ[i]` as `(m, k)` runs over `ℤ²` (`hasSum_fourierSeries_prod_of_contDiff`). -/
lemma hasSum_picardFourierCoeff_mul_exp (hf : ContDiffOn ℝ ∞ f {p | 0 < p.2})
    (h₁ : ∀ p : ℂ × ℝ, 0 < p.2 → f (p.1 + 1, p.2) = f p)
    (hI : ∀ p : ℂ × ℝ, 0 < p.2 → f (p.1 + I, p.2) = f p) (hy : 0 < y) :
    HasSum (fun n : GaussianInt ↦ picardFourierCoeff f n y * cexp (2 * π * I * ((n : ℂ) * x).re))
      (f (x, y)) := by
  let G : ℝ × ℝ → ℂ := fun q ↦ f (q.1 + q.2 * I, y)
  have hG : ContDiff ℝ ∞ G :=
    hf.comp_contDiff contDiff_ofReal_add_ofReal_mul_I_prodMk fun _ ↦ hy
  have hG₁ (q : ℝ × ℝ) : G (q + (1, 0)) = G q := by
    have e : (((q + (1, 0)).1 : ℝ) : ℂ) + ((q + (1, 0)).2 : ℝ) * I = q.1 + q.2 * I + 1 := by
      simp only [Prod.fst_add, Prod.snd_add]
      push_cast
      ring1
    simp only [G, e]
    exact h₁ (q.1 + q.2 * I, y) hy
  have hG₂ (q : ℝ × ℝ) : G (q + (0, 1)) = G q := by
    have e : (((q + (0, 1)).1 : ℝ) : ℂ) + ((q + (0, 1)).2 : ℝ) * I = q.1 + q.2 * I + I := by
      simp only [Prod.fst_add, Prod.snd_add]
      push_cast
      ring1
    simp only [G, e]
    exact hI (q.1 + q.2 * I, y) hy
  let e : ℤ × ℤ ≃ GaussianInt :=
    { toFun := fun q ↦ ⟨q.1, -q.2⟩
      invFun := fun n ↦ (n.re, -n.im)
      left_inv := fun q ↦ Prod.ext rfl (neg_neg q.2)
      right_inv := fun n ↦ Zsqrtd.ext rfl (neg_neg n.im) }
  have hre (q : ℤ × ℤ) (z : ℂ) : (((e q : GaussianInt) : ℂ) * z).re = q.1 * z.re + q.2 * z.im := by
    rw [re_gaussianInt_mul]
    have h₀ : (e q).re = q.1 := rfl
    have h₁ : (e q).im = -q.2 := rfl
    rw [h₀, h₁]
    push_cast
    ring1
  have hx : G (x.re, x.im) = f (x, y) :=
    congrArg (f ⟨·, y⟩) (re_add_im x)
  have h : HasSum (fun q : ℤ × ℤ ↦ (∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1,
      cexp (-(2 * π * I * (q.1 * s + q.2 * t))) * G (s, t)) *
        cexp (2 * π * I * (q.1 * x.re + q.2 * x.im))) (f (x, y)) :=
    hx ▸ hasSum_fourierSeries_prod_of_contDiff x.re x.im hG hG₁ hG₂
  refine e.hasSum_iff.mp (h.congr_fun fun q ↦ ?_)
  rw [Function.comp_apply, picardFourierCoeff_eq_iterated hf.continuousOn hy]
  simp only [hre, re_ofReal_add_ofReal_mul_I, im_ofReal_add_ofReal_mul_I]
  push_cast
  rfl

lemma hasDerivAt_picardFourierCoeff (hg : ContDiffOn ℝ 1 g {p | 0 < p.2}) (hy : 0 < y) :
    HasDerivAt (picardFourierCoeff g n) (picardFourierCoeff (fun p ↦ fderiv ℝ g p (0, 1)) n y)
      y := by
  have hD : ContinuousOn (fun p : ℂ × ℝ ↦ fderiv ℝ g p (0, 1)) {p | 0 < p.2} :=
    (hg.continuousOn_fderiv_of_isOpen isOpen_setOf_snd_pos le_rfl).clm_apply continuousOn_const
  have hsub : Metric.closedBall y (y / 2) ⊆ Ioi 0 := fun s hs ↦ by
    have h : |s - y| ≤ y / 2 := Metric.mem_closedBall.mp hs
    have h' : -(y / 2) ≤ s - y := (abs_le.mp h).1
    simp only [mem_Ioi]
    linarith
  rcases ((isCompact_Icc.reProdIm isCompact_Icc).prod
    (isCompact_closedBall y (y / 2))).exists_bound_of_continuousOn
      (hD.mono fun p hp ↦ hsub hp.2) with ⟨B, hB⟩
  have hdiff (x : ℂ) (s : ℝ) (hs : 0 < s) :
      HasDerivAt (fun s : ℝ ↦ g (x, s)) (fderiv ℝ g (x, s) (0, 1)) s := by
    have hd : HasDerivAt (fun r : ℝ ↦ (x, r)) ((0 : ℂ), (1 : ℝ)) s :=
      (hasDerivAt_const s x).prodMk (hasDerivAt_id' s)
    exact ((hg.differentiableOn one_ne_zero (x, s) hs).differentiableAt
      (isOpen_setOf_snd_pos.mem_nhds hs)).hasFDerivAt.comp_hasDerivAt s hd
  have hc (s : ℝ) (hs : 0 < s) :
      Continuous fun x : ℂ ↦ cexp (-(2 * π * I * ((n : ℂ) * x).re)) * g (x, s) :=
    continuous_cexp_mul_comp_prodMk hg.continuousOn hs
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds y (half_pos hy))
    (Filter.mem_of_superset (Ioi_mem_nhds hy) fun s hs ↦ (hc s hs).aestronglyMeasurable)
    (integrableOn_reProdIm_Ico (hc y hy))
    (continuous_cexp_mul_comp_prodMk hD hy).aestronglyMeasurable
    (ae_restrict_of_ae_restrict_of_subset reProdIm_Ico_subset_Icc <|
      ae_restrict_of_forall_mem ((isCompact_Icc.reProdIm isCompact_Icc).isClosed.measurableSet)
        fun x hx s hs ↦ by
          rw [norm_mul, norm_cexp_neg_two_pi_I_mul, one_mul]
          exact hB (x, s) ⟨hx, Metric.ball_subset_closedBall hs⟩)
    (integrableOn_const isBounded_reProdIm_Ico.measure_lt_top.ne)
    (.of_forall fun x s hs ↦
      (hdiff x s (hsub (Metric.ball_subset_closedBall hs))).const_mul _)).2

lemma contDiffOn_fderiv_apply (hf : ContDiffOn ℝ ∞ f {p | 0 < p.2}) :
    ContDiffOn ℝ ∞ (fun q ↦ fderiv ℝ f q u) {p | 0 < p.2} :=
  (hf.fderiv_of_isOpen isOpen_setOf_snd_pos le_rfl).clm_apply contDiffOn_const

variable (x w) in
lemma hasDerivAt_comp_line (hf : ContDiffOn ℝ ∞ f {p | 0 < p.2}) (hy : 0 < y) :
    HasDerivAt (fun t : ℝ ↦ f (x + t * w, y)) (fderiv ℝ f (x + t * w, y) (w, 0)) t := by
  have hd : HasDerivAt (fun t : ℝ ↦ (x + t * w, y)) (w, (0 : ℝ)) t := by
    simpa using (((hasDerivAt_id t).ofReal_comp.mul_const w).const_add x).prodMk
      (hasDerivAt_const t y)
  exact ((hf.differentiableOn (by simp) _ hy).differentiableAt
    (isOpen_setOf_snd_pos.mem_nhds hy)).hasFDerivAt.comp_hasDerivAt t hd

lemma fderiv_add_apply_eq (hf : ∀ p : ℂ × ℝ, 0 < p.2 → f (p.1 + x, p.2) = f p) {p : ℂ × ℝ}
    (hp : 0 < p.2) : fderiv ℝ f (p.1 + x, p.2) u = fderiv ℝ f p u := by
  have e (q : ℂ × ℝ) : q + (x, (0 : ℝ)) = (q.1 + x, q.2) :=
    Prod.ext rfl (add_zero q.2)
  have h : (fun q ↦ f (q + (x, (0 : ℝ)))) =ᶠ[nhds p] f :=
    Filter.eventually_of_mem (isOpen_setOf_snd_pos.mem_nhds hp) fun q hq ↦
      (congrArg f (e q)).trans (hf q hq)
  rw [← e, ← fderiv_comp_add_right, h.fderiv_eq]

variable (x) in
/-- **Integration by parts along a period**: if `f` is smooth on `ℋ₃` and periodic under
`x ↦ x + w`, the integral of the second derivative of `f` along `w` against `e^{-2πimt}` on the
segment `x + [0, 1] w` is `-(2πm)²` times that of `f`. -/
lemma integral_exp_mul_secondDeriv (hf : ContDiffOn ℝ ∞ f {p | 0 < p.2})
    (hw : ∀ p : ℂ × ℝ, 0 < p.2 → f (p.1 + w, p.2) = f p) (m : ℤ) (hy : 0 < y) :
    ∫ t in (0 : ℝ)..1, cexp (-(2 * π * I * m) * t) * secondDeriv f (x + t * w, y) (w, 0) =
      -(2 * π * m) ^ 2 * ∫ t in (0 : ℝ)..1, cexp (-(2 * π * I * m) * t) * f (x + t * w, y) := by
  have hf' : ContDiffOn ℝ ∞ (fun q ↦ fderiv ℝ f q (w, 0)) {p | 0 < p.2} :=
    contDiffOn_fderiv_apply (w, 0) hf
  have hf'' : ContinuousOn (fun q ↦ secondDeriv f q (w, 0)) {p | 0 < p.2} :=
    (contDiffOn_fderiv_apply (w, 0) hf').continuousOn
  have hl : Continuous fun t : ℝ ↦ (x + t * w, y) :=
    (continuous_const.add (continuous_ofReal.mul continuous_const)).prodMk continuous_const
  refine UpperHalfPlane.integral_exp_mul_deriv_deriv m (g := fun t : ℝ ↦ f (x + t * w, y))
    (g' := fun t : ℝ ↦ fderiv ℝ f (x + t * w, y) (w, 0))
    (g'' := fun t : ℝ ↦ secondDeriv f (x + t * w, y) (w, 0)) (hasDerivAt_comp_line x w · hf hy)
    (hasDerivAt_comp_line x w · hf' hy) (hf''.comp_continuous hl fun _ ↦ hy) ?_ ?_
  · simpa using hw (x, y) hy
  · simpa using fderiv_add_apply_eq (w, 0) hw (p := (x, y)) hy

lemma picardFourierCoeff_secondDeriv_I (hf : ContDiffOn ℝ ∞ f {p | 0 < p.2})
    (hI : ∀ p : ℂ × ℝ, 0 < p.2 → f (p.1 + I, p.2) = f p) (hy : 0 < y) :
    picardFourierCoeff (fun p ↦ secondDeriv f p (I, 0)) n y =
      -(2 * π * n.im) ^ 2 * picardFourierCoeff f n y := by
  have hf'' : ContinuousOn (fun q ↦ secondDeriv f q (I, 0)) {p | 0 < p.2} :=
    (contDiffOn_fderiv_apply (I, 0) (contDiffOn_fderiv_apply (I, 0) hf)).continuousOn
  rw [picardFourierCoeff_eq_iterated hf'' hy, picardFourierCoeff_eq_iterated hf.continuousOn hy,
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  have he (t : ℝ) (z : ℂ) : cexp (-(2 * π * I * ((n : ℂ) * (s + t * I)).re)) * z =
      cexp (-(2 * π * I * n.re) * s) * (cexp (-(2 * π * I * ((-n.im : ℤ) : ℂ)) * t) * z) := by
    rw [← mul_assoc, ← Complex.exp_add, re_gaussianInt_mul, re_ofReal_add_ofReal_mul_I,
      im_ofReal_add_ofReal_mul_I]
    congr 2
    push_cast
    ring1
  simp only [he]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_exp_mul_secondDeriv (s : ℂ) hf hI (-n.im) hy]
  push_cast
  ring1

lemma picardFourierCoeff_secondDeriv_one (hf : ContDiffOn ℝ ∞ f {p | 0 < p.2})
    (h₁ : ∀ p : ℂ × ℝ, 0 < p.2 → f (p.1 + 1, p.2) = f p) (hy : 0 < y) :
    picardFourierCoeff (fun p ↦ secondDeriv f p (1, 0)) n y =
      -(2 * π * n.re) ^ 2 * picardFourierCoeff f n y := by
  have hf'' : ContinuousOn (fun q ↦ secondDeriv f q (1, 0)) {p | 0 < p.2} :=
    (contDiffOn_fderiv_apply (1, 0) (contDiffOn_fderiv_apply (1, 0) hf)).continuousOn
  rw [picardFourierCoeff, picardFourierCoeff,
    setIntegral_reProdIm_Ico_eq' (continuous_cexp_mul_comp_prodMk hf'' hy),
    setIntegral_reProdIm_Ico_eq' (continuous_cexp_mul_comp_prodMk hf.continuousOn hy),
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  have he (s : ℝ) (z : ℂ) : cexp (-(2 * π * I * ((n : ℂ) * (s + t * I)).re)) * z =
      cexp (-(2 * π * I * ((-n.im : ℤ) : ℂ)) * t) * (cexp (-(2 * π * I * n.re) * s) * z) := by
    rw [← mul_assoc, ← Complex.exp_add, re_gaussianInt_mul, re_ofReal_add_ofReal_mul_I,
      im_ofReal_add_ofReal_mul_I]
    congr 2
    push_cast
    ring1
  have hx (s : ℝ) : (s : ℂ) + t * I = t * I + s * 1 := by
    ring1
  simp only [he]
  simp only [hx]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_exp_mul_secondDeriv (t * I) hf h₁ n.re hy]
  push_cast
  ring1

lemma picardFourierCoeff_add (hg : ContinuousOn g {p | 0 < p.2}) (hf : ContinuousOn f {p | 0 < p.2})
    (hy : 0 < y) : picardFourierCoeff (fun p ↦ g p + f p) n y = picardFourierCoeff g n y +
      picardFourierCoeff f n y := by
  simp only [picardFourierCoeff, mul_add]
  exact integral_add (integrableOn_reProdIm_Ico (continuous_cexp_mul_comp_prodMk hg hy))
    (integrableOn_reProdIm_Ico (continuous_cexp_mul_comp_prodMk hf hy))

lemma picardFourierCoeff_sub (hg : ContinuousOn g {p | 0 < p.2}) (hf : ContinuousOn f {p | 0 < p.2})
    (hy : 0 < y) : picardFourierCoeff (fun p ↦ g p - f p) n y = picardFourierCoeff g n y -
      picardFourierCoeff f n y := by
  simp only [picardFourierCoeff, mul_sub]
  exact integral_sub (integrableOn_reProdIm_Ico (continuous_cexp_mul_comp_prodMk hg hy))
    (integrableOn_reProdIm_Ico (continuous_cexp_mul_comp_prodMk hf hy))

lemma picardFourierCoeff_const_mul (c : ℂ) :
    picardFourierCoeff (fun p ↦ c * g p) n y = c * picardFourierCoeff g n y := by
  simp only [picardFourierCoeff, mul_left_comm _ c]
  exact integral_const_mul c _

/-- **The differential equation of the Fourier coefficients**: for `f` smooth on `ℋ₃`, periodic
under `x ↦ x + 1` and `x ↦ x + i`, with `(Δ + λ) f = 0`, the `n`-th Fourier coefficient `a_n`
(`picardFourierCoeff`) satisfies `y² a_n''(y) - y a_n'(y) + (λ - 4π²|n|²y²) a_n(y) = 0`, where
`a_n'` and `a_n''` are the coefficients of `∂_y f` and `∂_y² f`, its derivatives
(`hasDerivAt_picardFourierCoeff`). -/
lemma picardFourierCoeff_ode (hf : ContDiffOn ℝ ∞ f {p | 0 < p.2})
    (h₁ : ∀ p : ℂ × ℝ, 0 < p.2 → f (p.1 + 1, p.2) = f p)
    (hI : ∀ p : ℂ × ℝ, 0 < p.2 → f (p.1 + I, p.2) = f p) {eigenvalue : ℂ}
    (hΔ : ∀ p : ℂ × ℝ, 0 < p.2 → laplacian f p + eigenvalue * f p = 0) (hy : 0 < y) :
    (y : ℂ) ^ 2 * picardFourierCoeff (fun p ↦ secondDeriv f p (0, 1)) n y -
      y * picardFourierCoeff (fun p ↦ fderiv ℝ f p (0, 1)) n y +
        (eigenvalue - ((2 * π * ‖(n : ℂ)‖ * y : ℝ) : ℂ) ^ 2) * picardFourierCoeff f n y = 0 := by
  have hd (u : ℂ × ℝ) : ContinuousOn (fun q ↦ fderiv ℝ f q u) {p | 0 < p.2} :=
    (contDiffOn_fderiv_apply u hf).continuousOn
  have hd₂ (u : ℂ × ℝ) : ContinuousOn (fun q ↦ secondDeriv f q u) {p | 0 < p.2} :=
    (contDiffOn_fderiv_apply u (contDiffOn_fderiv_apply u hf)).continuousOn
  have hc₁ : ContinuousOn (fun p ↦ secondDeriv f p (1, 0) + secondDeriv f p (I, 0)) {p | 0 < p.2} :=
    (hd₂ _).add (hd₂ _)
  have hc₂ : ContinuousOn (fun p ↦ secondDeriv f p (1, 0) + secondDeriv f p (I, 0) +
      secondDeriv f p (0, 1)) {p | 0 < p.2} :=
    hc₁.add (hd₂ _)
  have hc₃ : ContinuousOn (fun p ↦ (y : ℂ) ^ 2 * (secondDeriv f p (1, 0) +
      secondDeriv f p (I, 0) + secondDeriv f p (0, 1))) {p | 0 < p.2} :=
    continuousOn_const.mul hc₂
  have hc₄ : ContinuousOn (fun p ↦ (y : ℂ) * fderiv ℝ f p (0, 1)) {p | 0 < p.2} :=
    continuousOn_const.mul (hd _)
  have hc₅ : ContinuousOn (fun p ↦ (y : ℂ) ^ 2 * (secondDeriv f p (1, 0) +
      secondDeriv f p (I, 0) + secondDeriv f p (0, 1)) - y * fderiv ℝ f p (0, 1)) {p | 0 < p.2} :=
    hc₃.sub hc₄
  have hc₆ : ContinuousOn (fun p ↦ eigenvalue * f p) {p | 0 < p.2} :=
    continuousOn_const.mul hf.continuousOn
  have h0 : picardFourierCoeff (fun p ↦ ((y : ℂ) ^ 2 * (secondDeriv f p (1, 0) +
      secondDeriv f p (I, 0) + secondDeriv f p (0, 1)) - y * fderiv ℝ f p (0, 1)) +
        eigenvalue * f p) n y = 0 := by
    rw [picardFourierCoeff, setIntegral_congr_fun measurableSet_reProdIm_Ico fun x _ ↦ ?_]
    · exact integral_zero _ _
    · have h : laplacian f (x, y) + eigenvalue * f (x, y) = 0 := hΔ (x, y) hy
      simp only [laplacian] at h
      push_cast at h
      simp only [h, mul_zero]
  rw [picardFourierCoeff_add hc₅ hc₆ hy, picardFourierCoeff_sub hc₃ hc₄ hy,
    picardFourierCoeff_const_mul, picardFourierCoeff_const_mul, picardFourierCoeff_const_mul,
    picardFourierCoeff_add hc₁ (hd₂ _) hy, picardFourierCoeff_add (hd₂ _) (hd₂ _) hy,
    picardFourierCoeff_secondDeriv_one hf h₁ hy, picardFourierCoeff_secondDeriv_I hf hI hy] at h0
  have hn : ‖(n : ℂ)‖ ^ 2 = (n.re : ℝ) ^ 2 + (n.im : ℝ) ^ 2 := by
    rw [← normSq_eq_norm_sq, normSq_apply, GaussianInt.intCast_re, GaussianInt.intCast_im]
    ring1
  have hn' : (((2 * π * ‖(n : ℂ)‖ * y : ℝ) : ℂ)) ^ 2 =
      4 * π ^ 2 * (((n.re : ℝ) ^ 2 + (n.im : ℝ) ^ 2 : ℝ) : ℂ) * y ^ 2 := by
    rw [← hn]
    push_cast
    ring1
  rw [hn']
  push_cast at h0 ⊢
  linear_combination h0

/-- **The Fourier coefficients of a Picard Maass form integrable against a power are multiples of
`y K_{ir}(2π|n|y)`**: for `f` smooth on `ℋ₃`, periodic under `x ↦ x + 1` and `x ↦ x + i`, with
`(Δ + 1 + r²) f = 0`, and `n ≠ 0`, if `|a_n(y)| / y^N` is integrable on `(a, ∞)` for the `n`-th
Fourier coefficient `a_n` (`picardFourierCoeff`), then
`a_n(y) = a_n(y₀) / (y₀ K_{ir}(2π|n|y₀)) · y K_{ir}(2π|n|y)` for every `y₀ > 0` with
`K_{ir}(2π|n|y₀) ≠ 0`. -/
lemma picardFourierCoeff_eq_div_mul_mul_besselK (hf : ContDiffOn ℝ ∞ f {p | 0 < p.2})
    (h₁ : ∀ p : ℂ × ℝ, 0 < p.2 → f (p.1 + 1, p.2) = f p)
    (hI : ∀ p : ℂ × ℝ, 0 < p.2 → f (p.1 + I, p.2) = f p)
    (hΔ : ∀ p : ℂ × ℝ, 0 < p.2 → laplacian f p + picardTrueEigenvalue r * f p = 0) (hn : n ≠ 0)
    (hint : IntegrableOn (fun s ↦ ‖picardFourierCoeff f n s‖ / s ^ N) (Ioi a)) (hy₀ : 0 < y₀)
    (hK : besselK (I * r) (2 * π * ‖(n : ℂ)‖ * y₀) ≠ 0) (hy : 0 < y) :
    picardFourierCoeff f n y = picardFourierCoeff f n y₀ /
      (y₀ * besselK (I * r) (2 * π * ‖(n : ℂ)‖ * y₀)) *
        (y * besselK (I * r) (2 * π * ‖(n : ℂ)‖ * y)) := by
  have hf' : ContDiffOn ℝ ∞ (fun q ↦ fderiv ℝ f q (0, 1)) {p | 0 < p.2} :=
    contDiffOn_fderiv_apply (0, 1) hf
  refine Complex.eq_div_mul_mul_besselK_of_ode_of_integrableOn (two_pi_mul_norm_pos hn)
    (v' := fun s ↦ picardFourierCoeff (fun p ↦ fderiv ℝ f p (0, 1)) n s)
    (v'' := fun s ↦ picardFourierCoeff (fun p ↦ secondDeriv f p (0, 1)) n s)
    (fun s hs ↦ hasDerivAt_picardFourierCoeff (hf.of_le (by simp)) hs)
    (fun s hs ↦ hasDerivAt_picardFourierCoeff (hf'.of_le (by simp)) hs) (fun s hs ↦ ?_) hint hy₀
    hK hy
  have h : (s : ℂ) ^ 2 * picardFourierCoeff (fun p ↦ secondDeriv f p (0, 1)) n s -
      s * picardFourierCoeff (fun p ↦ fderiv ℝ f p (0, 1)) n s + (r ^ 2 + 1 -
        ((2 * π * ‖(n : ℂ)‖ * s : ℝ) : ℂ) ^ 2) * picardFourierCoeff f n s = 0 :=
    picardFourierCoeff_ode hf h₁ hI hΔ hs
  linear_combination h

end HyperbolicThreeSpace
