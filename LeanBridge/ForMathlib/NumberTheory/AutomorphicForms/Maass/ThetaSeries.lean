import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Maass.CoefficientSecondMoment
import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Maass.NewformAtkinLehner
import TauCeti.NumberTheory.ModularForms.Fricke.Operator

/-!
# The theta series of an even or odd Maass cusp form

Let `c(n)`, `n ≥ 1`, be the coefficients of the cosine or sine expansion of a Maass cusp form `F` of
weight `0` on `Γ₀(N)` with eigenvalue `1/4 + R²` (LMFDB `mf.maass.mwf.coefficients`), and let
`δ = 0` for a cosine and `δ = 1` for a sine expansion. The series
`θ(x) = ∑_{n ≥ 1} c(n) (n/√N)^δ K_{iR}(2πnx/√N)` on `(0, ∞)` (`UpperHalfPlane.maassTheta`) plays the
part of the theta function in Hecke's proof of the functional equation of the L-function
`∑ c(n) n^{-s}`, which is, up to Gamma factors, the Mellin transform of `θ`. For an even form,
`F(ix/√N) = √(x/√N) θ(x)`. An odd form vanishes on the imaginary axis, and its derivative in the
direction of the real axis is `∂F/∂x (ix/√N) = 2π √N √(x/√N) θ(x)`.

Let `F` be an eigenfunction of the Fricke involution, `F(-1/(Nz)) = w F(z)`. At `z = ix/√N` this is
`θ(1/x) = w x θ(x)` for an even form. For an odd form the derivative of `-1/(Nz)` at `z = ix/√N` is
`-1/x²`, and `θ(1/x) = -w x³ θ(x)`. In both cases `θ(1/x) = (-1)^δ w x^(1+2δ) θ(x)`.

What the theory of the L-function needs from `F` is collected in an auxiliary predicate on the
coefficients, `UpperHalfPlane.IsMaassFrickeCoefficients`, so that even and odd forms can be treated
together: `R²` is real and `|Im R| < 1/2`, `w² = 1`, the mean square of the coefficients is bounded,
and `θ` has this transformation law. These are theorems for a form as above, not assumptions on it.

## Main definitions

* `UpperHalfPlane.maassTheta`: the series `θ(x) = ∑ c(n) (n/√N)^δ K_{iR}(2πnx/√N)`.
* `UpperHalfPlane.IsMaassFrickeCoefficients`: the properties of the coefficients of an even or odd
  Maass cusp form that is an eigenfunction of the Fricke involution.

## Main results

* `UpperHalfPlane.continuousOn_maassTheta`, `UpperHalfPlane.isBigO_maassTheta`: `θ` is continuous on
  `(0, ∞)` and decays faster than any power of `x`.
* `UpperHalfPlane.HasMaassCosineExpansion.apply_mul_I`,
  `UpperHalfPlane.HasMaassSineExpansion.hasDerivAt_add_mul_I`: the values of an even form, and the
  derivatives of an odd form, on the imaginary axis.
* `UpperHalfPlane.HasMaassCosineExpansion.maassTheta_inv`,
  `UpperHalfPlane.HasMaassSineExpansion.maassTheta_inv`: the transformation law of `θ`.
* `UpperHalfPlane.HasMaassCosineExpansion.isMaassFrickeCoefficients`,
  `UpperHalfPlane.HasMaassSineExpansion.isMaassFrickeCoefficients`: the coefficients of an even or
  odd Maass cusp form that is an eigenfunction of the Fricke involution.

## References

* H. Maass, *Über eine neue Art von nichtanalytischen automorphen Funktionen und die Bestimmung
  Dirichletscher Reihen durch Funktionalgleichungen*, Math. Ann. 121 (1949), 141–183.
* D. Bump, *Automorphic Forms and Representations*, Cambridge University Press (1997), §1.9.
-/

open Filter MeasureTheory Real Set TauCeti

open scoped ComplexConjugate ContDiff

namespace UpperHalfPlane

variable {N : ℕ} {χ : DirichletCharacter ℂ N} {F : ℍ → ℂ} {f : ℂ → ℂ} {R : ℂ} {δ : ℕ} {w : ℂ}
  {c : ℕ+ → ℂ} {C x x₀ : ℝ}

variable (N R δ c x) in
/-- The **theta series** `θ(x) = ∑_{n ≥ 1} c(n) (n/√N)^δ K_{iR}(2πnx/√N)` of a sequence `c(n)`, for
`N ≥ 1`, `R ∈ ℂ` and `δ ∈ ℕ`. For the coefficients of a Maass cusp form on `Γ₀(N)` with eigenvalue
`1/4 + R²`, it is the restriction to the imaginary axis of the form, if this is even (`δ = 0`), or
of its derivative in the direction of the real axis, if it is odd (`δ = 1`), up to elementary
factors. -/
noncomputable def maassTheta : ℂ :=
  ∑' n : ℕ+, c n * ((n / √N : ℝ) : ℂ) ^ δ * (Complex.I * R).besselK (2 * π * (n / √N * x))

variable (N R δ w c) in
/-- The sequence `c(n)`, `n ≥ 1`, has the **properties of the coefficients of a Maass cusp form** on
`Γ₀(N)` with eigenvalue `1/4 + R²` that is even (`δ = 0`) or odd (`δ = 1`) and an eigenfunction of
the Fricke involution, `F(-1/(Nz)) = w F(z)`, on which the analytic theory of its L-function
`∑ c(n) n^{-s}` rests: `R²` is real, `|Im R| < 1/2`, `w² = 1`, `∑_{1 ≤ k ≤ n} |c(k)|² = O(n)`, and
the theta series has the transformation law `θ(1/x) = (-1)^δ w x^(1+2δ) θ(x)`. This is an auxiliary
predicate, which treats even and odd forms together. It makes no further assumption on a form: the
coefficients of the cosine or sine expansion of such a form have all these properties
(`HasMaassCosineExpansion.isMaassFrickeCoefficients`,
`HasMaassSineExpansion.isMaassFrickeCoefficients`). -/
structure IsMaassFrickeCoefficients : Prop where
  conj_sq : conj (R ^ 2) = R ^ 2
  abs_im_lt : |R.im| < 1 / 2
  sq_eq_one : w ^ 2 = 1
  exists_sum_sq_norm_le : ∃ C, ∀ n : ℕ, ∑ k ∈ Finset.Icc 1 n, ‖c k.toPNat'‖ ^ 2 ≤ C * n
  maassTheta_inv {y : ℝ} (hy : 0 < y) :
    maassTheta N R δ c y⁻¹ = (-1) ^ δ * w * y ^ (1 + 2 * δ) * maassTheta N R δ c y

lemma exists_norm_le_mul_of_sum_sq_norm_le
    (hc : ∃ C, ∀ n : ℕ, ∑ k ∈ Finset.Icc 1 n, ‖c k.toPNat'‖ ^ 2 ≤ C * n) :
    ∃ C, ∀ n : ℕ+, ‖c n‖ ≤ C * n := by
  rcases hc with ⟨C, hC⟩
  refine ⟨√C, fun n ↦ ?_⟩
  have hn : (1 : ℝ) ≤ n :=
    Nat.one_le_cast.mpr n.pos
  have h : ‖c n‖ ^ 2 ≤ C * n := by
    refine (hC n).trans' ?_
    simpa using Finset.single_le_sum (fun k _ ↦ sq_nonneg ‖c (Nat.toPNat' k)‖)
      (Finset.mem_Icc.mpr ⟨n.pos, le_rfl⟩)
  have hC₀ : 0 ≤ C :=
    (sq_nonneg ‖c (Nat.toPNat' 1)‖).trans (by simpa using hC 1)
  refine (le_sqrt_of_sq_le h).trans ?_
  rw [sqrt_mul hC₀]
  exact mul_le_mul_of_nonneg_left (sqrt_le_self_iff.mpr (.inr hn)) (sqrt_nonneg C)

private lemma sqrt_div_sqrt_eq (hx : 0 < x) : √(x / √N) = x * √(x⁻¹ / √N) := by
  have e : x / √N = x ^ 2 * (x⁻¹ / √N) := by
    field_simp
  rw [e, sqrt_mul (sq_nonneg x), sqrt_sq hx.le]

variable [NeZero N]

private lemma sqrt_natCast_pos : 0 < √(N : ℝ) :=
  sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos N))

variable (N R δ) in
private lemma exists_summable_forall_norm_le (hc : ∀ n : ℕ+, ‖c n‖ ≤ C * n) (hx₀ : 0 < x₀) :
    ∃ u : ℕ+ → ℝ, Summable u ∧ ∀ (n : ℕ+) (y : ℝ), x₀ ≤ y →
      ‖c n * ((n / √N : ℝ) : ℂ) ^ δ * (Complex.I * R).besselK (2 * π * (n / √N * y))‖ ≤
        u n * rexp (-(2 * π / √N) * (y - x₀)) := by
  have hN : 0 < √(N : ℝ) :=
    sqrt_natCast_pos
  have hC : 0 ≤ C := by
    simpa using (norm_nonneg _).trans (hc 1)
  let κ : ℝ := 2 * π / √N
  have hκ : 0 < κ := by
    positivity
  have hb : 0 < κ * x₀ :=
    mul_pos hκ hx₀
  let D : ℝ := 2⁻¹ * ∫ t in Ioi 0, ‖(Complex.I * R).besselKIntegrand (κ * x₀) t‖
  have hD : 0 ≤ D :=
    mul_nonneg (by norm_num) (setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ norm_nonneg _)
  refine ⟨fun n ↦ C * D * rexp (κ * x₀) / √N ^ δ * ((n : ℕ) ^ (δ + 1) * rexp (-(κ * x₀) * (n : ℕ))),
    ((Real.summable_pow_mul_exp_neg_nat_mul (δ + 1) hb).comp_injective
      PNat.coe_injective).mul_left _, fun n y hy ↦ ?_⟩
  have hn : (1 : ℝ) ≤ n :=
    Nat.one_le_cast.mpr n.pos
  have e : 2 * π * (n / √N * y) = κ * (n * y) := by
    simp only [κ]
    ring1
  have hle : κ * x₀ ≤ κ * (n * y) :=
    mul_le_mul_of_nonneg_left (hy.trans (le_mul_of_one_le_left (hx₀.le.trans hy) hn)) hκ.le
  have hK : ‖(Complex.I * R).besselK (κ * (n * y))‖ ≤
      rexp (κ * x₀) * rexp (-(κ * x₀) * n) * rexp (-κ * (y - x₀)) * D := by
    refine (Complex.norm_besselK_le_of_le _ hb hle).trans (mul_le_mul_of_nonneg_right ?_ hD)
    rw [← Real.exp_add, ← Real.exp_add, exp_le_exp]
    linarith [mul_nonneg hκ.le (mul_nonneg (sub_nonneg.mpr hn) (sub_nonneg.mpr hy))]
  rw [e, norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul (mul_le_mul_of_nonneg_right (hc n) (by positivity)) hK (norm_nonneg _)
    (by positivity)).trans_eq ?_
  simp only [κ]
  ring1

lemma hasSum_maassTheta (hc : ∀ n : ℕ+, ‖c n‖ ≤ C * n) (hx : 0 < x) : HasSum (fun n : ℕ+ ↦
    c n * ((n / √N : ℝ) : ℂ) ^ δ * (Complex.I * R).besselK (2 * π * (n / √N * x)))
      (maassTheta N R δ c x) := by
  rcases exists_summable_forall_norm_le N R δ hc hx with ⟨u, hu, hle⟩
  exact (Summable.of_norm_bounded hu fun n ↦ by simpa using hle n x le_rfl).hasSum

/-- **The theta series is continuous** on `(0, ∞)`: it converges uniformly on every half-line
`[x₀, ∞)` with `x₀ > 0`. -/
lemma continuousOn_maassTheta (hc : ∀ n : ℕ+, ‖c n‖ ≤ C * n) :
    ContinuousOn (maassTheta N R δ c) (Ioi 0) := by
  intro y (hy : 0 < y)
  rcases exists_summable_forall_norm_le N R δ hc (half_pos hy) with ⟨u, hu, hle⟩
  have hu₀ (n : ℕ+) : 0 ≤ u n := by
    simpa using (norm_nonneg _).trans (hle n (y / 2) le_rfl)
  have h : ContinuousOn (maassTheta N R δ c) (Ici (y / 2)) := by
    refine continuousOn_tsum (fun n ↦ continuousOn_const.mul ?_) hu fun n t ht ↦
      (hle n t ht).trans (mul_le_of_le_one_right (hu₀ n) (exp_le_one_iff.mpr ?_))
    · refine (Complex.contDiffOn_besselK _).continuousOn.comp (by fun_prop) fun t ht ↦ ?_
      exact mul_pos two_pi_pos <|
        mul_pos (div_pos (Nat.cast_pos.mpr n.pos) sqrt_natCast_pos) ((half_pos hy).trans_le ht)
    · exact mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (div_pos two_pi_pos sqrt_natCast_pos).le) (sub_nonneg.mpr ht)
  exact (h.continuousAt (Ici_mem_nhds (half_lt_self hy))).continuousWithinAt

/-- **The theta series decays** faster than any power of `x` as `x → ∞`, as `e^{-2πx/√N}`. -/
lemma isBigO_maassTheta (hc : ∀ n : ℕ+, ‖c n‖ ≤ C * n) (r : ℝ) :
    maassTheta N R δ c =O[atTop] (· ^ r) := by
  rcases exists_summable_forall_norm_le N R δ hc one_pos with ⟨u, hu, hle⟩
  have h : maassTheta N R δ c =O[atTop] fun y ↦ rexp (-(2 * π / √N) * y) := by
    refine .of_bound ((∑' n, u n) * rexp (2 * π / √N)) ?_
    filter_upwards [eventually_ge_atTop 1] with y hy
    refine ((hasSum_maassTheta hc (one_pos.trans_le hy)).norm_le_of_bounded
      (hu.hasSum.mul_right _) fun n ↦ hle n y hy).trans_eq ?_
    rw [Real.norm_of_nonneg (exp_pos _).le, mul_assoc, ← Real.exp_add]
    congr 2
    ring1
  exact h.trans (isLittleO_exp_neg_mul_rpow_atTop (div_pos two_pi_pos sqrt_natCast_pos) r).isBigO

/-- **An even Maass form on the imaginary axis**: a function `f` with the cosine expansion
`∑ c(n) √y K_{iR}(2πny) cos(2πnx)` satisfies `f(ix/√N) = √(x/√N) θ(x)`. -/
lemma HasMaassCosineExpansion.apply_mul_I (h : HasMaassCosineExpansion f R c) (hx : 0 < x) :
    f ((x / √N : ℝ) * Complex.I) = √(x / √N) * maassTheta N R 0 c x := by
  have hz : 0 < (((x / √N : ℝ) : ℂ) * Complex.I).im := by
    simpa using div_pos hx sqrt_natCast_pos
  have hre : (mk _ hz).re = 0 := by
    simp
  have him : (mk _ hz).im = x / √N := by
    simp
  have hsum : HasSum (fun n : ℕ+ ↦ c n * √(x / √N) * (Complex.I * R).besselK
      (2 * π * n * (x / √N)) * cos (2 * π * n * 0)) (f ((x / √N : ℝ) * Complex.I)) := by
    simpa only [hre, him] using h (mk _ hz)
  rw [maassTheta, ← tsum_mul_left, ← hsum.tsum_eq]
  refine tsum_congr fun n ↦ ?_
  have e : 2 * π * n * (x / √N) = 2 * π * (n / √N * x) := by
    ring1
  rw [e, mul_zero, cos_zero, Complex.ofReal_one]
  ring1

/-- **The derivative of an odd Maass form on the imaginary axis**: a function `f` with the sine
expansion `∑ c(n) √y K_{iR}(2πny) sin(2πnx)` satisfies `∂f/∂x (ix/√N) = 2π √N √(x/√N) θ(x)`. -/
lemma HasMaassSineExpansion.hasDerivAt_add_mul_I (h : HasMaassSineExpansion f R c)
    (hc : ∀ n : ℕ+, ‖c n‖ ≤ C * n) (hx : 0 < x) : HasDerivAt (fun t : ℝ ↦
      f (t + (x / √N : ℝ) * Complex.I)) (2 * π * √N * √(x / √N) * maassTheta N R 1 c x) 0 := by
  have hN : 0 < √(N : ℝ) :=
    sqrt_natCast_pos
  let K (n : ℕ+) : ℂ := c n * √(x / √N) * (Complex.I * R).besselK (2 * π * n * (x / √N))
  have hsum (t : ℝ) :
      HasSum (fun n : ℕ+ ↦ K n * sin (2 * π * n * t)) (f (t + (x / √N : ℝ) * Complex.I)) := by
    have hz : 0 < ((t : ℂ) + ((x / √N : ℝ) : ℂ) * Complex.I).im := by
      simpa using div_pos hx hN
    have hre : (mk _ hz).re = t := by
      simp
    have him : (mk _ hz).im = x / √N := by
      simp
    simpa only [hre, him] using h (mk _ hz)
  have hterm (n : ℕ+) : K n * ((2 * π * n : ℝ) : ℂ) = 2 * π * √N * √(x / √N) *
      (c n * ((n / √N : ℝ) : ℂ) ^ 1 * (Complex.I * R).besselK (2 * π * (n / √N * x))) := by
    have e : 2 * π * n * (x / √N) = 2 * π * (n / √N * x) := by
      ring1
    have hN' : (√N : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr hN.ne'
    simp only [K, e]
    push_cast
    field_simp
  have hderiv (n : ℕ+) (t : ℝ) : HasDerivAt (fun t : ℝ ↦ K n * (sin (2 * π * n * t) : ℂ))
      (K n * ((cos (2 * π * n * t) * (2 * π * n) : ℝ) : ℂ)) t := by
    have hs :
        HasDerivAt (fun t : ℝ ↦ sin (2 * π * n * t)) (cos (2 * π * n * t) * (2 * π * n)) t := by
      simpa using ((hasDerivAt_id t).const_mul (2 * π * n)).sin
    exact hs.ofReal_comp.const_mul _
  have hu : Summable fun n : ℕ+ ↦ ‖K n * ((2 * π * n : ℝ) : ℂ)‖ := by
    simp only [hterm]
    exact ((hasSum_maassTheta hc hx).summable.mul_left _).norm
  have key : HasDerivAt (fun t : ℝ ↦ ∑' n : ℕ+, K n * (sin (2 * π * n * t) : ℂ))
      (∑' n : ℕ+, K n * ((cos (2 * π * n * 0) * (2 * π * n) : ℝ) : ℂ)) 0 := by
    refine hasDerivAt_tsum hu hderiv (fun n t ↦ ?_) (hsum 0).summable 0
    rw [norm_mul, norm_mul _ ((2 * π * n : ℝ) : ℂ), Complex.ofReal_mul, norm_mul (cos _ : ℂ)]
    refine mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) ?_) (norm_nonneg _)
    rw [Complex.norm_real]
    exact abs_cos_le_one _
  simpa only [(hsum _).tsum_eq, mul_zero, cos_zero, one_mul, hterm, tsum_mul_left, maassTheta]
    using key

private lemma coe_frickeGL_smul (z : ℍ) : ((frickeGL ℝ N • z : ℍ) : ℂ) = -(N * z : ℂ)⁻¹ := by
  rw [coe_smul_of_det_pos val_det_frickeGL_pos]
  simp [num, denom, neg_div]

private lemma comp_ofComplex_neg_inv (hw : ∀ z, F (frickeGL ℝ N • z) = w * F z) {z : ℂ}
    (hz : 0 < z.im) : (F ∘ ofComplex) (-(N * z)⁻¹) = w * (F ∘ ofComplex) z := by
  have h : -(N * z)⁻¹ = ((frickeGL ℝ N • ofComplex z : ℍ) : ℂ) := by
    rw [coe_frickeGL_smul, coe_ofComplex_of_im_pos hz]
  rw [Function.comp_apply, Function.comp_apply, h, ofComplex_apply, hw]

private lemma sq_eq_one_of_forall_frickeGL_smul (hF₀ : F ≠ 0)
    (hw : ∀ z, F (frickeGL ℝ N • z) = w * F z) : w ^ 2 = 1 := by
  rcases Function.ne_iff.mp hF₀ with ⟨z, hz⟩
  refine mul_right_cancel₀ hz ?_
  rw [one_mul, sq, mul_assoc, ← hw, ← hw, frickeGL_smul_frickeGL_smul]

private lemma neg_inv_mul_div_sqrt_mul_I (hx : 0 < x) :
    -((N : ℂ) * ((x / √N : ℝ) * Complex.I))⁻¹ = (x⁻¹ / √N : ℝ) * Complex.I := by
  have hN : (√N : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr sqrt_natCast_pos.ne'
  have hx' : (x : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hx.ne'
  have hN' : (N : ℂ) = √N * √N := by
    exact_mod_cast (mul_self_sqrt N.cast_nonneg).symm
  rw [hN', mul_inv, mul_inv, mul_inv, Complex.inv_I]
  push_cast
  field_simp

/-- **The transformation law of the theta series of an even Maass form**: if `F` has the cosine
expansion with coefficients `c(n)` and `F(-1/(Nz)) = w F(z)`, then `θ(1/x) = w x θ(x)`. -/
lemma HasMaassCosineExpansion.maassTheta_inv (h : HasMaassCosineExpansion (F ∘ ofComplex) R c)
    (hw : ∀ z, F (frickeGL ℝ N • z) = w * F z) (hx : 0 < x) :
    maassTheta N R 0 c x⁻¹ = w * x * maassTheta N R 0 c x := by
  have hs : (√(x⁻¹ / √N) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (sqrt_pos.mpr (div_pos (inv_pos.mpr hx) sqrt_natCast_pos)).ne'
  have key : (F ∘ ofComplex) (-((N : ℂ) * ((x / √N : ℝ) * Complex.I))⁻¹) =
      w * (F ∘ ofComplex) ((x / √N : ℝ) * Complex.I) :=
    comp_ofComplex_neg_inv hw (by simpa using div_pos hx sqrt_natCast_pos)
  rw [neg_inv_mul_div_sqrt_mul_I hx, h.apply_mul_I (inv_pos.mpr hx), h.apply_mul_I hx,
    sqrt_div_sqrt_eq hx, Complex.ofReal_mul] at key
  refine mul_left_cancel₀ hs ?_
  linear_combination key

/-- **The transformation law of the theta series of an odd Maass form**: if `F` is smooth, has the
sine expansion with coefficients `c(n)`, and `F(-1/(Nz)) = w F(z)`, then `θ(1/x) = -w x³ θ(x)`. -/
lemma HasMaassSineExpansion.maassTheta_inv (h : HasMaassSineExpansion (F ∘ ofComplex) R c)
    (hF : ContDiffOn ℝ ∞ (F ∘ ofComplex) {z | 0 < z.im}) (hc : ∀ n : ℕ+, ‖c n‖ ≤ C * n)
    (hw : ∀ z, F (frickeGL ℝ N • z) = w * F z) (hx : 0 < x) :
    maassTheta N R 1 c x⁻¹ = -w * x ^ 3 * maassTheta N R 1 c x := by
  have hN : 0 < √(N : ℝ) :=
    sqrt_natCast_pos
  have hs : 2 * π * √N * (√(x⁻¹ / √N) : ℂ) ≠ 0 := by
    have hs₀ : 0 < 2 * π * √N * √(x⁻¹ / √N) := by
      positivity
    exact_mod_cast hs₀.ne'
  have hderiv (y : ℝ) (hy : 0 < y) : fderiv ℝ (F ∘ ofComplex) ((y / √N : ℝ) * Complex.I) 1 =
      2 * π * √N * √(y / √N) * maassTheta N R 1 c y := by
    simpa using (hasDerivAt_comp_add_mul_I 0 hF (div_pos hy hN)).unique
      (h.hasDerivAt_add_mul_I hc hy)
  have hpos (t : ℝ) : 0 < ((t : ℂ) + (x / √N : ℝ) * Complex.I).im := by
    simpa using div_pos hx hN
  have hne : (N : ℂ) * ((0 : ℝ) + (x / √N : ℝ) * Complex.I) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne N)) fun h₀ ↦ (hpos 0).ne' (congrArg Complex.im h₀)
  have hd : HasDerivAt (fun t : ℝ ↦ -((N : ℂ) * (t + (x / √N : ℝ) * Complex.I))⁻¹)
      ((-(x ^ 2)⁻¹ : ℝ) • (1 : ℂ)) 0 := by
    have h₁ : HasDerivAt (fun t : ℝ ↦ (N : ℂ) * (t + (x / √N : ℝ) * Complex.I)) N 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp.add_const _).const_mul (N : ℂ)
    refine (h₁.inv hne).neg.congr_deriv ?_
    have e : ((N : ℂ) * ((x / √N : ℝ) * Complex.I))⁻¹ = -((x⁻¹ / √N : ℝ) * Complex.I) := by
      rw [← neg_inv_mul_div_sqrt_mul_I hx, neg_neg]
    have hN₂ : (√N : ℂ) ^ 2 = N := by
      exact_mod_cast sq_sqrt N.cast_nonneg
    have hN₀ : (N : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (NeZero.ne N)
    rw [Complex.ofReal_zero, zero_add, neg_div, neg_neg, div_eq_mul_inv, ← inv_pow, e, neg_sq,
      mul_pow, Complex.I_sq, Complex.real_smul]
    push_cast
    rw [div_pow, hN₂]
    field_simp
  have hFd : HasDerivAt (fun t : ℝ ↦ w * (F ∘ ofComplex) (t + (x / √N : ℝ) * Complex.I))
      (fderiv ℝ (F ∘ ofComplex) ((x⁻¹ / √N : ℝ) * Complex.I) ((-(x ^ 2)⁻¹ : ℝ) • (1 : ℂ))) 0 := by
    have hz : 0 < (((x⁻¹ / √N : ℝ) : ℂ) * Complex.I).im := by
      simpa using div_pos (inv_pos.mpr hx) hN
    have h₂ : HasDerivAt
        (fun t : ℝ ↦ (F ∘ ofComplex) (-((N : ℂ) * (t + (x / √N : ℝ) * Complex.I))⁻¹))
        (fderiv ℝ (F ∘ ofComplex) ((x⁻¹ / √N : ℝ) * Complex.I) ((-(x ^ 2)⁻¹ : ℝ) • (1 : ℂ))) 0 :=
      ((hF.differentiableOn (by simp)).differentiableAt
        (isOpen_upperHalfPlaneSet.mem_nhds hz)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hd
          (by rw [Complex.ofReal_zero, zero_add, neg_inv_mul_div_sqrt_mul_I hx])
    simpa only [comp_ofComplex_neg_inv hw (hpos _)] using h₂
  have key : fderiv ℝ (F ∘ ofComplex) ((x⁻¹ / √N : ℝ) * Complex.I) ((-(x ^ 2)⁻¹ : ℝ) • (1 : ℂ)) =
      w * (2 * π * √N * √(x / √N) * maassTheta N R 1 c x) :=
    hFd.unique ((h.hasDerivAt_add_mul_I hc hx).const_mul w)
  rw [map_smul, hderiv _ (inv_pos.mpr hx), sqrt_div_sqrt_eq hx, Complex.real_smul] at key
  push_cast at key
  have e : (x : ℂ) ^ 2 * ((x : ℂ) ^ 2)⁻¹ = 1 :=
    mul_inv_cancel₀ (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hx.ne'))
  refine mul_left_cancel₀ hs ?_
  linear_combination (-(x : ℂ) ^ 2) * key -
    2 * π * √N * √(x⁻¹ / √N) * maassTheta N R 1 c x⁻¹ * e

/-- **The coefficients of an even Maass cusp form**: if a Maass cusp form `F ≠ 0` of weight `0` on
`Γ₀(N)` with eigenvalue `1/4 + R²` has the cosine expansion with coefficients `c(n)` and
`F(-1/(Nz)) = w F(z)`, then `c(n)` has the properties on which the theory of the L-function
`∑ c(n) n^{-s}` rests, with `δ = 0`. -/
lemma HasMaassCosineExpansion.isMaassFrickeCoefficients
    (h : HasMaassCosineExpansion (F ∘ ofComplex) R c)
    (hF : F ∈ maassCuspSpace N χ (maassEigenvalue R)) (hF₀ : F ≠ 0)
    (hw : ∀ z, F (frickeGL ℝ N • z) = w * F z) : IsMaassFrickeCoefficients N R 0 w c where
  conj_sq := conj_sq_of_mem_maassSpace (mem_maassCuspSpace_iff.mp hF).1 hF₀
  abs_im_lt := abs_im_lt_one_half_of_mem_maassCuspSpace hF hF₀
  sq_eq_one := sq_eq_one_of_forall_frickeGL_smul hF₀ hw
  exists_sum_sq_norm_le := h.exists_sum_sq_norm_le hF
  maassTheta_inv hy := by
    simpa using h.maassTheta_inv hw hy

/-- **The coefficients of an odd Maass cusp form**: if a Maass cusp form `F ≠ 0` of weight `0` on
`Γ₀(N)` with eigenvalue `1/4 + R²` has the sine expansion with coefficients `c(n)` and
`F(-1/(Nz)) = w F(z)`, then `c(n)` has the properties on which the theory of the L-function
`∑ c(n) n^{-s}` rests, with `δ = 1`. -/
lemma HasMaassSineExpansion.isMaassFrickeCoefficients
    (h : HasMaassSineExpansion (F ∘ ofComplex) R c)
    (hF : F ∈ maassCuspSpace N χ (maassEigenvalue R)) (hF₀ : F ≠ 0)
    (hw : ∀ z, F (frickeGL ℝ N • z) = w * F z) : IsMaassFrickeCoefficients N R 1 w c where
  conj_sq := conj_sq_of_mem_maassSpace (mem_maassCuspSpace_iff.mp hF).1 hF₀
  abs_im_lt := abs_im_lt_one_half_of_mem_maassCuspSpace hF hF₀
  sq_eq_one := sq_eq_one_of_forall_frickeGL_smul hF₀ hw
  exists_sum_sq_norm_le := h.exists_sum_sq_norm_le hF
  maassTheta_inv hy := by
    rcases exists_norm_le_mul_of_sum_sq_norm_le (h.exists_sum_sq_norm_le hF) with ⟨C, hC⟩
    simpa using h.maassTheta_inv (mem_maassCuspSpace_iff.mp hF).1.1 hC hw hy

end UpperHalfPlane
