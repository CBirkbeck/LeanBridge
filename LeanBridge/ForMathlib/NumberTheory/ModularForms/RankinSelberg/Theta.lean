import LeanBridge.ForMathlib.NumberTheory.ModularForms.RankinSelberg.Unfolding
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.NumberTheory.LSeries.MellinEqDirichlet

/-!
# The theta function of the lattice `ℤ τ + ℤ`

For `τ` in the upper half plane, the positive definite binary quadratic form
`Q_τ(c, d) = |c τ + d| ^ 2 / Im τ` has determinant `1`. This file studies its theta function
`θ_τ(t) = ∑_{(c, d)} exp (-π Q_τ(c, d) t)`, for `t > 0`. By Poisson summation in the variable `d` it
satisfies `θ_τ(1 / t) = t θ_τ(t)`. On the standard fundamental domain of `SL₂(ℤ)` the difference
`θ_τ(t) - 1` is at most a constant times `(Im τ / t) ^ n`, for every `n ≥ 2`, and its Mellin
transform is `π ^ (-σ) Γ(σ) ∑_{(c, d)} Q_τ(c, d) ^ (-σ)`, the completed Epstein zeta function of
`Q_τ`.

These are the properties of the kernel in the proof that the Rankin–Selberg L-function of two cusp
forms of level one has a continuation and a functional equation: see
`LeanBridge.ForMathlib.NumberTheory.ModularForms.RankinSelberg.ThetaIntegral`.

## Main definitions

* `RankinSelberg.normForm`: the quadratic form `Q_τ`.
* `RankinSelberg.theta`: the theta function `θ_τ`.

## Main results

* `RankinSelberg.theta_one_div`: the inversion formula `θ_τ(1 / t) = t θ_τ(t)`.
* `RankinSelberg.theta_sub_one_le`: the bound for `θ_τ(t) - 1`, uniform on the fundamental domain.
* `RankinSelberg.integral_rpow_mul_theta_sub_one`: the Mellin transform of `θ_τ - 1`.

## References

* R. A. Rankin, *Contributions to the theory of Ramanujan's function `τ(n)` and similar arithmetical
  functions II*, Proc. Cambridge Philos. Soc. 35 (1939), 357–372
-/

open MeasureTheory UpperHalfPlane Set ModularGroup Filter Topology Real

open scoped Nat

namespace RankinSelberg

variable {τ : ℍ} {x : Fin 2 → ℤ} {t σ p q u : ℝ} {n : ℕ}

variable (τ x) in
/-- The positive definite quadratic form `Q_τ(c, d) = |c τ + d| ^ 2 / Im τ` of determinant `1`, at
the vector `x = (c, d)`. -/
noncomputable def normForm : ℝ :=
  ‖(x 0 : ℂ) * τ + x 1‖ ^ 2 / τ.im

lemma normForm_eq : normForm τ x = τ.im * x 0 ^ 2 + (x 1 + x 0 * τ.re) ^ 2 / τ.im := by
  rw [normForm, Complex.sq_norm, Complex.normSq_apply]
  simp
  field

lemma normForm_nonneg : 0 ≤ normForm τ x :=
  div_nonneg (sq_nonneg _) τ.im_pos.le

lemma normForm_eq_zero_iff : normForm τ x = 0 ↔ x = 0 := by
  refine ⟨fun h ↦ by_contra fun hx ↦ ?_, fun h ↦ by simp [normForm, h]⟩
  have hx' : (fun i ↦ (x i : ℝ)) ≠ 0 := fun h ↦ hx <| funext fun i ↦ by
    simpa using congrFun h i
  have hne : (x 0 : ℂ) * τ + x 1 ≠ 0 := by
    simpa using linear_ne_zero τ hx'
  exact div_ne_zero (pow_ne_zero 2 <| norm_ne_zero_iff.mpr hne) τ.im_ne_zero h

lemma normForm_rpow_neg : normForm τ x ^ (-σ) = τ.im ^ σ * latticeTerm τ σ x := by
  rw [normForm, latticeTerm, div_rpow (sq_nonneg _) τ.im_pos.le, ← rpow_natCast,
    ← rpow_mul (norm_nonneg _), rpow_neg τ.im_pos.le, div_inv_eq_mul, mul_comm]
  simp

variable (n) in
lemma exp_neg_normForm_le (hx : x ≠ 0) (ht : 0 < t) :
    exp (-π * normForm τ x * t) ≤ n ! * (τ.im / (π * t)) ^ n * latticeTerm τ n x := by
  have hQ : 0 < normForm τ x := normForm_nonneg.lt_of_ne' <| normForm_eq_zero_iff.not.mpr hx
  have hu : 0 < π * normForm τ x * t := by positivity
  have hrpow : normForm τ x ^ (-(n : ℝ)) = τ.im ^ (n : ℝ) * latticeTerm τ n x := normForm_rpow_neg
  have h : exp (-(π * normForm τ x * t)) ≤ n ! / (π * normForm τ x * t) ^ n := by
    rw [exp_neg, inv_le_comm₀ (exp_pos _) (by positivity), inv_div]
    exact pow_div_factorial_le_exp _ hu.le n
  have h' : n ! * (τ.im / (π * t)) ^ n * latticeTerm τ n x =
      n ! / (π * t) ^ n * (τ.im ^ n * latticeTerm τ n x) := by
    ring1
  rw [rpow_neg hQ.le, rpow_natCast, rpow_natCast] at hrpow
  rw [neg_mul, neg_mul, h', ← hrpow]
  refine h.trans_eq ?_
  field

variable (τ t) in
/-- The theta function `θ_τ(t) = ∑_{(c, d)} exp (-π |c τ + d| ^ 2 t / Im τ)` of the lattice
`ℤ τ + ℤ`. -/
noncomputable def theta : ℝ :=
  ∑' x : Fin 2 → ℤ, exp (-π * normForm τ x * t)

variable (τ) in
lemma summable_theta (ht : 0 < t) : Summable fun x : Fin 2 → ℤ ↦ exp (-π * normForm τ x * t) := by
  refine ((summable_latticeTerm τ one_lt_two).mul_left
    (2 ! * (τ.im / (π * t)) ^ 2)).of_norm_bounded_eventually ?_
  filter_upwards [eventually_cofinite_ne 0] with x hx
  rw [norm_of_nonneg (exp_pos _).le]
  exact mod_cast exp_neg_normForm_le 2 hx ht

variable (τ) in
lemma hasSum_theta_sub_one (ht : 0 < t) : HasSum (fun x : Fin 2 → ℤ ↦
    if normForm τ x = 0 then 0 else exp (-π * normForm τ x * t)) (theta τ t - 1) := by
  have h : HasSum (fun x : Fin 2 → ℤ ↦ if x = 0 then 0 else exp (-π * normForm τ x * t))
      (theta τ t - exp (-π * normForm τ 0 * t)) :=
    hasSum_ite_sub_hasSum (summable_theta τ ht).hasSum 0
  rw [normForm_eq_zero_iff.mpr rfl, mul_zero, zero_mul, exp_zero] at h
  simpa [normForm_eq_zero_iff] using h

variable (τ) in
lemma one_le_theta (ht : 0 < t) : 1 ≤ theta τ t :=
  sub_nonneg.mp <| (hasSum_theta_sub_one τ ht).nonneg fun x ↦ by positivity

variable (τ) in
lemma theta_le_theta {s : ℝ} (hs : 0 < s) (hst : s ≤ t) : theta τ t ≤ theta τ s := by
  refine (summable_theta τ (hs.trans_le hst)).tsum_le_tsum (fun x ↦ ?_) (summable_theta τ hs)
  have hQ : 0 ≤ normForm τ x := normForm_nonneg
  have hπ : -π * normForm τ x ≤ 0 := by nlinarith [pi_pos]
  exact exp_le_exp.mpr <| mul_le_mul_of_nonpos_left hst hπ

variable (τ) in
lemma continuousAt_theta (ht : 0 < t) : ContinuousAt (theta τ) t := by
  refine ContinuousOn.continuousAt (s := Ioi (t / 2)) (continuousOn_tsum (fun x ↦ by fun_prop)
    (summable_theta τ (half_pos ht)) fun x s hs ↦ ?_) (Ioi_mem_nhds <| half_lt_self ht)
  have hQ : 0 ≤ normForm τ x := normForm_nonneg
  have hπ : -π * normForm τ x ≤ 0 := by nlinarith [pi_pos]
  rw [norm_of_nonneg (exp_pos _).le]
  exact exp_le_exp.mpr <| mul_le_mul_of_nonpos_left hs.le hπ

lemma measurable_theta : Measurable fun p : ℍ × ℝ ↦ theta p.1 p.2 := by
  refine Measurable.tsum fun x ↦ Continuous.measurable ?_
  have hcoe : Continuous ((↑) : ℍ → ℂ) := UpperHalfPlane.continuous_coe
  have hnum : Continuous fun τ : ℍ ↦ ‖(x 0 : ℂ) * τ + x 1‖ ^ 2 := by fun_prop
  have h : Continuous fun p : ℍ × ℝ ↦ normForm p.1 x :=
    (hnum.div UpperHalfPlane.continuous_im UpperHalfPlane.im_ne_zero).comp continuous_fst
  fun_prop

variable (u) in
lemma tsum_exp_neg_pi_div_mul_add_sq {a : ℝ} (ha : 0 < a) :
    ∑' d : ℤ, Complex.exp (-π / a * (d + u) ^ 2) =
      √a * ∑' m : ℤ, Complex.exp (-π * a * m ^ 2 - 2 * π * Complex.I * u * m) := by
  have hsqrt : (a : ℂ) ^ (1 / 2 : ℂ) = √a := by
    rw [sqrt_eq_rpow, Complex.ofReal_cpow ha.le]
    norm_num
  have hne : (√a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sqrt_pos.mpr ha).ne'
  have ha' : 0 < (a : ℂ).re := by rwa [Complex.ofReal_re]
  have hI : Complex.I * (-Complex.I * u) = u := by linear_combination -(u : ℂ) * Complex.I_sq
  have h : (√a : ℂ) * ∑' m : ℤ, Complex.exp (-π * a * m ^ 2 + 2 * π * (-Complex.I * u) * m) =
      ∑' d : ℤ, Complex.exp (-π / a * (d + u) ^ 2) := by
    rw [Complex.tsum_exp_neg_quadratic ha', hsqrt, hI, one_div, mul_inv_cancel_left₀ hne]
  rw [← h]
  refine congrArg _ <| tsum_congr fun m ↦ congrArg Complex.exp ?_
  ring1

variable (p q u) in
/-- The summand of the dual form of the theta function, after Poisson summation in one variable. -/
private noncomputable def dualTerm (z : ℤ × ℤ) : ℂ :=
  Complex.exp (-π * p * z.1 ^ 2 - π * q * z.2 ^ 2 - 2 * π * Complex.I * u * z.1 * z.2)

variable (u) in
private lemma summable_dualTerm (hp : 0 < p) (hq : 0 < q) : Summable (dualTerm p q u) := by
  refine ((HurwitzZeta.hasSum_int_evenKernel 0 hp).summable.mul_of_nonneg
    (HurwitzZeta.hasSum_int_evenKernel 0 hq).summable (fun n ↦ (exp_pos _).le)
    fun n ↦ (exp_pos _).le).of_norm_bounded fun z ↦ le_of_eq ?_
  rw [dualTerm, Complex.norm_exp, ← exp_add]
  congr 1
  simp [← Complex.ofReal_intCast, ← Complex.ofReal_pow]
  ring1

variable (p q u) in
private lemma tsum_dualTerm_comm : ∑' z, dualTerm p q u z = ∑' z, dualTerm q p u z := by
  rw [← (Equiv.prodComm ℤ ℤ).tsum_eq]
  refine tsum_congr fun z ↦ congrArg Complex.exp ?_
  rw [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
  ring1

variable (τ) in
private lemma theta_eq_sqrt_mul_tsum_dualTerm (ht : 0 < t) :
    (theta τ t : ℂ) = √(τ.im / t) * ∑' z, dualTerm (τ.im * t) (τ.im / t) τ.re z := by
  have hsum : Summable fun z : ℤ × ℤ ↦ ((exp (-π * normForm τ ![z.1, z.2] * t) : ℝ) : ℂ) :=
    Complex.summable_ofReal.mpr <| (finTwoArrowEquiv ℤ).symm.summable_iff.mpr <| summable_theta τ ht
  have htheta :
      (theta τ t : ℂ) = ∑' z : ℤ × ℤ, ((exp (-π * normForm τ ![z.1, z.2] * t) : ℝ) : ℂ) := by
    rw [theta, ← (finTwoArrowEquiv ℤ).symm.tsum_eq, Complex.ofReal_tsum]
    rfl
  have hyt : 0 < τ.im / t := div_pos τ.im_pos ht
  rw [htheta, hsum.tsum_prod, (summable_dualTerm _ (mul_pos τ.im_pos ht) hyt).tsum_prod,
    ← tsum_mul_left]
  refine tsum_congr fun c ↦ ?_
  have hd : ∀ d : ℤ, ((exp (-π * normForm τ ![c, d] * t) : ℝ) : ℂ) =
      Complex.exp (-π * (τ.im * t) * c ^ 2) *
          Complex.exp (-π / (τ.im / t : ℝ) * (d + (c * τ.re : ℝ)) ^ 2) := fun d ↦ by
    have hy : (τ.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr τ.im_ne_zero
    have ht' : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
    rw [normForm_eq, ← Complex.exp_add, Complex.ofReal_exp]
    congr 1
    push_cast
    field
  have hm : ∀ m : ℤ, dualTerm (τ.im * t) (τ.im / t) τ.re (c, m) =
      Complex.exp (-π * (τ.im * t) * c ^ 2) *
          Complex.exp (-π * (τ.im / t : ℝ) * m ^ 2 - 2 * π * Complex.I * (c * τ.re : ℝ) * m) :=
    fun m ↦ by
      rw [dualTerm, ← Complex.exp_add]
      congr 1
      push_cast
      ring1
  simp_rw [hd, hm, tsum_mul_left, tsum_exp_neg_pi_div_mul_add_sq _ hyt]
  ring1

variable (τ) in
/-- **The inversion formula of the theta function** of the lattice `ℤ τ + ℤ`. -/
lemma theta_one_div (ht : 0 < t) : theta τ (1 / t) = t * theta τ t := by
  have hne : t ≠ 0 := ht.ne'
  have hmul : τ.im * t = t ^ 2 * (τ.im / t) := by field
  have hdiv : τ.im / (1 / t) = τ.im * t := by field
  have hmul' : τ.im * (1 / t) = τ.im / t := by field
  have hsqrt : √(τ.im * t) = t * √(τ.im / t) := by
    rw [hmul, sqrt_mul (sq_nonneg t), sqrt_sq ht.le]
  have h : (theta τ (1 / t) : ℂ) = ((t * theta τ t : ℝ) : ℂ) := by
    rw [theta_eq_sqrt_mul_tsum_dualTerm τ (one_div_pos.mpr ht), hdiv, hmul', tsum_dualTerm_comm,
      hsqrt, Complex.ofReal_mul, Complex.ofReal_mul, theta_eq_sqrt_mul_tsum_dualTerm τ ht,
      mul_assoc]
  exact Complex.ofReal_injective h

variable (n) in
/-- The constant in the bound of `θ_τ(t) - 1` by a multiple of `(Im τ / t) ^ n` on the standard
fundamental domain. -/
noncomputable def thetaBound : ℝ :=
  n ! * (4 / π) ^ n * ∑' x : Fin 2 → ℤ, ‖x‖ ^ (-(2 * (n : ℝ)))

variable (n) in
lemma latticeTerm_le_of_mem_fd (hτ : τ ∈ fd) :
    latticeTerm τ n x ≤ 4 ^ n * ‖x‖ ^ (-(2 * (n : ℝ))) := by
  refine (latticeTerm_le τ x n.cast_nonneg).trans
    (mul_le_mul_of_nonneg_right ?_ (rpow_nonneg (norm_nonneg _) _))
  have h : (1 / 2 : ℝ) ^ (-(2 * (n : ℝ))) = 4 ^ n := by
    rw [rpow_neg (by norm_num), rpow_mul (by norm_num), rpow_natCast, rpow_two, ← inv_pow]
    norm_num
  exact h ▸ rpow_le_rpow_of_nonpos (by norm_num) (half_le_r hτ) (by simp)

/-- **The theta function of `ℤ τ + ℤ` tends to `1` rapidly as `t → ∞`**, uniformly for `τ` in the
standard fundamental domain, up to a power of `Im τ`. -/
lemma theta_sub_one_le (hτ : τ ∈ fd) (hn : 1 < n) (ht : 0 < t) :
    theta τ t - 1 ≤ thetaBound n * (τ.im / t) ^ n := by
  have hy : 0 < τ.im := τ.im_pos
  have hsum : Summable fun x : Fin 2 → ℤ ↦ ‖x‖ ^ (-(2 * (n : ℝ))) :=
    summable_norm_rpow <| Nat.one_lt_cast.mpr hn
  have h : thetaBound n * (τ.im / t) ^ n =
      n ! * (τ.im / (π * t)) ^ n * 4 ^ n * ∑' x : Fin 2 → ℤ, ‖x‖ ^ (-(2 * (n : ℝ))) := by
    rw [thetaBound, div_pow, div_pow, div_pow, mul_pow]
    field
  rw [h]
  refine hasSum_le (fun x ↦ ?_) (hasSum_theta_sub_one τ ht) (hsum.hasSum.mul_left _)
  split_ifs with hx
  · positivity
  · refine (exp_neg_normForm_le n (normForm_eq_zero_iff.not.mp hx) ht).trans <|
      (mul_le_mul_of_nonneg_left (latticeTerm_le_of_mem_fd n hτ) (by positivity)).trans_eq ?_
    ring1

variable (τ) in
lemma hasSum_mellin_theta_sub_one (hσ : 1 < σ) : HasSum
    (fun x ↦ π ^ (-σ) * Gamma σ * (τ.im ^ σ * latticeTerm τ σ x))
    (∫ t in Ioi 0, t ^ (σ - 1) * (theta τ t - 1)) := by
  have hσ0 : 0 < σ := by linarith
  have hsum : Summable fun x : Fin 2 → ℤ ↦ ‖(1 : ℂ)‖ / normForm τ x ^ (σ : ℂ).re :=
    ((summable_latticeTerm τ hσ).mul_left (τ.im ^ σ)).congr fun x ↦ by
      rw [← normForm_rpow_neg, rpow_neg normForm_nonneg, norm_one, one_div, Complex.ofReal_re]
  have h : HasSum (fun x ↦ (π : ℂ) ^ (-σ : ℂ) * Complex.Gamma σ * 1 / (normForm τ x : ℂ) ^ (σ : ℂ))
      (mellin (fun t ↦ ((theta τ t - 1 : ℝ) : ℂ)) σ) :=
    hasSum_mellin_pi_mul₀ (fun x ↦ normForm_nonneg) (by simpa) (fun t ht ↦ by
      convert Complex.hasSum_ofReal.mpr (hasSum_theta_sub_one τ ht) using 2 with x
      split_ifs <;> simp) hsum
  have hint : mellin (fun t ↦ ((theta τ t - 1 : ℝ) : ℂ)) σ =
      ((∫ t in Ioi 0, t ^ (σ - 1) * (theta τ t - 1) : ℝ) : ℂ) := by
    rw [mellin, ← integral_complex_ofReal]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    rw [smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_cpow (mem_Ioi.mp ht).le]
    simp
  rw [hint] at h
  refine Complex.hasSum_ofReal.mp <| h.congr_fun fun x ↦ ?_
  rw [← normForm_rpow_neg, rpow_neg normForm_nonneg, Complex.ofReal_mul, Complex.ofReal_mul,
    Complex.ofReal_inv, Complex.ofReal_cpow pi_pos.le, Complex.ofReal_cpow normForm_nonneg,
    Complex.Gamma_ofReal]
  simp [div_eq_mul_inv]

variable (τ) in
/-- **The Mellin transform of the theta function** of the lattice `ℤ τ + ℤ` is the completed Epstein
zeta function `π ^ (-σ) Γ(σ) ∑_{(c, d)} (Im τ / |c τ + d| ^ 2) ^ σ`. -/
lemma integral_rpow_mul_theta_sub_one (hσ : 1 < σ) : ∫ t in Ioi 0, t ^ (σ - 1) * (theta τ t - 1) =
    π ^ (-σ) * Gamma σ * (τ.im ^ σ * ∑' x, latticeTerm τ σ x) := by
  rw [← (hasSum_mellin_theta_sub_one τ hσ).tsum_eq, tsum_mul_left, tsum_mul_left]

variable (τ) in
lemma integrableOn_rpow_mul_theta_sub_one (hσ : 1 < σ) :
    IntegrableOn (fun t ↦ t ^ (σ - 1) * (theta τ t - 1)) (Ioi 0) := by
  refine not_imp_comm.mp integral_undef (ne_of_gt ?_)
  have hσ0 : 0 < σ := by linarith
  have hy : 0 < τ.im := τ.im_pos
  have hΓ : 0 < Gamma σ := Gamma_pos_of_pos hσ0
  have hpos : 0 < ∑' x, latticeTerm τ σ x :=
    (summable_latticeTerm τ hσ).tsum_pos (latticeTerm_nonneg τ σ) ![0, 1] (by simp [latticeTerm])
  rw [integral_rpow_mul_theta_sub_one τ hσ]
  positivity

end RankinSelberg
