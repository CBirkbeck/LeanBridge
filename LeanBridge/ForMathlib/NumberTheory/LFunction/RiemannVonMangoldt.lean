import TauCeti.Analysis.SpecialFunctions.Complex.Exp.LogDeriv
import TauCeti.NumberTheory.LFunctions.Zeros.RiemannVonMangoldt.Contour
import TauCeti.NumberTheory.LSeries.RiemannZeta.RiemannSiegelTheta.Asymptotics

/-!
# The Riemann–von Mangoldt formula

Let `N(T)` be the number of zeros `ρ` of the Riemann zeta function with `0 < Im ρ ≤ T`, counted with
multiplicity (Tau Ceti's `riemannZetaData.zeroCountingFunction`), let `θ` be the Riemann–Siegel
theta function, and let `S(T)` be `1 / π` times the argument of `ζ(1 / 2 + i T)` obtained by
continuous variation along the path `2 → 2 + i T → 1 / 2 + i T` (Tau Ceti's `riemannZetaS`). This
file proves the Riemann–von Mangoldt formula `N(T) = θ(T) / π + 1 + S(T)` for every height `T > 0`
that is not the ordinate of a zero, and at the ordinates with the convention `S(T) = S(T + 0)`. With
Stirling's bound for `θ`, it follows that `N(T) = (T / 2π) log (T / 2πe) + 7 / 8 + S(T) + O(1 / T)`.
Backlund's bound `S(T) = O(log T)`, proved in Tau Ceti, then gives the formula
`N(T) = (T / 2π) log (T / 2πe) + O(log T)` of LMFDB `lfunction.riemann`, which is proved in
`RiemannVonMangoldtAsymptotic.lean`.

Tau Ceti's argument principle writes `π N(T)` as the imaginary part of the integral of `ξ' / ξ`
along the path, for the entire completion `ξ(s) = s (s - 1) π ^ (-s / 2) Γ(s / 2) ζ(s)`. Off
`(-∞, 1]`, `ξ` is `ζ` times the exponential of `log s + log (s - 1) - (s / 2) log π + log Γ(s / 2)`,
so `ξ' / ξ` is `ζ' / ζ` plus the derivative of this logarithm. The logarithm contributes `π + θ(T)`
to the integral, and `ζ' / ζ` contributes `π S(T)`.

## Main results

* `riemannZetaData_zeroCountingFunction_eq`: `N(T) = θ(T) / π + 1 + S(T)` if `T > 0` is not the
  ordinate of a zero.
* `tendsto_riemannZetaS_nhdsGT`: `S(T + 0) = N(T) - θ(T) / π - 1` for every `T > 0`.
* `abs_riemannZetaData_zeroCountingFunction_sub_le`:
  `|N(T) - S(T) - (T / 2π) log (T / 2πe) - 7 / 8| ≤ 1 / (π T)` if `T > 0` is not the ordinate of a
  zero.

## References

* H. von Mangoldt, *Zur Verteilung der Nullstellen der Riemannschen Funktion `ξ(t)`*, Math. Ann. 60
  (1905), 1–19.
* E. C. Titchmarsh, *The Theory of the Riemann Zeta-Function*, 2nd ed., Oxford University Press,
  1986, §§9.2–9.4.
-/

open Complex Filter Set TauCeti LFunctions

open scoped Interval Real Topology

variable {T : ℝ} {s : ℂ}

variable (s) in
/-- The logarithm `log s + log (s - 1) - (s / 2) log π + log Γ(s / 2)` of `s (s - 1) Γ_ℝ(s)`,
holomorphic on the cut plane `ℂ \ (-∞, 1]`. -/
private noncomputable def logFactor : ℂ :=
  log s + log (s - 1) - log π * (s / 2) + logGamma (s / 2)

private lemma differentiableAt_logFactor (hs : s - 1 ∈ slitPlane) :
    DifferentiableAt ℂ logFactor s := by
  have h : s ∈ slitPlane := mem_slitPlane_of_sub_one_mem_slitPlane hs
  have hΓ : DifferentiableAt ℂ logGamma (s / 2) := differentiableOn_logGamma.differentiableAt <|
    isOpen_slitPlane.mem_nhds <| by simpa using div_ofReal_mem_slitPlane h two_pos
  unfold logFactor
  fun_prop (disch := assumption)

private lemma exp_logFactor (hs : s - 1 ∈ slitPlane) :
    exp (logFactor s) = s * (s - 1) * Gammaℝ s := by
  have h : s ∈ slitPlane := mem_slitPlane_of_sub_one_mem_slitPlane hs
  rw [logFactor, exp_add, exp_sub, exp_add, exp_log (slitPlane_ne_zero h),
    exp_log (slitPlane_ne_zero hs), ← cpow_def_of_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero),
    exp_logGamma (by simpa using div_ofReal_mem_slitPlane h two_pos), Gammaℝ_def, neg_div, cpow_neg]
  ring1

private lemma zetaEntireCompletion_eq_exp_logFactor_mul (hs : s - 1 ∈ slitPlane) :
    zetaEntireCompletion s = exp (logFactor s) * riemannZeta s := by
  have h : s ≠ 0 := slitPlane_ne_zero (mem_slitPlane_of_sub_one_mem_slitPlane hs)
  have hΓ : Gammaℝ s ≠ 0 := right_ne_zero_of_mul (exp_logFactor hs ▸ exp_ne_zero (logFactor s))
  rw [zetaEntireCompletion_eq_mul h (sub_ne_zero.mp (slitPlane_ne_zero hs)), exp_logFactor hs,
    riemannZeta_def_of_ne_zero h]
  field_simp

private lemma logDeriv_zetaEntireCompletion_eq (hs : s - 1 ∈ slitPlane) (hζ : riemannZeta s ≠ 0) :
    logDeriv zetaEntireCompletion s = deriv logFactor s + logDeriv riemannZeta s :=
  (logDeriv_congr_nhds ((isOpen_setOf_sub_one_mem_slitPlane.eventually_mem hs).mono fun _ hz ↦
    zetaEntireCompletion_eq_exp_logFactor_mul hz)).eq_of_nhds.trans <| logDeriv_cexp_mul hζ
      (differentiableAt_riemannZeta (sub_ne_zero.mp (slitPlane_ne_zero hs)))
      (differentiableAt_logFactor hs)

private lemma riemannZetaSPath_sub_one_mem_slitPlane (hT : 0 < T) (t : ℝ) :
    riemannZetaSPath T t - 1 ∈ slitPlane := by
  rcases le_total t 1 with h | h
  · rw [riemannZetaSPath_of_le_one h, mem_slitPlane_iff]
    exact Or.inl (by norm_num)
  · rw [riemannZetaSPath_of_one_le h, mem_slitPlane_iff]
    exact Or.inr (by simpa using hT.ne')

private lemma im_logFactor_two : (logFactor 2).im = 0 := by
  norm_num [logFactor, log_im, arg_ofReal_of_nonneg Real.pi_pos.le]

private lemma im_logFactor_riemannZetaSPath_two (hT : 0 < T) :
    (logFactor (riemannZetaSPath T 2)).im = π + riemannSiegelTheta T := by
  have h : (1 / 2 + T * I : ℂ) / 2 = 1 / 4 + T / 2 * I := by ring1
  have h₁ : 0 < (1 / 2 + T * I : ℂ).im := by simpa using hT
  have h₂ : 0 < (1 / 2 + T * I - 1 : ℂ).im := by simpa using hT
  rw [riemannZetaSPath_two, logFactor, h, add_im, sub_im, add_im, log_im, log_im,
    arg_eq_pi_div_two_sub_arctan_of_im_pos h₁, arg_eq_pi_div_two_sub_arctan_of_im_pos h₂,
    riemannSiegelTheta_eq_im_logGamma_sub, ← ofReal_log Real.pi_pos.le]
  norm_num [neg_div]
  ring1

private lemma integral_logDeriv_zetaEntireCompletion_eq (hT : 0 < T)
    (havoid : ∀ σ ∈ Ico (1 / 2 : ℝ) 1, riemannZeta (σ + T * I) ≠ 0) :
    ∫ t in (0 : ℝ)..2, deriv (riemannZetaSPath T) t •
        logDeriv zetaEntireCompletion (riemannZetaSPath T t) = logFactor (riemannZetaSPath T 2) -
      logFactor (riemannZetaSPath T 0) + ∫ t in (0 : ℝ)..2, deriv (riemannZetaSPath T) t •
          logDeriv riemannZeta (riemannZetaSPath T t) := by
  have hp : IsPiecewiseC1On (riemannZetaSPath T) 0 2 := isPiecewiseC1On_riemannZetaSPath T
  have hU : ∀ t, riemannZetaSPath T t - 1 ∈ slitPlane := riemannZetaSPath_sub_one_mem_slitPlane hT
  have hζ : ∀ t ∈ [[(0 : ℝ), 2]], riemannZeta (riemannZetaSPath T t) ≠ 0 := fun t ht ↦
    riemannZeta_riemannZetaSPath_ne_zero havoid (ht.2.trans_eq (max_eq_right zero_le_two))
  have hG : DifferentiableOn ℂ logFactor {s | s - 1 ∈ slitPlane} := fun s hs ↦
    (differentiableAt_logFactor hs).differentiableWithinAt
  have hi₁ : IntervalIntegrable (fun t ↦ deriv (riemannZetaSPath T) t •
      deriv logFactor (riemannZetaSPath T t)) MeasureTheory.volume 0 2 :=
    hp.intervalIntegrable_deriv.smul_continuousOn
      ((hG.deriv isOpen_setOf_sub_one_mem_slitPlane).continuousOn.comp hp.continuousOn
        fun t _ ↦ hU t)
  have hi₂ : IntervalIntegrable (fun t ↦ deriv (riemannZetaSPath T) t •
      logDeriv riemannZeta (riemannZetaSPath T t)) MeasureTheory.volume 0 2 :=
    hp.intervalIntegrable_deriv.smul_continuousOn fun t ht ↦
      ((analyticOn_riemannZeta _ (riemannZetaSPath_ne_one hT.ne' t)).logDeriv
        (hζ t ht)).continuousAt.comp_continuousWithinAt (hp.continuousOn t ht)
  rw [← hp.absolutelyContinuousOnInterval.integral_deriv_smul_deriv_comp_eq_sub
      isOpen_setOf_sub_one_mem_slitPlane hG fun t _ ↦ hU t, ← intervalIntegral.integral_add hi₁ hi₂]
  exact intervalIntegral.integral_congr fun t ht ↦ by
    rw [logDeriv_zetaEntireCompletion_eq (hU t) (hζ t ht), smul_add]

/-- **The Riemann–von Mangoldt formula `N(T) = θ(T) / π + 1 + S(T)`** (LMFDB `lfunction.riemann`,
`lfunction.history.riemanns_memoir`): if `T > 0` is not the ordinate of a zero of `ζ`, then the
number `N(T)` of zeros `ρ` of `ζ` with `0 < Im ρ ≤ T`, counted with multiplicity, is
`θ(T) / π + 1 + S(T)`, where `θ` is the Riemann–Siegel theta function and `π S(T)` is the argument
of `ζ(1 / 2 + i T)` obtained by continuous variation along the path `2 → 2 + i T → 1 / 2 + i T`. The
hypothesis asks only that `ζ` have no zero `σ + i T` with `1 / 2 ≤ σ < 1`, which is equivalent by
the functional equation. -/
lemma riemannZetaData_zeroCountingFunction_eq (hT : 0 < T)
    (havoid : ∀ σ ∈ Ico (1 / 2 : ℝ) 1, riemannZeta (σ + T * I) ≠ 0) :
    riemannZetaData.zeroCountingFunction T = riemannSiegelTheta T / π + 1 + riemannZetaS T := by
  rw [← mul_right_inj' Real.pi_ne_zero,
    pi_mul_zeroCountingFunction_eq_im_integral_logDeriv_zetaEntireCompletion hT.le havoid,
    integral_logDeriv_zetaEntireCompletion_eq hT havoid, add_im, sub_im,
    im_logFactor_riemannZetaSPath_two hT, riemannZetaSPath_zero, im_logFactor_two, riemannZetaS_def]
  field_simp
  ring1

/-- For `T ≥ 0`, `ζ` has no zero `σ + i T'` with `1 / 2 ≤ σ < 1` at the heights `T'` slightly above
`T`, since a bounded part of the critical strip holds finitely many zeros. -/
lemma eventually_riemannZeta_ne_zero_nhdsGT (hT : 0 ≤ T) :
    ∀ᶠ T' : ℝ in 𝓝[>] T, ∀ σ ∈ Ico (1 / 2 : ℝ) 1, riemannZeta (σ + T' * I) ≠ 0 := by
  have hfin : (Icc 0 1 ×ℂ Icc 0 (T + 1) ∩
      Function.support (MeromorphicOn.divisor completedRiemannZeta univ)).Finite :=
    inter_divisor_support_finite_of_subset_reProdIm_Icc (subset_univ _) subset_rfl
  have hne : ∀ᶠ T' in 𝓝[>] T, ∀ z ∈ Icc 0 1 ×ℂ Icc 0 (T + 1) ∩
      Function.support (MeromorphicOn.divisor completedRiemannZeta univ), T' ≠ z.im :=
    hfin.eventually_all.mpr fun z _ ↦ (eq_or_ne T z.im).elim
      (fun h ↦ eventually_mem_nhdsWithin.mono fun T' hT' ↦ h ▸ (mem_Ioi.mp hT').ne')
      eventually_ne_nhdsWithin
  filter_upwards [Ioo_mem_nhdsGT (lt_add_one T), hne] with T' hT' h σ hσ hζ
  refine h (σ + T' * I) ⟨mem_reProdIm.mpr ⟨?_, ?_⟩, ?_⟩ (by simp)
  · simpa using ⟨by linarith [hσ.1], hσ.2.le⟩
  · simpa using ⟨by linarith [hT'.1], hT'.2.le⟩
  · exact (zero_lt_divisor_completedRiemannZeta_iff_mem_Ioo.mpr
      ⟨hζ, by simpa using ⟨by linarith [hσ.1], hσ.2⟩⟩).ne'

/-- **The Riemann–von Mangoldt formula at every height** (LMFDB `lfunction.riemann`,
`lfunction.history.riemanns_memoir`): for every `T > 0`, the ordinates of zeros included, `S` has
the right limit `N(T) - θ(T) / π - 1` at `T`. So `N(T) = θ(T) / π + 1 + S(T)` at every height
`T > 0` with the convention `S(T) = S(T + 0)` at the ordinates of zeros. -/
lemma tendsto_riemannZetaS_nhdsGT (hT : 0 < T) : Tendsto riemannZetaS (𝓝[>] T)
    (𝓝 (riemannZetaData.zeroCountingFunction T - riemannSiegelTheta T / π - 1)) := by
  refine (tendsto_const_nhds.sub ((continuous_riemannSiegelTheta.tendsto T).div_const π) |>.sub
    tendsto_const_nhds |>.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [eventually_mem_nhdsWithin, eventually_riemannZeta_ne_zero_nhdsGT hT.le,
    (riemannZetaData.eventuallyEq_zeroCountingFunction_nhdsGE T).filter_mono
      (nhdsWithin_mono T Ioi_subset_Ici_self)] with T' hT' havoid hN
  rw [← hN, riemannZetaData_zeroCountingFunction_eq (hT.trans hT') havoid]
  ring1

/-- **`N(T) = (T / 2π) log (T / 2πe) + 7 / 8 + S(T) + O(1 / T)`** (LMFDB `lfunction.riemann`): if
`T > 0` is not the ordinate of a zero of `ζ`, then
`|N(T) - S(T) - (T / 2π) log (T / 2πe) - 7 / 8| ≤ 1 / (π T)`, by Stirling's bound for the
Riemann–Siegel theta function. With Backlund's bound `S(T) = O(log T)`, this gives the formula
`N(T) = (T / 2π) log (T / 2πe) + O(log T)` of the knowl
(`isBigO_riemannZetaData_zeroCountingFunction_sub` in `RiemannVonMangoldtAsymptotic.lean`). -/
lemma abs_riemannZetaData_zeroCountingFunction_sub_le (hT : 0 < T)
    (havoid : ∀ σ ∈ Ico (1 / 2 : ℝ) 1, riemannZeta (σ + T * I) ≠ 0) :
    |riemannZetaData.zeroCountingFunction T - riemannZetaS T -
      T / (2 * π) * Real.log (T / (2 * π * Real.exp 1)) - 7 / 8| ≤ 1 / (π * T) := by
  rw [riemannZetaData_zeroCountingFunction_eq hT havoid, add_sub_cancel_right,
    riemannSiegelTheta_div_pi_add_one_sub_sub_eq, abs_div, abs_of_pos Real.pi_pos]
  exact (div_le_div_of_nonneg_right (abs_riemannSiegelTheta_sub_le hT) Real.pi_pos.le).trans_eq
    (by ring1)
