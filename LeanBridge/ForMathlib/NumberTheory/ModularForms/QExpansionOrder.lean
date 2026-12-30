import Mathlib.NumberTheory.ModularForms.QExpansion

/-!
# The order of a `q`-expansion from the limits of a form at `i∞`

Let `f` be a modular form on a group `Γ` with strict period `1`. The constant coefficient of its
`q`-expansion is the limit of `f` at `i∞`, and when this limit is `0`, the coefficient of `q` is the
limit of `f(τ) / e^{2πiτ}`, the derivative at `0` of the function of `q = e^{2πiτ}` that `f` is. So
the `q`-expansion of `f` has order `0` if `f → L ≠ 0`, and order `1` if `f(τ) / e^{2πiτ} → L ≠ 0`,
which forces `f → 0`.
-/

open Complex Filter Function UpperHalfPlane

open scoped Real Topology

namespace ModularForm

variable {Γ : Subgroup (GL (Fin 2) ℝ)} {k : ℤ} {f : ModularForm Γ k} {L : ℂ}

/-- If `f → L ≠ 0` at `i∞`, the `q`-expansion of `f` has order `0`. -/
lemma qExpansion_order_eq_zero_of_tendsto (hΓ : (1 : ℝ) ∈ Γ.strictPeriods)
    (hf : Tendsto f atImInfty (𝓝 L)) (hL : L ≠ 0) : (qExpansion 1 f).order = 0 :=
  PowerSeries.order_eq_nat.mpr ⟨by rwa [qExpansion_coeff_zero one_pos
    (ModularFormClass.analyticAt_cuspFunction_zero f one_pos hΓ)
    (SlashInvariantFormClass.periodic_comp_ofComplex f hΓ), valueAtInfty, hf.limUnder_eq], by simp⟩

/-- If `f(τ) / e^{2πiτ} → L ≠ 0` at `i∞`, the `q`-expansion of `f` has order `1`. -/
lemma qExpansion_order_eq_one_of_tendsto (hΓ : (1 : ℝ) ∈ Γ.strictPeriods)
    (hf : Tendsto (fun τ : ℍ ↦ f τ / cexp (2 * π * I * τ)) atImInfty (𝓝 L)) (hL : L ≠ 0) :
    (qExpansion 1 f).order = 1 := by
  have hF : AnalyticAt ℂ (cuspFunction 1 f) 0 :=
    ModularFormClass.analyticAt_cuspFunction_zero f one_pos hΓ
  have hf₀ : Tendsto f atImInfty (𝓝 0) :=
    mul_zero L ▸ (hf.mul (qParam_tendsto_atImInfty one_pos)).congr fun τ ↦ by
      rw [Periodic.qParam, ofReal_one, div_one, div_mul_cancel₀ _ (exp_ne_zero _)]
  have h0 : cuspFunction 1 f 0 = 0 := by
    rw [cuspFunction_apply_zero one_pos hF (SlashInvariantFormClass.periodic_comp_ofComplex f hΓ),
      valueAtInfty, hf₀.limUnder_eq]
  have hd :
      Tendsto (fun τ : ℍ ↦ f τ / cexp (2 * π * I * τ)) atImInfty (𝓝 (deriv (cuspFunction 1 f) 0)) :=
    (hF.differentiableAt.hasDerivAt.tendsto_slope_zero.comp
      ((Periodic.qParam_tendsto one_pos).comp tendsto_coe_atImInfty)).congr fun τ ↦ by
        simp only [comp_apply, zero_add, h0, sub_zero,
          SlashInvariantFormClass.eq_cuspFunction f τ hΓ one_ne_zero]
        rw [Periodic.qParam, ofReal_one, div_one, smul_eq_mul, inv_mul_eq_div]
  refine PowerSeries.order_eq_nat.mpr ⟨?_, fun _ hi ↦ ?_⟩
  · simpa [qExpansion_coeff, tendsto_nhds_unique hd hf] using hL
  · simpa [Nat.lt_one_iff.mp hi, qExpansion_coeff] using h0

end ModularForm
