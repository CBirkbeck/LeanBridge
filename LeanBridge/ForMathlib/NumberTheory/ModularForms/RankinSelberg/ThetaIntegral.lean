import LeanBridge.ForMathlib.NumberTheory.ModularForms.RankinSelberg.Theta
import Mathlib.NumberTheory.LSeries.AbstractFuncEq

/-!
# The Rankin–Selberg theta integral

Let `h` be a function on the upper half plane which decreases rapidly on the standard fundamental
domain `𝒟ᵒ` of `SL₂(ℤ)`, in the sense that `(Im τ) ^ n h(τ)` is integrable there for every `n`.
Integrating `h` against the theta function `θ_τ(t)` of the lattice `ℤ τ + ℤ` gives a function
`F(t) = ∫_{𝒟ᵒ} θ_τ(t) h(τ) dμ(τ)` of `t > 0` with `F(1 / t) = t F(t)`, which tends to `∫_{𝒟ᵒ} h dμ`
faster than any power of `t` as `t → ∞`. So the Mellin transform `Λ(s)` of `F - ∫ h dμ` continues to
a meromorphic function with `Λ(1 - s) = Λ(s)`, whose only possible poles are simple ones at `0` and
`1`, by Mathlib's theory of `WeakFEPair`.

If `h` is invariant under `SL₂(ℤ)`, then for `1 < σ ≤ 2` the value `Λ(σ)` is `2 π ^ (-σ) Γ(σ) ζ(2σ)`
times the Rankin–Selberg integral `∫ h(τ) (Im τ) ^ σ dμ(τ)` over the strip `0 ≤ Re τ < 1`: integrate
over `t` first, split the lattice sum according to the greatest common divisor of the vector, and
unfold. This continues the Rankin–Selberg integral without the analytic continuation of the
Eisenstein series, and so without bounds for it near the cusp.

## Main definitions

* `RankinSelberg.thetaIntegral`: the function `F(t)`.
* `RankinSelberg.thetaPair`: the pair `(F, F)` as a `WeakFEPair`.
* `RankinSelberg.thetaQuotient`: the quotient `Λ(s) / Γ(s)`, holomorphic except for a simple pole at
  `s = 1`.

## Main results

* `RankinSelberg.thetaPair_Λ_one_sub`: the functional equation `Λ(1 - s) = Λ(s)`.
* `RankinSelberg.thetaPair_Λ_eq_integral_stripFun`: `Λ(σ)` is a Rankin–Selberg integral.

## References

* D. Zagier, *The Rankin–Selberg method for automorphic functions which are not of rapid decay*, J.
  Fac. Sci. Univ. Tokyo Sect. IA Math. 28 (1981), 415–437
-/

open MeasureTheory UpperHalfPlane Set ModularGroup Filter Topology Real Asymptotics

namespace RankinSelberg

variable {h : ℍ → ℂ} {τ : ℍ} {t σ : ℝ} {n : ℕ} {s : ℂ}

variable (h t) in
/-- The theta integral `∫_{𝒟ᵒ} θ_τ(t) h(τ) dμ(τ)` of a function `h` on the upper half plane, over
the standard fundamental domain of `SL₂(ℤ)`. -/
noncomputable def thetaIntegral : ℂ :=
  ∫ τ in fdo, theta τ t • h τ

lemma integrableOn_theta_smul (hh : ∀ n : ℕ, IntegrableOn (fun τ : ℍ ↦ τ.im ^ n • h τ) fdo)
    (ht : 0 < t) : IntegrableOn (fun τ ↦ theta τ t • h τ) fdo := by
  have hmeas : AEStronglyMeasurable (fun τ ↦ theta τ t) (volume.restrict fdo) :=
    (measurable_theta.comp measurable_prodMk_right).aestronglyMeasurable
  have h0 : IntegrableOn h fdo := by simpa using hh 0
  refine (h0.norm.add ((hh 2).norm.const_mul (thetaBound 2 / t ^ 2))).mono'
    (hmeas.smul h0.aestronglyMeasurable) ?_
  refine ae_restrict_of_forall_mem isOpen_fdo.measurableSet fun τ hτ ↦ ?_
  have hθ : theta τ t ≤ 1 + thetaBound 2 * (τ.im / t) ^ 2 := by
    linarith [theta_sub_one_le (fdo_subset_fd hτ) one_lt_two ht]
  have hθ0 : 0 ≤ theta τ t := zero_le_one.trans <| one_le_theta τ ht
  rw [norm_smul, norm_of_nonneg hθ0, Pi.add_apply, norm_smul, norm_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_right hθ (norm_nonneg _)).trans_eq ?_
  rw [div_pow]
  ring1

lemma thetaIntegral_one_div (ht : 0 < t) : thetaIntegral h (1 / t) = t * thetaIntegral h t := by
  simp_rw [thetaIntegral, theta_one_div _ ht, mul_smul, integral_smul, Complex.real_smul]

lemma continuousOn_thetaIntegral (hh : ∀ n : ℕ, IntegrableOn (fun τ : ℍ ↦ τ.im ^ n • h τ) fdo) :
    ContinuousOn (thetaIntegral h) (Ioi 0) := by
  refine continuousOn_of_forall_continuousAt fun t (ht : 0 < t) ↦ ?_
  refine continuousAt_of_dominated (bound := fun τ ↦ ‖theta τ (t / 2) • h τ‖) ?_ ?_
    (integrableOn_theta_smul hh (half_pos ht)).norm
    (ae_of_all _ fun τ ↦ (continuousAt_theta τ ht).smul continuousAt_const)
  · filter_upwards [Ioi_mem_nhds ht] with s hs using
      (integrableOn_theta_smul hh hs).aestronglyMeasurable
  · filter_upwards [Ioi_mem_nhds (half_lt_self ht)] with s hs
    refine ae_of_all _ fun τ ↦ ?_
    have hs0 : 0 < s := (half_pos ht).trans hs
    have h1 : 0 ≤ theta τ s := zero_le_one.trans <| one_le_theta τ hs0
    rw [norm_smul, norm_smul]
    gcongr
    rw [norm_of_nonneg h1]
    exact (theta_le_theta τ (half_pos ht) (le_of_lt hs)).trans <| le_norm_self _

lemma thetaIntegral_sub (hh : ∀ n : ℕ, IntegrableOn (fun τ : ℍ ↦ τ.im ^ n • h τ) fdo) (ht : 0 < t) :
    thetaIntegral h t - ∫ τ in fdo, h τ = ∫ τ in fdo, (theta τ t - 1) • h τ := by
  have h0 : IntegrableOn h fdo := by simpa using hh 0
  rw [thetaIntegral, ← integral_sub (integrableOn_theta_smul hh ht) h0]
  simp_rw [sub_smul, one_smul]

lemma norm_thetaIntegral_sub_le (hh : ∀ n : ℕ, IntegrableOn (fun τ : ℍ ↦ τ.im ^ n • h τ) fdo)
    (hn : 1 < n) (ht : 0 < t) : ‖thetaIntegral h t - ∫ τ in fdo, h τ‖ ≤
      thetaBound n * (∫ τ in fdo, ‖τ.im ^ n • h τ‖) * (t ^ n)⁻¹ := by
  rw [thetaIntegral_sub hh ht]
  refine (norm_integral_le_of_norm_le ((hh n).norm.const_mul (thetaBound n * (t ^ n)⁻¹)) <|
    ae_restrict_of_forall_mem isOpen_fdo.measurableSet fun τ hτ ↦ ?_).trans_eq ?_
  · have hθ : 0 ≤ theta τ t - 1 := sub_nonneg.mpr <| one_le_theta τ ht
    rw [norm_smul, norm_of_nonneg hθ, norm_smul, norm_of_nonneg (by positivity)]
    refine (mul_le_mul_of_nonneg_right (theta_sub_one_le (fdo_subset_fd hτ) hn ht)
      (norm_nonneg _)).trans_eq ?_
    rw [div_pow]
    ring1
  · rw [integral_const_mul]
    ring1

lemma isBigO_thetaIntegral_sub (hh : ∀ n : ℕ, IntegrableOn (fun τ : ℍ ↦ τ.im ^ n • h τ) fdo)
    (r : ℝ) : (thetaIntegral h · - ∫ τ in fdo, h τ) =O[atTop] (· ^ r) := by
  rcases exists_nat_ge (max 2 (-r)) with ⟨n, hn⟩
  refine IsBigO.of_bound (thetaBound n * ∫ τ in fdo, ‖τ.im ^ n • h τ‖) ?_
  filter_upwards [eventually_ge_atTop 1] with t ht
  have ht0 : 0 < t := by linarith
  have hn2 : (2 : ℝ) ≤ n := (le_max_left _ _).trans hn
  have hn1 : 1 < n := by exact_mod_cast one_lt_two.trans_le hn2
  have hB : 0 ≤ thetaBound n := by
    rw [thetaBound]
    positivity
  refine (norm_thetaIntegral_sub_le hh hn1 ht0).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [norm_of_nonneg (rpow_nonneg ht0.le r), ← rpow_natCast, ← rpow_neg ht0.le]
  exact rpow_le_rpow_of_exponent_le ht (by linarith [(le_max_right _ _).trans hn])

/-- The theta integral of a function `h` decreasing rapidly on the standard fundamental domain, as a
pair of functions with a functional equation of weight `1` and sign `1`. -/
@[simps]
noncomputable def thetaPair (hh : ∀ n : ℕ, IntegrableOn (fun τ : ℍ ↦ τ.im ^ n • h τ) fdo) :
    WeakFEPair ℂ where
  f := thetaIntegral h
  g := thetaIntegral h
  k := 1
  ε := 1
  f₀ := ∫ τ in fdo, h τ
  g₀ := ∫ τ in fdo, h τ
  hf_int := (continuousOn_thetaIntegral hh).locallyIntegrableOn measurableSet_Ioi
  hg_int := (continuousOn_thetaIntegral hh).locallyIntegrableOn measurableSet_Ioi
  hk := one_pos
  hε := one_ne_zero
  h_feq t ht := by simpa using thetaIntegral_one_div ht
  hf_top := isBigO_thetaIntegral_sub hh
  hg_top := isBigO_thetaIntegral_sub hh

/-- **The functional equation of the Mellin transform of a theta integral.** -/
lemma thetaPair_Λ_one_sub (hh : ∀ n : ℕ, IntegrableOn (fun τ : ℍ ↦ τ.im ^ n • h τ) fdo) :
    (thetaPair hh).Λ (1 - s) = (thetaPair hh).Λ s := by
  have hsymm : (thetaPair hh).symm = thetaPair hh := by simp [WeakFEPair.symm, thetaPair]
  simpa [hsymm] using (thetaPair hh).functional_equation s

lemma thetaPair_Λ_eq_zero (hh : ∀ n : ℕ, IntegrableOn (fun τ : ℍ ↦ τ.im ^ n • h τ) fdo)
    (h0 : h = 0) : (thetaPair hh).Λ s = 0 := by
  subst h0
  simp [WeakFEPair.Λ, WeakFEPair.Λ₀, WeakFEPair.f_modif, thetaIntegral, mellin]

variable (s) in
/-- The quotient `Λ(s) / Γ(s)` of the Mellin transform of a theta integral, with the value at the
removable singularity `s = 0` filled in: `1 / (s Γ(s)) = 1 / Γ(s + 1)`. -/
noncomputable def thetaQuotient (hh : ∀ n : ℕ, IntegrableOn (fun τ : ℍ ↦ τ.im ^ n • h τ) fdo) : ℂ :=
  (Complex.Gamma s)⁻¹ * (thetaPair hh).Λ₀ s - (Complex.Gamma (s + 1))⁻¹ * (∫ τ in fdo, h τ) -
    (Complex.Gamma s)⁻¹ * (∫ τ in fdo, h τ) / (1 - s)

lemma thetaQuotient_eq (hh : ∀ n : ℕ, IntegrableOn (fun τ : ℍ ↦ τ.im ^ n • h τ) fdo) (hs : s ≠ 0) :
    thetaQuotient s hh = (Complex.Gamma s)⁻¹ * (thetaPair hh).Λ s := by
  have hΛ : (thetaPair hh).Λ₀ s = (thetaPair hh).Λ s + 1 / s * (∫ τ in fdo, h τ) +
      1 / (1 - s) * ∫ τ in fdo, h τ := by
    simpa using (thetaPair hh).Λ₀_eq s
  rw [thetaQuotient, hΛ, Complex.Gamma_add_one s hs, mul_inv]
  ring1

lemma differentiableAt_thetaQuotient (hh : ∀ n : ℕ, IntegrableOn (fun τ : ℍ ↦ τ.im ^ n • h τ) fdo)
    (hs : s ≠ 1) : DifferentiableAt ℂ (thetaQuotient · hh) s := by
  have hΓ : Differentiable ℂ fun s ↦ (Complex.Gamma s)⁻¹ := Complex.differentiable_one_div_Gamma
  have hadd : Differentiable ℂ fun s : ℂ ↦ s + 1 := differentiable_id.add_const 1
  have hsub : Differentiable ℂ fun s : ℂ ↦ 1 - s := differentiable_id.const_sub 1
  exact (((hΓ s).mul ((thetaPair hh).differentiable_Λ₀ s)).sub (((hΓ.comp hadd) s).mul_const _)).sub
    (((hΓ s).mul_const _).div (hsub s) <| sub_ne_zero.mpr hs.symm)

variable (s) in
lemma meromorphicAt_thetaQuotient (hh : ∀ n : ℕ, IntegrableOn (fun τ : ℍ ↦ τ.im ^ n • h τ) fdo) :
    MeromorphicAt (thetaQuotient · hh) s := by
  have hΓ : AnalyticAt ℂ (fun s ↦ (Complex.Gamma s)⁻¹) s :=
    Complex.differentiable_one_div_Gamma.analyticAt s
  have hΓ' : AnalyticAt ℂ (fun s ↦ (Complex.Gamma (s + 1))⁻¹) s :=
    (Complex.differentiable_one_div_Gamma.comp (differentiable_id.add_const 1)).analyticAt s
  have hΛ : AnalyticAt ℂ (thetaPair hh).Λ₀ s := (thetaPair hh).differentiable_Λ₀.analyticAt s
  exact ((hΓ.mul hΛ).sub (hΓ'.mul analyticAt_const)).meromorphicAt.sub
    ((hΓ.mul analyticAt_const).meromorphicAt.div (analyticAt_const.sub analyticAt_id).meromorphicAt)

lemma tendsto_sub_one_mul_thetaQuotient
    (hh : ∀ n : ℕ, IntegrableOn (fun τ : ℍ ↦ τ.im ^ n • h τ) fdo) :
    Tendsto (fun s ↦ (s - 1) * thetaQuotient s hh) (𝓝[≠] 1) (𝓝 (∫ τ in fdo, h τ)) := by
  have hΓ : Tendsto (fun s ↦ (Complex.Gamma s)⁻¹) (𝓝[≠] 1) (𝓝 1) := by
    simpa using (Complex.differentiable_one_div_Gamma.continuous.tendsto 1).mono_left
      nhdsWithin_le_nhds
  have hΛ : Tendsto (fun s ↦ (s - 1) * (thetaPair hh).Λ s) (𝓝[≠] 1) (𝓝 (∫ τ in fdo, h τ)) := by
    simpa using (thetaPair hh).Λ_residue_k
  have h : Tendsto (fun s ↦ (Complex.Gamma s)⁻¹ * ((s - 1) * (thetaPair hh).Λ s)) (𝓝[≠] 1)
      (𝓝 (∫ τ in fdo, h τ)) := by
    simpa using hΓ.mul hΛ
  refine h.congr' ?_
  filter_upwards [(eventually_ne_nhds one_ne_zero).filter_mono nhdsWithin_le_nhds] with s hs
  rw [thetaQuotient_eq hh hs]
  ring1

variable (τ) in
lemma cosetSum_one (hinv : HasNebentypus h (1 : (ZMod 1)ˣ →* ℂˣ)) (hσ : 1 < σ) :
    riemannZeta (2 * σ) * cosetSum h 1 τ σ = (∑' x, latticeTerm τ σ x) • h τ := by
  have hrow : ∀ v, rowVal h 1 τ v = h τ := fun v ↦ by
    rw [Subsingleton.elim v (reduceMod 1 (row 1)), rowVal_reduceMod_row hinv, one_smul]
  have hsum : ∑' x : Fin 2 → ℤ, rowVal h 1 τ (reduceMod 1 x) * (latticeTerm τ σ x : ℂ) =
      (∑' n : ℕ, (1 : ℕ → ℂ) n * (((n : ℝ) ^ (-(2 * σ)) : ℝ) : ℂ)) *
          ∑' ξ : EisensteinSeries.gammaSet 1 1 0,
            rowVal h 1 τ (reduceMod 1 ξ.1) * (latticeTerm τ σ ξ.1 : ℂ) :=
    tsum_mul_latticeTerm_eq_mul_tsum_coprime (L := 1) (c := 1) τ (rowVal h 1 τ) hσ
      fun g ξ _ ↦ by simp [hrow]
  have hζ : riemannZeta (2 * σ) = ∑' n : ℕ, (1 : ℕ → ℂ) n * (((n : ℝ) ^ (-(2 * σ)) : ℝ) : ℂ) := by
    have h2σ : 1 < (2 * σ : ℂ).re := by simpa using (by linarith : (1 : ℝ) < 2 * σ)
    rw [zeta_eq_tsum_one_div_nat_cpow h2σ]
    refine tsum_congr fun n ↦ ?_
    rw [Complex.ofReal_cpow n.cast_nonneg, one_div, ← Complex.cpow_neg]
    simp
  rw [hζ, cosetSum, ← hsum]
  simp_rw [hrow]
  rw [tsum_mul_left, ← Complex.ofReal_tsum, mul_comm, Complex.real_smul]

lemma thetaPair_Λ_ofReal (hh : ∀ n : ℕ, IntegrableOn (fun τ : ℍ ↦ τ.im ^ n • h τ) fdo)
    (hσ : σ ∈ Ioc (1 : ℝ) 2) : (thetaPair hh).Λ σ =
      ∫ τ in fdo, (π ^ (-σ) * Gamma σ * (τ.im ^ σ * ∑' x, latticeTerm τ σ x)) • h τ := by
  have h0 : IntegrableOn h fdo := by simpa using hh 0
  have hre : (thetaPair hh).k < (σ : ℂ).re := hσ.1
  have hmeas : AEStronglyMeasurable
      (Function.uncurry fun (τ : ℍ) (t : ℝ) ↦ (t ^ (σ - 1) * (theta τ t - 1)) • h τ)
      ((volume.restrict fdo).prod (volume.restrict (Ioi 0))) :=
    ((measurable_snd.pow_const (σ - 1)).mul
      (measurable_theta.sub_const 1)).aestronglyMeasurable.smul h0.aestronglyMeasurable.comp_fst
  have hnorm : ∀ τ : ℍ, ∫ t in Ioi 0, ‖(t ^ (σ - 1) * (theta τ t - 1)) • h τ‖ =
      π ^ (-σ) * Gamma σ * (τ.im ^ σ * ∑' x, latticeTerm τ σ x) * ‖h τ‖ := fun τ ↦ by
    rw [← integral_rpow_mul_theta_sub_one τ hσ.1, ← integral_mul_const]
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    have hθ : 0 ≤ theta τ t - 1 := sub_nonneg.mpr <| one_le_theta τ ht
    rw [norm_smul, norm_of_nonneg (mul_nonneg (rpow_nonneg ht.le _) hθ)]
  have hint : Integrable
      (Function.uncurry fun (τ : ℍ) (t : ℝ) ↦ (t ^ (σ - 1) * (theta τ t - 1)) • h τ)
      ((volume.restrict fdo).prod (volume.restrict (Ioi 0))) := by
    refine (integrable_prod_iff hmeas).mpr ⟨ae_of_all _ fun τ ↦
      (integrableOn_rpow_mul_theta_sub_one τ hσ.1).smul_const (h τ), ?_⟩
    have hK : 0 ≤ ∑' x : Fin 2 → ℤ, ‖x‖ ^ (-(2 * σ)) :=
      tsum_nonneg fun x ↦ rpow_nonneg (norm_nonneg x) _
    have hΓ : 0 ≤ Gamma σ := Gamma_nonneg_of_nonneg (by linarith [hσ.1])
    refine ((h0.norm.add (hh 2).norm).const_mul (π ^ (-σ) * Gamma σ *
      (16 * ∑' x : Fin 2 → ℤ, ‖x‖ ^ (-(2 * σ))))).mono' hmeas.norm.integral_prod_right' ?_
    refine ae_restrict_of_forall_mem isOpen_fdo.measurableSet fun τ hτ ↦ ?_
    have hy : 0 < τ.im := τ.im_pos
    have hsum : 0 ≤ ∑' x, latticeTerm τ σ x := tsum_nonneg (latticeTerm_nonneg τ σ)
    simp only [Function.uncurry_apply_pair]
    rw [hnorm, norm_of_nonneg (by positivity), Pi.add_apply, norm_smul,
      norm_of_nonneg (by positivity)]
    have hle : τ.im ^ σ * ∑' x, latticeTerm τ σ x ≤
        (1 + τ.im ^ 2) * (16 * ∑' x : Fin 2 → ℤ, ‖x‖ ^ (-(2 * σ))) :=
      mul_le_mul (rpow_le_one_add_sq hy hσ) (tsum_latticeTerm_le_of_mem_fd (fdo_subset_fd hτ) hσ)
        hsum (by positivity)
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle (by positivity))
      (norm_nonneg (h τ))).trans_eq ?_
    ring1
  have hinner : ∫ t : ℝ in Ioi 0, (t : ℂ) ^ ((σ : ℂ) - 1) •
      ((thetaPair hh).f t - (thetaPair hh).f₀) =
      ∫ t : ℝ in Ioi 0, ∫ τ in fdo, (t ^ (σ - 1) * (theta τ t - 1)) • h τ := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    have hsub : (thetaPair hh).f t - (thetaPair hh).f₀ = ∫ τ in fdo, (theta τ t - 1) • h τ :=
      thetaIntegral_sub hh ht
    have hcpow : (t : ℂ) ^ ((σ : ℂ) - 1) = ((t ^ (σ - 1) : ℝ) : ℂ) := by
      rw [Complex.ofReal_cpow ht.le]
      simp
    simp_rw [hsub, hcpow, mul_smul, integral_smul, Complex.real_smul, smul_eq_mul]
  rw [← ((thetaPair hh).hasMellin hre).2, mellin, hinner, ← integral_integral_swap hint]
  refine setIntegral_congr_fun isOpen_fdo.measurableSet fun τ _ ↦ ?_
  rw [integral_smul_const, integral_rpow_mul_theta_sub_one τ hσ.1]

/-- **The Mellin transform of a theta integral is a Rankin–Selberg integral**: for `h` invariant
under `SL₂(ℤ)` and `1 < σ ≤ 2` it is `2 π ^ (-σ) Γ(σ) ζ(2σ) ∫ h(τ) (Im τ) ^ σ dμ(τ)`, over the strip
`0 ≤ Re τ < 1`. -/
lemma thetaPair_Λ_eq_integral_stripFun (hh : ∀ n : ℕ, IntegrableOn (fun τ : ℍ ↦ τ.im ^ n • h τ) fdo)
    (hinv : HasNebentypus h (1 : (ZMod 1)ˣ →* ℂˣ)) (hσ : σ ∈ Ioc (1 : ℝ) 2)
    (hint : Integrable (stripFun h σ)) : (thetaPair hh).Λ σ =
      2 * (π : ℂ) ^ (-σ : ℂ) * Complex.Gamma σ * riemannZeta (2 * σ) * ∫ τ, stripFun h σ τ := by
  have hcongr : ∀ τ : ℍ, (π ^ (-σ) * Gamma σ * (τ.im ^ σ * ∑' x, latticeTerm τ σ x)) • h τ =
      (π : ℂ) ^ (-σ : ℂ) * Complex.Gamma σ * riemannZeta (2 * σ) *
          (((τ.im ^ σ : ℝ) : ℂ) * cosetSum h 1 τ σ) := fun τ ↦ by
    have hsmul :
        riemannZeta (2 * σ) * cosetSum h 1 τ σ = ((∑' x, latticeTerm τ σ x : ℝ) : ℂ) * h τ := by
      rw [cosetSum_one τ hinv hσ.1, Complex.real_smul]
    rw [Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_mul,
      Complex.ofReal_cpow pi_pos.le, Complex.ofReal_neg, ← Complex.Gamma_ofReal]
    linear_combination -(π : ℂ) ^ (-σ : ℂ) * Complex.Gamma σ * ((τ.im ^ σ : ℝ) : ℂ) * hsmul
  rw [thetaPair_Λ_ofReal hh hσ, integral_stripFun_eq_setIntegral_cosetSum hinv hint]
  simp_rw [hcongr]
  rw [integral_const_mul]
  ring1

lemma thetaQuotient_ofReal (hh : ∀ n : ℕ, IntegrableOn (fun τ : ℍ ↦ τ.im ^ n • h τ) fdo)
    (hinv : HasNebentypus h (1 : (ZMod 1)ˣ →* ℂˣ)) (hσ : σ ∈ Ioc (1 : ℝ) 2)
    (hint : Integrable (stripFun h σ)) :
    thetaQuotient σ hh = 2 * (π : ℂ) ^ (-σ : ℂ) * riemannZeta (2 * σ) * ∫ τ, stripFun h σ τ := by
  have hΓ : Complex.Gamma σ ≠ 0 := Complex.Gamma_ne_zero_of_re_pos <| by
    rw [Complex.ofReal_re]
    linarith [hσ.1]
  rw [thetaQuotient_eq hh (Complex.ofReal_ne_zero.mpr (by linarith [hσ.1])),
    thetaPair_Λ_eq_integral_stripFun hh hinv hσ hint]
  field_simp

end RankinSelberg
