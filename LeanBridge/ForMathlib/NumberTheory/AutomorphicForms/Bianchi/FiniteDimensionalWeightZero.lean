import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Bianchi.CongruenceFiniteDimensional
import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Bianchi.WhittakerExpansionWeightZero

/-!
# The finite dimension of Bianchi modular forms of every weight

Let `K` be an imaginary quadratic field of class number `1`, embedded in `ℂ` by `σ`. The proof of
the finite dimension of `M_k(Γ)` for congruence subgroups `Γ`
(`LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Bianchi.CongruenceFiniteDimensional`) takes
`k ≥ 1` at two places only: the Fourier–Bessel expansion of the cuspidal functions, now proved in
every weight (`IsBianchiHarmonic.bianchiFourierMode_eq_smul_bianchiWhittakerFunction`), and the
lower bound `|K_{k/2}(t)| ≥ e^{-5t/4} / 2` of the `K`-Bessel function, which holds for `k/2 ≥ 1`.
For every `r ≥ 0` the integrand of `K_r(t)` on `[1, 2]` still gives `|K_r(t)| ≥ e^{-5t/4} / 4`,
which covers `K₀`, the Bessel function of weight `0`.

So the invariant norm `y^k ⟨H, H⟩_k` of a periodic cuspidal function `H` of even weight `k`, `0`
included, is bounded above any height, the Sturm bound holds in every even weight, and `M(Γ, k)` is
finite dimensional for every congruence subgroup `Γ` and every weight `k`, as LMFDB `mf.bianchi`
states: the forms whose constant terms vanish at finitely many cusps (in weight `0` these terms are
`c₁ y + c₂ y log y`, so this is a finite number of linear conditions) are cuspidal functions, which
form a finite dimensional space.

## Main results

* `Complex.exp_le_norm_besselK_of_nonneg`: the lower bound of `K_r`, `r ≥ 0`.
* `HyperbolicThreeSpace.IsBianchiCuspFunction.hasBianchiWhittakerExpansion_of_even`: the
  Fourier–Bessel expansion of a periodic cuspidal function of any even weight.
* `HyperbolicThreeSpace.IsBianchiCuspFunction.exists_bianchiNormSq_le_of_even`: its invariant norm
  is bounded above any height.
* `HyperbolicThreeSpace.exists_bianchiNormSq_le_half_of_even`: the Sturm bound in every even weight.
* `HyperbolicThreeSpace.finiteDimensional_bianchiModularForms_of_map_gammaSL_le`: `M_k(Γ)` is finite
  dimensional for every congruence subgroup `Γ` of `GL₂(𝒪_K)` and every weight `k`.
* `HyperbolicThreeSpace.finiteDimensional_bianchiModularForms_gamma0GL`: `M_k(Γ₀(𝔑))` is finite
  dimensional for every weight `k`.
* `Subgroup.IsPSLCongruenceSubgroup.finiteDimensional_bianchiModularForms` (LMFDB `mf.bianchi`):
  `M(Γ, k)` is finite dimensional for every congruence subgroup `Γ` of `PSL₂(𝒪_K)` and every weight
  `k`.

## References

* E. Ghate, *Critical values of the twisted tensor L-function in the imaginary quadratic case*, Duke
  Math. J. 96 (1999), §2.
-/

open Complex HilbertModularGroup HyperbolicThreeSpace Matrix MeasureTheory Module NumberField Real
  Set

open scoped MatrixGroups nonZeroDivisors

variable {r t : ℝ} {K : Type*} [Field K] [NumberField K] [IsTotallyComplex K] {σ : K →+* ℂ}
  {Γ : Subgroup (GL (Fin 2) (𝓞 K))} {k : ℕ} {F H : HyperbolicThreeSpace → Fin (k + 1) → ℂ}
  {N : (𝓞 K)⁰} {𝔑 : Ideal (𝓞 K)} {R : Set (GL (Fin 2) (𝓞 K))} {δ : ℂ} {x : K} {c : 𝓞 K → ℂ}

namespace Complex

/-- **A lower bound of `K_r` for `r ≥ 0`**: for `r ≥ 0` and `t > 0`, `|K_r(t)| ≥ e^{-5t/4} / 4`, by
the integrand of `K_r(t)` on `[1, 2]`, where `s^{r-1} ≥ s⁻¹ ≥ 1/2` and `s + 1/s ≤ 5/2`. Unlike
`exp_le_norm_besselK` (`r ≥ 1`), it covers the order `0` of the Fourier–Bessel functions of weight
`0`. -/
lemma exp_le_norm_besselK_of_nonneg (hr : 0 ≤ r) (ht : 0 < t) :
    4⁻¹ * rexp (-(5 / 4 * t)) ≤ ‖besselK (r : ℂ) t‖ := by
  have h : ∀ s ∈ Ioi (0 : ℝ), besselKIntegrand (r : ℂ) t s =
      ((s ^ (r - 1) * rexp (-(t / 2) * (s + s⁻¹)) : ℝ) : ℂ) := by
    intro s hs
    rw [besselKIntegrand, ofReal_mul, ofReal_cpow (mem_Ioi.mp hs).le, ofReal_sub, ofReal_one]
  have hint : IntegrableOn (fun s : ℝ ↦ s ^ (r - 1) * rexp (-(t / 2) * (s + s⁻¹))) (Ioi 0) :=
    IntegrableOn.congr_fun (f := fun s ↦ ‖besselKIntegrand (r : ℂ) t s‖)
      (integrableOn_besselKIntegrand (r : ℂ) ht).norm
      (fun s hs ↦ by
        simp only
        rw [norm_besselKIntegrand _ (mem_Ioi.mp hs), ofReal_re]) measurableSet_Ioi
  have hnn (s : ℝ) (hs : s ∈ Ioi (0 : ℝ)) : 0 ≤ s ^ (r - 1) * rexp (-(t / 2) * (s + s⁻¹)) :=
    mul_nonneg (rpow_nonneg (mem_Ioi.mp hs).le _) (exp_pos _).le
  have hsub : Ioc (1 : ℝ) 2 ⊆ Ioi 0 := fun s hs ↦ zero_lt_one.trans hs.1
  have hlow :
      2⁻¹ * rexp (-(5 / 4 * t)) ≤ ∫ s in Ioi 0, s ^ (r - 1) * rexp (-(t / 2) * (s + s⁻¹)) := by
    have h₁ : ∫ s in Ioc (1 : ℝ) 2, s ^ (r - 1) * rexp (-(t / 2) * (s + s⁻¹)) ≤
        ∫ s in Ioi 0, s ^ (r - 1) * rexp (-(t / 2) * (s + s⁻¹)) :=
      setIntegral_mono_set hint ((ae_restrict_iff' measurableSet_Ioi).mpr (.of_forall hnn))
        (.of_forall hsub)
    refine h₁.trans' ?_
    have h₂ : ∫ s in Ioc (1 : ℝ) 2, 2⁻¹ * rexp (-(5 / 4 * t)) = 2⁻¹ * rexp (-(5 / 4 * t)) := by
      norm_num
    rw [← h₂]
    refine setIntegral_mono_on (integrableOn_const measure_Ioc_lt_top.ne) (hint.mono_set hsub)
      measurableSet_Ioc fun s hs ↦ ?_
    have hs₀ : 0 < s := zero_lt_one.trans hs.1
    have h₃ : 2⁻¹ ≤ s ^ (r - 1) := by
      have h₅ : s ^ (-1 : ℝ) ≤ s ^ (r - 1) := rpow_le_rpow_of_exponent_le hs.1.le (by linarith)
      rw [rpow_neg_one] at h₅
      exact (inv_anti₀ hs₀ hs.2).trans h₅
    have h₄ : s + s⁻¹ ≤ 5 / 2 := by
      have h₅ : s⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hs.1.le
      have h₆ : s * s⁻¹ = 1 := mul_inv_cancel₀ hs₀.ne'
      nlinarith [hs.2]
    have h₇ : rexp (-(5 / 4 * t)) ≤ rexp (-(t / 2) * (s + s⁻¹)) := exp_le_exp.mpr (by nlinarith)
    exact mul_le_mul h₃ h₇ (exp_pos _).le (rpow_nonneg hs₀.le _)
  have e : (4 : ℝ)⁻¹ * rexp (-(5 / 4 * t)) = 2⁻¹ * (2⁻¹ * rexp (-(5 / 4 * t))) := by
    ring1
  rw [besselK, setIntegral_congr_fun measurableSet_Ioi h, integral_complex_ofReal, norm_mul,
    norm_real, norm_inv, RCLike.norm_ofNat, e]
  exact mul_le_mul_of_nonneg_left (hlow.trans (Real.le_norm_self _)) (by norm_num)

end Complex

namespace HyperbolicThreeSpace

/-- **The Fourier–Bessel expansion of a periodic cuspidal function of any even weight** (LMFDB
`mf.bianchi`): for a quadratic field `K` embedded in `ℂ` by `σ` with `σ(K) ⊄ ℝ` and `δ² = Δ`, a
cuspidal function `H` of even weight `k`, `k = 0` included, periodic for `σ(𝒪_K)`, is the sum of its
Fourier–Bessel series, whose coefficients are its normalised Fourier coefficients:
`IsBianchiCuspFunction.hasBianchiWhittakerExpansion` without `k ≥ 1`. -/
lemma IsBianchiCuspFunction.hasBianchiWhittakerExpansion_of_even (hK : finrank ℚ K = 2)
    (hx : (σ x).im ≠ 0) (hk : Even k) (hδ : δ ^ 2 = discr K) (hH : IsBianchiCuspFunction σ k H)
    (hper : ∀ a : 𝓞 K, glSlash σ k (glUpper a) H = H) :
    HasBianchiWhittakerExpansion σ δ k (extend H) fun α ↦
      bianchiFourierCoeff (ZSpan.fundamentalDomain (integralLatticeBasis σ hK hx)) (σ α / δ) H 1 0 /
        bianchiWhittakerVector k (σ α / δ / ‖σ α / δ‖) (4 * π * ‖σ α / δ‖) 0 := by
  have hF : IsBianchiModularForm σ (glUnipotents K) k H := hH.isBianchiModularForm hk hper
  have hP : IsAddFundamentalDomain (bianchiScaledLattice σ 1)
      (ZSpan.fundamentalDomain (integralLatticeBasis σ hK hx)) volume :=
    isAddFundamentalDomain_bianchiScaledLattice_one hK hx
  refine hF.hasBianchiWhittakerExpansion_integralLatticeBasis hK hx exists_mem_glUnipotents hδ
    fun z ↦ ?_
  let m : ℂ → Fin (k + 1) → ℂ := fun ν ↦ bianchiFourierMode ν
    (bianchiFourierCoeff (ZSpan.fundamentalDomain (integralLatticeBasis σ hK hx)) ν H) z
  have h₀ : m 0 = 0 := by
    have h₁ : bianchiFourierCoeff (ZSpan.fundamentalDomain (integralLatticeBasis σ hK hx)) 0 H
        z.coords.2 = 0 := by
      simp [bianchiFourierCoeff, hH.setIntegral_extend_eq_zero hK hper (coords_snd_pos z) hP]
    simp [m, bianchiFourierMode, h₁]
  exact hasSum_subtype_ne_zero h₀ (hF.hasSum_bianchiFourierMode hK hx z exists_mem_glUnipotents)

private lemma IsBianchiCuspFunction.norm_bianchiFourierCoeff_apply_zero_of_even
    (hK : finrank ℚ K = 2) (hx : (σ x).im ≠ 0) (hk : Even k) (hδ : δ ^ 2 = discr K)
    (hH : IsBianchiCuspFunction σ k H) (hper : ∀ a : 𝓞 K, glSlash σ k (glUpper a) H = H)
    (hc : HasBianchiWhittakerExpansion σ δ k (extend H) c) {α : 𝓞 K} (hα : α ≠ 0) {y : ℝ}
    (hy : 0 < y) : ‖bianchiFourierCoeff (ZSpan.fundamentalDomain (integralLatticeBasis σ hK hx))
      (σ (α : K) / δ) H y 0‖ = ‖c α‖ * y * ‖besselK ((k / 2 : ℝ) : ℂ) (4 * π * ‖σ α / δ‖ * y)‖ := by
  have hδ₀ : δ ≠ 0 := ne_zero_of_sq_eq_discr K hδ
  have hν : σ (α : K) / δ ≠ 0 :=
    div_ne_zero ((map_ne_zero σ).mpr (RingOfIntegers.coe_ne_zero_iff.mpr hα)) hδ₀
  have hF : IsBianchiModularForm σ (glUnipotents K) k H := hH.isBianchiModularForm hk hper
  have : Countable (Submodule.span ℤ (range (integralLatticeBasis σ hK hx))).toAddSubgroup :=
    inferInstanceAs (Countable (Submodule.span ℤ (range (integralLatticeBasis σ hK hx))))
  have hmode : bianchiFourierMode (σ α / δ)
      (bianchiFourierCoeff (ZSpan.fundamentalDomain (integralLatticeBasis σ hK hx)) (σ α / δ) H) =
        (bianchiFourierCoeff (ZSpan.fundamentalDomain (integralLatticeBasis σ hK hx)) (σ α / δ) H
          1 0 / bianchiWhittakerVector k (σ α / δ / ‖σ α / δ‖) (4 * π * ‖σ α / δ‖) 0) •
            bianchiWhittakerFunction (σ α / δ) k :=
    hF.bianchiFourierMode_bianchiFourierCoeff_eq_smul
      (span_integralLatticeBasis_le_cuspTranslations hK hx exists_mem_glUnipotents) hν
      (ZSpan.isAddFundamentalDomain' _ volume) (ZSpan.fundamentalDomain_isBounded _)
      fun _ ↦ cexp_eq_one_of_mem_span_integralLatticeBasis hK hx hδ α
  have hcα : c α = bianchiFourierCoeff (ZSpan.fundamentalDomain (integralLatticeBasis σ hK hx))
      (σ α / δ) H 1 0 / bianchiWhittakerVector k (σ α / δ / ‖σ α / δ‖) (4 * π * ‖σ α / δ‖) 0 :=
    hc.coeff_eq hK hx hδ (hH.hasBianchiWhittakerExpansion_of_even hK hx hk hδ hper) hα
  have hz : bianchiFourierMode (σ α / δ)
      (bianchiFourierCoeff (ZSpan.fundamentalDomain (integralLatticeBasis σ hK hx)) (σ α / δ) H)
        (.mk (WithLp.toLp 2 (0, y)) hy) 0 =
      ((bianchiFourierCoeff (ZSpan.fundamentalDomain (integralLatticeBasis σ hK hx)) (σ α / δ) H
        1 0 / bianchiWhittakerVector k (σ α / δ / ‖σ α / δ‖) (4 * π * ‖σ α / δ‖) 0) •
          bianchiWhittakerFunction (σ α / δ) k) (.mk (WithLp.toLp 2 (0, y)) hy) 0 :=
    congrFun (congrFun hmode (.mk (WithLp.toLp 2 (0, y)) hy)) 0
  have hco : coords (.mk (WithLp.toLp 2 (0, y)) hy) = (0, y) := rfl
  simp only [bianchiFourierMode, bianchiWhittakerFunction, hco, mul_zero, map_zero, add_zero,
    Complex.exp_zero, Pi.smul_apply, smul_eq_mul, mul_one, one_mul] at hz
  rw [← hcα] at hz
  have hu : ‖σ (α : K) / δ / ‖σ (α : K) / δ‖‖ = 1 := norm_div_norm_eq_one hν
  have hW0 : ‖bianchiWhittakerVector k (σ α / δ / ‖σ α / δ‖) (4 * π * ‖σ (α : K) / δ‖ * y) 0‖ =
      ‖besselK (((0 : Fin (k + 1)) : ℕ) - (k : ℂ) / 2) (4 * π * ‖σ (α : K) / δ‖ * y)‖ :=
    norm_bianchiWhittakerVector_apply k _ hu 0
  have h0 : (((0 : Fin (k + 1)) : ℕ) : ℂ) - (k : ℂ) / 2 = -((k / 2 : ℝ) : ℂ) := by
    push_cast [Fin.val_zero]
    ring1
  rw [h0, besselK_neg] at hW0
  rw [hz, norm_mul, norm_mul, norm_real, Real.norm_of_nonneg hy.le, hW0, ← mul_assoc]

private lemma IsBianchiCuspFunction.norm_coeff_mul_norm_besselK_le_of_even (hK : finrank ℚ K = 2)
    (hx : (σ x).im ≠ 0) (hk : Even k) (hδ : δ ^ 2 = discr K) (hH : IsBianchiCuspFunction σ k H)
    (hper : ∀ a : 𝓞 K, glSlash σ k (glUpper a) H = H)
    (hc : HasBianchiWhittakerExpansion σ δ k (extend H) c) {α : 𝓞 K} (hα : α ≠ 0) {y A : ℝ}
    (hy : 0 < y) (hA : ∀ w : ℂ, ‖extend H (w, y)‖ ≤ A) :
    ‖c α‖ * y * ‖besselK ((k / 2 : ℝ) : ℂ) (4 * π * ‖σ α / δ‖ * y)‖ ≤ A := by
  rw [← hH.norm_bianchiFourierCoeff_apply_zero_of_even hK hx hk hδ hper hc hα hy]
  exact (norm_le_pi_norm _ 0).trans
    (norm_bianchiFourierCoeff_le_of_forall (ZSpan.fundamentalDomain_isBounded _) hA)

/-- **The invariant norm of a periodic cuspidal function of even weight is bounded above any
height** (LMFDB `mf.bianchi`): for `K` imaginary quadratic and `H` a cuspidal function of even
weight `k`, `k = 0` included, periodic for `σ(𝒪_K)`, the function `y^k ⟨H, H⟩_k` is bounded on the
points of height at least `y₁ > 0`: at height `y₂ = y₁ / 2`, `H` is bounded, say by `C`, so that
`|c(α)| y₂ |K_{k/2}(4π|μ|y₂)| ≤ C`, and `|K_{k/2}(t)| ≥ e^{-5t/4} / 4`
(`Complex.exp_le_norm_besselK_of_nonneg`): `IsBianchiCuspFunction.exists_bianchiNormSq_le` without
`k ≥ 1`. -/
lemma IsBianchiCuspFunction.exists_bianchiNormSq_le_of_even (hK : finrank ℚ K = 2) (hk : Even k)
    (hH : IsBianchiCuspFunction σ k H) (hper : ∀ a : 𝓞 K, glSlash σ k (glUpper a) H = H) {y₁ : ℝ}
    (hy₁ : 0 < y₁) :
    ∃ M : ℝ, ∀ z : HyperbolicThreeSpace, y₁ ≤ z.height → bianchiNormSq H z ≤ M := by
  rcases exists_im_ne_zero_of_isTotallyComplex σ with ⟨x, hx⟩
  have hδ : ((discr K : ℂ) ^ (2⁻¹ : ℂ)) ^ 2 = discr K := cpow_ofNat_inv_pow _ 2
  have hδ₀ : (discr K : ℂ) ^ (2⁻¹ : ℂ) ≠ 0 := ne_zero_of_sq_eq_discr K hδ
  generalize (discr K : ℂ) ^ (2⁻¹ : ℂ) = δ at hδ hδ₀
  have hδ' : 0 < ‖δ‖ := norm_pos_iff.mpr hδ₀
  rcases (⟨_, hH.hasBianchiWhittakerExpansion_of_even hK hx hk hδ hper⟩ : ∃ c : 𝓞 K → ℂ,
    HasBianchiWhittakerExpansion σ δ k (extend H) c) with ⟨c, hc⟩
  have hy₂ : 0 < y₁ / 2 := half_pos hy₁
  rcases hH.exists_norm_extend_le hK hx hper hy₂ with ⟨C, hC⟩
  have hC₀ : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have hr : 0 ≤ (k / 2 : ℝ) := by
    positivity
  have hE : 0 ≤ 4 * C * (y₁ / 2)⁻¹ * ‖δ‖ ^ (k / 2 + 1) := by
    positivity
  have hcE (α : 𝓞 K) (hα : α ≠ 0) : ‖c α‖ ≤ 4 * C * (y₁ / 2)⁻¹ * ‖δ‖ ^ (k / 2 + 1) *
      ‖σ α / δ‖ ^ (k / 2 + 1) * rexp (5 / 2 * π * ‖σ α / δ‖ * y₁) := by
    have hs : 0 < ‖σ (α : K) / δ‖ := norm_pos_iff.mpr (div_ne_zero ((map_ne_zero σ).mpr
      (RingOfIntegers.coe_ne_zero_iff.mpr hα)) hδ₀)
    have h₁ : ‖c α‖ * (y₁ / 2) * ‖besselK ((k / 2 : ℝ) : ℂ) (4 * π * ‖σ α / δ‖ * (y₁ / 2))‖ ≤ C :=
      hH.norm_coeff_mul_norm_besselK_le_of_even hK hx hk hδ hper hc hα hy₂ hC
    have ht : 0 < 4 * π * ‖σ (α : K) / δ‖ * (y₁ / 2) := by
      positivity
    have h₂ : 4⁻¹ * rexp (-(5 / 4 * (4 * π * ‖σ (α : K) / δ‖ * (y₁ / 2)))) ≤
        ‖besselK ((k / 2 : ℝ) : ℂ) (4 * π * ‖σ (α : K) / δ‖ * (y₁ / 2))‖ :=
      exp_le_norm_besselK_of_nonneg hr ht
    have e₁ : 5 / 4 * (4 * π * ‖σ (α : K) / δ‖ * (y₁ / 2)) = 5 / 2 * π * ‖σ (α : K) / δ‖ * y₁ := by
      ring1
    rw [e₁, Real.exp_neg] at h₂
    have hc₀ : 0 ≤ ‖c α‖ := norm_nonneg _
    generalize ‖c α‖ = c₀ at h₁ hc₀ ⊢
    have he : 0 < rexp (5 / 2 * π * ‖σ (α : K) / δ‖ * y₁) := exp_pos _
    generalize rexp (5 / 2 * π * ‖σ (α : K) / δ‖ * y₁) = e at h₂ he ⊢
    have h₃ : c₀ * (y₁ / 2) * (4⁻¹ * e⁻¹) ≤ C :=
      (mul_le_mul_of_nonneg_left h₂ (by positivity)).trans h₁
    have h₄ : c₀ ≤ 4 * C * (y₁ / 2)⁻¹ * e := by
      have h₅ : c₀ * (y₁ / 2) * (4⁻¹ * e⁻¹) * (4 * (y₁ / 2)⁻¹ * e) ≤ C * (4 * (y₁ / 2)⁻¹ * e) :=
        mul_le_mul_of_nonneg_right h₃ (by positivity)
      have e₂ : c₀ * (y₁ / 2) * (4⁻¹ * e⁻¹) * (4 * (y₁ / 2)⁻¹ * e) = c₀ := by
        field_simp
      rw [e₂] at h₅
      linarith
    have h₆ : 1 ≤ ‖δ‖ ^ (k / 2 + 1) * ‖σ (α : K) / δ‖ ^ (k / 2 + 1) := by
      rw [← mul_pow, norm_div, mul_div_cancel₀ _ hδ'.ne']
      exact one_le_pow₀ (one_le_norm_apply hK hα)
    have e₃ : 4 * C * (y₁ / 2)⁻¹ * ‖δ‖ ^ (k / 2 + 1) * ‖σ (α : K) / δ‖ ^ (k / 2 + 1) * e =
        4 * C * (y₁ / 2)⁻¹ * e * (‖δ‖ ^ (k / 2 + 1) * ‖σ (α : K) / δ‖ ^ (k / 2 + 1)) := by
      ring1
    rw [e₃]
    exact h₄.trans (le_mul_of_one_le_right (by positivity) h₆)
  have ht₁ : 0 < 4 * π * y₁ / ‖δ‖ := by
    positivity
  have hsum : HasSum (fun α : {α : 𝓞 K // α ≠ 0} ↦ rexp (-(3 / 4 * π * ‖σ α.1 / δ‖ * y₁)))
      (∑' α : {α : 𝓞 K // α ≠ 0}, rexp (-(3 / 4 * π * ‖σ α.1 / δ‖ * y₁))) :=
    (summable_exp_neg_norm_div hK hx hδ₀ hy₁).hasSum
  refine ⟨2 ^ k * (4 * C * (y₁ / 2)⁻¹ * ‖δ‖ ^ (k / 2 + 1) *
    bianchiTailConstant k (4 * π * y₁ / ‖δ‖) *
      ∑' b : {α : 𝓞 K // α ≠ 0}, rexp (-(3 / 4 * π * ‖σ b.1 / δ‖ * y₁))) ^ 2, fun z hz ↦ ?_⟩
  have h₁ : z.height ^ (k / 2) * ‖H z‖ ≤ 4 * C * (y₁ / 2)⁻¹ * ‖δ‖ ^ (k / 2 + 1) *
      bianchiTailConstant k (4 * π * y₁ / ‖δ‖) *
        ∑' α : {α : 𝓞 K // α ≠ 0}, rexp (-(3 / 4 * π * ‖σ α.1 / δ‖ * y₁)) :=
    height_pow_mul_norm_le_of_hasSum (norm_eq_sqrt_of_sq_eq_discr hδ) hc ht₁
      (fun α hα ↦ div_ne_zero ((map_ne_zero σ).mpr (RingOfIntegers.coe_ne_zero_iff.mpr hα)) hδ₀)
      (fun α hα ↦ le_mul_norm_div_mul hK hδ₀ hy₁ hα) hE hcE hsum (fun _ ↦ (exp_pos _).le)
      (fun α ↦ Or.inr le_rfl) hz
  refine (bianchiNormSq_le_of_even hk z).trans ?_
  have h₂ : 0 ≤ z.height ^ (k / 2) * ‖H z‖ :=
    mul_nonneg (pow_nonneg z.height_pos.le _) (norm_nonneg _)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h₂ h₁ 2) (by positivity)

variable (σ) in
/-- **The Sturm bound in every even weight** (LMFDB `mf.bianchi`): for `K` imaginary quadratic, an
even weight `k`, `k = 0` included, and `y₁ > 0`, there is `B` such that if `H` is a cuspidal
function, periodic for `σ(𝒪_K)`, with `y^k ⟨H, H⟩_k ≤ M` on `ℋ₃`, whose Fourier–Bessel coefficients
`c(α)` vanish for `|σ(α)| ≤ B`, then `y^k ⟨H, H⟩_k ≤ M / 2` at height at least `y₁`:
`exists_bianchiNormSq_le_half` without `k ≥ 1`. -/
lemma exists_bianchiNormSq_le_half_of_even (hK : finrank ℚ K = 2) (hk : Even k) {y₁ : ℝ}
    (hy₁ : 0 < y₁) : ∃ B : ℝ, ∀ (H : HyperbolicThreeSpace → Fin (k + 1) → ℂ) (c : 𝓞 K → ℂ) (M : ℝ),
      IsBianchiCuspFunction σ k H → (∀ a : 𝓞 K, glSlash σ k (glUpper a) H = H) →
        HasBianchiWhittakerExpansion σ ((discr K : ℂ) ^ (2⁻¹ : ℂ)) k (extend H) c →
          (∀ z, bianchiNormSq H z ≤ M) → (∀ α : 𝓞 K, α ≠ 0 → ‖σ α‖ ≤ B → c α = 0) →
            ∀ z : HyperbolicThreeSpace, y₁ ≤ z.height → bianchiNormSq H z ≤ M / 2 := by
  rcases exists_im_ne_zero_of_isTotallyComplex σ with ⟨x, hx⟩
  have hδ : ((discr K : ℂ) ^ (2⁻¹ : ℂ)) ^ 2 = discr K := cpow_ofNat_inv_pow _ 2
  have hδ₀ : (discr K : ℂ) ^ (2⁻¹ : ℂ) ≠ 0 := ne_zero_of_sq_eq_discr K hδ
  generalize (discr K : ℂ) ^ (2⁻¹ : ℂ) = δ at hδ hδ₀
  have hδ' : 0 < ‖δ‖ := norm_pos_iff.mpr hδ₀
  have ht₁ : 0 < 4 * π * y₁ / ‖δ‖ := by
    positivity
  have hT : 0 ≤ bianchiTailConstant k (4 * π * y₁ / ‖δ‖) := bianchiTailConstant_nonneg _
  have hκ : 0 < ‖besselK ((k / 2 : ℝ) : ℂ) (4 * π)‖ :=
    norm_pos_iff.mpr (besselK_ofReal_ne_zero _ (by positivity))
  have hε : 0 < ‖besselK ((k / 2 : ℝ) : ℂ) (4 * π)‖ /
      ((bianchiTailConstant k (4 * π * y₁ / ‖δ‖) + 1) * 2 ^ (k + 1)) := by
    positivity
  have hsum : Summable fun α : {α : 𝓞 K // α ≠ 0} ↦ rexp (-(3 / 4 * π * ‖σ α.1 / δ‖ * y₁)) :=
    summable_exp_neg_norm_div hK hx hδ₀ hy₁
  rcases ((tendsto_tsum_compl_atTop_zero fun α : {α : 𝓞 K // α ≠ 0} ↦
    rexp (-(3 / 4 * π * ‖σ α.1 / δ‖ * y₁))).eventually (gt_mem_nhds hε)).exists with ⟨S, hS⟩
  rcases (S.image fun α ↦ ‖σ (α.1 : K)‖).exists_le with ⟨B, hB⟩
  refine ⟨B, fun H c M hH hper hc hM hc₀ z hz ↦ ?_⟩
  have hM₀ : 0 ≤ M := (bianchiNormSq_nonneg H z).trans (hM z)
  have hE : 0 ≤ √M / ‖besselK ((k / 2 : ℝ) : ℂ) (4 * π)‖ := by
    positivity
  have hcE (α : 𝓞 K) (hα : α ≠ 0) : ‖c α‖ ≤ √M / ‖besselK ((k / 2 : ℝ) : ℂ) (4 * π)‖ *
      ‖σ α / δ‖ ^ (k / 2 + 1) * rexp (5 / 2 * π * ‖σ α / δ‖ * y₁) := by
    have hs : 0 < ‖σ (α : K) / δ‖ := norm_pos_iff.mpr (div_ne_zero ((map_ne_zero σ).mpr
      (RingOfIntegers.coe_ne_zero_iff.mpr hα)) hδ₀)
    have hy : 0 < ‖σ (α : K) / δ‖⁻¹ := inv_pos.mpr hs
    have h₁ : ‖c α‖ * ‖σ (α : K) / δ‖⁻¹ *
        ‖besselK ((k / 2 : ℝ) : ℂ) (4 * π * ‖σ (α : K) / δ‖ * ‖σ (α : K) / δ‖⁻¹)‖ ≤
          (‖σ (α : K) / δ‖⁻¹ ^ (k / 2))⁻¹ * √M :=
      hH.norm_coeff_mul_norm_besselK_le_of_even hK hx hk hδ hper hc hα hy
        (norm_extend_le_of_bianchiNormSq_le hM hk hy)
    have e : 4 * π * ‖σ (α : K) / δ‖ * ‖σ (α : K) / δ‖⁻¹ = 4 * π := by
      field_simp
    rw [e, inv_pow, inv_inv] at h₁
    have h₂ : 1 ≤ rexp (5 / 2 * π * ‖σ (α : K) / δ‖ * y₁) := Real.one_le_exp (by positivity)
    have h₃ : ‖c α‖ ≤ √M / ‖besselK ((k / 2 : ℝ) : ℂ) (4 * π)‖ * ‖σ (α : K) / δ‖ ^ (k / 2 + 1) := by
      have e₂ : ‖c α‖ = ‖c α‖ * ‖σ (α : K) / δ‖⁻¹ * ‖besselK ((k / 2 : ℝ) : ℂ) (4 * π)‖ *
          (‖σ (α : K) / δ‖ / ‖besselK ((k / 2 : ℝ) : ℂ) (4 * π)‖) := by
        field_simp
      rw [e₂]
      refine (mul_le_mul_of_nonneg_right h₁ (by positivity)).trans_eq ?_
      rw [pow_succ]
      ring1
    exact h₃.trans (le_mul_of_one_le_right (by positivity) h₂)
  have hg : HasSum (({α | α ∉ S} : Set {α : 𝓞 K // α ≠ 0}).indicator
      fun α ↦ rexp (-(3 / 4 * π * ‖σ α.1 / δ‖ * y₁)))
      (∑' a : {x // x ∉ S}, rexp (-(3 / 4 * π * ‖σ a.1.1 / δ‖ * y₁))) :=
    hasSum_subtype_iff_indicator.mp (hsum.subtype _).hasSum
  have h₁ : z.height ^ (k / 2) * ‖H z‖ ≤ √M / ‖besselK ((k / 2 : ℝ) : ℂ) (4 * π)‖ *
      bianchiTailConstant k (4 * π * y₁ / ‖δ‖) *
        ∑' a : {x // x ∉ S}, rexp (-(3 / 4 * π * ‖σ a.1.1 / δ‖ * y₁)) := by
    refine height_pow_mul_norm_le_of_hasSum (norm_eq_sqrt_of_sq_eq_discr hδ) hc ht₁
      (fun α hα ↦ div_ne_zero ((map_ne_zero σ).mpr (RingOfIntegers.coe_ne_zero_iff.mpr hα)) hδ₀)
      (fun α hα ↦ le_mul_norm_div_mul hK hδ₀ hy₁ hα) hE hcE hg
      (fun α ↦ Set.indicator_nonneg (fun _ _ ↦ (exp_pos _).le) α) (fun α ↦ ?_) hz
    by_cases hα : α ∈ S
    · exact Or.inl (hc₀ α α.2 (hB _ (Finset.mem_image_of_mem _ hα)))
    · exact Or.inr (Set.indicator_of_mem (s := {α | α ∉ S}) hα
        (fun α ↦ rexp (-(3 / 4 * π * ‖σ α.1 / δ‖ * y₁)))).symm.le
  refine (bianchiNormSq_le_of_even hk z).trans ?_
  have h₂ : 0 ≤ z.height ^ (k / 2) * ‖H z‖ :=
    mul_nonneg (pow_nonneg z.height_pos.le _) (norm_nonneg _)
  have h₃ : z.height ^ (k / 2) * ‖H z‖ ≤ √M / 2 ^ (k + 1) := by
    refine h₁.trans ?_
    refine (mul_le_mul_of_nonneg_left hS.le (mul_nonneg hE hT)).trans ?_
    generalize bianchiTailConstant k (4 * π * y₁ / ‖δ‖) = T at hT ⊢
    generalize ‖besselK ((k / 2 : ℝ) : ℂ) (4 * π)‖ = κ at hκ ⊢
    have h₄ : T / (T + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith
    have e : √M / κ * T * (κ / ((T + 1) * 2 ^ (k + 1))) = √M / 2 ^ (k + 1) * (T / (T + 1)) := by
      field_simp
    rw [e]
    exact mul_le_of_le_one_right (by positivity) h₄
  have h₅ : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ one_le_two
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h₂ h₃ 2) (by positivity)).trans ?_
  rw [div_pow, Real.sq_sqrt hM₀, pow_succ (2 : ℝ) k]
  have e : (2 : ℝ) ^ k * (M / (2 ^ k * 2) ^ 2) = M / (4 * 2 ^ k) := by
    field_simp
    ring1
  rw [e]
  exact div_le_div_of_nonneg_left hM₀ (by norm_num) (by linarith)

variable [IsPrincipalIdealRing (𝓞 K)] in
private lemma exists_bianchiNormSq_le_of_finite_cosets (hK : finrank ℚ K = 2) (hR₀ : R.Finite)
    (hR : ∀ γ : SL(2, 𝓞 K), ∃ r ∈ R, SpecialLinearGroup.toGL γ * r⁻¹ ∈ Γ)
    (hT : ∀ r ∈ R, ∀ a : 𝓞 K, r * glUpper ((N : 𝓞 K) * a) * r⁻¹ ∈ Γ)
    (hc : IsBianchiCuspFunction σ k F) (hinv : IsBianchiSlashInvariant σ Γ k F) :
    ∃ M : ℝ, ∀ z, bianchiNormSq F z ≤ M := by
  rcases Nat.even_or_odd k with hk | hodd
  · rcases exists_bianchiNormSq_eq_glSlash (σ := σ) hK hR with ⟨y₀, hy₀, hred⟩
    have hfinR : Finite R := hR₀.to_subtype
    have hy₁ : 0 < y₀ / ‖σ ((N : 𝓞 K) : K)‖ := div_pos hy₀ norm_apply_coe_pos
    choose m hm using fun r : R ↦
      (isBianchiCuspFunction_bianchiLevelRaise_glSlash (N := N) hK hk hc r
        ).exists_bianchiNormSq_le_of_even hK hk
        (glSlash_glUpper_bianchiLevelRaise_glSlash_of_mem hk hinv (hT r r.2)) hy₁
    rcases (Set.finite_range m).bddAbove with ⟨M, hM⟩
    refine ⟨M, fun z ↦ ?_⟩
    rcases hred k F hk hinv z with ⟨r, hr, w, hw, he⟩
    have h₁ : bianchiNormSq (glSlash σ k r F) w = bianchiNormSq
        (bianchiLevelRaise σ k N (glSlash σ k r F))
          ((slRepresentative σ (heckeLower (bianchiUnit N)))⁻¹ • w) := by
      rw [bianchiNormSq_bianchiLevelRaise, smul_inv_smul]
    rw [he, h₁]
    exact (hm ⟨r, hr⟩ _ (div_norm_le_height_inv_smul hw)).trans (hM ⟨⟨r, hr⟩, rfl⟩)
  · refine ⟨0, fun z ↦ ?_⟩
    rw [hinv.eq_zero_of_odd hodd]
    exact ((bianchiNormSq_eq_zero_iff _ z).mpr rfl).le

variable [IsPrincipalIdealRing (𝓞 K)] in
private lemma finiteDimensional_of_forall_isBianchiCuspFunction (hK : finrank ℚ K = 2)
    (hR₀ : R.Finite) (hR : ∀ γ : SL(2, 𝓞 K), ∃ r ∈ R, SpecialLinearGroup.toGL γ * r⁻¹ ∈ Γ)
    (hT : ∀ r ∈ R, ∀ a : 𝓞 K, r * glUpper ((N : 𝓞 K) * a) * r⁻¹ ∈ Γ)
    {S : Submodule ℂ (HyperbolicThreeSpace → Fin (k + 1) → ℂ)}
    (hS : ∀ F ∈ S, IsBianchiCuspFunction σ k F ∧ IsBianchiSlashInvariant σ Γ k F) :
    FiniteDimensional ℂ S := by
  rcases Nat.even_or_odd k with hk | hodd
  · rcases exists_im_ne_zero_of_isTotallyComplex σ with ⟨x, hx⟩
    have hδ : ((discr K : ℂ) ^ (2⁻¹ : ℂ)) ^ 2 = discr K := cpow_ofNat_inv_pow _ 2
    rcases exists_bianchiNormSq_eq_glSlash (σ := σ) hK hR with ⟨y₀, hy₀, hred⟩
    have hy₁ : 0 < y₀ / ‖σ ((N : 𝓞 K) : K)‖ := div_pos hy₀ norm_apply_coe_pos
    rcases exists_bianchiNormSq_le_half_of_even σ hK hk hy₁ with ⟨B, hB⟩
    have hexp (Φ : S) (r : R) : HasBianchiWhittakerExpansion σ ((discr K : ℂ) ^ (2⁻¹ : ℂ)) k
        (extend (bianchiLevelRaise σ k N (glSlash σ k r Φ)))
        (bianchiWhittakerCoeff σ ((discr K : ℂ) ^ (2⁻¹ : ℂ)) k
          (extend (bianchiLevelRaise σ k N (glSlash σ k r Φ)))) :=
      ((isBianchiCuspFunction_bianchiLevelRaise_glSlash (N := N) hK hk (hS Φ Φ.2).1 r
        ).hasBianchiWhittakerExpansion_of_even hK hx hk hδ
          (glSlash_glUpper_bianchiLevelRaise_glSlash_of_mem hk (hS Φ Φ.2).2 (hT r r.2))
            ).hasBianchiWhittakerExpansion_bianchiWhittakerCoeff
    have hfinR : Finite R := hR₀.to_subtype
    have hfinA : {α : 𝓞 K | α ≠ 0 ∧ ‖σ α‖ ≤ B}.Finite :=
      (finite_setOf_norm_apply_le hK B).subset fun _ hα ↦ hα.2
    have hfinA' : Finite {α : 𝓞 K | α ≠ 0 ∧ ‖σ α‖ ≤ B} := hfinA.to_subtype
    let Ψ : S →ₗ[ℂ] (R × {α : 𝓞 K | α ≠ 0 ∧ ‖σ α‖ ≤ B} → ℂ) :=
      { toFun := fun Φ p ↦ bianchiWhittakerCoeff σ ((discr K : ℂ) ^ (2⁻¹ : ℂ)) k
          (extend (bianchiLevelRaise σ k N (glSlash σ k p.1.1 Φ))) p.2.1
        map_add' := fun Φ Ψ ↦ by
          funext p
          have h₁ : HasBianchiWhittakerExpansion σ ((discr K : ℂ) ^ (2⁻¹ : ℂ)) k
              (extend (bianchiLevelRaise σ k N (glSlash σ k p.1.1 (Φ + Ψ : S))))
              (bianchiWhittakerCoeff σ ((discr K : ℂ) ^ (2⁻¹ : ℂ)) k
                (extend (bianchiLevelRaise σ k N (glSlash σ k p.1.1 Φ))) +
                  bianchiWhittakerCoeff σ ((discr K : ℂ) ^ (2⁻¹ : ℂ)) k
                    (extend (bianchiLevelRaise σ k N (glSlash σ k p.1.1 Ψ)))) := by
            rw [Submodule.coe_add, glSlash_add, bianchiLevelRaise_add]
            exact (hexp Φ p.1).add (hexp Ψ p.1)
          exact h₁.bianchiWhittakerCoeff_eq hK hx hδ p.2.2.1
        map_smul' := fun a Φ ↦ by
          funext p
          have h₁ : HasBianchiWhittakerExpansion σ ((discr K : ℂ) ^ (2⁻¹ : ℂ)) k
              (extend (bianchiLevelRaise σ k N (glSlash σ k p.1.1 (a • Φ : S))))
              (a • bianchiWhittakerCoeff σ ((discr K : ℂ) ^ (2⁻¹ : ℂ)) k
                (extend (bianchiLevelRaise σ k N (glSlash σ k p.1.1 Φ)))) := by
            rw [Submodule.coe_smul, glSlash_smul, bianchiLevelRaise_smul]
            exact (hexp Φ p.1).smul a
          exact h₁.bianchiWhittakerCoeff_eq hK hx hδ p.2.2.1 }
    refine FiniteDimensional.of_injective Ψ ((injective_iff_map_eq_zero Ψ).mpr fun Φ hΦ ↦ ?_)
    rcases exists_bianchiNormSq_le_of_finite_cosets hK hR₀ hR hT (hS Φ Φ.2).1 (hS Φ Φ.2).2 with
      ⟨M, hM⟩
    have hbdd : BddAbove (Set.range (bianchiNormSq (Φ : HyperbolicThreeSpace → Fin (k + 1) → ℂ))) :=
      ⟨M, Set.forall_mem_range.mpr hM⟩
    have hne : Nonempty HyperbolicThreeSpace := ⟨.mk (WithLp.toLp 2 (0, 1)) one_pos⟩
    have hle (z : HyperbolicThreeSpace) :
        bianchiNormSq (Φ : HyperbolicThreeSpace → Fin (k + 1) → ℂ) z ≤
          ⨆ w, bianchiNormSq (Φ : HyperbolicThreeSpace → Fin (k + 1) → ℂ) w := le_ciSup hbdd z
    have hhalf (z : HyperbolicThreeSpace) :
        bianchiNormSq (Φ : HyperbolicThreeSpace → Fin (k + 1) → ℂ) z ≤
          (⨆ w, bianchiNormSq (Φ : HyperbolicThreeSpace → Fin (k + 1) → ℂ) w) / 2 := by
      rcases hred k Φ hk (hS Φ Φ.2).2 z with ⟨r, hr, w, hw, he⟩
      have h₁ : bianchiNormSq (glSlash σ k r (Φ : HyperbolicThreeSpace → Fin (k + 1) → ℂ)) w =
          bianchiNormSq (bianchiLevelRaise σ k N (glSlash σ k r
            (Φ : HyperbolicThreeSpace → Fin (k + 1) → ℂ)))
              ((slRepresentative σ (heckeLower (bianchiUnit N)))⁻¹ • w) := by
        rw [bianchiNormSq_bianchiLevelRaise, smul_inv_smul]
      rw [he, h₁]
      refine hB _ _ _ (isBianchiCuspFunction_bianchiLevelRaise_glSlash hK hk (hS Φ Φ.2).1 r)
        (glSlash_glUpper_bianchiLevelRaise_glSlash_of_mem hk (hS Φ Φ.2).2 (hT r hr))
        (hexp Φ ⟨r, hr⟩) (fun z' ↦ ?_) (fun α hα hαB ↦ ?_) _ (div_norm_le_height_inv_smul hw)
      · rw [bianchiNormSq_bianchiLevelRaise, bianchiNormSq_glSlash]
        exact hle _
      · exact congrFun hΦ (⟨r, hr⟩, ⟨α, hα, hαB⟩)
    have hsup : (⨆ w, bianchiNormSq (Φ : HyperbolicThreeSpace → Fin (k + 1) → ℂ) w) ≤ 0 := by
      linarith [ciSup_le hhalf]
    refine Subtype.ext (funext fun z ↦ ?_)
    exact (bianchiNormSq_eq_zero_iff _ z).mp
      (le_antisymm ((hle z).trans hsup) (bianchiNormSq_nonneg _ z))
  · have : Subsingleton S :=
      ⟨fun Φ Ψ ↦ Subtype.ext <| by
        rw [(hS Φ Φ.2).2.eq_zero_of_odd hodd, (hS Ψ Ψ.2).2.eq_zero_of_odd hodd]⟩
    infer_instance

variable [IsPrincipalIdealRing (𝓞 K)] in
private lemma finiteDimensional_bianchiModularForms_of_finite_cosets (hK : finrank ℚ K = 2)
    (hR₀ : R.Finite) (hR : ∀ γ : SL(2, 𝓞 K), ∃ r ∈ R, SpecialLinearGroup.toGL γ * r⁻¹ ∈ Γ)
    (hT : ∀ r ∈ R, ∀ a : 𝓞 K, r * glUpper ((N : 𝓞 K) * a) * r⁻¹ ∈ Γ) :
    FiniteDimensional ℂ (bianchiModularForms σ Γ k) := by
  rcases Nat.even_or_odd k with hk | hodd
  · rcases exists_isBounded_isAddFundamentalDomain_bianchiScaledLattice (σ := σ) hK
      (one_ne_zero : (1 : K) ≠ 0) with ⟨P, hPb, hP⟩
    have hfinR : Finite R := hR₀.to_subtype
    have hvol : volume.real P ≠ 0 :=
      ENNReal.toReal_ne_zero.mpr ⟨hP.measure_ne_zero (NeZero.ne _), hPb.measure_lt_top.ne⟩
    let T : bianchiModularForms σ Γ k →ₗ[ℂ] R → (Fin (k + 1) → ℂ) × (Fin (k + 1) → ℂ) :=
      LinearMap.funLeft ℂ _ Subtype.val ∘ₗ constantTermMap σ Γ k N hPb
    have hker (Φ : bianchiModularForms σ Γ k) (hΦ : Φ ∈ LinearMap.ker T) :
        IsBianchiCuspFunction σ k Φ ∧ IsBianchiSlashInvariant σ Γ k Φ := by
      refine ⟨isBianchiCuspFunction_of_setIntegral_eq_zero hK hk Φ.2 hR hT hP fun r hr y hy ↦ ?_,
        Φ.2.invariant⟩
      have h₁ : T Φ ⟨r, hr⟩ = 0 := congrFun (LinearMap.mem_ker.mp hΦ) ⟨r, hr⟩
      have hper : ∀ a : 𝓞 K, glSlash σ k (glUpper a) (bianchiLevelRaise σ k N (glSlash σ k r Φ)) =
          bianchiLevelRaise σ k N (glSlash σ k r Φ) :=
        glSlash_glUpper_bianchiLevelRaise_glSlash_of_mem hk Φ.2.invariant (hT r hr)
      have h₂ : bianchiFourierCoeff P 0 (bianchiLevelRaise σ k N (glSlash σ k r Φ)) y = 0 := by
        refine bianchiFourierCoeff_zero_eq_zero (bianchiScaledLattice σ 1)
          (analyticAt_extend_bianchiLevelRaise_glSlash Φ.2.analyticAt r)
          ((Φ.2.harmonic.bianchiSlash _).bianchiSlash _) hP hPb (fun l hl p ↦ ?_)
          (congrArg Prod.fst h₁) (congrArg Prod.snd h₁) hy
        rcases lt_or_ge 0 p.2 with hp | hp
        · exact extend_add_eq_of_glSlash_glUpper_eq hper hp hl p.1
        · have h (q : ℂ × ℝ) (hq : q.2 ≤ 0) :
              extend (bianchiLevelRaise σ k N (glSlash σ k r Φ)) q = 0 :=
            dite_eq_right (not_lt.mpr hq)
          rw [h (l + p.1, p.2) hp, h p hp]
      rw [bianchiFourierCoeff_zero_eq] at h₂
      exact (smul_eq_zero.mp h₂).resolve_left (inv_ne_zero (ofReal_ne_zero.mpr hvol))
    have hS : FiniteDimensional ℂ ((LinearMap.ker T).map (bianchiModularForms σ Γ k).subtype) := by
      refine finiteDimensional_of_forall_isBianchiCuspFunction (σ := σ) hK hR₀ hR hT ?_
      rintro _ ⟨Φ, hΦ, rfl⟩
      exact hker Φ hΦ
    have hT' : FiniteDimensional ℂ (LinearMap.ker T) :=
      (Submodule.equivMapOfInjective _ (Submodule.injective_subtype _) _).symm.finiteDimensional
    have hq : FiniteDimensional ℂ (bianchiModularForms σ Γ k ⧸ LinearMap.ker T) :=
      T.quotKerEquivRange.symm.finiteDimensional
    exact Finite.of_submodule_quotient (LinearMap.ker T)
  · have : Subsingleton (bianchiModularForms σ Γ k) :=
      ⟨fun Φ Ψ ↦ Subtype.ext <| by
        rw [Φ.2.invariant.eq_zero_of_odd hodd, Ψ.2.invariant.eq_zero_of_odd hodd]⟩
    infer_instance

variable [IsPrincipalIdealRing (𝓞 K)] in
/-- **`M_k(Γ)` is finite dimensional for every congruence subgroup `Γ` of `GL₂(𝒪_K)` and every
weight `k`** (LMFDB `mf.bianchi`), for `K` imaginary quadratic of class number `1`: for `Γ`
containing the image of the principal congruence subgroup `Γ(𝔑)` of `SL₂(𝒪_K)`, `𝔑 = (N) ≠ 0`, the
forms for `Γ` are forms for `Γ(𝔑)`, of finite index in `SL₂(𝒪_K)` and normalised by it, and
`(1, Na; 0, 1) ∈ Γ(𝔑)`: `finiteDimensional_bianchiModularForms_of_gammaSL_le` without `k ≥ 1`. -/
lemma finiteDimensional_bianchiModularForms_of_map_gammaSL_le (hK : finrank ℚ K = 2) (h𝔑 : 𝔑 ≠ ⊥)
    (hΓ : 𝔑.gammaSL.map SpecialLinearGroup.toGL ≤ Γ) :
    FiniteDimensional ℂ (bianchiModularForms σ Γ k) := by
  rcases exists_span_eq h𝔑 with ⟨N, rfl⟩
  rcases exists_finite_gammaSL_cosets h𝔑 with ⟨R, hR₀, hR⟩
  have h : FiniteDimensional ℂ (bianchiModularForms σ
      ((Ideal.span {(N : 𝓞 K)}).gammaSL.map SpecialLinearGroup.toGL) k) := by
    refine finiteDimensional_bianchiModularForms_of_finite_cosets (N := N) hK
      (hR₀.image SpecialLinearGroup.toGL) (fun γ ↦ ?_) ?_
    · rcases hR γ with ⟨r, hr, hγ⟩
      exact ⟨_, Set.mem_image_of_mem _ hr, γ * r⁻¹, hγ, by rw [map_mul, map_inv]⟩
    · rintro _ ⟨s, -, rfl⟩ a
      let u : SL(2, 𝓞 K) := ⟨!![1, (N : 𝓞 K) * a; 0, 1], by simp⟩
      have hu : u ∈ (Ideal.span {(N : 𝓞 K)}).gammaSL :=
        (Ideal.mem_gammaSL_iff _ _).mpr fun i j ↦ by
          fin_cases i <;> fin_cases j <;> simp [u, Ideal.mem_span_singleton]
      have e : SpecialLinearGroup.toGL (s * u * s⁻¹) =
          SpecialLinearGroup.toGL s * glUpper ((N : 𝓞 K) * a) * (SpecialLinearGroup.toGL s)⁻¹ := by
        rw [map_mul, map_mul, map_inv]
        rfl
      exact ⟨_, (MonoidHom.normal_ker _).conj_mem _ hu s, e⟩
  have hle : bianchiModularForms σ Γ k ≤ bianchiModularForms σ
      ((Ideal.span {(N : 𝓞 K)}).gammaSL.map SpecialLinearGroup.toGL) k := fun F hF ↦
    ⟨hF.analyticAt, hF.invariant.mono hΓ, hF.harmonic, hF.growth⟩
  exact Submodule.finiteDimensional_of_le hle

variable [IsPrincipalIdealRing (𝓞 K)] in
/-- **`M_k(Γ₀(𝔑))` is finite dimensional for every weight `k`** (LMFDB `mf.bianchi`,
`mf.bianchi.spaces`), for `K` imaginary quadratic of class number `1` and `𝔑 ≠ 0`, as `Γ₀(𝔑)`
contains the principal congruence subgroup `Γ(𝔑)`: `finiteDimensional_bianchiModularForms` without
`k ≥ 1`. -/
lemma finiteDimensional_bianchiModularForms_gamma0GL (hK : finrank ℚ K = 2) (h𝔑 : 𝔑 ≠ ⊥) :
    FiniteDimensional ℂ (bianchiModularForms σ 𝔑.gamma0GL k) :=
  finiteDimensional_bianchiModularForms_of_map_gammaSL_le hK h𝔑
    (Subgroup.map_le_iff_le_comap.mpr 𝔑.gammaSL_le_gamma0SL)

end HyperbolicThreeSpace

namespace Subgroup

variable [IsPrincipalIdealRing (𝓞 K)] in
/-- **`M(Γ, k)` is finite dimensional for every congruence subgroup `Γ` of `PSL₂(𝒪_K)` and every
weight `k`** (LMFDB `mf.bianchi`), for `K` imaginary quadratic of class number `1`, the forms for
`Γ` being those invariant under the matrices of `SL₂(𝒪_K)` whose classes lie in `Γ`:
`HyperbolicThreeSpace.finiteDimensional_bianchiModularForms_of_isPSLCongruenceSubgroup` without
`k ≥ 1`. -/
lemma IsPSLCongruenceSubgroup.finiteDimensional_bianchiModularForms {Δ : Subgroup PSL(2, 𝓞 K)}
    (hΔ : Δ.IsPSLCongruenceSubgroup) (hK : finrank ℚ K = 2) : FiniteDimensional ℂ
      (bianchiModularForms σ ((Δ.comap (QuotientGroup.mk' _)).map SpecialLinearGroup.toGL) k) := by
  rcases hΔ with ⟨𝔞, h𝔞, hle⟩
  exact finiteDimensional_bianchiModularForms_of_map_gammaSL_le hK h𝔞
    (map_mono (map_le_iff_le_comap.mp hle))

end Subgroup
