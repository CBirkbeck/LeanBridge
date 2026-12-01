import LeanBridge.ForMathlib.NumberTheory.ModularForms.Multiplier.PoincareSpanCuspForm

/-!
# The Eisenstein series at a cusp is Petersson-orthogonal to the cusp forms

Let `G` be a subgroup of finite index of `SL(2, ℤ)` and `s = γ_s ∞` a cusp of `G` of width `w`.
The Poincaré series of index `0` and trivial multiplier at `s` (LMFDB `specialfunction.poincare`,
LeanBridge's `ModularForm.poincareSeries`) is the Eisenstein series of weight `k` of `G` at `s`,
`E_s(z) = Σ_{g ∈ G_s \ G} j(γ_s⁻¹ g, z)^{-k}`. This file proves that for `k ≥ 3` it is orthogonal
to every cusp form `f` of weight `k` on `G` under the Petersson product.

The unfolding of `PoincareUnfolding.lean` writes the Petersson integral `∫_D conj(E_s) f y^k dμ`
over a fundamental domain `D` of `G` as the integral of `(f ∣[k] γ_s)(z) y^k` over the vertical
strip `S = {0 ≤ Re z < w}`, for the invariant measure `dμ = dx dy / y²`. At every height `y` the
integral over `0 ≤ x < w` of `(f ∣[k] γ_s)(x + iy)` is `w` times the constant term of the Fourier
expansion of `f ∣[k] γ_s`, which vanishes for a cusp form. The integral over the strip converges
absolutely for `k ≥ 3`, which is what makes the unfolding and Fubini's theorem apply:
`|f ∣[k] γ_s|` is at most `C y^{-k/2}` on `ℍ` and decays like `e^{-2πy/w}` as `y → ∞`, so that
`y^{-2} |(f ∣[k] γ_s)(z)| y^k` is at most `(C₁ y^{k/2 - 2} + C₂ y^{k - 2}) e^{-2πy/w}`, which is
integrable on `[0, w) × (0, ∞)`.

## Main results

* `UpperHalfPlane.integrableOn_petersson_one_re_mem_Ico`: if
  `|F(z)| ≤ (C₁ y^{-k/2} + C₂) e^{-2πy/w}` with `k ≥ 3`, then `F(z) y^k` is integrable on the
  strip `{0 ≤ Re z < w}`.
* `UpperHalfPlane.setIntegral_petersson_one_eq_zero`: the integral over the strip of `F(z) y^k`
  vanishes when `F` has a Fourier expansion of period `w` without constant term.
* `ModularForm.peterssonInner_poincareSeries_zero_eq_zero`: the Eisenstein series of weight
  `k ≥ 3` at a cusp is Petersson-orthogonal to every cusp form.

## References

* H. Iwaniec, *Topics in classical automorphic forms*, Graduate Studies in Mathematics 17, AMS,
  1997, Proposition 3.3 (the unfolding of the Petersson product of a Poincaré series).
-/

open UpperHalfPlane Matrix SpecialLinearGroup ModularGroup MeasureTheory Set

open scoped MatrixGroups ComplexConjugate ModularForm Manifold

namespace UpperHalfPlane

variable {w : ℕ} {k : ℤ} {F : ℍ → ℂ} {a : ℕ → ℂ} {C₁ C₂ : ℝ}

/-- **Petersson integrands of slowly growing and decaying functions are integrable on a vertical
strip**: if `F` is continuous with `|F(z)| ≤ (C₁ y^{-k/2} + C₂) e^{-2πy/w}` on `ℍ`, `k ≥ 3` and
`w ≥ 1`, then `F(z) y^k` is integrable on `{0 ≤ Re z < w}` for the invariant measure, being bounded
there by `(C₁ y^{k/2} + C₂ y^k) e^{-2πy/w}`, and `y^{k/2 - 2} e^{-2πy/w}` and `y^{k - 2} e^{-2πy/w}`
are integrable on `(0, ∞)`. The slashed cusp forms `f ∣[k] γ` satisfy the bound. -/
lemma integrableOn_petersson_one_re_mem_Ico (hw : 0 < w) (hk : 3 ≤ k) (hF : Continuous F)
    (hC : ∀ z : ℍ, ‖F z‖ ≤
      (C₁ / z.im ^ ((k : ℝ) / 2) + C₂) * Real.exp (-(2 * Real.pi / w * z.im))) :
    IntegrableOn (petersson k (fun _ ↦ 1) F) {z : ℍ | z.re ∈ Ico 0 (w : ℝ)} := by
  have hb : 0 < 2 * Real.pi / w := by positivity
  have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hs₁ : -1 < (k : ℝ) / 2 - 2 := by linarith
  have hs₂ : -1 < (k : ℝ) - 2 := by linarith
  have hg : IntegrableOn (fun z : ℍ ↦ ((C₁ * (z.im ^ ((k : ℝ) / 2) *
      Real.exp (-(2 * Real.pi / w * z.im))) + C₂ * (z.im ^ (k : ℝ) *
        Real.exp (-(2 * Real.pi / w * z.im))) : ℝ) : ℂ)) {z : ℍ | z.re ∈ Ico 0 (w : ℝ)} := by
    rw [integrableOn_re_mem_Ico_iff]
    refine IntegrableOn.congr_fun (f := fun p : ℝ × ℝ ↦ ((C₁ * (p.2 ^ ((k : ℝ) / 2 - 2) *
      Real.exp (-(2 * Real.pi / w) * p.2 ^ (1 : ℝ))) + C₂ * (p.2 ^ ((k : ℝ) - 2) *
        Real.exp (-(2 * Real.pi / w) * p.2 ^ (1 : ℝ))) : ℝ) : ℂ)) ?_ ?_
      (measurableSet_Ico.prod measurableSet_Ioi)
    · rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
      exact ((((integrableOn_rpow_mul_exp_neg_mul_rpow hs₁ one_pos hb).const_mul C₁).add
        ((integrableOn_rpow_mul_exp_neg_mul_rpow hs₂ one_pos hb).const_mul C₂)).ofReal
          (𝕜 := ℂ)).comp_snd _
    · rintro ⟨x, y⟩ ⟨-, hy⟩
      have hy0 : 0 < y := hy
      have hi : (ofComplex (x + y * Complex.I)).im = y := by
        rw [ofComplex_apply_of_im_pos (by simpa using hy0)]
        simp
      simp only [hi, Real.rpow_one, Real.rpow_sub hy0, Real.rpow_two, Complex.real_smul]
      push_cast
      field_simp
  refine Integrable.mono hg ((petersson_continuous k continuous_const hF).aestronglyMeasurable)
    (ae_of_all _ fun z ↦ ?_)
  have hy : 0 < z.im := z.im_pos
  have hyk : z.im ^ (k : ℝ) = z.im ^ ((k : ℝ) / 2) * z.im ^ ((k : ℝ) / 2) := by
    rw [← Real.rpow_add hy, add_halves]
  have hpos : 0 < z.im ^ ((k : ℝ) / 2) := Real.rpow_pos_of_pos hy _
  have hnorm : ‖petersson k (fun _ ↦ 1) F z‖ = ‖F z‖ * z.im ^ (k : ℝ) := by
    rw [Real.rpow_intCast, petersson, norm_mul, norm_mul, norm_zpow]
    simp [abs_of_pos hy]
  have h1 : ‖F z‖ * z.im ^ (k : ℝ) ≤ C₁ * (z.im ^ ((k : ℝ) / 2) *
      Real.exp (-(2 * Real.pi / w * z.im))) + C₂ * (z.im ^ (k : ℝ) *
        Real.exp (-(2 * Real.pi / w * z.im))) := by
    refine (mul_le_mul_of_nonneg_right (hC z) (Real.rpow_nonneg hy.le _)).trans_eq ?_
    rw [hyk]
    field_simp
  rw [hnorm, Complex.norm_real, Real.norm_eq_abs]
  exact h1.trans (le_abs_self _)

/-- **The Petersson integral over a vertical strip of a function without constant term vanishes**:
if `F(z) = Σ_{m ≥ 0} a_m e^{2πi m z / w}` on `ℍ` with `a_0 = 0`, and `F(z) y^k` is integrable on
`{0 ≤ Re z < w}`, then its integral there for the invariant measure is `0`, since at every height
`y` the integral over `0 ≤ x < w` picks out `w a_0`. -/
lemma setIntegral_petersson_one_eq_zero (hw : 0 < w)
    (hF : ∀ z : ℍ, HasSum (fun m : ℕ ↦ a m * Complex.exp (2 * Real.pi * Complex.I * (m / w) * z))
      (F z)) (ha : a 0 = 0)
    (hint : IntegrableOn (petersson k (fun _ ↦ 1) F) {z : ℍ | z.re ∈ Ico 0 (w : ℝ)}) :
    ∫ z in {z : ℍ | z.re ∈ Ico 0 (w : ℝ)}, petersson k (fun _ ↦ 1) F z = 0 := by
  rw [integrableOn_re_mem_Ico_iff, Measure.volume_eq_prod] at hint
  rw [setIntegral_re_mem_Ico, Measure.volume_eq_prod, ← setIntegral_prod_swap]
  refine (setIntegral_prod _ hint.swap).trans <|
    (setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_).trans (integral_zero _ _)
  have hy0 : 0 < y := hy
  have hc (x : ℝ) : ((ofComplex (x + y * Complex.I) : ℍ) : ℂ) = x + y * Complex.I := by
    rw [ofComplex_apply_of_im_pos (by simpa using hy0)]
  have hi (x : ℝ) : (ofComplex (x + y * Complex.I)).im = y := by
    rw [← UpperHalfPlane.coe_im, hc]
    simp
  have hpt : ∀ x ∈ Ico 0 (w : ℝ),
      ((y ^ 2)⁻¹ : ℝ) • petersson k (fun _ ↦ 1) F (ofComplex (x + y * Complex.I)) =
        ((((y ^ 2)⁻¹ : ℝ) : ℂ) * (y : ℂ) ^ k) *
          (conj (Complex.exp (2 * Real.pi * Complex.I * ((0 : ℕ) / w) * (x + y * Complex.I))) *
            F (ofComplex (x + y * Complex.I))) := by
    intro x _
    simp only [petersson, hi, Complex.real_smul, Nat.cast_zero, zero_div, mul_zero, zero_mul,
      Complex.exp_zero, map_one]
    ring1
  simp only [Function.comp_apply, Prod.swap_prod_mk]
  rw [setIntegral_congr_fun measurableSet_Ico hpt, integral_const_mul, integral_Ico_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (Nat.cast_nonneg w), integral_conj_exp_mul_eq w 0 a y hw
      (fun c ↦ F (ofComplex c))
      (fun x ↦ by simpa only [hc] using hF (ofComplex (x + y * Complex.I)))
      (summable_norm_mul_exp_of_hasSum w a y hw hF hy0), ha, mul_zero, mul_zero]

end UpperHalfPlane

namespace ModularForm

variable {G : Subgroup SL(2, ℤ)} [G.FiniteIndex] (γ : SL(2, ℤ)) {k : ℤ} {w : ℕ} {t : G}
    (f : CuspForm (G.map (mapGL ℝ)) k)

lemma exists_norm_slash_le_mul_exp (hw₀ : 0 < w)
    (ht : γ⁻¹ * (t : SL(2, ℤ)) * γ = T ^ (w : ℤ) ∨ γ⁻¹ * (t : SL(2, ℤ)) * γ = -T ^ (w : ℤ))
    (hv : ((γ⁻¹ * (t : SL(2, ℤ)) * γ) 1 1 : ℂ) ^ k = 1) : ∃ C₁ C₂ : ℝ, ∀ z : ℍ, ‖(⇑f ∣[k] γ) z‖ ≤
      (C₁ / z.im ^ ((k : ℝ) / 2) + C₂) * Real.exp (-(2 * Real.pi / w * z.im)) := by
  rcases exists_norm_slash_le γ f with ⟨C, hC⟩
  have hw' : (0 : ℝ) < w := by exact_mod_cast hw₀
  have hFzero : IsZeroAtImInfty (⇑f ∣[k] γ) := CuspFormClass.zero_at_infty_slash f γ
  rcases (hFzero.exp_decay_atImInfty hw'
    (periodic_slash_comp_ofComplex γ (slash_eq_smul_of_pow_eq_one γ f hv) ht)
    (mdifferentiable_slash γ f) hFzero.isBoundedAtImInfty).exists_pos with ⟨c, hc, hcO⟩
  rcases (atImInfty_mem _).mp hcO.bound with ⟨A, hA⟩
  refine ⟨C * Real.exp (2 * Real.pi / w * max A 0), c * Real.exp (2 * Real.pi / w * max A 0),
    fun z ↦ ?_⟩
  have hy : 0 < z.im := z.im_pos
  have hpos : 0 < z.im ^ ((k : ℝ) / 2) := Real.rpow_pos_of_pos hy _
  have hC0 : 0 ≤ C := by
    have h : 0 ≤ C / z.im ^ ((k : ℝ) / 2) := (norm_nonneg _).trans (hC z)
    rwa [div_nonneg_iff, or_iff_left (fun h' ↦ hpos.not_ge h'.2), and_iff_left hpos.le] at h
  have hKE : Real.exp (2 * Real.pi / w * max A 0) * Real.exp (-(2 * Real.pi / w * z.im)) =
      Real.exp (2 * Real.pi / w * (max A 0 - z.im)) := by
    rw [← Real.exp_add]
    congr 1
    ring1
  rcases le_or_gt A z.im with h | h
  · have h' : ‖(⇑f ∣[k] γ) z‖ ≤ c * ‖Real.exp (-2 * Real.pi * z.im / w)‖ := hA z h
    have he : -2 * Real.pi * z.im / w = -(2 * Real.pi / w * z.im) := by
      ring1
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, he] at h'
    have hK : 1 ≤ Real.exp (2 * Real.pi / w * max A 0) :=
      Real.one_le_exp (mul_nonneg (by positivity) (le_max_right A 0))
    refine h'.trans ?_
    rw [add_mul, mul_assoc c]
    refine le_add_of_nonneg_of_le (by positivity) (mul_le_mul_of_nonneg_left ?_ hc.le)
    exact le_mul_of_one_le_left (Real.exp_pos _).le hK
  · have hK : 1 ≤ Real.exp (2 * Real.pi / w * (max A 0 - z.im)) :=
      Real.one_le_exp (mul_nonneg (by positivity) (sub_nonneg.mpr (h.le.trans (le_max_left A 0))))
    refine (hC z).trans ?_
    rw [add_mul, mul_div_right_comm, mul_assoc (C / _), hKE, mul_assoc c, hKE]
    exact le_add_of_le_of_nonneg (le_mul_of_one_le_right (div_nonneg hC0 hpos.le) hK)
      (mul_nonneg hc.le (Real.exp_pos _).le)

/-- **The Eisenstein series at a cusp is Petersson-orthogonal to the cusp forms** (LMFDB
`specialfunction.poincare`): for `G` of finite index in `SL(2, ℤ)`, `k ≥ 3`, `s = γ_s ∞` a cusp of
width `w` (some `t ∈ G` has `γ_s⁻¹ t γ_s = ±T^w`, and `w` divides the translations of the
`γ_s⁻¹ h γ_s = ±T^b`, `h ∈ G_s`) with `(±1)^k = 1` on `G_s`, and `D` a fundamental domain for the
image of `G` in `PSL(2, ℤ)`, the Petersson product `∫_D conj(E_s) f y^k dμ` of the Poincaré series
`E_s` of index `0` at `s`, the Eisenstein series `Σ_{g ∈ G_s \ G} j(γ_s⁻¹ g, z)^{-k}`, with a cusp
form `f` vanishes. -/
lemma peterssonInner_poincareSeries_zero_eq_zero (hw₀ : 0 < w) (hk : 3 ≤ k) {D : Set ℍ}
    (hD : IsFundamentalDomain (G.map (QuotientGroup.mk' (Subgroup.center SL(2, ℤ)))) D volume)
    (ht : γ⁻¹ * (t : SL(2, ℤ)) * γ = T ^ (w : ℤ) ∨ γ⁻¹ * (t : SL(2, ℤ)) * γ = -T ^ (w : ℤ))
    (hw : ∀ h ∈ cuspStabilizer G γ, (w : ℤ) ∣ (γ⁻¹ * (h : SL(2, ℤ)) * γ) 0 1)
    (hv : ∀ h ∈ cuspStabilizer G γ, ((γ⁻¹ * (h : SL(2, ℤ)) * γ) 1 1 : ℂ) ^ k = 1) :
    peterssonInner k D (poincareSeries γ (1 : G →* Circle) k 0 w) f = 0 := by
  have hvt : ((γ⁻¹ * (t : SL(2, ℤ)) * γ) 1 1 : ℂ) ^ k = 1 :=
    hv t (mem_cuspStabilizer_of_eq_T_zpow γ w ht)
  have hF : ⇑f ∣[k] (t : SL(2, ℤ)) = ((γ⁻¹ * (t : SL(2, ℤ)) * γ) 1 1 : ℂ) ^ k • ⇑f :=
    slash_eq_smul_of_pow_eq_one γ f hvt
  have hFhol : MDiff (⇑f ∣[k] γ) := mdifferentiable_slash γ f
  have hFzero : IsZeroAtImInfty (⇑f ∣[k] γ) := CuspFormClass.zero_at_infty_slash f γ
  rcases exists_norm_slash_le_mul_exp γ f hw₀ ht hvt with ⟨C₁, C₂, hC⟩
  have hint : IntegrableOn (petersson k (fun _ ↦ 1) (⇑f ∣[k] γ)) {z : ℍ | z.re ∈ Ico 0 (w : ℝ)} :=
    integrableOn_petersson_one_re_mem_Ico hw₀ hk hFhol.continuous hC
  have hexp :
      (fun u : ℍ ↦ Complex.exp (2 * Real.pi * Complex.I * ((0 : ℤ) / w) * u)) = fun _ ↦ 1 := by
    simp
  rw [peterssonInner_def, setIntegral_petersson_poincareSeries_psl γ 1 k 0 w hD
    (isFundamentalDomain_smul_re_mem_Ico_psl γ w hw₀ hw ht) hw (fun h hh ↦ (hv h hh).symm ▸ rfl)
    (fun g ↦ (slash_coe_eq f g).trans (one_smul ℂ _).symm)
    ((integrableOn_smul_set_petersson_poincareTerm_one_iff γ 1 k 0 w).mpr (hexp ▸ hint)),
    setIntegral_smul_set_petersson_poincareTerm_one, hexp]
  exact setIntegral_petersson_one_eq_zero hw₀ (hasSum_qExpansion_slash γ hw₀ hF ht hFhol hFzero)
    (qExpansion_slash_coeff_zero γ hw₀ hF ht hFhol hFzero) hint

end ModularForm
