import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Maass.GreenIdentity
import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Maass.WeightSpace
import LeanBridge.ForMathlib.NumberTheory.ModularForms.GrowthCondition
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.InnerProductSpace.Laplacian.MeanValueInequality

/-!
# The growth of Maass forms at the cusps

A Maass form `F` of weight `k ∈ ℝ` and eigenvalue `λ` on a subgroup `Γ` of `SL(2, ℤ)` is
square-integrable on `Γ \ ℍ` by definition. This restricts its growth at the cusps (LMFDB
`mf.growth_condition`): `F(σz) = O(√y)` as `y = Im z → ∞`, uniformly in `Re z`, for every
`σ ∈ SL(2, ℤ)`. So `F` has moderate growth at every cusp moved to `∞`, the condition
`UpperHalfPlane.IsModerateGrowthAtImInfty` that characterises the modular forms among the
holomorphic functions with the same transformation law. The group `Γ` need not have finite index.

The proof has three steps.

* The equation `(Δ_k + λ) f = 0` gives the differential inequality
  `Δ|f|² ≥ -(k²/2 + 2|λ|) |f|² / y²` for the Euclidean Laplacian `Δ`, since the term of `Δ_k` with
  the first derivative `∂f/∂x` is absorbed by the term `2 |∂f/∂x|²` of `Δ|f|²`.
* Tau Ceti's mean value inequality for such functions, on a Euclidean disc around `z` whose radius
  is a multiple of `y` and which lies in the hyperbolic disc `B(z, 1)`, gives
  `|f(z)|² ≤ 125 (k² + 4|λ| + 1)² ∫_{B(z, 1)} |f|² dx dy / y²`.
* For `y ≥ 3`, the disc `B(σz, 1) = σ B(z, 1)` is covered by at most `5y` of the translates `σ Tⁿ 𝒟`
  of the fundamental domain `𝒟` of `SL(2, ℤ)`. As `|f|` is `Γ`-invariant, the integral of `|f|²`
  over each of them is at most the integral over a fundamental domain of `Γ`.

## Main results

* `UpperHalfPlane.neg_mul_norm_sq_le_laplacian_norm_sq`: the differential inequality for `|f|²`.
* `UpperHalfPlane.norm_sq_le_mul_setIntegral_ball`: the mean value inequality for `|f|²`.
* `UpperHalfPlane.setLIntegral_ball_smul_le`: the integral of a nonnegative `Γ`-invariant function
  over `B(σz, 1)` is at most `5y` times its integral over a fundamental domain of `Γ`.
* `UpperHalfPlane.IsMaassFormOfWeight.norm_sq_smul_le`: an explicit bound for `|f(σz)|²`.
* `UpperHalfPlane.IsMaassFormOfWeight.isBigO_smul`: `f(σz) = O(√y)` for `σ ∈ SL(2, ℤ)`.
* `UpperHalfPlane.IsMaassFormOfWeight.isModerateGrowthAtImInfty_smul`: `f(gz)` has moderate growth
  at `i∞` for every `g ∈ GL(2, ℝ)` that moves `∞` to a cusp of `Γ`.
* `UpperHalfPlane.isModerateGrowthAtImInfty_smul_of_mem_maassSpaceOfWeight` (LMFDB
  `mf.growth_condition`): the same for the functions of the space of Maass forms.
* `UpperHalfPlane.isModerateGrowthAtImInfty_smul_of_mem_maassSpace` (LMFDB `mf.growth_condition`):
  the same for the Maass forms of weight `0` on `Γ₀(N)` with a character.
-/

open Matrix hiding zpow_neg

open Laplacian MeasureTheory Metric ModularGroup SpecialLinearGroup

open scoped ContDiff ENNReal MatrixGroups Pointwise

namespace UpperHalfPlane

variable {f : ℂ → ℂ} {F : ℍ → ℂ} {k r : ℝ} {eigenvalue w : ℂ} {z : ℍ} {Γ : Subgroup SL(2, ℤ)}
  {𝒢 : Subgroup (GL (Fin 2) ℝ)} {v : 𝒢 → Circle} {D : Set ℍ} {φ : ℍ → ℝ≥0∞} {c : OnePoint ℝ}
  {g : GL (Fin 2) ℝ} {N : ℕ} {χ : DirichletCharacter ℂ N} (σ : SL(2, ℤ))

/-- **The differential inequality for the square of a Maass form**: if `(Δ_k + λ) f = 0` at
`w = x + iy`, then `Δ|f|² ≥ -(k²/2 + 2|λ|) |f|² / y²` there, for the Euclidean Laplacian `Δ`. -/
lemma neg_mul_norm_sq_le_laplacian_norm_sq (hf : ContDiffAt ℝ 2 f w) (hw : 0 < w.im)
    (h : maassLaplacian k f w + eigenvalue * f w = 0) :
    -((k ^ 2 / 2 + 2 * ‖eigenvalue‖) / w.im ^ 2 * ‖f w‖ ^ 2) ≤ Δ (fun u ↦ ‖f u‖ ^ 2) w := by
  have hw0 : (w.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hw.ne'
  have h1 : Δ f w = Complex.I * (k / w.im) * fderiv ℝ f w 1 - eigenvalue / w.im ^ 2 * f w := by
    rw [maassLaplacian, hyperbolicLaplacian_eq_mul_laplacian hf] at h
    push_cast at h
    field_simp
    linear_combination h
  have h2 : ‖Δ f w‖ ≤ |k| / w.im * ‖fderiv ℝ f w 1‖ + ‖eigenvalue‖ / w.im ^ 2 * ‖f w‖ := by
    rw [h1]
    refine (norm_sub_le _ _).trans_eq ?_
    simp [abs_of_pos hw]
  have h3 : -(‖f w‖ * ‖Δ f w‖) ≤ inner ℝ (f w) (Δ f w) :=
    neg_le_of_abs_le (abs_real_inner_le_norm _ _)
  have h4 :
      ‖f w‖ * ‖Δ f w‖ ≤ ‖f w‖ * (|k| / w.im * ‖fderiv ℝ f w 1‖ + ‖eigenvalue‖ / w.im ^ 2 * ‖f w‖) :=
    mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
  have h5 : (k ^ 2 / 2 + 2 * ‖eigenvalue‖) / w.im ^ 2 = (|k| / w.im) ^ 2 / 2 +
      2 * (‖eigenvalue‖ / w.im ^ 2) := by
    rw [div_pow, sq_abs]
    ring1
  rw [hf.laplacian_norm_sq Complex.orthonormalBasisOneI, h5]
  simp only [Fin.sum_univ_two, Complex.coe_orthonormalBasisOneI, cons_val_zero, cons_val_one]
  nlinarith [sq_nonneg (‖fderiv ℝ f w 1‖ - |k| / w.im * ‖f w‖ / 2)]

lemma im_mem_Icc_of_mem_closedBall (hr : r ≤ z.im / 4) (hw : w ∈ closedBall (z : ℂ) r) :
    w.im ∈ Set.Icc (3 / 4 * z.im) (5 / 4 * z.im) := by
  have h : |(w - z).im| ≤ r := (Complex.abs_im_le_norm _).trans (mem_closedBall_iff_norm.mp hw)
  rw [Complex.sub_im, coe_im, abs_le] at h
  constructor <;> linarith

lemma closedBall_coe_subset (hr : r ≤ z.im / 4) : closedBall (z : ℂ) r ⊆ {w | 0 < w.im} :=
  fun _ hw ↦ (mul_pos (by norm_num) z.im_pos).trans_le (im_mem_Icc_of_mem_closedBall hr hw).1

lemma setLIntegral_ball_coe_le (ψ : ℂ → ℝ≥0∞) (hr : r ≤ z.im / 4) :
    ∫⁻ u in ball (z : ℂ) r, ψ u ≤ ENNReal.ofReal ((5 / 4 * z.im) ^ 2) * ∫⁻ w in ball z 1, ψ w := by
  have hpos : ball (z : ℂ) r ⊆ {w | 0 < w.im} :=
    ball_subset_closedBall.trans (closedBall_coe_subset hr)
  rw [← lintegral_indicator (measurableSet_ball (x := z)), lintegral_eq_setLIntegral_inv_im_sq_mul,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (setLIntegral_mono' measurableSet_ball fun u hu ↦ ?_).trans (lintegral_mono_set hpos)
  have him : u.im ∈ Set.Icc (3 / 4 * z.im) (5 / 4 * z.im) :=
    im_mem_Icc_of_mem_closedBall hr (ball_subset_closedBall hu)
  let w : ℍ := ⟨u, hpos hu⟩
  have hw : ofComplex u = w := ofComplex_apply_of_im_pos (hpos hu)
  have hwz : dist w z < 1 := by
    have h1 : z.im / 2 ≤ √(w.im * z.im) := by
      refine Real.le_sqrt_of_sq_le ?_
      have h2 : 3 / 4 * z.im ≤ w.im := him.1
      nlinarith [z.im_pos]
    refine (dist_le_dist_coe_div_sqrt w z).trans_lt ?_
    have h3 : dist (w : ℂ) z < z.im / 4 := (mem_ball.mp hu).trans_le hr
    rw [div_lt_one (by linarith [z.im_pos])]
    linarith [z.im_pos]
  rw [hw, Set.indicator_of_mem (mem_ball.mpr hwz), ← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity)]
  refine le_mul_of_one_le_left zero_le (ENNReal.one_le_ofReal.mpr ?_)
  rw [← div_eq_mul_inv, one_le_div (pow_pos (hpos hu) 2)]
  exact pow_le_pow_left₀ (hpos hu).le him.2 2

lemma integrableOn_norm_sq_ball (hf : ContinuousOn f {w | 0 < w.im}) :
    IntegrableOn (fun w : ℍ ↦ ‖f w‖ ^ 2) (ball z r) :=
  ((hf.comp_continuous continuous_coe im_pos).norm.pow 2).continuousOn.integrableOn_compact
    (isCompact_closedBall z r) |>.mono_set ball_subset_closedBall

lemma setIntegral_ball_coe_le (hf : ContinuousOn f {w | 0 < w.im}) (hr : r ≤ z.im / 4) :
    ∫ u in ball (z : ℂ) r, ‖f u‖ ^ 2 ≤ (5 / 4 * z.im) ^ 2 * ∫ w in ball z 1, ‖f w‖ ^ 2 := by
  have h1 : IntegrableOn (fun u ↦ ‖f u‖ ^ 2) (ball (z : ℂ) r) :=
    (((hf.mono (closedBall_coe_subset hr)).norm.pow 2).integrableOn_compact
      (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), ENNReal.ofReal_mul (by positivity),
    ofReal_integral_eq_lintegral_ofReal h1 (.of_forall fun _ ↦ by positivity),
    ofReal_integral_eq_lintegral_ofReal (integrableOn_norm_sq_ball hf)
      (.of_forall fun _ ↦ by positivity)]
  exact setLIntegral_ball_coe_le (fun u ↦ ENNReal.ofReal (‖f u‖ ^ 2)) hr

/-- **The mean value inequality for Maass forms**: if `f` is smooth on `ℍ` and `(Δ_k + λ) f = 0`,
then `|f(z)|² ≤ 125 (k² + 4|λ| + 1)² ∫_{B(z, 1)} |f|² dx dy / y²` for every `z ∈ ℍ`, where `B(z, 1)`
is the hyperbolic disc of radius `1` around `z`. No transformation law is needed. -/
lemma norm_sq_le_mul_setIntegral_ball (hf : ContDiffOn ℝ ∞ f {w | 0 < w.im})
    (h : ∀ w : ℂ, 0 < w.im → maassLaplacian k f w + eigenvalue * f w = 0) :
    ‖f z‖ ^ 2 ≤ 125 * (k ^ 2 + 4 * ‖eigenvalue‖ + 1) ^ 2 * ∫ w in ball z 1, ‖f w‖ ^ 2 := by
  set C : ℝ := k ^ 2 + 4 * ‖eigenvalue‖ + 1
  have hC : 1 ≤ C := le_add_of_nonneg_left (by positivity)
  have hC0 : 0 < C := one_pos.trans_le hC
  let r : ℝ := z.im / (4 * C)
  have hr0 : 0 < r := by positivity
  have hrC : z.im = 4 * C * r := (mul_div_cancel₀ _ (by positivity)).symm
  have hr : r ≤ z.im / 4 := div_le_div_of_nonneg_left z.im_pos.le (by norm_num) (by linarith)
  have hvol (a : ℂ) {s : ℝ} (hs : 0 ≤ s) : volume.real (ball a s) = s ^ 2 * Real.pi := by
    simp [measureReal_def, hs]
  have hsub : ball (z : ℂ) r ⊆ {w | 0 < w.im} :=
    ball_subset_closedBall.trans (closedBall_coe_subset hr)
  have key : volume.real (ball (z : ℂ) r) * ‖f z‖ ^ 2 ≤ 15 * ∫ u in ball (z : ℂ) r, ‖f u‖ ^ 2 := by
    refine TauCeti.mul_le_fifteen_mul_setIntegral_ball_of_neg_mul_le_laplacian (A := C / z.im ^ 2)
      Complex.finrank_real_complex (((hf.of_le (by simp)).mono hsub).norm_sq ℝ)
      ((hf.continuousOn.mono (closedBall_coe_subset hr)).norm.pow 2) (fun _ _ ↦ by positivity)
      (fun u hu ↦ ?_) ?_
    · refine (neg_le_neg <| mul_le_mul_of_nonneg_right ?_ (by positivity)).trans
        (neg_mul_norm_sq_le_laplacian_norm_sq (contDiffAt_two_of_contDiffOn hf (hsub hu)) (hsub hu)
          (h u (hsub hu)))
      have h1 : 3 / 4 * z.im ≤ u.im :=
        (im_mem_Icc_of_mem_closedBall hr (ball_subset_closedBall hu)).1
      rw [div_le_div_iff₀ (pow_pos (hsub hu) 2) (by positivity)]
      have h2 : (3 / 4 * z.im) ^ 2 ≤ u.im ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
      nlinarith
    · have h1 : 16 * (C / z.im ^ 2) * (r ^ 2 * Real.pi) = C⁻¹ * Real.pi := by
        rw [hrC]
        field_simp
        ring1
      rw [hvol _ hr0.le, hvol _ zero_le_one, h1, one_pow]
      exact mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hC) Real.pi_pos.le
  have h1 : ∫ u in ball (z : ℂ) r, ‖f u‖ ^ 2 ≤ (5 / 4 * z.im) ^ 2 * ∫ w in ball z 1, ‖f w‖ ^ 2 :=
    setIntegral_ball_coe_le hf.continuousOn hr
  have h2 : r ^ 2 * 3 * ‖f z‖ ^ 2 ≤ r ^ 2 * Real.pi * ‖f z‖ ^ 2 := by
    gcongr
    exact Real.pi_gt_three.le
  have h3 : 0 < r ^ 2 * 3 := by positivity
  refine le_of_mul_le_mul_left ?_ h3
  rw [hvol _ hr0.le] at key
  rw [hrC] at h1
  linarith

lemma setLIntegral_smul_fdHalfOpen_le
    (hD : IsFundamentalDomain ((Γ.map (mapGL ℝ)).map ProjGenLinGroup.mk) D)
    (hφ : ∀ γ ∈ Γ, ∀ w : ℍ, φ (γ • w) = φ w) : ∫⁻ w in σ • fdHalfOpen, φ w ≤ ∫⁻ w in D, φ w := by
  rw [← pslMk_smul_set]
  refine (isFundamentalDomain_map_mk_iff.mp hD).setLIntegral_le_of_pairwise_aedisjoint
    (isFundamentalDomain_fdHalfOpen.nullMeasurableSet_smul _) (fun g g' h ↦ ?_) ?_
  · have h1 :
        AEDisjoint volume ((g * σ : PSL(2, ℤ)) • fdHalfOpen) ((g' * σ : PSL(2, ℤ)) • fdHalfOpen) :=
      isFundamentalDomain_fdHalfOpen.aedisjoint fun h0 ↦ h (Subtype.ext (mul_right_cancel h0))
    rw [mul_smul, mul_smul] at h1
    exact h1
  · rintro ⟨_, γ, hγ, rfl⟩ w
    exact hφ γ hγ w

lemma ball_smul_subset_iUnion (hz : 3 ≤ z.im) : ball (σ • z) 1 ⊆
    ⋃ n : Finset.Icc ⌈z.re - 2 * z.im - 1 / 2⌉ ⌊z.re + 2 * z.im + 1 / 2⌋,
      (σ * T ^ (n : ℤ)) • fdHalfOpen := by
  rw [← Metric.smul_ball]
  rintro _ ⟨w, hw, rfl⟩
  have hexp : Real.exp (dist w z) < 3 :=
    (Real.exp_lt_exp.mpr (mem_ball.mp hw)).trans Real.exp_one_lt_three
  have him : 1 < w.im := by
    have h1 : z.im ≤ w.im * Real.exp (dist w z) := dist_comm w z ▸ im_le_im_mul_exp_dist z w
    nlinarith [w.im_pos]
  have hre : |w.re - z.re| < 2 * z.im := by
    have h1 : |((w : ℂ) - z).re| ≤ dist (w : ℂ) z :=
      (Complex.abs_re_le_norm _).trans_eq (dist_eq_norm _ _).symm
    rw [Complex.sub_re, coe_re, coe_re] at h1
    have h2 : dist (w : ℂ) z ≤ z.im * (Real.exp (dist w z) - 1) := dist_coe_le w z
    nlinarith [z.im_pos]
  rw [abs_lt] at hre
  refine Set.mem_iUnion.mpr ⟨⟨⌊w.re + 1 / 2⌋, Finset.mem_Icc.mpr ⟨Int.le_floor.mpr ?_,
    Int.floor_le_floor (by linarith)⟩⟩, ?_⟩
  · linarith [Int.ceil_lt_add_one (z.re - 2 * z.im - 1 / 2)]
  · rw [mul_smul]
    refine Set.smul_mem_smul_set (Set.mem_smul_set_iff_inv_smul_mem.mpr ?_)
    have h1 : 1 < Complex.normSq ↑(T ^ (-⌊w.re + 1 / 2⌋) • w) := by
      rw [Complex.normSq_apply, coe_re, coe_im, im_T_zpow_smul]
      nlinarith [mul_self_nonneg (T ^ (-⌊w.re + 1 / 2⌋) • w).re]
    rw [← zpow_neg, mem_fdHalfOpen, re_T_zpow_smul]
    push_cast
    have h2 : (⌊w.re + 1 / 2⌋ : ℝ) ≤ w.re + 1 / 2 := Int.floor_le _
    have h3 : w.re + 1 / 2 < ⌊w.re + 1 / 2⌋ + 1 := Int.lt_floor_add_one _
    rcases le_or_gt (w.re + -⌊w.re + 1 / 2⌋) 0 with h4 | h4
    · exact .inl ⟨by linarith, h4, h1.le⟩
    · exact .inr ⟨h4, by linarith, h1⟩

/-- **Integrals of invariant functions over discs high up in a cusp**: let `φ : ℍ → [0, ∞]` be
invariant under a subgroup `Γ` of `SL(2, ℤ)`. For `σ ∈ SL(2, ℤ)` and `y = Im z ≥ 3`, the integral of
`φ` over the hyperbolic disc `B(σz, 1)` is at most `5y` times its integral over a fundamental domain
of `Γ`. -/
lemma setLIntegral_ball_smul_le
    (hD : IsFundamentalDomain ((Γ.map (mapGL ℝ)).map ProjGenLinGroup.mk) D)
    (hφ : ∀ γ ∈ Γ, ∀ w : ℍ, φ (γ • w) = φ w) (hz : 3 ≤ z.im) :
    ∫⁻ w in ball (σ • z) 1, φ w ≤ ENNReal.ofReal (5 * z.im) * ∫⁻ w in D, φ w := by
  let s : Finset ℤ := Finset.Icc ⌈z.re - 2 * z.im - 1 / 2⌉ ⌊z.re + 2 * z.im + 1 / 2⌋
  have hs : (s.card : ℝ) ≤ 5 * z.im := by
    rw [Int.card_Icc, ← Int.cast_natCast, Int.ofNat_toNat, Int.cast_max, Int.cast_zero]
    refine max_le ?_ (by positivity)
    push_cast
    linarith [Int.floor_le (z.re + 2 * z.im + 1 / 2), Int.le_ceil (z.re - 2 * z.im - 1 / 2)]
  refine (lintegral_mono_set (ball_smul_subset_iUnion σ hz)).trans <|
    (lintegral_iUnion_le _ _).trans ?_
  rw [tsum_fintype]
  refine (Finset.sum_le_card_nsmul _ _ _ fun (n : s) _ ↦
    setLIntegral_smul_fdHalfOpen_le (σ * T ^ (n : ℤ)) hD hφ).trans ?_
  rw [Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, ← ENNReal.ofReal_natCast]
  gcongr

/-- **An explicit bound for a Maass form high up in a cusp**: for a Maass form `f` of weight `k` and
eigenvalue `λ` on a subgroup `𝒢` of `SL(2, ℤ)`, `σ ∈ SL(2, ℤ)` and `y = Im z ≥ 3`,
`|f(σz)|² ≤ (25 (k² + 4|λ| + 1))² y ‖f‖²`, where `‖f‖²` is the integral of `|f|²` over a fundamental
domain of `𝒢`. -/
lemma IsMaassFormOfWeight.norm_sq_smul_le (hf : IsMaassFormOfWeight 𝒢 k f eigenvalue v)
    (h𝒢 : 𝒢 ≤ 𝒮ℒ) (hD : IsFundamentalDomain (𝒢.map ProjGenLinGroup.mk) D) (hz : 3 ≤ z.im) :
    ‖f ↑(σ • z)‖ ^ 2 ≤ (25 * (k ^ 2 + 4 * ‖eigenvalue‖ + 1)) ^ 2 * z.im * ∫ w in D, ‖f w‖ ^ 2 := by
  have h𝒢' : Countable 𝒢 := (Subgroup.inclusion_injective h𝒢).countable
  have h1 : ∫ w in ball (σ • z) 1, ‖f w‖ ^ 2 ≤ 5 * z.im * ∫ w in D, ‖f w‖ ^ 2 := by
    rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), ENNReal.ofReal_mul (by positivity),
      ofReal_integral_eq_lintegral_ofReal (integrableOn_norm_sq_ball hf.1.continuousOn)
        (.of_forall fun _ ↦ by positivity),
      ofReal_integral_eq_lintegral_ofReal (hf.integrableOn hD) (.of_forall fun _ ↦ by positivity)]
    rw [← Subgroup.map_comap_eq_self h𝒢] at hD
    exact setLIntegral_ball_smul_le σ hD (fun γ hγ w ↦ congrArg (ENNReal.ofReal <| · ^ 2) <|
      hf.norm_smul ⟨_, hγ⟩ w) hz
  refine (norm_sq_le_mul_setIntegral_ball hf.1 hf.2.2.2).trans <|
    (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq ?_
  ring1

/-- **A Maass form is `O(√y)` at every cusp**: for a Maass form `f` of weight `k ∈ ℝ` on a subgroup
`𝒢` of `SL(2, ℤ)` and `σ ∈ SL(2, ℤ)`, `f(σz) = O(√y)` as `y = Im z → ∞`, uniformly in `Re z`. -/
lemma IsMaassFormOfWeight.isBigO_smul (hf : IsMaassFormOfWeight 𝒢 k f eigenvalue v) (h𝒢 : 𝒢 ≤ 𝒮ℒ) :
    (fun z : ℍ ↦ f ↑(σ • z)) =O[atImInfty] fun z ↦ z.im ^ (1 / 2 : ℝ) := by
  rcases hf.2.1 with ⟨D, hD, -⟩
  have hE : √(∫ w in D, ‖f w‖ ^ 2) ^ 2 = ∫ w in D, ‖f w‖ ^ 2 := Real.sq_sqrt (by positivity)
  refine .of_bound (25 * (k ^ 2 + 4 * ‖eigenvalue‖ + 1) * √(∫ w in D, ‖f w‖ ^ 2)) ?_
  filter_upwards [Filter.tendsto_comap.eventually (Filter.eventually_ge_atTop 3)] with z hz
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp <|
    (hf.norm_sq_smul_le σ h𝒢 hD hz).trans_eq ?_
  rw [← Real.sqrt_eq_rpow, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  simp only [mul_pow, hE, Real.sq_sqrt z.im_pos.le]
  ring1

/-- **Maass forms have moderate growth at the cusps**: for a Maass form `f` of weight `k ∈ ℝ` on a
subgroup `𝒢` of `SL(2, ℤ)`, a cusp `c` of `𝒢` and `g ∈ GL(2, ℝ)` with `g ∞ = c`, the function
`z ↦ f(gz)` has moderate growth at `i∞`. -/
lemma IsMaassFormOfWeight.isModerateGrowthAtImInfty_smul
    (hf : IsMaassFormOfWeight 𝒢 k f eigenvalue v) (h𝒢 : 𝒢 ≤ 𝒮ℒ) (hc : IsCusp c 𝒢)
    (hg : g • OnePoint.infty = c) : IsModerateGrowthAtImInfty fun z : ℍ ↦ f ↑(g • z) := by
  rcases isCusp_SL2Z_iff'.mp (hc.mono h𝒢) with ⟨σ, hσ⟩
  let h : GL (Fin 2) ℝ := (mapGL ℝ σ)⁻¹ * g
  have h0 : h 1 0 = 0 := by
    rw [← OnePoint.smul_infty_eq_self_iff, mul_smul, hg, hσ, inv_smul_smul]
  have him (z : ℍ) : (h • z).im = |h.det.val| / Complex.normSq (h 1 1) * z.im := by
    rw [im_smul_eq_div_normSq, denom, h0, Complex.ofReal_zero, zero_mul, zero_add]
    ring1
  refine ⟨1 / 2, ((hf.isBigO_smul σ h𝒢).comp_tendsto (tendsto_smul_atImInfty h0)).congr_left
    (fun z ↦ ?_) |>.trans <| (Asymptotics.isBigO_const_mul_self
      ((|h.det.val| / Complex.normSq (h 1 1)) ^ (1 / 2 : ℝ)) _ _).congr_left fun z ↦ ?_⟩
  · have hz : mapGL ℝ σ • h • z = g • z := by
      rw [smul_smul, mul_inv_cancel_left]
    rw [← hz]
    rfl
  · rw [← Real.mul_rpow (div_nonneg (abs_nonneg _) (Complex.normSq_nonneg _)) z.im_pos.le, ← him]
    rfl

variable [Countable 𝒢] [HasFundamentalDomain (𝒢.map ProjGenLinGroup.mk) ℍ] in
/-- **The growth condition of Maass forms** (LMFDB `mf.growth_condition`): a Maass form `F` of
weight `k ∈ ℝ`, multiplier `v` and eigenvalue `λ` on a subgroup `𝒢` of `SL(2, ℤ)`, such as
`SL(2, ℤ)` itself, has moderate growth at the cusps of `𝒢`: if `g ∈ GL(2, ℝ)` moves `∞` to a cusp of
`𝒢`, then `F(gz) = O(y^a)` as `y = Im z → ∞`, for some real `a`. It follows from the
square-integrability of `F` on `𝒢 \ ℍ`. For `g ∈ SL(2, ℤ)`, `a = 1/2` will do
(`IsMaassFormOfWeight.isBigO_smul`). -/
lemma isModerateGrowthAtImInfty_smul_of_mem_maassSpaceOfWeight
    (hF : F ∈ maassSpaceOfWeight 𝒢 k v eigenvalue) (h𝒢 : 𝒢 ≤ 𝒮ℒ) (hc : IsCusp c 𝒢)
    (hg : g • OnePoint.infty = c) : IsModerateGrowthAtImInfty fun z ↦ F (g • z) := by
  simpa using IsMaassFormOfWeight.isModerateGrowthAtImInfty_smul hF h𝒢 hc hg

/-- **The growth condition of Maass forms of weight `0`** (LMFDB `mf.growth_condition`): a Maass
form `F` of weight `0` and character `χ` on `Γ₀(N)` has moderate growth at every cusp: for every
`σ ∈ SL(2, ℤ)`, such as `σ = 1` for the cusp `∞`, `F(σz) = O(y^a)` as `y = Im z → ∞`, for some real
`a`. -/
lemma isModerateGrowthAtImInfty_smul_of_mem_maassSpace (hF : F ∈ maassSpace N χ eigenvalue) :
    IsModerateGrowthAtImInfty fun z ↦ F (σ • z) := by
  have h : IsMaassFormOfWeight _ 0 (F ∘ ofComplex) eigenvalue _ :=
    (isMaassFormOfWeight_zero_nebentypusMultiplier_iff χ).mpr hF
  exact ⟨1 / 2, by simpa using h.isBigO_smul σ (Subgroup.map_le_range _ _)⟩

end UpperHalfPlane
