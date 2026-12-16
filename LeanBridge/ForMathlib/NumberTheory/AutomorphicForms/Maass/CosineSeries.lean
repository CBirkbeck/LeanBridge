import LeanBridge.ForMathlib.Analysis.SpecialFunctions.BesselKRecurrence
import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Maass.FourierExpansion
import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Maass.HolomorphicSlashConvention
import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Maass.Newform
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.OperatorNorm
import TauCeti.Analysis.SpecialFunctions.Bessel.PositiveAxisK

/-!
# Smoothness and the Laplace equation of Fourier–Bessel series

A function `f(x + iy) = ∑_{n ≥ 1} c(n) √y K_{iR}(2πny) cos(2πnx)` on the upper half-plane
(`UpperHalfPlane.HasMaassCosineExpansion`), or `∑_{n ≥ 1} c(n) √y K_{iR}(2πny) sin(2πnx)`
(`UpperHalfPlane.HasMaassSineExpansion`), whose coefficients `c(n)` grow at most like a power of
`n`, is smooth and satisfies `(Δ + 1/4 + R²) f = 0`, where `Δ = y² (∂²/∂x² + ∂²/∂y²)` is the
hyperbolic Laplacian. The partial derivatives of a series `∑ b(n) K_ν(2πny) cos(2πnx + φ)` are
series of the same kind, by the recurrence `2 K_ν' = -(K_{ν-1} + K_{ν+1})`, so such a series is
smooth, and the recurrence `x (K_{ν-1}(x) - K_{ν+1}(x)) = -2ν K_ν(x)` gives its Laplace equation.
For real `R` and `c(n) = O(n^k)` the function is `O(y^{-(k+2)})` on the whole upper half-plane.

## Main results

* `UpperHalfPlane.hyperbolicLaplacian_sqrt_im_mul`: `Δ(√y S) = √y (ΔS + y ∂S/∂y - S/4)`.
* `UpperHalfPlane.HasMaassCosineExpansion.norm_le`: the growth of a cosine series.
* `UpperHalfPlane.HasMaassCosineExpansion.contDiffOn`,
  `UpperHalfPlane.HasMaassSineExpansion.contDiffOn`: a cosine or sine series with coefficients of
  polynomial growth is smooth.
* `UpperHalfPlane.HasMaassCosineExpansion.hyperbolicLaplacian_add_mul_eq_zero`,
  `UpperHalfPlane.HasMaassSineExpansion.hyperbolicLaplacian_add_mul_eq_zero`: its Laplace equation.

## References

* NIST Digital Library of Mathematical Functions, §10.29, recurrence relations and derivatives of
  the modified Bessel functions.
-/

open Complex Filter MeasureTheory Set

open scoped ContDiff Real Topology

namespace UpperHalfPlane

variable {f : ℂ → ℂ} {R ν : ℂ} {C ε φ : ℝ} {c b : ℕ+ → ℂ} {k : ℕ} {z : ℂ}

variable (ν φ b z) in
/-- The series `∑_{n ≥ 1} b(n) K_ν(2πny) cos(2πnx + φ)` at `z = x + iy`. Its partial derivatives are
series of the same kind, with other values of `ν`, `φ` and `b`. -/
private noncomputable def besselSeries : ℂ :=
  ∑' n : ℕ+, b n * ν.besselK (2 * π * n * z.im) * Real.cos (2 * π * n * z.re + φ)

private lemma norm_two_pi_mul_mul_le (hb : ∀ n : ℕ+, ‖b n‖ ≤ C * n ^ k) (n : ℕ+) :
    ‖2 * π * n * b n‖ ≤ 2 * π * C * n ^ (k + 1) := by
  rw [norm_mul]
  refine (mul_le_mul_of_nonneg_left (hb n) (norm_nonneg _)).trans_eq ?_
  simp
  ring1

variable (ν C ε k) in
/-- The summable bound `C e^{2πε} D n^k e^{-2πεn}` of `b(n) K_ν(2πny)` for `y ≥ ε` when
`‖b(n)‖ ≤ C n^k`, where `2D` is the integral of the norm of the integrand of `K_ν(2πε)`. -/
private noncomputable def besselKBound (n : ℕ+) : ℝ :=
  C * rexp (2 * π * ε) * (2⁻¹ * ∫ t in Ioi 0, ‖ν.besselKIntegrand (2 * π * ε) t‖) *
    ((n : ℕ) ^ k * rexp (-(2 * π * ε) * (n : ℕ)))

variable (ν C k) in
private lemma summable_besselKBound (hε : 0 < ε) : Summable (besselKBound ν C ε k) :=
  ((Real.summable_pow_mul_exp_neg_nat_mul k (mul_pos Real.two_pi_pos hε)).comp_injective
    PNat.coe_injective).mul_left _

private lemma norm_mul_besselK_le_besselKBound (hb : ∀ n : ℕ+, ‖b n‖ ≤ C * n ^ k) (hε : 0 < ε)
    (n : ℕ+) {y : ℝ} (hy : ε ≤ y) :
    ‖b n * ν.besselK (2 * π * n * y)‖ ≤ besselKBound ν C ε k n := by
  have hε' : 0 < 2 * π * ε :=
    mul_pos Real.two_pi_pos hε
  have hD : 0 ≤ 2⁻¹ * ∫ t in Ioi 0, ‖ν.besselKIntegrand (2 * π * ε) t‖ :=
    mul_nonneg (by norm_num) (setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ norm_nonneg _)
  have hn : (1 : ℝ) ≤ n :=
    Nat.one_le_cast.mpr n.pos
  have hle : 2 * π * ε * n ≤ 2 * π * n * y := by
    nlinarith [mul_le_mul_of_nonneg_left hy (mul_nonneg Real.two_pi_pos.le n.val.cast_nonneg)]
  have hK : ‖ν.besselK (2 * π * n * y)‖ ≤ rexp (2 * π * ε) * rexp (-(2 * π * ε) * n) *
      (2⁻¹ * ∫ t in Ioi 0, ‖ν.besselKIntegrand (2 * π * ε) t‖) := by
    refine (norm_besselK_le_of_le ν hε' (by nlinarith)).trans (mul_le_mul_of_nonneg_right ?_ hD)
    rw [← Real.exp_add, Real.exp_le_exp]
    linarith
  rw [norm_mul, besselKBound]
  refine (mul_le_mul (hb n) hK (norm_nonneg _) ((norm_nonneg _).trans (hb n))).trans_eq ?_
  ring1

private lemma hasSum_besselSeries (hb : ∀ n : ℕ+, ‖b n‖ ≤ C * n ^ k) (hz : 0 < z.im) :
    HasSum (fun n : ℕ+ ↦ b n * ν.besselK (2 * π * n * z.im) * Real.cos (2 * π * n * z.re + φ))
      (besselSeries ν φ b z) := by
  refine (Summable.of_norm_bounded (summable_besselKBound ν C k hz) fun n ↦ ?_).hasSum
  rw [norm_mul, norm_real]
  exact (mul_le_of_le_one_right (norm_nonneg _) (Real.abs_cos_le_one _)).trans
    (norm_mul_besselK_le_besselKBound hb hz n le_rfl)

private lemma hasFDerivAt_mul_im_re {g h : ℝ → ℂ} {g' h' : ℂ} (hg : HasDerivAt g g' z.im)
    (hh : HasDerivAt h h' z.re) : HasFDerivAt (fun w : ℂ ↦ g w.im * h w.re)
      (reCLM.smulRight (g z.im * h') + imCLM.smulRight (g' * h z.re)) z := by
  refine ((hg.hasFDerivAt.comp z imCLM.hasFDerivAt).mul
    (hh.hasFDerivAt.comp z reCLM.hasFDerivAt)).congr_fderiv ?_
  ext v
  simp
  ring1

private lemma hasFDerivAt_besselSeries (hb : ∀ n : ℕ+, ‖b n‖ ≤ C * n ^ k) (hz : 0 < z.im) :
    HasFDerivAt (besselSeries ν φ b)
      (reCLM.smulRight (besselSeries ν (φ + π / 2) (fun n ↦ 2 * π * n * b n) z) +
        imCLM.smulRight (-1 / 2 * (besselSeries (ν - 1) φ (fun n ↦ 2 * π * n * b n) z +
          besselSeries (ν + 1) φ (fun n ↦ 2 * π * n * b n) z))) z := by
  have hb' : ∀ n : ℕ+, ‖2 * π * n * b n‖ ≤ 2 * π * C * n ^ (k + 1) :=
    norm_two_pi_mul_mul_le hb
  let A (μ : ℂ) (θ : ℝ) (n : ℕ+) (w : ℂ) : ℂ :=
    2 * π * n * b n * μ.besselK (2 * π * n * w.im) * Real.cos (2 * π * n * w.re + θ)
  have hterm (n : ℕ+) (w : ℂ) (hw : 0 < w.im) : HasFDerivAt
      (fun w : ℂ ↦ b n * ν.besselK (2 * π * n * w.im) * Real.cos (2 * π * n * w.re + φ))
        (reCLM.smulRight (A ν (φ + π / 2) n w) +
          imCLM.smulRight (-1 / 2 * (A (ν - 1) φ n w + A (ν + 1) φ n w))) w := by
    have hn : 0 < 2 * π * n :=
      mul_pos Real.two_pi_pos (Nat.cast_pos.mpr n.pos)
    have hg : HasDerivAt (fun y : ℝ ↦ b n * ν.besselK (2 * π * n * y))
        (b n * ((2 * π * n : ℝ) • (-((ν - 1).besselK (2 * π * n * w.im) +
          (ν + 1).besselK (2 * π * n * w.im)) / 2))) w.im :=
      ((hasDerivAt_besselK ν (mul_pos hn hw)).scomp w.im
        (by simpa using (hasDerivAt_id w.im).const_mul (2 * π * n))).const_mul (b n)
    have hh : HasDerivAt (fun x : ℝ ↦ (Real.cos (2 * π * n * x + φ) : ℂ))
        ((-Real.sin (2 * π * n * w.re + φ) * (2 * π * n) : ℝ) : ℂ) w.re := by
      simpa using (((hasDerivAt_id w.re).const_mul (2 * π * n)).add_const φ).cos.ofReal_comp
    refine (hasFDerivAt_mul_im_re hg hh).congr_fderiv ?_
    simp only [A, ← add_assoc, Real.cos_add_pi_div_two, real_smul]
    congr 2
    · push_cast
      ring1
    · push_cast
      ring1
  rcases exists_between hz with ⟨ε, hε, hεz⟩
  let u (μ : ℂ) : ℕ+ → ℝ := besselKBound μ (2 * π * C) ε (k + 1)
  have hu (μ : ℂ) : Summable (u μ) :=
    summable_besselKBound μ _ _ hε
  have hle (μ : ℂ) (n : ℕ+) (w : ℂ) (hw : ε < w.im) :
      ‖2 * π * n * b n * μ.besselK (2 * π * n * w.im)‖ ≤ u μ n :=
    norm_mul_besselK_le_besselKBound hb' hε n hw.le
  have hcos {a : ℂ} {x r : ℝ} (ha : ‖a‖ ≤ r) : ‖a * Real.cos x‖ ≤ r := by
    rw [norm_mul, norm_real]
    exact (mul_le_of_le_one_right (norm_nonneg _) (Real.abs_cos_le_one _)).trans ha
  have hnorm (n : ℕ+) (w : ℂ) (hw : ε < w.im) : ‖reCLM.smulRight (A ν (φ + π / 2) n w) +
      imCLM.smulRight (-1 / 2 * (A (ν - 1) φ n w + A (ν + 1) φ n w))‖ ≤
        u ν n + 1 / 2 * (u (ν - 1) n + u (ν + 1) n) := by
    have h₂ : ‖(-1 / 2 : ℂ)‖ = 1 / 2 := by
      norm_num
    refine (norm_add_le _ _).trans ?_
    rw [ContinuousLinearMap.norm_smulRight_apply, ContinuousLinearMap.norm_smulRight_apply,
      reCLM_norm, imCLM_norm, one_mul, one_mul, norm_mul (-1 / 2), h₂]
    exact add_le_add (hcos (hle ν n w hw)) <| mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
      (add_le_add (hcos (hle (ν - 1) n w hw)) (hcos (hle (ν + 1) n w hw)))) (by norm_num)
  refine (hasFDerivAt_tsum_of_isPreconnected
    ((hu ν).add (((hu (ν - 1)).add (hu (ν + 1))).mul_left _))
      (isOpen_lt continuous_const Complex.continuous_im) (convex_halfSpace_im_gt ε).isPreconnected
        (fun n w hw ↦ hterm n w (hε.trans hw)) hnorm hεz (hasSum_besselSeries hb hz).summable
          hεz).congr_fderiv ?_
  exact (((StrongDual.smulRightL ℝ ℂ ℂ reCLM).hasSum (hasSum_besselSeries hb' hz)).add
    ((StrongDual.smulRightL ℝ ℂ ℂ imCLM).hasSum (((hasSum_besselSeries hb' hz).add
      (hasSum_besselSeries hb' hz)).mul_left _))).tsum_eq

private lemma contDiffOn_besselSeries_nat (m : ℕ) : ∀ {ν : ℂ} {φ : ℝ} {b : ℕ+ → ℂ} {C : ℝ} {k : ℕ},
    (∀ n : ℕ+, ‖b n‖ ≤ C * n ^ k) → ContDiffOn ℝ m (besselSeries ν φ b) {z | 0 < z.im} := by
  induction m with
  | zero => exact fun hb ↦ contDiffOn_zero.mpr fun z hz ↦
      (hasFDerivAt_besselSeries hb hz).continuousAt.continuousWithinAt
  | succ m ih =>
    intro ν φ b C k hb
    have hb' : ∀ n : ℕ+, ‖2 * π * n * b n‖ ≤ 2 * π * C * n ^ (k + 1) :=
      norm_two_pi_mul_mul_le hb
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen isOpen_upperHalfPlaneSet]
    refine ⟨fun z hz ↦ (hasFDerivAt_besselSeries hb hz).differentiableAt.differentiableWithinAt,
      by simp, ContDiffOn.congr ?_ fun z hz ↦ (hasFDerivAt_besselSeries hb hz).fderiv⟩
    exact ((StrongDual.smulRightL ℝ ℂ ℂ reCLM).contDiff.comp_contDiffOn (ih hb')).add
      ((StrongDual.smulRightL ℝ ℂ ℂ imCLM).contDiff.comp_contDiffOn
        (contDiffOn_const.mul ((ih hb').add (ih hb'))))

private lemma contDiffOn_besselSeries (hb : ∀ n : ℕ+, ‖b n‖ ≤ C * n ^ k) :
    ContDiffOn ℝ ∞ (besselSeries ν φ b) {z | 0 < z.im} :=
  contDiffOn_infty.mpr fun m ↦ contDiffOn_besselSeries_nat m hb

private lemma fderiv_besselSeries_one (hb : ∀ n : ℕ+, ‖b n‖ ≤ C * n ^ k) (hz : 0 < z.im) :
    fderiv ℝ (besselSeries ν φ b) z 1 =
      besselSeries ν (φ + π / 2) (fun n ↦ 2 * π * n * b n) z := by
  rw [(hasFDerivAt_besselSeries hb hz).fderiv]
  simp

private lemma fderiv_besselSeries_I (hb : ∀ n : ℕ+, ‖b n‖ ≤ C * n ^ k) (hz : 0 < z.im) :
    fderiv ℝ (besselSeries ν φ b) z I =
      -1 / 2 * (besselSeries (ν - 1) φ (fun n ↦ 2 * π * n * b n) z +
        besselSeries (ν + 1) φ (fun n ↦ 2 * π * n * b n) z) := by
  rw [(hasFDerivAt_besselSeries hb hz).fderiv]
  simp

/-- The recurrences of the `K`-Bessel functions give `y² (S_xx + S_yy) + y S_y = ν² S` for the
series `S(x + iy) = ∑ b(n) K_ν(2πny) cos(2πnx + φ)`. -/
private lemma hyperbolicLaplacian_besselSeries_add (hb : ∀ n : ℕ+, ‖b n‖ ≤ C * n ^ k)
    (hz : 0 < z.im) : hyperbolicLaplacian (besselSeries ν φ b) z +
      z.im * fderiv ℝ (besselSeries ν φ b) z I = ν ^ 2 * besselSeries ν φ b z := by
  have hb₁ : ∀ n : ℕ+, ‖2 * π * n * b n‖ ≤ 2 * π * C * n ^ (k + 1) :=
    norm_two_pi_mul_mul_le hb
  have hb₂ : ∀ n : ℕ+, ‖2 * π * n * (2 * π * n * b n)‖ ≤ 2 * π * (2 * π * C) * n ^ (k + 1 + 1) :=
    norm_two_pi_mul_mul_le hb₁
  have hnhds : {w : ℂ | 0 < w.im} ∈ 𝓝 z :=
    isOpen_upperHalfPlaneSet.mem_nhds hz
  have hd (μ : ℂ) : DifferentiableAt ℝ (besselSeries μ φ fun n ↦ 2 * π * n * b n) z :=
    (hasFDerivAt_besselSeries hb₁ hz).differentiableAt
  rw [hyperbolicLaplacian,
    (eventuallyEq_of_mem hnhds fun w hw ↦ fderiv_besselSeries_one hb hw).fderiv_eq,
    (eventuallyEq_of_mem hnhds fun w hw ↦ fderiv_besselSeries_I hb hw).fderiv_eq,
    fderiv_const_mul ((hd _).fun_add (hd _)), fderiv_fun_add (hd _) (hd _), smul_apply, add_apply,
    fderiv_besselSeries_one hb₁ hz, fderiv_besselSeries_I hb₁ hz, fderiv_besselSeries_I hb₁ hz,
    fderiv_besselSeries_I hb hz]
  refine (((hasSum_besselSeries hb₂ hz).add ((((hasSum_besselSeries hb₂ hz).add
    (hasSum_besselSeries hb₂ hz)).mul_left _).add (((hasSum_besselSeries hb₂ hz).add
      (hasSum_besselSeries hb₂ hz)).mul_left _) |>.const_smul (-1 / 2 : ℂ))).mul_left _ |>.add
        (((hasSum_besselSeries hb₁ hz).add (hasSum_besselSeries hb₁ hz)).mul_left _ |>.mul_left
          _)).unique (((hasSum_besselSeries hb hz).mul_left _).congr_fun fun n ↦ ?_)
  have hx : 0 < 2 * π * n * z.im :=
    mul_pos (mul_pos Real.two_pi_pos (Nat.cast_pos.mpr n.pos)) hz
  have hrec (μ : ℂ) : (2 * π * n * z.im : ℝ) * ((μ - 1).besselK (2 * π * n * z.im) -
      (μ + 1).besselK (2 * π * n * z.im)) = -(2 * μ) * μ.besselK (2 * π * n * z.im) := by
    have hx' : ((2 * π * n * z.im : ℝ) : ℂ) ≠ 0 :=
      ofReal_ne_zero.mpr hx.ne'
    rw [besselK_sub_besselK μ hx]
    field_simp
  have hcos : Real.cos (2 * π * n * z.re + (φ + π / 2 + π / 2)) =
      -Real.cos (2 * π * n * z.re + φ) := by
    rw [add_assoc φ, add_halves, ← add_assoc, Real.cos_add_pi]
  have h₁ : (2 * π * n * z.im : ℝ) * ((ν - 1 - 1).besselK (2 * π * n * z.im) -
      ν.besselK (2 * π * n * z.im)) = -(2 * (ν - 1)) * (ν - 1).besselK (2 * π * n * z.im) := by
    rw [← hrec, sub_add_cancel]
  have h₂ : (2 * π * n * z.im : ℝ) * (ν.besselK (2 * π * n * z.im) -
      (ν + 1 + 1).besselK (2 * π * n * z.im)) =
        -(2 * (ν + 1)) * (ν + 1).besselK (2 * π * n * z.im) := by
    rw [← hrec, add_sub_cancel_right]
  rw [sub_add_cancel, add_sub_cancel_right, hcos, smul_eq_mul]
  push_cast at h₁ h₂ hrec ⊢
  linear_combination b n * cos (2 * π * n * z.re + φ) *
    (π * n * z.im / 2 * (h₁ - h₂) - ν / 2 * hrec ν)

/-- **The Laplacian of `√y S`**: if `S` is of class `C²` on the upper half-plane, then
`Δ(√y S) = √y (ΔS + y ∂S/∂y - S/4)` for the hyperbolic Laplacian `Δ = y² (∂²/∂x² + ∂²/∂y²)`. -/
lemma hyperbolicLaplacian_sqrt_im_mul {S : ℂ → ℂ} (hS : ContDiffOn ℝ 2 S {z | 0 < z.im})
    (hz : 0 < z.im) : hyperbolicLaplacian (fun w ↦ √w.im * S w) z =
      √z.im * (hyperbolicLaplacian S z + z.im * fderiv ℝ S z I - S z / 4) := by
  have hd : DifferentiableAt ℝ S z :=
    (hS.differentiableOn (by norm_num)).differentiableAt (isOpen_upperHalfPlaneSet.mem_nhds hz)
  have h₁ : fderiv ℝ (fun w ↦ ((w.im ^ (1 / 2 : ℝ) : ℝ) : ℂ) * S w) z 1 =
      (z.im ^ (1 / 2 : ℝ) : ℝ) * fderiv ℝ S z 1 :=
    fderiv_im_rpow_mul_one_of_differentiableAt hd hz
  have h : maassLaplacian 1 (fun w ↦ ((w.im ^ (1 / 2 : ℝ) : ℝ) : ℂ) * S w) z =
      ((z.im ^ (1 / 2 : ℝ) : ℝ) : ℂ) * (holomorphicMaassLaplacian 1 S z +
        1 / 2 * (1 / 2 - 1) * S z) :=
    maassLaplacian_im_rpow_mul_eq 1 hS hz
  rw [maassLaplacian, holomorphicMaassLaplacian, h₁] at h
  simp only [Real.sqrt_eq_rpow]
  push_cast at h
  linear_combination h - (z.im ^ (1 / 2 : ℝ) : ℝ) * z.im * fderiv ℝ S z I * I_sq

private lemma contDiffOn_of_eqOn (h : EqOn f (fun z ↦ √z.im * besselSeries ν φ c z) {z | 0 < z.im})
    (hc : ∀ n : ℕ+, ‖c n‖ ≤ C * n ^ k) : ContDiffOn ℝ ∞ f {z | 0 < z.im} :=
  ((ofRealCLM.contDiff.comp_contDiffOn (imCLM.contDiff.contDiffOn.sqrt
    fun z (hz : 0 < z.im) ↦ hz.ne')).mul (contDiffOn_besselSeries hc)).congr h

private lemma hyperbolicLaplacian_add_mul_eq_zero_of_eqOn
    (h : EqOn f (fun z ↦ √z.im * besselSeries ν φ c z) {z | 0 < z.im})
    (hc : ∀ n : ℕ+, ‖c n‖ ≤ C * n ^ k) (hz : 0 < z.im) :
    hyperbolicLaplacian f z + (1 / 4 - ν ^ 2) * f z = 0 := by
  rw [hyperbolicLaplacian_congr (eventuallyEq_of_mem (isOpen_upperHalfPlaneSet.mem_nhds hz) h),
    h hz, hyperbolicLaplacian_sqrt_im_mul ((contDiffOn_besselSeries hc).of_le (by simp)) hz,
    hyperbolicLaplacian_besselSeries_add hc hz]
  ring1

private lemma HasMaassCosineExpansion.eqOn (h : HasMaassCosineExpansion f R c)
    (hc : ∀ n : ℕ+, ‖c n‖ ≤ C * n ^ k) :
    EqOn f (fun z ↦ √z.im * besselSeries (I * R) 0 c z) {z | 0 < z.im} :=
  fun z hz ↦ (h ⟨z, hz⟩).unique <| ((hasSum_besselSeries hc hz).mul_left _).congr_fun fun n ↦ by
    simp
    ring1

private lemma HasMaassSineExpansion.eqOn (h : HasMaassSineExpansion f R c)
    (hc : ∀ n : ℕ+, ‖c n‖ ≤ C * n ^ k) :
    EqOn f (fun z ↦ √z.im * besselSeries (I * R) (-(π / 2)) c z) {z | 0 < z.im} :=
  fun z hz ↦ (h ⟨z, hz⟩).unique <| ((hasSum_besselSeries hc hz).mul_left _).congr_fun fun n ↦ by
    simp [← sub_eq_add_neg, Real.cos_sub_pi_div_two]
    ring1

private lemma sqrt_mul_norm_besselK_le (hν : ν.re = 0) {y : ℝ} (hy : 0 < y) (n : ℕ+) (m : ℕ) :
    √y * ‖ν.besselK (2 * π * n * y)‖ ≤ m.factorial / (2 * π * n * y) ^ m := by
  have hn : (1 : ℝ) ≤ n :=
    Nat.one_le_cast.mpr n.pos
  have hx : 0 < 2 * π * n * y := by
    positivity
  have hK : ‖ν.besselK (2 * π * n * y)‖ ≤
      √(π / (2 * (2 * π * n * y))) * rexp (-(2 * π * n * y)) := by
    have h : ν.besselK (2 * π * n * y) = ν.positiveAxisBesselK (2 * π * n * y) := by
      rw [positiveAxisBesselK_eq_mellin, mellin, besselK, one_div]
      simp [besselKIntegrand]
    simpa [h, hν] using norm_positiveAxisBesselK_le_sqrt_mul_exp ν (2 * π * n * y)
  have hs : √y * √(π / (2 * (2 * π * n * y))) ≤ 1 := by
    rw [← Real.sqrt_mul hy.le, Real.sqrt_le_one]
    field_simp
    linarith
  have he : rexp (-(2 * π * n * y)) ≤ m.factorial / (2 * π * n * y) ^ m := by
    rw [Real.exp_neg, ← inv_div]
    exact inv_anti₀ (by positivity) (Real.pow_div_factorial_le_exp _ hx.le m)
  refine (mul_le_mul_of_nonneg_left hK (Real.sqrt_nonneg y)).trans ?_
  rw [← mul_assoc]
  exact (mul_le_of_le_one_left (Real.exp_pos _).le hs).trans he

/-- **The growth of a cosine series**: if `R` is real and `‖c(n)‖ ≤ C n^k`, then
`f(x + iy) = ∑_{n ≥ 1} c(n) √y K_{iR}(2πny) cos(2πnx)` satisfies `‖f(z)‖ ≤ D / y^{k + 2}` on the
whole upper half-plane, where `D = C (k + 2)! ζ(2) / (2π)^{k + 2}`. -/
lemma HasMaassCosineExpansion.norm_le (h : HasMaassCosineExpansion f R c) (hR : R.im = 0)
    (hc : ∀ n : ℕ+, ‖c n‖ ≤ C * n ^ k) :
    letI D : ℝ := C * (k + 2).factorial / (2 * π) ^ (k + 2) * ∑' n : ℕ+, 1 / (n : ℝ) ^ 2
    ∀ z : ℍ, ‖f z‖ ≤ D / z.im ^ (k + 2) := by
  have hs : Summable fun n : ℕ+ ↦ 1 / (n : ℝ) ^ 2 :=
    (Real.summable_one_div_nat_pow.mpr one_lt_two).comp_injective PNat.coe_injective
  intro z
  refine ((h z).norm_le_of_bounded (hs.hasSum.mul_left
    (C * (k + 2).factorial / (2 * π) ^ (k + 2) / z.im ^ (k + 2))) fun n ↦ ?_).trans_eq (by ring1)
  have hn : (0 : ℝ) < n :=
    Nat.cast_pos.mpr n.pos
  have hK : √z.im * ‖(I * R).besselK (2 * π * n * z.im)‖ ≤
      (k + 2).factorial / (2 * π * n * z.im) ^ (k + 2) :=
    sqrt_mul_norm_besselK_le (by simp [hR]) z.im_pos n (k + 2)
  rw [norm_mul, norm_real]
  refine (mul_le_of_le_one_right (norm_nonneg _) (Real.abs_cos_le_one _)).trans ?_
  rw [mul_assoc, norm_mul, norm_mul, norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  refine (mul_le_mul (hc n) hK (by positivity) ((norm_nonneg _).trans (hc n))).trans_eq ?_
  field_simp
  ring1

/-- **A cosine series is smooth**: if `c(n)` is bounded by a multiple of a power of `n`, then
`f(x + iy) = ∑_{n ≥ 1} c(n) √y K_{iR}(2πny) cos(2πnx)` is smooth on the upper half-plane. -/
lemma HasMaassCosineExpansion.contDiffOn (h : HasMaassCosineExpansion f R c)
    (hc : ∀ n : ℕ+, ‖c n‖ ≤ C * n ^ k) : ContDiffOn ℝ ∞ f {z | 0 < z.im} :=
  contDiffOn_of_eqOn (h.eqOn hc) hc

/-- **A sine series is smooth**: if `c(n)` is bounded by a multiple of a power of `n`, then
`f(x + iy) = ∑_{n ≥ 1} c(n) √y K_{iR}(2πny) sin(2πnx)` is smooth on the upper half-plane. -/
lemma HasMaassSineExpansion.contDiffOn (h : HasMaassSineExpansion f R c)
    (hc : ∀ n : ℕ+, ‖c n‖ ≤ C * n ^ k) : ContDiffOn ℝ ∞ f {z | 0 < z.im} :=
  contDiffOn_of_eqOn (h.eqOn hc) hc

/-- **The Laplace equation of a cosine series**: if `c(n)` is bounded by a multiple of a power of
`n`, then `f(x + iy) = ∑_{n ≥ 1} c(n) √y K_{iR}(2πny) cos(2πnx)` satisfies `(Δ + 1/4 + R²) f = 0` on
the upper half-plane. -/
lemma HasMaassCosineExpansion.hyperbolicLaplacian_add_mul_eq_zero
    (h : HasMaassCosineExpansion f R c) (hc : ∀ n : ℕ+, ‖c n‖ ≤ C * n ^ k) (hz : 0 < z.im) :
    hyperbolicLaplacian f z + maassEigenvalue R * f z = 0 := by
  simpa [maassEigenvalue, mul_pow] using hyperbolicLaplacian_add_mul_eq_zero_of_eqOn (h.eqOn hc) hc
    hz

/-- **The Laplace equation of a sine series**: if `c(n)` is bounded by a multiple of a power of `n`,
then `f(x + iy) = ∑_{n ≥ 1} c(n) √y K_{iR}(2πny) sin(2πnx)` satisfies `(Δ + 1/4 + R²) f = 0` on the
upper half-plane. -/
lemma HasMaassSineExpansion.hyperbolicLaplacian_add_mul_eq_zero (h : HasMaassSineExpansion f R c)
    (hc : ∀ n : ℕ+, ‖c n‖ ≤ C * n ^ k) (hz : 0 < z.im) :
    hyperbolicLaplacian f z + maassEigenvalue R * f z = 0 := by
  simpa [maassEigenvalue, mul_pow] using hyperbolicLaplacian_add_mul_eq_zero_of_eqOn (h.eqOn hc) hc
    hz

end UpperHalfPlane
