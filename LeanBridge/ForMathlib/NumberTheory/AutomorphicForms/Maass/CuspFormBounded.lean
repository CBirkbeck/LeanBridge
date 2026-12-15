import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Maass.CuspidalOfStandardEigenvalue
import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Maass.SpectralParameterReal

/-!
# Maass cusp forms are bounded

A Maass cusp form `F` of weight `0` on `Γ₀(N)`, an element of `UpperHalfPlane.maassCuspSpace`, tends
to `0` at every cusp and is bounded on `ℍ`. For `σ ∈ SL(2, ℤ)`, the function `z ↦ F(σ(Nz))` is
`1`-periodic, its constant term vanishes, and its Fourier coefficients are integrable against
`dy / y²`, as `F` is square-integrable. So it has a Fourier expansion
`∑_{n ≠ 0} c(n) √y K_{iR}(2π|n|y) e^{2πinx}`, for the eigenvalue `1/4 + R²`. Such an expansion tends
to `0` at `i∞`: if `y₀ ≥ 1` is so large that `|K_{iR}(x)| ≥ e^{-2x}` for `x ≥ 2πy₀`
(`Complex.eventually_exp_le_norm_besselK`), then for `y ≥ 2y₀` the term of index `n` at height `y`
is at most `C √y e^{-2π(y - 2y₀)}` times the term at height `y₀`, as `|K_{iR}(x)| ≤ C e^{-x}`. The
function `|F|` is continuous and `Γ₀(N)`-invariant, hence bounded.

The spectral parameter `R` of a nonzero cusp form satisfies `|Im R| < 1/2`, because its eigenvalue
`1/4 + R²` is positive. So the Dirichlet series of `F` converges absolutely to the right of the
poles of its Gamma factors.

## Main results

* `UpperHalfPlane.HasMaassFourierExpansion.isZeroAtImInfty`: a Fourier expansion without constant
  term tends to `0` at `i∞`.
* `UpperHalfPlane.exists_hasMaassFourierExpansion_comp_sl_smul`: the Fourier expansion of a Maass
  cusp form at every cusp.
* `UpperHalfPlane.isZeroAtImInfty_comp_sl_smul`: a Maass cusp form tends to `0` at every cusp.
* `UpperHalfPlane.exists_forall_norm_le_of_mem_maassCuspSpace`: a Maass cusp form is bounded.
* `UpperHalfPlane.abs_im_lt_one_half_of_mem_maassCuspSpace`: `|Im R| < 1/2` for the spectral
  parameter `R` of a nonzero Maass cusp form.

## References

* H. Iwaniec, *Spectral Methods of Automorphic Forms*, 2nd ed., Graduate Studies in Mathematics 53,
  AMS (2002), Chapter 3.
-/

open Filter MeasureTheory Real Set Topology

open scoped ContDiff MatrixGroups

namespace UpperHalfPlane

variable {N : ℕ} {χ : DirichletCharacter ℂ N} {F : ℍ → ℂ} {f : ℂ → ℂ} {R eigenvalue : ℂ}
  {a : ℤ → ℂ} (σ : SL(2, ℤ))

/-- **A Fourier expansion without constant term tends to `0` at the cusp `i∞`**: if
`f(x + iy) = ∑_{n ∈ ℤ} a(n) √y K_{iR}(2π|n|y) e^{2πinx}` on `ℍ` with `a(0) = 0`, then
`f(x + iy) → 0` as `y → ∞`, uniformly in `x`. -/
lemma HasMaassFourierExpansion.isZeroAtImInfty (h : HasMaassFourierExpansion f R a)
    (ha₀ : a 0 = 0) : IsZeroAtImInfty fun z : ℍ ↦ f z := by
  rcases eventually_atTop.mp (Complex.eventually_exp_le_norm_besselK (Complex.I * R)) with ⟨X, hX⟩
  let y₀ : ℝ := max 1 (X / (2 * π))
  have hy₀ : 1 ≤ y₀ :=
    le_max_left _ _
  have hX₀ : X ≤ 2 * π * y₀ :=
    (div_le_iff₀' two_pi_pos).mp (le_max_right _ _)
  let u : ℤ → ℝ := fun n ↦ ‖a n * √y₀ * (Complex.I * R).besselK (2 * π * |(n : ℝ)| * y₀)‖
  have hu : Summable u := by
    refine (h ⟨y₀ * Complex.I, by simpa using one_pos.trans_le hy₀⟩).summable.norm.congr fun n ↦ ?_
    simp [u]
  let D : ℝ := 2⁻¹ * ∫ t in Ioi 0, ‖(Complex.I * R).besselKIntegrand 1 t‖
  let M : ℝ → ℝ := fun y ↦ D * rexp 1 * (√y * rexp (-(2 * π * (y - 2 * y₀))))
  have hD : 0 ≤ D :=
    mul_nonneg (by norm_num) (setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ norm_nonneg _)
  have hterm (n : ℤ) (y : ℝ) (hy : 2 * y₀ ≤ y) :
      ‖a n * √y * (Complex.I * R).besselK (2 * π * |(n : ℝ)| * y)‖ ≤ u n * M y := by
    rcases eq_or_ne n 0 with rfl | hn
    · simp [u, ha₀]
    have hn₁ : (1 : ℝ) ≤ |(n : ℝ)| := by
      exact_mod_cast Int.one_le_abs hn
    have hlow : rexp (-(2 * (2 * π * |(n : ℝ)| * y₀))) ≤
        ‖(Complex.I * R).besselK (2 * π * |(n : ℝ)| * y₀)‖ :=
      hX _ <| hX₀.trans <| by
        linarith [mul_le_mul_of_nonneg_left hn₁ (by positivity : 0 ≤ 2 * π * y₀)]
    have hup : ‖(Complex.I * R).besselK (2 * π * |(n : ℝ)| * y)‖ ≤
        rexp (-(2 * π * |(n : ℝ)| * y - 1)) * D :=
      Complex.norm_besselK_le _ <| by
        nlinarith [two_le_pi, mul_le_mul hn₁ (by linarith : 1 ≤ y) zero_le_one (abs_nonneg _)]
    have hexp : rexp (-(2 * π * |(n : ℝ)| * y - 1)) ≤ rexp 1 * rexp (-(2 * π * (y - 2 * y₀))) *
        rexp (-(2 * (2 * π * |(n : ℝ)| * y₀))) := by
      rw [← Real.exp_add, ← Real.exp_add, exp_le_exp]
      linarith [mul_nonneg pi_pos.le (mul_nonneg (sub_nonneg.mpr hn₁) (sub_nonneg.mpr hy))]
    have hs : 1 ≤ √y₀ :=
      one_le_sqrt.mpr hy₀
    have hK : ‖(Complex.I * R).besselK (2 * π * |(n : ℝ)| * y)‖ ≤ √y₀ *
        (rexp 1 * rexp (-(2 * π * (y - 2 * y₀))) *
          ‖(Complex.I * R).besselK (2 * π * |(n : ℝ)| * y₀)‖ * D) := by
      refine (hup.trans (mul_le_mul_of_nonneg_right (hexp.trans
        (mul_le_mul_of_nonneg_left hlow (by positivity))) hD)).trans ?_
      exact le_mul_of_one_le_left (by positivity) hs
    simp only [u, M, norm_mul, Complex.norm_real, Real.norm_of_nonneg (sqrt_nonneg _)]
    refine (mul_le_mul_of_nonneg_left hK (by positivity)).trans_eq ?_
    ring1
  have hle (z : ℍ) (hz : 2 * y₀ ≤ z.im) : ‖f z‖ ≤ (∑' n, u n) * M z.im := by
    refine (h z).norm_le_of_bounded (hu.hasSum.mul_right _) fun n ↦ ?_
    rw [norm_mul, Complex.norm_exp]
    simpa using hterm n z.im hz
  have hM : Tendsto (fun y ↦ (∑' n, u n) * M y) atTop (𝓝 0) := by
    have hlim : Tendsto (fun y : ℝ ↦ (∑' n, u n) * (D * rexp 1 * rexp (2 * π * (2 * y₀))) *
        (y ^ (1 / 2 : ℝ) * rexp (-(2 * π) * y))) atTop (𝓝 0) := by
      simpa using
        (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1 / 2) (2 * π) two_pi_pos).const_mul _
    refine hlim.congr fun y ↦ ?_
    have he : rexp (-(2 * π * (y - 2 * y₀))) = rexp (2 * π * (2 * y₀)) * rexp (-(2 * π) * y) := by
      rw [← Real.exp_add]
      congr 1
      ring1
    simp only [M, he, sqrt_eq_rpow]
    ring1
  exact squeeze_zero_norm' ((atImInfty_mem _).mpr ⟨2 * y₀, hle⟩) (hM.comp tendsto_comap)

variable [NeZero N]

/-- **The Fourier expansion of a Maass cusp form at the cusp `σ∞`** (LMFDB
`mf.maass.mwf.fourierexpansion`): for a Maass cusp form `F` on `Γ₀(N)` with character `χ` and
eigenvalue `1/4 + R²`, and `σ ∈ SL(2, ℤ)`, the function `z ↦ F(σ(Nz))`, of period `1`, has a Fourier
expansion `∑_{n ∈ ℤ} c(n) √y K_{iR}(2π|n|y) e^{2πinx}` with `c(0) = 0`. -/
lemma exists_hasMaassFourierExpansion_comp_sl_smul
    (hF : F ∈ maassCuspSpace N χ (maassEigenvalue R)) :
    ∃ c : ℤ → ℂ, c 0 = 0 ∧ HasMaassFourierExpansion (fun u ↦ F (σ • ofComplex (N * u))) R c := by
  rcases mem_maassCuspSpace_iff.mp hF with ⟨hF₁, -, hFχ, -, hF₀⟩
  have hN : (0 : ℝ) < N :=
    Nat.cast_pos.mpr (NeZero.pos N)
  have hN₁ : (1 : ℝ) ≤ N :=
    Nat.one_le_cast.mpr (NeZero.pos N)
  have hH : (fun τ ↦ F (σ • τ)) ∈ maassTileSpace (maassEigenvalue R) :=
    comp_sl_smul_mem_maassTileSpace hF₁ σ
  let f : ℂ → ℂ := fun u ↦ ((fun τ ↦ F (σ • τ)) ∘ ofComplex) ((N : ℝ) * u + (0 : ℝ))
  have hfpt (t v : ℝ) :
      f (t + v * Complex.I) = F (σ • ofComplex (((N * t : ℝ) : ℂ) + (N * v : ℝ) * Complex.I)) := by
    simp only [f, Function.comp_apply]
    congr 3
    push_cast
    ring1
  have hf : ContDiffOn ℝ ∞ f {z | 0 < z.im} := fun _ hz ↦
    (contDiffAt_comp_affine hH.1 hN 0 hz).contDiffWithinAt
  have hper (z : ℂ) (hz : 0 < z.im) : f (z + 1) = f z := by
    have h : f ((z.re + 1 : ℝ) + z.im * Complex.I) = f (z.re + z.im * Complex.I) := by
      rw [hfpt, hfpt, mul_add, mul_one]
      exact maassCuspidal_period σ hFχ _ (mul_pos hN hz)
    rwa [Complex.ofReal_add, Complex.ofReal_one, add_right_comm, Complex.re_add_im] at h
  have hΔ (z : ℂ) (hz : 0 < z.im) : hyperbolicLaplacian f z + maassEigenvalue R * f z = 0 := by
    rw [hyperbolicLaplacian_comp_affine]
    exact hH.2.2 _ (by simpa using mul_pos hN hz)
  have h₀ (y : ℝ) (hy : 0 < y) : ∫ t in (0 : ℝ)..1, f (t + y * Complex.I) = 0 := by
    simp only [hfpt]
    rw [intervalIntegral.integral_comp_mul_left
      (fun s : ℝ ↦ F (σ • ofComplex ((s : ℂ) + (N * y : ℝ) * Complex.I))) hN.ne', mul_zero,
      mul_one, hF₀ σ _ (mul_pos hN hy), smul_zero]
  have hQ : IntegrableOn (fun y : ℝ ↦ N * (((N * y) ^ 2)⁻¹ * ∫ s in (0 : ℝ)..N,
      ‖F (σ • ofComplex ((s : ℂ) + (N * y : ℝ) * Complex.I))‖ ^ 2)) (Ioi 1) :=
    ((integrableOn_Ioi_comp_mul_left_iff _ 1 hN).mpr
      ((integrableOn_inv_sq_mul_integral_norm_sq σ hF₁).mono_set
        (Ioi_subset_Ioi (by linarith)))).const_mul _
  have hinv : IntegrableOn (fun y : ℝ ↦ (y ^ 2)⁻¹) (Ioi 1) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) one_pos).congr_fun (fun y hy ↦ by
      dsimp only
      rw [Real.rpow_neg (zero_le_one.trans (mem_Ioi.mp hy).le), Real.rpow_two]) measurableSet_Ioi
  have hint (n : ℤ) : IntegrableOn (fun y : ℝ ↦ ‖∫ t in (0 : ℝ)..1,
      Complex.exp (-(2 * π * Complex.I * n) * t) * f (t + y * Complex.I)‖ / y ^ 2) (Ioi 1) := by
    refine (hQ.add hinv).mono' (ContinuousOn.aestronglyMeasurable (fun y hy ↦ ?_) measurableSet_Ioi)
      ((ae_restrict_iff' measurableSet_Ioi).mpr (.of_forall fun y hy ↦ ?_))
    · have hy₀ : 0 < y :=
        one_pos.trans hy
      have he : Continuous fun t : ℝ ↦ Complex.exp (-(2 * π * Complex.I * n) * t) := by
        fun_prop
      exact ((hasDerivAt_integral_comp_add_mul_I hf he hy₀).continuousAt.norm.div
        (continuous_pow 2).continuousAt (pow_ne_zero 2 hy₀.ne')).continuousWithinAt
    · have hy₀ : 0 < y :=
        one_pos.trans hy
      have hcf : Continuous fun t : ℝ ↦ ‖f (t + y * Complex.I)‖ :=
        (continuous_comp_add_mul_I hf hy₀).norm
      have h₁ : ‖∫ t in (0 : ℝ)..1, Complex.exp (-(2 * π * Complex.I * n) * t) *
          f (t + y * Complex.I)‖ ^ 2 ≤ ∫ t in (0 : ℝ)..1, ‖f (t + y * Complex.I)‖ ^ 2 := by
        refine (pow_le_pow_left₀ (norm_nonneg _)
          ((intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans_eq ?_) 2).trans
            (sq_intervalIntegral_le hcf)
        refine intervalIntegral.integral_congr fun t _ ↦ ?_
        simp only [norm_mul, norm_exp_neg_two_pi_I_mul, one_mul]
      have h₂ : ∫ t in (0 : ℝ)..1, ‖f (t + y * Complex.I)‖ ^ 2 = (N : ℝ)⁻¹ * ∫ s in (0 : ℝ)..N,
          ‖F (σ • ofComplex ((s : ℂ) + (N * y : ℝ) * Complex.I))‖ ^ 2 := by
        simp only [hfpt]
        rw [intervalIntegral.integral_comp_mul_left
          (fun s : ℝ ↦ ‖F (σ • ofComplex ((s : ℂ) + (N * y : ℝ) * Complex.I))‖ ^ 2) hN.ne',
          mul_zero, mul_one, smul_eq_mul]
      have hle (x : ℝ) : x ≤ x ^ 2 + 1 := by
        linarith [sq_nonneg (2 * x - 1)]
      rw [Real.norm_of_nonneg (by positivity), Pi.add_apply]
      refine (div_le_div_of_nonneg_right ((hle _).trans (add_le_add_left (h₁.trans h₂.le) 1))
        (sq_nonneg y)).trans (le_of_eq ?_)
      field_simp
  simpa [f] using exists_hasMaassFourierExpansion_of_integrableOn hf hper hΔ h₀ fun n _ ↦ hint n

/-- **A Maass cusp form tends to `0` at every cusp**: for a Maass cusp form `F` on `Γ₀(N)` and
`σ ∈ SL(2, ℤ)`, `F(σ(x + iy)) → 0` as `y → ∞`, uniformly in `x`. -/
lemma isZeroAtImInfty_comp_sl_smul (hF : F ∈ maassCuspSpace N χ (maassEigenvalue R)) :
    IsZeroAtImInfty fun τ ↦ F (σ • τ) := by
  have hN : (0 : ℝ) < N :=
    Nat.cast_pos.mpr (NeZero.pos N)
  rcases exists_hasMaassFourierExpansion_comp_sl_smul σ hF with ⟨c, hc₀, hc⟩
  refine isZeroAtImInfty_iff.mpr fun ε hε ↦ ?_
  rcases isZeroAtImInfty_iff.mp (hc.isZeroAtImInfty hc₀) ε hε with ⟨A, hA⟩
  refine ⟨N * A, fun τ hτ ↦ ?_⟩
  have hz : 0 < ((N : ℂ)⁻¹ * τ).im := by
    simpa using mul_pos (inv_pos.mpr hN) τ.im_pos
  have h : ‖F (σ • ofComplex (N * ((N : ℂ)⁻¹ * τ)))‖ ≤ ε :=
    hA ⟨_, hz⟩ <| by simpa using (le_inv_mul_iff₀ hN).mpr hτ
  rwa [mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr (NeZero.ne N)), ofComplex_apply] at h

/-- **A Maass cusp form is bounded**: for a Maass cusp form `F` of weight `0` on `Γ₀(N)` with a
character, `|F|` is a continuous function on `ℍ`, invariant under `Γ₀(N)`, that tends to `0` at
every cusp. -/
lemma exists_forall_norm_le_of_mem_maassCuspSpace (hF : F ∈ maassCuspSpace N χ eigenvalue) :
    ∃ M, ∀ z, ‖F z‖ ≤ M := by
  rcases IsAlgClosed.exists_pow_nat_eq (eigenvalue - 1 / 4) two_pos with ⟨R, hR⟩
  have he : eigenvalue = maassEigenvalue R := by
    rw [maassEigenvalue, hR, add_sub_cancel]
  subst he
  have hF₂ : F ∈ maassCuspidalSpace N χ :=
    (mem_maassCuspSpace_iff.mp hF).2
  have hcusp (σ : SL(2, ℤ)) : (fun τ ↦ ‖F (σ • τ)‖) =O[atImInfty] fun τ ↦ τ.im ^ (0 : ℝ) := by
    simp only [rpow_zero]
    exact (isZeroAtImInfty_comp_sl_smul σ hF).isBoundedAtImInfty.norm_left
  rcases ModularGroup.exists_bound_of_subgroup_invariant_of_isBigO hF₂.1.norm le_rfl hcusp
    fun _ hγ ↦ norm_smul_eq_of_mem_maassCuspidalSpace hF₂ hγ with ⟨M, hM⟩
  exact ⟨M, fun z ↦ by simpa using hM z⟩

/-- **The spectral parameter of a nonzero Maass cusp form lies in the strip `|Im R| < 1/2`** (LMFDB
`mf.maass.exceptional_eigenvalue`): the eigenvalue `1/4 + R²` is real, so that `R` is real or purely
imaginary, and it is positive. -/
lemma abs_im_lt_one_half_of_mem_maassCuspSpace (hF : F ∈ maassCuspSpace N χ (maassEigenvalue R))
    (hF₀ : F ≠ 0) : |R.im| < 1 / 2 := by
  rcases re_eq_zero_or_im_eq_zero_of_mem_maassSpace (mem_maassCuspSpace_iff.mp hF).1 hF₀ with h | h
  · have hR : maassEigenvalue R = ((1 / 4 - R.im ^ 2 : ℝ) : ℂ) := by
      have hR' : R = R.im * Complex.I := by
        simpa [h] using (Complex.re_add_im R).symm
      rw [maassEigenvalue]
      conv_lhs => rw [hR']
      push_cast
      linear_combination (R.im : ℂ) ^ 2 * Complex.I_sq
    rw [hR] at hF
    have hpos : 0 < 1 / 4 - R.im ^ 2 :=
      zero_lt_of_mem_maassCuspSpace hF hF₀
    exact abs_lt_of_sq_lt_sq (by linarith) (by norm_num)
  · rw [h, abs_zero]
    norm_num

end UpperHalfPlane
