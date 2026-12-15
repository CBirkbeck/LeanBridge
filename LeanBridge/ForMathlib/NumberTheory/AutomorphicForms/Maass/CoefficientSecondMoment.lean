import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Maass.CuspFormBounded
import TauCeti.NumberTheory.LSeries.MeanSquare

/-!
# The second moment of the Fourier coefficients of a Maass cusp form

Let `F(x + iy) = ∑_{n ≠ 0} a(n) √y K_{iR}(2π|n|y) e^{2πinx}` be a Maass cusp form of weight `0` on
`Γ₀(N)`. It is bounded (`UpperHalfPlane.exists_forall_norm_le_of_mem_maassCuspSpace`), say by `M`,
so that the identity of Parseval on the line of height `y` gives
`∑ |a(n)|² y |K_{iR}(2π|n|y)|² ≤ M²` for every `y > 0`. For `y = X / (πn)`, with `X` so large that
`|K_{iR}(x)| ≥ e^{-2x}` for `x ≥ X`, the Bessel factors with `n/2 < k ≤ n` are bounded from below,
and `∑_{n/2 < k ≤ n} |a(k)|² ≤ C n` with `C = π e^{8X} M² / X`. So `∑_{k ≤ n} |a(k)|² ≤ 2 C n`: the
coefficients are bounded on average, without the conjecture of Ramanujan and Petersson. By the
inequality of Cauchy and Schwarz, `∑_{k ≤ n} |a(k)| = O(n)`, and the Dirichlet series
`∑ a(n) n^{-s}` converges absolutely for `Re s > 1`
(`TauCeti.LSeriesSummable_of_sum_norm_sq_bigO`).

The coefficients of the cosine (sine) expansion of an even (odd) cusp form are `2 a(n)` (`2i a(n)`),
so that the same holds for the L-function of the LMFDB (`mf.maass.mwf.coefficients`).

## Main results

* `UpperHalfPlane.HasMaassFourierExpansion.fourierCoeffOn_eq`: the Fourier coefficients of a Maass
  form on a horizontal line.
* `UpperHalfPlane.HasMaassFourierExpansion.sum_sq_norm_le`: Bessel's inequality on a horizontal
  line.
* `UpperHalfPlane.HasMaassFourierExpansion.exists_sum_sq_norm_le`: the second moment of the Fourier
  coefficients of a bounded function.
* `UpperHalfPlane.integral_eq_zero_of_mem_maassCuspSpace`: the constant term at `∞` of a Maass cusp
  form vanishes.
* `UpperHalfPlane.exists_hasMaassFourierExpansion_of_mem_maassCuspSpace` (LMFDB
  `mf.maass.mwf.fourierexpansion`): the Fourier expansion of a Maass cusp form.
* `UpperHalfPlane.exists_sum_sq_norm_le_of_mem_maassCuspSpace`: the second moment of its Fourier
  coefficients.
* `UpperHalfPlane.HasMaassCosineExpansion.exists_sum_sq_norm_le`,
  `UpperHalfPlane.HasMaassSineExpansion.exists_sum_sq_norm_le`: the second moment of the
  coefficients of an even (odd) Maass cusp form.
* `UpperHalfPlane.HasMaassCosineExpansion.LSeriesSummable_coeff`,
  `UpperHalfPlane.HasMaassSineExpansion.LSeriesSummable_coeff`: the absolute convergence of its
  Dirichlet series for `Re s > 1`.

## References

* H. Iwaniec, *Spectral Methods of Automorphic Forms*, 2nd ed., Graduate Studies in Mathematics 53,
  AMS (2002), Theorem 3.2.
-/

open Filter Function MeasureTheory Real Set TauCeti

open scoped ContDiff

namespace UpperHalfPlane

variable {N : ℕ} {χ : DirichletCharacter ℂ N} {F : ℍ → ℂ} {f : ℂ → ℂ} {R eigenvalue s : ℂ}
  {a : ℤ → ℂ} {c : ℕ+ → ℂ} {M y : ℝ}

lemma LSeriesSummable_of_sum_sq_norm_le
    (hc : ∃ C, ∀ n : ℕ, ∑ k ∈ Finset.Icc 1 n, ‖c k.toPNat'‖ ^ 2 ≤ C * n) (hs : 1 < s.re) :
    LSeriesSummable (fun n ↦ c n.toPNat') s := by
  rcases hc with ⟨C, hC⟩
  refine LSeriesSummable_of_sum_norm_sq_bigO (r := 1) (.of_bound C (.of_forall fun n ↦ ?_))
    (by norm_num) (by simpa using hs)
  simpa [Finset.abs_sum_of_nonneg] using hC n

lemma HasMaassFourierExpansion.hasSum_add_mul_I (h : HasMaassFourierExpansion f R a) (x : ℝ)
    (hy : 0 < y) : HasSum (fun n : ℤ ↦ a n * √y * (Complex.I * R).besselK (2 * π * |n| * y) *
      Complex.exp (2 * π * Complex.I * n * x)) (f (x + y * Complex.I)) := by
  have hz : 0 < ((x : ℂ) + y * Complex.I).im := by
    simpa using hy
  have hre : (mk _ hz).re = x := by
    simp
  have him : (mk _ hz).im = y := by
    simp
  simpa only [hre, him] using h (mk _ hz)

/-- **The Fourier coefficients of a Maass form on a horizontal line**: if a smooth `1`-periodic
function `f` has the expansion `∑_{n ∈ ℤ} a(n) √y K_{iR}(2π|n|y) e^{2πinx}`, then the `n`-th Fourier
coefficient of `t ↦ f(t + iy)` is `a(n) √y K_{iR}(2π|n|y)`. -/
lemma HasMaassFourierExpansion.fourierCoeffOn_eq (h : HasMaassFourierExpansion f R a)
    (hf : ContDiffOn ℝ ∞ f {z | 0 < z.im}) (hper : ∀ z : ℂ, 0 < z.im → f (z + 1) = f z)
    (hy : 0 < y) (n : ℤ) : AddCircle.fourierCoeffOn (lt_add_of_pos_right 0 one_pos)
      (fun t : ℝ ↦ f (t + y * Complex.I)) n =
        a n * √y * (Complex.I * R).besselK (2 * π * |n| * y) := by
  refine sub_eq_zero.mp <| eq_zero_of_forall_hasSum_mul_exp (d := fun k ↦
    AddCircle.fourierCoeffOn (lt_add_of_pos_right 0 one_pos) (fun t : ℝ ↦ f (t + y * Complex.I)) k -
      a k * √y * (Complex.I * R).besselK (2 * π * |k| * y)) (fun x ↦ ?_) n
  simpa [sub_mul] using (hasSum_fourierCoeffOn_mul_exp x hf hper hy).sub (h.hasSum_add_mul_I x hy)

/-- **Bessel's inequality on a horizontal line** for a function `f` on the upper half-plane with
`|f| ≤ M` and the expansion `∑_{n ∈ ℤ} a(n) √y K_{iR}(2π|n|y) e^{2πinx}`: the sum of
`|a(n) √y K_{iR}(2π|n|y)|²` over any finite set of integers is at most `M²`, at every height
`y > 0`. -/
lemma HasMaassFourierExpansion.sum_sq_norm_le (h : HasMaassFourierExpansion f R a)
    (hf : ContDiffOn ℝ ∞ f {z | 0 < z.im}) (hper : ∀ z : ℂ, 0 < z.im → f (z + 1) = f z)
    (hM : ∀ z : ℍ, ‖f z‖ ≤ M) (hy : 0 < y) (S : Finset ℤ) :
    ∑ n ∈ S, ‖a n * √y * (Complex.I * R).besselK (2 * π * |n| * y)‖ ^ 2 ≤ M ^ 2 := by
  have hc : Continuous fun t : ℝ ↦ f (t + y * Complex.I) :=
    continuous_comp_add_mul_I hf hy
  have hint : ∫ t in (0 : ℝ)..0 + 1, ‖f (t + y * Complex.I)‖ ^ 2 ≤ M ^ 2 := by
    have hle (t : ℝ) (_ : t ∈ Icc (0 : ℝ) (0 + 1)) : ‖f (t + y * Complex.I)‖ ^ 2 ≤ M ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hM ⟨t + y * Complex.I, by simpa using hy⟩) 2
    have h₁ : ∫ t in (0 : ℝ)..0 + 1, ‖f (t + y * Complex.I)‖ ^ 2 ≤ ∫ _ in (0 : ℝ)..0 + 1, M ^ 2 :=
      intervalIntegral.integral_mono_on (by simp) ((hc.norm.pow 2).intervalIntegrable _ _)
        intervalIntegrable_const hle
    simpa using h₁
  have hP : HasSum (fun n : ℤ ↦ ‖a n * √y * (Complex.I * R).besselK (2 * π * |n| * y)‖ ^ 2)
      ((0 + 1 - 0 : ℝ)⁻¹ • ∫ t in (0 : ℝ)..0 + 1, ‖f (t + y * Complex.I)‖ ^ 2) := by
    simpa only [h.fourierCoeffOn_eq hf hper hy] using
      AddCircle.hasSum_sq_fourierCoeffOn (lt_add_of_pos_right 0 one_pos)
        ((memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).mpr
          (hc.norm.pow 2).integrableOn_Ioc)
  refine (sum_le_hasSum S (fun _ _ ↦ sq_nonneg _) hP).trans ?_
  simpa using hint

/-- **The second moment of the Fourier coefficients** of a bounded function `f` on the upper
half-plane with the expansion `∑_{n ∈ ℤ} a(n) √y K_{iR}(2π|n|y) e^{2πinx}`:
`∑_{1 ≤ k ≤ n} |a(k)|² = O(n)`. -/
lemma HasMaassFourierExpansion.exists_sum_sq_norm_le (h : HasMaassFourierExpansion f R a)
    (hf : ContDiffOn ℝ ∞ f {z | 0 < z.im}) (hper : ∀ z : ℂ, 0 < z.im → f (z + 1) = f z)
    (hM : ∀ z : ℍ, ‖f z‖ ≤ M) : ∃ C, ∀ n : ℕ, ∑ k ∈ Finset.Icc 1 n, ‖a k‖ ^ 2 ≤ C * n := by
  rcases eventually_atTop.mp (Complex.eventually_exp_le_norm_besselK (Complex.I * R)) with ⟨X', hX'⟩
  let X : ℝ := max 1 X'
  have hX : 0 < X :=
    one_pos.trans_le (le_max_left _ _)
  let C : ℝ := π * rexp (8 * X) * M ^ 2 / X
  have hC : 0 ≤ C := by
    positivity
  have hdyadic (n : ℕ) (hn : 0 < n) : ∑ k ∈ Finset.Ioc (n / 2) n, ‖a k‖ ^ 2 ≤ C * n := by
    have hn' : (0 : ℝ) < n :=
      Nat.cast_pos.mpr hn
    have hy : 0 < X / (π * n) := by
      positivity
    have hterm (k : ℕ) (hk : k ∈ Finset.Ioc (n / 2) n) : X / (π * n) * rexp (-(8 * X)) *
        ‖a k‖ ^ 2 ≤ ‖a k * √(X / (π * n)) *
          (Complex.I * R).besselK (2 * π * |(k : ℤ)| * (X / (π * n)))‖ ^ 2 := by
      rcases Finset.mem_Ioc.mp hk with ⟨hk₁, hk₂⟩
      have hk₁' : (n : ℝ) < 2 * k := by
        exact_mod_cast (by omega : n < 2 * k)
      have hk₂' : (k : ℝ) ≤ n :=
        Nat.cast_le.mpr hk₂
      have e : 2 * π * |(k : ℤ)| * (X / (π * n)) = 2 * k / n * X := by
        rw [Nat.abs_cast, Int.cast_natCast]
        field_simp
      have hl : X ≤ 2 * k / n * X :=
        le_mul_of_one_le_left hX.le ((one_le_div hn').mpr hk₁'.le)
      have hu : 2 * k / n * X ≤ 2 * X :=
        mul_le_mul_of_nonneg_right ((div_le_iff₀ hn').mpr (by linarith)) hX.le
      have hK : rexp (-(4 * X)) ≤ ‖(Complex.I * R).besselK (2 * k / n * X)‖ :=
        (exp_le_exp.mpr (by linarith)).trans (hX' _ ((le_max_right _ _).trans hl))
      have hK₂ : rexp (-(8 * X)) ≤ ‖(Complex.I * R).besselK (2 * k / n * X)‖ ^ 2 := by
        refine (pow_le_pow_left₀ (exp_pos _).le hK 2).trans' (le_of_eq ?_)
        rw [← Real.exp_natCast_mul]
        congr 1
        push_cast
        ring1
      rw [e, norm_mul, norm_mul, mul_pow, mul_pow, Complex.norm_real,
        Real.norm_of_nonneg (sqrt_nonneg _), sq_sqrt hy.le, mul_comm (‖a k‖ ^ 2), mul_right_comm]
      exact mul_le_mul_of_nonneg_left hK₂ (by positivity)
    have hsum : X / (π * n) * rexp (-(8 * X)) * ∑ k ∈ Finset.Ioc (n / 2) n, ‖a k‖ ^ 2 ≤ M ^ 2 := by
      rw [Finset.mul_sum]
      refine (Finset.sum_le_sum hterm).trans ?_
      simpa using h.sum_sq_norm_le hf hper hM hy ((Finset.Ioc (n / 2) n).map Nat.castEmbedding)
    have e : C * n = (X / (π * n) * rexp (-(8 * X)))⁻¹ * M ^ 2 := by
      simp only [C, Real.exp_neg]
      field_simp
    rw [e]
    exact (le_inv_mul_iff₀ (by positivity)).mpr hsum
  have key (n : ℕ) : ∑ k ∈ Finset.Ioc 0 n, ‖a k‖ ^ 2 ≤ 2 * C * n := by
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      rcases n.eq_zero_or_pos with rfl | hn
      · simp
      have hhalf : ((n / 2 : ℕ) : ℝ) ≤ n / (2 : ℕ) :=
        Nat.cast_div_le
      rw [← Finset.sum_Ioc_consecutive _ (n / 2).zero_le (n.div_le_self 2)]
      refine (add_le_add (ih _ (n.div_lt_self hn one_lt_two)) (hdyadic n hn)).trans ?_
      push_cast at hhalf
      linarith [mul_le_mul_of_nonneg_left hhalf hC]
  exact ⟨2 * C, key⟩

variable [NeZero N]

/-- **The constant term at `∞` of a Maass cusp form vanishes**: `∫_0^1 F(t + iy) dt = 0` for every
`y > 0`, the integral over `[0, N]` being `N` times this one by `1`-periodicity. -/
lemma integral_eq_zero_of_mem_maassCuspSpace (hF : F ∈ maassCuspSpace N χ eigenvalue) (hy : 0 < y) :
    ∫ t in (0 : ℝ)..1, (F ∘ ofComplex) (t + y * Complex.I) = 0 := by
  rcases mem_maassCuspSpace_iff.mp hF with ⟨hF₁, -, -, -, hF₀⟩
  have hper : Periodic (fun t : ℝ ↦ (F ∘ ofComplex) (t + y * Complex.I)) 1 := fun t ↦ by
    have h : 0 < (t + y * Complex.I).im := by
      simpa using hy
    simpa [add_right_comm] using comp_add_one_of_mem_maassSpace hF₁ h
  have h₁ : ∫ t in (0 : ℝ)..0 + (N : ℤ) • (1 : ℝ), (F ∘ ofComplex) (t + y * Complex.I) =
      (N : ℤ) • ∫ t in (0 : ℝ)..0 + 1, (F ∘ ofComplex) (t + y * Complex.I) :=
    hper.intervalIntegral_add_zsmul_eq N 0 fun _ _ ↦
      (continuous_comp_add_mul_I hF₁.1 hy).intervalIntegrable _ _
  have h₂ : ∫ t in (0 : ℝ)..N, F (ofComplex (t + y * Complex.I)) = 0 := by
    simpa using hF₀ 1 y hy
  simpa [h₂, NeZero.ne N] using h₁

/-- **The Fourier expansion of a Maass cusp form** (LMFDB `mf.maass.mwf.fourierexpansion`) of weight
`0` on `Γ₀(N)` with character `χ` and eigenvalue `1/4 + R²`:
`F(x + iy) = ∑_{n ∈ ℤ} a(n) √y K_{iR}(2π|n|y) e^{2πinx}`, with `a(0) = 0`. -/
lemma exists_hasMaassFourierExpansion_of_mem_maassCuspSpace
    (hF : F ∈ maassCuspSpace N χ (maassEigenvalue R)) :
    ∃ a : ℤ → ℂ, a 0 = 0 ∧ HasMaassFourierExpansion (F ∘ ofComplex) R a :=
  exists_hasMaassFourierExpansion_of_mem_maassSpace (mem_maassCuspSpace_iff.mp hF).1 fun _ ↦
    integral_eq_zero_of_mem_maassCuspSpace hF

/-- **The second moment of the Fourier coefficients of a Maass cusp form** of weight `0` on `Γ₀(N)`
with a character: `∑_{1 ≤ k ≤ n} |a(k)|² = O(n)`. -/
lemma exists_sum_sq_norm_le_of_mem_maassCuspSpace (hF : F ∈ maassCuspSpace N χ eigenvalue)
    (h : HasMaassFourierExpansion (F ∘ ofComplex) R a) :
    ∃ C, ∀ n : ℕ, ∑ k ∈ Finset.Icc 1 n, ‖a k‖ ^ 2 ≤ C * n := by
  rcases exists_forall_norm_le_of_mem_maassCuspSpace hF with ⟨M, hM⟩
  have hF₁ : F ∈ maassSpace N χ eigenvalue :=
    (mem_maassCuspSpace_iff.mp hF).1
  exact h.exists_sum_sq_norm_le hF₁.1 (fun _ ↦ comp_add_one_of_mem_maassSpace hF₁) fun z ↦ by
    simpa using hM z

/-- **The second moment of the coefficients of an even Maass cusp form** (LMFDB
`mf.maass.mwf.coefficients`): for a Maass cusp form `F` of weight `0` on `Γ₀(N)` with the cosine
expansion `∑_{n ≥ 1} c(n) √y K_{iR}(2πny) cos(2πnx)`, `∑_{1 ≤ k ≤ n} |c(k)|² = O(n)`. -/
lemma HasMaassCosineExpansion.exists_sum_sq_norm_le
    (h : HasMaassCosineExpansion (F ∘ ofComplex) R c)
    (hF : F ∈ maassCuspSpace N χ (maassEigenvalue R)) :
    ∃ C, ∀ n : ℕ, ∑ k ∈ Finset.Icc 1 n, ‖c k.toPNat'‖ ^ 2 ≤ C * n := by
  rcases exists_hasMaassFourierExpansion_of_mem_maassCuspSpace hF with ⟨a, ha₀, ha⟩
  rcases exists_sum_sq_norm_le_of_mem_maassCuspSpace hF ha with ⟨C, hC⟩
  refine ⟨4 * C, fun n ↦ ?_⟩
  rw [h.unique (ha.hasMaassCosineExpansion h.isEvenMaassForm ha₀), mul_assoc]
  refine (mul_le_mul_of_nonneg_left (hC n) zero_le_four).trans_eq' ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  norm_num [PNat.toPNat'_coe (Finset.mem_Icc.mp hk).1, mul_pow]

/-- **The second moment of the coefficients of an odd Maass cusp form** (LMFDB
`mf.maass.mwf.coefficients`): for a Maass cusp form `F` of weight `0` on `Γ₀(N)` with the sine
expansion `∑_{n ≥ 1} c(n) √y K_{iR}(2πny) sin(2πnx)`, `∑_{1 ≤ k ≤ n} |c(k)|² = O(n)`. -/
lemma HasMaassSineExpansion.exists_sum_sq_norm_le (h : HasMaassSineExpansion (F ∘ ofComplex) R c)
    (hF : F ∈ maassCuspSpace N χ (maassEigenvalue R)) :
    ∃ C, ∀ n : ℕ, ∑ k ∈ Finset.Icc 1 n, ‖c k.toPNat'‖ ^ 2 ≤ C * n := by
  rcases exists_hasMaassFourierExpansion_of_mem_maassCuspSpace hF with ⟨a, ha₀, ha⟩
  rcases exists_sum_sq_norm_le_of_mem_maassCuspSpace hF ha with ⟨C, hC⟩
  refine ⟨4 * C, fun n ↦ ?_⟩
  rw [h.unique (ha.hasMaassSineExpansion h.isOddMaassForm ha₀), mul_assoc]
  refine (mul_le_mul_of_nonneg_left (hC n) zero_le_four).trans_eq' ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  norm_num [PNat.toPNat'_coe (Finset.mem_Icc.mp hk).1, mul_pow]

/-- **The Dirichlet series of an even Maass cusp form converges absolutely for `Re s > 1`** (LMFDB
`mf.maass.mwf.coefficients`): for a Maass cusp form `F` of weight `0` on `Γ₀(N)` with the cosine
expansion `∑_{n ≥ 1} c(n) √y K_{iR}(2πny) cos(2πnx)`, the series `∑ c(n) n^{-s}` converges
absolutely for `Re s > 1`. -/
lemma HasMaassCosineExpansion.LSeriesSummable_coeff
    (h : HasMaassCosineExpansion (F ∘ ofComplex) R c)
    (hF : F ∈ maassCuspSpace N χ (maassEigenvalue R)) (hs : 1 < s.re) :
    LSeriesSummable (fun n ↦ c n.toPNat') s :=
  LSeriesSummable_of_sum_sq_norm_le (h.exists_sum_sq_norm_le hF) hs

/-- **The Dirichlet series of an odd Maass cusp form converges absolutely for `Re s > 1`** (LMFDB
`mf.maass.mwf.coefficients`): for a Maass cusp form `F` of weight `0` on `Γ₀(N)` with the sine
expansion `∑_{n ≥ 1} c(n) √y K_{iR}(2πny) sin(2πnx)`, the series `∑ c(n) n^{-s}` converges
absolutely for `Re s > 1`. -/
lemma HasMaassSineExpansion.LSeriesSummable_coeff (h : HasMaassSineExpansion (F ∘ ofComplex) R c)
    (hF : F ∈ maassCuspSpace N χ (maassEigenvalue R)) (hs : 1 < s.re) :
    LSeriesSummable (fun n ↦ c n.toPNat') s :=
  LSeriesSummable_of_sum_sq_norm_le (h.exists_sum_sq_norm_le hF) hs

end UpperHalfPlane
