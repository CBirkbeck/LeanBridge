import LeanBridge.ForMathlib.NumberTheory.LFunction.RiemannVonMangoldt
import LeanBridge.ForMathlib.NumberTheory.LFunction.RiemannXiOrder
import LeanBridge.ForMathlib.NumberTheory.LSeries.RiemannZetaEulerMaclaurin
import TauCeti.NumberTheory.ExplicitBounds.VerifiedZeros.Basic
import TauCeti.NumberTheory.LFunctions.Zeros.Completion.RiemannZeta.Multiplicity

/-!
# The first three zeros of the Riemann zeta function

This file proves that the first three zeros of Riemann's function `ξ(s)` lie on the critical line
`Re s = 1 / 2` and are simple. Precisely, `ξ` has exactly three zeros with `0 ≤ Im s ≤ 138 / 5`.
They are `1 / 2 + i γ` with one `γ` in each of the intervals `(0, 71 / 4)`, `(71 / 4, 23)` and
`(23, 138 / 5)`, and the derivative of `ζ` does not vanish at them.

The zeros are counted by Backlund's method. Let `N(T)` be the number of zeros with `0 < Im s ≤ T`,
counted with multiplicity. The Riemann–von Mangoldt formula is `N(T) = θ(T) / π + 1 + S(T)`, where
`θ` is the Riemann–Siegel theta function and `π S(T)` is the variation of the argument of `ζ` along
the path `2 → 2 + i T → 1 / 2 + i T`. If `Re ζ > 0` on the path, then `|S(T)| < 1 / 2`, so `N(T)` is
the integer nearest to `θ(T) / π + 1`. On the vertical part `Re ζ > 0` for every `T`. On the
horizontal part it follows at the heights `71 / 4`, `23` and `138 / 5` from the Euler–Maclaurin
formula with at most five terms of the Dirichlet series. Stirling's formula for `θ` then gives the
values `1`, `2` and `3` of `N(T)`.

So each interval contains the ordinate of exactly one zero `ρ`, and `ρ` is simple. The reflection
`1 - conj ρ` is a zero with the same ordinate, so it is `ρ`, and `Re ρ = 1 / 2`. No numerical value
of a zero is used.

## Main results

* `riemannZetaData_zeroCountingFunction_eq_round`: `N(T)` is the integer nearest to `θ(T) / π + 1`
  if `Re ζ(σ + i T) > 0` for all `1 / 2 ≤ σ ≤ 2`.
* `riemannZetaData_zeroCountingFunction_seventyOne_div_four`,
  `riemannZetaData_zeroCountingFunction_twentyThree` and
  `riemannZetaData_zeroCountingFunction_oneHundredThirtyEight_div_five`: the values `1`, `2` and `3`
  of `N(T)` at `T = 71 / 4`, `23` and `138 / 5`.
* `exists_setOfPred_riemannXi_eq_zero_eq_singleton`: if `N(T) = N(S) + 1`, then `ξ` has exactly one
  zero with ordinate in `(S, T]`, and it is on the critical line.
* `exists_setOfPred_riemannXi_eq_zero_eq_insert` (LMFDB `lfunction.riemann`,
  `lfunction.history.riemanns_memoir`): the first three zeros of `ξ` lie on the critical line.
* `riemannHypothesisUpTo_oneHundredThirtyEight_div_five`: the Riemann hypothesis up to height
  `138 / 5`.
* `deriv_riemannZeta_ne_zero_of_im_mem_Ioc`: the zeros of `ζ` with `0 < Im s ≤ 138 / 5` are simple.

## References

* H. M. Edwards, *Riemann's Zeta Function*, Academic Press, 1974, §6.6.
* P. Moree, I. Petrykiewicz, A. Sedunova, *A computational history of prime numbers and Riemann
  zeros*, arXiv:1810.05244, §3.
-/

open Complex Set TauCeti LFunctions

open scoped ComplexConjugate Real

variable {S T : ℝ} {s : ℂ}

/-- The real part of `ζ(s)` is positive for `Re s ≥ 2`, because the Dirichlet series without its
first term is at most `ζ(2) - 1 < 1` in absolute value. -/
lemma re_riemannZeta_pos_of_two_le_re (hs : 2 ≤ s.re) : 0 < (riemannZeta s).re := by
  have hs₁ : 1 < s.re := one_lt_two.trans_le hs
  have hζ : HasSum (fun n : ℕ ↦ (1 / (n : ℂ) ^ s).re) (riemannZeta s).re := by
    rw [zeta_eq_tsum_one_div_nat_cpow hs₁]
    exact hasSum_re (summable_one_div_nat_cpow.mpr hs₁).hasSum
  have hn (n : ℕ) : 0 ≤ (1 / (n : ℂ) ^ s).re + 1 / (n : ℝ) ^ 2 := by
    rw [← neg_le_iff_add_nonneg]
    refine neg_le_of_abs_le <| (abs_re_le_norm _).trans ?_
    rcases n.eq_zero_or_pos with rfl | hn
    · simp [ne_zero_of_one_lt_re hs₁]
    rw [norm_div, norm_one, norm_natCast_cpow_of_pos hn, ← Real.rpow_two]
    gcongr
    exact_mod_cast hn
  have h : 1 + 1 ≤ (riemannZeta s).re + π ^ 2 / 6 := by
    simpa using le_hasSum (hζ.add hasSum_zeta_two) 1 fun n _ ↦ hn n
  nlinarith [Real.pi_pos, Real.pi_lt_d2]

/-- If `Re ζ(σ + i T) > 0` for all `1 / 2 ≤ σ ≤ 2`, then `|S(T)| < 1 / 2`, because the argument of
`ζ` stays between `-π / 2` and `π / 2` along the path `2 → 2 + i T → 1 / 2 + i T`. -/
lemma abs_riemannZetaS_lt_one_half (hT : 0 < T)
    (h : ∀ σ ∈ Icc (1 / 2 : ℝ) 2, 0 < (riemannZeta <| σ + T * I).re) :
    |riemannZetaS T| < 1 / 2 := by
  have hpos (t : ℝ) (ht : t ∈ Icc 0 2) : 0 < (riemannZeta <| riemannZetaSPath T t).re := by
    rcases le_total t 1 with ht₁ | ht₁
    · rw [riemannZetaSPath_of_le_one ht₁]
      exact re_riemannZeta_pos_of_two_le_re <| by simp
    · rw [riemannZetaSPath_of_one_le ht₁]
      simpa using h (2 - 3 / 2 * (t - 1)) ⟨by linarith [ht.2], by linarith⟩
  have hζ : ContinuousOn (riemannZeta ∘ riemannZetaSPath T) (Icc 0 2) := by
    refine analyticOn_riemannZeta.continuousOn.comp ?_ fun t _ ↦ riemannZetaSPath_ne_one hT.ne' t
    simpa using (isPiecewiseC1On_riemannZetaSPath T).continuousOn
  have harg : (arg ∘ riemannZeta ∘ riemannZetaSPath T) 0 = 0 := by
    simpa [riemannZeta_two] using arg_ofReal_of_nonneg <| sq_nonneg π
  rw [riemannZetaS_eq_sub_div_pi (fun σ hσ hζ ↦ ?_)
    (continuousOn_arg.comp hζ fun t ht ↦ .inl <| hpos t ht) fun t _ ↦ ?_, harg, sub_zero, abs_div,
    abs_of_pos Real.pi_pos, div_lt_iff₀ Real.pi_pos, one_div_mul_eq_div]
  · exact abs_arg_lt_pi_div_two_iff.mpr <| .inl <| hpos 2 <| by simp
  · simpa [hζ] using h σ ⟨hσ.1, hσ.2.le.trans one_le_two⟩
  · simpa [mul_comm] using (norm_mul_exp_arg_mul_I _).symm

/-- **Backlund's count of the zeros of `ζ`.** If `Re ζ(σ + i T) > 0` for all `1 / 2 ≤ σ ≤ 2`, then
the number `N(T)` of zeros with `0 < Im s ≤ T` is the integer nearest to `θ(T) / π + 1`. -/
lemma riemannZetaData_zeroCountingFunction_eq_round (hT : 0 < T)
    (h : ∀ σ ∈ Icc (1 / 2 : ℝ) 2, 0 < (riemannZeta <| σ + T * I).re) :
    (riemannZetaData.zeroCountingFunction T : ℤ) = round (riemannSiegelTheta T / π + 1) := by
  have hS : |riemannZetaS T| < 1 / 2 := abs_riemannZetaS_lt_one_half hT h
  rw [abs_lt] at hS
  rw [eq_comm, round_eq_iff, Int.cast_natCast,
    riemannZetaData_zeroCountingFunction_eq hT fun σ hσ hζ ↦ ?_]
  · constructor <;> linarith
  · simpa [hζ] using h σ ⟨hσ.1, hσ.2.le.trans one_le_two⟩

/-- If `x` is within `d` of `2 π k`, then `cos x ≥ 1 - d ^ 2 / 2`. The hypothesis uses the decimal
bounds `6.283184 < 2 π < 6.283186`. -/
private lemma one_sub_sq_div_two_le_cos_of_mem_Icc {x d : ℝ} (k : ℕ)
    (hx : x ∈ Icc (k * 6.283186 - d) (k * 6.283184 + d)) : 1 - d ^ 2 / 2 ≤ Real.cos x := by
  have h₁ : -d ≤ x - k * (2 * π) := by nlinarith [hx.1, Real.pi_lt_d6]
  have h₂ : x - k * (2 * π) ≤ d := by nlinarith [hx.2, Real.pi_gt_d6]
  rw [← Real.cos_sub_nat_mul_two_pi x k]
  linarith [Real.one_sub_sq_div_two_le_cos (x := x - k * (2 * π)), sq_le_sq' h₁ h₂]

/-- `Re ζ(σ + i T) > 0` for `1 / 2 ≤ σ ≤ 2` and `T = 71 / 4`, `23` or `138 / 5`. For these `T`, the
number `T log n` is close to a multiple of `2 π` for most of the first few `n`. -/
private lemma re_riemannZeta_pos_of_im_eq (hs : s.re ∈ Icc (1 / 2) 2)
    (hT : s.im = 71 / 4 ∨ s.im = 23 ∨ s.im = 138 / 5) : 0 < (riemannZeta s).re := by
  rcases hT with hT | hT | hT
  · have h₂ : 1 - (3 / 10) ^ 2 / 2 ≤ Real.cos (71 / 4 * Real.log 2) := by
      refine one_sub_sq_div_two_le_cos_of_mem_Icc 2 ⟨?_, ?_⟩ <;> push_cast <;>
        linarith [Real.log_two_gt_d9, Real.log_two_lt_d9]
    have h₃ : 1 - (7 / 10) ^ 2 / 2 ≤ Real.cos (71 / 4 * Real.log 3) := by
      refine one_sub_sq_div_two_le_cos_of_mem_Icc 3 ⟨?_, ?_⟩ <;> push_cast <;>
        linarith [Real.log_three_gt_d9, Real.log_three_lt_d9]
    refine re_riemannZeta_pos_of_lt_sum_cos (N := 4) hs (by linarith) (fun m hm ↦ ?_) ?_
    · interval_cases m <;> simp [Finset.sum_Ico_succ_top, hT] <;> linarith
    · simp [Finset.sum_Ico_succ_top, hT]
      linarith
  · have h₂ : -1 ≤ Real.cos (23 * Real.log 2) := Real.neg_one_le_cos _
    have h₃ : 1 - (1 / 5) ^ 2 / 2 ≤ Real.cos (23 * Real.log 3) := by
      refine one_sub_sq_div_two_le_cos_of_mem_Icc 4 ⟨?_, ?_⟩ <;> push_cast <;>
        linarith [Real.log_three_gt_d9, Real.log_three_lt_d9]
    have h₄ : 1 - (1 / 2) ^ 2 / 2 ≤ Real.cos (23 * Real.log 4) := by
      refine one_sub_sq_div_two_le_cos_of_mem_Icc 5 ⟨?_, ?_⟩ <;> push_cast <;>
        linarith [Real.log_four_eq, Real.log_two_gt_d9, Real.log_two_lt_d9]
    have h₅ : 1 - (7 / 10) ^ 2 / 2 ≤ Real.cos (23 * Real.log 5) := by
      refine one_sub_sq_div_two_le_cos_of_mem_Icc 6 ⟨?_, ?_⟩ <;> push_cast <;>
        linarith [Real.log_five_gt_d9, Real.log_five_lt_d9]
    refine re_riemannZeta_pos_of_lt_sum_cos (N := 6) hs (by linarith) (fun m hm ↦ ?_) ?_
    · interval_cases m <;> simp [Finset.sum_Ico_succ_top, hT] <;> linarith
    · simp [Finset.sum_Ico_succ_top, hT]
      linarith
  · have h₂ : 1 - (3 / 10) ^ 2 / 2 ≤ Real.cos (138 / 5 * Real.log 2) := by
      refine one_sub_sq_div_two_le_cos_of_mem_Icc 3 ⟨?_, ?_⟩ <;> push_cast <;>
        linarith [Real.log_two_gt_d9, Real.log_two_lt_d9]
    have h₃ : 1 - (11 / 10) ^ 2 / 2 ≤ Real.cos (138 / 5 * Real.log 3) := by
      refine one_sub_sq_div_two_le_cos_of_mem_Icc 5 ⟨?_, ?_⟩ <;> push_cast <;>
        linarith [Real.log_three_gt_d9, Real.log_three_lt_d9]
    have h₄ : 1 - (3 / 5) ^ 2 / 2 ≤ Real.cos (138 / 5 * Real.log 4) := by
      refine one_sub_sq_div_two_le_cos_of_mem_Icc 6 ⟨?_, ?_⟩ <;> push_cast <;>
        linarith [Real.log_four_eq, Real.log_two_gt_d9, Real.log_two_lt_d9]
    have h₅ : 1 - (1 / 2) ^ 2 / 2 ≤ Real.cos (138 / 5 * Real.log 5) := by
      refine one_sub_sq_div_two_le_cos_of_mem_Icc 7 ⟨?_, ?_⟩ <;> push_cast <;>
        linarith [Real.log_five_gt_d9, Real.log_five_lt_d9]
    refine re_riemannZeta_pos_of_lt_sum_cos (N := 6) hs (by linarith) (fun m hm ↦ ?_) ?_
    · interval_cases m <;> simp [Finset.sum_Ico_succ_top, hT] <;> linarith
    · simp [Finset.sum_Ico_succ_top, hT]
      linarith

/-- Explicit bounds for `(T / 2π) log (T / 2πe)`, from `1 - 4 / u ≤ log (u / 4) ≤ u / 4 - 1` for
`u = T / 2π`. -/
private lemma div_two_pi_mul_log_mem_Icc (hT : 0 < T) :
    T / (2 * π) * Real.log (T / (2 * π * Real.exp 1)) ∈
      Icc (11 * T / 50 - 4) (T ^ 2 / 150 - 9 * T / 100) := by
  have hu : 0 < T / (2 * π) := div_pos hT Real.two_pi_pos
  have hu₁ : 1591 / 10000 * T ≤ T / (2 * π) := by
    rw [le_div_iff₀ Real.two_pi_pos]
    nlinarith [Real.pi_lt_d6]
  have hu₂ : T / (2 * π) ≤ 1592 / 10000 * T := by
    rw [div_le_iff₀ Real.two_pi_pos]
    nlinarith [Real.pi_gt_d6]
  rw [← div_div T (2 * π)]
  generalize T / (2 * π) = u at hu hu₁ hu₂ ⊢
  have h₁ : Real.log (u / 4) = Real.log u - 2 * Real.log 2 := by
    rw [Real.log_div hu.ne' four_ne_zero, Real.log_four_eq]
  have h₂ : 1 - 4 / u ≤ Real.log (u / 4) := by
    simpa using Real.one_sub_inv_le_log_of_pos <| div_pos hu four_pos
  have h₃ : Real.log (u / 4) ≤ u / 4 - 1 := Real.log_le_sub_one_of_pos <| div_pos hu four_pos
  have h₄ : u * (4 / u) = 4 := mul_div_cancel₀ 4 hu.ne'
  rw [Real.log_div hu.ne' <| Real.exp_ne_zero 1, Real.log_exp]
  constructor <;> nlinarith [Real.log_two_gt_d9, Real.log_two_lt_d9]

/-- The value of `N(T)` at the heights `T = 71 / 4`, `23` and `138 / 5`, by Backlund's method. By
Stirling's formula for `θ(T)`, the hypothesis on `n` implies that `n` is the integer nearest to
`θ(T) / π + 1`. -/
private lemma riemannZetaData_zeroCountingFunction_eq_of_mem_Ioc {n : ℕ}
    (hT : T = 71 / 4 ∨ T = 23 ∨ T = 138 / 5)
    (hn : (n : ℝ) ∈ Ioc (T ^ 2 / 150 - 9 * T / 100 + 2 / 5) (11 * T / 50 - 21 / 8)) :
    riemannZetaData.zeroCountingFunction T = n := by
  have hT₁ : Real.exp 1 ≤ T := by rcases hT with rfl | rfl | rfl <;> linarith [Real.exp_one_lt_d9]
  have hT₀ : 0 < T := (Real.exp_pos 1).trans_le hT₁
  have hT₂ : 1 / (40 * T) ≤ 1 / 40 := by
    gcongr
    linarith [Real.add_one_le_exp 1]
  zify
  rw [riemannZetaData_zeroCountingFunction_eq_round hT₀ fun σ hσ ↦
    re_riemannZeta_pos_of_im_eq (by simpa using hσ) <| by simpa using hT, round_eq_iff]
  constructor <;> push_cast <;>
    linarith [hn.1, hn.2, (riemannSiegelTheta_div_pi_add_one_sub_bounds hT₁).1,
      (riemannSiegelTheta_div_pi_add_one_sub_bounds hT₁).2, (div_two_pi_mul_log_mem_Icc hT₀).1,
      (div_two_pi_mul_log_mem_Icc hT₀).2]

/-- **`ζ` has exactly one zero with `0 < Im s ≤ 71 / 4`**, counted with multiplicity. -/
lemma riemannZetaData_zeroCountingFunction_seventyOne_div_four :
    riemannZetaData.zeroCountingFunction (71 / 4) = 1 :=
  riemannZetaData_zeroCountingFunction_eq_of_mem_Ioc (.inl rfl) <| by norm_num

/-- **`ζ` has exactly two zeros with `0 < Im s ≤ 23`**, counted with multiplicity. -/
lemma riemannZetaData_zeroCountingFunction_twentyThree :
    riemannZetaData.zeroCountingFunction 23 = 2 :=
  riemannZetaData_zeroCountingFunction_eq_of_mem_Ioc (.inr <| .inl rfl) <| by norm_num

/-- **`ζ` has exactly three zeros with `0 < Im s ≤ 138 / 5`**, counted with multiplicity. -/
lemma riemannZetaData_zeroCountingFunction_oneHundredThirtyEight_div_five :
    riemannZetaData.zeroCountingFunction (138 / 5) = 3 :=
  riemannZetaData_zeroCountingFunction_eq_of_mem_Ioc (.inr <| .inr rfl) <| by norm_num

/-- The zeros of `ξ` are the points of nonzero multiplicity. -/
lemma riemannXi_eq_zero_iff_zetaZeroMult_ne_zero : riemannXi s = 0 ↔ zetaZeroMult s ≠ 0 := by
  simp [zetaZeroMult_ne_zero_iff_zetaEntireCompletion_eq_zero, ← two_mul_riemannXi]

/-- Riemann's function `ξ` has no real zeros. -/
lemma im_ne_zero_of_riemannXi_eq_zero (hs : riemannXi s = 0) : s.im ≠ 0 :=
  fun h ↦ zetaEntireCompletion_ne_zero_of_im_eq_zero h <| by rw [← two_mul_riemannXi, hs, mul_zero]

/-- For a set `A` of zeros of `ξ` with ordinates in `(S, T]`, the sum of the multiplicities over `A`
is at most `N(T) - N(S)`. -/
private lemma riemannZetaData_zeroCountingFunction_add_finsum_mem_le (hS : 0 ≤ S) (hST : S ≤ T)
    {A : Set ℂ} (hA : ∀ s ∈ A, riemannXi s = 0 ∧ s.im ∈ Ioc S T) :
    riemannZetaData.zeroCountingFunction S + ∑ᶠ s ∈ A, zetaZeroMult s ≤
      riemannZetaData.zeroCountingFunction T := by
  rw [riemannZetaData.zeroCountingFunction_eq_add hS hST, add_le_add_iff_left]
  refine zeroCount_mono (fun s hs ↦ ?_) <| zeroCount_support_finite_of_subset_reProdIm_Icc
    (subset_univ _) <| reProdIm_subset_iff.mpr <| prod_mono_right Ioc_subset_Icc_self
  exact ⟨Ioo_subset_Icc_self (riemannXi_eq_zero_iff.mp (hA s hs).1).2, (hA s hs).2⟩

/-- If `N(T) = N(S) + 1` for some `0 ≤ S ≤ T`, then every zero of `ξ` with ordinate in `(S, T]` is
simple. -/
lemma zetaZeroMult_eq_one_of_zeroCountingFunction_eq_add_one (hS : 0 ≤ S) (hST : S ≤ T)
    (h : riemannZetaData.zeroCountingFunction T = riemannZetaData.zeroCountingFunction S + 1)
    (hs : riemannXi s = 0) (hs₀ : s.im ∈ Ioc S T) : zetaZeroMult s = 1 := by
  have hle : riemannZetaData.zeroCountingFunction S + zetaZeroMult s ≤
      riemannZetaData.zeroCountingFunction T := by
    rw [← finsum_mem_singleton (f := zetaZeroMult)]
    exact riemannZetaData_zeroCountingFunction_add_finsum_mem_le hS hST <| by simpa using ⟨hs, hs₀⟩
  rw [riemannXi_eq_zero_iff_zetaZeroMult_ne_zero] at hs
  omega

/-- **A single zero between two heights lies on the critical line**: if `N(T) = N(S) + 1` for some
`0 ≤ S ≤ T`, then `ξ` has exactly one zero with ordinate in `(S, T]`. It lies on the critical line,
because its reflection `1 - conj s` is a zero with the same ordinate. -/
lemma exists_setOfPred_riemannXi_eq_zero_eq_singleton (hS : 0 ≤ S) (hST : S ≤ T)
    (h : riemannZetaData.zeroCountingFunction T = riemannZetaData.zeroCountingFunction S + 1) :
    ∃ γ ∈ Ioc S T, {s : ℂ | riemannXi s = 0 ∧ s.im ∈ Ioc S T} = {1 / 2 + γ * I} := by
  have hunique {z w : ℂ} (hz : riemannXi z = 0 ∧ z.im ∈ Ioc S T)
      (hw : riemannXi w = 0 ∧ w.im ∈ Ioc S T) : z = w := by
    by_contra hzw
    have hle : riemannZetaData.zeroCountingFunction S + (zetaZeroMult z + zetaZeroMult w) ≤
        riemannZetaData.zeroCountingFunction T := by
      rw [← finsum_mem_pair hzw]
      exact riemannZetaData_zeroCountingFunction_add_finsum_mem_le hS hST <| by simpa using ⟨hz, hw⟩
    rw [riemannXi_eq_zero_iff_zetaZeroMult_ne_zero] at hz hw
    omega
  have hcount : zeroCount riemannZetaData.completed univ (Icc 0 1 ×ℂ Ioc S T) ≠ 0 := by
    rw [riemannZetaData.zeroCountingFunction_eq_add hS hST] at h
    omega
  rcases exists_ne_zero_of_finsum_mem_ne_zero hcount with ⟨s, hs, hs₀⟩
  have hξ : riemannXi s = 0 ∧ s.im ∈ Ioc S T :=
    ⟨riemannXi_eq_zero_iff_zetaZeroMult_ne_zero.mpr hs₀, hs.2⟩
  have hξ₁ : riemannXi (1 - conj s) = 0 ∧ (1 - conj s).im ∈ Ioc S T := by
    refine ⟨?_, by simpa using hs.2⟩
    rwa [riemannXi_eq_zero_iff_zetaZeroMult_ne_zero, zetaZeroMult_one_sub_conj]
  have hre : s.re = 1 - s.re := by simpa using congr_arg re <| hunique hξ hξ₁
  have hs₁ : 1 / 2 + s.im * I = s := by
    refine Complex.ext ?_ <| by simp
    simp
    linarith
  refine ⟨s.im, hs.2, ?_⟩
  rw [hs₁]
  exact eq_singleton_iff_unique_mem.mpr ⟨hξ, fun z hz ↦ hunique hz hξ⟩

/-- If `T` is `71 / 4`, `23` or `138 / 5` and `N(T) = N(S) + 1`, then the ordinate of the only zero
of `ξ` with ordinate in `(S, T]` is less than `T`, because `Re ζ(1 / 2 + i T) > 0`. -/
private lemma exists_mem_Ioo_setOfPred_riemannXi_eq_zero_eq_singleton (hS : 0 ≤ S) (hST : S ≤ T)
    (hT : T = 71 / 4 ∨ T = 23 ∨ T = 138 / 5)
    (h : riemannZetaData.zeroCountingFunction T = riemannZetaData.zeroCountingFunction S + 1) :
    ∃ γ ∈ Ioo S T, {s : ℂ | riemannXi s = 0 ∧ s.im ∈ Ioc S T} = {1 / 2 + γ * I} := by
  rcases exists_setOfPred_riemannXi_eq_zero_eq_singleton hS hST h with ⟨γ, hγ, hξ⟩
  refine ⟨γ, ⟨hγ.1, hγ.2.lt_of_ne ?_⟩, hξ⟩
  rintro rfl
  exact (re_riemannZeta_pos_of_im_eq (by norm_num) <| by simpa using hT).ne' <|
    congr_arg re (riemannXi_eq_zero_iff.mp (hξ.ge <| mem_singleton _).1).1

/-- A zero of multiplicity one is a simple zero of `ζ`: the derivative does not vanish there. -/
lemma deriv_riemannZeta_ne_zero_of_zetaZeroMult_eq_one (hs : zetaZeroMult s = 1) :
    deriv riemannZeta s ≠ 0 := by
  have hs₀ : zetaZeroMult s ≠ 0 := hs.trans_ne one_ne_zero
  rcases zetaZeroMult_ne_zero_iff_riemannZeta_eq_zero.mp hs₀ with ⟨hζ, -, hs₁⟩
  rw [zetaZeroMult_eq_analyticOrderNatAt_riemannZeta <| Gammaℝ_ne_zero_of_re_pos
    (re_mem_Ioo_of_zetaZeroMult_ne_zero hs₀).1, analyticOrderNatAt] at hs
  rw [← (analyticOn_riemannZeta s hs₁).analyticOrderAt_sub_eq_one_iff_deriv_ne_zero]
  simpa [hζ] using hs

/-- **The first three zeros of the Riemann zeta function lie on the critical line** (LMFDB
`lfunction.riemann`, `lfunction.history.riemanns_memoir`): Riemann's function `ξ` has exactly three
zeros with `0 ≤ Im s ≤ 138 / 5`. They are `1 / 2 + i γ` with one `γ` in each of the intervals
`(0, 71 / 4)`, `(71 / 4, 23)` and `(23, 138 / 5)`. -/
lemma exists_setOfPred_riemannXi_eq_zero_eq_insert : ∃ γ₁ ∈ Ioo (0 : ℝ) (71 / 4),
    ∃ γ₂ ∈ Ioo (71 / 4 : ℝ) 23, ∃ γ₃ ∈ Ioo (23 : ℝ) (138 / 5),
      {s : ℂ | riemannXi s = 0 ∧ s.im ∈ Icc 0 (138 / 5)} =
        {1 / 2 + γ₁ * I, 1 / 2 + γ₂ * I, 1 / 2 + γ₃ * I} := by
  rcases exists_mem_Ioo_setOfPred_riemannXi_eq_zero_eq_singleton le_rfl (by norm_num) (.inl rfl)
    (by simp [riemannZetaData_zeroCountingFunction_seventyOne_div_four]) with ⟨γ₁, hγ₁, h₁⟩
  rcases exists_mem_Ioo_setOfPred_riemannXi_eq_zero_eq_singleton (S := 71 / 4) (by norm_num)
    (by norm_num) (.inr <| .inl rfl) (by rw [riemannZetaData_zeroCountingFunction_twentyThree,
      riemannZetaData_zeroCountingFunction_seventyOne_div_four]) with ⟨γ₂, hγ₂, h₂⟩
  rcases exists_mem_Ioo_setOfPred_riemannXi_eq_zero_eq_singleton (S := 23) (by norm_num)
    (by norm_num) (.inr <| .inr rfl) (by rw [riemannZetaData_zeroCountingFunction_twentyThree,
      riemannZetaData_zeroCountingFunction_oneHundredThirtyEight_div_five]) with ⟨γ₃, hγ₃, h₃⟩
  refine ⟨γ₁, hγ₁, γ₂, hγ₂, γ₃, hγ₃, ?_⟩
  rw [insert_eq, insert_eq, ← h₁, ← h₂, ← h₃]
  ext s
  grind [im_ne_zero_of_riemannXi_eq_zero]

/-- **The Riemann hypothesis holds up to height `138 / 5`**: every zero of `ζ` with `0 < Re s < 1`
and `|Im s| ≤ 138 / 5` lies on the critical line. -/
lemma riemannHypothesisUpTo_oneHundredThirtyEight_div_five : RiemannHypothesisUpTo (138 / 5) := by
  rw [riemannHypothesisUpTo_iff_pos_im]
  intro s hs hs₀ hs₁ him him'
  rcases exists_setOfPred_riemannXi_eq_zero_eq_insert with ⟨γ₁, -, γ₂, -, γ₃, -, h⟩
  rcases h.le ⟨riemannXi_eq_zero_iff.mpr ⟨hs, hs₀, hs₁⟩, him.le, him'⟩ with rfl | rfl | rfl <;> simp

/-- **The zeros of `ζ` with `0 < Im s ≤ 138 / 5` are simple**: `ζ'` does not vanish there. -/
lemma deriv_riemannZeta_ne_zero_of_im_mem_Ioc (hs : riemannZeta s = 0)
    (hs₀ : s.im ∈ Ioc 0 (138 / 5)) : deriv riemannZeta s ≠ 0 := by
  have hξ : riemannXi s = 0 := by
    rw [riemannXi_eq_zero_iff_zetaZeroMult_ne_zero, zetaZeroMult_ne_zero_iff_riemannZeta_eq_zero]
    exact ⟨hs, fun ⟨n, hn⟩ ↦ by simp [hn] at hs₀, fun h ↦ by simp [h] at hs₀⟩
  refine deriv_riemannZeta_ne_zero_of_zetaZeroMult_eq_one ?_
  rcases le_or_gt s.im (71 / 4) with h₁ | h₁
  · exact zetaZeroMult_eq_one_of_zeroCountingFunction_eq_add_one le_rfl (by norm_num)
      (by simp [riemannZetaData_zeroCountingFunction_seventyOne_div_four]) hξ ⟨hs₀.1, h₁⟩
  rcases le_or_gt s.im 23 with h₂ | h₂
  · exact zetaZeroMult_eq_one_of_zeroCountingFunction_eq_add_one (by norm_num) (by norm_num)
      (by rw [riemannZetaData_zeroCountingFunction_twentyThree,
        riemannZetaData_zeroCountingFunction_seventyOne_div_four]) hξ ⟨h₁, h₂⟩
  · exact zetaZeroMult_eq_one_of_zeroCountingFunction_eq_add_one (by norm_num) (by norm_num)
      (by rw [riemannZetaData_zeroCountingFunction_oneHundredThirtyEight_div_five,
        riemannZetaData_zeroCountingFunction_twentyThree]) hξ ⟨h₂, hs₀.2⟩
