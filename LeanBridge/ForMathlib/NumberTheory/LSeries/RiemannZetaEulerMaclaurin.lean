import TauCeti.Analysis.Asymptotics.Sum.PowerSum
import TauCeti.NumberTheory.ZetaValues
import TauCeti.RingTheory.Binomial

/-!
# An explicit Euler–Maclaurin bound for the Riemann zeta function

For `N ≥ 1`, the Euler–Maclaurin formula approximates `ζ(s)` by the sum of the `n ^ (-s)` over
`1 ≤ n < N` and the correction terms `N ^ (-s) / 2`, `N ^ (1 - s) / (s - 1)` and
`(s / 12) N ^ (-s - 1)`. Tau Ceti proves the exact formula of every order, with the remainder as an
integral of a periodised Bernoulli function (`TauCeti.sum_Ico_cpow_eq_riemannZeta_add`). This file
takes order four, where the formula holds for `Re s > -3`, and bounds the remainder by an explicit
multiple of `N ^ (-Re s - 3)`.

This gives a criterion for `Re ζ(σ + i T) > 0` that covers all `1 / 2 ≤ σ ≤ 2` at once and depends
only on the finitely many cosines `cos (T log n)` with `1 ≤ n < N`. If their partial sums are
nonnegative, then by partial summation the sum of the `n ^ (-σ) cos (T log n)` is at least
`N ^ (-σ)` times their total. Every error term is a multiple of `N ^ (-σ)` too, so it is enough that
the total exceeds an explicit function of `T` and `N`. For small `T` a few cosines suffice, and then
the argument of `ζ` stays between `-π / 2` and `π / 2` on the segment from `2 + i T` to
`1 / 2 + i T`.

## Main results

* `norm_riemannZeta_sub_eulerMaclaurin_le`: the Euler–Maclaurin approximation to `ζ(s)` of order
  four, with an explicit error bound for `Re s > -3`.
* `norm_riemannZeta_sub_sum_cpow_le`: an explicit bound for the distance from `ζ(s)` to the partial
  sum of the `n ^ (-s)`, for `1 / 2 ≤ Re s ≤ 2` and `Im s > 0`.
* `re_riemannZeta_pos_of_lt_sum_cos`: the criterion for `Re ζ(s) > 0` on `1 / 2 ≤ Re s ≤ 2`.

## References

* H. M. Edwards, *Riemann's Zeta Function*, Academic Press, 1974, §6.4.
-/

open Complex Finset TauCeti

variable {s : ℂ} {N : ℕ}

/-- The Euler–Maclaurin formula of order four for `ζ(s)` with its exact remainder, for `Re s > -3`
and `s ≠ 1`. The integrand is the fourth Bernoulli polynomial at the fractional part of `x`, times
`x ^ (-s - 4)`. -/
lemma riemannZeta_sub_eulerMaclaurin_eq (hN : N ≠ 0) (hs : -3 < s.re) (hs₁ : s ≠ 1) :
    riemannZeta s - (∑ n ∈ Ico 1 N, (n : ℂ) ^ (-s) + N ^ (-s) / 2 + N ^ (1 - s) / (s - 1) +
      s / 12 * N ^ (-s - 1)) = -(s * (s + 1) * (s + 2)) * (N ^ (-s - 3) / 720 + (s + 3) / 24 *
          ∫ x in Set.Ioi (N : ℝ), (bernoulliFun 4 (Int.fract x) : ℂ) * x ^ (-s - 4)) := by
  have hs₂ : 1 - s ≠ 0 := sub_ne_zero.mpr hs₁.symm
  have h₁ : 1 - s - 2 = -s - 1 := by ring1
  have h₂ : 1 - s - 4 = -s - 3 := by ring1
  rw [sum_Ico_cpow_eq_riemannZeta_add (k := 4) (neg_inj.not.mpr hs₁) (by norm_num)
    (by grind [neg_re]) <| Nat.pos_of_ne_zero hN]
  simp [sum_range_succ, neg_add_eq_sub, h₁, h₂,
    Ring.choose_eq_inv_factorial_mul_eval_descPochhammer, descPochhammer_succ_eval]
  field_simp
  ring1

/-- **The Euler–Maclaurin approximation to `ζ(s)` of order four, with an explicit error bound**: for
`N ≥ 1`, `Re s > -3` and `s ≠ 1`, the value `ζ(s)` differs from the sum of the `n ^ (-s)` over
`1 ≤ n < N` plus `N ^ (-s) / 2 + N ^ (1 - s) / (s - 1) + (s / 12) N ^ (-s - 1)` by at most
`(|s (s + 1) (s + 2)| / 720) N ^ (-Re s - 3) (1 + |s + 3| / (Re s + 3))`. -/
lemma norm_riemannZeta_sub_eulerMaclaurin_le (hN : N ≠ 0) (hs : -3 < s.re) (hs₁ : s ≠ 1) :
    ‖riemannZeta s - (∑ n ∈ Ico 1 N, (n : ℂ) ^ (-s) + N ^ (-s) / 2 + N ^ (1 - s) / (s - 1) +
      s / 12 * N ^ (-s - 1))‖ ≤
      ‖s * (s + 1) * (s + 2)‖ / 720 * N ^ (-s.re - 3) * (1 + ‖s + 3‖ / (s.re + 3)) := by
  have hN₀ : 0 < N := Nat.pos_of_ne_zero hN
  have h : (-s).re + 1 - (4 : ℕ) = -s.re - 3 := by grind [neg_re]
  rw [riemannZeta_sub_eulerMaclaurin_eq hN hs hs₁, norm_mul]
  refine (mul_le_mul_of_nonneg_left (norm_add_le_of_le (norm_div ..).le <| norm_mul_le_of_le
    (norm_div ..).le <| norm_integral_bernoulliFun_fract_mul_cpow_le (by grind)
      (abs_bernoulliFun_even_fract_le 2) <| Nat.cast_pos.mpr hN₀) <| norm_nonneg _).trans_eq ?_
  rw [h, norm_natCast_cpow_of_pos hN₀]
  simp
  ring1

/-- **An explicit bound for the distance from `ζ(s)` to a partial sum of its Dirichlet series**: for
`N ≥ 1`, `1 / 2 ≤ σ ≤ 2` and `T > 0`, the value `ζ(σ + i T)` differs from the sum of the
`n ^ (-σ - i T)` over `1 ≤ n < N` by at most `N ^ (-σ)` times
`1 / 2 + N / T + (T + 2) / (12 N) + (T + 2) (T + 3) (T + 4) (T + 7) / (2520 N ^ 3)`. -/
lemma norm_riemannZeta_sub_sum_cpow_le (hN : N ≠ 0) (hs : s.re ∈ Set.Icc (1 / 2) 2)
    (hs₀ : 0 < s.im) : ‖riemannZeta s - ∑ n ∈ Ico 1 N, (n : ℂ) ^ (-s)‖ ≤ N ^ (-s.re) *
        (1 / 2 + N / s.im + (s.im + 2) / (12 * N) +
          (s.im + 2) * (s.im + 3) * (s.im + 4) * (s.im + 7) / (2520 * N ^ 3)) := by
  have hN₀ : 0 < N := Nat.pos_of_ne_zero hN
  have hs₁ : s ≠ 1 := fun h ↦ by simp [h] at hs₀
  have hs₂ : 0 < s.re + 3 := by linarith [hs.1]
  have h₀ : ‖s‖ ≤ s.re + s.im := by
    simpa [abs_of_pos, hs₀, one_half_pos.trans_le hs.1] using norm_le_abs_re_add_abs_im s
  have h₁ : ‖s + 1‖ ≤ ‖s‖ + 1 := by simpa using norm_add_le s 1
  have h₂ : ‖s + 2‖ ≤ ‖s‖ + 2 := by simpa using norm_add_le s 2
  have h₃ : ‖s + 3‖ ≤ ‖s‖ + 3 := by simpa using norm_add_le s 3
  have h₄ : ‖s + 3‖ / (s.re + 3) ≤ 1 + 2 * s.im / 7 := by
    rw [div_le_iff₀ hs₂]
    nlinarith [hs.1]
  have h₅ : s.im ≤ ‖s - 1‖ := by simpa [abs_of_pos hs₀] using abs_im_le_norm (s - 1)
  have hz : riemannZeta s - ∑ n ∈ Ico 1 N, (n : ℂ) ^ (-s) = riemannZeta s -
      (∑ n ∈ Ico 1 N, (n : ℂ) ^ (-s) + N ^ (-s) / 2 + N ^ (1 - s) / (s - 1) +
        s / 12 * N ^ (-s - 1)) + N ^ (-s) * (1 / 2 + N / (s - 1) + s / (12 * N)) := by
    simp [cpow_sub, hN, cpow_neg]
    field_simp
    ring1
  rw [hz]
  refine (norm_add_le_of_le (norm_riemannZeta_sub_eulerMaclaurin_le hN (by linarith) hs₁)
    (norm_mul_le_of_le (norm_natCast_cpow_of_pos hN₀ _).le norm_add₃_le)).trans ?_
  trans (s.im + 2) * (s.im + 3) * (s.im + 4) / 720 * (N ^ (-s.re) / N ^ 3) *
    (1 + (1 + 2 * s.im / 7)) + N ^ (-s.re) * (1 / 2 + N / s.im + (s.im + 2) / (12 * N))
  · simp only [norm_mul, Real.rpow_sub <| Nat.cast_pos.mpr hN₀, Real.rpow_ofNat, neg_re, norm_div,
      norm_one, norm_ofNat, norm_natCast]
    gcongr <;> linarith [hs.2]
  · refine Eq.le ?_
    field_simp
    ring1

/-- The real part of `N ^ (-σ - i T)` is `N ^ (-σ) cos (T log N)`, for `N ≥ 1`. -/
lemma re_natCast_cpow_neg (hN : N ≠ 0) :
    ((N : ℂ) ^ (-s)).re = N ^ (-s.re) * Real.cos (s.im * Real.log N) := by
  simp [cpow_def_of_ne_zero, hN, exp_re, ← natCast_log, Real.rpow_def_of_pos, Nat.pos_of_ne_zero,
    mul_comm]

/-- Partial summation: if the cosines `cos (T log n)` have nonnegative partial sums for `1 ≤ n < N`,
then the real part of the sum of the `n ^ (-σ - i T)` over `1 ≤ n < N` is at least `N ^ (-σ)` times
their total, for `σ ≥ 0`. -/
lemma rpow_neg_mul_sum_cos_le_re_sum_cpow (hs : 0 ≤ s.re)
    (hcos : ∀ m ≤ N, 0 ≤ ∑ n ∈ Ico 1 m, Real.cos (s.im * Real.log n)) :
    N ^ (-s.re) * ∑ n ∈ Ico 1 N, Real.cos (s.im * Real.log n) ≤
      (∑ n ∈ Ico 1 N, (n : ℂ) ^ (-s)).re := by
  induction N with
  | zero => simp
  | succ N hN =>
    rcases N.eq_zero_or_pos with rfl | hN₀
    · simp
    refine (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos (Nat.cast_pos.mpr hN₀)
      (Nat.cast_le.mpr N.le_succ) <| neg_nonpos.mpr hs) <| hcos _ le_rfl).trans ?_
    rw [sum_Ico_succ_top hN₀, sum_Ico_succ_top hN₀, add_re, re_natCast_cpow_neg hN₀.ne']
    linarith [hN fun m hm ↦ hcos m <| hm.trans N.le_succ]

/-- **A criterion for `Re ζ(σ + i T) > 0`** that depends only on `T > 0` and holds for all
`1 / 2 ≤ σ ≤ 2` at once: it is enough that the cosines `cos (T log n)` have nonnegative partial sums
for `1 ≤ n < N`, and that their total exceeds
`1 / 2 + N / T + (T + 2) / (12 N) + (T + 2) (T + 3) (T + 4) (T + 7) / (2520 N ^ 3)`. -/
lemma re_riemannZeta_pos_of_lt_sum_cos (hs : s.re ∈ Set.Icc (1 / 2) 2) (hs₀ : 0 < s.im)
    (hcos : ∀ m ≤ N, 0 ≤ ∑ n ∈ Ico 1 m, Real.cos (s.im * Real.log n)) (h : 1 / 2 + N / s.im +
      (s.im + 2) / (12 * N) + (s.im + 2) * (s.im + 3) * (s.im + 4) * (s.im + 7) / (2520 * N ^ 3) <
        ∑ n ∈ Ico 1 N, Real.cos (s.im * Real.log n)) : 0 < (riemannZeta s).re := by
  have hN : N ≠ 0 := by
    rintro rfl
    norm_num at h
  have hre : (∑ n ∈ Ico 1 N, (n : ℂ) ^ (-s)).re - (riemannZeta s).re ≤
      ‖riemannZeta s - ∑ n ∈ Ico 1 N, (n : ℂ) ^ (-s)‖ :=
    norm_sub_rev (riemannZeta s) _ ▸ re_le_norm _
  linarith [norm_riemannZeta_sub_sum_cpow_le hN hs hs₀,
    rpow_neg_mul_sum_cos_le_re_sum_cpow (by linarith [hs.1]) hcos, mul_lt_mul_of_pos_left h <|
      Real.rpow_pos_of_pos (Nat.cast_pos.mpr <| Nat.pos_of_ne_zero hN) (-s.re)]
