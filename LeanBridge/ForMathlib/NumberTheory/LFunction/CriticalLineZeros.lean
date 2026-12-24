import LeanBridge.ForMathlib.NumberTheory.LFunction.FirstZeros

/-!
# The zeros of the Riemann zeta function on the critical line

This file counts the zeros of `ζ` on the critical line and derives, from the Riemann hypothesis, the
two facts that the LMFDB knowl `lfunction.riemann` reports: the first `10 ^ 13` zeros lie on the
critical line, and at least `41 / 100` of the zeros do.

Let `N(T)` be Tau Ceti's `riemannZetaData.zeroCountingFunction T`, the number of zeros of `ξ` with
`0 < Im s ≤ T`, counted with multiplicity, and let `N₀(T)` be the number of those on the critical
line. The first `n` zeros ordered by ordinate are the zeros of ordinate at most `T` for the largest
`T` with `N(T) ≤ n`, so the first statement is stated for every `T` with `N(T) ≤ 10 ^ 13`; this
avoids an enumeration of the zeros, which is not canonical when two zeros share an ordinate.

## Main definitions

* `riemannZetaCriticalLineZeroCount`: the number `N₀(T)` of zeros of `ζ` with `Re s = 1 / 2` and
  `0 < Im s ≤ T`, counted with multiplicity.

## Main results

* `riemannZetaCriticalLineZeroCount_le`: `N₀(T) ≤ N(T)`.
* `RiemannHypothesis.riemannZetaCriticalLineZeroCount_eq`: under the Riemann hypothesis,
  `N₀(T) = N(T)`.
* `RiemannHypothesis.re_eq_one_half_of_zeroCountingFunction_le` (LMFDB `lfunction.riemann`): under
  the Riemann hypothesis, the first `10 ^ 13` zeros lie on the critical line.
* `RiemannHypothesis.mul_zeroCountingFunction_le` (LMFDB `lfunction.riemann`): under the Riemann
  hypothesis, `41 / 100 · N(T) ≤ N₀(T)` for every `T`.
* `RiemannHypothesis.re_eq_one_half_of_riemannXi_eq_zero`: under the Riemann hypothesis, every zero
  of `ξ` lies on the critical line.
-/

open Complex Set TauCeti LFunctions

variable {T : ℝ} {s : ℂ}

/-- The number `N₀(T)` of zeros of `ζ` on the critical line `Re s = 1 / 2` with `0 < Im s ≤ T`,
counted with multiplicity as zeros of the completed zeta function. -/
noncomputable def riemannZetaCriticalLineZeroCount (T : ℝ) : ℕ :=
  zeroCount completedRiemannZeta univ ({1 / 2} ×ℂ Ioc 0 T)

private lemma riemannZetaCriticalLineZeroCount_add (T : ℝ) : riemannZetaCriticalLineZeroCount T +
    zeroCount completedRiemannZeta univ (Icc 0 1 ×ℂ Ioc 0 T \ {1 / 2} ×ℂ Ioc 0 T) =
      riemannZetaData.zeroCountingFunction T :=
  zeroCount_add_sdiff (reProdIm_subset_iff.mpr <| prod_mono_left <| by norm_num) <|
    zeroCount_support_finite_of_subset_reProdIm_Icc (subset_univ _) <|
      reProdIm_subset_iff.mpr <| prod_mono_right Ioc_subset_Icc_self

/-- The zeros on the critical line are among all the zeros: `N₀(T) ≤ N(T)`. -/
lemma riemannZetaCriticalLineZeroCount_le (T : ℝ) :
    riemannZetaCriticalLineZeroCount T ≤ riemannZetaData.zeroCountingFunction T :=
  riemannZetaCriticalLineZeroCount_add T ▸ Nat.le_add_right _ _

namespace RiemannHypothesis

/-- Under the Riemann hypothesis, every zero of `ξ` lies on the critical line. -/
lemma re_eq_one_half_of_riemannXi_eq_zero (hRH : RiemannHypothesis) (hs : riemannXi s = 0) :
    s.re = 1 / 2 :=
  have hs : riemannZeta s = 0 ∧ s.re ∈ Ioo 0 1 := riemannXi_eq_zero_iff.mp hs
  hRH s hs.1 (fun ⟨n, hn⟩ ↦ by norm_num [hn] at hs; linarith [n.cast_nonneg (α := ℝ)]) fun h ↦
    by norm_num [h] at hs

/-- Under the Riemann hypothesis, all the zeros counted by `N(T)` lie on the critical line:
`N₀(T) = N(T)`. -/
lemma riemannZetaCriticalLineZeroCount_eq (hRH : RiemannHypothesis) (T : ℝ) :
    riemannZetaCriticalLineZeroCount T = riemannZetaData.zeroCountingFunction T := by
  rw [← riemannZetaCriticalLineZeroCount_add, zeroCount_def, finsum_mem_of_eqOn_zero, add_zero]
  intro s hs
  by_contra h
  exact hs.2 ⟨hRH.re_eq_one_half_of_riemannXi_eq_zero <|
    riemannXi_eq_zero_iff_zetaZeroMult_ne_zero.mpr h, hs.1.2⟩

/-- **The first `10 ^ 13` zeros of `ζ` lie on the critical line** (LMFDB `lfunction.riemann`),
under the Riemann hypothesis: if `N(T) ≤ 10 ^ 13`, then every zero of `ξ` with `0 < Im s ≤ T` has
`Re s = 1 / 2`. -/
lemma re_eq_one_half_of_zeroCountingFunction_le (hRH : RiemannHypothesis)
    (_ : riemannZetaData.zeroCountingFunction T ≤ 10 ^ 13) (hs : riemannXi s = 0)
    (_ : s.im ∈ Ioc 0 T) : s.re = 1 / 2 :=
  hRH.re_eq_one_half_of_riemannXi_eq_zero hs

/-- **At least `41 %` of the zeros of `ζ` lie on the critical line** (LMFDB `lfunction.riemann`),
under the Riemann hypothesis: `41 / 100 · N(T) ≤ N₀(T)` for every `T`. -/
lemma mul_zeroCountingFunction_le (hRH : RiemannHypothesis) (T : ℝ) : 41 / 100 *
    (riemannZetaData.zeroCountingFunction T : ℝ) ≤ riemannZetaCriticalLineZeroCount T := by
  rw [hRH.riemannZetaCriticalLineZeroCount_eq]
  linarith [(riemannZetaData.zeroCountingFunction T).cast_nonneg (α := ℝ)]

end RiemannHypothesis
