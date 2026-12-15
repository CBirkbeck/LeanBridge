import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.NumberTheory.LSeries.Nonvanishing
import TauCeti.NumberTheory.LSeries.RiemannZeta.Basic

/-!
# The real zeros of the Riemann zeta function and the Riemann hypothesis

The only real zeros of the Riemann zeta function are the trivial zeros `-2, -4, -6, …`: there are no
other zeros with `re s ≤ 0` and none with `re s ≥ 1`, and `ζ` is negative on the interval `(0, 1)`.
So the Riemann hypothesis, which Mathlib states for the zeros that are not trivial
(`RiemannHypothesis`), is the statement that every zero that is not real has real part `1 / 2`, the
form of the LMFDB knowl `lfunction.history.euler`. Only this equivalence is proved here, not the
hypothesis: for a proof of it, Mathlib's docstring of `RiemannHypothesis` refers to the repository
`leanprover-community/riemann-hypothesis`, on which LeanBridge does not depend.

The same knowl quotes Euler's interpretations `1 + 2 + 3 + ⋯ = -1 / 12` and `1 + 4 + 9 + 16 + ⋯ = 0`
of two divergent series: they are the values of `ζ`, the continuation of `∑ n ^ (-s)`, at `s = -1`
and `s = -2`.

## Main results

* `riemannZeta_ofReal_eq_zero_iff`: the real zeros of the Riemann zeta function are the trivial
  zeros `-2 (n + 1)`.
* `riemannHypothesis_iff_im_ne_zero` (LMFDB `lfunction.history.euler`): the Riemann hypothesis says
  that every zero of the Riemann zeta function that is not real has real part `1 / 2`.
* `riemannZeta_neg_one` (LMFDB `lfunction.history.euler`): `ζ(-1) = -1 / 12`.
* `riemannZeta_neg_two` (LMFDB `lfunction.history.euler`): `ζ(-2) = 0`.
-/

open scoped ComplexOrder

/-- **The real zeros of the Riemann zeta function are the trivial zeros** `-2, -4, -6, …`. -/
lemma riemannZeta_ofReal_eq_zero_iff {x : ℝ} : riemannZeta x = 0 ↔ ∃ n : ℕ, x = -2 * (n + 1) := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hx : (x : ℂ).re ≤ 0 := le_of_not_gt fun hx ↦ by
      rcases lt_or_ge x 1 with hx₁ | hx₁
      · exact (TauCeti.riemannZeta_lt_zero hx hx₁).ne h
      · exact absurd h (riemannZeta_ne_zero_of_one_le_re hx₁)
    exact_mod_cast (riemannZeta_eq_zero_iff_of_re_nonpos hx).mp h
  · rintro ⟨n, rfl⟩
    exact_mod_cast riemannZeta_neg_two_mul_nat_add_one n

/-- **The Riemann hypothesis for the zeros that are not real** (LMFDB `lfunction.history.euler`):
Mathlib's `RiemannHypothesis`, which concerns the zeros other than the trivial ones `-2, -4, -6, …`,
says that every zero of the Riemann zeta function that is not real has real part `1 / 2`, since the
trivial zeros are the only real ones (`riemannZeta_ofReal_eq_zero_iff`). -/
lemma riemannHypothesis_iff_im_ne_zero :
    RiemannHypothesis ↔ ∀ s : ℂ, riemannZeta s = 0 → s.im ≠ 0 → s.re = 1 / 2 := by
  refine ⟨fun h s hs him ↦ h s hs (fun ⟨n, hn⟩ ↦ him (by simp [hn])) fun hs₁ ↦ him (by simp [hs₁]),
    fun h s hs htriv _ ↦ h s hs fun him ↦ htriv ?_⟩
  lift s to ℝ using him
  exact_mod_cast riemannZeta_ofReal_eq_zero_iff.mp hs

/-- **The value of the Riemann zeta function at `-1`** (LMFDB `lfunction.history.euler`):
`ζ(-1) = -1 / 12`, Euler's interpretation of the divergent series `1 + 2 + 3 + ⋯`. -/
lemma riemannZeta_neg_one : riemannZeta (-1) = -1 / 12 := by
  rw [← Nat.cast_one, riemannZeta_neg_nat_eq_bernoulli]
  norm_num

/-- **The value of the Riemann zeta function at `-2`** (LMFDB `lfunction.history.euler`):
`ζ(-2) = 0`, Euler's interpretation of the divergent series `1 + 4 + 9 + 16 + ⋯`. -/
lemma riemannZeta_neg_two : riemannZeta (-2) = 0 := by
  simpa using riemannZeta_neg_two_mul_nat_add_one 0
