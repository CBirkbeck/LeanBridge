import LeanBridge.ForMathlib.NumberTheory.LFunction.Dirichlet
import LeanBridge.ForMathlib.NumberTheory.LFunction.Rational

/-!
# Algebraic L-functions

An analytic L-function `L(s) = ∑ aₙ n ^ (-s)` is **algebraic** (LMFDB `lfunction.taxonomy`), or
**arithmetic** (LMFDB `lfunction.arithmetic`), if its Dirichlet coefficients `aₙ` are algebraic
numbers. This does not depend on the normalisation: the coefficients `aₙ n ^ (w / 2)` of the
arithmetic normalisation of weight `w` are algebraic exactly when the `aₙ` are, since `n ^ (w / 2)`
is a nonzero algebraic number. Rational L-functions, the Riemann zeta function and the L-functions
of primitive Dirichlet characters are algebraic.

The LMFDB's taxonomy of L-functions states that, conjecturally, an L-function is algebraic exactly
when a) its spectral parameters `μⱼ` and `νₖ` are real; b) it is the L-function of a Galois
representation; c) it is motivic; d) there are a number field `K` and an integer `w` such that
every `aₙ n ^ (w / 2)` is an algebraic integer of `K`. It gives a conjectural value of the motivic
weight `w` in terms of the `νₖ`, which should read `w = 2 max{0, ν₁, …, ν_K}`, and it states that,
conjecturally, there are only finitely many L-functions of given level and Γ-factors. Conjectures
a) and d), the value of `w` and the finiteness are stated here as propositions, which nothing
assumes; b) and c) need the L-functions of Galois representations and of motives, which are not
formalised. Of d), the implication from right to left holds, since `n ^ (w / 2)` is algebraic.

## Main definitions

* `AnalyticLFunction.IsArithmetic` (LMFDB `lfunction.taxonomy`, `lfunction.arithmetic`): algebraic
  L-functions.
* `AnalyticLFunction.SpectralParametersConjecture` (LMFDB `lfunction.taxonomy`): conjecture a),
  an L-function is algebraic exactly when its spectral parameters are real.
* `AnalyticLFunction.CoefficientFieldConjecture` (LMFDB `lfunction.taxonomy`): conjecture d), an
  L-function is algebraic exactly when it has a field of coefficients and a motivic weight.
* `AnalyticLFunction.MotivicWeightConjecture` (LMFDB `lfunction.taxonomy`): the motivic weight is
  `2 max{0, ν₁, …, ν_K}`.
* `AnalyticLFunction.FinitenessConjecture` (LMFDB `lfunction.taxonomy`): there are only finitely
  many L-functions of given level and Γ-factors.

## Main results

* `MulChar.isAlgebraic_apply`: the values of a multiplicative character on a monoid with finitely
  many units are algebraic.
* `AnalyticLFunction.isArithmetic_iff_isAlgebraic_arithmeticCoeff`: being algebraic does not
  depend on the normalisation.
* `AnalyticLFunction.isArithmetic_of_isIntegral_arithmeticCoeff`: an L-function with a motivic
  weight is algebraic.
* `AnalyticLFunction.IsRational.isArithmetic`: rational L-functions are algebraic.
* `AnalyticLFunction.isArithmetic_zeta`: the Riemann zeta function is algebraic.
* `AnalyticLFunction.isArithmetic_dirichlet`: the L-functions of primitive Dirichlet characters
  are algebraic.
-/

open Complex

/-- **The values of a multiplicative character are algebraic**, if the monoid has finitely many
units: they are `0` or roots of unity. -/
lemma MulChar.isAlgebraic_apply {R K : Type*} [CommMonoid R] [Fintype Rˣ] [CommRing K] [Algebra ℚ K]
    (χ : MulChar R K) (a : R) : IsAlgebraic ℚ (χ a) := by
  have hk : Fintype.card Rˣ ≠ 0 :=
    Fintype.card_ne_zero
  refine IsAlgebraic.of_pow (Nat.pos_of_ne_zero hk) ?_
  rw [← χ.pow_apply' hk, χ.pow_card_eq_one]
  by_cases ha : IsUnit a
  · rw [one_apply ha]
    exact isAlgebraic_one
  · rw [map_nonunit _ ha]
    exact isAlgebraic_zero

namespace AnalyticLFunction

variable (L : AnalyticLFunction) (w : ℕ)

/-- An analytic L-function `L(s) = ∑ aₙ n ^ (-s)` is **algebraic** (LMFDB `lfunction.taxonomy`), or
**arithmetic** (LMFDB `lfunction.arithmetic`), if its Dirichlet coefficients `aₙ`, `n ≥ 1`, are
algebraic numbers. The coefficients are those of the analytic normalisation; the condition does
not depend on it (`isArithmetic_iff_isAlgebraic_arithmeticCoeff`). -/
def IsArithmetic : Prop :=
  ∀ n ≠ 0, IsAlgebraic ℚ (L.coeff n)

/-- **Being algebraic does not depend on the normalisation**: the Dirichlet coefficients `aₙ` are
algebraic exactly when the coefficients `aₙ n ^ (w / 2)` of the arithmetic normalisation of weight
`w` are, as `n ^ (w / 2)` is a square root of `n ^ w`. -/
lemma isArithmetic_iff_isAlgebraic_arithmeticCoeff :
    L.IsArithmetic ↔ ∀ n ≠ 0, IsAlgebraic ℚ (L.arithmeticCoeff w n) := by
  have hc (n : ℕ) : IsAlgebraic ℚ ((n : ℂ) ^ ((w : ℂ) / 2)) := by
    have e : ((n : ℂ) ^ ((w : ℂ) / 2)) ^ 2 = ((n ^ w : ℕ) : ℂ) := by
      rw [← cpow_nat_mul, Nat.cast_pow, ← cpow_natCast]
      congr 1
      push_cast
      ring1
    exact IsAlgebraic.of_pow two_pos (e ▸ isAlgebraic_natCast _)
  refine forall₂_congr fun n hn ↦ ⟨fun h ↦ h.mul (hc n), fun h ↦ ?_⟩
  rw [← mul_inv_cancel_right₀ (cpow_ne_zero_iff.mpr (.inl (Nat.cast_ne_zero.mpr hn))) (L.coeff n)]
  exact h.mul (hc n).inv

/-- **An L-function with a motivic weight is algebraic**: if the coefficients `aₙ n ^ (w / 2)` are
algebraic integers, the `aₙ` are algebraic numbers. This is the implication from right to left of
`CoefficientFieldConjecture`. -/
lemma isArithmetic_of_isIntegral_arithmeticCoeff
    (h : ∀ n ≠ 0, IsIntegral ℤ (L.arithmeticCoeff w n)) : L.IsArithmetic :=
  (L.isArithmetic_iff_isAlgebraic_arithmeticCoeff w).mpr fun n hn ↦ (h n hn).tower_top.isAlgebraic

variable {L} in
/-- **A rational L-function is algebraic.** -/
lemma IsRational.isArithmetic (h : L.IsRational) : L.IsArithmetic :=
  fun _ hn ↦ h.isAlgebraic_coeff hn

/-- **The Riemann zeta function is algebraic**: its coefficients are `1`. -/
lemma isArithmetic_zeta : zeta.IsArithmetic :=
  isRational_zeta.isArithmetic

/-- **The L-function of a primitive Dirichlet character is algebraic**: its coefficients `χ(n)` are
`0` or roots of unity. -/
lemma isArithmetic_dirichlet {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N} (hχ : χ.IsPrimitive) :
    (dirichlet hχ).IsArithmetic :=
  fun n _ ↦ χ.isAlgebraic_apply n

/-- **Conjecture a) of the taxonomy of L-functions** (LMFDB `lfunction.taxonomy`): an analytic
L-function is algebraic exactly when its spectral parameters `μⱼ` and `νₖ` (LMFDB
`lfunction.spectral_parameters`) are real. It is open, and it is stated here, not proved. -/
def SpectralParametersConjecture : Prop :=
  ∀ L : AnalyticLFunction, L.IsArithmetic ↔ ∀ x ∈ L.selbergData.μ + L.selbergData.ν, x.im = 0

/-- **Conjecture d) of the taxonomy of L-functions** (LMFDB `lfunction.taxonomy`): an analytic
L-function `L(s) = ∑ aₙ n ^ (-s)` is algebraic exactly when there are a number field `K ⊆ ℂ`, its
field of coefficients, and a weight `w` such that every `aₙ n ^ (w / 2)`, `n ≥ 1`, is an integer of
`K`, that is, an element of `K` integral over `ℤ`. The knowl's integer `w` is a natural number
here, which loses nothing, as `w + 2` serves when `w` does. The implication from right to left
holds (`isArithmetic_of_isIntegral_arithmeticCoeff`); the other one is open, and it is stated here,
not proved. -/
def CoefficientFieldConjecture : Prop :=
  ∀ L : AnalyticLFunction, L.IsArithmetic ↔ ∃ K : IntermediateField ℚ ℂ, FiniteDimensional ℚ K ∧
    ∃ w : ℕ, ∀ n ≠ 0, L.arithmeticCoeff w n ∈ K ∧ IsIntegral ℤ (L.arithmeticCoeff w n)

/-- **The conjectural value of the motivic weight** (LMFDB `lfunction.taxonomy`, corrected): the
motivic weight `w` of an analytic L-function with Γ-factors `∏ⱼ Γ_ℝ(s + μⱼ) ∏ₖ Γ_ℂ(s + νₖ)`, when
it has one, is `2 max{0, ν₁, …, ν_K}`, with the real parts of the `νₖ`, which are real when the
L-function is algebraic by conjecture a). The knowl writes `w = min{0, max{ν_k}}`, which is `0` for
the L-function of a cusp form of weight `k ≥ 2`, whose only `ν` is `(k - 1) / 2` and whose motivic
weight is `k - 1`. It is open, and it is stated here, not proved. -/
def MotivicWeightConjecture : Prop :=
  ∀ L : AnalyticLFunction, (∃ w, ∀ n ≠ 0, IsIntegral ℤ (L.arithmeticCoeff w n)) →
    (L.motivicWeight : ℝ) = 2 * (L.selbergData.ν.map re).fold max 0

/-- **The finiteness conjecture of the taxonomy of L-functions** (LMFDB `lfunction.taxonomy`): once
the level `N` (LMFDB `lfunction.conductor`) and the spectral parameters `μⱼ` and `νₖ` of the
Γ-factors are fixed, there are only finitely many analytic L-functions with them. They are counted
by their Dirichlet series `∑ aₙ n ^ (-s)`, as the structure `AnalyticLFunction` also records the
coefficient `a₀`, the value of the continuation at `s = 1` and the values of the completion at
`s = 0` and `s = 1`, which no axiom constrains. It is open, and it is stated here, not proved. -/
def FinitenessConjecture : Prop :=
  ∀ (N : ℕ) (μ ν : Multiset ℂ), ((fun L : AnalyticLFunction ↦ LSeries L.coeff) ''
    {L | L.conductor = N ∧ L.selbergData.μ = μ ∧ L.selbergData.ν = ν}).Finite

end AnalyticLFunction
