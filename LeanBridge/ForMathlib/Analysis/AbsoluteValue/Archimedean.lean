import LeanBridge.ForMathlib.NumberTheory.NumberField.Ostrowski
import TauCeti.Analysis.AbsoluteValue.Nonarchimedean

/-!
# Archimedean and nonarchimedean absolute values

An absolute value of a field `k` (LMFDB `nf.absolute_value`) is Mathlib's `AbsoluteValue k ℝ`: a
nonnegative multiplicative function that vanishes exactly at `0` and satisfies the triangle
inequality. It is nonarchimedean when it satisfies the ultrametric inequality (Mathlib's
`IsNonarchimedean`) and archimedean otherwise. The trivial absolute value is Mathlib's
`AbsoluteValue.trivial`, which is `1` at every nonzero element. Two absolute values are equivalent
when one is a positive power of the other; Mathlib's `AbsoluteValue.IsEquiv` is this relation.

Tau Ceti proves that every absolute value of a field of characteristic `p > 0` is nonarchimedean
(`AbsoluteValue.isNonarchimedean_of_charP`), so that archimedean absolute values occur only in
characteristic zero (`AbsoluteValue.charZero_of_not_isNonarchimedean`), and that the trivial
absolute value is nonarchimedean (`AbsoluteValue.isNonarchimedean_trivial`). This file proves the
facts that the knowl states about equivalence.

## Main results

* `AbsoluteValue.isEquiv_iff_exists_eq_rpow`: two absolute values `|·|₁`, `|·|₂` are equivalent if
  and only if `|x|₁ = |x|₂ ^ c` for some `c > 0` and every `x`.
* `AbsoluteValue.equivalence_exists_eq_rpow`: this relation is an equivalence relation.
-/

namespace AbsoluteValue

variable {k : Type*} [Field k] {v : AbsoluteValue k ℝ}

/-- Two absolute values `|·|₁`, `|·|₂` of a field are equivalent if and only if there is a positive
real number `c` with `|x|₁ = |x|₂ ^ c` for every `x` (LMFDB `nf.absolute_value`), the form of
`AbsoluteValue.isEquiv_iff_exists_rpow_eq` that the knowl uses. -/
lemma isEquiv_iff_exists_eq_rpow {w : AbsoluteValue k ℝ} :
    v.IsEquiv w ↔ ∃ c : ℝ, 0 < c ∧ ∀ x, v x = w x ^ c := by
  rw [← (⟨.symm, .symm⟩ : w.IsEquiv v ↔ v.IsEquiv w), isEquiv_iff_exists_rpow_eq]
  simp_rw [funext_iff, eq_comm]

/-- The relation `|x|₁ = |x|₂ ^ c` for some `c > 0` and every `x` is an equivalence relation on the
absolute values of a field (LMFDB `nf.absolute_value`). -/
lemma equivalence_exists_eq_rpow :
    Equivalence fun v w : AbsoluteValue k ℝ ↦ ∃ c : ℝ, 0 < c ∧ ∀ x, v x = w x ^ c := by
  simp_rw [← isEquiv_iff_exists_eq_rpow]
  exact (inferInstance : Setoid (AbsoluteValue k ℝ)).iseqv

end AbsoluteValue
