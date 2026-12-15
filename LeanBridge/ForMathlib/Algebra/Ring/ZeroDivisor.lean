import Mathlib.Algebra.GroupWithZero.NonZeroDivisors

/-!
# Zero divisors of a ring

An element `a` of a ring `R` is a zero divisor if `a ≠ 0` and there is an element `b ≠ 0` of `R`
with `a * b = 0` or `b * a = 0` (LMFDB `ring.zero_divisor`). Mathlib has the submonoid
`nonZeroDivisors R` of the elements `a` such that neither `a * b = 0` nor `b * a = 0` for any
`b ≠ 0`, and the class `NoZeroDivisors R`. The zero divisors are the nonzero elements that are not
in `nonZeroDivisors R`, and `NoZeroDivisors R` says that `R` has none. Only the multiplication and
the zero of `R` matter, so here `R` is a monoid with zero.

## Main definitions

* `Ring.IsZeroDivisor` (LMFDB `ring.zero_divisor`): zero divisors.

## Main results

* `Ring.isZeroDivisor_iff_notMem_nonZeroDivisors`: the zero divisors are the nonzero elements that
  are not in `nonZeroDivisors R`.
* `Ring.noZeroDivisors_iff_forall_not_isZeroDivisor`: `NoZeroDivisors R` says that `R` has no zero
  divisors.
-/

open scoped nonZeroDivisors

namespace Ring

variable {R : Type*} [MonoidWithZero R] (a : R)

/-- An element `a` of a ring `R` is a **zero divisor** (LMFDB `ring.zero_divisor`) if `a ≠ 0` and
there is an element `b ≠ 0` of `R` with `a * b = 0` or `b * a = 0`. -/
def IsZeroDivisor : Prop :=
  a ≠ 0 ∧ ∃ b ≠ 0, a * b = 0 ∨ b * a = 0

variable {a} in
/-- **The zero divisors of a ring are the nonzero elements that are not in Mathlib's
`nonZeroDivisors`.** -/
lemma isZeroDivisor_iff_notMem_nonZeroDivisors : IsZeroDivisor a ↔ a ≠ 0 ∧ a ∉ R⁰ := by
  simp [IsZeroDivisor, notMem_nonZeroDivisors_iff, Set.Nonempty, ← exists_or, and_or_left, and_comm]

/-- **A ring has no zero divisors, in the sense of Mathlib's `NoZeroDivisors`, exactly when none of
its elements is a zero divisor.** -/
lemma noZeroDivisors_iff_forall_not_isZeroDivisor :
    NoZeroDivisors R ↔ ∀ a : R, ¬IsZeroDivisor a := by
  simp [noZeroDivisors_iff_forall_mem_nonZeroDivisors, isZeroDivisor_iff_notMem_nonZeroDivisors]

end Ring
