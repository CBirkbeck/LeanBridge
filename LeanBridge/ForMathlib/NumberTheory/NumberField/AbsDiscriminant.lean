import Mathlib.NumberTheory.NumberField.Discriminant.Defs

/-!
# The absolute discriminant of a number field

Mathlib's `NumberField.discr K` is the discriminant of a number field `K` (LMFDB `nf.discriminant`),
a nonzero integer that can be negative; Mathlib calls it the absolute discriminant because it is
taken over `ℚ`, unlike a relative discriminant. For the LMFDB the absolute discriminant of `K` is
the absolute value of its discriminant, a positive integer (LMFDB `nf.abs_discriminant`).

## Main definitions

* `NumberField.absDiscr` (LMFDB `nf.abs_discriminant`): the absolute discriminant.

## Main results

* `NumberField.natCast_absDiscr`: it is `|discr K|`.
* `NumberField.absDiscr_pos`: it is positive.
-/

namespace NumberField

variable (K : Type*) [Field K] [NumberField K]

/-- The **absolute discriminant** (LMFDB `nf.abs_discriminant`) of a number field `K`: the absolute
value of its discriminant. -/
noncomputable def absDiscr : ℕ :=
  (discr K).natAbs

/-- **The absolute discriminant of a number field `K` is `|discr K|`.** -/
lemma natCast_absDiscr : (absDiscr K : ℤ) = |discr K| :=
  Int.natCast_natAbs _

/-- **The absolute discriminant of a number field is positive.** -/
lemma absDiscr_pos : 0 < absDiscr K :=
  Int.natAbs_pos.mpr (discr_ne_zero K)

end NumberField
