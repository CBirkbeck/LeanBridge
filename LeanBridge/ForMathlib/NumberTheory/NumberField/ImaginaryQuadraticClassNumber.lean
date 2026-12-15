import TauCeti.NumberTheory.BinaryQuadraticForm.Ideal.ClassNumber

/-!
# Class numbers of imaginary quadratic fields of small discriminant

The LMFDB's elliptic curves and Bianchi modular forms over imaginary quadratic fields come, beyond
the nine fields of class number one, from the fields `ℚ(√-23)` and `ℚ(√-31)` of discriminants `-23`
and `-31`, "of class number `3`" (LMFDB `rcs.source.ec`, `rcs.source.mf.bianchi`), and the code
for Bianchi modular forms covers the fields of absolute discriminant less than `100`, "a number of
fields of class number up to `8`" (LMFDB `rcs.source.mf.bianchi`). We prove these class numbers for
every quadratic number field `K` of the given discriminant, for the class number of the field
(LMFDB `nf.class_number`): `3` for the discriminants `-23` and `-31`, at most `8` for every
negative discriminant greater than `-100`, and `8` for the field `ℚ(√-95)`, so that `8` is the
largest class number in this range. For the field `ℚ(√-31)` itself, Tau Ceti has
`TauCeti.BinaryQuadraticForm.classNumber_neg_thirty_one_eq_three`.

By Tau Ceti's `TauCeti.BinaryQuadraticForm.classNumber_eq_card_primitiveReducedForms_of_discr_eq`,
the class number of a quadratic field of discriminant `-n` is the number of primitive reduced
binary quadratic forms of discriminant `-n`, a finite set that the kernel enumerates. For `-23`
these are `x² + xy + 6y²` and `2x² ± xy + 3y²`. The bound is checked for the fundamental
discriminants `-n` with `n < 100`, as the discriminant of a quadratic field is fundamental.

## Main results

* `NumberField.classNumber_eq_three_of_discr_eq_neg_twenty_three` and
  `NumberField.classNumber_eq_three_of_discr_eq_neg_thirty_one` (LMFDB `rcs.source.ec`,
  `rcs.source.mf.bianchi`): the quadratic fields of discriminants `-23` and `-31` have class
  number `3`.
* `NumberField.classNumber_neg_twenty_three_eq_three` (LMFDB `rcs.source.ec`,
  `rcs.source.mf.bianchi`): so does the field `ℚ(√-23)`, as Mathlib's `QuadraticAlgebra ℚ (-23) 0`.
* `NumberField.classNumber_le_eight_of_neg_hundred_lt_discr` (LMFDB `rcs.source.mf.bianchi`): an
  imaginary quadratic field of absolute discriminant less than `100` has class number at most `8`.
* `NumberField.classNumber_neg_ninety_five_eq_eight` (LMFDB `rcs.source.mf.bianchi`): the field
  `ℚ(√-95)` has class number `8`.

## References

* D. A. Cox, *Primes of the Form x² + ny²*, §2, Theorem 2.8.
-/

open Finset Module TauCeti

namespace NumberField

variable {K : Type*} [Field K] [NumberField K]

/-- **The quadratic field of discriminant `-23` has class number `3`** (LMFDB `rcs.source.ec`,
`rcs.source.mf.bianchi`): its primitive reduced forms are `x² + xy + 6y²` and `2x² ± xy + 3y²`. -/
lemma classNumber_eq_three_of_discr_eq_neg_twenty_three (hK : finrank ℚ K = 2)
    (hd : discr K = -23) : classNumber K = 3 :=
  (BinaryQuadraticForm.classNumber_eq_card_primitiveReducedForms_of_discr_eq hK hd).trans
    (by decide +kernel)

/-- **The quadratic field of discriminant `-31` has class number `3`** (LMFDB `rcs.source.ec`,
`rcs.source.mf.bianchi`): its primitive reduced forms are `x² + xy + 8y²` and `2x² ± xy + 4y²`. -/
lemma classNumber_eq_three_of_discr_eq_neg_thirty_one (hK : finrank ℚ K = 2) (hd : discr K = -31) :
    classNumber K = 3 :=
  (BinaryQuadraticForm.classNumber_eq_card_primitiveReducedForms_of_discr_eq hK hd).trans
    (by decide +kernel)

/-- **The field `ℚ(√-23)` has class number `3`** (LMFDB `rcs.source.ec`, `rcs.source.mf.bianchi`):
Mathlib's `QuadraticAlgebra ℚ (-23) 0` has discriminant `-23`, as `-23` is a fundamental
discriminant. -/
lemma classNumber_neg_twenty_three_eq_three :
    classNumber (QuadraticAlgebra ℚ ((-(23 : ℕ) : ℤ) : ℚ) 0) = 3 :=
  classNumber_eq_three_of_discr_eq_neg_twenty_three (QuadraticAlgebra.finrank_eq_two _ _)
    (QuadraticAlgebra.discr_eq_iff_isFundamentalDiscr.mpr (by decide +kernel))

/-- **Imaginary quadratic fields of absolute discriminant less than `100` have class number at most
`8`** (LMFDB `rcs.source.mf.bianchi`): the discriminant `-n` of such a field is fundamental, and
there are at most `8` primitive reduced forms of discriminant `-n` for each fundamental
discriminant `-n` with `n < 100`. -/
lemma classNumber_le_eight_of_neg_hundred_lt_discr (hK : finrank ℚ K = 2) (h₀ : discr K < 0)
    (h₁ : -100 < discr K) : classNumber K ≤ 8 := by
  have h : ∀ n < 100, Int.IsFundamentalDiscr (-(n : ℕ)) → #(primitiveReducedForms n) ≤ 8 := by
    decide +kernel
  rcases Int.exists_eq_neg_ofNat h₀.le with ⟨n, hn⟩
  rw [BinaryQuadraticForm.classNumber_eq_card_primitiveReducedForms_of_discr_eq hK hn]
  have : Algebra.IsQuadraticExtension ℚ K := ⟨hK⟩
  exact h n (by omega) (hn ▸ QuadraticField.isFundamentalDiscr_discr K)

/-- **The field `ℚ(√-95)` has class number `8`** (LMFDB `rcs.source.mf.bianchi`), the largest
class number of an imaginary quadratic field of absolute discriminant less than `100`. -/
lemma classNumber_neg_ninety_five_eq_eight :
    classNumber (QuadraticAlgebra ℚ ((-(95 : ℕ) : ℤ) : ℚ) 0) = 8 :=
  (BinaryQuadraticForm.classNumber_eq_card_primitiveReducedForms 95 (by decide +kernel)).trans
    (by decide +kernel)

end NumberField
