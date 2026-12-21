import TauCeti.NumberTheory.ClassNumberOne.Orders

/-!
# The thirteen CM discriminants of class number one

The CM points of a modular curve over `ℚ` lie above the `j`-invariants of the CM elliptic curves
over `ℚ`, one for each of the thirteen CM discriminants
`-3, -4, -7, -8, -11, -12, -16, -19, -27, -28, -43, -67, -163` of the imaginary quadratic orders of
class number one, and "these `13` orders lie in `9` distinct imaginary quadratic fields" (LMFDB
`modcurve.cm_discriminants`, whose list has `-27` twice, the second for `-28`). With Tau Ceti's
`TauCeti.classNumberOneOrderDiscriminants` (the absolute values of the thirteen) and
`TauCeti.heegnerDiscriminants` (those of the nine field discriminants), we prove that there are
thirteen and nine of them, that each of the thirteen is the discriminant of an order of class number
one, and that a quadratic field contains an order with one of the thirteen discriminants exactly
when its discriminant is one of the nine. As a quadratic field of discriminant `D` is isomorphic to
`ℚ(√D)` (Mathlib's `NumberField.QuadraticField.nonempty_algEquiv_quadraticAlgebra_discr`), the
thirteen orders lie in nine fields.

That no other imaginary quadratic order has class number one needs the hard half of the class number
one theorem (Heegner, Baker, Stark), which is not proved, nor is the modular curve `X_H` with its
map to the `j`-line. That their `j`-invariants are those of CM elliptic curves over `ℚ` follows from
the theory of complex multiplication (`SingularModulus.lean`, `GeometricDescent.lean`): the
`j`-invariant of an imaginary quadratic order is rational exactly when the order has class number
one, and an elliptic curve over `ℚ` with that `j`-invariant has potential complex multiplication by
the order.

## Main results

* `LeanBridge.card_classNumberOneOrderDiscriminants` (LMFDB `modcurve.cm_discriminants`): there
  are thirteen CM discriminants.
* `LeanBridge.card_heegnerDiscriminants` (LMFDB `modcurve.cm_discriminants`): there are nine field
  discriminants.
* `LeanBridge.card_pic_numberFieldOrder_eq_one` (LMFDB `modcurve.cm_discriminants`): each of the
  thirteen is the discriminant of an order of class number one.
* `NumberField.exists_numberFieldOrder_discr_eq_neg_mem_iff` (LMFDB `modcurve.cm_discriminants`):
  the thirteen orders lie in the fields of the nine discriminants.

## References

* D. A. Cox, *Primes of the Form x² + ny²*, §7 (Theorem 7.24 and the orders of class number
  one).
-/

open Finset Module TauCeti GlobalNumberFields NumberFieldOrder

variable {K : Type*} [Field K] [NumberField K] {m : ℕ}

namespace LeanBridge

/-- **There are thirteen CM discriminants** (LMFDB `modcurve.cm_discriminants`):
`-3, -4, -7, -8, -11, -12, -16, -19, -27, -28, -43, -67, -163`. -/
lemma card_classNumberOneOrderDiscriminants : #classNumberOneOrderDiscriminants = 13 :=
  rfl

/-- **There are nine field discriminants** (LMFDB `modcurve.cm_discriminants`):
`-3, -4, -7, -8, -11, -19, -43, -67, -163`. -/
lemma card_heegnerDiscriminants : #heegnerDiscriminants = 9 :=
  rfl

lemma heegnerDiscriminants_subset_classNumberOneOrderDiscriminants :
    heegnerDiscriminants ⊆ classNumberOneOrderDiscriminants := by
  decide

lemma neg_emod_four_of_mem_classNumberOneOrderDiscriminants
    (hm : m ∈ classNumberOneOrderDiscriminants) : (-m : ℤ) % 4 = 0 ∨ (-m : ℤ) % 4 = 1 := by
  revert m
  decide

variable [NeZero m] in
/-- **The thirteen CM discriminants are discriminants of orders of class number one** (LMFDB
`modcurve.cm_discriminants`): for each of them, the order of discriminant `-m` in `ℚ(√-m)` has
trivial Picard group. -/
lemma card_pic_numberFieldOrder_eq_one (hm : m ∈ classNumberOneOrderDiscriminants) :
    Nat.card (Pic (QuadraticOrder.numberFieldOrder (-m)
      (neg_emod_four_of_mem_classNumberOneOrderDiscriminants hm))) = 1 :=
  card_pic_eq_one_of_mem_classNumberOneOrderDiscriminants
    (QuadraticAlgebra.finrank_eq_two ((-m : ℤ) : ℚ) 0) _ hm
    (QuadraticOrder.numberFieldOrder_discr _ _)

end LeanBridge

namespace NumberField

/-- **The thirteen orders lie in nine fields** (LMFDB `modcurve.cm_discriminants`): a quadratic
field contains an order whose discriminant is one of the thirteen CM discriminants exactly when its
own discriminant is one of the nine field discriminants. -/
lemma exists_numberFieldOrder_discr_eq_neg_mem_iff (hK : finrank ℚ K = 2) :
    (∃ O : NumberFieldOrder K, ∃ m ∈ classNumberOneOrderDiscriminants, O.discr = -m) ↔
      ∃ n ∈ heegnerDiscriminants, discr K = -n :=
  ⟨fun ⟨O, hO⟩ ↦ ((exists_discr_eq_neg_mem_classNumberOneOrderDiscriminants_iff hK O).mp hO).1,
    fun ⟨n, hn, hd⟩ ↦ ⟨maximalNumberFieldOrder K, n,
      LeanBridge.heegnerDiscriminants_subset_classNumberOneOrderDiscriminants hn,
      discr_maximal.trans hd⟩⟩

end NumberField
