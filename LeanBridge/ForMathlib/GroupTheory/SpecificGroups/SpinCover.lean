import LeanBridge.ForMathlib.GroupTheory.SpecificGroups.OmegaGroupIndex
import TauCeti.GroupTheory.GroupExtension.UniversalCentralExtension
import TauCeti.LinearAlgebra.CliffordAlgebra.Spin.SpinorNorm.DoubleCover

/-!
# `Spin(n, q)` is a central double cover of `Ω(n, q)` for odd `q`

The spin group `Spin(Q)` of a quadratic form `Q` on a vector space `V` is Mathlib's `spinGroup Q`, a
group of units of the Clifford algebra of `Q`, and it acts on `V` through Tau Ceti's homomorphism
`CliffordAlgebra.spinToSpecialOrthogonal Q : Spin(Q) → SO(Q)`. Let `Q` be nondegenerate over a field
in which `2` is invertible. Tau Ceti proves that the image of the action is the kernel of the spinor
norm (`CliffordAlgebra.range_spinToSpecialOrthogonal_eq_ker_spinorNorm`), which is LeanBridge's
`QuadraticForm.omegaGroup Q`, and that in positive dimension the corestricted action
`CliffordAlgebra.spinToSpinorNormKernel Q : Spin(Q) → Ω(Q)` makes `Spin(Q)` an extension of `Ω(Q)`
by `ℤ/2ℤ`, the kernel being `{±1}` (`CliffordAlgebra.spinDoubleCoverSpinorNormKernel`). So for
`F = 𝔽_q` with `q` odd, `Spin(n, q)` is a double cover of `Ω(n, q)` (LMFDB `group.lie_type`, as
corrected). We add that this extension is central and that `|Spin(Q)| = 2 |Ω(Q)|`.

The knowl's text, before its recorded correction, made `Spin(n, q)` a double cover of `SO(n, q)`.
That fails for odd `q` and `n ≥ 2`: `Ω(n, q)` has index `2` in `SO(n, q)`
(`QuadraticForm.index_omegaGroup`), so `Spin(n, q)` and `SO(n, q)` have the same order. For even `q`
the knowl's `Spin(n, q)` is isomorphic to `Ω(n, q)`; that is not proved here.

## Main results

* `QuadraticForm.isCentralExtension_spinToSpinorNormKernel` (LMFDB `group.lie_type`):
  `Spin(Q) → Ω(Q)` is a central extension.
* `QuadraticForm.natCard_spinGroup` (LMFDB `group.lie_type`): `|Spin(Q)| = 2 |Ω(Q)|` in positive
  dimension.
* `QuadraticForm.natCard_spinGroup_eq_natCard_specialOrthogonalGroup` (LMFDB `group.lie_type`):
  `|Spin(n, q)| = |SO(n, q)|` for odd `q` and `n ≥ 2`.
-/

open Module TauCeti QuadraticMap CliffordAlgebra

namespace QuadraticForm

variable {F V : Type*} [Field F] [Invertible (2 : F)] [AddCommGroup V] [Module F V]
  [FiniteDimensional F V] {Q : QuadraticForm F V} (hQ : Q.Nondegenerate)

/-- **`Spin(Q) → Ω(Q)` is a central extension** (LMFDB `group.lie_type`): Tau Ceti's action
`CliffordAlgebra.spinToSpinorNormKernel Q` of the spin group of a nondegenerate quadratic form `Q`
over a field in which `2` is invertible, with values in the kernel `Ω(Q)` of the spinor norm, is
onto, and its kernel, `{±1}` in positive dimension and trivial in dimension `0`, is central. -/
lemma isCentralExtension_spinToSpinorNormKernel :
    (spinToSpinorNormKernel Q hQ).IsCentralExtension where
  surjective := spinToSpinorNormKernel_surjective Q hQ
  ker_le_center x hx := by
    rw [ker_spinToSpinorNormKernel] at hx
    rcases subsingleton_or_nontrivial V with hV | hV
    · rw [ker_spinToSpecialOrthogonal_eq_bot_of_subsingleton, Subgroup.mem_bot] at hx
      exact hx ▸ one_mem _
    · rcases (mem_ker_spinToSpecialOrthogonal_iff Q hQ x).mp hx with rfl | rfl
      · exact one_mem _
      · exact Subgroup.mem_center_iff.mpr fun g ↦ (spinGroup.negOne_mul_comm Q _ g).symm

/-- **`|Spin(Q)| = 2 |Ω(Q)|`** (LMFDB `group.lie_type`) in positive dimension, as the action of
`Spin(Q)` on `V` has image `Ω(Q)` and kernel `{±1}`: for `F = 𝔽_q` with `q` odd, `Spin(n, q)` is a
double cover of `Ω(n, q)`. -/
lemma natCard_spinGroup (hV : 0 < finrank F V) :
    Nat.card (spinGroup Q) = 2 * Nat.card (omegaGroup Q hQ) := by
  rw [← (spinToSpecialOrthogonal Q).ker.card_mul_index, card_ker_spinToSpecialOrthogonal hV Q hQ,
    Subgroup.index_ker, range_spinToSpecialOrthogonal_eq_ker_spinorNorm Q hQ, omegaGroup]

/-- **`Spin(n, q)` and `SO(n, q)` have the same order** (LMFDB `group.lie_type`) for odd `q` and
`n ≥ 2`, both being twice the order of `Ω(n, q)`: so `Spin(n, q)` is no double cover of `SO(n, q)`,
which the knowl's text claimed before its recorded correction. -/
lemma natCard_spinGroup_eq_natCard_specialOrthogonalGroup [Finite F] (hQ' : Q.Nondegenerate)
    (hV : 2 ≤ finrank F V) : Nat.card (spinGroup Q) = Nat.card (specialOrthogonalGroup Q) := by
  rw [natCard_spinGroup hQ' (by omega), ← (omegaGroup Q hQ').card_mul_index,
    index_omegaGroup hQ' hV, mul_comm]

end QuadraticForm
