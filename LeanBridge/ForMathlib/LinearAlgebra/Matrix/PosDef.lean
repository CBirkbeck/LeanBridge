import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Positive definiteness from a factorisation `Bᵀ diag(d) B`

A matrix `Q = Bᵀ diag(d) B` over an ordered ring with trivial star, with `d > 0` and `B` invertible,
is positive definite, as a congruent image of the positive definite diagonal matrix `diag(d)`. An
explicit factorisation of this shape, such as the `LDLᵀ` factorisation of a rational Gram matrix, is
thus a certificate of positive definiteness.

## Main results

* `Matrix.PosDef.of_eq_transpose_mul_diagonal_mul`: a matrix `Bᵀ diag(d) B` with `d > 0` and
  `C * B = 1` is positive definite.
-/

namespace Matrix.PosDef

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [Ring R] [PartialOrder R] [StarRing R]
  [StarOrderedRing R] [TrivialStar R] [NoZeroDivisors R] {Q B C : Matrix ι ι R} {d : ι → R}

/-- **A matrix `Bᵀ diag(d) B` with `d > 0` and `B` invertible is positive definite.** -/
lemma of_eq_transpose_mul_diagonal_mul (hd : ∀ i, 0 < d i) (hCB : C * B = 1)
    (hQ : Q = Bᵀ * diagonal d * B) : Q.PosDef := by
  rw [hQ, ← conjTranspose_eq_transpose_of_trivial]
  exact (PosDef.diagonal hd).conjTranspose_mul_mul_same fun _ _ h ↦ by
    simpa [hCB] using congrArg (C *ᵥ ·) h

end Matrix.PosDef
