import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Trace
import Mathlib.RingTheory.Trace.Defs
import LeanBridge.ForMathlib.RingTheory.Artinian.Module
import TauCeti.RingTheory.Etale.Discriminant
import TauCeti.RingTheory.Etale.Reduced

/-!
# The trace form of a reduced finite algebra in characteristic zero

Let `K` be a commutative algebra of finite dimension over a field `F` of characteristic zero. If `K`
is reduced, for instance an étale algebra over `ℚ`, a finite product of number fields, then its
trace form `(x, y) ↦ Tr_{K/F}(x y)` is nondegenerate. Indeed `F` is perfect, so `K`, finite and
reduced, is étale over `F`: it is the product of its residue fields `K ⧸ 𝔐`, finite separable
extensions of `F` (Tau Ceti's `TauCeti.algebraEtale_iff_finite_and_isReduced`). Tau Ceti proves the
nondegeneracy for every étale algebra over a field
(`TauCeti.Algebra.etale_iff_traceForm_nondegenerate`). Mathlib proves it for finite separable
extensions of fields (`traceForm_nondegenerate`).

## Main results

* `traceForm_nondegenerate_of_isReduced`: the trace form of a reduced finite-dimensional commutative
  algebra over a field of characteristic zero is nondegenerate.
-/

open TauCeti

variable (F K : Type*) [Field F] [CharZero F] [CommRing K] [Algebra F K] [Module.Finite F K]
  [IsReduced K]

/-- **The trace form of a reduced finite-dimensional commutative algebra over a field of
characteristic zero is nondegenerate**, for instance that of an étale `ℚ`-algebra: the algebra is
the product of its residue fields, finite separable extensions of the base field, so it is étale. -/
lemma traceForm_nondegenerate_of_isReduced : (Algebra.traceForm F K).Nondegenerate :=
  (Algebra.etale_iff_traceForm_nondegenerate F K).mp <|
    algebraEtale_iff_finite_and_isReduced.mpr ⟨inferInstance, inferInstance⟩
