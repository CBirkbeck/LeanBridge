import LeanBridge.ForMathlib.AlgebraicGeometry.AbelianVariety.ComplexMultiplication

/-!
# The endomorphism invariants of an abelian variety

The endomorphism invariants of an abelian variety `A` over a field `K` (LMFDB
`g2c.jac_endomorphisms`) are its endomorphism ring `End(A)`, its endomorphism algebra `End(A) ⊗ ℚ`
and its real endomorphism algebra `End(A) ⊗ ℝ`, together with their geometric analogues, the same
invariants of the base change `A_K̄` of `A` to an algebraic closure `K̄` of `K`. The first two are
`TauCeti.AlgebraicGeometry.AbelianVariety.End` and
`TauCeti.AlgebraicGeometry.AbelianVariety.EndAlgebra`. This file adds the other four.

## Main definitions

* `TauCeti.AlgebraicGeometry.AbelianVariety.RealEndAlgebra` (LMFDB `ag.real_endomorphism_algebra`):
  the real endomorphism algebra `End(A) ⊗ ℝ`.
* `TauCeti.AlgebraicGeometry.AbelianVariety.RealEndAlgebra.congr`: the isomorphism of real
  endomorphism algebras induced by an isomorphism of abelian varieties.
* `TauCeti.AlgebraicGeometry.AbelianVariety.GeometricEnd` (LMFDB `ag.geom_endomorphism_ring`): the
  geometric endomorphism ring `End(A_K̄)`.
* `TauCeti.AlgebraicGeometry.AbelianVariety.GeometricEndAlgebra` (LMFDB
  `ag.geom_endomorphism_algebra`): the geometric endomorphism algebra `End(A_K̄) ⊗ ℚ`.
* `TauCeti.AlgebraicGeometry.AbelianVariety.RealGeometricEndAlgebra` (LMFDB
  `ag.real_geom_endomorphism_algebra`): the real geometric endomorphism algebra `End(A_K̄) ⊗ ℝ`.
-/

open CategoryTheory

open scoped TensorProduct

namespace TauCeti.AlgebraicGeometry.AbelianVariety

universe u

variable {K : Type u} [Field K] (A : AbelianVariety K)

/-- The **real endomorphism algebra** `End(A) ⊗ ℝ` (LMFDB `ag.real_endomorphism_algebra`) of an
abelian variety `A`, an `ℝ`-algebra. As in `EndAlgebra`, the scalars are written on the left. -/
abbrev RealEndAlgebra : Type u :=
  ℝ ⊗[ℤ] End A

/-- The **geometric endomorphism ring** `End(A_K̄)` (LMFDB `ag.geom_endomorphism_ring`) of an
abelian variety `A` over `K`: the endomorphism ring of its base change to an algebraic closure `K̄`
of `K`. -/
abbrev GeometricEnd : Type u :=
  End (A.baseChange (AlgebraicClosure K))

/-- The **geometric endomorphism algebra** `End(A_K̄) ⊗ ℚ` (LMFDB `ag.geom_endomorphism_algebra`) of
an abelian variety `A` over `K`: the endomorphism algebra of its base change to an algebraic closure
`K̄` of `K`. -/
abbrev GeometricEndAlgebra : Type u :=
  (A.baseChange (AlgebraicClosure K)).EndAlgebra

/-- The **real geometric endomorphism algebra** `End(A_K̄) ⊗ ℝ` (LMFDB
`ag.real_geom_endomorphism_algebra`) of an abelian variety `A` over `K`: the real endomorphism
algebra of its base change to an algebraic closure `K̄` of `K`. -/
abbrev RealGeometricEndAlgebra : Type u :=
  (A.baseChange (AlgebraicClosure K)).RealEndAlgebra

variable {A} in
/-- An isomorphism of abelian varieties `A ≅ B` induces an isomorphism of `ℝ`-algebras between their
real endomorphism algebras, by conjugation. -/
noncomputable def RealEndAlgebra.congr {B : AbelianVariety K} (e : A ≅ B) :
    A.RealEndAlgebra ≃ₐ[ℝ] B.RealEndAlgebra :=
  Algebra.TensorProduct.congr .refl (End.congr e).toIntAlgEquiv

end TauCeti.AlgebraicGeometry.AbelianVariety
