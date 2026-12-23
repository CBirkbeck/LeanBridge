import LeanBridge.ForMathlib.NumberTheory.ModularCurve.GammaZeroCurveConstants
import Mathlib.AlgebraicGeometry.Geometrically.Integral
import TauCeti.AlgebraicGeometry.Geometrically.Irreducible
import TauCeti.AlgebraicGeometry.Geometrically.Reduced
import TauCeti.AlgebraicGeometry.Morphisms.Dominant
import TauCeti.AlgebraicGeometry.Scheme.BaseAlgebra
import TauCeti.FieldTheory.Separable.Regular

/-!
# `X₀(N)` is geometrically integral over `ℚ`

An integral scheme over a perfect field `k` whose function field has `k` as its full field of
constants is geometrically integral over `k`. It is geometrically reduced, as it is reduced and `k`
is perfect. It is geometrically irreducible, since this descends along the dominant morphism from
the spectrum of the function field `K`, and every base change `K ⊗[k] L` is a domain.

Applied to `gammaZeroCurve N`, the regular proper curve over `ℚ` with function field `ℚ(j, j_N)`
that models `X₀(N)`, with `ℚ` as its field of constants, this shows that it is geometrically
integral over `ℚ`.

## Main results

* `LeanBridge.AlgebraicGeometry.geometricallyIntegral_of_isIntegrallyClosedIn_functionField`: an
  integral scheme over a perfect field `k`, with `k` algebraically closed in its function field,
  is geometrically integral over `k`.
* `LeanBridge.ModularFunctionField.geometricallyIntegral_gammaZeroCurve`: `gammaZeroCurve N` is
  geometrically integral over `ℚ`.
-/

open CategoryTheory AlgebraicGeometry TauCeti TauCeti.AlgebraicGeometry TensorProduct

namespace LeanBridge.AlgebraicGeometry

universe u

variable {k : Type u} [Field k] [PerfectField k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  [IsIntegral X]

/-- **Geometric integrality from the field of constants.** An integral scheme over a perfect field
`k`, with `k` algebraically closed in its function field, is geometrically integral over `k`. -/
lemma geometricallyIntegral_of_isIntegrallyClosedIn_functionField
    (hk : IsIntegrallyClosedIn k X.functionField) : GeometricallyIntegral (X ↘ Spec (.of k)) := by
  have : GeometricallyIrreducible (X.fromSpecStalk (genericPoint X) ≫ (X ↘ Spec (.of k))) := by
    rw [X.fromSpecStalk_comp_over (k := k), geometricallyIrreducible_iff,
      geometrically_iff_of_commRing_of_isClosedUnderIsomorphisms]
    intro L _ _
    have : IsDomain (X.functionField ⊗[k] L) :=
      isIntegrallyClosedIn_iff_forall_isDomain_tensorProduct_of_perfectField.mp hk L
    exact ObjectProperty.prop_of_iso (fun Y : Scheme ↦ IrreducibleSpace Y)
      (pullbackSpecIso k X.functionField L).symm inferInstance
  have : GeometricallyIrreducible (X ↘ Spec (.of k)) :=
    .of_comp_isDominant (X.fromSpecStalk (genericPoint X)) (X ↘ Spec (.of k))
  exact .of_geometricallyReduced_of_geometricallyIrreducible _

end LeanBridge.AlgebraicGeometry

namespace LeanBridge.ModularFunctionField

/-- **`X₀(N)` is geometrically integral over `ℚ`** (LMFDB `modcurve.x0`): the regular proper curve
`gammaZeroCurve N` over `ℚ` with function field `ℚ(j, j_N)`, the model of `X₀(N)`. -/
lemma geometricallyIntegral_gammaZeroCurve (N : ℕ) [NeZero N] :
    GeometricallyIntegral ((gammaZeroCurve N).toScheme ↘ Spec (.of ℚ)) :=
  AlgebraicGeometry.geometricallyIntegral_of_isIntegrallyClosedIn_functionField
    (isIntegrallyClosedIn_functionField_gammaZeroCurve N)

end LeanBridge.ModularFunctionField
