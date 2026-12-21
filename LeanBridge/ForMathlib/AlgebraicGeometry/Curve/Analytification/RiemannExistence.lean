import LeanBridge.ForMathlib.AlgebraicGeometry.Curve.Analytification.MeromorphicFunctions
import TauCeti.AlgebraicGeometry.Curves.TwoChartModel.Curve

/-!
# The Riemann surface of a function field

Every algebraic function field `F` in one variable over `ℂ` is the field of meromorphic functions of
a compact connected Riemann surface (LMFDB `ag.riemann_surface`). The surface is `C(ℂ)` for the
smooth proper curve `C` with function field `F` that Tau Ceti constructs, the normalisation of the
projective line in `F`: see `AlgebraicGeometry.Scheme.meromorphicFunctionEquiv` for the comparison
of rational and meromorphic functions.

## Main definitions

* `TauCeti.IsFunctionField.riemannSurface`: the compact connected Riemann surface of a function
  field over `ℂ`.
* `TauCeti.IsFunctionField.meromorphicFunctionEquiv`: the isomorphism of `ℂ`-algebras from its field
  of meromorphic functions to the function field.

## Main results

* `TauCeti.IsFunctionField.exists_nonempty_meromorphicFunction_algEquiv`: every algebraic function
  field over `ℂ` is the field of meromorphic functions of a compact connected Riemann surface.

## References

* O. Forster, *Lectures on Riemann Surfaces*, GTM 81, Springer, 1981, §8 and §14.
* E. Girondo and G. González-Diez, *Introduction to Compact Riemann Surfaces and Dessins d'Enfants*,
  LMS Student Texts 79, Cambridge University Press, 2012, §1.3 and Remark 1.94.
-/

open TauCeti AlgebraicGeometry RiemannSurface

open scoped ContDiff Manifold SchemePointTopology

namespace TauCeti.IsFunctionField

variable {F : Type} [Field F] [Algebra ℂ F]

/-- **The Riemann surface of a function field over `ℂ`** (LMFDB `ag.riemann_surface`): the complex
points of the smooth proper curve over `ℂ` with function field `F`. It is compact and connected. -/
noncomputable abbrev riemannSurface (hF : IsFunctionField ℂ F) : Type :=
  (twoChartModel hF hF.exists_transcendental.choose_spec.ne_zero).Analytification

instance (hF : IsFunctionField ℂ F) : SmoothOfRelativeDimension 1
    (twoChartModel hF hF.exists_transcendental.choose_spec.ne_zero ↘ Spec (.of ℂ)) :=
  twoChartModel.smoothOfRelativeDimension_one_of_perfectField hF.exists_transcendental.choose_spec

/-- **The field of meromorphic functions on the Riemann surface of a function field** `F` over `ℂ`
is `F` (LMFDB `ag.riemann_surface`). -/
noncomputable def meromorphicFunctionEquiv (hF : IsFunctionField ℂ F) :
    MeromorphicFunction hF.riemannSurface ≃ₐ[ℂ] F :=
  (Scheme.meromorphicFunctionEquiv _).symm.trans <|
    twoChartModel.functionFieldEquiv hF.exists_transcendental.choose_spec

/-- **Every function field is the field of meromorphic functions of a compact Riemann surface**
(LMFDB `ag.riemann_surface`): for an algebraic function field `F` in one variable over `ℂ` there is
a compact connected Riemann surface whose field of meromorphic functions is `F`. -/
lemma exists_nonempty_meromorphicFunction_algEquiv (hF : IsFunctionField ℂ F) :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace ℂ X) (_ : IsManifold 𝓘(ℂ) ω X)
      (_ : T2Space X) (_ : CompactSpace X) (_ : ConnectedSpace X),
      Nonempty (MeromorphicFunction X ≃ₐ[ℂ] F) :=
  ⟨hF.riemannSurface, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, ⟨hF.meromorphicFunctionEquiv⟩⟩

end TauCeti.IsFunctionField
