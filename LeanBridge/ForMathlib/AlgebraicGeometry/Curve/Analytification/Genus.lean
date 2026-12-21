import LeanBridge.ForMathlib.AlgebraicGeometry.Curve.Analytification.MeromorphicFunctions
import LeanBridge.ForMathlib.Analysis.Complex.RiemannSurface.FunctionFieldGenus
import TauCeti.AlgebraicGeometry.Curves.Differentials
import TauCeti.AlgebraicGeometry.Geometrically.Connected
import TauCeti.FieldTheory.FunctionField.RiemannRoch.Equiv

/-!
# The genus of a curve over `ℂ` is the genus of its Riemann surface

Let `C` be a smooth projective curve over `ℂ`. Its genus, the dimension of the space `H⁰(C, Ω_C)` of
regular differentials, is by Tau Ceti the arithmetic genus `dim H¹(C, 𝒪_C)` and the genus of the
function field `ℂ(C)`. This file shows that it is the topological genus of the compact Riemann
surface `C(ℂ)` (LMFDB `ag.curve.genus`): `ℂ(C)` is the field of meromorphic functions on `C(ℂ)`, and
the genus of the field of meromorphic functions of a compact Riemann surface is the genus of the
surface, by the Riemann–Hurwitz formula on both sides (`RiemannSurface.genus_meromorphicFunction`).

## Main results

* `AlgebraicGeometry.Scheme.genus_functionField_eq_genus_analytification`: the genus of `ℂ(C)` is
  the genus of `C(ℂ)`.
* `AlgebraicGeometry.Scheme.finrank_cohomology_one_eq_genus_analytification`: the arithmetic genus
  `dim H¹(C, 𝒪_C)` is the genus of `C(ℂ)`.
* `AlgebraicGeometry.Scheme.finrank_cohomology_zero_relativeDifferentials_eq_genus_analytification`:
  the genus `dim H⁰(C, Ω_C)` is the genus of `C(ℂ)`.

## References

* O. Forster, *Lectures on Riemann Surfaces*, GTM 81, Springer, 1981, §17.
* R. Hartshorne, *Algebraic Geometry*, GTM 52, Springer, 1977, Appendix B, §1.
-/

open Module TauCeti AlgebraicGeometry Scheme

open scoped Manifold SchemePointTopology

namespace AlgebraicGeometry.Scheme

variable {C : Scheme.{0}} [C.Over (Spec (.of ℂ))] [IsIntegral C] [IsProper (C ↘ Spec (.of ℂ))]
  [SmoothOfRelativeDimension 1 (C ↘ Spec (.of ℂ))]

/-- **The genus of the function field of a curve is the genus of its Riemann surface**: for a smooth
proper curve `C` over `ℂ`, the genus of `ℂ(C)` is the topological genus of `C(ℂ)`. -/
lemma genus_functionField_eq_genus_analytification :
    TauCeti.genus ℂ C.functionField = RiemannSurface.genus C.Analytification :=
  (genus_eq_of_ringEquiv (RingEquiv.refl ℂ) C.meromorphicFunctionEquiv.toRingEquiv
    C.meromorphicFunctionEquiv.commutes).symm.trans <|
      RiemannSurface.genus_meromorphicFunction C.Analytification

/-- **The arithmetic genus is the topological genus** (LMFDB `ag.curve.genus`): for a smooth
projective curve `C` over `ℂ`, the dimension of `H¹(C, 𝒪_C)` is the topological genus of the Riemann
surface `C(ℂ)`. -/
lemma finrank_cohomology_one_eq_genus_analytification :
    finrank ℂ (Modules.Cohomology (InvertibleSheaf.trivial C).obj 1) =
      RiemannSurface.genus C.Analytification := by
  have hC : C.IsCurveOver ℂ := IsCurveOver.of_smooth ℂ C
  have : IsNoetherian C := IsCurveOver.isNoetherian ℂ C
  have : C.IsSeparated := IsSeparated.of_isSeparated (C ↘ Spec (.of ℂ))
  have : Smooth (C ↘ Spec (.of ℂ)) := SmoothOfRelativeDimension.smooth 1 _
  have : ∀ y : CodimensionOnePoint C, IsDiscreteValuationRing (C.presheaf.stalk y.val) :=
    isDiscreteValuationRing_stalk_of_smooth ℂ
  rw [← genus_def, SchemeWeilDivisor.genus_eq_genus_functionField
    (IsCurveOver.valuativeCriterion_existence ℂ C) (IsCurveOver.coheight_le_one (k := ℂ))
    hC.isFunctionField isIntegrallyClosedIn_of_isAlgClosed,
    genus_functionField_eq_genus_analytification]

/-- **The algebraic genus is the topological genus** (LMFDB `ag.curve.genus`): for a smooth
projective curve `C` over `ℂ`, the dimension of the space `H⁰(C, Ω_C)` of regular differentials is
the topological genus of the Riemann surface `C(ℂ)`. -/
lemma finrank_cohomology_zero_relativeDifferentials_eq_genus_analytification :
    finrank ℂ (Modules.Cohomology (C.relativeDifferentials ℂ) 0) =
      RiemannSurface.genus C.Analytification := by
  rcases (inferInstance : Nonempty C.Analytification) with ⟨x⟩
  have : GeometricallyConnected (C ↘ Spec (.of ℂ)) :=
    geometricallyConnected_of_section (x.property.trans (by simp))
  rw [finrank_cohomology_zero_relativeDifferentials_of_smooth, genus_def,
    finrank_cohomology_one_eq_genus_analytification]

end AlgebraicGeometry.Scheme
