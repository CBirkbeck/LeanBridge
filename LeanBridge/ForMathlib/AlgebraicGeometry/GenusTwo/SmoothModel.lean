import LeanBridge.ForMathlib.AlgebraicGeometry.GenusTwo.ProjModelFunctionField
import LeanBridge.ForMathlib.AlgebraicGeometry.GenusTwo.ProjModelNonsingular
import LeanBridge.ForMathlib.AlgebraicGeometry.GenusTwo.WeierstrassCoordinatesBaseChange

/-!
# Smooth curves as weighted projective models of their Weierstrass equations, over every field

Let `X` be a smooth proper geometrically integral curve of genus `g` over a field `K`, of any
characteristic, perfect or not, and let `x`, `y` be Weierstrass coordinates of its function field
`K(X)` for an equation `y² + h(x)y = f(x)` with `deg h ≤ g + 1` and `deg f ≤ 2g + 2`. Then the
equation has no singular point over an algebraic closure `K̄` of `K`, on the affine curve or at
infinity. So its weighted projective model `y² + h(x, z)y = f(x, z)` is smooth over `K`, and `X` is
isomorphic to the model over `K`.

The base change `X_K̄` is smooth, so the genus of its function field is that of `K(X)`
(`TauCeti.AlgebraicGeometry.genus_functionField_eq_of_isPullback`). This is where the smoothness of
`X` enters: over an imperfect field, the genus of a function field can drop when the constants are
extended. The pullbacks of `x` and `y` to `X_K̄` are Weierstrass coordinates for the same equation,
which therefore has no singular point with coordinates in the exact constant field `K̄`
(`HyperellipticEquation.IsWeierstrassCoordinates.not_isSingularPoint`).

Every curve of genus two has a function `x` with `[K(X) : K(x)] = 2`, that is, a 2-to-1 map to
`ℙ¹_K` defined over `K`, and is therefore a hyperelliptic curve (LMFDB `g2c.g2curve`). So it has
Weierstrass coordinates, and it is isomorphic to the smooth weighted projective model of a
Weierstrass equation with nonzero discriminant, over every field `K`
(`AlgebraicGeometry.Scheme.exists_hyperellipticEquation_iso_projModel`, in
`LeanBridge.ForMathlib.AlgebraicGeometry.GenusTwo.SmoothModelDiscriminant`).

## Main definitions

* `HyperellipticEquation.IsWeierstrassCoordinates.isoProjModel` (LMFDB `g2c.g2curve`): the
  isomorphism over `K` from `X` to the weighted projective model of the equation.

## Main results

* `HyperellipticEquation.IsWeierstrassCoordinates.not_isSingularPoint_map` and
  `HyperellipticEquation.IsWeierstrassCoordinates.not_isSingularPoint_reflect_map` (LMFDB
  `g2c.g2curve`): the equation has no singular point over `K̄`, on the affine curve or at infinity.
* `HyperellipticEquation.IsWeierstrassCoordinates.smoothOfRelativeDimension_projModel` (LMFDB
  `g2c.g2curve`): the weighted projective model of the equation is smooth over `K`.
* `AlgebraicGeometry.Scheme.exists_functionFieldDegree_eq_two` (LMFDB `g2c.g2curve`): every curve of
  genus two has a 2-to-1 map to `ℙ¹_K`.
* `AlgebraicGeometry.Scheme.isHyperellipticCurveOver_of_genus_eq_two` (LMFDB `g2c.g2curve`): every
  curve of genus two is a hyperelliptic curve.

## References

* Q. Liu, *Algebraic Geometry and Arithmetic Curves*, Oxford Graduate Texts in Mathematics 6,
  Oxford University Press, 2002, Section 7.4.3.
* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., GTM 254, Springer, 2009,
  Section 6.2.
-/

open TauCeti AlgebraicGeometry Scheme

universe u

variable {g : ℕ} {K : Type u} [Field K] {E : HyperellipticEquation g K} {X : Scheme.{u}}
  [X.Over (Spec (.of K))] [IsIntegral X] [IsProper (X ↘ Spec (.of K))]
  [SmoothOfRelativeDimension 1 (X ↘ Spec (.of K))] [GeometricallyIntegral (X ↘ Spec (.of K))]
  {x y : X.functionField}

namespace HyperellipticEquation.IsWeierstrassCoordinates

/-- **The equation of a smooth curve has no singular point over an algebraic closure** (LMFDB
`g2c.g2curve`), in every characteristic and over imperfect fields: if `X` is a smooth proper
geometrically integral curve of genus `g` over `K`, and `x`, `y` are Weierstrass coordinates of
`K(X)` for `y² + h(x)y = f(x)`, then the affine curve `y² + h(x)y = f(x)` has no singular point with
coordinates in `K̄`. -/
lemma not_isSingularPoint_map (hg : TauCeti.genus K X.functionField = g)
    (hW : E.IsWeierstrassCoordinates x y) (a b : AlgebraicClosure K) :
    ¬(E.map (algebraMap K (AlgebraicClosure K))).IsSingularPoint a b := by
  have : X.IsCurveOver K := IsCurveOver.of_smooth K X
  have : X.IsAlgebraicCurveOver K := IsCurveOver.isAlgebraicCurveOver
  have hF : IsFunctionField (AlgebraicClosure K) (X.geometricBaseChange K).left.functionField :=
    IsAlgebraicCurveOver.isFunctionField
  exact (hW.functionFieldMap_of_isPullback (isPullback_geometricBaseChange K X)).not_isSingularPoint
    hF isIntegrallyClosedIn_of_isAlgClosed <|
      (genus_functionField_eq_of_isPullback (isPullback_geometricBaseChange K X)).trans hg

/-- **The equation of a smooth curve has no singular point at infinity over an algebraic closure**
(LMFDB `g2c.g2curve`): the equation at infinity, with polynomials `x^(g + 1) h(1/x)` and
`x^(2g + 2) f(1/x)`, has no singular point with coordinates in `K̄`, as `1 / x`, `y / x^(g + 1)` are
Weierstrass coordinates for it. -/
lemma not_isSingularPoint_reflect_map (hg : TauCeti.genus K X.functionField = g)
    (hW : E.IsWeierstrassCoordinates x y) (a b : AlgebraicClosure K) :
    ¬(E.map (algebraMap K (AlgebraicClosure K))).reflect.IsSingularPoint a b := by
  rw [reflect_map]
  exact hW.reflect.not_isSingularPoint_map hg a b

/-- **The weighted projective model of the equation of a smooth curve is smooth** over `K` (LMFDB
`g2c.g2curve`), in every characteristic and over imperfect fields, as the equation has no singular
point over `K̄`. -/
lemma smoothOfRelativeDimension_projModel (hg : TauCeti.genus K X.functionField = g)
    (hW : E.IsWeierstrassCoordinates x y) :
    SmoothOfRelativeDimension 1 (E.projModel ↘ Spec (.of K)) :=
  smoothOfRelativeDimension_projModel_of_forall_not_isSingularPoint (hW.not_isSingularPoint_map hg)
    (hW.not_isSingularPoint_reflect_map hg 0)

/-- **A smooth curve is the weighted projective model of its equation** (LMFDB `g2c.g2curve`: "a
smooth model of the curve in the weighted projective plane"): for Weierstrass coordinates `x`, `y`
of a smooth proper geometrically integral curve `X` of genus `g` over any field `K`, the isomorphism
over `K` from `X` to the weighted projective model `y² + h(x, z)y = f(x, z)` of their equation. -/
noncomputable def isoProjModel (hg : TauCeti.genus K X.functionField = g)
    (hW : E.IsWeierstrassCoordinates x y) : X ≅ E.projModel :=
  haveI : Fact (Irreducible E.equationPolynomial) := ⟨hW.irreducible_equationPolynomial⟩
  haveI : SmoothOfRelativeDimension 1 (E.projModel ↘ Spec (.of K)) :=
    hW.smoothOfRelativeDimension_projModel hg
  X.isoProjModel E hW.algEquiv

instance (hg : TauCeti.genus K X.functionField = g) (hW : E.IsWeierstrassCoordinates x y) :
    (hW.isoProjModel hg).hom.IsOver (Spec (.of K)) := by
  rw [isoProjModel]
  infer_instance

end HyperellipticEquation.IsWeierstrassCoordinates

namespace AlgebraicGeometry.Scheme

variable (X) in
/-- The genus of the function field of a smooth proper geometrically integral curve `X` over `K` is
`dim_K H¹(X, 𝒪_X)`. -/
lemma genus_functionField_eq_finrank_cohomology : TauCeti.genus K X.functionField =
    Module.finrank K (Modules.Cohomology (InvertibleSheaf.trivial X).obj 1) :=
  X.genus_eq_genus_functionField_of_smooth.symm.trans (genus_def ..)

variable (X) in
/-- **Every curve of genus two admits a degree two cover of the projective line** (LMFDB
`g2c.g2curve`), in every characteristic and over imperfect fields: a smooth proper geometrically
integral curve `X` of genus two over a field `K` has a dominant `K`-morphism `π : X ⟶ ℙ¹_K` of
degree two, given by a function `x` with `[K(X) : K(x)] = 2`. The genus is `dim_K H¹(X, 𝒪_X)`. -/
lemma exists_functionFieldDegree_eq_two
    (hg : Module.finrank K (Modules.Cohomology (InvertibleSheaf.trivial X).obj 1) = 2) :
    ∃ (π : X ⟶ projectiveLine K) (_ : π.IsOver (Spec (.of K))) (_ : IsDominant π),
      π.functionFieldDegree = 2 := by
  have : X.IsCurveOver K := IsCurveOver.of_smooth K X
  have : Smooth (X ↘ Spec (.of K)) := SmoothOfRelativeDimension.smooth 1 _
  have : ∀ p : CodimensionOnePoint X, IsDiscreteValuationRing (X.presheaf.stalk (p : X)) :=
    isDiscreteValuationRing_stalk_of_smooth K
  rcases exists_transcendental_finrank_adjoin_eq_two_of_genus_eq_two IsCurveOver.isFunctionField
    isIntegrallyClosedIn_functionField_of_geometricallyIntegral
    (X.genus_functionField_eq_finrank_cohomology.trans hg) with ⟨x, hx, hdeg⟩
  exact ⟨toProjectiveLineOfTranscendental (IsCurveOver.valuationRing_stalk K X) hx, inferInstance,
    inferInstance, (functionFieldDegree_toProjectiveLineOfTranscendental _ hx).trans hdeg⟩

variable (X) in
/-- **Every curve of genus two is a hyperelliptic curve** (LMFDB `g2c.g2curve`), in every
characteristic and over imperfect fields: a smooth proper geometrically integral curve of genus two
over a field `K` is hyperelliptic over `K`. -/
lemma isHyperellipticCurveOver_of_genus_eq_two
    (hg : Module.finrank K (Modules.Cohomology (InvertibleSheaf.trivial X).obj 1) = 2) :
    X.IsHyperellipticCurveOver K := by
  have : X.IsCurveOver K := IsCurveOver.of_smooth K X
  have : X.IsAlgebraicCurveOver K := IsCurveOver.isAlgebraicCurveOver
  have : Smooth (X ↘ Spec (.of K)) := SmoothOfRelativeDimension.smooth 1 _
  exact ⟨isHyperellipticFunctionField_of_genus_eq_two_of_perfectField
    IsAlgebraicCurveOver.isFunctionField isIntegrallyClosedIn_of_isAlgClosed <|
      (genus_functionField_eq_of_isPullback (isPullback_geometricBaseChange K X)).trans <|
        X.genus_functionField_eq_finrank_cohomology.trans hg⟩

end AlgebraicGeometry.Scheme
