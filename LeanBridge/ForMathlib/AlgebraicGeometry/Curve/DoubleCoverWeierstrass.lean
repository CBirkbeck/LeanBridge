import LeanBridge.ForMathlib.AlgebraicGeometry.Curve.GonalityMorphism
import LeanBridge.ForMathlib.AlgebraicGeometry.GenusTwo.SimplifiedEquation
import LeanBridge.ForMathlib.AlgebraicGeometry.GenusTwo.WeierstrassModel

/-!
# Weierstrass models of curves with a double cover of the projective line

Let `X` be a smooth proper geometrically integral curve of genus `g` over a field `K` with a 2-to-1
map `π : X ⟶ ℙ¹_K` defined over `K`, a dominant `K`-morphism of degree two. Then `X` has a
**Weierstrass model** `y² + h(x)y = f(x)` with `deg h ≤ g + 1` and `deg f ≤ 2g + 2` (LMFDB
`ag.hyperelliptic_curve`), in every characteristic: the pullback `x` of the coordinate of `ℙ¹_K` has
`[K(X) : K(x)] = 2`, the function field `K(X)` has genus `g` and exact constant field `K`, and the
Riemann–Roch argument of `HyperellipticEquation.exists_isWeierstrassCoordinates` gives `y ∈ K(X)`
with `K(X) = K(x, y)` satisfying such an equation. So `K(X)` is isomorphic over `K` to the function
field `K(x)[Y] / (Y² + h(x)Y - f(x))` of the equation. Away from characteristic two, completing the
square, `x` and `w = 2y + h(x)` satisfy the simplified equation `w² = 4f(x) + h(x)²`, a model of the
form `y² = f(x)`, and the function fields of the two equations are isomorphic.

This covers the hyperelliptic curves of every genus `g ≥ 2` whose 2-to-1 map is defined over `K`.
A hyperelliptic curve over `K` in the sense of `AlgebraicGeometry.Scheme.IsHyperellipticCurveOver`
only has such a map over an algebraic closure of `K`; over `K`, its canonical map is 2-to-1 onto a
curve of genus zero, which is not formalised, and a curve of genus zero with a rational point is
`ℙ¹_K` (Tau Ceti's
`AlgebraicGeometry.Scheme.exists_iso_projectiveLine_of_genus_eq_zero_of_section`).

## Main definitions

* `HyperellipticEquation.simplifiedAlgEquiv` (LMFDB `g2c.simple_equation`): away from
  characteristic two, the function field of an equation is that of its simplified equation.

## Main results

* `HyperellipticEquation.IsWeierstrassCoordinates.simplified` (LMFDB `ag.hyperelliptic_curve`):
  away from characteristic two, completing the square gives Weierstrass coordinates `x`,
  `2y + h(x)` for the simplified equation `y² = 4f(x) + h(x)²`.
* `AlgebraicGeometry.Scheme.Hom.exists_isWeierstrassCoordinates` (LMFDB `ag.hyperelliptic_curve`):
  a smooth proper geometrically integral curve of genus `g` with a 2-to-1 map `π` to `ℙ¹_K` has
  Weierstrass coordinates whose first coordinate is the pullback of the coordinate of `ℙ¹_K`.
* `AlgebraicGeometry.Scheme.Hom.exists_hyperellipticEquation_algEquiv_functionField` (LMFDB
  `ag.hyperelliptic_curve`): its function field is that of a Weierstrass equation of genus `g`.
* `AlgebraicGeometry.Scheme.Hom.exists_isWeierstrassCoordinates_h_eq_zero` (LMFDB
  `ag.hyperelliptic_curve`): away from characteristic two, the equation can be taken of the form
  `y² = f(x)`.

## References

* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., GTM 254, Springer, 2009,
  Section 6.2.
-/

open Polynomial TauCeti AlgebraicGeometry Scheme

open scoped IntermediateField

universe u

variable {g : ℕ} {K : Type u} {F : Type*} [Field K] [Field F] [Algebra K F]
  {E : HyperellipticEquation g K} {x y : F} {X : Scheme.{u}} [X.Over (Spec (.of K))] [IsIntegral X]
  [IsProper (X ↘ Spec (.of K))] [SmoothOfRelativeDimension 1 (X ↘ Spec (.of K))]
  [GeometricallyIntegral (X ↘ Spec (.of K))] (π : X ⟶ projectiveLine K) [π.IsOver (Spec (.of K))]
  [IsDominant π]

namespace HyperellipticEquation

variable [Invertible (2 : K)] in
/-- **Completing the square** (LMFDB `ag.hyperelliptic_curve`): away from characteristic two,
Weierstrass coordinates `x`, `y` for `y² + h(x)y = f(x)` give Weierstrass coordinates `x`,
`2y + h(x)` for the simplified equation `y² = 4f(x) + h(x)²`. -/
lemma IsWeierstrassCoordinates.simplified (hW : E.IsWeierstrassCoordinates x y) :
    E.simplified.IsWeierstrassCoordinates x (2 * y + aeval x E.h) := by
  refine ⟨hW.transcendental, hW.finrank_adjoin, hW.two_mul_add_notMem_adjoin, ?_⟩
  rw [simplified_h, simplified_f, map_zero, zero_mul, add_zero]
  exact hW.two_mul_add_sq

variable (E) [Invertible (2 : K)] [Fact (Irreducible E.equationPolynomial)] in
/-- The isomorphism over `K` from the function field of an equation `y² + h(x)y = f(x)` to that of
its simplified equation `y² = 4f(x) + h(x)²` (LMFDB `g2c.simple_equation`), away from
characteristic two, sending `x` to `x` and `2y + h(x)` to the class of `Y`: both equations define
the same curve. -/
noncomputable def simplifiedAlgEquiv : E.FunctionField ≃ₐ[K] E.simplified.FunctionField :=
  E.isWeierstrassCoordinates.simplified.algEquiv.symm

end HyperellipticEquation

namespace AlgebraicGeometry.Scheme.Hom

/-- **A curve with a 2-to-1 map to the projective line has Weierstrass coordinates** (LMFDB
`ag.hyperelliptic_curve`): if a smooth proper geometrically integral curve `X` of genus `g` over `K`
has a dominant `K`-morphism `π : X ⟶ ℙ¹_K` of degree two, then the pullback `x` of the coordinate
of `ℙ¹_K` and some `y ∈ K(X)` are Weierstrass coordinates for an equation `y² + h(x)y = f(x)` with
`deg h ≤ g + 1` and `deg f ≤ 2g + 2`, in every characteristic. The genus is
`dim_K H¹(X, 𝒪_X)`. -/
lemma exists_isWeierstrassCoordinates (hπ : π.functionFieldDegree = 2)
    (hg : Module.finrank K (Modules.Cohomology (InvertibleSheaf.trivial X).obj 1) = g) :
    ∃ (E : HyperellipticEquation g K) (y : X.functionField),
      E.IsWeierstrassCoordinates (π.functionFieldMap (projectiveLineCoordinate K)) y := by
  have : X.IsCurveOver K := IsCurveOver.of_smooth K X
  have hgF : TauCeti.genus K X.functionField = g := by
    rw [← X.genus_eq_genus_functionField_of_smooth, genus_def, hg]
  exact HyperellipticEquation.exists_isWeierstrassCoordinates IsCurveOver.isFunctionField
    isIntegrallyClosedIn_functionField_of_geometricallyIntegral hgF
    (transcendental_functionFieldMap_projectiveLineCoordinate π)
    ((functionFieldDegree_eq_finrank_adjoin π).symm.trans hπ)

/-- **A curve with a 2-to-1 map to the projective line has a Weierstrass model** (LMFDB
`ag.hyperelliptic_curve`): if a smooth proper geometrically integral curve `X` of genus `g` over `K`
has a dominant `K`-morphism `π : X ⟶ ℙ¹_K` of degree two, then its function field is isomorphic over
`K` to that of a Weierstrass equation `y² + h(x)y = f(x)` with `deg h ≤ g + 1` and
`deg f ≤ 2g + 2`, in every characteristic. -/
lemma exists_hyperellipticEquation_algEquiv_functionField (hπ : π.functionFieldDegree = 2)
    (hg : Module.finrank K (Modules.Cohomology (InvertibleSheaf.trivial X).obj 1) = g) :
    ∃ E : HyperellipticEquation g K, Nonempty (E.FunctionField ≃ₐ[K] X.functionField) :=
  (π.exists_isWeierstrassCoordinates hπ hg).imp fun _ ⟨_, hW⟩ ↦ ⟨hW.algEquiv⟩

variable [Invertible (2 : K)] in
/-- **A curve with a 2-to-1 map to the projective line has a Weierstrass model `y² = f(x)`** away
from characteristic two (LMFDB `ag.hyperelliptic_curve`): completing the square, the pullback `x` of
the coordinate of `ℙ¹_K` and some `y ∈ K(X)` are Weierstrass coordinates for an equation with
`h = 0`. -/
lemma exists_isWeierstrassCoordinates_h_eq_zero (hπ : π.functionFieldDegree = 2)
    (hg : Module.finrank K (Modules.Cohomology (InvertibleSheaf.trivial X).obj 1) = g) :
    ∃ (E : HyperellipticEquation g K) (y : X.functionField), E.h = 0 ∧
      E.IsWeierstrassCoordinates (π.functionFieldMap (projectiveLineCoordinate K)) y := by
  rcases π.exists_isWeierstrassCoordinates hπ hg with ⟨E, y, hW⟩
  exact ⟨E.simplified, _, rfl, hW.simplified⟩

end AlgebraicGeometry.Scheme.Hom
