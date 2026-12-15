import LeanBridge.ForMathlib.AlgebraicGeometry.GenusTwo.Curve
import LeanBridge.ForMathlib.AlgebraicGeometry.GenusTwo.IsomorphicEquations
import LeanBridge.ForMathlib.AlgebraicGeometry.GenusTwo.WeierstrassCoordinates
import TauCeti.AlgebraicGeometry.Curves.Genus.ConstantExtension

/-!
# Weierstrass equations of genus two curves

Every smooth, proper, geometrically integral curve `X` of genus two over a field `K` can be defined
by a **Weierstrass equation** `y² + h(x)y = f(x)` (LMFDB `g2c.g2curve`): its function field `K(X)`
has genus two and exact constant field `K`, so that it is isomorphic over `K` to the function field
`K(x)[Y] / (Y² + h(x)Y - f(x))` of an equation with `deg h ≤ 3`, `deg f ≤ 6`, and `deg h = 3` or
`deg f ∈ {5, 6}`. This holds in every characteristic. Over a perfect field in which `2` is
invertible, such as `ℚ`, the equation has nonzero discriminant, so that it is a `GenusTwoCurve`. For
the smooth curve `X` itself, the discriminant is nonzero over every field
(`HyperellipticEquation.IsWeierstrassCoordinates.Δ_toModel_ne_zero`).

Conversely, the coordinates `x` and `y` of the function field of an irreducible equation are
Weierstrass coordinates for it. So the results on Weierstrass coordinates apply to the function
field of every `GenusTwoCurve`, and an equation whose function field has genus `g` and exact
constants has `deg h = g + 1` or `deg f ≥ 2g + 1`.

## Main results

* `HyperellipticEquation.isWeierstrassCoordinates`: the coordinates of the function field of an
  irreducible equation are Weierstrass coordinates for it.
* `HyperellipticEquation.natDegree_h_eq_or_le_natDegree_f_of_genus_eq` (LMFDB `g2c.g2curve`): an
  equation whose function field has genus `g` and exact constants has `deg h = g + 1` or
  `deg f ≥ 2g + 1`, in every characteristic.
* `GenusTwoCurve.exists_algEquiv_functionField` (LMFDB `g2c.g2curve`): over a perfect field in
  which `2` is invertible, every genus two function field with exact constants is the function
  field of a `GenusTwoCurve`.
* `AlgebraicGeometry.Scheme.exists_hyperellipticEquation_algEquiv_functionField` (LMFDB
  `g2c.g2curve`): every smooth proper geometrically integral curve of genus two is defined by a
  Weierstrass equation, in every characteristic.
* `AlgebraicGeometry.Scheme.exists_genusTwoCurve_algEquiv_functionField` (LMFDB `g2c.g2curve`):
  over a perfect field in which `2` is invertible, the equation can be taken with nonzero
  discriminant.

## References

* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., GTM 254, Springer, 2009,
  Section 6.2.
-/

open Polynomial TauCeti AlgebraicGeometry Scheme

open scoped IntermediateField

universe u

variable {g : ℕ} {K : Type u} {F : Type*} [Field K] [Field F] [Algebra K F]
  (E : HyperellipticEquation g K) [Fact (Irreducible E.equationPolynomial)] (X : Scheme.{u})
  [X.Over (Spec (.of K))] [IsIntegral X] [IsProper (X ↘ Spec (.of K))]
  [SmoothOfRelativeDimension 1 (X ↘ Spec (.of K))] [GeometricallyIntegral (X ↘ Spec (.of K))]

namespace HyperellipticEquation

/-- **The coordinates of the function field of an equation are Weierstrass coordinates for it**:
for an irreducible equation polynomial, `x` is transcendental with `[K(x, y) : K(x)] = 2`, and `y`
is a root of `Y² + h(x)Y - f(x)` outside `K(x)`. -/
lemma isWeierstrassCoordinates :
    E.IsWeierstrassCoordinates (algebraMap (RatFunc K) E.FunctionField RatFunc.X) E.y :=
  ⟨E.transcendental_algebraMap_X, E.finrank_adjoin_algebraMap_X, fun hy ↦
    E.y_ne_algebraMap _ (algebraMap_algEquivOfTranscendental_algebraMap_X_symm_apply
      (hx := E.transcendental_algebraMap_X) ⟨E.y, hy⟩).symm,
    by simpa only [aeval_algebraMap_apply, RatFunc.aeval_X_left_eq_algebraMap] using E.y_sq_add⟩

/-- **An equation whose function field has genus `g` has `deg h = g + 1` or `deg f ≥ 2g + 1`**
(LMFDB `g2c.g2curve`: "in order to have genus 2 we must have `deg h = 3` or `deg f = 5, 6`"), in
every characteristic, when the constant field of the function field is exact. -/
lemma natDegree_h_eq_or_le_natDegree_f_of_genus_eq (hex : IsIntegrallyClosedIn K E.FunctionField)
    (hg : genus K E.FunctionField = g) : E.h.natDegree = g + 1 ∨ 2 * g + 1 ≤ E.f.natDegree :=
  E.isWeierstrassCoordinates.natDegree_h_eq_or_le_natDegree_f E.isFunctionField hex hg

end HyperellipticEquation

variable [PerfectField K] [Invertible (2 : K)] in
/-- **Every genus two function field over a perfect field in which `2` is invertible is the
function field of a genus two curve** `y² + h(x)y = f(x)` with nonzero discriminant (LMFDB
`g2c.g2curve`), when its constant field is exact. -/
lemma GenusTwoCurve.exists_algEquiv_functionField (hF : IsFunctionField K F)
    (hex : IsIntegrallyClosedIn K F) (hg : genus K F = 2) :
    ∃ C : GenusTwoCurve K, Nonempty (C.FunctionField ≃ₐ[K] F) := by
  rcases HyperellipticEquation.exists_isWeierstrassCoordinates_of_genus_eq_two hF hex hg with
    ⟨E, x, y, hW⟩
  exact ⟨⟨E, hW.discriminant_ne_zero hF hex hg⟩, ⟨hW.algEquiv⟩⟩

namespace AlgebraicGeometry.Scheme

/-- **Every smooth proper geometrically integral curve of genus two is defined by a Weierstrass
equation** (LMFDB `g2c.g2curve`), in every characteristic: its function field is isomorphic over
`K` to that of an equation `y² + h(x)y = f(x)` with `deg h = 3` or `deg f ∈ {5, 6}`. The genus is
`dim_K H¹(X, 𝒪_X)`. -/
lemma exists_hyperellipticEquation_algEquiv_functionField
    (hg : Module.finrank K (Modules.Cohomology (InvertibleSheaf.trivial X).obj 1) = 2) :
    ∃ E : HyperellipticEquation 2 K, (E.h.natDegree = 3 ∨ 5 ≤ E.f.natDegree) ∧
      Nonempty (E.FunctionField ≃ₐ[K] X.functionField) := by
  have : X.IsCurveOver K := IsCurveOver.of_smooth K X
  have hgF : TauCeti.genus K X.functionField = 2 := by
    rw [← X.genus_eq_genus_functionField_of_smooth, genus_def, hg]
  exact HyperellipticEquation.exists_algEquiv_functionField_of_genus_eq_two
    IsCurveOver.isFunctionField isIntegrallyClosedIn_functionField_of_geometricallyIntegral hgF

variable [PerfectField K] [Invertible (2 : K)] in
/-- **Every smooth proper geometrically integral curve of genus two over a perfect field in which
`2` is invertible is defined by a Weierstrass equation with nonzero discriminant** (LMFDB
`g2c.g2curve`): its function field is isomorphic over `K` to that of a `GenusTwoCurve`. This covers
the LMFDB's curves, over `ℚ`. -/
lemma exists_genusTwoCurve_algEquiv_functionField
    (hg : Module.finrank K (Modules.Cohomology (InvertibleSheaf.trivial X).obj 1) = 2) :
    ∃ C : GenusTwoCurve K, Nonempty (C.FunctionField ≃ₐ[K] X.functionField) := by
  have : X.IsCurveOver K := IsCurveOver.of_smooth K X
  have hgF : TauCeti.genus K X.functionField = 2 := by
    rw [← X.genus_eq_genus_functionField_of_smooth, genus_def, hg]
  exact GenusTwoCurve.exists_algEquiv_functionField IsCurveOver.isFunctionField
    isIntegrallyClosedIn_functionField_of_geometricallyIntegral hgF

end AlgebraicGeometry.Scheme
