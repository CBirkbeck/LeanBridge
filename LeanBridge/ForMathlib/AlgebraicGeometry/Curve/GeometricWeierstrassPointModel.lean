import LeanBridge.ForMathlib.AlgebraicGeometry.Curve.GeometricWeierstrassPoint
import LeanBridge.ForMathlib.FieldTheory.FunctionField.Hyperelliptic.ModelBaseChange

/-!
# The Weierstrass points of a smooth curve and its models over `k`

A hyperelliptic curve `X` of genus `g` over a field `k` of characteristic not two (LMFDB
`ag.hyperelliptic_curve`) has a model `y² = f(x)` over `k` with `deg f = 2g + 2` when its 2-to-1 map
is defined over `k` and unramified above some `k`-rational point of the projective line
(`LeanBridge.exists_sq_eq_aeval_natDegree_eq_two_mul_genus_add_two_iff`), and the LMFDB describes
the Weierstrass points of `X` over an algebraic closure `k̄` as the points `(α, 0)` for the roots
`α ∈ k̄` of `f` (LMFDB `g2c.num_rat_wpts`). Here `X` is a smooth proper algebraic curve over `k`, as
in `AlgebraicGeometry/Curve/GeometricWeierstrassPoint.lean`: these are the conditions of
`AlgebraicGeometry.Scheme.IsHyperellipticCurveOver` other than the 2-to-1 map, which the model
provides. The description holds for every such curve of genus at least two over every field of
characteristic not two, perfect or not, and for every such model: `f` is squarefree, since
`deg f = 2g + 2`, and it stays squarefree over `k̄`, since the genus of `k(X)` does not drop over
`k̄` (Tau Ceti's
`TauCeti.AlgebraicGeometry.genus_eq_genus_functionField_of_constantCompositum_eq_top`; see
`FieldTheory/FunctionField/Hyperelliptic/ModelBaseChange.lean`).

## Main results

* `LeanBridge.mem_weierstrassPlaces_iff_exists_aeval_eq_zero_of_smooth` (LMFDB `g2c.num_rat_wpts`):
  the Weierstrass points over `k̄` of a smooth curve with a model `y² = f(x)` over `k` of degree
  `2g + 2` are the points `(α, 0)` for the roots `α ∈ k̄` of `f`.

## References

* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., GTM 254, Springer, 2009,
  Section 6.2.
* R. Hartshorne, *Algebraic Geometry*, GTM 52, Springer, 1977, Proposition III.9.3.
-/

open Polynomial TauCeti AlgebraicGeometry Scheme

open scoped IntermediateField

namespace LeanBridge

universe u

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))] [IsIntegral X]
  [X.IsAlgebraicCurveOver k] [Smooth (X ↘ Spec (.of k))] [IsProper (X ↘ Spec (.of k))] {k' : Type u}
  [Field k'] [Algebra k k'] [IsAlgClosed k'] [Algebra.IsAlgebraic k k'] {F' : Type*} [Field F']
  [Algebra k F'] [Algebra k' F'] [Algebra X.functionField F'] [IsScalarTower k k' F']
  [IsScalarTower k X.functionField F'] {P' : Place k' F'} {x y : X.functionField} {f : k[X]}

/-- **The Weierstrass points of a smooth curve are the points `(α, 0)` of a model over `k`** (LMFDB
`g2c.num_rat_wpts`): let `X` be a smooth proper algebraic curve of genus `g ≥ 2` over a field `k` of
characteristic not two, perfect or not, with a model `y² = f(x)` over `k`, that is `k(X) = k(x, y)`,
where `deg f = 2g + 2`, and `F' = k(X) · k'` for an algebraic closure `k'` of `k`. Then the
Weierstrass points of `X` over `k'` are the points `(α, 0)` for the roots `α ∈ k'` of `f`: a place
of `F' / k'` is a Weierstrass place exactly when `x - α` and `y` vanish at it for such an `α`. -/
lemma mem_weierstrassPlaces_iff_exists_aeval_eq_zero_of_smooth (h2 : (2 : k) ≠ 0)
    (hg : 2 ≤ genus k X.functionField) (h : constantCompositum X.functionField k' F' = ⊤)
    (hx : Transcendental k x) (hdeg : f.natDegree = 2 * genus k X.functionField + 2)
    (hy : y ^ 2 = aeval x f) (hgen : k⟮x⟯⟮y⟯ = ⊤) : P' ∈ weierstrassPlaces k' F' ↔ ∃ α : k',
      aeval α f = 0 ∧ 0 < P'.ord (algebraMap X.functionField F' x - algebraMap k' F' α) ∧
      0 < P'.ord (algebraMap X.functionField F' y) := by
  have : SmoothOfRelativeDimension 1 (X ↘ Spec (.of k)) :=
    smoothOfRelativeDimension_one_of_isFunctionField IsAlgebraicCurveOver.isFunctionField
  exact mem_weierstrassPlaces_iff_exists_aeval_eq_zero_of_genus_eq h2 h
    (genus_eq_genus_functionField_of_constantCompositum_eq_top h) hx
    (squarefree_of_genus_eq h2 isIntegrallyClosedIn_functionField_of_geometricallyIntegral
      (by omega) hx (by omega) hy hgen) (by omega)
    (hdeg ▸ (even_two_mul (genus k X.functionField)).add even_two) hy hgen

end LeanBridge
