import LeanBridge.ForMathlib.AlgebraicGeometry.Curve.Basic
import LeanBridge.ForMathlib.FieldTheory.FunctionField.Hyperelliptic.InseparableWeierstrassPoint
import TauCeti.AlgebraicGeometry.Curves.Genus.ConstantExtension

/-!
# Rational Weierstrass points of smooth curves over any field

A hyperelliptic curve over a field `k` (LMFDB `ag.hyperelliptic_curve`) is a smooth projective
algebraic curve over `k`, and the LMFDB counts its rational Weierstrass points among its Weierstrass
points over an algebraic closure `k̄` (LMFDB `g2c.num_rat_wpts`). Here `X` is a smooth proper
algebraic curve over `k`: an algebraic curve in the sense of
`AlgebraicGeometry.Scheme.IsAlgebraicCurveOver` (LMFDB `ag.curve`, geometrically integral,
separated and of finite type over `k`, of dimension one), smooth and proper over `k`, properness
being projectivity for curves. These are the conditions of
`AlgebraicGeometry.Scheme.IsHyperellipticCurveOver` other than the 2-to-1 map, which the statements
below do not need. The function field `k(X)` is geometrically reduced with exact constants, since
`X` is geometrically integral, and its genus does not drop under any algebraic extension `k' / k`,
separable or not, since `X` is smooth (Tau Ceti's
`TauCeti.AlgebraicGeometry.genus_eq_genus_functionField_of_constantCompositum_eq_top`). So
`LeanBridge.numRationalGeometricWeierstrassPoints_eq_of_genus_eq` applies to `F' = k(X) · k'` for an
algebraic closure `k'` of `k`, whether `k` is perfect or not.

Hence the knowl's statements on the rational Weierstrass points hold over every field: the
Weierstrass points of `X` over `k̄` that are defined over `k` are as many as the Weierstrass places
of `k(X)` of degree one; there are none when no double cover of the projective line is defined over
`k`; away from characteristic two there are at most `2g + 2` and never exactly `2g + 1`; and there
is one exactly when `X` has a model `y² = f(x)` over `k` with `deg f = 2g + 1`, in which it is the
point at infinity. Away from characteristic two, the Weierstrass points of `X` over `k̄` are the
points `(α, 0)`, for the roots `α ∈ k̄` of `f`, of every model `y² = f(x)` over `k` with
`deg f = 2g + 2` (`LeanBridge.mem_weierstrassPlaces_iff_exists_aeval_eq_zero_of_smooth`, in
`AlgebraicGeometry/Curve/GeometricWeierstrassPointModel.lean`).

## Main results

* `LeanBridge.restrict_mem_weierstrassPlaces_iff_of_smooth`: a place of `k(X) · k'` over a place of
  degree one of `k(X)` is a Weierstrass place exactly when the place below is.
* `LeanBridge.numRationalGeometricWeierstrassPoints_eq_of_smooth` (LMFDB `g2c.num_rat_wpts`): the
  Weierstrass points of `X` over `k'` defined over `k` are as many as the Weierstrass places of
  `k(X)` of degree one.
* `LeanBridge.numRationalGeometricWeierstrassPoints_eq_zero_of_smooth` (LMFDB `g2c.num_rat_wpts`):
  there are none when no double cover of the projective line is defined over `k`.
* `LeanBridge.numRationalGeometricWeierstrassPoints_le_of_smooth` and
  `LeanBridge.numRationalGeometricWeierstrassPoints_ne_two_mul_genus_add_one_of_smooth` (LMFDB
  `g2c.num_rat_wpts`): there are at most `2g + 2`, and never `2g + 1`.
* `LeanBridge.exists_sq_eq_aeval_natDegree_eq_two_mul_genus_add_one_of_smooth` (LMFDB
  `g2c.num_rat_wpts`): moving a Weierstrass point defined over `k` to infinity gives a model with
  `deg f = 2g + 1`.
* `LeanBridge.exists_mem_weierstrassPlaces_degree_restrict_eq_one_ord_restrict_neg_of_odd_of_smooth`
  (LMFDB `g2c.num_rat_wpts`): a model with `deg f` odd has a Weierstrass point defined over `k` at
  infinity.

## References

* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., GTM 254, Springer, 2009,
  Theorem 3.6.3 and Section 6.2.
* R. Hartshorne, *Algebraic Geometry*, GTM 52, Springer, 1977, Proposition III.9.3.
-/

open Polynomial TauCeti AlgebraicGeometry Scheme

open scoped IntermediateField

namespace LeanBridge

universe u

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))] [IsIntegral X]
  [X.IsAlgebraicCurveOver k] [Smooth (X ↘ Spec (.of k))] [IsProper (X ↘ Spec (.of k))]
  {k' : Type u} [Field k'] [Algebra k k'] [Algebra.IsAlgebraic k k'] {F' : Type*} [Field F']
  [Algebra k F'] [Algebra k' F'] [Algebra X.functionField F'] [IsScalarTower k k' F']
  [IsScalarTower k X.functionField F'] [Algebra.IsIntegral X.functionField F'] {P' : Place k' F'}

/-- **A point over a rational point of a smooth curve is a Weierstrass point exactly when the point
below is**: for a smooth proper algebraic curve `X` over a field `k`, perfect or not, of genus at
least two, and `F' = k(X) · k'` for an algebraic extension `k' / k`, separable or not, a place `P'`
of `F' / k'` over a place of `k(X)` of degree one is a Weierstrass place of `F' / k'` exactly when
the place below is one of `k(X) / k`. -/
lemma restrict_mem_weierstrassPlaces_iff_of_smooth (hg : 2 ≤ genus k X.functionField)
    (h : constantCompositum X.functionField k' F' = ⊤)
    (hP' : (P'.restrict k X.functionField).degree = 1) :
    P'.restrict k X.functionField ∈ weierstrassPlaces k X.functionField ↔
      P' ∈ weierstrassPlaces k' F' := by
  have hF : IsFunctionField k X.functionField := IsAlgebraicCurveOver.isFunctionField
  have : SmoothOfRelativeDimension 1 (X ↘ Spec (.of k)) :=
    smoothOfRelativeDimension_one_of_isFunctionField hF
  have : Algebra.IsGeometricallyReduced k X.functionField :=
    .of_isReduced_tensorProduct' (AlgebraicClosure k)
  exact restrict_mem_weierstrassPlaces_iff_of_genus_eq hF
    isIntegrallyClosedIn_functionField_of_geometricallyIntegral hg h
    (genus_eq_genus_functionField_of_constantCompositum_eq_top h) hP'

/-- **The rational Weierstrass points of a smooth curve** (LMFDB `g2c.num_rat_wpts`): for a smooth
proper algebraic curve `X` over a field `k`, perfect or not, of genus at least two, and
`F' = k(X) · k'` for an algebraic extension `k' / k`, for instance an algebraic closure of `k`, the
Weierstrass points of `X` over `k'` defined over `k` are as many as the places of `k(X)` of degree
one ramified in a double cover of the projective line defined over `k`, by restriction. -/
lemma numRationalGeometricWeierstrassPoints_eq_of_smooth (hg : 2 ≤ genus k X.functionField)
    (h : constantCompositum X.functionField k' F' = ⊤) :
    numRationalGeometricWeierstrassPoints k X.functionField k' F' =
      numRationalWeierstrassPoints k X.functionField :=
  numRationalGeometricWeierstrassPoints_eq_of_forall_restrict_mem_iff
    IsAlgebraicCurveOver.isFunctionField h fun _ ↦ restrict_mem_weierstrassPlaces_iff_of_smooth hg h

/-- **No rational Weierstrass points without a double cover defined over `k`** (LMFDB
`g2c.num_rat_wpts`): for a smooth proper algebraic curve `X` over a field `k` of genus at least two,
if `k(X)` has no rational subfield `k(x)` of index two, then no Weierstrass point of `X` over an
algebraic extension `k'` of `k` is defined over `k`. -/
lemma numRationalGeometricWeierstrassPoints_eq_zero_of_smooth (hg : 2 ≤ genus k X.functionField)
    (h : constantCompositum X.functionField k' F' = ⊤)
    (hx : ∀ z : X.functionField, Transcendental k z → Module.finrank k⟮z⟯ X.functionField ≠ 2) :
    numRationalGeometricWeierstrassPoints k X.functionField k' F' = 0 := by
  have he : {P ∈ weierstrassPlaces k X.functionField | P.degree = 1} = ∅ :=
    Set.eq_empty_of_forall_notMem fun P ⟨⟨z, hz, hz2, _⟩, _⟩ ↦ hx z hz hz2
  rw [numRationalGeometricWeierstrassPoints_eq_of_smooth hg h, numRationalWeierstrassPoints, he,
    Set.ncard_empty]

/-- **At most `2g + 2` rational Weierstrass points on a smooth curve** (LMFDB `g2c.num_rat_wpts`):
for a smooth proper algebraic curve `X` of genus `g ≥ 2` over a field `k` of characteristic not two,
perfect or not, at most `2g + 2` Weierstrass points of `X` over an algebraic extension `k'` of `k`
are defined over `k`. -/
lemma numRationalGeometricWeierstrassPoints_le_of_smooth (h2 : (2 : k) ≠ 0)
    (hg : 2 ≤ genus k X.functionField) (h : constantCompositum X.functionField k' F' = ⊤) :
    numRationalGeometricWeierstrassPoints k X.functionField k' F' ≤
      2 * genus k X.functionField + 2 := by
  rcases em (∃ z : X.functionField, Transcendental k z ∧
    Module.finrank k⟮z⟯ X.functionField = 2) with ⟨z, hz, hz2⟩ | hx
  · rw [numRationalGeometricWeierstrassPoints_eq_of_smooth hg h]
    exact numRationalWeierstrassPoints_le h2
      isIntegrallyClosedIn_functionField_of_geometricallyIntegral
      (isHyperellipticFunctionField_of_finrank_adjoin_eq_two h2 hg hz hz2)
  · rw [numRationalGeometricWeierstrassPoints_eq_zero_of_smooth hg h
      fun z hz hz2 ↦ hx ⟨z, hz, hz2⟩]
    omega

/-- **Never exactly `2g + 1` rational Weierstrass points on a smooth curve** (LMFDB
`g2c.num_rat_wpts`): for a smooth proper algebraic curve `X` of genus `g ≥ 2` over a field `k` of
characteristic not two, perfect or not, the number of Weierstrass points of `X` over an algebraic
extension `k'` of `k`, for instance an algebraic closure, that are defined over `k` is never
`2g + 1`. -/
lemma numRationalGeometricWeierstrassPoints_ne_two_mul_genus_add_one_of_smooth (h2 : (2 : k) ≠ 0)
    (hg : 2 ≤ genus k X.functionField) (h : constantCompositum X.functionField k' F' = ⊤) :
    numRationalGeometricWeierstrassPoints k X.functionField k' F' ≠
      2 * genus k X.functionField + 1 := by
  rcases em (∃ z : X.functionField, Transcendental k z ∧
    Module.finrank k⟮z⟯ X.functionField = 2) with ⟨z, hz, hz2⟩ | hx
  · rw [numRationalGeometricWeierstrassPoints_eq_of_smooth hg h]
    exact numRationalWeierstrassPoints_ne_two_mul_genus_add_one h2
      isIntegrallyClosedIn_functionField_of_geometricallyIntegral
      (isHyperellipticFunctionField_of_finrank_adjoin_eq_two h2 hg hz hz2)
  · rw [numRationalGeometricWeierstrassPoints_eq_zero_of_smooth hg h
      fun z hz hz2 ↦ hx ⟨z, hz, hz2⟩]
    omega

/-- **Moving a rational Weierstrass point of a smooth curve to infinity** (LMFDB
`g2c.num_rat_wpts`): for a smooth proper algebraic curve `X` of genus `g ≥ 2` over a field `k` of
characteristic not two, perfect or not, if a Weierstrass point `P'` of `X` over an algebraic
extension `k'` of `k` is defined over `k`, then `k(X)` has a model `y² = f(x)` over `k` with `f`
squarefree of degree `2g + 1`, in which `P'` lies over the pole of `x`, the point at infinity. -/
lemma exists_sq_eq_aeval_natDegree_eq_two_mul_genus_add_one_of_smooth (h2 : (2 : k) ≠ 0)
    (hg : 2 ≤ genus k X.functionField) (h : constantCompositum X.functionField k' F' = ⊤)
    (hP : P' ∈ weierstrassPlaces k' F') (hP₁ : (P'.restrict k X.functionField).degree = 1) :
    ∃ (x : X.functionField) (f : k[X]) (y : X.functionField), Transcendental k x ∧ Squarefree f ∧
      f.natDegree = 2 * genus k X.functionField + 1 ∧ y ^ 2 = aeval x f ∧ k⟮x⟯⟮y⟯ = ⊤ ∧
      (P'.restrict k X.functionField).ord x < 0 :=
  exists_sq_eq_aeval_natDegree_eq_two_mul_genus_add_one h2
    isIntegrallyClosedIn_functionField_of_geometricallyIntegral hg
    ((restrict_mem_weierstrassPlaces_iff_of_smooth hg h hP₁).2 hP) hP₁

/-- **A model of odd degree has a rational Weierstrass point at infinity** (LMFDB
`g2c.num_rat_wpts`): for a smooth proper algebraic curve `X` of genus at least two over a field `k`,
perfect or not, if `k(X) = k(x, y)` with `y² = f(x)` and `deg f` odd, then a Weierstrass point of
`X` over an algebraic extension `k'` of `k` above the pole of `x`, the point at infinity, is defined
over `k`. So a smooth curve without a rational Weierstrass point has no such model. -/
lemma exists_mem_weierstrassPlaces_degree_restrict_eq_one_ord_restrict_neg_of_odd_of_smooth
    (hg : 2 ≤ genus k X.functionField) (h : constantCompositum X.functionField k' F' = ⊤)
    {x y : X.functionField} {f : k[X]} (hx : Transcendental k x) (hodd : Odd f.natDegree)
    (hy : y ^ 2 = aeval x f) (hgen : k⟮x⟯⟮y⟯ = ⊤) : ∃ P' ∈ weierstrassPlaces k' F',
      (P'.restrict k X.functionField).degree = 1 ∧ (P'.restrict k X.functionField).ord x < 0 := by
  rcases exists_mem_weierstrassPlaces_degree_eq_one_ord_neg_of_odd hx hodd hy hgen with
    ⟨P, hP, hP₁, hPx⟩
  rcases (Place.existsUnique_restrict_eq_of_degree_eq_one_of_constantCompositum_eq_top
    IsAlgebraicCurveOver.isFunctionField h hP₁).exists with ⟨P', rfl⟩
  exact ⟨P', (restrict_mem_weierstrassPlaces_iff_of_smooth hg h hP₁).1 hP, hP₁, hPx⟩

end LeanBridge
