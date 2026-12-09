import LeanBridge.ForMathlib.AlgebraicGeometry.GenusTwo.IsomorphicEquations
import LeanBridge.ForMathlib.AlgebraicGeometry.GenusTwo.WeierstrassPointCount
import LeanBridge.ForMathlib.FieldTheory.FunctionField.Hyperelliptic.GeometricWeierstrassPoint

/-!
# Rational Weierstrass points of Weierstrass equations over an algebraic closure

The LMFDB counts the rational Weierstrass points of a curve over `ℚ` among its Weierstrass points
over `ℚ̄` (LMFDB `g2c.num_rat_wpts`). For the function field of a Weierstrass equation
`y² + h(x)y = f(x)` of genus `g ≥ 2` over a field `K` of characteristic other than two, and its
function field `F'` over a separable algebraic extension `k'` of `K`, the Weierstrass points over
`k'` defined over `K` are as many as the roots of `4f + h²` in `K`, plus one when `4f + h²` has odd
degree. Over `ℚ`, the curve `y² = x (x - 1) ⋯ (x - n + 1) (x^(2g + 2 - n) - 2)` has exactly `n` of
them, for every `g ≥ 2`, `n ≤ 2g + 2` and `n ≠ 2g + 1`.

## Main results

* `HyperellipticEquation.numRationalGeometricWeierstrassPoints_functionField` (LMFDB
  `g2c.num_rat_wpts`): the Weierstrass points over `k'` defined over `K` are as many as the roots of
  `4f + h²` in `K`, plus one when its degree is odd.
* `LeanBridge.numRationalGeometricWeierstrassPoints_weierstrassCountEquation` (LMFDB
  `g2c.num_rat_wpts`): over `ℚ` every number `n ≤ 2g + 2` other than `2g + 1` occurs.

## References

* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., GTM 254, Springer, 2009,
  Proposition 6.2.3 and Section 3.6.
-/

open TauCeti LeanBridge

variable {g n : ℕ} {K k' F' : Type*} [Field K] [Invertible (2 : K)] [DecidableEq K] [Field k']
  [Field F'] [Algebra K k'] [Algebra K F'] [Algebra k' F'] [IsScalarTower K k' F']
  [Algebra.IsSeparable K k'] {E : HyperellipticEquation g K}
  [Fact (Irreducible E.equationPolynomial)] [Algebra E.FunctionField F']
  [IsScalarTower K E.FunctionField F'] [Algebra.IsIntegral E.FunctionField F'] (hn : n ≤ 2 * g + 2)

/-- **The number of rational Weierstrass points of a Weierstrass equation over an algebraic
closure** (LMFDB `g2c.num_rat_wpts`): for the function field of a Weierstrass equation
`y² + h(x)y = f(x)` of genus `g ≥ 2` with nonzero discriminant, away from characteristic two, and
its function field `F'` over a separable algebraic extension `k'` of `K`, the Weierstrass points
over `k'` defined over `K` are as many as the roots of `4f + h²` in `K`, plus one, the point at
infinity, when `4f + h²` has odd degree `2g + 1`. -/
lemma HyperellipticEquation.numRationalGeometricWeierstrassPoints_functionField
    (hE : E.discriminant ≠ 0) (hg : 2 ≤ g) (h : constantCompositum E.FunctionField k' F' = ⊤) :
    numRationalGeometricWeierstrassPoints K E.FunctionField k' F' =
      E.simplifiedPolynomial.roots.toFinset.card + E.simplifiedPolynomial.natDegree % 2 := by
  rw [numRationalGeometricWeierstrassPoints_eq E.isFunctionField (isIntegrallyClosedIn hE)
    (by rwa [genus_functionField hE]) h]
  exact numRationalWeierstrassPoints_functionField hE hg

/-- **Every number of rational Weierstrass points other than `2g + 1` occurs over `ℚ`** (LMFDB
`g2c.num_rat_wpts`), counted as the knowl does among the Weierstrass points over an algebraic
closure: for `g ≥ 2`, `n ≤ 2g + 2` and `n ≠ 2g + 1`, exactly `n` Weierstrass points of the curve
`y² = x (x - 1) ⋯ (x - n + 1) (x^(2g + 2 - n) - 2)` over an algebraic extension `k'` of `ℚ` are
defined over `ℚ`. -/
lemma LeanBridge.numRationalGeometricWeierstrassPoints_weierstrassCountEquation (hg : 2 ≤ g)
    (hn' : n ≠ 2 * g + 1) [Algebra ℚ k'] [Algebra ℚ F'] [IsScalarTower ℚ k' F']
    [Algebra.IsAlgebraic ℚ k']
    [Fact (Irreducible (weierstrassCountEquation g n hn).equationPolynomial)]
    [Algebra (weierstrassCountEquation g n hn).FunctionField F']
    [IsScalarTower ℚ (weierstrassCountEquation g n hn).FunctionField F']
    [Algebra.IsIntegral (weierstrassCountEquation g n hn).FunctionField F']
    (h : constantCompositum (weierstrassCountEquation g n hn).FunctionField k' F' = ⊤) :
    numRationalGeometricWeierstrassPoints ℚ (weierstrassCountEquation g n hn).FunctionField k' F' =
      n := by
  have hE : (weierstrassCountEquation g n hn).discriminant ≠ 0 :=
    discriminant_weierstrassCountEquation_ne_zero hn hn'
  have hF : IsFunctionField ℚ (weierstrassCountEquation g n hn).FunctionField := by
    convert (weierstrassCountEquation g n hn).isFunctionField
    exact Subsingleton.elim _ _
  have hex : IsIntegrallyClosedIn ℚ (weierstrassCountEquation g n hn).FunctionField := by
    convert HyperellipticEquation.isIntegrallyClosedIn hE
    exact Subsingleton.elim _ _
  have hg' : 2 ≤ genus ℚ (weierstrassCountEquation g n hn).FunctionField := by
    convert hg
    convert HyperellipticEquation.genus_functionField hE
    exact Subsingleton.elim _ _
  rw [numRationalGeometricWeierstrassPoints_eq hF hex hg' h]
  exact numRationalWeierstrassPoints_weierstrassCountEquation hn hg hn'
