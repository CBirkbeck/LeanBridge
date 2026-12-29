import LeanBridge.ForMathlib.AlgebraicGeometry.EllipticCurve.CongruentNumber.Curve

/-!
# The triangle of area `5`

The LMFDB gives `5` as a congruent number with the right triangle `(X, Y, Z) = (3/2, 20/3, 41/6)`
(LMFDB `ec.congruent_number`): `X² + Y² = Z²` and `X Y / 2 = 5`. Its point
`(Z²/4, Z(X²-Y²)/8) = (1681/144, -62279/1728)` on the congruent number curve `E_5 : y² = x³ - 25 x`
is twice the point `(-4, 6)`, from which `LeanBridge.LMFDB.EllipticCurves.CongruentNumberRankOne`
proves that `5` is a congruent number.

## Main results

* `WeierstrassCurve.two_nsmul_congruentNumberCurve_five`: `2 (-4, 6)` on `E_5` is the point of the
  triangle `(3/2, 20/3, 41/6)`.
-/

open WeierstrassCurve Affine

namespace WeierstrassCurve

/-- **The knowl's triangle of area `5`** (LMFDB `ec.congruent_number`):
`2 (-4, 6) = (1681/144, -62279/1728)` on `E_5 : y² = x³ - 25 x`, the point of the triangle
`(3/2, 20/3, 41/6)`. -/
lemma two_nsmul_congruentNumberCurve_five : 2 • Point.some (-4) 6
    (nonsingular_congruentNumberCurve_of_equation (n := 5) (by norm_num)
    ((equation_congruentNumberCurve_iff _ _).mpr (by norm_num))) = congruentNumberPoint (n := 5)
    (X := 3 / 2) (Y := 20 / 3) (Z := 41 / 6) (by norm_num) (by norm_num) (by norm_num) := by
  rw [two_nsmul, Point.add_self_of_Y_ne (by norm_num), congruentNumberPoint]
  congr 1 <;> norm_num [addY]

end WeierstrassCurve
