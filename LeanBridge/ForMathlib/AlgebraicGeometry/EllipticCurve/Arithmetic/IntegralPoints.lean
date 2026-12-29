import LeanBridge.ForMathlib.NumberTheory.UnitEquation.Hyperelliptic
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Integral
import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Discriminant
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.DivisionPolynomialSeparable

/-!
# Siegel's theorem on integral points

An elliptic curve `E` over a number field `K`, given by any Weierstrass equation, has only finitely
many points whose `x`-coordinate is an `S`-integer, for every finite set `S` of primes of `𝓞 K`; in
particular only finitely many points with both coordinates `S`-integers. This is Siegel's theorem.
Over `ℚ`, it says that every Weierstrass model of an elliptic curve has only finitely many integral
points (LMFDB `ec.q.integral_points`).

Completing the square turns the Weierstrass equation into
`(2y + a₁x + a₃)² = 4x³ + b₂x² + 2b₄x + b₆`, whose right-hand side is separable of degree `3`, so
the theorem follows from Siegel's theorem on the equation `y² = f(x)`
(`Polynomial.Separable.finite_setOfPred_sq_eq_eval`).

## Main results

* `WeierstrassCurve.Affine.finite_setOfPred_mem_integer_and_equation`: the Weierstrass equation has
  only finitely many solutions `(x, y)` with `x` an `S`-integer.
* `WeierstrassCurve.Affine.finite_setOfPred_xCoord_mem_integer`: **Siegel's theorem**, only finitely
  many points of `E(K)` have an `S`-integral `x`-coordinate.
* `WeierstrassCurve.finite_setOfPred_hasIntegralCoordinates`: **Siegel's theorem** over `ℚ`, every
  Weierstrass model of an elliptic curve over `ℚ` has only finitely many integral points.
* `WeierstrassCurve.finite_integralPoints`: so does every integral Weierstrass model.
* `WeierstrassCurve.finite_setOfPred_equation`: a Weierstrass equation over `ℤ` with nonzero
  discriminant has only finitely many integer solutions.

## References

* [J. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], IX.3 and IX.4.
-/

open IsDedekindDomain NumberField

namespace WeierstrassCurve.Affine

variable {K : Type*} [Field K] [NumberField K] (W : Affine K) [W.IsElliptic]
  {S : Set (HeightOneSpectrum (𝓞 K))}

/-- The Weierstrass equation of an elliptic curve over a number field `K` has only finitely many
solutions `(x, y)` with `x` an `S`-integer, for every finite set `S` of primes of `𝓞 K`. -/
lemma finite_setOfPred_mem_integer_and_equation (hS : S.Finite) :
    {p : K × K | p.1 ∈ S.integer K ∧ W.Equation p.1 p.2}.Finite := by
  have hfin : {p : K × K | p.1 ∈ S.integer K ∧ p.2 ^ 2 = W.Ψ₂Sq.eval p.1}.Finite :=
    (W.separable_Ψ₂Sq <| by simp).finite_setOfPred_sq_eq_eval (W.natDegree_Ψ₂Sq <| by simp).ge hS
  refine .of_injOn (f := fun p ↦ (p.1, W.ψ₂.evalEval p.1 p.2)) ?_ ?_ hfin
  · exact fun p hp ↦ ⟨hp.1, W.evalEval_ψ₂_sq hp.2⟩
  · rintro ⟨x, y⟩ - ⟨_, y'⟩ - h
    rcases Prod.mk_inj.mp h with ⟨rfl, h⟩
    simpa [ψ₂, evalEval_polynomialY] using h

/-- **Siegel's theorem** (LMFDB `ec.q.integral_points`): an elliptic curve over a number field `K`,
given by any Weierstrass equation, has only finitely many points whose `x`-coordinate is an
`S`-integer, for every finite set `S` of primes of `𝓞 K`. The point at infinity, whose
`x`-coordinate is `0` by convention, is one of them. -/
lemma finite_setOfPred_xCoord_mem_integer (hS : S.Finite) :
    {P : W.Point | P.xCoord ∈ S.integer K}.Finite := by
  classical
  refine (((W.finite_setOfPred_mem_integer_and_equation hS).image fun p : K × K ↦
    if h : W.Nonsingular p.1 p.2 then Point.some p.1 p.2 h else 0).insert 0).subset ?_
  rintro (_ | ⟨x, y, h⟩) hP
  · exact .inl rfl
  · exact .inr ⟨(x, y), ⟨hP, h.1⟩, dite_eq_left h⟩

end WeierstrassCurve.Affine

namespace WeierstrassCurve

/-- **Siegel's theorem** (LMFDB `ec.q.integral_points`): every Weierstrass model of an elliptic
curve over `ℚ`, integral or not, has only finitely many points with integral coordinates. -/
lemma finite_setOfPred_hasIntegralCoordinates (W : WeierstrassCurve ℚ) [W.IsElliptic] :
    {P : W.toAffine.Point | P.HasIntegralCoordinates}.Finite := by
  refine (W.toAffine.finite_setOfPred_xCoord_mem_integer Set.finite_empty).subset ?_
  rintro _ ⟨x, y, _, rfl⟩
  simp

/-- **Siegel's theorem** (LMFDB `ec.q.integral_points`): every Weierstrass model over `ℤ` of an
elliptic curve over `ℚ` has only finitely many integral points. -/
lemma finite_integralPoints (W : WeierstrassCurve ℤ) [(W.baseChange ℚ).IsElliptic] :
    W.integralPoints.Finite := by
  simpa using (W.baseChange ℚ).finite_setOfPred_hasIntegralCoordinates

/-- **Siegel's theorem** (LMFDB `ec.q.integral_points`): a Weierstrass equation over `ℤ` with
nonzero discriminant has only finitely many integer solutions `(x, y)`. -/
lemma finite_setOfPred_equation (W : WeierstrassCurve ℤ) (hW : W.Δ ≠ 0) :
    {p : ℤ × ℤ | W.toAffine.Equation p.1 p.2}.Finite := by
  have : (W.baseChange ℚ).IsElliptic := ⟨by simpa [baseChange] using hW⟩
  refine (((W.baseChange ℚ).toAffine.finite_setOfPred_mem_integer_and_equation
    Set.finite_empty).preimage (Int.cast_injective.prodMap Int.cast_injective).injOn).subset ?_
  exact fun p hp ↦ ⟨intCast_mem _ p.1, W.equation_baseChange_iff_intCast.mpr hp⟩

end WeierstrassCurve
