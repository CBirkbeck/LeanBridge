import LeanBridge.ForMathlib.AlgebraicGeometry.GenusTwo.Equation
import TauCeti.AlgebraicGeometry.HyperellipticCurve.Model

/-!
# The discriminant over every ring, and the simplified equation

The discriminant `HyperellipticEquation.discriminant` of a Weierstrass equation `y² + h(x)y = f(x)`
of genus `g` is `2^(4g)` times the discriminant of `f + h²/4` as a binary form of degree `2g + 2`,
so it is defined only when `2` is invertible. Tau Ceti's discriminant
`TauCeti.HyperellipticCurve.Model.Δ` of the same equation is an integer polynomial in the
coefficients of `h` and `f`, defined over every commutative ring, with `2^(4(g + 1)) Δ` the
discriminant of `4f + h²` as a binary form of degree `2g + 2` (Tau Ceti's
`TauCeti.HyperellipticCurve.two_pow_mul_universalΔ`). The two agree whenever `2` is invertible, as
`4f + h² = 4 (f + h²/4)` multiplies the discriminant of a binary form of degree `2g + 2` by
`4^(4g + 2)`. So the discriminant of an integral equation is an integer.

The simplified equation `y² = 4f(x) + h(x)²` (LMFDB `g2c.simple_equation`), satisfied by
`w = 2y + h(x)`, has discriminant `2^(8g + 4)` times that of `y² + h(x)y = f(x)`, over every
commutative ring. In characteristic two it is `y² = h(x)²`, that is `(y + h(x))² = 0`, and its
points `(x, h(x))` are singular points: solutions at which both partial derivatives `2y + h(x)` and
`h'(x)y - f'(x)` of `y² + h(x)y - f(x)` vanish.

## Main definitions

* `HyperellipticEquation.toModel`: the equation as a model in the sense of Tau Ceti's
  `TauCeti.HyperellipticCurve.Model`.
* `HyperellipticEquation.simplified` (LMFDB `g2c.simple_equation`): the simplified equation
  `y² = 4f(x) + h(x)²`.
* `HyperellipticEquation.IsSingularPoint`: the singular points of a Weierstrass equation.
* `HyperellipticEquation.reflect`: the equation of the chart at infinity of the weighted projective
  model.

## Main results

* `Polynomial.binaryDiscr_eq_formDiscr`: the discriminant of a binary form of degree `n` is Tau
  Ceti's `Polynomial.formDiscr`.
* `HyperellipticEquation.Δ_toModel` (LMFDB `g2c.minimal_equation`): when `2` is invertible, the
  discriminant is Tau Ceti's discriminant `Δ`.
* `HyperellipticEquation.Δ_toModel_simplified` and `HyperellipticEquation.discriminant_simplified`
  (LMFDB `g2c.minimal_equation`): the simplified equation has `2^(8g + 4)` times the discriminant.
* `HyperellipticEquation.isSingularPoint_simplified` (LMFDB `g2c.minimal_equation`): in
  characteristic two, the simplified equation is singular at every point `(x, h(x))`.

## References

* P. Lockhart, *On the discriminant of a hyperelliptic curve*, Trans. Amer. Math. Soc. 342 (1994).
* Q. Liu, *Conducteur et discriminant minimal de courbes de genre 2*, Compositio Math. 94 (1994),
  51–79, §1.2.
-/

open Polynomial TauCeti HyperellipticCurve

variable {g n : ℕ} {R S : Type*} [CommRing R] [CommRing S] {p : R[X]}
  (E : HyperellipticEquation g R) (φ : R →+* S) (x y : R)

namespace Polynomial

/-- **The discriminant of a binary form is Tau Ceti's**: for `n ≥ 2` and `deg p ≤ n`, the
discriminant of `p` as a binary form of degree `n` is Tau Ceti's `Polynomial.formDiscr`. -/
lemma binaryDiscr_eq_formDiscr (hn : 2 ≤ n) (hp : p.natDegree ≤ n) :
    p.binaryDiscr n = p.formDiscr n := by
  rcases (by omega : p.natDegree = n ∨ p.natDegree + 1 = n ∨ p.natDegree + 1 < n) with h | h | h
  · rw [binaryDiscr_of_natDegree_eq h, formDiscr_of_natDegree_eq h]
  · rw [binaryDiscr_of_natDegree_add_one_eq h, formDiscr_of_natDegree_eq_pred hn (by omega)]
  · rw [binaryDiscr_of_natDegree_add_one_lt h, formDiscr_eq_zero_of_natDegree_le hn (by omega)]

end Polynomial

namespace HyperellipticEquation

/-- The Weierstrass equation `y² + h(x)y = f(x)` as a model of Tau Ceti's
`TauCeti.HyperellipticCurve.Model`, whose discriminant `TauCeti.HyperellipticCurve.Model.Δ` is
defined over every commutative ring. -/
@[simps]
def toModel : Model R g where
  f := E.f
  h := E.h
  natDegree_f_le := E.natDegree_f_le
  natDegree_h_le := E.natDegree_h_le

lemma toModel_map : (E.map φ).toModel = E.toModel.map φ :=
  rfl

/-- The Weierstrass form `4f + h²` of the model is the polynomial of the simplified equation. -/
lemma weierstrassForm_toModel : E.toModel.weierstrassForm = E.simplifiedPolynomial :=
  rfl

variable [Invertible (2 : R)] in
/-- **The discriminant is Tau Ceti's** (LMFDB `g2c.minimal_equation`): when `2` is invertible,
`2^(4g)` times the discriminant of `f + h²/4` as a binary form of degree `2g + 2` is Tau Ceti's
discriminant `Δ`, with `2^(4(g + 1)) Δ` the discriminant of `4f + h²`, since
`4f + h² = 4 (f + h²/4)` multiplies the discriminant of a binary form of degree `2g + 2` by
`4^(4g + 2)`. -/
lemma Δ_toModel : E.toModel.Δ = E.discriminant := by
  refine ((isUnit_of_invertible (2 : R)).pow (4 * (g + 1))).mul_left_cancel ?_
  rw [Model.two_pow_mul_Δ, weierstrassForm_toModel, ← four_mul_rhs, ← C_ofNat, formDiscr_C_mul,
    discriminant, binaryDiscr_eq_formDiscr (by omega) E.natDegree_rhs_le,
    show 2 * (2 * g + 2) - 2 = 4 * g + 2 by omega, show (4 : R) = 2 ^ 2 by norm_num, ← pow_mul]
  ring1

/-- The **simplified equation** `y² = 4f(x) + h(x)²` of a Weierstrass equation `y² + h(x)y = f(x)`
(LMFDB `g2c.simple_equation`), satisfied by `w = 2y + h(x)`. -/
@[simps]
noncomputable def simplified : HyperellipticEquation g R where
  h := 0
  f := E.simplifiedPolynomial
  natDegree_h_le := natDegree_zero.trans_le (Nat.zero_le _)
  natDegree_f_le := E.toModel.natDegree_weierstrassForm_le

lemma simplified_map : (E.map φ).simplified = E.simplified.map φ := by
  ext : 1 <;> simp [simplifiedPolynomial_map]

/-- **The discriminant of the simplified equation** `y² = 4f(x) + h(x)²` is `2^(8g + 4)` times that
of `y² + h(x)y = f(x)` (LMFDB `g2c.minimal_equation`), over every commutative ring: Tau Ceti's
discriminant of `y² = F(x)` is `2^(4g)` times the discriminant of `F`, and the discriminant of
`4f + h²` is `2^(4(g + 1)) Δ`. So it is divisible by `2^(8g + 4)`. -/
lemma Δ_toModel_simplified : E.simplified.toModel.Δ = 2 ^ (8 * g + 4) * E.toModel.Δ := by
  rw [Model.Δ_of_h_eq_zero rfl, toModel_f, simplified_f, ← weierstrassForm_toModel,
    ← Model.two_pow_mul_Δ]
  ring1

variable [Invertible (2 : R)] in
/-- **The discriminant of the simplified equation** `y² = 4f(x) + h(x)²` is `2^(8g + 4)` times that
of `y² + h(x)y = f(x)` (LMFDB `g2c.minimal_equation`), when `2` is invertible. -/
lemma discriminant_simplified : E.simplified.discriminant = 2 ^ (8 * g + 4) * E.discriminant := by
  rw [← Δ_toModel, ← Δ_toModel, Δ_toModel_simplified]

/-- A **singular point** `(x, y)` of a Weierstrass equation `y² + h(x)y = f(x)` over a commutative
ring: a solution at which both partial derivatives `2y + h(x)` and `h'(x)y - f'(x)` of
`y² + h(x)y - f(x)` vanish. -/
structure IsSingularPoint : Prop where
  /-- `(x, y)` satisfies the equation `y² + h(x)y = f(x)`. -/
  equation : y ^ 2 + E.h.eval x * y = E.f.eval x
  /-- The partial derivative `2y + h(x)` in `y` vanishes. -/
  partial_y : 2 * y + E.h.eval x = 0
  /-- The partial derivative `h'(x)y - f'(x)` in `x` vanishes. -/
  partial_x : (derivative E.h).eval x * y = (derivative E.f).eval x

/-- The **equation at infinity** `y² + h̃(x)y = f̃(x)` of `y² + h(x)y = f(x)`, with
`h̃(x) = x^(g + 1) h(1/x)` and `f̃(x) = x^(2g + 2) f(1/x)` the polynomials with reversed
coefficients: the chart `x ≠ 0` of the weighted projective model `y² + h(x, z)y = f(x, z)`, in the
coordinates `z / x` and `y / x^(g + 1)`. Its points with first coordinate `0` are the points at
infinity of the model. -/
noncomputable def reflect : HyperellipticEquation g R where
  h := E.h.reflect (g + 1)
  f := E.f.reflect (2 * g + 2)
  natDegree_h_le := natDegree_reflect_le.trans (max_le le_rfl E.natDegree_h_le)
  natDegree_f_le := natDegree_reflect_le.trans (max_le le_rfl E.natDegree_f_le)

variable [CharP R 2] in
/-- **In characteristic two the simplified equation is singular everywhere** (LMFDB
`g2c.minimal_equation`): `y² = 4f(x) + h(x)²` is `y² = h(x)²`, that is `(y + h(x))² = 0`, whose
points `(x, h(x))` are singular, the partial derivatives `2y` and `-(4f'(x) + 2h(x)h'(x))`
vanishing. -/
lemma isSingularPoint_simplified : E.simplified.IsSingularPoint x (E.h.eval x) := by
  have h2 : (2 : R) = 0 := CharTwo.two_eq_zero
  refine ⟨?_, ?_, ?_⟩
  · simp only [simplified_h, simplified_f, simplifiedPolynomial, eval_zero, eval_add, eval_mul,
      eval_ofNat, eval_pow]
    linear_combination (-2 * E.f.eval x) * h2
  · rw [simplified_h, eval_zero, add_zero, h2, zero_mul]
  · simp only [simplified_h, simplified_f, simplifiedPolynomial, derivative_zero, eval_zero,
      derivative_add, derivative_mul, derivative_ofNat, derivative_sq, eval_add, eval_mul,
      eval_ofNat, eval_C]
    linear_combination (-2 * (derivative E.f).eval x - E.h.eval x * (derivative E.h).eval x) * h2

end HyperellipticEquation
