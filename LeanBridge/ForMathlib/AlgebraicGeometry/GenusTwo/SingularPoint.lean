import LeanBridge.ForMathlib.AlgebraicGeometry.GenusTwo.BadReduction
import TauCeti.Algebra.Polynomial.Derivative

/-!
# Lockhart's criterion: a Weierstrass equation is singular exactly when its discriminant vanishes

Let `y² + h(x)y = f(x)` be a Weierstrass equation of genus `g` over an algebraically closed field of
any characteristic, `2` included. Its discriminant `Δ`, Tau Ceti's
`TauCeti.HyperellipticCurve.Model.Δ`, vanishes exactly when the equation has a singular point, on
the affine chart or at infinity. So an equation over any field has nonzero discriminant exactly when
it has no singular point over an algebraic closure, and an equation with integer coefficients has
bad reduction at a prime `p` exactly when `p ∣ Δ` (LMFDB `g2c.minimal_equation`).

The proof is the same in every characteristic. Put `P = 4f + h²` and `G = f'² + f'hh' - fh'²`. On
the curve, `P` is the square of the partial derivative `2y + h`, and `G` is the norm to polynomials
in `x` of the partial derivative `h'y - f'`. So `x` is the first coordinate of a singular point
exactly when `P(x) = G(x) = 0`: take for `y` the square root of `-f(x)` with `2y + h(x) = 0`.
Subtracting a multiple of `P` from `G` gives a polynomial `S` of degree at most `4g`, which sees the
points at infinity as well: if the coefficient of `x^(2g + 2)` in `P` vanishes, then the coefficient
of `x^(4g)` in `S` is the value at `0` of the polynomial `S` of the equation at infinity.

The resultant of `P` and `S`, as binary forms of degrees `2g + 2` and `4g`, is `Δ²` over every
commutative ring. For the universal equation, over a polynomial ring over `ℤ`, this comes from
`P'² ≡ 16S` modulo `P`: the resultant of `P` and `P'` is the discriminant of `P` up to sign and the
leading coefficient of `P`, which cancels together with the powers of `2`. Every other equation is a
specialisation of the universal one. Finally, over an algebraically closed field the resultant of
two binary forms vanishes exactly when they have a common zero on the projective line.

## Main definitions

* `HyperellipticEquation.singularForm`: the polynomial `S`.

## Main results

* `Polynomial.resultant_eq_zero_iff_of_isAlgClosed`: over an algebraically closed field, the
  resultant of two binary forms vanishes exactly when they have a common zero.
* `HyperellipticEquation.resultant_singularForm`: the resultant of `4f + h²` and `S` is `Δ²`, over
  every commutative ring.
* `HyperellipticEquation.IsSingularPoint.sq_Δ_toModel_eq_zero`: a singular point on the affine chart
  forces `Δ² = 0`, over every commutative ring.
* `HyperellipticEquation.exists_isSingularPoint_iff`: over an algebraically closed field, the first
  coordinates of the singular points on the affine chart are the common roots of `4f + h²` and `S`.
* `HyperellipticEquation.Δ_toModel_eq_zero_iff` (LMFDB `g2c.minimal_equation`): Lockhart's criterion
  over an algebraically closed field.
* `HyperellipticEquation.map_Δ_toModel_eq_zero_iff` (LMFDB `g2c.minimal_equation`): Lockhart's
  criterion for the image of an equation under a ring homomorphism to an algebraically closed field.
* `HyperellipticEquation.Δ_toModel_ne_zero_iff` (LMFDB `g2c.minimal_equation`): over any field, the
  discriminant is nonzero exactly when there is no singular point over an algebraic closure.
* `HyperellipticEquation.hasBadReductionAt_iff` (LMFDB `g2c.minimal_equation`): an integral equation
  has bad reduction at `p` exactly when `p ∣ Δ`.

## References

* P. Lockhart, *On the discriminant of a hyperelliptic curve*, Trans. Amer. Math. Soc. 342 (1994).
* Q. Liu, *Conducteur et discriminant minimal de courbes de genre 2*, Compositio Math. 94 (1994),
  51–79, §1.2.
-/

open Polynomial TauCeti HyperellipticCurve

variable {g m n : ℕ} {R L : Type*} [CommRing R] [Field L] [IsAlgClosed L] {q : R[X]} {x y : R}
  (E : HyperellipticEquation g R) (F : HyperellipticEquation g L)

namespace Polynomial

/-- **The resultant of two binary forms over an algebraically closed field vanishes exactly when
they have a common zero on the projective line**: for `deg P ≤ m` and `deg Q ≤ n`, with `m` and `n`
not both zero, the resultant of `P` and `Q` as binary forms of degrees `m` and `n` vanishes exactly
when `P` and `Q` have a common root, or when `P` has no term of degree `m` and `Q` has no term of
degree `n`, which is a common zero at infinity. -/
lemma resultant_eq_zero_iff_of_isAlgClosed {P Q : L[X]} (hP : P.natDegree ≤ m)
    (hQ : Q.natDegree ≤ n) (hmn : m ≠ 0 ∨ n ≠ 0) :
    P.resultant Q m n = 0 ↔ (∃ x, P.eval x = 0 ∧ Q.eval x = 0) ∨ P.coeff m = 0 ∧ Q.coeff n = 0 := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · by_contra! hPQ
    have h' : P.resultant Q ≠ 0 :=
      P.resultant_ne_zero Q <| (P.isCoprime_iff_aeval_ne_zero_of_isAlgClosed L L Q).mpr fun x ↦ by
        simpa [← not_and_or] using hPQ.1 x
    by_cases hPm : P.coeff m = 0
    · rcases Nat.exists_eq_add_of_le hP with ⟨k, rfl⟩
      rw [← natDegree_eq_of_le_of_coeff_ne_zero hQ (hPQ.2 hPm),
        resultant_add_left_deg _ _ _ _ _ le_rfl] at h
      simp_all
    · rcases Nat.exists_eq_add_of_le hQ with ⟨k, rfl⟩
      rw [← natDegree_eq_of_le_of_coeff_ne_zero hP hPm, resultant_add_right_deg _ _ _ _ _ le_rfl]
        at h
      simp_all
  · rintro (⟨x, hPx, hQx⟩ | ⟨hPm, hQn⟩)
    · rcases P.exists_mul_add_mul_eq_C_resultant Q hP hQ hmn with ⟨a, b, -, -, h⟩
      simpa [hPx, hQx] using (congrArg (eval x) h).symm
    · rcases m with _ | m
      · simp_all
      rcases n with _ | n
      · simp_all
      exact resultant_eq_zero_of_lt_lt _ _ _ _ (Nat.lt_succ_of_le <| natDegree_le_pred hP hPm) <|
        Nat.lt_succ_of_le <| natDegree_le_pred hQ hQn

variable (n q) in
/-- The polynomial `(n + 1)q - xq'`, by Euler's identity the derivative in `z`, at `z = 1`, of the
binary form `z^(n + 1) q(x / z)` of degree `n + 1`. -/
private noncomputable def derivativeZ : R[X] :=
  (n + 1 : R[X]) * q - X * derivative q

private lemma coeff_derivativeZ (i : ℕ) : (q.derivativeZ n).coeff i = (n + 1 - i) * q.coeff i := by
  simp [derivativeZ, coeff_X_mul_derivative, sub_mul, add_mul]

private lemma natDegree_derivativeZ_le (hq : q.natDegree ≤ n + 1) :
    (q.derivativeZ n).natDegree ≤ n := by
  refine natDegree_le_iff_coeff_eq_zero.mpr fun i hi ↦ ?_
  rcases eq_or_ne i (n + 1) with rfl | hi' <;>
    grind [coeff_derivativeZ, coeff_eq_zero_of_natDegree_lt]

variable [IsDomain R] [CharZero R] in
private lemma resultant_sq_derivative (hq : q.natDegree ≠ 0) :
    q.resultant (derivative q ^ 2) = (q.leadingCoeff * q.discr) ^ 2 := by
  rw [resultant_pow_right _ _ _ _ le_rfl <| pow_ne_zero 2 <| leadingCoeff_ne_zero.mpr <|
    derivative_eq_zero.not.mpr hq, natDegree_derivative,
    resultant_deriv <| natDegree_pos_iff_degree_pos.mp hq.pos, mul_assoc, mul_pow, ← pow_mul,
    (even_two.mul_left _).neg_one_pow, one_mul]

end Polynomial

namespace HyperellipticEquation

lemma natDegree_simplifiedPolynomial_le : E.simplifiedPolynomial.natDegree ≤ 2 * g + 2 :=
  E.toModel.natDegree_weierstrassForm_le

/-- The polynomial `S = G - P · ((g + 1)² a x^(2g) + g(g + 1) b x^(2g - 1))` of a Weierstrass
equation `y² + h(x)y = f(x)` of genus `g`, for `P = 4f + h²` and `G = f'² + f'hh' - fh'²`, with `a`
and `b` the coefficients of `x^(2g + 2)` and `x^(2g + 1)` in `f`. On the curve, `G` is the norm to
polynomials in `x` of the partial derivative `h'(x)y - f'(x)`, and subtracting the multiple of `P`
lowers its degree to at most `4g`. Over an algebraically closed field the common zeros of `P` and
`S`, as binary forms of degrees `2g + 2` and `4g`, are the first coordinates of the singular points,
those at infinity included. -/
noncomputable def singularForm : R[X] :=
  derivative E.f ^ 2 + derivative E.f * E.h * derivative E.h - E.f * derivative E.h ^ 2 -
    E.simplifiedPolynomial * (C ((g + 1) ^ 2 * E.f.coeff (2 * g + 2)) * X ^ (2 * g) +
      C (g * (g + 1) * E.f.coeff (2 * g + 1)) * X ^ (2 * g - 1))

lemma singularForm_map {S : Type*} [CommRing S] (φ : R →+* S) :
    (E.map φ).singularForm = E.singularForm.map φ := by
  simp [singularForm, simplifiedPolynomial_map]

/-- The cofactor of `P = 4f + h²` in the expression of `x² S` through derivatives in `z`. -/
private noncomputable def singularCofactor : R[X] :=
  C ((g + 1) ^ 2 * E.f.coeff (2 * g + 2)) * X ^ (2 * g + 2) +
    C (g * (g + 1) * E.f.coeff (2 * g + 1)) * X ^ (2 * g + 1) + C (g + 1 : R) * E.f.derivativeZ g

private lemma natDegree_singularCofactor_le : E.singularCofactor.natDegree ≤ 2 * g := by
  refine natDegree_le_iff_coeff_eq_zero.mpr fun i hi ↦ ?_
  rcases (by omega : i = 2 * g + 1 ∨ i = 2 * g + 2 ∨ 2 * g + 2 < i) with rfl | rfl | hi <;>
    grind [singularCofactor, coeff_add, coeff_derivativeZ, coeff_eq_zero_of_natDegree_lt,
      natDegree_f_le]

private lemma X_sq_mul_singularForm : X ^ 2 * E.singularForm = E.f.derivativeZ (2 * g + 1) ^ 2 +
    E.f.derivativeZ (2 * g + 1) * E.h * E.h.derivativeZ g - E.f * E.h.derivativeZ g ^ 2 -
      E.simplifiedPolynomial * E.singularCofactor := by
  have h : (g : R[X]) * X ^ (2 * g + 1) = (g : R[X]) * X ^ (2 * g - 1) * X ^ 2 := by
    rcases g with _ | g <;> simp [mul_assoc, ← pow_add, mul_add]
  simp [singularForm, singularCofactor, simplifiedPolynomial, derivativeZ]
  linear_combination (4 * E.f + E.h ^ 2) * C (E.f.coeff (2 * g + 1)) * (g + 1) * h

lemma natDegree_singularForm_le : E.singularForm.natDegree ≤ 4 * g := by
  refine natDegree_le_iff_coeff_eq_zero.mpr fun i hi ↦ ?_
  rw [← coeff_X_pow_mul _ 2, X_sq_mul_singularForm, coeff_eq_zero_of_natDegree_lt]
  grind [natDegree_sub_le, natDegree_add_le, natDegree_mul_le, natDegree_pow_le,
    natDegree_derivativeZ_le, natDegree_f_le, natDegree_h_le, natDegree_simplifiedPolynomial_le,
    natDegree_singularCofactor_le]

lemma eval_zero_simplifiedPolynomial_reflect :
    E.reflect.simplifiedPolynomial.eval 0 = E.simplifiedPolynomial.coeff (2 * g + 2) := by
  rw [← E.weierstrassForm_toModel, Model.coeff_weierstrassForm_two_mul_add_two]
  simp [reflect, simplifiedPolynomial, ← coeff_zero_eq_eval_zero]

lemma coeff_singularForm (hE : E.simplifiedPolynomial.coeff (2 * g + 2) = 0) :
    E.singularForm.coeff (4 * g) = E.reflect.singularForm.eval 0 := by
  have hf : (E.f.derivativeZ (2 * g + 1)).natDegree ≤ 2 * g + 1 :=
    natDegree_derivativeZ_le E.natDegree_f_le
  have hh : (E.h.derivativeZ g).natDegree ≤ g := natDegree_derivativeZ_le E.natDegree_h_le
  rw [← coeff_X_pow_mul _ 2, X_sq_mul_singularForm, coeff_sub, coeff_sub, coeff_add,
    (by omega : 4 * g + 2 = 2 * (2 * g + 1)), coeff_pow_of_natDegree_le hf,
    (by omega : 2 * (2 * g + 1) = 2 * g + 1 + (g + 1) + g),
    coeff_mul_add_eq_of_natDegree_le (natDegree_mul_le_of_le hf E.natDegree_h_le) hh,
    coeff_mul_add_eq_of_natDegree_le hf E.natDegree_h_le,
    (by omega : 2 * g + 1 + (g + 1) + g = 2 * g + 2 + 2 * g),
    coeff_mul_add_eq_of_natDegree_le E.natDegree_f_le (natDegree_pow_le_of_le 2 hh),
    coeff_mul_add_eq_of_natDegree_le E.natDegree_simplifiedPolynomial_le
      E.natDegree_singularCofactor_le, coeff_pow_of_natDegree_le hh, hE, singularForm, eval_sub,
    eval_mul, eval_zero_simplifiedPolynomial_reflect, hE]
  simp [coeff_derivativeZ, reflect, ← coeff_zero_eq_eval_zero, coeff_derivative]

private lemma sq_derivative_simplifiedPolynomial : derivative E.simplifiedPolynomial ^ 2 =
    C (2 ^ 4) * E.singularForm + E.simplifiedPolynomial * (4 * derivative E.h ^ 2 +
      16 * (C ((g + 1) ^ 2 * E.f.coeff (2 * g + 2)) * X ^ (2 * g) +
        C (g * (g + 1) * E.f.coeff (2 * g + 1)) * X ^ (2 * g - 1))) := by
  rw [singularForm, simplifiedPolynomial]
  simp [derivative_sq, C_ofNat]
  ring1

variable [IsDomain R] [CharZero R] in
private lemma resultant_singularForm_of_charZero
    (hE : E.simplifiedPolynomial.coeff (2 * g + 2) ≠ 0) :
    E.simplifiedPolynomial.resultant E.singularForm (2 * g + 2) (4 * g) = E.toModel.Δ ^ 2 := by
  have hP : E.simplifiedPolynomial.natDegree = 2 * g + 2 :=
    natDegree_eq_of_le_of_coeff_ne_zero E.natDegree_simplifiedPolynomial_le hE
  have hΔ : E.simplifiedPolynomial.discr = 2 ^ (4 * (g + 1)) * E.toModel.Δ :=
    (formDiscr_of_natDegree_eq hP).symm.trans E.toModel.two_pow_mul_Δ.symm
  have h : E.simplifiedPolynomial.resultant (derivative E.simplifiedPolynomial ^ 2) =
      (E.simplifiedPolynomial.leadingCoeff * E.simplifiedPolynomial.discr) ^ 2 :=
    resultant_sq_derivative (by omega)
  rw [natDegree_pow, natDegree_derivative, sq_derivative_simplifiedPolynomial, hP,
    (by omega : 2 * (2 * g + 2 - 1) = 4 * g + 2), resultant_add_mul_right _ _ _ _ _ ?_ hP.le,
    resultant_C_mul_right, resultant_add_right_deg _ _ _ _ _ E.natDegree_singularForm_le, ← pow_mul,
    leadingCoeff, hP, hΔ] at h
  · refine mul_left_cancel₀ (mul_ne_zero (pow_ne_zero (4 * (2 * g + 2)) two_ne_zero) <|
      pow_ne_zero 2 hE) ?_
    linear_combination h
  · have hh : E.h.natDegree ≤ g + 1 := E.natDegree_h_le
    refine (Nat.add_le_add_right ?_ _).trans_eq (by omega : 2 * g + (2 * g + 2) = 4 * g + 2)
    compute_degree
    omega

/-- **The resultant of `4f + h²` and of the polynomial `S` is `Δ²`**: for a Weierstrass equation
`y² + h(x)y = f(x)` of genus `g` over any commutative ring, the resultant of `4f + h²` and of
`HyperellipticEquation.singularForm`, as binary forms of degrees `2g + 2` and `4g`, is the square of
the discriminant of the equation. -/
lemma resultant_singularForm :
    E.simplifiedPolynomial.resultant E.singularForm (2 * g + 2) (4 * g) = E.toModel.Δ ^ 2 := by
  let U : HyperellipticEquation g (MvPolynomial (Fin (2 * g + 3) ⊕ Fin (g + 2)) ℤ) :=
    ⟨(Model.universal g).h, (Model.universal g).f, (Model.universal g).natDegree_h_le,
      (Model.universal g).natDegree_f_le⟩
  have hE : U.map _ = E :=
    HyperellipticEquation.ext (congrArg Model.h E.toModel.map_universal)
      (congrArg Model.f E.toModel.map_universal)
  have hU : U.simplifiedPolynomial.coeff (2 * g + 2) ≠ 0 := fun h ↦ by
    rw [← weierstrassForm_toModel, Model.coeff_weierstrassForm_two_mul_add_two, toModel_f,
      toModel_h, ← Fin.val_last (2 * g + 2), Model.coeff_universal_f, ← Fin.val_last (g + 1),
      Model.coeff_universal_h] at h
    simpa using congrArg (MvPolynomial.eval fun _ ↦ 1) h
  rw [← hE, simplifiedPolynomial_map, singularForm_map, resultant_map_map, toModel_map,
    U.resultant_singularForm_of_charZero hU, Model.map_Δ, map_pow]

variable {E} in
lemma IsSingularPoint.eval_simplifiedPolynomial (h : E.IsSingularPoint x y) :
    E.simplifiedPolynomial.eval x = 0 := by
  simp [simplifiedPolynomial]
  linear_combination (2 * y + E.h.eval x) * h.partial_y - 4 * h.equation

variable {E} in
lemma IsSingularPoint.eval_singularForm (h : E.IsSingularPoint x y) :
    E.singularForm.eval x = 0 := by
  simp [singularForm, h.eval_simplifiedPolynomial, ← h.equation, ← h.partial_x]
  ring1

variable {E} in
/-- **A singular point on the affine chart forces `Δ² = 0`**, over every commutative ring. For the
tautological point over the quotient of `R[x,y]` by the equation and its two partial derivatives,
this says that `Δ²` lies in the ideal that they generate. -/
lemma IsSingularPoint.sq_Δ_toModel_eq_zero (h : E.IsSingularPoint x y) : E.toModel.Δ ^ 2 = 0 := by
  rcases exists_mul_add_mul_eq_C_resultant _ _ E.natDegree_simplifiedPolynomial_le
    E.natDegree_singularForm_le <| .inl <| by omega with ⟨a, b, -, -, hab⟩
  simpa [h.eval_simplifiedPolynomial, h.eval_singularForm, resultant_singularForm] using
    (congrArg (eval x) hab).symm

/-- Over an algebraically closed field, `a` is the first coordinate of a singular point on the
affine chart exactly when it is a common root of `4f + h²` and of the polynomial `S`
(`HyperellipticEquation.singularForm`). -/
lemma exists_isSingularPoint_iff (a : L) : (∃ y, F.IsSingularPoint a y) ↔
    F.simplifiedPolynomial.eval a = 0 ∧ F.singularForm.eval a = 0 := by
  refine ⟨fun ⟨_, h⟩ ↦ ⟨h.eval_simplifiedPolynomial, h.eval_singularForm⟩, fun ⟨hP, hS⟩ ↦ ?_⟩
  rcases IsAlgClosed.exists_pow_nat_eq (-F.f.eval a) two_pos with ⟨y, hy⟩
  wlog hy' : 2 * y + F.h.eval a = 0 generalizing y
  · refine this (-y) (by rw [neg_sq, hy]) <| (mul_eq_zero.mp ?_).resolve_left hy'
    simp [simplifiedPolynomial] at hP
    linear_combination hP - 4 * hy
  · refine ⟨y, by linear_combination y * hy' - hy, hy', sub_eq_zero.mp <| sq_eq_zero_iff.mp ?_⟩
    simp [singularForm, hP] at hS
    linear_combination hS + (derivative F.h).eval a ^ 2 * hy -
      (derivative F.h).eval a * (derivative F.f).eval a * hy'

/-- **Lockhart's criterion** (LMFDB `g2c.minimal_equation`): over an algebraically closed field of
any characteristic, the discriminant of a Weierstrass equation `y² + h(x)y = f(x)` of genus `g`
vanishes exactly when the equation has a singular point, either on the affine chart or at infinity,
that is, a singular point with first coordinate `0` of the equation
`HyperellipticEquation.reflect`. -/
lemma Δ_toModel_eq_zero_iff :
    F.toModel.Δ = 0 ↔ (∃ x y, F.IsSingularPoint x y) ∨ ∃ y, F.reflect.IsSingularPoint 0 y := by
  rw [← sq_eq_zero_iff, ← resultant_singularForm, resultant_eq_zero_iff_of_isAlgClosed
    F.natDegree_simplifiedPolynomial_le F.natDegree_singularForm_le <| .inl <| by omega]
  simp only [exists_isSingularPoint_iff, eval_zero_simplifiedPolynomial_reflect]
  exact or_congr_right <| and_congr_right fun h ↦ by rw [F.coeff_singularForm h]

/-- **Lockhart's criterion for a specialisation** (LMFDB `g2c.minimal_equation`): a homomorphism `φ`
from a commutative ring `R` to an algebraically closed field kills the discriminant of a Weierstrass
equation over `R` exactly when the image of the equation under `φ` has a singular point, either on
the affine chart or at infinity. -/
lemma map_Δ_toModel_eq_zero_iff (φ : R →+* L) : φ E.toModel.Δ = 0 ↔
    (∃ x y, (E.map φ).IsSingularPoint x y) ∨ ∃ y, (E.map φ).reflect.IsSingularPoint 0 y := by
  rw [← Δ_toModel_eq_zero_iff, toModel_map, Model.map_Δ]

variable (L) [Algebra R L] [FaithfulSMul R L] in
/-- **Lockhart's criterion over any field** (LMFDB `g2c.minimal_equation`): for an algebraically
closed extension `L` of a field `R`, such as an algebraic closure, the discriminant of a Weierstrass
equation over `R` is nonzero exactly when the equation has no singular point over `L`, neither on
the affine chart nor at infinity. The same holds for every subring `R` of `L`. -/
lemma Δ_toModel_ne_zero_iff : E.toModel.Δ ≠ 0 ↔
    (∀ x y : L, ¬(E.map (algebraMap R L)).IsSingularPoint x y) ∧
      ∀ y : L, ¬(E.map (algebraMap R L)).reflect.IsSingularPoint 0 y := by
  rw [← (FaithfulSMul.algebraMap_injective R L).ne_iff, map_zero, Ne, map_Δ_toModel_eq_zero_iff]
  simp

/-- **An integral Weierstrass equation has bad reduction at `p` exactly when `p ∣ Δ`**, for every
prime `p`, `2` included. This is the criterion for one equation, which need not be minimal, behind
"The prime divisors of `Δ` are the primes of bad reduction" (LMFDB `g2c.minimal_equation`), where
`Δ` is the discriminant of a minimal equation of the curve. -/
lemma hasBadReductionAt_iff (E₀ : HyperellipticEquation g ℤ) {p : ℕ} [Fact p.Prime] :
    E₀.HasBadReductionAt p ↔ (p : ℤ) ∣ E₀.toModel.Δ := by
  rw [HasBadReductionAt, ← map_Δ_toModel_eq_zero_iff, eq_intCast, CharP.intCast_eq_zero_iff _ p]

end HyperellipticEquation
