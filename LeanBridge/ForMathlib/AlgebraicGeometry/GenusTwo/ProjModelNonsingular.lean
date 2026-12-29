import LeanBridge.ForMathlib.AlgebraicGeometry.GenusTwo.ProjModelSmooth
import LeanBridge.ForMathlib.AlgebraicGeometry.GenusTwo.SimplifiedEquation
import TauCeti.Algebra.Polynomial.Derivative
import TauCeti.Algebra.Polynomial.Reverse
import TauCeti.RingTheory.Nullstellensatz

/-!
# Smoothness of the weighted projective model over every field

Let `y² + h(x)y = f(x)` be a Weierstrass equation of genus `g` over a field `K`, of any
characteristic, perfect or not, and let `L` be an algebraically closed field containing `K`. If the
equation has no singular point over `L`, neither on the affine curve nor at infinity, then its
weighted projective model `y² + h(x, z)y = f(x, z)` is smooth of relative dimension one over `K`
(LMFDB `g2c.g2curve`: "a smooth model of the curve in the weighted projective plane").

The charts `D₊(z)` and `D₊(x)` of the model are the affine curves of the equation and of the
equation at infinity `HyperellipticEquation.reflect`, with polynomials `x^(g + 1) h(1/x)` and
`x^(2g + 2) f(1/x)`. By the chain rule, a singular point `(1/a, b)` of the equation at infinity is
the singular point `(a, ba^(g + 1))` of the equation, so that neither affine curve has a singular
point over `L`. By Hilbert's Nullstellensatz, polynomials over `K` without a common zero over `L`
generate the unit ideal. Hence each affine equation generates the unit ideal together with its
partial derivatives, which is the Jacobian criterion for its chart.

An equation with nonzero discriminant has no singular point over `L`, so its model is smooth: this
is `HyperellipticEquation.smoothOfRelativeDimension_projModel` when `2` is invertible in `K`, and
`HyperellipticEquation.smoothOfRelativeDimension_projModel_of_Δ_toModel_ne_zero`, in
`LeanBridge.ForMathlib.AlgebraicGeometry.GenusTwo.SmoothModelDiscriminant`, over every field.

## Main results

* `HyperellipticEquation.IsSingularPoint.of_reflect`: a singular point of the equation at infinity
  with nonzero first coordinate gives a singular point of the equation.
* `HyperellipticEquation.span_insert_range_pderiv_eq_top_of_forall_not_isSingularPoint`: the
  Jacobian criterion for an affine equation without singular points over `L`.
* `HyperellipticEquation.smoothOfRelativeDimension_projModel_of_forall_not_isSingularPoint` (LMFDB
  `g2c.g2curve`): the weighted projective model of an equation without singular points over `L` is
  smooth of relative dimension one over `K`.

## References

* Stacks Project, Tags 00FV and 00T7.
-/

open AlgebraicGeometry CategoryTheory MvPolynomial

open Polynomial (derivative)

universe u

variable {g n : ℕ} {R L : Type*} [CommRing R] [Field L] {K : Type u} [Field K]
  {E : HyperellipticEquation g K} {a b : K}

namespace Polynomial

/-- Exchanging the two variables in the binary form of degree `n` of a polynomial reverses its
coefficients. -/
lemma binaryComp_zero_one_one_zero {p : R[X]} (hp : p.natDegree ≤ n) :
    p.binaryComp n 0 1 1 0 = p.reflect n := by
  refine induction_with_natDegree_le (fun p ↦ p.binaryComp n 0 1 1 0 = p.reflect n) n ?_
    (fun k r _ hk ↦ ?_) (fun p q _ _ hp hq ↦ ?_) p hp
  · rw [reflect_zero, binaryComp, homogenize_zero, map_zero]
  · rw [reflect_C_mul_X_pow, revAt_le hk, binaryComp, C_mul_X_pow_eq_monomial,
      homogenize_monomial hk]
    simp [MvPolynomial.aeval_monomial]
  · rw [binaryComp_add, reflect_add, hp, hq]

/-- The derivative of the reversed polynomial `q(x) = x^(n + 1) p(1/x)` at `1 / a`, times `a^n`, is
`(n + 1)p(a) - ap'(a)`. -/
lemma eval_inv_derivative_reflect_mul_pow {p : K[X]} (hp : p.natDegree ≤ n + 1) (ha : a ≠ 0) :
    (derivative (p.reflect (n + 1))).eval a⁻¹ * a ^ n = (n + 1) * p.eval a -
      a * (derivative p).eval a := by
  have h : ((derivative (p.reflect (n + 1))).eval a⁻¹ - p.eval a * ((n + 1) * (a ^ n)⁻¹)) * a ^ n =
      -(a * (derivative p).eval a) := by
    simpa using (p - C (p.eval a)).eval_derivative_reflect_mul_pow (natDegree_sub_C.trans_le hp)
      (Units.mk0 a ha) (by simp)
  linear_combination h + p.eval a * (n + 1) * inv_mul_cancel₀ (pow_ne_zero n ha)

end Polynomial

namespace HyperellipticEquation

variable (E) in
/-- The equation at infinity commutes with homomorphisms of the base field. -/
lemma reflect_map (φ : K →+* L) : (E.map φ).reflect = E.reflect.map φ := by
  ext1 <;> exact Polynomial.reflect_map ..

/-- **A singular point of the equation at infinity away from infinity is a singular point of the
equation**: if `(1/a, b)` is a singular point of `y² + x^(g + 1) h(1/x) y = x^(2g + 2) f(1/x)`, then
`(a, ba^(g + 1))` is a singular point of `y² + h(x)y = f(x)`. -/
lemma IsSingularPoint.of_reflect (ha : a ≠ 0) (h : E.reflect.IsSingularPoint a⁻¹ b) :
    E.IsSingularPoint a (b * a ^ (g + 1)) := by
  have h₁ : b ^ 2 + (E.h.reflect (g + 1)).eval a⁻¹ * b = (E.f.reflect (2 * g + 2)).eval a⁻¹ :=
    h.equation
  have h₂ : 2 * b + (E.h.reflect (g + 1)).eval a⁻¹ = 0 := h.partial_y
  have h₃ : (derivative (E.h.reflect (g + 1))).eval a⁻¹ * b =
      (derivative (E.f.reflect (2 * g + 2))).eval a⁻¹ := h.partial_x
  have hh : (E.h.reflect (g + 1)).eval a⁻¹ * a ^ (g + 1) = E.h.eval a :=
    E.h.eval₂_inv_reflect_mul_pow _ ha E.natDegree_h_le
  have hf : (E.f.reflect (2 * g + 2)).eval a⁻¹ * a ^ (2 * g + 2) = E.f.eval a :=
    E.f.eval₂_inv_reflect_mul_pow _ ha E.natDegree_f_le
  have hh' : (derivative (E.h.reflect (g + 1))).eval a⁻¹ * a ^ g = (g + 1) * E.h.eval a -
      a * (derivative E.h).eval a :=
    Polynomial.eval_inv_derivative_reflect_mul_pow E.natDegree_h_le ha
  have hf' : (derivative (E.f.reflect (2 * g + 2))).eval a⁻¹ * a ^ (2 * g + 1) =
      (2 * g + 2) * E.f.eval a - a * (derivative E.f).eval a := by
    simpa [add_assoc, one_add_one_eq_two] using
      Polynomial.eval_inv_derivative_reflect_mul_pow E.natDegree_f_le ha
  rw [← hh] at hh'
  rw [← hf] at hf'
  refine ⟨?_, ?_, mul_left_cancel₀ ha ?_⟩
  · rw [← hh, ← hf]
    linear_combination a ^ (2 * g + 2) * h₁
  · rw [← hh]
    linear_combination a ^ (g + 1) * h₂
  · linear_combination b * a ^ (g + 1) * hh' - hf' - a ^ (2 * g + 1) * h₃ +
      (g + 1) * a ^ (2 * g + 2) * (2 * h₁ - b * h₂)

variable [Algebra K L] [IsAlgClosed L] in
/-- **The Jacobian criterion for an affine equation without singular points**: if
`y² + h(x)y = f(x)` has no singular point over an algebraically closed field `L` containing `K`, the
polynomial `G = Y² + h(X)Y - f(X)` and its partial derivatives generate the unit ideal of `K[X, Y]`,
by Hilbert's Nullstellensatz. -/
lemma span_insert_range_pderiv_eq_top_of_forall_not_isSingularPoint
    (h : ∀ x y : L, ¬(E.map (algebraMap K L)).IsSingularPoint x y) {i j : Fin 2} (hij : i ≠ j)
    {G : MvPolynomial (Fin 2) K}
    (hG : G = X j ^ 2 + Polynomial.aeval (X i) E.h * X j - Polynomial.aeval (X i) E.f) :
    Ideal.span (insert G (Set.range fun k ↦ pderiv k G)) = ⊤ := by
  refine span_eq_top_iff_forall_exists_aeval_ne_zero.mpr fun v : Fin 2 → L ↦ ?_
  by_contra! hv
  refine h (v i) (v j) ⟨?_, ?_, ?_⟩
  · simpa [hG, ← Polynomial.aeval_algHom_apply, sub_eq_zero] using hv G (Set.mem_insert _ _)
  · simpa [hG, pderiv_X_of_ne hij, ← Polynomial.aeval_algHom_apply] using
      hv _ (Set.mem_insert_of_mem _ ⟨j, rfl⟩)
  · simpa [hG, pderiv_X_of_ne hij.symm, ← Polynomial.aeval_algHom_apply, sub_eq_zero, mul_comm]
      using hv _ (Set.mem_insert_of_mem _ ⟨i, rfl⟩)

variable [Algebra K L] [IsAlgClosed L] in
/-- **The weighted projective model of an equation without singular points is smooth** of relative
dimension one (LMFDB `g2c.g2curve`), in every characteristic and over imperfect fields: it is enough
that the equation has no singular point over an algebraically closed field `L` containing `K`,
neither on the affine curve nor at infinity, that is, with first coordinate `0` on the equation at
infinity. -/
lemma smoothOfRelativeDimension_projModel_of_forall_not_isSingularPoint
    (h : ∀ x y : L, ¬(E.map (algebraMap K L)).IsSingularPoint x y)
    (h₀ : ∀ y : L, ¬(E.map (algebraMap K L)).reflect.IsSingularPoint 0 y) :
    SmoothOfRelativeDimension 1 (E.projModel ↘ Spec (.of K)) := by
  have h' (x y : L) : ¬(E.reflect.map (algebraMap K L)).IsSingularPoint x y := by
    rw [← reflect_map]
    rcases eq_or_ne x 0 with rfl | hx
    · exact h₀ y
    · exact fun hs ↦ h x⁻¹ _ <| .of_reflect (inv_ne_zero hx) <| (inv_inv x).symm ▸ hs
  have : IsZariskiLocalAtSource (@SmoothOfRelativeDimension 1) :=
    HasRingHomProperty.instIsZariskiLocalAtSource
  refine IsZariskiLocalAtSource.of_iSup_eq_top _ E.iSup_basicOpen_eq_top fun k ↦ ?_
  have hk : ![1, g + 1, 1] (![0, 2] k) = 1 := by
    fin_cases k <;> rfl
  rw [(Iso.inv_comp_eq _).mp <|
    Proj.basicOpenIsoSpec_inv_ι _ _ (E.coord_mem_grading_one hk) one_pos, Category.assoc]
  refine IsZariskiLocalAtSource.comp ?_ _
  rw [awayι_over_projModel, HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension 1)]
  refine E.locally_isStandardSmoothOfRelativeDimension_away hk ?_
  fin_cases k
  · refine span_insert_range_pderiv_eq_top_of_forall_not_isSingularPoint h' one_ne_zero <|
      E.dehomogenize_zero_weightedEquation.trans ?_
    rw [Polynomial.binaryComp_zero_one_one_zero E.natDegree_h_le,
      Polynomial.binaryComp_zero_one_one_zero E.natDegree_f_le, reflect]
  · exact span_insert_range_pderiv_eq_top_of_forall_not_isSingularPoint h zero_ne_one
      E.dehomogenize_two_weightedEquation

end HyperellipticEquation
