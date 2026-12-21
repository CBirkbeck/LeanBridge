import LeanBridge.ForMathlib.AlgebraicGeometry.GenusTwo.ProjModelNonsingular
import LeanBridge.ForMathlib.AlgebraicGeometry.GenusTwo.SingularPoint
import TauCeti.AlgebraicGeometry.HyperellipticCurve.CoordChange

/-!
# Smoothness of the weighted projective model over a ring

Let `y² + h(x)y = f(x)` be a Weierstrass equation of genus `g` over a commutative ring `R` whose
discriminant `Δ`, Tau Ceti's `TauCeti.HyperellipticCurve.Model.Δ`, is a unit of `R`, such as an
integral equation over `ℤ_(p)` with `p ∤ Δ`. Then its weighted projective model
`y² + h(x, z)y = f(x, z)`, which is proper over `R`, is smooth of relative dimension one over `R`
(LMFDB `g2c.minimal_equation`: "The prime divisors of `Δ` are the primes of bad reduction for `X`").

The charts `D₊(z)` and `D₊(x)` of the model are the affine curves of the equation and of the
equation at infinity `HyperellipticEquation.reflect`, and the equation at infinity has the same
discriminant, by Tau Ceti's transformation law `TauCeti.HyperellipticCurve.Model.Δ_transform` for
the exchange of `x` and `z`. On each chart, the tautological point of the quotient of `R[x, y]` by
the equation and its two partial derivatives is a singular point, so that `Δ²` vanishes there
(`HyperellipticEquation.IsSingularPoint.sq_Δ_toModel_eq_zero`). So `Δ²` lies in the ideal generated
by the equation and its partial derivatives, which is then the unit ideal: this is the Jacobian
criterion for the chart.

## Main results

* `HyperellipticEquation.Δ_toModel_reflect`: the equation at infinity has the same discriminant.
* `HyperellipticEquation.dehomogenize_zero_weightedEquation_eq_reflect`: the chart `D₊(x)` is the
  affine equation at infinity.
* `HyperellipticEquation.span_insert_range_pderiv_eq_top_of_isUnit`: the Jacobian criterion for an
  affine equation whose discriminant is a unit.
* `HyperellipticEquation.smoothOfRelativeDimension_projModel_of_isUnit` (LMFDB
  `g2c.minimal_equation`): the weighted projective model of an equation whose discriminant is a unit
  is smooth of relative dimension one.

## References

* Q. Liu, *Conducteur et discriminant minimal de courbes de genre 2*, Compositio Math. 94 (1994),
  51–79, §1.
* Stacks Project, Tag 00T7.
-/

open AlgebraicGeometry CategoryTheory Ideal MvPolynomial TauCeti HyperellipticCurve

universe u

variable {g : ℕ} {R : Type u} [CommRing R] (E : HyperellipticEquation g R)

namespace HyperellipticEquation

/-- **The equation at infinity has the same discriminant**, over every commutative ring: exchanging
`x` and `z` multiplies `Δ` by `(-1)^((2g + 1)(2g + 2)) = 1`. -/
lemma Δ_toModel_reflect : E.reflect.toModel.Δ = E.toModel.Δ := by
  have h : E.reflect.toModel = E.toModel.transform !![0, 1; 1, 0] 1 0
      (Polynomial.natDegree_zero.trans_le (g + 1).zero_le) := by
    ext : 1 <;> simp [reflect, Polynomial.homogSubst_eq_reflect, E.natDegree_f_le, E.natDegree_h_le]
  have h2 : Even ((2 * g + 1) * (2 * g + 2)) := Nat.even_mul_succ_self _
  rw [h, Model.Δ_transform, Matrix.det_fin_two_of]
  simp [h2.neg_one_pow]

/-- **The chart `D₊(x)` is the affine equation at infinity** `HyperellipticEquation.reflect`, over
every commutative ring. -/
lemma dehomogenize_zero_weightedEquation_eq_reflect : dehomogenize 0 E.weightedEquation = X 0 ^ 2 +
    Polynomial.aeval (X 1) E.reflect.h * X 0 - Polynomial.aeval (X 1) E.reflect.f := by
  have h : (dehomogenize 0 : MvPolynomial (Fin 3) R →ₐ[R] MvPolynomial (Fin 2) R) =
      aeval ![1, X 0, X 1] := by
    refine algHom_ext fun j ↦ ?_
    rw [dehomogenize_X, aeval_X]
    fin_cases j <;> rfl
  rw [h, weightedEquation]
  simp [Polynomial.aeval_one_homogenizeXZ,
    Polynomial.binaryComp_zero_one_one_zero E.natDegree_h_le,
    Polynomial.binaryComp_zero_one_one_zero E.natDegree_f_le, reflect]

variable {E} in
/-- **The Jacobian criterion for an affine equation whose discriminant is a unit**: the polynomial
`G = Y² + h(X)Y - f(X)` and its partial derivatives generate the unit ideal of `R[X, Y]`. In the
quotient by the ideal that they generate, the classes of `X` and `Y` are a singular point, so that
`Δ²` vanishes there (`HyperellipticEquation.IsSingularPoint.sq_Δ_toModel_eq_zero`). -/
lemma span_insert_range_pderiv_eq_top_of_isUnit (hE : IsUnit E.toModel.Δ) {a b : Fin 2}
    (hab : a ≠ b) {G : MvPolynomial (Fin 2) R}
    (hG : G = X b ^ 2 + Polynomial.aeval (X a) E.h * X b - Polynomial.aeval (X a) E.f) :
    Ideal.span (insert G (Set.range fun j ↦ pderiv j G)) = ⊤ := by
  let I : Ideal (MvPolynomial (Fin 2) R) := Ideal.span (insert G (Set.range fun j ↦ pderiv j G))
  let v : Fin 2 → MvPolynomial (Fin 2) R ⧸ I := fun j ↦ Quotient.mkₐ R I (X j)
  have hv {P : MvPolynomial (Fin 2) R} (hP : P ∈ insert G (Set.range fun j ↦ pderiv j G)) :
      aeval v P = 0 :=
    (DFunLike.congr_fun (aeval_unique (Quotient.mkₐ R I)) P).symm.trans <|
      Quotient.eq_zero_iff_mem.mpr <| Ideal.subset_span hP
  have hs : (E.map (algebraMap R (MvPolynomial (Fin 2) R ⧸ I))).IsSingularPoint (v a) (v b) := by
    refine ⟨?_, ?_, ?_⟩
    · simpa [hG, ← Polynomial.aeval_algHom_apply, sub_eq_zero] using hv (Set.mem_insert G _)
    · simpa [hG, pderiv_X_of_ne hab, ← Polynomial.aeval_algHom_apply] using
        hv (Set.mem_insert_of_mem G ⟨b, rfl⟩)
    · simpa [hG, pderiv_X_of_ne hab.symm, ← Polynomial.aeval_algHom_apply, sub_eq_zero, mul_comm]
        using hv (Set.mem_insert_of_mem G ⟨a, rfl⟩)
  have hΔ : algebraMap R (MvPolynomial (Fin 2) R) (E.toModel.Δ ^ 2) ∈ I := by
    rw [← Quotient.eq_zero_iff_mem, Quotient.mk_algebraMap, map_pow, ← Model.map_Δ, ← toModel_map]
    exact hs.sq_Δ_toModel_eq_zero
  exact Ideal.eq_top_of_isUnit_mem _ hΔ <| (hE.pow 2).map _

/-- **The weighted projective model of an equation whose discriminant is a unit is smooth** of
relative dimension one (LMFDB `g2c.minimal_equation`: "The prime divisors of `Δ` are the primes of
bad reduction for `X`"), over every commutative ring `R`: if `Δ` is a unit of `R`, as for an
integral equation over `ℤ_(p)` with `p ∤ Δ`, then the proper model `y² + h(x, z)y = f(x, z)` is
smooth of relative dimension one over `R`. -/
lemma smoothOfRelativeDimension_projModel_of_isUnit (hE : IsUnit E.toModel.Δ) :
    SmoothOfRelativeDimension 1 (E.projModel ↘ Spec (.of R)) := by
  refine IsZariskiLocalAtSource.of_iSup_eq_top _ E.iSup_basicOpen_eq_top fun k ↦ ?_
  have hk : ![1, g + 1, 1] (![0, 2] k) = 1 := by
    fin_cases k <;> rfl
  rw [(Iso.inv_comp_eq _).mp <|
    Proj.basicOpenIsoSpec_inv_ι _ _ (E.coord_mem_grading_one hk) one_pos, Category.assoc]
  refine IsZariskiLocalAtSource.comp ?_ _
  rw [awayι_over_projModel, HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension 1)]
  have he : (E.awayEquiv hk).symm.toRingEquiv.toRingHom.comp (algebraMap R _) =
      algebraMap R (HomogeneousLocalization.Away E.grading (E.coord (![0, 2] k))) :=
    (E.awayEquiv hk).symm.toAlgHom.comp_algebraMap
  have hspan : Ideal.span (insert (dehomogenize (![0, 2] k) E.weightedEquation)
      (Set.range fun j ↦ pderiv j (dehomogenize (![0, 2] k) E.weightedEquation))) = ⊤ := by
    fin_cases k
    · exact span_insert_range_pderiv_eq_top_of_isUnit (E.Δ_toModel_reflect ▸ hE) one_ne_zero
        E.dehomogenize_zero_weightedEquation_eq_reflect
    · exact span_insert_range_pderiv_eq_top_of_isUnit hE zero_ne_one
        E.dehomogenize_two_weightedEquation
  rw [← he]
  exact (RingHom.locally_respectsIso RingHom.isStandardSmoothOfRelativeDimension_respectsIso).left
    _ (E.awayEquiv hk).symm.toRingEquiv
      (by simpa using MvPolynomial.locally_isStandardSmoothOfRelativeDimension_quotient _ hspan)

end HyperellipticEquation
