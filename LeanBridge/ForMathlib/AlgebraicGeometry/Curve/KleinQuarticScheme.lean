import LeanBridge.ForMathlib.AlgebraicGeometry.Curve.KleinQuartic
import TauCeti.AlgebraicGeometry.Curves.PlaneCurve.Basic

/-!
# The automorphisms of Klein's quartic as a projective curve

Let `K` be a field of characteristic zero. Klein's quartic `C` is the projective plane curve
`X₀³X₁ + X₁³X₂ + X₂³X₀ = 0` over `K`: the scheme `TauCeti.AlgebraicGeometry.projectivePlaneCurve` of
the homogeneous quartic `TauCeti.kleinQuartic`, which is integral since the quartic is irreducible
(the instance `Fact (Irreducible (kleinQuartic K))`). Its function field `K(C)` is the field of
fractions of the coordinate ring `K[X, Y] ⧸ (X³Y + Y³ + X)` of the chart `X₂ = 1`
(`TauCeti.AlgebraicGeometry.projectivePlaneCurve.functionFieldEquiv`). So the rational functions
`x = X₀ / X₂` and `y = X₁ / X₂` generate `K(C)` over `K` and satisfy `x³y + y³ + x = 0`, and `x` is
transcendental over `K`, since a polynomial in `X` alone that is divisible by `X³Y + Y³ + X`, of
degree `3` in `Y`, is zero. These are the hypotheses on the field `F` of
`LeanBridge.ForMathlib.AlgebraicGeometry.Curve.KleinQuartic`, whose results therefore hold for
Klein's quartic itself: over an algebraically closed field of characteristic zero, such as `ℂ`,
`K(C)` has `168 = 84 (3 - 1)` automorphisms over `K`, as many as Hurwitz's bound allows in genus
`3`, and they form a group isomorphic to `PSL(2, 7)`.

## Main definitions

* `LeanBridge.KleinQuartic.psl27MulEquivFunctionField` (LMFDB `curve.highergenus.hurwitz_bound`):
  over an algebraically closed field of characteristic zero, the isomorphism of `PSL(2, 7)` with the
  automorphism group of the function field of Klein's quartic.

## Main results

* `LeanBridge.KleinQuartic.natCard_algEquiv_functionField` (LMFDB
  `curve.highergenus.hurwitz_bound`): over an algebraically closed field of characteristic zero, the
  function field of Klein's quartic has `168` automorphisms.
* `LeanBridge.KleinQuartic.natCard_algEquiv_functionField_eq_eighty_four_mul_genus_sub_one` (LMFDB
  `curve.highergenus.hurwitz_bound`): Klein's quartic attains Hurwitz's bound.

## References

* F. Klein, *Ueber die Transformation siebenter Ordnung der elliptischen Functionen*, Math. Ann. 14
  (1878), 428–471.
* N. D. Elkies, *The Klein quartic in number theory*, in *The Eightfold Way*, MSRI Publications 35,
  Cambridge University Press, 1999, 51–101.
-/

open MvPolynomial TauCeti AlgebraicGeometry Ideal

open scoped IntermediateField MatrixGroups

namespace LeanBridge.KleinQuartic

variable {K : Type*} [Field K] [CharZero K] {ζ : K}

instance : Fact (Irreducible (kleinQuartic K)) :=
  ⟨irreducible_kleinQuartic (by norm_num)⟩

variable (K) in
/-- Tau Ceti's identification of the function field of Klein's quartic with the field of fractions
of the coordinate ring `K[X, Y] ⧸ (X³Y + Y³ + X)` of the chart `X₂ = 1`. -/
private noncomputable def chartEquiv :
    (projectivePlaneCurve (isHomogeneous_kleinQuartic K)).functionField ≃ₐ[K]
      FractionRing (MvPolynomial (Fin 2) K ⧸ Ideal.span {dehomogenize 2 (kleinQuartic K)}) :=
  projectivePlaneCurve.functionFieldEquiv _ 2
    ((isHomogeneous_kleinQuartic K).not_dvd_X (by norm_num) 2)

variable (K) in
/-- The map from `K[X, Y]` to the function field of Klein's quartic that sends `X` and `Y` to the
rational functions `X₀ / X₂` and `X₁ / X₂`. -/
private noncomputable def chartHom : MvPolynomial (Fin 2) K →ₐ[K]
    (projectivePlaneCurve (isHomogeneous_kleinQuartic K)).functionField :=
  ((chartEquiv K).symm.toAlgHom.comp (IsScalarTower.toAlgHom K _ _)).comp
    (Quotient.mkₐ K (Ideal.span {dehomogenize 2 (kleinQuartic K)}))

private lemma aeval_chartHom : aeval ![chartHom K (X 0), chartHom K (X 1)] = chartHom K :=
  algHom_ext fun i ↦ by fin_cases i <;> simp

private lemma chartHom_eq_zero :
    chartHom K (X 0) ^ 3 * chartHom K (X 1) + chartHom K (X 1) ^ 3 + chartHom K (X 0) = 0 := by
  rw [← aeval_dehomogenize_two (K := K), aeval_chartHom, chartHom, AlgHom.comp_apply,
    Quotient.mkₐ_eq_mk, Quotient.mk_singleton_self, map_zero]

private lemma adjoin_chartHom : K⟮chartHom K (X 0), chartHom K (X 1)⟯ = ⊤ := by
  have : IsDomain (MvPolynomial (Fin 2) K ⧸ Ideal.span {dehomogenize 2 (kleinQuartic K)}) :=
    projectivePlaneCurve.isDomain_quotient_dehomogenize (isHomogeneous_kleinQuartic K)
      ((isHomogeneous_kleinQuartic K).not_dvd_X (by norm_num) 2)
  rw [← IsFractionRing.algHom_fieldRange_eq_of_comp_eq_of_range_eq
    (A := MvPolynomial (Fin 2) K ⧸ Ideal.span {dehomogenize 2 (kleinQuartic K)})
    (g := (chartEquiv K).symm.toAlgHom.comp (IsScalarTower.toAlgHom K _ _)) rfl ?_,
    AlgEquiv.fieldRange_eq_top]
  rw [← Matrix.range_cons_cons_empty, ← aeval_range, aeval_chartHom, chartHom,
    AlgHom.range_comp (Quotient.mkₐ K _), (AlgHom.range_eq_top _).mpr (Quotient.mkₐ_surjective K _),
    Algebra.map_top]

private lemma transcendental_chartHom : Transcendental K (chartHom K (X 0)) := by
  rintro ⟨p, hp, hpx⟩
  have hdvd : dehomogenize 2 (kleinQuartic K) ∣ Polynomial.aeval (X 0) p := by
    rwa [Polynomial.aeval_algHom_apply, chartHom, AlgHom.comp_apply, AlgHom.comp_apply,
      AlgEquiv.toAlgHom_apply, EmbeddingLike.map_eq_zero_iff, IsScalarTower.coe_toAlgHom',
      IsFractionRing.to_map_eq_zero_iff, Quotient.mkₐ_eq_mk, Quotient.eq_zero_iff_dvd] at hpx
  let ψ : MvPolynomial (Fin 2) K →ₐ[K] Polynomial (Polynomial K) :=
    aeval ![Polynomial.C Polynomial.X, Polynomial.X]
  have hψ : (ψ (dehomogenize 2 (kleinQuartic K))).natDegree = 3 := by
    rw [aeval_dehomogenize_two]
    compute_degree!
  have hψp : ψ (Polynomial.aeval (X 0) p) = Polynomial.C p := by
    rw [← Polynomial.aeval_algHom_apply, aeval_X, Matrix.cons_val_zero, ← Polynomial.algebraMap_eq,
      Polynomial.aeval_algebraMap_apply, Polynomial.aeval_X_left_apply]
  simpa [hψ, hψp] using Polynomial.natDegree_le_of_dvd (map_dvd ψ hdvd)
    (hψp ▸ Polynomial.C_ne_zero.mpr hp)

variable [IsAlgClosed K] in
/-- **Klein's quartic has `168` automorphisms** (LMFDB `curve.highergenus.hurwitz_bound`): over an
algebraically closed field `K` of characteristic zero, such as `ℂ`, the function field of the
projective plane curve `X₀³X₁ + X₁³X₂ + X₂³X₀ = 0` has `168` automorphisms over `K`. -/
lemma natCard_algEquiv_functionField :
    Nat.card Gal((projectivePlaneCurve (isHomogeneous_kleinQuartic K)).functionField/K) = 168 :=
  natCard_algEquiv transcendental_chartHom adjoin_chartHom chartHom_eq_zero

variable [IsAlgClosed K] in
/-- **Klein's quartic attains Hurwitz's bound** (LMFDB `curve.highergenus.hurwitz_bound`): over an
algebraically closed field `K` of characteristic zero, such as `ℂ`, the function field of the
projective plane curve `X₀³X₁ + X₁³X₂ + X₂³X₀ = 0` has `84 (g - 1)` automorphisms over `K`, where
`g = 3` is its genus. -/
lemma natCard_algEquiv_functionField_eq_eighty_four_mul_genus_sub_one :
    Nat.card Gal((projectivePlaneCurve (isHomogeneous_kleinQuartic K)).functionField/K) =
      84 * (genus K (projectivePlaneCurve (isHomogeneous_kleinQuartic K)).functionField - 1) :=
  natCard_algEquiv_eq_eighty_four_mul_genus_sub_one transcendental_chartHom adjoin_chartHom
    chartHom_eq_zero

variable [IsAlgClosed K] in
/-- **The automorphism group of Klein's quartic is `PSL(2, 7)`** (LMFDB
`curve.highergenus.hurwitz_bound`): over an algebraically closed field `K` of characteristic zero,
such as `ℂ`, the automorphisms over `K` of the function field of the projective plane curve
`X₀³X₁ + X₁³X₂ + X₂³X₀ = 0` form a group isomorphic to `PSL(2, 7)`. -/
noncomputable def psl27MulEquivFunctionField (hζ : IsPrimitiveRoot ζ 7) :
    PSL(2, ZMod 7) ≃* Gal((projectivePlaneCurve (isHomogeneous_kleinQuartic K)).functionField/K) :=
  psl27MulEquiv hζ transcendental_chartHom adjoin_chartHom chartHom_eq_zero

end LeanBridge.KleinQuartic
