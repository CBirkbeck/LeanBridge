import LeanBridge.ForMathlib.AlgebraicGeometry.GenusTwo.ProjModelSmooth
import LeanBridge.ForMathlib.AlgebraicGeometry.GenusTwo.WeierstrassModel
import Mathlib.Algebra.Polynomial.Eval.Irreducible
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Integral

/-!
# The function field of the weighted projective model, and genus 2 curves as smooth models

Let `y² + h(x)y = f(x)` be a Weierstrass equation over a field `K` whose polynomial
`Y² + h(x)Y - f(x)` is irreducible over `K(x)`. The weighted homogeneous equation
`y² + h(x, z)y - f(x, z)` is monic in `y`, and setting `z = 1` maps it to `Y² + h(x)Y - f(x)`, so it
is irreducible: its coordinate ring is a domain, and its weighted projective model is an integral
scheme. The chart `D₊(z)` is the affine curve `y² + h(x)y = f(x)`, whose coordinate ring
`K[X][Y] ⧸ (Y² + h(X)Y - f(X))` embeds in the function field `K(x, y)`; this is its fraction field,
since clearing the denominators of a polynomial over `K(x)` gives one over `K[x]`. So the function
field of the model is `K(x, y)`.

A smooth proper curve `X` over `K` with function field `K(x, y)` is then isomorphic over `K` to the
model, when the model is smooth: both are integral, proper over `K`, and have valuation rings as
local rings, so Tau Ceti's `AlgebraicGeometry.Scheme.isoOfFunctionFieldAlgEquiv` applies. With the
Weierstrass equations of genus 2 curves
(`AlgebraicGeometry.Scheme.exists_genusTwoCurve_algEquiv_functionField`), every smooth proper
geometrically integral curve of genus two over a perfect field in which `2` is invertible, such as
`ℚ`, is isomorphic over `K` to the smooth model `y² + h(x, z)y = f(x, z)` in the weighted projective
plane `ℙ(1, 3, 1)` of a `GenusTwoCurve`.

## Main definitions

* `HyperellipticEquation.affinePolynomial`: the polynomial `Y² + h(X)Y - f(X)` over `K[X]`.
* `HyperellipticEquation.awayEquivAdjoinRoot`: the chart `D₊(z)` as `K[X][Y] ⧸ (Y² + h(X)Y - f(X))`.
* `HyperellipticEquation.adjoinRootToFunctionField`: its embedding in the function field `K(x, y)`.
* `HyperellipticEquation.projModelFunctionFieldAlgEquiv` (LMFDB `g2c.g2curve`): the function field
  of the weighted projective model is `K(x, y)`.
* `AlgebraicGeometry.Scheme.isoProjModel` (LMFDB `g2c.g2curve`): a smooth proper curve with function
  field `K(x, y)` is isomorphic over `K` to the weighted projective model, when the model is smooth.

## Main results

* `HyperellipticEquation.irreducible_weightedEquation`: the weighted homogeneous equation is
  irreducible, so that the instances `IsDomain E.CoordinateRing` and `IsIntegral E.projModel` hold.
* `AlgebraicGeometry.Scheme.exists_genusTwoCurve_iso_projModel` (LMFDB `g2c.g2curve`,
  `g2c.known_rational_points`, `g2c.all_rational_points`): every smooth proper geometrically
  integral curve of genus two over a perfect field in which `2` is invertible is isomorphic over `K`
  to the smooth weighted projective model of a `GenusTwoCurve`.

## References

* R. Hartshorne, *Algebraic Geometry*, GTM 52, Springer, 1977, Corollary I.6.12.
* Tau Ceti's `WeierstrassCurve.projModelFunctionFieldAlgEquiv`, the template in genus one.
-/

open TauCeti AlgebraicGeometry Scheme HomogeneousLocalization Polynomial

universe u

variable {g : ℕ} {K : Type u} [Field K] (E : HyperellipticEquation g K) (X : Scheme.{u})
  [X.Over (Spec (.of K))] [IsIntegral X] [IsProper (X ↘ Spec (.of K))]
  [SmoothOfRelativeDimension 1 (X ↘ Spec (.of K))]

namespace HyperellipticEquation

/-- The polynomial `Y² + h(X)Y - f(X)` over `K[X]` of the affine curve `y² + h(x)y = f(x)`. -/
noncomputable def affinePolynomial : K[X][X] :=
  .X ^ 2 + .C E.h * .X - .C E.f

/-- The polynomial `Y² + h(X)Y - f(X)` is monic. -/
lemma monic_affinePolynomial : E.affinePolynomial.Monic := by
  rw [affinePolynomial]
  monicity!

/-- The polynomial `Y² + h(X)Y - f(X)` over `K[X]` maps to `Y² + h(x)Y - f(x)` over `K(x)`. -/
lemma map_affinePolynomial :
    E.affinePolynomial.map (algebraMap K[X] (RatFunc K)) = E.equationPolynomial := by
  simp [affinePolynomial, equationPolynomial]

/-- The polynomial `Y² + h(X)Y - f(X)` is the weighted homogeneous equation with `z = 1`. -/
lemma equivMvPolynomial_affinePolynomial :
    Bivariate.equivMvPolynomial K E.affinePolynomial = dehomogenize 2 E.weightedEquation := by
  have h (q : K[X]) : Bivariate.equivMvPolynomial K (C q) = aeval (MvPolynomial.X 0) q := by
    induction q using Polynomial.induction_on' with
    | add p q hp hq => simp [hp, hq]
    | monomial n a => simp [← C_mul_X_pow_eq_monomial]
  rw [E.dehomogenize_two_weightedEquation]
  simp [affinePolynomial, h]

/-- A polynomial over `K[X]` vanishes at `y` exactly when `Y² + h(X)Y - f(X)` divides it. -/
lemma aeval_y_eq_zero_iff {Q : K[X][X]} : aeval E.y Q = 0 ↔ E.affinePolynomial ∣ Q := by
  rw [y, ← map_dvd_map _ (IsFractionRing.injective K[X] (RatFunc K)) E.monic_affinePolynomial,
    map_affinePolynomial, ← AdjoinRoot.mk_eq_zero, ← AdjoinRoot.aeval_eq, aeval_map_algebraMap]

/-- **The chart `D₊(z)` is the affine curve `y² + h(x)y = f(x)`**: its ring is
`K[X][Y] ⧸ (Y² + h(X)Y - f(X))`. -/
noncomputable def awayEquivAdjoinRoot :
    Away E.grading (E.coord 2) ≃ₐ[K] AdjoinRoot E.affinePolynomial :=
  (E.awayEquiv rfl).trans <| Ideal.quotientEquivAlg _ _ (Bivariate.equivMvPolynomial K).symm <| by
    simp [Ideal.map_span, ← equivMvPolynomial_affinePolynomial]

/-- The map from `K[X][Y] ⧸ (Y² + h(X)Y - f(X))` to the function field `K(x, y)`, sending `X` to `x`
and `Y` to `y`. -/
noncomputable def adjoinRootToFunctionField :
    AdjoinRoot E.affinePolynomial →ₐ[K] E.FunctionField :=
  AdjoinRoot.liftAlgHom _ (IsScalarTower.toAlgHom K K[X] E.FunctionField) E.y <| by
    rw [IsScalarTower.coe_toAlgHom, ← aeval_def]
    exact E.aeval_y_eq_zero_iff.mpr dvd_rfl

/-- The map to the function field evaluates a polynomial at `x` and `y`. -/
lemma adjoinRootToFunctionField_mk (Q : K[X][X]) :
    E.adjoinRootToFunctionField (AdjoinRoot.mk _ Q) = aeval E.y Q := by
  rw [adjoinRootToFunctionField, AdjoinRoot.liftAlgHom_mk, IsScalarTower.coe_toAlgHom, aeval_def]

/-- The affine curve `y² + h(x)y = f(x)` embeds in the function field `K(x, y)`. -/
lemma injective_adjoinRootToFunctionField : Function.Injective E.adjoinRootToFunctionField :=
  (injective_iff_map_eq_zero _).mpr fun a ↦ by
    induction a using AdjoinRoot.induction_on with
    | ih Q => exact fun hQ ↦ AdjoinRoot.mk_eq_zero.mpr <| E.aeval_y_eq_zero_iff.mp <|
      E.adjoinRootToFunctionField_mk Q ▸ hQ

noncomputable instance : Algebra (Away E.grading (E.coord 2)) E.FunctionField :=
  (E.adjoinRootToFunctionField.comp E.awayEquivAdjoinRoot.toAlgHom).toRingHom.toAlgebra

/-- The function field `K(x, y)` is an algebra over the chart `D₊(z)` through the affine curve
`y² + h(x)y = f(x)`. -/
lemma algebraMap_away_apply (a : Away E.grading (E.coord 2)) :
    algebraMap _ E.FunctionField a = E.adjoinRootToFunctionField (E.awayEquivAdjoinRoot a) :=
  rfl

instance : IsScalarTower K (Away E.grading (E.coord 2)) E.FunctionField :=
  .of_algebraMap_eq fun r ↦
    ((E.adjoinRootToFunctionField.comp E.awayEquivAdjoinRoot.toAlgHom).commutes r).symm

variable [Fact (Irreducible E.equationPolynomial)] in
/-- **The weighted homogeneous equation `y² + h(x, z)y - f(x, z)` is irreducible**: it is monic in
`y`, and setting `z = 1` maps it to the irreducible polynomial `Y² + h(x)Y - f(x)` over `K(x)`. -/
lemma irreducible_weightedEquation : Irreducible E.weightedEquation := by
  let e : MvPolynomial (Fin 3) K ≃ₐ[K] (MvPolynomial (Fin 2) K)[X] :=
    (MvPolynomial.renameEquiv K (finSuccEquiv' 1)).trans (MvPolynomial.optionEquivLeft K (Fin 2))
  let φ : MvPolynomial (Fin 2) K →ₐ[K] RatFunc K := MvPolynomial.aeval ![RatFunc.X, 1]
  have h0 : finSuccEquiv' (1 : Fin 3) 0 = some 0 := rfl
  have h2 : finSuccEquiv' (1 : Fin 3) 2 = some 1 := rfl
  have hC (p : K[X]) (d : ℕ) : e (p.homogenizeXZ d) =
      C (∑ i ∈ Finset.range (d + 1), .C (p.coeff i) * .X 0 ^ i * .X 1 ^ (d - i)) := by
    simp [e, homogenizeXZ, h0, h2]
  have h1 : e (.X 1) = .X := by
    simp [e]
  have hφ : (mapAlgHom φ).comp e.toAlgHom = MvPolynomial.aeval ![C RatFunc.X, .X, 1] :=
    MvPolynomial.algHom_ext fun i ↦ by fin_cases i <;> simp [e, φ, h0, h2]
  refine (MulEquiv.irreducible_iff e).mp <| Monic.irreducible_of_irreducible_map
    (φ : MvPolynomial (Fin 2) K →+* RatFunc K) _ ?_ ?_
  · rw [weightedEquation, map_sub, map_add, map_mul, map_pow, hC, hC, h1]
    monicity!
  · have h : ((mapAlgHom φ).comp e.toAlgHom) E.weightedEquation = E.equationPolynomial := by
      rw [hφ, aeval_weightedEquation, ← Polynomial.algebraMap_eq, aeval_algebraMap_apply,
        aeval_algebraMap_apply, RatFunc.aeval_X_left_eq_algebraMap,
        RatFunc.aeval_X_left_eq_algebraMap, Polynomial.algebraMap_eq, equationPolynomial]
    rw [AlgHom.comp_apply, coe_mapAlgHom, AlgEquiv.coe_toAlgHom] at h
    rw [h]
    exact Fact.out

variable [Fact (Irreducible E.equationPolynomial)] in
instance : IsDomain E.CoordinateRing :=
  (Ideal.Quotient.isDomain_iff_prime _).mpr <|
    (Ideal.span_singleton_prime E.irreducible_weightedEquation.ne_zero).mpr
      E.irreducible_weightedEquation.prime

variable [Fact (Irreducible E.equationPolynomial)] in
instance : IsIntegral E.projModel :=
  have : Nontrivial (Away E.grading (E.coord 2)) :=
    (algebraMap _ E.FunctionField).domain_nontrivial
  Proj.isIntegral_of_isDomain _ <| mt (HomogeneousIdeal.eq_bot_iff _).mp <|
    (Submodule.ne_bot_iff _).mpr ⟨E.coord 2,
      HomogeneousIdeal.mem_irrelevant_of_mem _ one_pos (E.coord_mem_grading_one rfl),
      fun h ↦ not_subsingleton (Away E.grading (E.coord 2)) ⟨fun a b ↦ val_injective _ <|
        (IsLocalization.subsingleton (M := .powers (E.coord 2))
          (S := Localization.Away (E.coord 2)) ((Submonoid.mem_powers_iff _ _).mpr
            ⟨1, by rw [pow_one, h]⟩)).elim _ _⟩⟩

variable [Fact (Irreducible E.equationPolynomial)] in
instance : IsFractionRing (Away E.grading (E.coord 2)) E.FunctionField :=
  have : FaithfulSMul (Away E.grading (E.coord 2)) E.FunctionField :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr <|
      E.injective_adjoinRootToFunctionField.comp E.awayEquivAdjoinRoot.injective
  .of_field _ _ fun z ↦ by
    rcases AdjoinRoot.mk_surjective z with ⟨q, rfl⟩
    rcases IsLocalization.integerNormalization_spec (nonZeroDivisors K[X]) q with ⟨b, hb, hq⟩
    refine ⟨E.awayEquivAdjoinRoot.symm (AdjoinRoot.mk _
      (IsLocalization.integerNormalization (nonZeroDivisors K[X]) q)),
      E.awayEquivAdjoinRoot.symm (AdjoinRoot.mk _ (C b)), ?_⟩
    have hb' : algebraMap K[X] E.FunctionField b ≠ 0 := by
      rw [IsScalarTower.algebraMap_apply K[X] (RatFunc K)]
      exact (map_ne_zero (algebraMap (RatFunc K) E.FunctionField)).mpr <|
        IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb
    rw [algebraMap_away_apply, algebraMap_away_apply, AlgEquiv.apply_symm_apply,
      AlgEquiv.apply_symm_apply, adjoinRootToFunctionField_mk, adjoinRootToFunctionField_mk,
      aeval_C, ← aeval_map_algebraMap (RatFunc K), hq, eq_div_iff hb',
      ← algebraMap_smul (RatFunc K), map_smul, y, AdjoinRoot.aeval_eq, Algebra.smul_def,
      ← IsScalarTower.algebraMap_apply, mul_comm]

variable [Fact (Irreducible E.equationPolynomial)] in
/-- **The function field of the weighted projective model is `K(x, y)`** (LMFDB `g2c.g2curve`): it
is the fraction field of the chart `D₊(z)`, the affine curve `y² + h(x)y = f(x)`. -/
noncomputable def projModelFunctionFieldAlgEquiv :
    E.projModel.functionField ≃ₐ[K] E.FunctionField :=
  (Proj.awayι E.grading (E.coord 2) (E.coord_mem_grading_one rfl)
    one_pos).functionFieldAlgEquivOfIsOpenImmersion (E.awayι_over_projModel _ one_pos) _

end HyperellipticEquation

namespace AlgebraicGeometry.Scheme

variable [Fact (Irreducible E.equationPolynomial)]
  [SmoothOfRelativeDimension 1 (E.projModel ↘ Spec (.of K))] in
/-- **A smooth proper curve with the function field of an equation is its weighted projective
model** (LMFDB `g2c.g2curve`: the equation "can be viewed as defining the function field of the
curve, or as a smooth model of the curve in the weighted projective plane"): when the model is
smooth, an isomorphism `K(x, y) ≃ₐ[K] K(X)` induces an isomorphism of `X` with the model over
`K`. -/
noncomputable def isoProjModel (e : E.FunctionField ≃ₐ[K] X.functionField) : X ≅ E.projModel :=
  haveI h (Y : Scheme.{u}) [Y.Over (Spec (.of K))] [IsIntegral Y] [IsProper (Y ↘ Spec (.of K))]
      [SmoothOfRelativeDimension 1 (Y ↘ Spec (.of K))] (y : Y) :
      ValuationRing (Y.presheaf.stalk y) :=
    have : Smooth (Y ↘ Spec (.of K)) := SmoothOfRelativeDimension.smooth 1 _
    have : Y.IsCurveOver K := IsCurveOver.of_smooth K Y
    have : ∀ p : CodimensionOnePoint Y, IsDiscreteValuationRing (Y.presheaf.stalk (p : Y)) :=
      isDiscreteValuationRing_stalk_of_smooth K
    IsCurveOver.valuationRing_stalk K Y y
  isoOfFunctionFieldAlgEquiv (h X) (h _) (E.projModelFunctionFieldAlgEquiv.trans e)

variable [Fact (Irreducible E.equationPolynomial)]
  [SmoothOfRelativeDimension 1 (E.projModel ↘ Spec (.of K))] in
instance (e : E.FunctionField ≃ₐ[K] X.functionField) :
    (X.isoProjModel E e).hom.IsOver (Spec (.of K)) := by
  rw [isoProjModel]
  infer_instance

variable [PerfectField K] [Invertible (2 : K)] [GeometricallyIntegral (X ↘ Spec (.of K))] in
/-- **Every smooth proper geometrically integral curve of genus two over a perfect field in which
`2` is invertible is a smooth model `y² + h(x, z)y = f(x, z)` in the weighted projective plane
`ℙ(1, 3, 1)`** (LMFDB `g2c.g2curve`, `g2c.known_rational_points`, `g2c.all_rational_points`): it is
isomorphic over `K` to the weighted projective model of a `GenusTwoCurve`, which is smooth. This
covers the LMFDB's curves, over `ℚ`. The genus is `dim_K H¹(X, 𝒪_X)`. -/
lemma exists_genusTwoCurve_iso_projModel
    (hg : Module.finrank K (Modules.Cohomology (InvertibleSheaf.trivial X).obj 1) = 2) :
    ∃ (C : GenusTwoCurve K) (e : X ≅ C.projModel), e.hom.IsOver (Spec (.of K)) := by
  rcases X.exists_genusTwoCurve_algEquiv_functionField hg with ⟨C, ⟨e⟩⟩
  have : SmoothOfRelativeDimension 1 (C.projModel ↘ Spec (.of K)) :=
    C.smoothOfRelativeDimension_projModel C.discriminant_ne_zero
  exact ⟨C, X.isoProjModel C.toHyperellipticEquation e, inferInstance⟩

end AlgebraicGeometry.Scheme
