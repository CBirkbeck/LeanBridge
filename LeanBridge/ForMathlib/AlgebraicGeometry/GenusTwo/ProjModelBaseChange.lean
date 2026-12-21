import LeanBridge.ForMathlib.AlgebraicGeometry.GenusTwo.ProjModel
import Mathlib.RingTheory.TensorProduct.MvPolynomial
import Mathlib.RingTheory.TensorProduct.Quotient
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.BaseChange

/-!
# Base change of the weighted projective model

Let `y² + h(x)y = f(x)` be a Weierstrass equation of genus `g` over a commutative ring `R`, and let
`S` be an `R`-algebra. Extending the coefficients from `R` to `S` is a graded ring homomorphism from
the weighted homogeneous coordinate ring `R[x, y, z] ⧸ (y² + h(x, z)y - f(x, z))` of the equation to
that of its base change to `S`, and it exhibits the latter as `S ⊗[R]` the former. So the weighted
projective model of the base change is the base change of the weighted projective model along
`Spec S ⟶ Spec R`, by Tau Ceti's `AlgebraicGeometry.Proj.isPullback_map_of_isBaseChange`. For an
equation over a discrete valuation ring, such as `ℤ_(p)`, this identifies the generic fibre of its
model with the model of the equation over the fraction field (LMFDB `g2c.minimal_equation`).

## Main definitions

* `HyperellipticEquation.baseChangeGradedHom`: coefficient extension on the weighted homogeneous
  coordinate rings.
* `HyperellipticEquation.projModelBaseChange`: the morphism from the model of the base change to the
  model.

## Main results

* `HyperellipticEquation.isPullback_projModelBaseChange`: the model of the base change is the base
  change of the model.

## References

* Stacks Project, Lemma 27.11.6 (Tag 01N2).
* Tau Ceti's `WeierstrassCurve.isPullback_projModelBaseChange`, the same statement for the
  projective model of a Weierstrass cubic.
-/

open Algebra AlgebraicGeometry CategoryTheory Ideal MvPolynomial TensorProduct

universe u

variable {g : ℕ} {R : Type u} [CommRing R] (E : HyperellipticEquation g R) (S : Type u) [CommRing S]
  [Algebra R S]

namespace HyperellipticEquation

lemma map_weightedEquation :
    E.weightedEquation.map (algebraMap R S) = (E.map (algebraMap R S)).weightedEquation := by
  simp [weightedEquation, Polynomial.homogenizeXZ]

/-- Coefficient extension from the weighted homogeneous coordinate ring of an equation over `R` to
that of its base change to an `R`-algebra `S`, a graded ring homomorphism: the class of a polynomial
goes to the class of its image. -/
noncomputable def baseChangeGradedHom : E.grading →+*ᵍ (E.map (algebraMap R S)).grading where
  __ := Ideal.quotientMap _ (MvPolynomial.map (algebraMap R S)) <| Ideal.span_le.mpr <|
    Set.singleton_subset_iff.mpr <| Ideal.mem_comap.mpr <| by
      rw [map_weightedEquation]
      exact Ideal.mem_span_singleton_self _
  map_mem hx := by
    rcases E.mem_grading_iff.mp hx with ⟨p, hp, rfl⟩
    rw [Ideal.quotientMap_mk]
    exact (E.map _).mk_mem_grading fun d hd ↦ hp fun h ↦ hd <| by rw [coeff_map, h, map_zero]

lemma baseChangeGradedHom_mk (p : MvPolynomial (Fin 3) R) : E.baseChangeGradedHom S
    (Ideal.Quotient.mk _ p) = Ideal.Quotient.mk _ (p.map (algebraMap R S)) := by
  simp [baseChangeGradedHom]

lemma baseChangeGradedHom_algebraMap (r : R) : E.baseChangeGradedHom S (algebraMap R _ r) =
    algebraMap R (E.map (algebraMap R S)).CoordinateRing r := by
  rw [← Quotient.mk_algebraMap, ← Quotient.mk_algebraMap, baseChangeGradedHom_mk, algebraMap_eq,
    map_C, MvPolynomial.algebraMap_apply]

/-- The weighted homogeneous coordinate ring of the base change is the base change of the weighted
homogeneous coordinate ring. -/
private noncomputable def coordinateRingBaseChangeEquiv :
    S ⊗[R] E.CoordinateRing ≃ₐ[S] (E.map (algebraMap R S)).CoordinateRing :=
  (Algebra.TensorProduct.tensorQuotientEquiv S _ S _).trans <|
    Ideal.quotientEquivAlg _ _ (algebraTensorAlgEquiv R S) <| by
      simp [Ideal.map_span, map_weightedEquation]

private lemma isBaseChange_baseChangeGradedHom : IsBaseChange S
    ({ toRingHom := (E.baseChangeGradedHom S).toRingHom
       commutes' := E.baseChangeGradedHom_algebraMap S } : E.CoordinateRing →ₐ[R] _).toLinearMap :=
  .of_equiv (E.coordinateRingBaseChangeEquiv S).toLinearEquiv fun x ↦ by
    rcases Ideal.Quotient.mk_surjective x with ⟨p, rfl⟩
    rw [AlgEquiv.toLinearEquiv_apply, coordinateRingBaseChangeEquiv, AlgEquiv.trans_apply,
      TensorProduct.tensorQuotientEquiv_apply_tmul, Ideal.quotientEquivAlg_mk,
      algebraTensorAlgEquiv_tmul, one_smul]
    exact (E.baseChangeGradedHom_mk S p).symm

/-- The morphism from the weighted projective model of the base change of an equation to an
`R`-algebra `S` to the weighted projective model of the equation, induced by coefficient extension.
It exhibits the former as the base change of the latter along `Spec S ⟶ Spec R`
(`HyperellipticEquation.isPullback_projModelBaseChange`). -/
noncomputable def projModelBaseChange : (E.map (algebraMap R S)).projModel ⟶ E.projModel :=
  Proj.map (E.baseChangeGradedHom S) <| HomogeneousIdeal.irrelevant_le_map_of_isBaseChange _ _
    (E.baseChangeGradedHom_algebraMap S) (E.isBaseChange_baseChangeGradedHom S)

/-- **The weighted projective model of the base change is the base change of the weighted projective
model** along `Spec S ⟶ Spec R`, for every `R`-algebra `S` (LMFDB `g2c.minimal_equation`). For the
fraction field `S` of a discrete valuation ring `R`, such as `ℚ` and `ℤ_(p)`, it identifies the
generic fibre of the model over `R` with the model over `S`. -/
lemma isPullback_projModelBaseChange : IsPullback (E.projModelBaseChange S)
    ((E.map (algebraMap R S)).projModel ↘ Spec (.of S)) (E.projModel ↘ Spec (.of R))
    (Spec.map (CommRingCat.ofHom (algebraMap R S))) :=
  Proj.isPullback_map_of_isBaseChange _ _ (E.baseChangeGradedHom_algebraMap S)
    (E.isBaseChange_baseChangeGradedHom S)

end HyperellipticEquation
