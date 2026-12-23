import LeanBridge.ForMathlib.AlgebraicGeometry.EllipticCurve.NodalSemistable
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Genus
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.FunctionField
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.GoodReduction

/-!
# Semistable reduction at good reduction

For an elliptic curve over the fraction field of a discrete valuation ring with a minimal
Weierstrass equation of good reduction, the projective model of the equation is a proper smooth
model (Tau Ceti's `WeierstrassCurve.hasGoodReduction_iff_smooth_integralModel_projModelOver`). Its
geometric special fibre is the projective model of the reduction over an algebraic closure of the
residue field, an integral curve whose function field has genus one (Tau Ceti's
`WeierstrassCurve.Affine.genus_functionField`). A smooth curve is semistable exactly when none of
its components has genus zero (`AlgebraicGeometry.Scheme.isSemistableOver_iff_of_smooth`), so the
curve has semistable reduction (LMFDB `g2c.semistable_reduction`). Together with the multiplicative
case (`WeierstrassCurve.HasMultiplicativeReduction.hasSemistableReduction_weierstrassModel`), an
elliptic curve with good or multiplicative reduction has semistable reduction. No conductor and no
Tate's algorithm are used.

## Main results

* `AlgebraicGeometry.Scheme.componentGenus_eq_genus_functionField`: the genus of the component of an
  integral scheme is the genus of its function field.
* `AlgebraicGeometry.Scheme.genus_functionField_eq_of_iso`: isomorphic integral schemes over a field
  have function fields of the same genus.
* `WeierstrassCurve.HasGoodReduction.isSemistableOver_geometricSpecialFiber`: at good reduction, the
  geometric special fibre of the projective model of the integral model is semistable.
* `WeierstrassCurve.HasGoodReduction.hasSemistableReduction_weierstrassModel` (LMFDB
  `g2c.semistable_reduction`): at good reduction, the curve has semistable reduction.
* `WeierstrassCurve.hasSemistableReduction_weierstrassModel` (LMFDB `g2c.semistable_reduction`): at
  good or multiplicative reduction, the curve has semistable reduction.

## References

* J. H. Silverman, *The Arithmetic of Elliptic Curves*, VII.5.
* Q. Liu, *Algebraic Geometry and Arithmetic Curves*, 10.3.
-/

open CategoryTheory TauCeti AlgebraicGeometry IsLocalRing Limits Scheme

universe u

attribute [local instance high] Scheme.functionFieldBaseAlgebra

namespace AlgebraicGeometry.Scheme

variable {X Y : Scheme.{u}} (F : Type u) [Field F] [X.Over (Spec (.of F))] [Y.Over (Spec (.of F))]

/-- The residue field of an integral scheme at its generic point is its function field. -/
noncomputable def residueFieldGenericPointAlgEquiv [IsIntegral X] :
    X.functionField ≃ₐ[F] X.residueField (genericPoint X) :=
  AlgEquiv.ofBijective
    { (X.residue (genericPoint X)).hom with
      commutes' := fun c ↦ by
        rw [algebraMap_residueField_eq_residue_comp_baseRingToStalk]
        rfl }
    ⟨(X.residue (genericPoint X)).hom.injective, X.residue_surjective _⟩

/-- **The genus of the component of an integral scheme is the genus of its function field.** -/
lemma componentGenus_eq_genus_functionField [IsIntegral X] (Z : irreducibleComponents X) :
    componentGenus Z F = genus F X.functionField := by
  have hZ : componentGenericPoint Z = genericPoint X := by
    have hu : Z.1 = Set.univ :=
      Set.eq_univ_of_univ_subset (Z.2.2 (IrreducibleSpace.isIrreducible_univ X) (Set.subset_univ _))
    refine IsGenericPoint.eq ?_ (genericPoint_spec X)
    rw [IsGenericPoint, closure_componentGenericPoint, hu]
  have key (y : X) (hy : y = genericPoint X) :
      genus F (X.residueField y) = genus F X.functionField := by
    subst hy
    exact genus_eq_of_ringEquiv (RingEquiv.refl F) (residueFieldGenericPointAlgEquiv F).toRingEquiv
      (residueFieldGenericPointAlgEquiv F).commutes
  rw [componentGenus, ← key _ ((pointClosureι_genericPoint _).trans hZ)]
  exact genus_eq_of_ringEquiv (RingEquiv.refl F)
    (residueFieldEquivFunctionField (componentGenericPoint Z) F).toRingEquiv
    (residueFieldEquivFunctionField (componentGenericPoint Z) F).commutes

/-- **Isomorphic integral schemes over a field have function fields of the same genus.** -/
lemma genus_functionField_eq_of_iso [IsIntegral X] [IsIntegral Y] (e : X ≅ Y)
    [e.hom.IsOver (Spec (.of F))] : genus F X.functionField = genus F Y.functionField :=
  genus_eq_of_ringEquiv (RingEquiv.refl F) (asIso e.hom.functionFieldMap).commRingCatIsoToRingEquiv
    (e.hom.functionFieldMap_algebraMap F)

end AlgebraicGeometry.Scheme

variable {R K : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K]
  [Algebra R K] [IsFractionRing R K] {V : WeierstrassCurve K}

namespace WeierstrassCurve

/-- **The function field of the projective model of an elliptic curve over a field has genus
one.** -/
lemma genus_functionField_projModel {k : Type u} [Field k] (W : WeierstrassCurve k) [W.IsElliptic] :
    genus k W.projModel.functionField = 1 :=
  (genus_eq_of_ringEquiv (RingEquiv.refl k) W.projModelFunctionFieldBaseAlgEquiv.toRingEquiv
    W.projModelFunctionFieldBaseAlgEquiv.commutes).symm.trans W.toAffine.genus_functionField

/-- **At good reduction, the geometric special fibre of the projective model of the integral model
is semistable** (LMFDB `g2c.semistable_reduction`): it is the projective model of the reduction over
an algebraic closure of the residue field, a smooth integral curve of genus one. -/
lemma HasGoodReduction.isSemistableOver_geometricSpecialFiber [IsMinimal R V]
    (h : V.HasGoodReduction R) :
    ((V.integralModel R).weierstrassModel R
      (V.baseChange_integralModel_eq R)).geometricSpecialFiber.IsSemistableOver
        (AlgebraicClosure (ResidueField R)) := by
  let f : R →+* AlgebraicClosure (ResidueField R) := algebraMap _ _
  let M : Model R K V.projModel V.projModelOver :=
    (V.integralModel R).weierstrassModel R (V.baseChange_integralModel_eq R)
  have : (V.integralModel R).IsElliptic := by
    rw [← smooth_projModelOver_iff, ← hasGoodReduction_iff_smooth_integralModel_projModelOver]
    exact h
  have : GeometricallyIntegral M.toBase :=
    inferInstanceAs (GeometricallyIntegral (V.integralModel R).projModelOver)
  have : AlgebraicGeometry.IsIntegral M.geometricSpecialFiber :=
    GeometricallyIntegral.geometrically_isIntegral _ _ _ (.of_hasPullback _ _)
  have : SmoothOfRelativeDimension 1 M.toBase :=
    inferInstanceAs (SmoothOfRelativeDimension 1 (V.integralModel R).projModelOver)
  let e : ((V.integralModel R).map f).projModel ≅ M.geometricSpecialFiber :=
    ((V.integralModel R).isPullback_projModelBaseChange f).isoPullback
  have : e.hom.IsOver (Spec (.of (AlgebraicClosure (ResidueField R)))) :=
    ⟨((V.integralModel R).isPullback_projModelBaseChange f).isoPullback_hom_snd⟩
  refine (M.geometricSpecialFiber.isSemistableOver_iff_of_smooth _).mpr fun Z ↦ ?_
  rw [componentGenus_eq_genus_functionField, ← genus_functionField_eq_of_iso _ e,
    genus_functionField_projModel]
  exact one_ne_zero

/-- **At good reduction, an elliptic curve has semistable reduction** (LMFDB
`g2c.semistable_reduction`): for a minimal equation over a discrete valuation ring with good
reduction, the projective model of the integral model is a proper smooth model whose geometric
special fibre is semistable. -/
lemma HasGoodReduction.hasSemistableReduction_weierstrassModel (h : V.HasGoodReduction R) :
    HasSemistableReduction R V.projModelOver := by
  have : IsMinimal R V := h.toIsMinimal
  exact ⟨_, isProper_weierstrassModel _ _, h.isSemistableOver_geometricSpecialFiber⟩

/-- **At good or multiplicative reduction, an elliptic curve has semistable reduction** (LMFDB
`g2c.semistable_reduction`, the easy direction of "the equivalent of semistable reduction for
elliptic curves"): the projective model of a minimal equation is a semistable model. -/
lemma hasSemistableReduction_weierstrassModel
    (h : V.HasGoodReduction R ∨ V.HasMultiplicativeReduction R) :
    HasSemistableReduction R V.projModelOver :=
  h.elim HasGoodReduction.hasSemistableReduction_weierstrassModel
    HasMultiplicativeReduction.hasSemistableReduction_weierstrassModel

end WeierstrassCurve
