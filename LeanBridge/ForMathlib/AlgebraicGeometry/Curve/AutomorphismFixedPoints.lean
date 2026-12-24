import LeanBridge.ForMathlib.AlgebraicGeometry.Curve.CyclicTrigonalProjectiveLine

/-!
# Automorphisms, quotients and fixed points of proper regular curves

For a proper regular curve `C` over a field `k`, such as a smooth projective curve, Tau Ceti's
anti-equivalence between regular proper curves and algebraic function fields identifies the
automorphisms of `C` as a scheme over `k` with the `k`-automorphisms of its function field `k(C)`,
an automorphism acting on `k(C)` by pulling back rational functions along its inverse. Under it:

* every quotient curve `C / H` (LMFDB `ag.quotient_curve`, LeanBridge's
  `AlgebraicGeometry.Scheme.IsQuotientCurve`) by a finite group `H` of automorphisms has function
  field isomorphic to the fixed field `k(C)^H`, hence the genus of `k(C)^H`;
* the closed points of `C` are its codimension-one points, which correspond to the places of `k(C)`
  (Tau Ceti's `TauCeti.AlgebraicGeometry.CodimensionOnePoint.equivPlace`), so that the closed points
  of `C` fixed by an automorphism correspond to the places of `k(C)` fixed by its action.

## Main definitions

* `LeanBridge.autMulEquivAlgEquiv`: the automorphisms of a proper regular algebraic curve over `k`
  are the `k`-automorphisms of its function field.

## Main results

* `LeanBridge.genus_functionField_eq_of_isQuotientCurve`: a quotient curve `C / H` has the genus of
  the fixed field `k(C)^H`.
* `LeanBridge.encard_setOfPred_isClosed_and_left_apply_eq`: an automorphism of `C` has as many fixed
  closed points as its action on `k(C)` has fixed places.

## References

* R. Hartshorne, *Algebraic Geometry*, GTM 52, Springer, 1977, Section I.6.
-/

open CategoryTheory TauCeti AlgebraicGeometry Scheme RegularProperCurveCat IntermediateField
  MulAction

namespace LeanBridge

universe u

variable {k : Type u} [Field k] {X : RegularProperCurveCat k} {C : Over (Spec (.of k))}
  [C.left.IsAlgebraicCurveOver k] [IsProper (C.left ↘ Spec (.of k))]
  [∀ y : CodimensionOnePoint C.left, IsDiscreteValuationRing (C.left.presheaf.stalk y.1)]

lemma coheight_eq_one_iff_isClosed {x : X.toScheme} : Order.coheight x = 1 ↔ IsClosed {x} := by
  refine ⟨isClosed_singleton_of_forall_coheight_le_one_of_coheight_eq_one
    (IsCurveOver.coheight_le_one (k := k)), fun hx ↦ ?_⟩
  rw [Scheme.coheight_eq_one_iff_ne_genericPoint (IsCurveOver.topologicalKrullDim_eq_one k).le]
  rintro rfl
  rcases Place.nonempty (IsCurveOver.isFunctionField (k := k) (X := X.toScheme)) with ⟨P⟩
  rcases CodimensionOnePoint.toPlace_surjective (IsCurveOver.valuativeCriterion_existence k _)
    (IsCurveOver.coheight_le_one (k := k)) P with ⟨y, -⟩
  exact (Scheme.coheight_eq_one_iff_ne_genericPoint
    (IsCurveOver.topologicalKrullDim_eq_one k).le).mp y.2
      ((genericPoint_specializes y.1).mem_closed hx rfl)

lemma smul_toPlace_eq_toPlace_iff (σ : Aut X) (y : CodimensionOnePoint X.toScheme) :
    autToAlgEquiv σ • X.toScheme.toPlace (k := k) y.1 = X.toScheme.toPlace y.1 ↔
      σ.asIso.hom.hom y.1 = y.1 := by
  have hy : σ.asIso.hom.hom y.1 ≠ genericPoint X.toScheme := fun h ↦ by
    have h₁ : σ.asIso.inv.hom (σ.asIso.hom.hom y.1) = y.1 := inv_hom_apply_hom_hom_apply σ y.1
    rw [h, σ.asIso.inv.hom.genericPoint_eq_of_isDominant] at h₁
    exact (Scheme.coheight_eq_one_iff_ne_genericPoint
      (IsCurveOver.topologicalKrullDim_eq_one k).le).mp y.2 h₁.symm
  have : X.toScheme.IsSeparated := .of_isSeparated (X.toScheme ↘ Spec (.of k))
  have : IsDiscreteValuationRing (X.toScheme.presheaf.stalk (σ.asIso.hom.hom y.1)) :=
    isDiscreteValuationRing_stalk_of_ne_genericPoint hy
  have hσ : autToAlgEquiv σ • X.toScheme.toPlace (k := k) y.1 =
      X.toScheme.toPlace (σ.asIso.hom.hom y.1) :=
    (toPlace_hom_hom_apply σ y.1).symm
  rw [hσ, toPlace_eq_iff]

lemma encard_setOfPred_isClosed_and_hom_apply_eq (σ : Aut X) :
    {x : X.toScheme | IsClosed {x} ∧ σ.asIso.hom.hom x = x}.encard =
      (fixedBy (Place k X.toScheme.functionField) (autToAlgEquiv σ)).encard := by
  have : X.toScheme.IsSeparated := .of_isSeparated (X.toScheme ↘ Spec (.of k))
  let e : CodimensionOnePoint X.toScheme ≃ Place k X.toScheme.functionField :=
    CodimensionOnePoint.equivPlace (IsCurveOver.valuativeCriterion_existence k _)
      (IsCurveOver.coheight_le_one (k := k))
  have h₁ : {x : X.toScheme | IsClosed {x} ∧ σ.asIso.hom.hom x = x} =
      Subtype.val '' {y : CodimensionOnePoint X.toScheme | σ.asIso.hom.hom y.1 = y.1} := by
    ext x
    refine ⟨fun hx ↦ ⟨⟨x, coheight_eq_one_iff_isClosed.mpr hx.1⟩, hx.2, rfl⟩, ?_⟩
    rintro ⟨y, hy, rfl⟩
    exact ⟨coheight_eq_one_iff_isClosed.mp y.2, hy⟩
  have h₂ : fixedBy (Place k X.toScheme.functionField) (autToAlgEquiv σ) =
      e '' {y : CodimensionOnePoint X.toScheme | σ.asIso.hom.hom y.1 = y.1} := by
    ext P
    refine ⟨fun hP ↦ ?_, ?_⟩
    · rcases e.surjective P with ⟨y, rfl⟩
      exact ⟨y, (smul_toPlace_eq_toPlace_iff σ y).mp hP, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact (smul_toPlace_eq_toPlace_iff σ y).mpr hy
  rw [h₁, h₂, Subtype.val_injective.encard_image, e.injective.encard_image]

/-- The **automorphisms of a proper regular algebraic curve** `C` over `k`, such as a smooth
projective curve, as a scheme over `k` (LMFDB `g2c.aut_grp`) are the `k`-automorphisms of its
function field `k(C)`, through Tau Ceti's anti-equivalence between regular proper curves and
algebraic function fields: an automorphism `σ` acts on `k(C)` by pulling back rational functions
along `σ⁻¹`. -/
noncomputable def autMulEquivAlgEquiv :
    Aut C ≃* (C.left.functionField ≃ₐ[k] C.left.functionField) :=
  (autMulEquivToOver (X := of C.left)).symm.trans <| .ofBijective (autToAlgEquiv (X := of C.left))
    ⟨autToAlgEquiv_injective, fun e ↦ ⟨autOfAlgEquiv (X := of C.left) e,
      autToAlgEquiv_autOfAlgEquiv (X := of C.left) e⟩⟩

lemma autMulEquivAlgEquiv_autMulEquivToOver (σ : Aut (of C.left)) :
    autMulEquivAlgEquiv (C := C) (autMulEquivToOver σ) = autToAlgEquiv σ :=
  congrArg autToAlgEquiv (autMulEquivToOver.symm_apply_apply σ)

/-- **An automorphism fixes as many closed points as places of the function field**: for a proper
regular algebraic curve `C` over `k`, such as a smooth projective curve, the closed points of `C`
fixed by an automorphism `σ` correspond to the places of `k(C)` fixed by the action of `σ` on
`k(C)`, through the bijection between the closed points of `C` and the places of `k(C)`, so that
there are as many of each, finitely or infinitely many. -/
lemma encard_setOfPred_isClosed_and_left_apply_eq (σ : Aut C) :
    {x : C.left | IsClosed {x} ∧ σ.asIso.hom.left x = x}.encard =
      (fixedBy (Place k C.left.functionField) (autMulEquivAlgEquiv σ)).encard := by
  rcases (autMulEquivToOver (X := of C.left)).surjective σ with ⟨τ, rfl⟩
  rw [autMulEquivAlgEquiv_autMulEquivToOver]
  exact encard_setOfPred_isClosed_and_hom_apply_eq τ

lemma ncard_setOfPred_isClosed_and_left_apply_eq (σ : Aut C) :
    {x : C.left | IsClosed {x} ∧ σ.asIso.hom.left x = x}.ncard =
      (fixedBy (Place k C.left.functionField) (autMulEquivAlgEquiv σ)).ncard :=
  congrArg ENat.toNat (encard_setOfPred_isClosed_and_left_apply_eq σ)

lemma genus_functionField_eq_of_iso {Y Y' : Over (Spec (.of k))} [IsIntegral Y.left]
    [IsIntegral Y'.left] (e : Y ≅ Y') :
    genus k Y.left.functionField = genus k Y'.left.functionField := by
  let f : Y.left ≅ Y'.left := (Over.forget _).mapIso e
  have : f.hom.IsOver (Spec (.of k)) := ⟨Over.w e.hom⟩
  exact genus_eq_of_ringEquiv (RingEquiv.refl k)
    (asIso f.hom.functionFieldMap).commRingCatIsoToRingEquiv (f.hom.functionFieldMap_algebraMap k)

/-- **A quotient curve has the genus of the fixed field**: for a proper regular algebraic curve `C`
over `k`, such as a smooth projective curve, and a finite group `H` of automorphisms of `C`, every
quotient curve `C / H` (LMFDB `ag.quotient_curve`) has the genus of the fixed field `k(C)^H` of the
action of `H` on the function field `k(C)`. -/
lemma genus_functionField_eq_of_isQuotientCurve {H : Subgroup (Aut C)} {Y : Over (Spec (.of k))}
    [IsIntegral Y.left] {π : C ⟶ Y} (hπ : IsQuotientCurve H π) : genus k Y.left.functionField =
      genus k (fixedField (H.map (autMulEquivAlgEquiv (C := C)).toMonoidHom)) := by
  have : Finite H := hπ.finite
  let H' : Subgroup (Aut ((toOver k).obj (of C.left))) := H
  have : Finite H' := ‹Finite H›
  have : IsIntegral ((toOver k).obj (quotient (H'.comap ((toOver k).mapAut (of C.left))))).left :=
    inferInstanceAs (IsIntegral (quotient (H'.comap ((toOver k).mapAut (of C.left)))).toScheme)
  have hH : functionFieldSubgroup (H'.comap ((toOver k).mapAut (of C.left))) =
      H.map (autMulEquivAlgEquiv (C := C)).toMonoidHom := by
    ext g
    refine ⟨fun ⟨τ, hτ, hg⟩ ↦ ⟨_, hτ, (autMulEquivAlgEquiv_autMulEquivToOver τ).trans hg⟩,
      fun ⟨σ, hσ, hg⟩ ↦ ⟨(autMulEquivToOver (X := of C.left)).symm σ, ?_, hg⟩⟩
    rwa [← (autMulEquivToOver (X := of C.left)).apply_symm_apply σ] at hσ
  rw [← genus_functionField_eq_of_iso ((isQuotientCurve_toQuotient_of_isProper H).uniqueUpToIso hπ),
    ← hH]
  exact genus_quotient (H'.comap ((toOver k).mapAut (of C.left)))

end LeanBridge
