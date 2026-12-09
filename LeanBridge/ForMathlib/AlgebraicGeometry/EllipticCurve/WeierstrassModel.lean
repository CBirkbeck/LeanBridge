import LeanBridge.ForMathlib.AlgebraicGeometry.Curve.GonalityBaseChange
import LeanBridge.ForMathlib.AlgebraicGeometry.EllipticCurve.EllipticScheme
import LeanBridge.ForMathlib.AlgebraicGeometry.EllipticCurve.GenusOneCurve
import TauCeti.AlgebraicGeometry.Curves.Restrict
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Place
import TauCeti.FieldTheory.FunctionField.Elliptic.Weierstrass.Model

/-!
# Every elliptic curve has a Weierstrass model

LMFDB `ec` defines an elliptic curve over a field `k` as a smooth projective curve `E` of genus one
with a `k`-rational point `O` (`AlgebraicGeometry.Scheme.IsEllipticCurve`), and adds that the most
commonly used model is a Weierstrass model, a smooth plane cubic with `O` as its unique point at
infinity. This file proves that every elliptic curve has one, over every field `k`
(`AlgebraicGeometry.Scheme.IsEllipticCurve.isWeierstrassEllipticCurve`): `E` is isomorphic over `k`
to the projective model of a Weierstrass curve `W` over `k` with `Δ ≠ 0`, by an isomorphism carrying
`O` to the point at infinity `[0 : 1 : 0]`. With the converse, that a smooth Weierstrass model with
its point at infinity is an elliptic curve, the elliptic curves are exactly LeanBridge's Weierstrass
elliptic curves (`AlgebraicGeometry.Scheme.isEllipticCurve_iff_isWeierstrassEllipticCurve`).

The proof is Silverman's (III.3.1) in the language of function fields. The point `O` is a place `P`
of degree one of the function field `k(E)`, which has genus one and exact constants `k`. By
Riemann–Roch there are Weierstrass coordinates `x` and `y` at `P`
(`TauCeti.Place.exists_isWeierstrassCoordinates_of_genus_eq_one`): functions with pole divisors `2P`
and `3P` that generate `k(E)` and satisfy the equation of a Weierstrass curve `W`. So `k(E)` is the
function field of `W`. Once `W` is elliptic, both `E` and the projective model of `W` are regular
proper curves, so isomorphic over `k` (`AlgebraicGeometry.Scheme.isoOfFunctionFieldAlgEquiv`), and
the isomorphism carries `O` to the point at infinity, as `P` is the place at infinity of `k(W)`.

That `W` is elliptic needs care over an imperfect field, where a singular point of `W` need not be
rational. The base change of `E` to an algebraic closure `k̄` is smooth, its function field
`k(E) · k̄` has genus one, and the pullbacks of `x` and `y` generate it and satisfy the equation of
`W`. So they are Weierstrass coordinates for `W` over `k̄` at a place of degree one
(`TauCeti.Place.exists_isWeierstrassCoordinates_of_equation`), `W` is elliptic over the perfect
field `k̄` (`TauCeti.Place.IsWeierstrassCoordinates.isElliptic`), hence over `k`
(`AlgebraicGeometry.Scheme.isElliptic_of_isWeierstrassCoordinates`).

## Main results

* `AlgebraicGeometry.Scheme.adjoin_functionFieldMap_eq_top_of_isPullback`: generators of the
  function field of an integral scheme generate the function field of its base change.
* `AlgebraicGeometry.Scheme.isElliptic_of_isWeierstrassCoordinates`: over every field, Weierstrass
  coordinates at a place of degree one on a smooth proper curve of nonzero genus lie on an elliptic
  curve.
* `AlgebraicGeometry.Scheme.IsEllipticCurve.isWeierstrassEllipticCurve` (LMFDB `ec`): every elliptic
  curve is isomorphic to a smooth Weierstrass model, with `O` at infinity.
* `AlgebraicGeometry.Scheme.isEllipticCurve_iff_isWeierstrassEllipticCurve` (LMFDB `ec`): the
  elliptic curves are exactly the Weierstrass elliptic curves.

## References

* J. H. Silverman, *The Arithmetic of Elliptic Curves*, 2nd ed., GTM 106, Springer, 2009,
  Proposition III.3.1.
* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., GTM 254, Springer, 2009,
  Section 6.1.
-/

open CategoryTheory Limits TauCeti AlgebraicGeometry Scheme

open scoped IntermediateField

-- The function field of the projective model of a Weierstrass curve has two algebra structures over
-- the base field: `Scheme.functionFieldBaseAlgebra`, from the structure morphism, and Tau Ceti's
-- `WeierstrassCurve.projModelFunctionFieldAlgebra`, from the affine function field. They agree
-- (`WeierstrassCurve.projModelFunctionFieldEquiv_baseRingToFunctionField`) but not definitionally.
-- Like Tau Ceti's files on the projective model, this file uses the first one throughout. No
-- statement here is about the function field of a projective model.
attribute [local instance high] Scheme.functionFieldBaseAlgebra

universe u

variable {k K L : Type u} [Field k] [Field K] [Field L] [Algebra K L] {E X P : Scheme.{u}}
  [E.Over (Spec (.of k))] [X.Over (Spec (.of K))] [P.Over (Spec (.of L))] [IsIntegral X]
  [IsIntegral P] {g : P ⟶ X} {x y : X.functionField} {O : Spec (.of k) ⟶ E}

namespace AlgebraicGeometry.Scheme

/-- **Generators of a function field generate it after base change**: if `x` and `y` generate the
function field `K(X)` of an integral scheme `X` over `K`, then their pullbacks generate the function
field `L(P)` of the base change `P = X ×_K Spec L` over `L`, which is the compositum `K(X) · L`. -/
lemma adjoin_functionFieldMap_eq_top_of_isPullback [IsDominant g] (H : IsPullback g
    (P ↘ Spec (.of L)) (X ↘ Spec (.of K)) (Spec.map (CommRingCat.ofHom (algebraMap K L))))
    (hxy : K⟮x, y⟯ = ⊤) : L⟮g.functionFieldMap x, g.functionFieldMap y⟯ = ⊤ := by
  let _ : Algebra X.functionField P.functionField := g.functionFieldMap.hom.toAlgebra
  let T : IntermediateField L P.functionField := L⟮g.functionFieldMap x, g.functionFieldMap y⟯
  -- the rational functions on `X` whose pullbacks lie in `T` form an intermediate field of
  -- `K(X) / K` containing `x` and `y`, hence all of `K(X)`
  let S : IntermediateField K X.functionField :=
    (T.toSubfield.comap g.functionFieldMap.hom).toIntermediateField fun c ↦ by
      have hc : algebraMap L P.functionField (algebraMap K L c) ∈ T := T.algebraMap_mem _
      rw [← functionFieldMap_algebraMap_of_isPullback H c] at hc
      exact hc
  have hx : g.functionFieldMap x ∈ T := IntermediateField.subset_adjoin L _ (Set.mem_insert _ _)
  have hy : g.functionFieldMap y ∈ T :=
    IntermediateField.subset_adjoin L _ (Set.mem_insert_of_mem _ rfl)
  have hS : ⊤ ≤ S := hxy ▸ IntermediateField.adjoin_le_iff.mpr (Set.pair_subset hx hy)
  -- so `T` contains the compositum `K(X) · L`, which is all of `L(P)`
  have h : constantCompositum X.functionField L P.functionField ≤
      T.toSubfield.toIntermediateField fun _ ↦ hS IntermediateField.mem_top :=
    (constantCompositum_le_iff _ _ _).mpr T.algebraMap_mem
  exact eq_top_iff.mpr fun _ _ ↦
    ((constantCompositum_eq_top_of_isPullback H).symm.le.trans h) IntermediateField.mem_top

/-- **Weierstrass coordinates on a smooth curve of nonzero genus lie on an elliptic curve**, over
every field `K`. Let `X` be a smooth proper algebraic curve over `K` whose function field has
nonzero genus, and `P = X ×_K Spec L` its base change to an algebraic extension `L` of `K` that is
perfect. If `x` and `y` are Weierstrass coordinates for `W` at a place of degree one of `K(X)`, then
`W` is elliptic: their pullbacks generate `L(P)`, which has the genus of `K(X)`, and satisfy the
equation of `W`, so they are Weierstrass coordinates for `W` over `L` at a place of degree one, and
`TauCeti.Place.IsWeierstrassCoordinates.isElliptic` applies over the perfect field `L`. -/
lemma isElliptic_of_isWeierstrassCoordinates [Algebra.IsAlgebraic K L] [PerfectField L]
    [X.IsAlgebraicCurveOver K] [IsProper (X ↘ Spec (.of K))] [Smooth (X ↘ Spec (.of K))]
    [P.IsAlgebraicCurveOver L] (H : IsPullback g (P ↘ Spec (.of L)) (X ↘ Spec (.of K))
      (Spec.map (CommRingCat.ofHom (algebraMap K L)))) {Q : Place K X.functionField}
    (hQ : Q.degree = 1) {W : WeierstrassCurve K} (h : Q.IsWeierstrassCoordinates W x y)
    (hg : TauCeti.genus K X.functionField ≠ 0) : W.IsElliptic := by
  have : IsDominant g := isDominant_of_isPullback H
  have hF : IsFunctionField K X.functionField := IsAlgebraicCurveOver.isFunctionField
  have : SmoothOfRelativeDimension 1 (X ↘ Spec (.of K)) :=
    smoothOfRelativeDimension_one_of_isFunctionField hF
  -- the pullbacks of `x` and `y` satisfy the equation of `W` in `L(P)`
  have hφ : (algebraMap L P.functionField).comp (algebraMap K L) =
      g.functionFieldMap.hom.comp (algebraMap K X.functionField) :=
    RingHom.ext fun c ↦ (functionFieldMap_algebraMap_of_isPullback H c).symm
  have hW : (W.baseChange L).baseChange P.functionField =
      (W.baseChange X.functionField).map g.functionFieldMap.hom :=
    congrArg W.map hφ
  have heq : ((W.baseChange L).baseChange P.functionField).toAffine.Equation
      (g.functionFieldMap x) (g.functionFieldMap y) :=
    hW ▸ h.equation.map g.functionFieldMap.hom
  -- and generate `L(P)`, so they are Weierstrass coordinates for `W` over `L`
  rcases Place.exists_isWeierstrassCoordinates_of_equation heq
    (transcendental_functionFieldMap_of_isPullback H h.transcendental_x)
    (adjoin_functionFieldMap_eq_top_of_isPullback H (h.adjoin_eq_top hF hQ)) with ⟨Q', hQ', h'⟩
  -- so `W` is elliptic over the perfect field `L`, as `L(P)` has the genus of `K(X)`
  have hu : IsUnit (W.baseChange L).Δ := (h'.isElliptic IsAlgebraicCurveOver.isFunctionField hQ'
    ((genus_functionField_eq_of_isPullback H).trans_ne hg)).isUnit
  rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, isUnit_iff_ne_zero, map_ne_zero] at hu
  exact ⟨hu.isUnit⟩

/-- **Every elliptic curve is a Weierstrass elliptic curve** (LMFDB `ec`: "the most commonly used
model for elliptic curves is a Weierstrass model: a smooth plane cubic with the point `O` as the
unique point at infinity"), over every field `k`: an elliptic curve `E` over `k` with base point `O`
is isomorphic over `k` to the projective model of a Weierstrass curve `W` over `k` with `Δ ≠ 0`, by
an isomorphism carrying `O` to the point at infinity `[0 : 1 : 0]` (Silverman III.3.1). -/
lemma IsEllipticCurve.isWeierstrassEllipticCurve (h : IsEllipticCurve O) :
    IsWeierstrassEllipticCurve (E ↘ Spec (.of k)) O := by
  have : E.IsAlgebraicCurveOver k := h.isAlgebraicCurveOver
  have : Smooth (E ↘ Spec (.of k)) := h.smooth
  have : E.IsProjectiveOver k := h.isProjectiveOver
  have (y : CodimensionOnePoint E) : IsDiscreteValuationRing (E.presheaf.stalk y.1) :=
    isDiscreteValuationRing_stalk_of_smooth k y
  have hF : IsFunctionField k E.functionField := IsAlgebraicCurveOver.isFunctionField
  have : SmoothOfRelativeDimension 1 (E ↘ Spec (.of k)) :=
    smoothOfRelativeDimension_one_of_isFunctionField hF
  -- `O` is a place `P` of degree one of `k(E)`, which has genus one
  let o : CodimensionOnePoint E :=
    ⟨O (IsLocalRing.closedPoint k), IsCurveOver.coheight_section_eq_one k h.comp_over⟩
  have hP : (E.toPlace (k := k) o.1).degree = 1 :=
    (E.toPlace_degree_eq_residueDegree o.1).trans (residueDegree_eq_one_of_section h.comp_over _)
  have hg : TauCeti.genus k E.functionField = 1 := by
    rw [← E.genus_eq_genus_functionField_of_smooth, genus_def, h.finrank_cohomology_eq_one]
  -- Weierstrass coordinates at `P`, for an elliptic Weierstrass curve `W`, generate `k(E)`
  rcases Place.exists_isWeierstrassCoordinates_of_genus_eq_one hF
    isIntegrallyClosedIn_functionField_of_geometricallyIntegral hg hP with ⟨W, x, y, hW⟩
  -- the base change `E_k̄` is named, as LeanBridge's instances on it are stated for that name
  have : W.IsElliptic := isElliptic_of_isWeierstrassCoordinates
    (P := (E.geometricBaseChange k).left) (isPullback_geometricBaseChange k E) hP hW
    (hg.trans_ne one_ne_zero)
  have hxy : k⟮x, y⟯ = ⊤ := hW.adjoin_eq_top hF hP
  -- so `k(E)` is the function field of the projective model of `W`, with `P` at infinity
  let e : W.projModel.functionField ≃ₐ[k] E.functionField :=
    W.projModelFunctionFieldBaseAlgEquiv.trans
      (W.toAffine.functionFieldEquivOfAdjoinEqTop hW.equation hW.transcendental_x hxy)
  have he (z : W.projModel.functionField) : (E.toPlace (k := k) o.1).valuation (e z) =
      W.toAffine.infinityPlace (W.projModelFunctionFieldEquiv z) := by
    rw [← WeierstrassCurve.projModelFunctionFieldBaseAlgEquiv_apply, ← Place.valuation_infinity,
      ← hW.map_symm_functionFieldEquivOfAdjoinEqTop hxy, Place.valuation_map, AlgEquiv.symm_symm]
    rfl
  -- hence `E` is isomorphic over `k` to the projective model of `W`
  have hX : ∀ p : E, ValuationRing (E.presheaf.stalk p) := IsCurveOver.valuationRing_stalk k E
  have hY : ∀ p : W.projModel, ValuationRing (W.projModel.presheaf.stalk p) :=
    IsCurveOver.valuationRing_stalk k W.projModel
  refine ⟨W, inferInstance, isoOfFunctionFieldAlgEquiv hX hY e, CategoryTheory.comp_over _ _, ?_⟩
  rw [isoOfFunctionFieldAlgEquiv_hom]
  -- and the isomorphism carries `O` to the point at infinity, whose place is that of `P`
  have key : homOfFunctionFieldAlgHom hX e.toAlgHom o.1 =
      W.projModelZero (IsLocalRing.closedPoint k) := by
    rw [← WeierstrassCurve.coe_projModelZeroPoint]
    refine (RegularProperCurveCat.hom_apply_eq_iff_isEquiv_comap
      (⟨homOfFunctionFieldAlgHom hX e.toAlgHom⟩ : RegularProperCurveCat.of E ⟶ W.projModelCurve) o
      W.projModelZeroPoint).mpr ?_
    rw [functionFieldAlgHom_homOfFunctionFieldAlgHom,
      WeierstrassCurve.valuation_toPlace_projModelZeroPoint]
    exact fun r s ↦ iff_of_eq (congrArg₂ (· ≤ ·) (he r) (he s))
  have h₁ : (O ≫ homOfFunctionFieldAlgHom hX e.toAlgHom) ≫ (W.projModel ↘ Spec (.of k)) = 𝟙 _ := by
    rw [Category.assoc, CategoryTheory.comp_over, h.comp_over]
  rw [← Category.id_comp (O ≫ _), ← Category.id_comp W.projModelZero,
    comp_eq_comp_iff_of_section h₁ W.projModelZero_projModelOver (𝟙 _) (IsLocalRing.closedPoint k),
    Hom.comp_apply]
  exact key

/-- **The elliptic curves are exactly the Weierstrass elliptic curves** (LMFDB `ec`): over every
field `k`, a scheme `E` over `Spec k` with a point `O` is an elliptic curve exactly when it is
isomorphic over `k` to the projective model of a Weierstrass curve with nonzero discriminant, by an
isomorphism carrying `O` to the point at infinity. -/
lemma isEllipticCurve_iff_isWeierstrassEllipticCurve :
    IsEllipticCurve O ↔ IsWeierstrassEllipticCurve (E ↘ Spec (.of k)) O :=
  ⟨IsEllipticCurve.isWeierstrassEllipticCurve, fun ⟨W, _, φ, hφ, hO⟩ ↦
    W.isEllipticCurve_projModelZero.of_iso φ hφ hO⟩

end AlgebraicGeometry.Scheme
