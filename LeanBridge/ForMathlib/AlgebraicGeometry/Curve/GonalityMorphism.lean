import LeanBridge.ForMathlib.AlgebraicGeometry.Curve.Gonality
import LeanBridge.ForMathlib.AlgebraicGeometry.Curve.ProjectiveLineCurve
import TauCeti.AlgebraicGeometry.Birational.AlgHom
import TauCeti.AlgebraicGeometry.Morphisms.Finite.Flat.Degree
import TauCeti.AlgebraicGeometry.Scheme.DiscreteValuationStalk
import TauCeti.AlgebraicGeometry.Scheme.Regular.Scheme

/-!
# Gonality of a curve by morphisms to the projective line

The **gonality**, or **`k`-gonality**, of an integral algebraic curve `X` over a field `k`
(LMFDB `ag.gonality`) is the minimal degree of a dominant `k`-morphism `X → ℙ¹_k`. Here `ℙ¹_k` is
Tau Ceti's projective line `Proj k[X₀, X₁]` (`TauCeti.AlgebraicGeometry.projectiveLine`), and the
degree of a dominant morphism `f : X ⟶ Y` of integral schemes is, as in Hartshorne II.6, the degree
`[k(X) : f^* k(Y)]` of the function field of `X` over the image of the pullback of rational
functions `f^*`, which is `0` when this extension is infinite. A dominant morphism from an algebraic
curve to `ℙ¹_k` has finite degree, so the gonality is the least degree of a dominant `k`-morphism
of finite degree to `ℙ¹_k`, and `0` when there is none.

Pulling back the rational function `X₁ / X₀` of `ℙ¹_k` along a dominant `k`-morphism `f` gives a
rational function `t` on `X`, transcendental over `k`, with `f^* k(ℙ¹) = k(t)`, so `f` has degree
`[k(X) : k(t)]`. Conversely, when the local rings of `X` are valuation rings, a transcendental `t`
is the pullback of `X₁ / X₀` along a dominant `k`-morphism `X ⟶ ℙ¹_k`, by Tau Ceti's extension of
morphisms into proper schemes (`AlgebraicGeometry.Scheme.homOfFunctionFieldAlgHom`). So for a
normal curve the gonality is attained and is the minimum of `[k(X) : k(t)]` over the transcendental
`t ∈ k(X)`, LeanBridge's function-field gonality `AlgebraicGeometry.Scheme.gonality`. This covers
smooth curves, which are regular, hence normal, by Tau Ceti's
`TauCeti.AlgebraicGeometry.IsRegular.of_smooth` and `TauCeti.AlgebraicGeometry.IsRegular.isNormal`.

The knowl states this equivalence for every integral curve, which is wrong for curves that are not
normal: the nodal cubic `y² = x²(x + 1)` has function field `k(y / x)`, so the minimum of
`[k(X) : k(t)]` is `1`, but a morphism of degree one to `ℙ¹_k` would be a finite birational
morphism onto the normal curve `ℙ¹_k`, hence an isomorphism, so its gonality is `2`. That every
curve, normal or not, has a dominant morphism to `ℙ¹_k`, so that the minimal degree exists, is
proved in `GonalityNonNormal.lean` (`AlgebraicGeometry.Scheme.isLeast_morphismGonality`).

## Main definitions

* `AlgebraicGeometry.Scheme.Hom.functionFieldDegree`: the degree of a dominant morphism of
  integral schemes.
* `AlgebraicGeometry.Scheme.projectiveLineCoordinate`: the affine coordinate `X₁ / X₀` of the
  projective line, as a rational function.
* `AlgebraicGeometry.Scheme.morphismGonality` (LMFDB `ag.gonality`): the gonality of a curve, the
  minimal degree of a dominant morphism to the projective line.
* `AlgebraicGeometry.Scheme.toProjectiveLineOfTranscendental`: the dominant morphism to the
  projective line given by a transcendental rational function.

## Main results

* `AlgebraicGeometry.Scheme.Hom.finrank_eq_functionFieldDegree`: the degree of a finite flat
  morphism is Mathlib's rank `AlgebraicGeometry.Scheme.Hom.finrank` at every point.
* `AlgebraicGeometry.Scheme.functionFieldDegree_eq_finrank_adjoin`: a dominant `k`-morphism
  `X ⟶ ℙ¹_k` has degree `[k(X) : k(t)]`, for `t` the pullback of `X₁ / X₀`.
* `AlgebraicGeometry.Scheme.finiteDimensional_fieldRange_of_isAlgebraicCurveOver`: a dominant
  morphism from an algebraic curve to the projective line has finite degree.
* `AlgebraicGeometry.Scheme.morphismGonality_eq_gonality`: when the local rings are valuation
  rings, the gonality is the function-field gonality.
* `AlgebraicGeometry.Scheme.exists_functionFieldDegree_eq_morphismGonality`: the gonality is then
  attained.
* `AlgebraicGeometry.Scheme.morphismGonality_eq_gonality_of_isNormalScheme` and
  `AlgebraicGeometry.Scheme.morphismGonality_eq_gonality_of_smooth` (LMFDB `ag.gonality`): the
  gonality of a normal, for instance smooth, algebraic curve is the function-field gonality.

## References

* R. Hartshorne, *Algebraic Geometry*, GTM 52, Springer, 1977, Proposition I.6.8 and Section II.6.
-/

open CategoryTheory TauCeti AlgebraicGeometry projectiveLine

open scoped IntermediateField

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y] (f : X ⟶ Y) [IsDominant f]

/-- The **degree** of a dominant morphism `f : X ⟶ Y` of integral schemes: the degree
`[K(X) : f^* K(Y)]` of the function field of `X` over the image of the pullback of rational
functions `f^* : K(Y) → K(X)`, and `0` when this extension is infinite. For a finite flat `f`, it
is Mathlib's rank `Scheme.Hom.finrank f y` at every point `y` (Tau Ceti's
`AlgebraicGeometry.Scheme.Hom.finrank_eq_finrank_fieldRange_functionFieldMap`). -/
noncomputable def functionFieldDegree : ℕ :=
  Module.finrank f.functionFieldMap.hom.fieldRange X.functionField

/-- **The degree of a finite flat morphism is its rank** (LMFDB `ag.gonality`): for `f` finite and
flat, Mathlib's rank `f.finrank y` of `f` at any point `y` of `Y`
(`AlgebraicGeometry.Scheme.Hom.finrank`) is the degree `f.functionFieldDegree`, that of the function
field of `X` over the pullback of the function field of `Y`. -/
lemma finrank_eq_functionFieldDegree [IsFinite f] [Flat f] (y : Y) :
    f.finrank y = f.functionFieldDegree :=
  f.finrank_eq_finrank_fieldRange_functionFieldMap y

variable (K : Type u) [Field K] [X.Over (Spec (.of K))] [Y.Over (Spec (.of K))]
  [f.IsOver (Spec (.of K))]

lemma functionFieldDegree_eq_finrank :
    f.functionFieldDegree = Module.finrank (f.functionFieldAlgHom K).fieldRange X.functionField :=
  rfl

lemma finiteDimensional_fieldRange_functionFieldMap_iff :
    FiniteDimensional f.functionFieldMap.hom.fieldRange X.functionField ↔
      FiniteDimensional (f.functionFieldAlgHom K).fieldRange X.functionField :=
  Iff.rfl

end AlgebraicGeometry.Scheme.Hom

namespace AlgebraicGeometry.Scheme

variable {K : Type u} [Field K] {X : Scheme.{u}} [X.Over (Spec (.of K))] [IsIntegral X]

variable (K) in
/-- The **affine coordinate** `X₁ / X₀` of the projective line `ℙ¹_K`, as a rational function: the
preimage of `X` under Tau Ceti's identification `projectiveLine.functionFieldEquiv` of the
function field of `ℙ¹_K` with `K(X)`. -/
noncomputable def projectiveLineCoordinate : (projectiveLine K).functionField :=
  (functionFieldEquiv K).symm RatFunc.X

variable (K) in
lemma adjoin_projectiveLineCoordinate : K⟮projectiveLineCoordinate K⟯ = ⊤ := by
  have h : K⟮(functionFieldEquiv K).symm.toAlgHom RatFunc.X⟯ =
      IntermediateField.map (functionFieldEquiv K).symm.toAlgHom ⊤ := by
    rw [← RatFunc.adjoin_X, IntermediateField.adjoin_map, Set.image_singleton]
  rwa [← AlgHom.fieldRange_eq_map, AlgEquiv.fieldRange_eq_top] at h

variable (K) in
lemma transcendental_projectiveLineCoordinate : Transcendental K (projectiveLineCoordinate K) := by
  refine fun h ↦ RatFunc.transcendental_X (K := K) ?_
  simpa [projectiveLineCoordinate] using h.algHom (functionFieldEquiv K).toAlgHom

variable (f : X ⟶ projectiveLine K) [f.IsOver (Spec (.of K))] [IsDominant f]

lemma fieldRange_functionFieldAlgHom_projectiveLine :
    (f.functionFieldAlgHom K).fieldRange = K⟮f.functionFieldMap (projectiveLineCoordinate K)⟯ := by
  rw [AlgHom.fieldRange_eq_map, ← adjoin_projectiveLineCoordinate,
    IntermediateField.adjoin_map, Set.image_singleton, Hom.functionFieldAlgHom_apply]

lemma transcendental_functionFieldMap_projectiveLineCoordinate :
    Transcendental K (f.functionFieldMap (projectiveLineCoordinate K)) :=
  (not_congr (isAlgebraic_algHom_iff (f.functionFieldAlgHom K)
    (f.functionFieldAlgHom K).injective)).mpr (transcendental_projectiveLineCoordinate K)

/-- **The degree of a morphism to the projective line**: a dominant `K`-morphism `f : X ⟶ ℙ¹_K`
has degree `[K(X) : K(t)]`, for `t` the pullback of the rational function `X₁ / X₀` along `f`. -/
lemma functionFieldDegree_eq_finrank_adjoin : f.functionFieldDegree =
    Module.finrank K⟮f.functionFieldMap (projectiveLineCoordinate K)⟯ X.functionField := by
  rw [f.functionFieldDegree_eq_finrank K, fieldRange_functionFieldAlgHom_projectiveLine]

lemma finiteDimensional_fieldRange_iff :
    FiniteDimensional f.functionFieldMap.hom.fieldRange X.functionField ↔
      FiniteDimensional K⟮f.functionFieldMap (projectiveLineCoordinate K)⟯ X.functionField := by
  rw [f.finiteDimensional_fieldRange_functionFieldMap_iff K,
    fieldRange_functionFieldAlgHom_projectiveLine]

variable (K X) in
/-- The **gonality**, or **`K`-gonality** (LMFDB `ag.gonality`), of an integral curve `X` over `K`:
the minimal degree of a dominant `K`-morphism `X ⟶ ℙ¹_K`, among those of finite degree (all of
them when `X` is an algebraic curve), and `0` when there is none. That there is one for every curve,
normal or not, is proved in `GonalityNonNormal.lean`
(`AlgebraicGeometry.Scheme.exists_isDominant_toProjectiveLine`). -/
noncomputable def morphismGonality : ℕ :=
  sInf {n | ∃ (f : X ⟶ projectiveLine K) (_ : f.IsOver (Spec (.of K))) (_ : IsDominant f),
    FiniteDimensional f.functionFieldMap.hom.fieldRange X.functionField ∧ f.functionFieldDegree = n}

section Transcendental

variable (hX : ∀ x : X, ValuationRing (X.presheaf.stalk x)) {t : X.functionField}
  (ht : Transcendental K t)

/-- The dominant `K`-morphism `X ⟶ ℙ¹_K` of a rational function `t` transcendental over `K`, on a
scheme whose local rings are valuation rings: the morphism whose pullback of the rational function
`X₁ / X₀` is `t`. -/
noncomputable abbrev toProjectiveLineOfTranscendental : X ⟶ projectiveLine K :=
  homOfFunctionFieldAlgHom hX
    ((K⟮t⟯.val.comp (RatFunc.algEquivOfTranscendental t ht).toAlgHom).comp
      (functionFieldEquiv K).toAlgHom)

lemma functionFieldMap_toProjectiveLineOfTranscendental :
    (toProjectiveLineOfTranscendental hX ht).functionFieldMap (projectiveLineCoordinate K) = t := by
  simp [projectiveLineCoordinate]

lemma functionFieldDegree_toProjectiveLineOfTranscendental :
    (toProjectiveLineOfTranscendental hX ht).functionFieldDegree =
      Module.finrank K⟮t⟯ X.functionField := by
  rw [functionFieldDegree_eq_finrank_adjoin, functionFieldMap_toProjectiveLineOfTranscendental]

end Transcendental

/-- **The gonality by morphisms is the function-field gonality** when the local rings are
valuation rings: the degrees of the dominant `K`-morphisms `X ⟶ ℙ¹_K` of finite degree are the
degrees `[K(X) : K(t)]` of the finite extensions `K(X) / K(t)` with `t` transcendental. -/
lemma morphismGonality_eq_gonality (hX : ∀ x : X, ValuationRing (X.presheaf.stalk x)) :
    X.morphismGonality K = X.gonality K := by
  refine congrArg sInf (Set.ext fun n ↦ ⟨?_, ?_⟩)
  · rintro ⟨f, _, _, hfin, rfl⟩
    exact ⟨_, transcendental_functionFieldMap_projectiveLineCoordinate f,
      (finiteDimensional_fieldRange_iff f).mp hfin, (functionFieldDegree_eq_finrank_adjoin f).symm⟩
  · rintro ⟨t, ht, hfin, rfl⟩
    refine ⟨toProjectiveLineOfTranscendental hX ht, inferInstance, inferInstance,
      (finiteDimensional_fieldRange_iff _).mpr ?_,
      functionFieldDegree_toProjectiveLineOfTranscendental hX ht⟩
    rwa [functionFieldMap_toProjectiveLineOfTranscendental]

/-- **The gonality is attained** when the local rings are valuation rings and the function field
is an algebraic function field of one variable: some dominant `K`-morphism `X ⟶ ℙ¹_K` has degree
the gonality. -/
lemma exists_functionFieldDegree_eq_morphismGonality
    (hX : ∀ x : X, ValuationRing (X.presheaf.stalk x)) (hF : IsFunctionField K X.functionField) :
    ∃ (f : X ⟶ projectiveLine K) (_ : f.IsOver (Spec (.of K))) (_ : IsDominant f),
      f.functionFieldDegree = X.morphismGonality K := by
  rcases hF.exists_finrank_eq_gonality with ⟨t, ht, -, heq⟩
  exact ⟨toProjectiveLineOfTranscendental hX ht, inferInstance, inferInstance,
    (functionFieldDegree_toProjectiveLineOfTranscendental hX ht).trans
      (heq.trans (morphismGonality_eq_gonality hX).symm)⟩

lemma morphismGonality_pos (hX : ∀ x : X, ValuationRing (X.presheaf.stalk x))
    (hF : IsFunctionField K X.functionField) : 0 < X.morphismGonality K :=
  hF.gonality_pos.trans_eq (morphismGonality_eq_gonality hX).symm

variable (K) in
lemma valuationRing_stalk_of_isNormalScheme [X.IsAlgebraicCurveOver K] [IsNormalScheme X] (x : X) :
    ValuationRing (X.presheaf.stalk x) := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of K))
  have : ∀ y : CodimensionOnePoint X, IsDiscreteValuationRing (X.presheaf.stalk (y : X)) :=
    fun y ↦ IsNormalScheme.isDiscreteValuationRing_stalk y.1 y.2
  exact Scheme.valuationRing_stalk_of_topologicalKrullDim_le_one
    (IsAlgebraicCurveOver.topologicalKrullDim_eq_one K).le x

variable [X.IsAlgebraicCurveOver K]

/-- **A dominant morphism from a curve to the projective line has finite degree**: for a dominant
`K`-morphism `f : X ⟶ ℙ¹_K` from an algebraic curve, `K(X)` is finite over `f^* K(ℙ¹)`. -/
lemma finiteDimensional_fieldRange_of_isAlgebraicCurveOver :
    FiniteDimensional f.functionFieldMap.hom.fieldRange X.functionField := by
  have hF : IsFunctionField K X.functionField := IsAlgebraicCurveOver.isFunctionField
  exact (finiteDimensional_fieldRange_iff f).mpr
    (hF.finiteDimensional_adjoin (transcendental_functionFieldMap_projectiveLineCoordinate f))

/-- **The gonality of a normal curve** (LMFDB `ag.gonality`): for a normal algebraic curve `X` over
`K`, the minimal degree of a dominant `K`-morphism `X ⟶ ℙ¹_K` is the minimum of `[K(X) : K(t)]`
over the rational functions `t ∈ K(X)` transcendental over `K`. -/
lemma morphismGonality_eq_gonality_of_isNormalScheme [IsNormalScheme X] :
    X.morphismGonality K = X.gonality K :=
  morphismGonality_eq_gonality (valuationRing_stalk_of_isNormalScheme K)

/-- **The gonality of a smooth curve** (LMFDB `ag.gonality`): for a smooth algebraic curve `X` over
`K`, the minimal degree of a dominant `K`-morphism `X ⟶ ℙ¹_K` is the minimum of `[K(X) : K(t)]`
over the rational functions `t ∈ K(X)` transcendental over `K`. -/
lemma morphismGonality_eq_gonality_of_smooth [Smooth (X ↘ Spec (.of K))] :
    X.morphismGonality K = X.gonality K := by
  have : IsRegular X := .of_smooth (X ↘ Spec (.of K))
  exact morphismGonality_eq_gonality_of_isNormalScheme

end AlgebraicGeometry.Scheme
