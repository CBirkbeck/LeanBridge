import LeanBridge.ForMathlib.AlgebraicGeometry.Curve.Analytification.RiemannExistence
import LeanBridge.ForMathlib.Analysis.Complex.RiemannSurface.CompactRiemannSurface
import TauCeti.AlgebraicGeometry.Curves.TwoChartModel.AntiEquivalence

/-!
# Compact Riemann surfaces are smooth projective curves

A dominant morphism `f : C ⟶ D` over `ℂ` of smooth projective curves induces a nonconstant
holomorphic map `C(ℂ) → D(ℂ)` of their Riemann surfaces, `x ↦ f ∘ x`, and the pullback of rational
functions along `f` is the pullback of meromorphic functions along this map. So `C ↦ C(ℂ)` is a
functor from regular projective curves over `ℂ` (regular and smooth are the same over `ℂ`) to
compact Riemann surfaces which, composed with the functor `X ↦ M(X)`, is the anti-equivalence
`C ↦ ℂ(C)` of Tau Ceti between curves and function fields. Since `X ↦ M(X)` is fully faithful, and
essentially surjective because every function field is the field of meromorphic functions of a
compact Riemann surface, the functor `C ↦ C(ℂ)` is an equivalence of categories (LMFDB
`ag.riemann_surface`): every compact Riemann surface is biholomorphic to `C(ℂ)` for a smooth
projective curve `C`, unique up to isomorphism, and the nonconstant holomorphic maps `C(ℂ) → D(ℂ)`
are the maps of the dominant morphisms `C ⟶ D`.

## Main definitions

* `AlgebraicGeometry.Scheme.toRegularProjectiveCurveCat`: a smooth projective curve over `ℂ` as a
  regular projective curve.
* `AlgebraicGeometry.Scheme.Hom.analytification`: the holomorphic map `C(ℂ) → D(ℂ)` of a dominant
  morphism.
* `CompactRiemannSurface.analytificationFunctor`: the functor `C ↦ C(ℂ)`.
* `CompactRiemannSurface.analytificationEquivalence`: the equivalence between regular projective
  curves over `ℂ` and compact Riemann surfaces (LMFDB `ag.riemann_surface`).
* `CompactRiemannSurface.curve`: a smooth projective curve whose Riemann surface is a given compact
  Riemann surface, and `CompactRiemannSurface.diffeomorphAnalytification` the biholomorphism.

## Main results

* `AlgebraicGeometry.Scheme.eventually_rationalValue_functionFieldMap`: the pullback `f^* r` takes
  at all but finitely many complex points `x` the value of `r` at `f(x)`.
* `AlgebraicGeometry.Scheme.comap_meromorphicFunctionHom`: pulling back rational and meromorphic
  functions agree.
* `CompactRiemannSurface.nonempty_diffeomorph_iff`: two curves are isomorphic if and only if their
  Riemann surfaces are biholomorphic.
* The instances `CompactRiemannSurface.functionFieldFunctor.IsEquivalence` and
  `CompactRiemannSurface.analytificationFunctor.IsEquivalence`.

## References

* O. Forster, *Lectures on Riemann Surfaces*, GTM 81, Springer, 1981, §8 and §14.
* R. Hartshorne, *Algebraic Geometry*, GTM 52, Springer, 1977, Appendix B, §1.
-/

open CategoryTheory Filter IsLocalRing Opposite TauCeti AlgebraicGeometry RiemannSurface
  SchemePointTopology Topology

open scoped ContDiff Manifold

namespace AlgebraicGeometry.Scheme

/-- **A smooth projective curve is a regular projective curve** (LMFDB `ag.riemann_surface`): an
integral scheme projective and smooth of relative dimension one over `ℂ`, as an object of the source
`RegularProjectiveCurveCat ℂ` of the analytification equivalence. -/
def toRegularProjectiveCurveCat (C : Scheme.{0}) [C.Over (Spec (.of ℂ))] [IsIntegral C]
    [C.IsProjectiveOver ℂ] [SmoothOfRelativeDimension 1 (C ↘ Spec (.of ℂ))] :
    RegularProjectiveCurveCat ℂ where
  toScheme := C
  topologicalKrullDim_eq_one := (IsCurveOver.of_smooth ℂ C).topologicalKrullDim_eq_one
  isDiscreteValuationRing_stalk :=
    have : Smooth (C ↘ Spec (.of ℂ)) := SmoothOfRelativeDimension.smooth 1 _
    isDiscreteValuationRing_stalk_of_smooth ℂ

variable {C D : Scheme.{0}} [C.Over (Spec (.of ℂ))] [D.Over (Spec (.of ℂ))] [IsIntegral C]
  [IsIntegral D] [IsProper (C ↘ Spec (.of ℂ))] [IsProper (D ↘ Spec (.of ℂ))]
  [SmoothOfRelativeDimension 1 (C ↘ Spec (.of ℂ))] [SmoothOfRelativeDimension 1 (D ↘ Spec (.of ℂ))]
  (f : C ⟶ D) [f.IsOver (Spec (.of ℂ))] [IsDominant f]

private lemma exists_map_ne : ∃ x x' : C.Analytification,
    map f (comp_over f (Spec (.of ℂ))) x ≠ map f (comp_over f (Spec (.of ℂ))) x' := by
  by_contra! h
  rcases (inferInstance : Nonempty C.Analytification) with ⟨x₀⟩
  rcases (IsCurveOver.of_smooth ℂ D).isFunctionField.exists_transcendental with ⟨t, ht⟩
  have key (s : D.functionField)
      (hs : ∃ a : D.presheaf.stalk ((map f (comp_over f (Spec (.of ℂ))) x₀).val (closedPoint ℂ)),
        algebraMap _ D.functionField a = s) : ∃ c : ℂ, s = algebraMap ℂ D.functionField c := by
    refine ⟨x₀.val.rationalValue (f.functionFieldMap s), f.functionFieldMap.hom.injective <|
      (eq_algebraMap_of_eventually_rationalValue_eq (q := x₀) (.of_forall fun y ↦ ?_)).trans
        (f.functionFieldMap_algebraMap ℂ _).symm⟩
    have hy : y.val ≫ f = x₀.val ≫ f := congrArg Subtype.val (h y x₀)
    rw [y.val.rationalValue_functionFieldMap f (hy ▸ hs),
      x₀.val.rationalValue_functionFieldMap f hs, hy]
  rcases ValuationRing.isInteger_or_isInteger
    (D.presheaf.stalk ((map f (comp_over f (Spec (.of ℂ))) x₀).val (closedPoint ℂ))) t with
    ht' | ht'
  · rcases key t ht' with ⟨c, rfl⟩
    exact ht (isAlgebraic_algebraMap c)
  · rcases key t⁻¹ ht' with ⟨c, hc⟩
    rw [← inv_inv t, hc, ← map_inv₀] at ht
    exact ht (isAlgebraic_algebraMap c⁻¹)

/-- **The holomorphic map of a morphism of curves** (LMFDB `ag.riemann_surface`): a dominant
morphism `f : C ⟶ D` over `ℂ` of smooth proper curves, as a nonconstant holomorphic map
`C(ℂ) → D(ℂ)` with finite fibres. -/
noncomputable def Hom.analytification : FiniteHolomorphicMap C.Analytification D.Analytification :=
  .ofMDifferentiable (mdifferentiable_map f (comp_over f (Spec (.of ℂ)))) (exists_map_ne f)

@[simp]
lemma Hom.coe_analytification : ⇑f.analytification = map f (comp_over f (Spec (.of ℂ))) :=
  rfl

/-- **The values of a pullback**: the pullback `f^* r` of a rational function takes at all but
finitely many complex points `x` the value of `r` at `f(x)`. -/
lemma eventually_rationalValue_functionFieldMap (r : D.functionField) :
    ∀ᶠ x : C.Analytification in cofinite,
      x.val.rationalValue (f.functionFieldMap r) = (f.analytification x).val.rationalValue r :=
  ((Tendsto.cofinite_of_finite_preimage_singleton f.analytification.finite_fiber).eventually
    (eventually_exists_algebraMap_eq r)).mono fun x hx ↦ x.val.rationalValue_functionFieldMap f hx

/-- **Pulling back rational and meromorphic functions agree** (LMFDB `ag.riemann_surface`): the
meromorphic function given by the pullback `f^* r` of a rational function is the pullback of the
meromorphic function given by `r` along the holomorphic map of `f`. -/
lemma comap_meromorphicFunctionHom (r : D.functionField) :
    MeromorphicFunction.comap f.analytification f.analytification.holomorphic
      f.analytification.nonconstant (D.meromorphicFunctionHom r) =
        C.meromorphicFunctionHom (f.functionFieldMap r) := by
  refine MeromorphicFunction.eq_of_eventuallyEq_finitePart fun x ↦ ?_
  have : T1Space C.Analytification := 𝓘(ℂ).t1Space _
  have hne : ∀ᶠ y in 𝓝[≠] x, f.analytification y ≠ f.analytification x := by
    filter_upwards [nhdsWithin_le_nhds <| ((f.analytification.finite_fiber
      (f.analytification x)).sdiff (t := {x})).isClosed.isOpen_compl.mem_nhds (by simp),
      self_mem_nhdsWithin] with y hy hyx
    exact fun h ↦ hy ⟨h, hyx⟩
  have ht : Tendsto f.analytification (𝓝[≠] x) (𝓝[≠] (f.analytification x)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (f.analytification.holomorphic.continuous.continuousAt.mono_left nhdsWithin_le_nhds) hne
  filter_upwards [ht.eventually (finitePart_meromorphicFunctionHom_eventuallyEq r _),
    finitePart_meromorphicFunctionHom_eventuallyEq (f.functionFieldMap r) x,
    (eventually_rationalValue_functionFieldMap f r).filter_mono (nhdsNE_le_cofinite x)] with
    y h₁ h₂ h₃
  rw [MeromorphicFunction.finitePart_comap, Function.comp_apply, h₁, h₂, h₃]

instance (X : RegularProjectiveCurveCat ℂ) :
    SmoothOfRelativeDimension 1 (X.toScheme ↘ Spec (.of ℂ)) :=
  IsCurveOver.smoothOfRelativeDimension_one_of_perfectField ℂ X.toScheme

end AlgebraicGeometry.Scheme

namespace CompactRiemannSurface

/-- **The analytification functor** (LMFDB `ag.riemann_surface`): the functor from regular, that is
smooth, projective curves over `ℂ` to compact Riemann surfaces that sends `C` to `C(ℂ)` and a
dominant morphism to its map on complex points. It is an equivalence of categories. -/
@[simps obj]
noncomputable def analytificationFunctor :
    RegularProjectiveCurveCat ℂ ⥤ CompactRiemannSurface.{0} where
  obj C := .of C.toScheme.Analytification
  map f := ⟨f.hom.hom.analytification⟩
  map_id _ := hom_ext <| FiniteHolomorphicMap.ext fun x ↦ Subtype.ext (Category.comp_id x.val)
  map_comp f g := hom_ext <| FiniteHolomorphicMap.ext fun x ↦
    Subtype.ext (Category.assoc x.val f.hom.hom g.hom.hom).symm

@[simp]
lemma analytificationFunctor_map_hom {C D : RegularProjectiveCurveCat ℂ} (f : C ⟶ D) :
    (analytificationFunctor.map f).hom = f.hom.hom.analytification :=
  rfl

/-- **The field of meromorphic functions on `C(ℂ)` is the function field of `C`, naturally in `C`**
(LMFDB `ag.riemann_surface`). -/
noncomputable def analytificationFunctorCompFunctionFieldFunctorIso :
    analytificationFunctor ⋙ functionFieldFunctor ≅
      (RegularProjectiveCurveCat.equivFunctionFieldCat ℂ).functor :=
  NatIso.ofComponents (fun C ↦ (FunctionFieldCat.isoMk C.toScheme.meromorphicFunctionEquiv).op)
    fun f ↦ unop_injective <| FunctionFieldCat.hom_ext <| AlgHom.ext fun r ↦ by
      exact Scheme.comap_meromorphicFunctionHom f.hom.hom r

instance : functionFieldFunctor.EssSurj where
  mem_essImage F := ⟨.of F.unop.isFunctionField.riemannSurface,
    ⟨(FunctionFieldCat.isoMk F.unop.isFunctionField.meromorphicFunctionEquiv.symm).op⟩⟩

instance : functionFieldFunctor.IsEquivalence where

instance : analytificationFunctor.IsEquivalence :=
  have : (analytificationFunctor ⋙ functionFieldFunctor).IsEquivalence :=
    Functor.isEquivalence_of_iso analytificationFunctorCompFunctionFieldFunctorIso.symm
  Functor.isEquivalence_of_comp_right _ functionFieldFunctor

/-- **Compact Riemann surfaces are smooth projective curves** (LMFDB `ag.riemann_surface`): the
analytification functor `C ↦ C(ℂ)` is an equivalence from the category of regular, that is smooth,
projective curves over `ℂ`, with the dominant morphisms, to the category of compact Riemann
surfaces, with the nonconstant holomorphic maps. -/
noncomputable def analytificationEquivalence :
    RegularProjectiveCurveCat ℂ ≌ CompactRiemannSurface.{0} :=
  analytificationFunctor.asEquivalence

/-- **The smooth projective curve of a compact Riemann surface** (LMFDB `ag.riemann_surface`): a
regular projective curve `X.curve` over `ℂ` whose Riemann surface is biholomorphic to `X`. -/
noncomputable def curve (X : CompactRiemannSurface.{0}) : RegularProjectiveCurveCat ℂ :=
  analytificationFunctor.objPreimage X

/-- **Every compact Riemann surface is the Riemann surface of a smooth projective curve** (LMFDB
`ag.riemann_surface`): a biholomorphism from `X` to the complex points of `X.curve`. -/
noncomputable def diffeomorphAnalytification (X : CompactRiemannSurface.{0}) :
    X ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ X.curve.toScheme.Analytification :=
  isoEquivDiffeomorph (analytificationFunctor.objObjPreimageIso X).symm

/-- **Curves are isomorphic exactly when their Riemann surfaces are** (LMFDB `ag.riemann_surface`):
two regular projective curves `C` and `D` over `ℂ` are isomorphic if and only if `C(ℂ)` and `D(ℂ)`
are biholomorphic. -/
lemma nonempty_diffeomorph_iff {C D : RegularProjectiveCurveCat ℂ} :
    Nonempty (C.toScheme.Analytification ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ D.toScheme.Analytification) ↔
      Nonempty (C ≅ D) :=
  (analytificationEquivalence.fullyFaithfulFunctor.isoEquiv.trans
    isoEquivDiffeomorph).nonempty_congr.symm

end CompactRiemannSurface
