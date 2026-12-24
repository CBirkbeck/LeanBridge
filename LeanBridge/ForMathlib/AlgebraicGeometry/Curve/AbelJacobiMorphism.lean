import LeanBridge.ForMathlib.AlgebraicGeometry.Curve.RationalPointsGenusOne
import LeanBridge.ForMathlib.AlgebraicGeometry.Curve.RationalPointsGenusZero
import TauCeti.AlgebraicGeometry.PicardFunctor.Abel.Finite
import TauCeti.AlgebraicGeometry.PicardFunctor.GenusZero

/-!
# The Abel–Jacobi morphism into a Jacobian

Let `X` be a smooth proper geometrically connected curve over a field `K` with a rational point
`x₀`, and let `J` be a Jacobian of `X` (`TauCeti.AlgebraicGeometry.AbelianVariety.IsJacobian`, LMFDB
`ag.jacobian`): an abelian variety over `K` with a morphism `φ` of presheaves of groups from the
degree-zero relative Picard functor `Pic⁰_{X/K} : T ↦ Pic⁰(X_T) / Pic(T)` to the functor of points
of `J`, bijective at every `T` over which `X` has a point. This file constructs the Abel–Jacobi
morphism `X ⟶ J` of the knowl's second paragraph ("A choice of rational point on `X` determines a
morphism `X → J` called an Abel–Jacobi map; it is an embedding if and only if `g ≥ 1`"). It proves
the "only if" of the embedding, and of its "if" that the morphism is universally injective and
finite; `AbelJacobiEmbedding.lean` proves the "if".

As `X` has a point over every `T` (the base change of `x₀`), `φ` identifies `Pic⁰_{X/K}` with the
functor of points of `J`, which is an fppf sheaf. So `Pic⁰_{X/K}` is an fppf sheaf, it agrees with
its fppf sheafification
(`AlgebraicGeometry.Scheme.relativePicardDegreeZeroToFppfSheafOfMul_app_bijective_of_isJacobian`),
and `J` represents Tau Ceti's degree-zero relative Picard fppf sheaf
(`AlgebraicGeometry.Scheme.relativePicardDegreeZeroFppfSheafRepresentableBy`), sending the point of
`J` that `φ` attaches to a class to the image of the class in the sheaf
(`AlgebraicGeometry.Scheme.relativePicardDegreeZeroFppfSheafRepresentableBy_homEquiv_down`). The
Abel–Jacobi morphism `AlgebraicGeometry.Scheme.abelJacobiMorphism` is then Tau Ceti's represented
Abel–Jacobi morphism `TauCeti.AlgebraicGeometry.abelJacobi`: it sends a `T`-point `x` of `X` to the
image under `φ` of the class of `𝒪(Γₓ - x₀_T)`, and on rational points it is the Abel–Jacobi map
`AlgebraicGeometry.Scheme.abelJacobiRationalPoint` of `RationalPointsGenusOne.lean`.

When `dim_K H¹(X, 𝒪_X) ≥ 1`, every field-valued fibre of `X` has positive genus
(`AlgebraicGeometry.Scheme.nontrivial_cohomology_pullback_of_finrank_pos`), so the morphism is
universally injective and finite by Tau Ceti's
`TauCeti.AlgebraicGeometry.universallyInjective_abelJacobi` and
`TauCeti.AlgebraicGeometry.isFinite_abelJacobi`. It is therefore a closed immersion if and only if
it is a monomorphism, which `AbelJacobiEmbedding.lean` proves from its injectivity on tangent
vectors (`AbelJacobiTangent.lean`). When `dim_K H¹(X, 𝒪_X) = 0`, `Pic⁰_{X/K}(K)` is trivial
(`AlgebraicGeometry.Scheme.subsingleton_relativePicardDegreeZeroFunctor_obj_of_genus_eq_zero`) and
`X ≅ ℙ¹_K` has two distinct rational points with the same image: the morphism is neither a
monomorphism, nor a closed immersion, nor an isomorphism, and the Abel–Jacobi map is not injective
on rational points.

Of "an isomorphism if and only if `g = 1`", only the case `g = 0` of the "only if" is formalised;
the rest needs the dimension of the Jacobian (the embedding, which the "if" also needs, is in
`AbelJacobiEmbedding.lean`; on rational points, bijectivity in genus one is
`AlgebraicGeometry.Scheme.abelJacobiRationalPoint_bijective`). The existence of the Jacobian is not
formalised either: no curve is shown here to have one, so no example meets the hypothesis `hφ` of
the morphism, the bijectivity of `φ`.

## Main definitions

* `AlgebraicGeometry.Scheme.relativePicardDegreeZeroIsoPoints`: the isomorphism `Pic⁰_{X/K} ≅ J(-)`
  of presheaves of sets given by `φ`.
* `AlgebraicGeometry.Scheme.relativePicardDegreeZeroFppfSheafRepresentableBy`: `J` represents the
  degree-zero relative Picard fppf sheaf of `X`.
* `AlgebraicGeometry.Scheme.abelJacobiMorphism` (LMFDB `ag.jacobian`): the Abel–Jacobi morphism
  `X ⟶ J` over `K`.

## Main results

* `AlgebraicGeometry.Scheme.isSheaf_relativePicardDegreeZeroAddPresheaf_of_isJacobian`: with a
  rational point and a Jacobian, `Pic⁰_{X/K}` is an fppf sheaf.
* `AlgebraicGeometry.Scheme.comp_abelJacobiMorphism` and
  `AlgebraicGeometry.Scheme.abelJacobiRationalPoint_eq_comp` (LMFDB `ag.jacobian`): the morphism on
  `T`-points, and on rational points.
* `AlgebraicGeometry.Scheme.universallyInjective_abelJacobiMorphism`,
  `AlgebraicGeometry.Scheme.isFinite_abelJacobiMorphism`,
  `AlgebraicGeometry.Scheme.isClosedImmersion_abelJacobiMorphism_iff_mono` and
  `AlgebraicGeometry.Scheme.abelJacobiRationalPoint_injective` (LMFDB `ag.jacobian`): in positive
  genus.
* `AlgebraicGeometry.Scheme.nontrivial_rationalPoints_of_genus_eq_zero`,
  `AlgebraicGeometry.Scheme.abelJacobiRationalPoint_not_injective`,
  `AlgebraicGeometry.Scheme.not_mono_abelJacobiMorphism`,
  `AlgebraicGeometry.Scheme.not_isClosedImmersion_abelJacobiMorphism` and
  `AlgebraicGeometry.Scheme.not_isIso_abelJacobiMorphism` (LMFDB `ag.jacobian`): in genus zero.

## References

* J. S. Milne, *Jacobian varieties*, in *Arithmetic Geometry* (G. Cornell, J. H. Silverman, eds.),
  Springer, 1986, Sections 1 and 2.
-/

open CategoryTheory Limits Opposite MonoidalCategory CartesianMonoidalCategory Function TauCeti
  AlgebraicGeometry Scheme

open Module (finrank)

universe u

namespace AlgebraicGeometry.Scheme

variable {K : Type u} [Field K] {X : Scheme.{u}} [X.Over (Spec (.of K))]
  [IsProper (X ↘ Spec (.of K))] [SmoothOfRelativeDimension 1 (X ↘ Spec (.of K))]
  [GeometricallyConnected (X ↘ Spec (.of K))] {J : AbelianVariety K}
  (φ : relativePicardDegreeZeroFunctor (X ↘ Spec (.of K)) ⋙ forget₂ CommGrpCat GrpCat ⟶
    yonedaGrpObj J.toOver ⋙ GrpCat.uliftFunctor.{u + 1})
  (x₀ : 𝟙_ (Over (Spec (.of K))) ⟶ X.asOver (Spec (.of K)))
  (hφ : ∀ T : Over (Spec (.of K)), Nonempty (T ⟶ X.asOver (Spec (.of K))) →
    Function.Bijective (φ.app (op T)))

/-- The isomorphism of presheaves of sets on schemes over `K` from the degree-zero relative Picard
functor `T ↦ Pic⁰(X_T) / Pic(T)` of a curve `X` with a rational point `x₀` to the functor of points
of an abelian variety `J`, given by a morphism `φ` of presheaves of groups that is bijective at
every `T` over which `X` has a point, as for a Jacobian. -/
noncomputable def relativePicardDegreeZeroIsoPoints :
    relativePicardDegreeZeroFunctor (X ↘ Spec (.of K)) ⋙ CategoryTheory.forget CommGrpCat ≅
      yoneda.obj J.toOver ⋙ uliftFunctor.{u + 1} :=
  NatIso.ofComponents (fun T ↦ (Equiv.ofBijective _ (hφ T.unop ⟨toUnit T.unop ≫ x₀⟩)).toIso)
    fun g ↦ by
      ext c
      exact ConcreteCategory.congr_hom (φ.naturality g) c

/-- **The degree-zero Picard functor of a curve with a Jacobian is an fppf sheaf.** The degree-zero
relative Picard presheaf `T ↦ Pic⁰(X_T) / Pic(T)` of a curve `X` with a rational point and a
Jacobian is an fppf sheaf: it is isomorphic to the functor of points of the Jacobian. -/
lemma isSheaf_relativePicardDegreeZeroAddPresheaf_of_isJacobian
    (hX : Nonempty (𝟙_ (Over (Spec (.of K))) ⟶ X.asOver (Spec (.of K)))) (hJ : J.IsJacobian X) :
    Presheaf.IsSheaf (fppfTopology.over (Spec (.of K)))
      (relativePicardDegreeZeroAddPresheaf (X ↘ Spec (.of K))) := by
  rcases hX with ⟨x⟩
  rcases hJ with ⟨ψ, hψ⟩
  exact Presheaf.isSheaf_comp_of_isSheaf _ _ commGroupAddCommGroupEquivalence.functor <|
    (Presheaf.isSheaf_iff_isSheaf_forget _ _ (CategoryTheory.forget CommGrpCat)).mpr <|
      (Presheaf.isSheaf_of_iso_iff (relativePicardDegreeZeroIsoPoints ψ x hψ)).mpr
        ((fppfTopology.over (Spec (.of K))).uliftYoneda.obj J.toOver).property

/-- The map from the degree-zero relative Picard presheaf of a curve with a rational point and a
Jacobian to its fppf sheafification is bijective at every scheme `T` over `K`. -/
lemma relativePicardDegreeZeroToFppfSheafOfMul_app_bijective_of_isJacobian
    (hX : Nonempty (𝟙_ (Over (Spec (.of K))) ⟶ X.asOver (Spec (.of K)))) (hJ : J.IsJacobian X)
    (T : (Over (Spec (.of K)))ᵒᵖ) :
    Function.Bijective ((relativePicardDegreeZeroToFppfSheafOfMul (X ↘ Spec (.of K))).app T) := by
  have : IsIso (toSheafify (fppfTopology.over (Spec (.of K)))
      (relativePicardDegreeZeroAddPresheaf (X ↘ Spec (.of K)))) :=
    isIso_toSheafify _ (isSheaf_relativePicardDegreeZeroAddPresheaf_of_isJacobian hX hJ)
  have : IsIso (relativePicardDegreeZeroToFppfSheaf (X ↘ Spec (.of K))) := by
    rw [relativePicardDegreeZeroToFppfSheaf_eq]
    infer_instance
  exact (ConcreteCategory.bijective_of_isIso
    ((relativePicardDegreeZeroToFppfSheaf (X ↘ Spec (.of K))).app T)).comp Additive.ofMul.bijective

/-- **A Jacobian represents the degree-zero relative Picard fppf sheaf.** If a curve `X` over `K`
has a rational point `x₀` and `φ` is bijective at every `T` over which `X` has a point, as for a
Jacobian `J` of `X`, then `J` represents the fppf sheafification of `T ↦ Pic⁰(X_T) / Pic(T)`, Tau
Ceti's `TauCeti.AlgebraicGeometry.relativePicardDegreeZeroFppfSheaf`. -/
noncomputable def relativePicardDegreeZeroFppfSheafRepresentableBy :
    ((relativePicardDegreeZeroFppfSheaf (X ↘ Spec (.of K))).obj ⋙
      CategoryTheory.forget AddCommGrpCat).RepresentableBy J.toOver :=
  (Functor.representableByUliftFunctorEquiv.symm (.yoneda J.toOver)).ofIso <|
    (relativePicardDegreeZeroIsoPoints φ x₀ hφ).symm ≪≫ NatIso.ofComponents
      (fun T ↦ (Equiv.ofBijective _
        (relativePicardDegreeZeroToFppfSheafOfMul_app_bijective_of_isJacobian ⟨x₀⟩ ⟨φ, hφ⟩
          T)).toIso) fun g ↦ (relativePicardDegreeZeroToFppfSheafOfMul _).naturality g

/-- The representation of the degree-zero relative Picard fppf sheaf by `J` sends the `T`-point of
`J` that `φ` attaches to a class `c` of `Pic⁰(X_T) / Pic(T)` to the image of `c` in the sheaf. -/
lemma relativePicardDegreeZeroFppfSheafRepresentableBy_homEquiv_down {T : Over (Spec (.of K))}
    (c : (relativePicardDegreeZeroFunctor (X ↘ Spec (.of K))).obj (op T)) :
    (relativePicardDegreeZeroFppfSheafRepresentableBy φ x₀ hφ).homEquiv (φ.app (op T) c).down =
      (relativePicardDegreeZeroToFppfSheafOfMul (X ↘ Spec (.of K))).app (op T) c :=
  congrArg ((relativePicardDegreeZeroToFppfSheafOfMul (X ↘ Spec (.of K))).app (op T))
    (Equiv.ofBijective_symm_apply_apply _ _ c)

/-- The **Abel–Jacobi morphism** `X ⟶ J` over `K` of a curve `X` with a rational point `x₀` into a
Jacobian `J` (LMFDB `ag.jacobian`): Tau Ceti's represented Abel–Jacobi morphism
`TauCeti.AlgebraicGeometry.abelJacobi`, for the representation of the degree-zero relative Picard
fppf sheaf by `J` through `φ`. -/
noncomputable def abelJacobiMorphism : X.asOver (Spec (.of K)) ⟶ J.toOver :=
  abelJacobi (X ↘ Spec (.of K)) x₀.w (relativePicardDegreeZeroFppfSheafRepresentableBy φ x₀ hφ)

/-- **The Abel–Jacobi morphism on `T`-points** (LMFDB `ag.jacobian`): it sends a `T`-point `x` of
`X` to the image under `φ` of the class of `𝒪(Γₓ - x₀_T)` in `Pic⁰(X_T) / Pic(T)`, the value at `T`
of Tau Ceti's `TauCeti.AlgebraicGeometry.abelJacobiMapToPicZero`. -/
lemma comp_abelJacobiMorphism {T : Over (Spec (.of K))} (x : T ⟶ X.asOver (Spec (.of K))) : x ≫
    abelJacobiMorphism φ x₀ hφ = (φ.app (op T) ((abelJacobiMapToPicZero (X ↘ Spec (.of K)) x₀.w ≫
      (relativePicardDegreeZeroSubfunctorIsoFunctor _).hom).app (op T) (ULift.up x))).down := by
  apply (relativePicardDegreeZeroFppfSheafRepresentableBy φ x₀ hφ).homEquiv.injective
  rw [relativePicardDegreeZeroFppfSheafRepresentableBy_homEquiv_down]
  refine (homEquiv_comp_abelJacobi (X ↘ Spec (.of K)) x₀.w _ x).trans ?_
  rw [abelJacobiMapToPicZeroFppf_eq (X ↘ Spec (.of K)) x₀.w]
  rfl

/-- **The Abel–Jacobi map on rational points is the Abel–Jacobi morphism** (LMFDB `ag.jacobian`):
the map `AlgebraicGeometry.Scheme.abelJacobiRationalPoint φ x₀ : X(K) → J(K)` is composition with
`AlgebraicGeometry.Scheme.abelJacobiMorphism φ x₀ hφ`. -/
lemma abelJacobiRationalPoint_eq_comp (x : 𝟙_ (Over (Spec (.of K))) ⟶ X.asOver (Spec (.of K))) :
    abelJacobiRationalPoint φ x₀ x = x ≫ abelJacobiMorphism φ x₀ hφ :=
  (comp_abelJacobiMorphism φ x₀ hφ x).symm

/-- Every field-valued fibre of a smooth proper geometrically connected curve of positive genus has
positive genus: the genus does not change under extension of the base field. -/
lemma nontrivial_cohomology_pullback_of_finrank_pos
    (hg : 0 < finrank K (Modules.Cohomology (InvertibleSheaf.trivial X).obj 1)) {L : Type u}
    [Field L] (ξ : Spec (.of L) ⟶ Spec (.of K)) : Nontrivial
      (Modules.Cohomology (InvertibleSheaf.trivial (pullback ξ (X ↘ Spec (.of K)))).obj 1) := by
  rw [← Spec.map_preimage ξ]
  let _ : Algebra K L := (Spec.preimage ξ).hom.toAlgebra
  let _ : (pullback (Spec.map (Spec.preimage ξ)) (X ↘ Spec (.of K))).Over (Spec (.of L)) :=
    ⟨pullback.fst _ _⟩
  have : ConnectedSpace X :=
    GeometricallyConnected.connectedSpace_of_subsingleton (X ↘ Spec (.of K))
  exact Module.nontrivial_of_finrank_pos <|
    (finrank_cohomology_one_trivial_eq_of_isPullback_of_smooth
      (IsPullback.of_hasPullback _ _).flip).trans_gt hg

/-- **The Abel–Jacobi morphism of a curve of positive genus is universally injective** (LMFDB
`ag.jacobian`): if `dim_K H¹(X, 𝒪_X) ≥ 1`, then `X ⟶ J` is injective on points with values in every
field. -/
lemma universallyInjective_abelJacobiMorphism
    (hg : 0 < finrank K (Modules.Cohomology (InvertibleSheaf.trivial X).obj 1)) :
    UniversallyInjective (abelJacobiMorphism φ x₀ hφ).left :=
  universallyInjective_abelJacobi (X ↘ Spec (.of K)) x₀.w _ fun _ _ ξ ↦
    nontrivial_cohomology_pullback_of_finrank_pos hg ξ

/-- **The Abel–Jacobi morphism of a curve of positive genus is finite** (LMFDB `ag.jacobian`): it is
universally injective and proper, `J` being proper over `K`. -/
lemma isFinite_abelJacobiMorphism
    (hg : 0 < finrank K (Modules.Cohomology (InvertibleSheaf.trivial X).obj 1)) :
    IsFinite (abelJacobiMorphism φ x₀ hφ).left :=
  isFinite_abelJacobi (X ↘ Spec (.of K)) x₀.w _ fun _ _ ξ ↦
    nontrivial_cohomology_pullback_of_finrank_pos hg ξ

/-- **In positive genus the Abel–Jacobi morphism is a closed immersion if and only if it is a
monomorphism** (LMFDB `ag.jacobian`): it is finite, and a finite monomorphism of schemes is a closed
immersion. -/
lemma isClosedImmersion_abelJacobiMorphism_iff_mono
    (hg : 0 < finrank K (Modules.Cohomology (InvertibleSheaf.trivial X).obj 1)) :
    IsClosedImmersion (abelJacobiMorphism φ x₀ hφ).left ↔ Mono (abelJacobiMorphism φ x₀ hφ).left :=
  (IsClosedImmersion.iff_isFinite_and_mono _).trans
    (and_iff_right (isFinite_abelJacobiMorphism φ x₀ hφ hg))

/-- **The Abel–Jacobi map of a curve of positive genus is injective on rational points** (LMFDB
`ag.jacobian`): if `dim_K H¹(X, 𝒪_X) ≥ 1` and `φ` is injective at `Spec K`, as for a Jacobian, then
`AlgebraicGeometry.Scheme.abelJacobiRationalPoint φ x₀ : X(K) → J(K)` is injective. -/
lemma abelJacobiRationalPoint_injective
    (hg : 0 < finrank K (Modules.Cohomology (InvertibleSheaf.trivial X).obj 1))
    (hφ' : Function.Injective (φ.app (op (𝟙_ (Over (Spec (.of K))))))) :
    Function.Injective (abelJacobiRationalPoint φ x₀) := by
  refine fun x y hxy ↦ ULift.up_injective <| abelJacobiMap_app_injective_of_nontrivial_cohomology
    (X ↘ Spec (.of K)) x₀.w (𝟙 _) (nontrivial_cohomology_pullback_of_finrank_pos hg (𝟙 _)) ?_
  have hxy' : (abelJacobiMapToPicZero (X ↘ Spec (.of K)) x₀.w).app (op (𝟙_ _)) (ULift.up x) =
      (abelJacobiMapToPicZero (X ↘ Spec (.of K)) x₀.w).app (op (𝟙_ _)) (ULift.up y) :=
    ((relativePicardDegreeZeroSubfunctorIsoFunctor (X ↘ Spec (.of K))).app _).toEquiv.injective
      (hφ' (ULift.down_injective hxy))
  exact (abelJacobiMapToPicZero_app_apply_val (X ↘ Spec (.of K)) x₀.w ⟨x⟩).symm.trans <|
    (congrArg Subtype.val hxy').trans
      (abelJacobiMapToPicZero_app_apply_val (X ↘ Spec (.of K)) x₀.w ⟨y⟩)

/-- In genus zero, the value `Pic⁰_{X/K}(K)` at `Spec K` of the degree-zero relative Picard functor
`T ↦ Pic⁰(X_T) / Pic(T)` of a curve `X` over `K` is trivial. -/
lemma subsingleton_relativePicardDegreeZeroFunctor_obj_of_genus_eq_zero
    (hg : finrank K (Modules.Cohomology (InvertibleSheaf.trivial X).obj 1) = 0) :
    Subsingleton ((relativePicardDegreeZeroFunctor (X ↘ Spec (.of K))).obj (op (Over.mk (𝟙 _)))) :=
  ⟨fun _ _ ↦ relativePicardDegreeZeroToFppfSheafOfMul_app_injective _ (𝟙 _) <|
    ((relativePicardDegreeZeroFppfSheafIso _).app _).toEquiv.injective <| Subtype.ext <|
      eq_of_mem_relativePicardDegreeFppfSubfunctor_obj_of_genus_eq_zero hg (𝟙 _)
        (Subtype.property _) (Subtype.property _)⟩

/-- **A curve of genus zero with a rational point has two distinct rational points**, over every
field: it is isomorphic to `ℙ¹_K`, whose rational points `[1:a]` for `a : K` are distinct. -/
lemma nontrivial_rationalPoints_of_genus_eq_zero
    (hg : finrank K (Modules.Cohomology (InvertibleSheaf.trivial X).obj 1) = 0)
    (hX : Nonempty (𝟙_ (Over (Spec (.of K))) ⟶ X.asOver (Spec (.of K)))) :
    Nontrivial (𝟙_ (Over (Spec (.of K))) ⟶ X.asOver (Spec (.of K))) := by
  rcases hX with ⟨x⟩
  have : Smooth (X ↘ Spec (.of K)) := SmoothOfRelativeDimension.smooth 1 _
  have : ConnectedSpace X :=
    GeometricallyConnected.connectedSpace_of_subsingleton (X ↘ Spec (.of K))
  have : X.IsCurveOver K := IsCurveOver.of_smooth_of_connected K X
  have : ∀ y : CodimensionOnePoint X, IsDiscreteValuationRing (X.presheaf.stalk (y : X)) :=
    isDiscreteValuationRing_stalk_of_smooth K
  rcases X.exists_iso_projectiveLine_of_genus_eq_zero_of_section hg x.w with ⟨e, _⟩
  exact Injective.nontrivial (f := fun a : K ↦ Over.homMk
    (projectiveLine.polynomialPoint K (.id K) 0 a ≫ e.inv) ((Category.assoc _ _ _).trans <|
      (congrArg _ (comp_over e.inv _)).trans <|
        (projectiveLine.polynomialPoint_over K (.id K) 0 a).trans <| by simp)) fun _ _ h ↦
    projectiveLine.polynomialPoint_injective K (.id K) 0
      ((cancel_mono e.inv).mp (congrArg CommaMorphism.left h))

/-- **The Abel–Jacobi map of a curve of genus zero is not injective on rational points** (LMFDB
`ag.jacobian`): if `dim_K H¹(X, 𝒪_X) = 0`, then for every `φ` the map
`AlgebraicGeometry.Scheme.abelJacobiRationalPoint φ x₀ : X(K) → J(K)` is constant, as
`Pic⁰_{X/K}(K)` is trivial, while `X` has two distinct rational points. -/
lemma abelJacobiRationalPoint_not_injective
    (hg : finrank K (Modules.Cohomology (InvertibleSheaf.trivial X).obj 1) = 0) :
    ¬Function.Injective (abelJacobiRationalPoint φ x₀) := by
  rcases (nontrivial_rationalPoints_of_genus_eq_zero hg ⟨x₀⟩).exists_pair_ne with ⟨_, _, hxy⟩
  exact fun h ↦ hxy <| h <| congrArg (fun c ↦ (φ.app (op (𝟙_ _)) c).down) <|
    (subsingleton_relativePicardDegreeZeroFunctor_obj_of_genus_eq_zero hg).allEq _ _

/-- **The Abel–Jacobi morphism of a curve of genus zero is not a monomorphism** (LMFDB
`ag.jacobian`): two distinct rational points of `X` have the same image in `J`. -/
lemma not_mono_abelJacobiMorphism
    (hg : finrank K (Modules.Cohomology (InvertibleSheaf.trivial X).obj 1) = 0) :
    ¬Mono (abelJacobiMorphism φ x₀ hφ).left := by
  intro _
  refine abelJacobiRationalPoint_not_injective φ x₀ hg fun _ _ h ↦
    (Over.mono_of_mono_left (abelJacobiMorphism φ x₀ hφ)).right_cancellation _ _ ?_
  rw [← abelJacobiRationalPoint_eq_comp, ← abelJacobiRationalPoint_eq_comp, h]

/-- **The Abel–Jacobi morphism of a curve of genus zero is not a closed immersion** (LMFDB
`ag.jacobian`): the "only if" of "an embedding if and only if `g ≥ 1`". -/
lemma not_isClosedImmersion_abelJacobiMorphism
    (hg : finrank K (Modules.Cohomology (InvertibleSheaf.trivial X).obj 1) = 0) :
    ¬IsClosedImmersion (abelJacobiMorphism φ x₀ hφ).left :=
  fun _ ↦ not_mono_abelJacobiMorphism φ x₀ hφ hg inferInstance

/-- **The Abel–Jacobi morphism of a curve of genus zero is not an isomorphism** (LMFDB
`ag.jacobian`): the case `g = 0` of the "only if" of "an isomorphism if and only if `g = 1`". -/
lemma not_isIso_abelJacobiMorphism
    (hg : finrank K (Modules.Cohomology (InvertibleSheaf.trivial X).obj 1) = 0) :
    ¬IsIso (abelJacobiMorphism φ x₀ hφ).left :=
  fun _ ↦ not_mono_abelJacobiMorphism φ x₀ hφ hg inferInstance

end AlgebraicGeometry.Scheme
