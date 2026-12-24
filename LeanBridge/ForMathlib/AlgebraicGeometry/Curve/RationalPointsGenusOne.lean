import LeanBridge.ForMathlib.AlgebraicGeometry.AbelianVariety.Jacobian
import LeanBridge.ForMathlib.AlgebraicGeometry.EllipticCurve.GenusOneCurve
import TauCeti.AlgebraicGeometry.PicardFunctor.Abel.GenusOne

/-!
# Rational points of curves of genus one

Let `X` be a smooth proper geometrically connected curve over a field `K` of genus one,
`dim_K H¹(X, 𝒪_X) = 1`, with a `K`-rational point `x₀`, and let `J` be a Jacobian of `X`
(`TauCeti.AlgebraicGeometry.AbelianVariety.IsJacobian`, LMFDB `ag.jacobian`): an abelian variety
over `K` with a morphism `φ` of presheaves of groups from the degree-zero relative Picard functor
`Pic⁰_{X/K} : T ↦ Pic⁰(X_T) / Pic(T)` to the functor of points of `J`, bijective at every `T` over
which `X` has a point. The Abel–Jacobi map at `x₀` sends a rational point `x` to the class of
`𝒪(x - x₀)` in `Pic⁰_{X/K}(K)`, and `φ` sends that class to `J(K)`: this is
`AlgebraicGeometry.Scheme.abelJacobiRationalPoint`. It is a bijection `X(K) ≃ J(K)`, so `X` has
infinitely many rational points as soon as `J(K)` is infinite, in particular when `J(K)` has a point
of infinite order, that is when the Mordell–Weil rank of `J` is positive. With a rational point, the
curve `X` is an elliptic curve (LMFDB `ec`). This is the genus-one sentence of LMFDB
`shimcurve.rational_points` and `modcurve.rational_points`, over every field.

The bijectivity comes from Tau Ceti's theorem that on a field-valued fibre of genus one the
Abel–Jacobi map into the fppf sheafification of `Pic⁰_{X/K}` is bijective
(`TauCeti.AlgebraicGeometry.abelJacobiMapToPicZeroFppf_app_bijective_of_genus_eq_one`). That map is
the Abel–Jacobi map into `Pic⁰_{X/K}` followed by the sheafification map
(`TauCeti.AlgebraicGeometry.abelJacobiMapToPicZeroFppf_eq`), which is injective at a field-valued
point: the degree-zero sheaf embeds into the relative Picard sheaf, whose sheafification map is
injective there (`TauCeti.AlgebraicGeometry.relativePicardToFppfSheaf_app_injective`). So the
Abel–Jacobi map into `Pic⁰_{X/K}` is bijective at `Spec K`.

Rational points are written as morphisms `𝟙_ (Over (Spec K)) ⟶ X.asOver (Spec K)` over `Spec K`, as
in `TauCeti.AlgebraicGeometry.AbelianVariety.IsJacobian`; their group structure on an abelian
variety `J` is the one of `yonedaGrpObj J.toOver`. For a Jacobian, the Abel–Jacobi map `X(K) → J(K)`
is composition with the Abel–Jacobi morphism `X ⟶ J` of `AbelJacobiMorphism.lean`
(`AlgebraicGeometry.Scheme.abelJacobiRationalPoint_eq_comp`). The existence of the Jacobian is not
formalised here.

## Main definitions

* `AlgebraicGeometry.Scheme.abelJacobiRationalPoint` (LMFDB `ag.jacobian`,
  `shimcurve.rational_points`, `modcurve.rational_points`): the Abel–Jacobi map `X(K) → J(K)` at
  `x₀`.

## Main results

* `AlgebraicGeometry.Scheme.relativePicardDegreeZeroToFppfSheafOfMul_app_injective`: the map from
  the degree-zero relative Picard functor to its fppf sheafification is injective at a field-valued
  point.
* `AlgebraicGeometry.Scheme.abelJacobiMapToPicZero_app_bijective_of_genus_eq_one`: on a field-valued
  fibre of genus one, the Abel–Jacobi map into the degree-zero relative Picard functor is bijective.
* `AlgebraicGeometry.Scheme.abelJacobiRationalPoint_bijective` and
  `AlgebraicGeometry.Scheme.nonempty_equiv_rationalPoints_of_isJacobian` (LMFDB `ag.jacobian`,
  `shimcurve.rational_points`, `modcurve.rational_points`): `X(K)` and `J(K)` are in bijection.
* `AlgebraicGeometry.Scheme.infinite_rationalPoints_of_isJacobian`,
  `AlgebraicGeometry.Scheme.infinite_rationalPoints_of_not_isMulTorsion` and
  `AlgebraicGeometry.Scheme.infinite_rationalPoints_of_freeRank_pos` (LMFDB
  `shimcurve.rational_points`, `modcurve.rational_points`): `X(K)` is infinite when `J(K)` is, when
  `J(K)` has a point of infinite order, and when `J(K)` has positive rank.
* `AlgebraicGeometry.Scheme.isEllipticCurve_of_genus_eq_one` (LMFDB `shimcurve.rational_points`,
  `modcurve.rational_points`): `X` with a rational point is an elliptic curve.

## References

* J. S. Milne, *Jacobian varieties*, in *Arithmetic Geometry* (G. Cornell, J. H. Silverman, eds.),
  Springer, 1986, Sections 1 and 2.
-/

open CategoryTheory Limits Opposite MonoidalCategory MonObj TauCeti AlgebraicGeometry Scheme
  FieldValuedPullback

open Module (finrank)

universe u

namespace AlgebraicGeometry.Scheme

variable {K : Type u} [Field K] {S Y : Scheme.{u}} (f : Y ⟶ S) [IsProper f]
  [SmoothOfRelativeDimension 1 f] [GeometricallyConnected f] (ξ : Spec (.of K) ⟶ S) {X : Scheme.{u}}
  [X.Over (Spec (.of K))] [IsProper (X ↘ Spec (.of K))]
  [SmoothOfRelativeDimension 1 (X ↘ Spec (.of K))] [GeometricallyConnected (X ↘ Spec (.of K))]
  {J : AbelianVariety K} (φ : relativePicardDegreeZeroFunctor (X ↘ Spec (.of K)) ⋙
    forget₂ CommGrpCat GrpCat ⟶ yonedaGrpObj J.toOver ⋙ GrpCat.uliftFunctor.{u + 1})

/-- At a point `ξ : Spec K ⟶ S` with values in a field, the map from the degree-zero relative Picard
functor `T ↦ Pic⁰(Y_T) / Pic(T)` of a smooth proper geometrically connected family of curves
`f : Y ⟶ S` to its fppf sheafification is injective. -/
lemma relativePicardDegreeZeroToFppfSheafOfMul_app_injective :
    Function.Injective ((relativePicardDegreeZeroToFppfSheafOfMul f).app (op (Over.mk ξ))) := by
  refine fun _ _ h ↦ Additive.ofMul.injective <|
    (relativePicardDegreeZeroAddPresheafAddEquiv f _).injective <|
      (AddCommGrpCat.mono_iff_injective ((relativePicardDegreeZeroAddPresheafι f).app _)).mp
        inferInstance <| relativePicardToFppfSheaf_app_injective f ξ ?_
  simpa using congrArg ((relativePicardDegreeZeroFppfSheafι f).hom.app (op (Over.mk ξ))) h

/-- **The Abel–Jacobi map into the degree-zero Picard functor in genus one.** On a field-valued
fibre of genus one of a smooth proper geometrically connected family of curves `f : Y ⟶ S` with a
section `y₀`, the Abel–Jacobi map from the points of `Y` to the degree-zero relative Picard functor
`T ↦ Pic⁰(Y_T) / Pic(T)` is bijective. -/
lemma abelJacobiMapToPicZero_app_bijective_of_genus_eq_one {y₀ : S ⟶ Y} (hy₀ : y₀ ≫ f = 𝟙 S)
    (hg : finrank K (Modules.Cohomology (InvertibleSheaf.trivial (pullback ξ f)).obj 1) = 1) :
    Function.Bijective ((abelJacobiMapToPicZero f hy₀ ≫
      (relativePicardDegreeZeroSubfunctorIsoFunctor f).hom).app (op (Over.mk ξ))) := by
  have h : Function.Bijective ((abelJacobiMapToPicZeroFppf f hy₀).app (op (Over.mk ξ))) :=
    abelJacobiMapToPicZeroFppf_app_bijective_of_genus_eq_one f hy₀ ξ hg
  rw [abelJacobiMapToPicZeroFppf_eq, ← Category.assoc, NatTrans.comp_app, types_comp] at h
  exact ⟨h.1.of_comp, fun _ ↦ (h.2 _).imp fun _ hx ↦
    relativePicardDegreeZeroToFppfSheafOfMul_app_injective f ξ hx⟩

/-- The **Abel–Jacobi map** `X(K) → J(K)` of a curve `X` over `K` at a rational point `x₀` (LMFDB
`ag.jacobian`, `shimcurve.rational_points`, `modcurve.rational_points`), for a morphism `φ` from the
degree-zero relative Picard functor `Pic⁰_{X/K}` to the functor of points of `J`, as in
`TauCeti.AlgebraicGeometry.AbelianVariety.IsJacobian`: a rational point `x` goes to the class of
`𝒪(x - x₀)` in `Pic⁰_{X/K}(K)`, the value at `T = Spec K` of Tau Ceti's
`TauCeti.AlgebraicGeometry.abelJacobiMapToPicZero`, and that class goes to its image under `φ` at
`Spec K`. For a Jacobian, it is composition with the Abel–Jacobi morphism `X ⟶ J`
(`AlgebraicGeometry.Scheme.abelJacobiRationalPoint_eq_comp`). -/
noncomputable def abelJacobiRationalPoint (x₀ : 𝟙_ (Over (Spec (.of K))) ⟶ X.asOver (Spec (.of K)))
    (x : 𝟙_ (Over (Spec (.of K))) ⟶ X.asOver (Spec (.of K))) :
    𝟙_ (Over (Spec (.of K))) ⟶ J.toOver :=
  (φ.app (op (𝟙_ _)) ((abelJacobiMapToPicZero (X ↘ Spec (.of K)) x₀.w ≫
    (relativePicardDegreeZeroSubfunctorIsoFunctor _).hom).app (op (Over.mk (𝟙 _)))
      (ULift.up x))).down

/-- **The Abel–Jacobi map of a curve of genus one is a bijection `X(K) ≃ J(K)`** (LMFDB
`ag.jacobian`, `shimcurve.rational_points`, `modcurve.rational_points`): if `X` has genus one and a
rational point `x₀`, and `φ` is bijective at every `T` over which `X` has a point, as for a
Jacobian, then the Abel–Jacobi map `X(K) → J(K)` at `x₀` is bijective. -/
lemma abelJacobiRationalPoint_bijective (x₀ : 𝟙_ (Over (Spec (.of K))) ⟶ X.asOver (Spec (.of K)))
    (hX : finrank K (Modules.Cohomology (InvertibleSheaf.trivial X).obj 1) = 1)
    (hφ : ∀ T : Over (Spec (.of K)), Nonempty (T ⟶ X.asOver (Spec (.of K))) →
      Function.Bijective (φ.app (op T))) : Function.Bijective (abelJacobiRationalPoint φ x₀) := by
  have : (pullback.snd (𝟙 (Spec (.of K))) (X ↘ Spec (.of K))).IsOver (Spec (.of K)) :=
    ⟨pullback.condition.symm.trans (Category.comp_id _)⟩
  refine Equiv.ulift.bijective.comp <| (hφ _ ⟨x₀⟩).comp <|
    (abelJacobiMapToPicZero_app_bijective_of_genus_eq_one (X ↘ Spec (.of K)) (𝟙 _) x₀.w ?_).comp
      Equiv.ulift.symm.bijective
  rw [(pullback.snd (𝟙 _) (X ↘ Spec (.of K))).finrank_cohomology_trivial_of_isIso K 1, hX]

/-- **The rational points of a curve of genus one are those of its Jacobian** (LMFDB `ag.jacobian`):
if `X` has genus one and a rational point `x₀`, then `X(K)` is in bijection with `J(K)` for every
Jacobian `J` of `X`, through `AlgebraicGeometry.Scheme.abelJacobiRationalPoint`. -/
lemma nonempty_equiv_rationalPoints_of_isJacobian
    (x₀ : 𝟙_ (Over (Spec (.of K))) ⟶ X.asOver (Spec (.of K)))
    (hX : finrank K (Modules.Cohomology (InvertibleSheaf.trivial X).obj 1) = 1)
    (hJ : J.IsJacobian X) : Nonempty ((𝟙_ (Over (Spec (.of K))) ⟶ X.asOver (Spec (.of K))) ≃
      (𝟙_ (Over (Spec (.of K))) ⟶ J.toOver)) :=
  hJ.elim fun φ hφ ↦ ⟨.ofBijective _ (abelJacobiRationalPoint_bijective φ x₀ hX hφ)⟩

/-- **A curve of genus one with a rational point has infinitely many rational points when its
Jacobian does** (LMFDB `shimcurve.rational_points`, `modcurve.rational_points`). -/
lemma infinite_rationalPoints_of_isJacobian
    (x₀ : 𝟙_ (Over (Spec (.of K))) ⟶ X.asOver (Spec (.of K)))
    (hX : finrank K (Modules.Cohomology (InvertibleSheaf.trivial X).obj 1) = 1)
    (hJ : J.IsJacobian X) [Infinite (𝟙_ (Over (Spec (.of K))) ⟶ J.toOver)] :
    Infinite (𝟙_ (Over (Spec (.of K))) ⟶ X.asOver (Spec (.of K))) :=
  (nonempty_equiv_rationalPoints_of_isJacobian x₀ hX hJ).elim fun e ↦
    .of_injective _ e.symm.injective

/-- **A curve of genus one with a rational point has infinitely many rational points when its
Jacobian has a rational point of infinite order** (LMFDB `shimcurve.rational_points`,
`modcurve.rational_points`). -/
lemma infinite_rationalPoints_of_not_isMulTorsion
    (x₀ : 𝟙_ (Over (Spec (.of K))) ⟶ X.asOver (Spec (.of K)))
    (hX : finrank K (Modules.Cohomology (InvertibleSheaf.trivial X).obj 1) = 1)
    (hJ : J.IsJacobian X) (h : ¬IsMulTorsion (𝟙_ (Over (Spec (.of K))) ⟶ J.toOver)) :
    Infinite (𝟙_ (Over (Spec (.of K))) ⟶ X.asOver (Spec (.of K))) :=
  have : Infinite (𝟙_ (Over (Spec (.of K))) ⟶ J.toOver) :=
    not_finite_iff_infinite.mp fun _ ↦ h isMulTorsion_of_finite
  infinite_rationalPoints_of_isJacobian x₀ hX hJ

/-- **A curve of genus one with a rational point whose Jacobian has positive Mordell–Weil rank has
infinitely many rational points** (LMFDB `shimcurve.rational_points`, `modcurve.rational_points`):
the rank of the finitely generated abelian group `J(K)` is its free rank. -/
lemma infinite_rationalPoints_of_freeRank_pos
    (x₀ : 𝟙_ (Over (Spec (.of K))) ⟶ X.asOver (Spec (.of K)))
    (hX : finrank K (Modules.Cohomology (InvertibleSheaf.trivial X).obj 1) = 1)
    (hJ : J.IsJacobian X) [Group.FG (𝟙_ (Over (Spec (.of K))) ⟶ J.toOver)]
    (h : 0 < CommGroup.freeRank (𝟙_ (Over (Spec (.of K))) ⟶ J.toOver)) :
    Infinite (𝟙_ (Over (Spec (.of K))) ⟶ X.asOver (Spec (.of K))) :=
  infinite_rationalPoints_of_not_isMulTorsion x₀ hX hJ fun h' ↦
    h.ne' (CommGroup.freeRank_eq_zero h')

/-- **A curve of genus one with a rational point is an elliptic curve** (LMFDB
`shimcurve.rational_points`, `modcurve.rational_points`): a smooth proper geometrically connected
curve `X` over `K` with `dim_K H¹(X, 𝒪_X) = 1` is projective over `K`, so with a section `O` of
`X ⟶ Spec K`, a rational point, it is an elliptic curve (LMFDB `ec`),
`AlgebraicGeometry.Scheme.IsEllipticCurve O`. -/
lemma isEllipticCurve_of_genus_eq_one {O : Spec (.of K) ⟶ X} (hO : O ≫ (X ↘ Spec (.of K)) = 𝟙 _)
    (hX : finrank K (Modules.Cohomology (InvertibleSheaf.trivial X).obj 1) = 1) :
    IsEllipticCurve O := by
  have : Smooth (X ↘ Spec (.of K)) := SmoothOfRelativeDimension.smooth 1 _
  have : IsIntegral X := GeometricallyIntegral.isIntegral_of_subsingleton (X ↘ Spec (.of K))
  have : X.IsCurveOver K := IsCurveOver.of_smooth K X
  have : ∀ y : CodimensionOnePoint X, IsDiscreteValuationRing (X.presheaf.stalk (y : X)) :=
    isDiscreteValuationRing_stalk_of_smooth K
  exact ⟨IsCurveOver.isAlgebraicCurveOver, inferInstance, inferInstance, hX, hO⟩

end AlgebraicGeometry.Scheme
