import LeanBridge.ForMathlib.AlgebraicGeometry.Curve.AbelJacobiTangent
import Mathlib.AlgebraicGeometry.Morphisms.LocalFlatDescent
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import TauCeti.AlgebraicGeometry.Morphisms.FormallyUnramified.Basic
import TauCeti.AlgebraicGeometry.Morphisms.FormallyUnramified.DualNumber

/-!
# The Abel–Jacobi morphism is a closed immersion

Let `X` be a smooth proper geometrically connected curve over a field `K`, with a rational point
`x₀` and a Jacobian `J` (LMFDB `ag.jacobian`). This file proves that the Abel–Jacobi morphism
`X ⟶ J` is a closed immersion if and only if `X` has positive genus, the "if" of which is the
classical embedding of a curve of positive genus into its Jacobian.

In positive genus the morphism is finite and universally injective (`AbelJacobiMorphism.lean`), so
it is a closed immersion as soon as it is unramified. Unramifiedness can be checked on the fibres
over the field-valued points of `J`, and it descends from the base change of such a fibre to the
algebraic closure of its field. Over an algebraically closed field `k`, the dual-number criterion
`AlgebraicGeometry.FormallyUnramified.of_injective_tangent` asks that a tangent vector of the fibre,
a point with values in `k[ε]`, be determined by its base point. This holds because the tangent
vector is a point of `X` whose image in `J` is constant, which is therefore constant itself
(`AlgebraicGeometry.Scheme.eq_tangentTest_hom_comp_of_comp_abelJacobiMorphism_eq`, in
`AbelJacobiTangent.lean`).

## Main results

* `AlgebraicGeometry.Scheme.formallyUnramified_abelJacobiMorphism`,
  `AlgebraicGeometry.Scheme.mono_abelJacobiMorphism` and
  `AlgebraicGeometry.Scheme.isClosedImmersion_abelJacobiMorphism` (LMFDB `ag.jacobian`): in positive
  genus.
* `AlgebraicGeometry.Scheme.mono_abelJacobiMorphism_iff` and
  `AlgebraicGeometry.Scheme.isClosedImmersion_abelJacobiMorphism_iff` (LMFDB `ag.jacobian`): the
  Abel–Jacobi morphism is a monomorphism, and an embedding, if and only if `g ≥ 1`.

## References

* J. S. Milne, *Jacobian varieties*, in *Arithmetic Geometry* (G. Cornell, J. H. Silverman, eds.),
  Springer, 1986, Section 2, Proposition 2.3.
* The Stacks project, Tag 05VH.
-/

open CategoryTheory Opposite MonoidalCategory TauCeti AlgebraicGeometry Scheme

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
  {k : Type u} [Field k]

lemma eq_tangentTest_hom_comp_of_comp_abelJacobiMorphism_eq_tangentTest_hom_comp
    (hg : 0 < finrank K (Modules.Cohomology (InvertibleSheaf.trivial X).obj 1))
    (x : (tangentTest k k).left ⟶ X) {w : Spec (.of k) ⟶ J.toOver.left}
    (h : x ≫ (abelJacobiMorphism φ x₀ hφ).left = (tangentTest k k).hom ≫ w) :
    x = (tangentTest k k).hom ≫ (tangentTestReduction k k).left ≫ x :=
  eq_tangentTest_hom_comp_of_comp_abelJacobiMorphism_eq φ x₀ hφ hg x <| h.trans <|
    congrArg ((tangentTest k k).hom ≫ ·) <|
      ((Over.w_assoc (tangentTestReduction k k) w).trans (Category.id_comp w)).symm.trans <|
        congrArg ((tangentTestReduction k k).left ≫ ·) h.symm

variable [IsAlgClosed k] in
lemma formallyUnramified_of_isPullback_abelJacobiMorphism
    (hg : 0 < finrank K (Modules.Cohomology (InvertibleSheaf.trivial X).obj 1)) {W : Scheme.{u}}
    {p : W ⟶ X} {q : W ⟶ Spec (.of k)} {w : Spec (.of k) ⟶ J.toOver.left}
    (H : IsPullback p q (abelJacobiMorphism φ x₀ hφ).left w) : FormallyUnramified q := by
  have : IsFinite (abelJacobiMorphism φ x₀ hφ).left := isFinite_abelJacobiMorphism φ x₀ hφ hg
  have : LocallyOfFiniteType q := MorphismProperty.of_isPullback H
    (inferInstanceAs (LocallyOfFiniteType (abelJacobiMorphism φ x₀ hφ).left))
  -- A tangent vector of the fibre over a rational point is the constant one at that point.
  have hc (z : (tangentTest k k).left ⟶ W) (hz : z ≫ q = (tangentTest k k).hom) :
      z = (tangentTest k k).hom ≫ (tangentTestReduction k k).left ≫ z := by
    refine H.hom_ext ?_ ?_
    · rw [Category.assoc, Category.assoc]
      exact eq_tangentTest_hom_comp_of_comp_abelJacobiMorphism_eq_tangentTest_hom_comp φ x₀ hφ hg
        (z ≫ p) <| (Category.assoc z p _).trans <| (congrArg (z ≫ ·) H.w).trans ((reassoc_of% hz) w)
    · rw [hz, Category.assoc, Category.assoc, hz, Over.w (tangentTestReduction k k)]
      exact (Category.comp_id _).symm
  refine .of_injective_tangent q (𝟙 _) fun x y hx hy hxy _ ↦ ?_
  rw [Category.comp_id] at hx hy
  exact (hc x hx).trans ((congrArg ((tangentTest k k).hom ≫ ·) hxy).trans (hc y hy).symm)

/-- **The Abel–Jacobi morphism of a curve of positive genus is unramified** (LMFDB `ag.jacobian`):
if `dim_K H¹(X, 𝒪_X) ≥ 1`, then `X ⟶ J`, which is finite, is formally unramified. -/
lemma formallyUnramified_abelJacobiMorphism
    (hg : 0 < finrank K (Modules.Cohomology (InvertibleSheaf.trivial X).obj 1)) :
    FormallyUnramified (abelJacobiMorphism φ x₀ hφ).left := by
  have : IsFinite (abelJacobiMorphism φ x₀ hφ).left := isFinite_abelJacobiMorphism φ x₀ hφ hg
  refine (abelJacobiMorphism φ x₀ hφ).left.formallyUnramified_of_formallyUnramified_baseChange_field
    fun L _ s ↦ ?_
  -- Formal unramifiedness descends along the algebraic closure of `L`.
  exact MorphismProperty.of_pullback_fst_of_descendsAlong (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact)
    (f := Spec.map (CommRingCat.ofHom (algebraMap L (AlgebraicClosure L))))
    ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩ <|
      formallyUnramified_of_isPullback_abelJacobiMorphism φ x₀ hφ hg <|
        (IsPullback.of_hasPullback _ _).flip.paste_horiz (IsPullback.of_hasPullback _ s)

/-- **The Abel–Jacobi morphism of a curve of positive genus is a monomorphism** (LMFDB
`ag.jacobian`): it is unramified and universally injective. -/
lemma mono_abelJacobiMorphism
    (hg : 0 < finrank K (Modules.Cohomology (InvertibleSheaf.trivial X).obj 1)) :
    Mono (abelJacobiMorphism φ x₀ hφ).left := by
  have : FormallyUnramified (abelJacobiMorphism φ x₀ hφ).left :=
    formallyUnramified_abelJacobiMorphism φ x₀ hφ hg
  have : IsFinite (abelJacobiMorphism φ x₀ hφ).left := isFinite_abelJacobiMorphism φ x₀ hφ hg
  exact (FormallyUnramified.mono_iff_universallyInjective _).mpr
    (universallyInjective_abelJacobiMorphism φ x₀ hφ hg)

/-- **The Abel–Jacobi morphism of a curve of positive genus is a closed immersion** (LMFDB
`ag.jacobian`): if `dim_K H¹(X, 𝒪_X) ≥ 1`, then `X ⟶ J` embeds `X` in its Jacobian. -/
lemma isClosedImmersion_abelJacobiMorphism
    (hg : 0 < finrank K (Modules.Cohomology (InvertibleSheaf.trivial X).obj 1)) :
    IsClosedImmersion (abelJacobiMorphism φ x₀ hφ).left :=
  (isClosedImmersion_abelJacobiMorphism_iff_mono φ x₀ hφ hg).mpr
    (mono_abelJacobiMorphism φ x₀ hφ hg)

/-- **The Abel–Jacobi morphism is a monomorphism if and only if `g ≥ 1`** (LMFDB `ag.jacobian`). -/
lemma mono_abelJacobiMorphism_iff : Mono (abelJacobiMorphism φ x₀ hφ).left ↔
    0 < finrank K (Modules.Cohomology (InvertibleSheaf.trivial X).obj 1) :=
  ⟨fun h ↦ Nat.pos_of_ne_zero fun hg ↦ not_mono_abelJacobiMorphism φ x₀ hφ hg h,
    mono_abelJacobiMorphism φ x₀ hφ⟩

/-- **The Abel–Jacobi morphism is an embedding if and only if `g ≥ 1`** (LMFDB `ag.jacobian`):
`X ⟶ J` is a closed immersion if and only if `dim_K H¹(X, 𝒪_X) ≥ 1`. -/
lemma isClosedImmersion_abelJacobiMorphism_iff :
    IsClosedImmersion (abelJacobiMorphism φ x₀ hφ).left ↔
      0 < finrank K (Modules.Cohomology (InvertibleSheaf.trivial X).obj 1) :=
  ⟨fun h ↦ Nat.pos_of_ne_zero fun hg ↦ not_isClosedImmersion_abelJacobiMorphism φ x₀ hφ hg h,
    isClosedImmersion_abelJacobiMorphism φ x₀ hφ⟩

end AlgebraicGeometry.Scheme
