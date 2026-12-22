import TauCeti.AlgebraicGeometry.Curves.Genus.Zero
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Points

/-!
# Rational points of curves of genus zero

A regular proper curve `X` over a field `k` of genus zero, `dim_k H¹(X, 𝒪_X) = 0`, with a
`k`-rational point is isomorphic to the projective line `ℙ¹_k` over `k` (Tau Ceti's
`AlgebraicGeometry.Scheme.exists_iso_projectiveLine_of_genus_eq_zero_of_section`). The points
`[1:a]` of `ℙ¹_k`, for `a ∈ k`, are pairwise distinct rational points (Tau Ceti's
`TauCeti.AlgebraicGeometry.projectiveLine.polynomialPoint_injective`), so over an infinite field
such a curve has infinitely many rational points. A connected proper scheme smooth of relative
dimension one over `k`, such as a smooth proper geometrically integral curve, is a regular proper
curve, so this applies to it too. This is the "therefore" of the genus-zero sentence of LMFDB
`shimcurve.rational_points` and `modcurve.rational_points`, over every infinite field.

Rational points are written as morphisms `𝟙_ (Over (Spec k)) ⟶ X.asOver (Spec k)` over `Spec k`.

## Main results

* `AlgebraicGeometry.Scheme.infinite_rationalPoints_of_genus_eq_zero` (LMFDB
  `shimcurve.rational_points`, `modcurve.rational_points`): a regular proper curve of genus zero
  with a rational point over an infinite field has infinitely many rational points.
* `AlgebraicGeometry.Scheme.infinite_rationalPoints_of_genus_eq_zero_of_smooth` (LMFDB
  `shimcurve.rational_points`, `modcurve.rational_points`): so does a connected smooth proper curve
  of genus zero with a rational point over an infinite field.

## References

* R. Hartshorne, *Algebraic Geometry*, GTM 52, Springer, 1977, Example IV.1.3.5.
-/

open CategoryTheory MonoidalCategory TauCeti AlgebraicGeometry Scheme

open Module (finrank)

universe u

namespace AlgebraicGeometry.Scheme

variable {k : Type u} [Field k] [Infinite k] {X : Scheme.{u}} [X.Over (Spec (.of k))]

/-- **A curve of genus zero with a rational point has infinitely many rational points over an
infinite field** (LMFDB `shimcurve.rational_points`, `modcurve.rational_points`): if `X` is a
regular proper curve over an infinite field `k` with `dim_k H¹(X, 𝒪_X) = 0` and a rational point,
then `X` is isomorphic to `ℙ¹_k` over `k`, whose points `[1:a]`, for `a ∈ k`, are pairwise distinct
rational points. -/
lemma infinite_rationalPoints_of_genus_eq_zero [X.IsCurveOver k]
    [∀ y : CodimensionOnePoint X, IsDiscreteValuationRing (X.presheaf.stalk (y : X))]
    (hX : finrank k (Modules.Cohomology (InvertibleSheaf.trivial X).obj 1) = 0)
    (x₀ : 𝟙_ (Over (Spec (.of k))) ⟶ X.asOver (Spec (.of k))) :
    Infinite (𝟙_ (Over (Spec (.of k))) ⟶ X.asOver (Spec (.of k))) := by
  rcases X.exists_iso_projectiveLine_of_genus_eq_zero_of_section hX x₀.w with ⟨e, _⟩
  exact .of_injective (fun a ↦ Over.homMk (projectiveLine.polynomialPoint k (.id k) 0 a ≫ e.inv)
    ((Category.assoc _ _ _).trans <| (congrArg _ (comp_over e.inv _)).trans <|
      (projectiveLine.polynomialPoint_over k (.id k) 0 a).trans <| by simp)) fun _ _ h ↦
    projectiveLine.polynomialPoint_injective k (.id k) 0
      ((cancel_mono e.inv).mp (congrArg CommaMorphism.left h))

/-- **A smooth curve of genus zero with a rational point has infinitely many rational points over an
infinite field** (LMFDB `shimcurve.rational_points`, `modcurve.rational_points`): a connected proper
scheme smooth of relative dimension one over `k` is a regular proper curve, so
`AlgebraicGeometry.Scheme.infinite_rationalPoints_of_genus_eq_zero` applies. -/
lemma infinite_rationalPoints_of_genus_eq_zero_of_smooth [IsProper (X ↘ Spec (.of k))]
    [SmoothOfRelativeDimension 1 (X ↘ Spec (.of k))] [ConnectedSpace X]
    (hX : finrank k (Modules.Cohomology (InvertibleSheaf.trivial X).obj 1) = 0)
    (x₀ : 𝟙_ (Over (Spec (.of k))) ⟶ X.asOver (Spec (.of k))) :
    Infinite (𝟙_ (Over (Spec (.of k))) ⟶ X.asOver (Spec (.of k))) := by
  have : Smooth (X ↘ Spec (.of k)) := SmoothOfRelativeDimension.smooth 1 _
  have : X.IsCurveOver k := IsCurveOver.of_smooth_of_connected k X
  have : ∀ y : CodimensionOnePoint X, IsDiscreteValuationRing (X.presheaf.stalk (y : X)) :=
    isDiscreteValuationRing_stalk_of_smooth k
  exact infinite_rationalPoints_of_genus_eq_zero hX x₀

end AlgebraicGeometry.Scheme
