import LeanBridge.ForMathlib.AlgebraicGeometry.GenusTwo.SingularPoint
import LeanBridge.ForMathlib.AlgebraicGeometry.GenusTwo.SmoothModel

/-!
# Weierstrass equations of smooth curves have nonzero discriminant, over every field

Let `y² + h(x)y = f(x)` be a Weierstrass equation of genus `g` over a field `K` of any
characteristic, perfect or not, and let `Δ` be its discriminant in the sense of Tau Ceti's
`TauCeti.HyperellipticCurve.Model.Δ`. It is defined in characteristic two as well, and it is
`HyperellipticEquation.discriminant` when `2` is invertible (`HyperellipticEquation.Δ_toModel`). By
Lockhart's criterion (`HyperellipticEquation.Δ_toModel_ne_zero_iff`), `Δ ≠ 0` exactly when the
equation has no singular point over an algebraic closure `K̄` of `K`, on the affine curve or at
infinity.

So if `Δ ≠ 0`, then the weighted projective model `y² + h(x, z)y = f(x, z)` is smooth over `K`. In
the other direction, the equation of Weierstrass coordinates of a smooth proper geometrically
integral curve `X` of genus `g` has no singular point over `K̄`, so that `Δ ≠ 0`. Here the
smoothness of `X` cannot be dropped over an imperfect field, where a regular curve need not be
smooth: over `𝔽₅(t)`, the function field of `y² = x⁵ - t` has genus two, but `Δ = 0`.

Hence every curve of genus two over any field `K` is isomorphic over `K` to the smooth weighted
projective model of a Weierstrass equation with `deg h ≤ 3`, `deg f ≤ 6` and nonzero discriminant
(LMFDB `g2c.g2curve`). When `2` is invertible in `K`, this equation is a `GenusTwoCurve`.

## Main results

* `HyperellipticEquation.smoothOfRelativeDimension_projModel_of_Δ_toModel_ne_zero` (LMFDB
  `g2c.g2curve`): the weighted projective model of an equation with nonzero discriminant is smooth.
* `HyperellipticEquation.IsWeierstrassCoordinates.Δ_toModel_ne_zero` (LMFDB `g2c.g2curve`): the
  equation of Weierstrass coordinates of a smooth curve has nonzero discriminant.
* `AlgebraicGeometry.Scheme.Hom.exists_hyperellipticEquation_iso_projModel` (LMFDB
  `ag.hyperelliptic_curve`): a curve of genus `g` with a 2-to-1 map to `ℙ¹_K` is isomorphic over `K`
  to the weighted projective model of a Weierstrass equation with nonzero discriminant.
* `AlgebraicGeometry.Scheme.exists_hyperellipticEquation_iso_projModel` (LMFDB `g2c.g2curve`): every
  curve of genus two is isomorphic over `K` to the weighted projective model of a Weierstrass
  equation with nonzero discriminant.
* `AlgebraicGeometry.Scheme.exists_genusTwoCurve_iso_projModel` (LMFDB `g2c.g2curve`,
  `g2c.known_rational_points`, `g2c.all_rational_points`): when `2` is invertible in `K`, the
  equation is a `GenusTwoCurve`.

## References

* P. Lockhart, *On the discriminant of a hyperelliptic curve*, Trans. Amer. Math. Soc. 342 (1994).
* Q. Liu, *Algebraic Geometry and Arithmetic Curves*, Oxford Graduate Texts in Mathematics 6,
  Oxford University Press, 2002, Section 7.4.3.
-/

open TauCeti AlgebraicGeometry Scheme

universe u

variable {g : ℕ} {K : Type u} [Field K] {E : HyperellipticEquation g K} {X : Scheme.{u}}
  [X.Over (Spec (.of K))] [IsIntegral X] [IsProper (X ↘ Spec (.of K))]
  [SmoothOfRelativeDimension 1 (X ↘ Spec (.of K))] [GeometricallyIntegral (X ↘ Spec (.of K))]
  {x y : X.functionField}

namespace HyperellipticEquation

/-- **The weighted projective model of an equation with nonzero discriminant is smooth** (LMFDB
`g2c.g2curve`: "a smooth model of the curve in the weighted projective plane"), over every field,
also in characteristic two: if `Δ ≠ 0`, then the model `y² + h(x, z)y = f(x, z)` is smooth of
relative dimension one over `K`. -/
lemma smoothOfRelativeDimension_projModel_of_Δ_toModel_ne_zero (hE : E.toModel.Δ ≠ 0) :
    SmoothOfRelativeDimension 1 (E.projModel ↘ Spec (.of K)) :=
  ((E.Δ_toModel_ne_zero_iff (AlgebraicClosure K)).mp hE).elim
    smoothOfRelativeDimension_projModel_of_forall_not_isSingularPoint

/-- **The equation of a smooth curve has nonzero discriminant** (LMFDB `g2c.g2curve`), over every
field, also in characteristic two and over imperfect fields: if `X` is a smooth proper geometrically
integral curve of genus `g` over `K`, and `x`, `y` are Weierstrass coordinates of `K(X)` for
`y² + h(x)y = f(x)`, then `Δ ≠ 0`. -/
lemma IsWeierstrassCoordinates.Δ_toModel_ne_zero (hg : TauCeti.genus K X.functionField = g)
    (hW : E.IsWeierstrassCoordinates x y) : E.toModel.Δ ≠ 0 :=
  (E.Δ_toModel_ne_zero_iff (AlgebraicClosure K)).mpr
    ⟨hW.not_isSingularPoint_map hg, hW.not_isSingularPoint_reflect_map hg 0⟩

end HyperellipticEquation

namespace AlgebraicGeometry.Scheme

/-- **A curve with a 2-to-1 map to the projective line is a smooth weighted projective model**
(LMFDB `ag.hyperelliptic_curve`), over every field: if a smooth proper geometrically integral curve
`X` of genus `g` over `K` has a dominant `K`-morphism `π : X ⟶ ℙ¹_K` of degree two, then `X` is
isomorphic over `K` to the weighted projective model of a Weierstrass equation `y² + h(x)y = f(x)`
with `deg h ≤ g + 1`, `deg f ≤ 2g + 2` and nonzero discriminant. -/
lemma Hom.exists_hyperellipticEquation_iso_projModel (π : X ⟶ projectiveLine K)
    [π.IsOver (Spec (.of K))] [IsDominant π] (hπ : π.functionFieldDegree = 2)
    (hg : Module.finrank K (Modules.Cohomology (InvertibleSheaf.trivial X).obj 1) = g) :
    ∃ (E : HyperellipticEquation g K) (e : X ≅ E.projModel), E.toModel.Δ ≠ 0 ∧
      e.hom.IsOver (Spec (.of K)) := by
  have hgF : TauCeti.genus K X.functionField = g :=
    X.genus_functionField_eq_finrank_cohomology.trans hg
  rcases π.exists_isWeierstrassCoordinates hπ hg with ⟨E, y, hW⟩
  exact ⟨E, hW.isoProjModel hgF, hW.Δ_toModel_ne_zero hgF, inferInstance⟩

variable (X) in
/-- **Every curve of genus two is the smooth weighted projective model of a Weierstrass equation
with nonzero discriminant** (LMFDB `g2c.g2curve`), over every field `K`, in every characteristic and
perfect or not: a smooth proper geometrically integral curve `X` of genus two over `K` is isomorphic
over `K` to the model `y² + h(x, z)y = f(x, z)` in the weighted projective plane `ℙ(1, 3, 1)` of an
equation `y² + h(x)y = f(x)` with `deg h ≤ 3`, `deg f ≤ 6` and `Δ ≠ 0`. The genus is
`dim_K H¹(X, 𝒪_X)`. -/
lemma exists_hyperellipticEquation_iso_projModel
    (hg : Module.finrank K (Modules.Cohomology (InvertibleSheaf.trivial X).obj 1) = 2) :
    ∃ (E : HyperellipticEquation 2 K) (e : X ≅ E.projModel), E.toModel.Δ ≠ 0 ∧
      e.hom.IsOver (Spec (.of K)) := by
  rcases X.exists_functionFieldDegree_eq_two hg with ⟨π, _, _, hπ⟩
  exact π.exists_hyperellipticEquation_iso_projModel hπ hg

variable (X) [Invertible (2 : K)] in
/-- **Every curve of genus two over a field in which `2` is invertible is the smooth weighted
projective model of a `GenusTwoCurve`** (LMFDB `g2c.g2curve`, `g2c.known_rational_points`,
`g2c.all_rational_points`), perfect or not: a smooth proper geometrically integral curve `X` of
genus two over `K` is isomorphic over `K` to the model `y² + h(x, z)y = f(x, z)` in `ℙ(1, 3, 1)` of
an equation with nonzero discriminant. This covers the LMFDB's curves, over `ℚ`. The genus is
`dim_K H¹(X, 𝒪_X)`. -/
lemma exists_genusTwoCurve_iso_projModel
    (hg : Module.finrank K (Modules.Cohomology (InvertibleSheaf.trivial X).obj 1) = 2) :
    ∃ (C : GenusTwoCurve K) (e : X ≅ C.projModel), e.hom.IsOver (Spec (.of K)) := by
  rcases X.exists_hyperellipticEquation_iso_projModel hg with ⟨E, e, hΔ, he⟩
  exact ⟨⟨E, E.Δ_toModel ▸ hΔ⟩, e, he⟩

end AlgebraicGeometry.Scheme
