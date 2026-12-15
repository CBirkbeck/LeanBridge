import LeanBridge.ForMathlib.AlgebraicGeometry.GenusTwo.BadReduction
import LeanBridge.ForMathlib.AlgebraicGeometry.GenusTwo.ProjModelFunctionField

/-!
# The smooth projective model of a minimal equation

A smooth proper geometrically integral curve `X` of genus `g` over `ℚ` with a 2-to-1 map to the
projective line defined over `ℚ` has a minimal equation `y² + h(x)y = f(x)` (LMFDB
`g2c.minimal_equation`): an integral Weierstrass equation whose function field is that of `X` and
whose discriminant has the least absolute value. Homogenising `h` and `f` in degrees `g + 1` and
`2g + 2` gives the curve `y² + h(x, z)y = f(x, z)` in the weighted projective plane
`ℙ(1, g + 1, 1)`, which is smooth over `ℚ` since the discriminant is nonzero; and a smooth proper
curve with the function field of an equation is isomorphic to its model. So the minimal equation
"yields a smooth projective model `y²+h(x,z)y=f(x,z)` for the curve `X`". In genus two this holds
for every smooth proper geometrically integral curve over `ℚ`, which is defined by a Weierstrass
equation (`AlgebraicGeometry.Scheme.exists_genusTwoCurve_algEquiv_functionField`) whether or not its
2-to-1 map is given.

## Main results

* `AlgebraicGeometry.Scheme.Hom.exists_isMinimal_iso_projModel` (LMFDB `g2c.minimal_equation`): a
  curve over `ℚ` with a 2-to-1 map to `ℙ¹_ℚ` is isomorphic over `ℚ` to the smooth projective model
  of a minimal equation.
* `AlgebraicGeometry.Scheme.exists_isMinimal_iso_projModel` (LMFDB `g2c.minimal_equation`): so is
  every smooth proper geometrically integral curve of genus two over `ℚ`.

## References

* P. Lockhart, *On the discriminant of a hyperelliptic curve*, Trans. Amer. Math. Soc. 342 (1994).
-/

open TauCeti AlgebraicGeometry Scheme HyperellipticEquation

variable {g : ℕ} (X : Scheme.{0}) [X.Over (Spec (.of ℚ))] [IsIntegral X]
  [IsProper (X ↘ Spec (.of ℚ))] [SmoothOfRelativeDimension 1 (X ↘ Spec (.of ℚ))]

namespace AlgebraicGeometry.Scheme

private lemma exists_iso_projModel {E : HyperellipticEquation g ℤ} (hE : E.toRat.discriminant ≠ 0)
    (τ : E.toRat.FunctionField ≃ₐ[ℚ] X.functionField) :
    ∃ e : X ≅ E.toRat.projModel, e.hom.IsOver (Spec (.of ℚ)) := by
  have : Fact (Irreducible E.toRat.equationPolynomial) := ⟨irreducible_equationPolynomial hE⟩
  have : SmoothOfRelativeDimension 1 (E.toRat.projModel ↘ Spec (.of ℚ)) :=
    E.toRat.smoothOfRelativeDimension_projModel hE
  exact ⟨X.isoProjModel E.toRat <| by
    convert τ
    exact congrArg (fun A : Algebra ℚ (RatFunc ℚ) ↦ A.toModule.toDistribMulAction.toDistribSMul)
      (Subsingleton.elim _ DivisionRing.toRatAlgebra), inferInstance⟩

variable {X} [GeometricallyIntegral (X ↘ Spec (.of ℚ))] in
/-- **A curve over `ℚ` with a 2-to-1 map to the projective line is the smooth projective model of a
minimal equation** (LMFDB `g2c.minimal_equation`: "This yields a smooth projective model
`y²+h(x,z)y=f(x,z)` for the curve `X`"): if a smooth proper geometrically integral curve `X` of
genus `g` over `ℚ` has a dominant `ℚ`-morphism `π : X ⟶ ℙ¹_ℚ` of degree two, then `X` is isomorphic
over `ℚ` to the curve `y² + h(x, z)y = f(x, z)` in `ℙ(1, g + 1, 1)` of a minimal integral
Weierstrass equation, which is smooth over `ℚ`
(`HyperellipticEquation.smoothOfRelativeDimension_projModel`). -/
lemma Hom.exists_isMinimal_iso_projModel (π : X ⟶ projectiveLine ℚ) [π.IsOver (Spec (.of ℚ))]
    [IsDominant π] (hπ : π.functionFieldDegree = 2)
    (hg : Module.finrank ℚ (Modules.Cohomology (InvertibleSheaf.trivial X).obj 1) = g) :
    ∃ E : HyperellipticEquation g ℤ, E.IsMinimal ∧
      ∃ e : X ≅ E.toRat.projModel, e.hom.IsOver (Spec (.of ℚ)) := by
  rcases π.exists_isMinimal_algEquiv_functionField hπ hg with ⟨E, hE, ⟨e⟩⟩
  exact ⟨E, hE, X.exists_iso_projModel hE.discriminant_ne_zero e⟩

variable [GeometricallyIntegral (X ↘ Spec (.of ℚ))] in
/-- **A genus two curve over `ℚ` is the smooth projective model of a minimal equation** (LMFDB
`g2c.minimal_equation`: "This yields a smooth projective model `y²+h(x,z)y=f(x,z)` for the curve
`X`"): every smooth proper geometrically integral curve `X` of genus two over `ℚ` is isomorphic over
`ℚ` to the curve `y² + h(x, z)y = f(x, z)` in `ℙ(1, 3, 1)` of a minimal integral Weierstrass
equation, which is smooth over `ℚ` (`HyperellipticEquation.smoothOfRelativeDimension_projModel`).
The genus is `dim_ℚ H¹(X, 𝒪_X)`. -/
lemma exists_isMinimal_iso_projModel
    (hg : Module.finrank ℚ (Modules.Cohomology (InvertibleSheaf.trivial X).obj 1) = 2) :
    ∃ E : HyperellipticEquation 2 ℤ, E.IsMinimal ∧
      ∃ e : X ≅ E.toRat.projModel, e.hom.IsOver (Spec (.of ℚ)) := by
  rcases X.exists_genusTwoCurve_algEquiv_functionField hg with ⟨C, ⟨e⟩⟩
  rcases C.exists_isMinimalEquation with ⟨E, hE, ⟨e'⟩⟩
  exact ⟨E, hE, X.exists_iso_projModel hE.discriminant_ne_zero <|
    e'.trans (RingEquiv.ofClass e).toRatAlgEquiv⟩

end AlgebraicGeometry.Scheme
