import LeanBridge.ForMathlib.AlgebraicGeometry.Scheme.NonsingularSmooth
import TauCeti.AlgebraicGeometry.Curves.TwoChartModel.ProjectiveEmbedding
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.ConstantExtension
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.VariableChange.Basic

/-!
# Elliptic curves as smooth projective curves of genus one

LMFDB `ec` defines an elliptic curve over a field `k` as a smooth projective curve of genus one
together with a distinguished `k`-rational point `O`. This is
`AlgebraicGeometry.Scheme.IsEllipticCurve O`, for a scheme `E` over `Spec k` and a section
`O : Spec k ⟶ E` of its structure morphism. It is built from what the trees provide for the notions
the knowl links: an algebraic curve over `k` (LMFDB `ag.curve`,
`AlgebraicGeometry.Scheme.IsAlgebraicCurveOver`), smooth over `k` (LMFDB `ag.curve.smooth`: for a
variety, geometric non-singularity is smoothness by
`AlgebraicGeometry.Scheme.isGeometricallyNonsingular_iff_smooth`), projective over `k` (Tau Ceti's
`AlgebraicGeometry.Scheme.IsProjectiveOver`), and of genus one (LMFDB `ag.curve.genus`:
`dim_k H¹(E, 𝒪_E) = 1`, Tau Ceti's `AlgebraicGeometry.Scheme.genus`).

LMFDB `ec.weierstrass_coeffs` adds three facts about a Weierstrass model `W` over `k`, whose
projective closure is Tau Ceti's projective model `W.projModel`, with the point at infinity
`W.projModelZero = [0 : 1 : 0]`. It is smooth exactly when its discriminant `Δ` is nonzero, through
Tau Ceti's `WeierstrassCurve.smooth_projModelOver_iff`, as `W.projModel` is a variety over `k`
whether it is smooth or not (the instance `W.projModel.IsVarietyOver k`). In this case it is an
elliptic curve with the point at infinity as base point. Two smooth Weierstrass models define
isomorphic elliptic curves exactly when they are isomorphic as Weierstrass models (LMFDB
`ec.weierstrass_isomorphism`), that is when a change of variables takes one to the other. This holds
for all Weierstrass models, smooth or not, and its forward implication is Tau Ceti's
`WeierstrassCurve.existsUnique_eq_eqToHom_comp_projModelVariableChangeIso_hom`.

That every elliptic curve in this sense is isomorphic to the projective model of a Weierstrass
model, over every field, is `AlgebraicGeometry.Scheme.IsEllipticCurve.isWeierstrassEllipticCurve` in
`LeanBridge.ForMathlib.AlgebraicGeometry.EllipticCurve.WeierstrassModel`.

## Main definitions

* `AlgebraicGeometry.Scheme.IsEllipticCurve` (LMFDB `ec`): an elliptic curve over a field `k`, a
  smooth projective algebraic curve over `k` of genus one with a `k`-rational point.

## Main results

* `AlgebraicGeometry.Scheme.IsEllipticCurve.finiteDimensional_cohomology_one`: the first cohomology
  of the structure sheaf of an elliptic curve is finite-dimensional.
* `AlgebraicGeometry.Scheme.IsEllipticCurve.genus_eq_one` (LMFDB `ec`): an elliptic curve has genus
  one.
* `AlgebraicGeometry.Scheme.IsEllipticCurve.isGeometricallyNonsingular` (LMFDB `ec`): an elliptic
  curve is geometrically non-singular.
* `AlgebraicGeometry.Scheme.IsEllipticCurve.of_iso`: being an elliptic curve is invariant under
  isomorphisms over `k` that carry the base point to the base point.
* `WeierstrassCurve.isGeometricallyNonsingular_projModel_iff` (LMFDB `ec.weierstrass_coeffs`): a
  Weierstrass model is smooth exactly when its discriminant is nonzero.
* `WeierstrassCurve.isEllipticCurve_projModelZero` (LMFDB `ec.weierstrass_coeffs`): a smooth
  Weierstrass model, with its point at infinity as base point, is an elliptic curve.
* `WeierstrassCurve.exists_iso_projModel_iff_exists_variableChange` (LMFDB `ec.weierstrass_coeffs`):
  two Weierstrass models, smooth or not, have projective models that are isomorphic over `k`, by an
  isomorphism carrying the point at infinity to the point at infinity, exactly when a change of
  variables takes one to the other. For smooth models, they define isomorphic elliptic curves.

## References

* J. H. Silverman, *The Arithmetic of Elliptic Curves*, 2nd ed., GTM 106, Springer, 2009,
  Sections III.1 and III.3.
-/

open CategoryTheory Limits TauCeti AlgebraicGeometry Scheme

universe u

variable {k : Type u} [Field k] {E E' : Scheme.{u}} [E.Over (Spec (.of k))]
  [E'.Over (Spec (.of k))] {O : Spec (.of k) ⟶ E} {O' : Spec (.of k) ⟶ E'}
  (W : WeierstrassCurve k) {W₁ W₂ : WeierstrassCurve k}

namespace AlgebraicGeometry.Scheme

variable (O) in
/-- An **elliptic curve** over a field `k` (LMFDB `ec`): a scheme `E` over `Spec k` that is a smooth
(LMFDB `ag.curve.smooth`) projective algebraic curve (LMFDB `ag.curve`) over `k` of genus one (LMFDB
`ag.curve.genus`), together with a `k`-rational point `O`, a section of the structure morphism
`E ⟶ Spec k`. The genus is `dim_k H¹(E, 𝒪_E)`, Tau Ceti's `AlgebraicGeometry.Scheme.genus`
(`AlgebraicGeometry.Scheme.IsEllipticCurve.genus_eq_one`). Smoothness is that of the structure
morphism, which for a variety is the geometric non-singularity of LMFDB `ag.curve.smooth`
(`AlgebraicGeometry.Scheme.IsEllipticCurve.isGeometricallyNonsingular`). -/
structure IsEllipticCurve : Prop where
  /-- `E` is an algebraic curve over `k`. -/
  isAlgebraicCurveOver : E.IsAlgebraicCurveOver k
  /-- `E` is smooth over `k`. -/
  smooth : Smooth (E ↘ Spec (.of k))
  /-- `E` is projective over `k`. -/
  isProjectiveOver : E.IsProjectiveOver k
  /-- `E` has genus one: `dim_k H¹(E, 𝒪_E) = 1`. -/
  finrank_cohomology_eq_one :
    Module.finrank k (Modules.Cohomology (InvertibleSheaf.trivial E).obj 1) = 1
  /-- `O` is a `k`-rational point of `E`. -/
  comp_over : O ≫ (E ↘ Spec (.of k)) = 𝟙 _

/-- **The first cohomology of the structure sheaf of an elliptic curve is finite-dimensional**: it
has dimension one over `k`, so the genus `AlgebraicGeometry.Scheme.genus` of `E`, which takes this
as an instance, is defined. -/
lemma IsEllipticCurve.finiteDimensional_cohomology_one (h : IsEllipticCurve O) :
    FiniteDimensional k (Modules.Cohomology (InvertibleSheaf.trivial E).obj 1) :=
  .of_finrank_eq_succ h.finrank_cohomology_eq_one

/-- **An elliptic curve has genus one** (LMFDB `ec`): its genus `dim_k H¹(E, 𝒪_E)`, Tau Ceti's
`AlgebraicGeometry.Scheme.genus`, is one. The finite-dimensionality that the genus takes as an
instance is `AlgebraicGeometry.Scheme.IsEllipticCurve.finiteDimensional_cohomology_one`. -/
lemma IsEllipticCurve.genus_eq_one (h : IsEllipticCurve O) :
    haveI : FiniteDimensional k (Modules.Cohomology (InvertibleSheaf.trivial E).obj 1) :=
      h.finiteDimensional_cohomology_one
    E.genus k = 1 :=
  h.finrank_cohomology_eq_one

/-- **An elliptic curve is geometrically non-singular** (LMFDB `ec`, `ag.curve.smooth`): its base
change to an algebraic closure of `k` is non-singular at all of its points. -/
lemma IsEllipticCurve.isGeometricallyNonsingular (h : IsEllipticCurve O) :
    E.IsGeometricallyNonsingular k :=
  have : E.IsAlgebraicCurveOver k := h.isAlgebraicCurveOver
  isGeometricallyNonsingular_iff_smooth.mpr h.smooth

/-- **Elliptic curves are invariant under isomorphism**: if `φ : E ≅ E'` is an isomorphism over `k`
carrying `O` to `O'`, and `E'` with `O'` is an elliptic curve, then so is `E` with `O`. -/
lemma IsEllipticCurve.of_iso (h : IsEllipticCurve O') (φ : E ≅ E')
    (hφ : φ.hom ≫ (E' ↘ Spec (.of k)) = E ↘ Spec (.of k)) (hO : O ≫ φ.hom = O') :
    IsEllipticCurve O := by
  have : E'.IsAlgebraicCurveOver k := h.isAlgebraicCurveOver
  have : E'.IsProjectiveOver k := h.isProjectiveOver
  have : φ.hom.IsOver (Spec (.of k)) := ⟨hφ⟩
  have H : IsPullback φ.hom (E ↘ Spec (.of k)) (E' ↘ Spec (.of k)) (𝟙 _) :=
    .of_horiz_isIso ⟨by rw [hφ, Category.comp_id]⟩
  refine ⟨{ toGeometricallyIntegral := MorphismProperty.of_isPullback H inferInstance
            toIsSeparated := MorphismProperty.of_isPullback H inferInstance
            toLocallyOfFiniteType := MorphismProperty.of_isPullback H inferInstance
            toQuasiCompact := MorphismProperty.of_isPullback H inferInstance
            topologicalKrullDim_eq_one :=
              (IsHomeomorph.topologicalKrullDim_eq _ φ.hom.homeomorph.isHomeomorph).trans
                (IsAlgebraicCurveOver.topologicalKrullDim_eq_one k) },
    MorphismProperty.of_isPullback H h.smooth, .of_isClosedImmersion k φ.hom,
    (φ.hom.finrank_cohomology_trivial_of_isIso k 1).trans h.finrank_cohomology_eq_one, ?_⟩
  rw [← hφ, ← Category.assoc, hO, h.comp_over]

end AlgebraicGeometry.Scheme

namespace WeierstrassCurve

instance : W.projModel.IsVarietyOver k := {}

/-- **A Weierstrass model is smooth exactly when its discriminant is nonzero** (LMFDB
`ec.weierstrass_coeffs`): the projective closure `W.projModel` of a Weierstrass model `W` over `k`
is smooth (LMFDB `ag.curve.smooth`), that is geometrically non-singular, exactly when `Δ ≠ 0`. -/
lemma isGeometricallyNonsingular_projModel_iff :
    W.projModel.IsGeometricallyNonsingular k ↔ W.Δ ≠ 0 := by
  rw [isGeometricallyNonsingular_iff_smooth, over_projModel, smooth_projModelOver_iff,
    isElliptic_iff, isUnit_iff_ne_zero]

/-- **A smooth Weierstrass model is an elliptic curve** (LMFDB `ec.weierstrass_coeffs`): for a
Weierstrass model `W` over `k` with `Δ ≠ 0`, its projective closure `W.projModel`, with the point at
infinity `[0 : 1 : 0]` as base point, is an elliptic curve over `k` (LMFDB `ec`). -/
lemma isEllipticCurve_projModelZero [W.IsElliptic] : IsEllipticCurve W.projModelZero where
  isAlgebraicCurveOver := IsCurveOver.isAlgebraicCurveOver
  smooth := SmoothOfRelativeDimension.smooth 1 _
  isProjectiveOver := inferInstance
  finrank_cohomology_eq_one := W.genus_projModel
  comp_over := W.projModelZero_projModelOver

/-- **Two Weierstrass models define isomorphic pointed curves exactly when they are isomorphic as
Weierstrass models** (LMFDB `ec.weierstrass_coeffs`, `ec.weierstrass_isomorphism`; Silverman
III.3.1(b)): for Weierstrass models `W₁` and `W₂` over `k`, smooth or not, there is an isomorphism
`W₁.projModel ≅ W₂.projModel` over `k` carrying the point at infinity to the point at infinity
exactly when some change of variables takes `W₁` to `W₂`. For smooth models, these are the
isomorphisms of elliptic curves (LMFDB `ec`). The forward implication is Tau Ceti's
`WeierstrassCurve.existsUnique_eq_eqToHom_comp_projModelVariableChangeIso_hom`. -/
lemma exists_iso_projModel_iff_exists_variableChange : (∃ φ : W₁.projModel ≅ W₂.projModel,
    φ.hom ≫ W₂.projModelOver = W₁.projModelOver ∧ W₁.projModelZero ≫ φ.hom = W₂.projModelZero) ↔
    ∃ C : VariableChange k, C • W₁ = W₂ := by
  refine ⟨fun ⟨φ, hφ, hO⟩ ↦ ?_, fun ⟨C, hC⟩ ↦ ?_⟩
  · rcases existsUnique_eq_eqToHom_comp_projModelVariableChangeIso_hom φ hφ hO with ⟨C, ⟨hC, -⟩, -⟩
    exact ⟨C⁻¹, inv_smul_eq_iff.mpr hC.symm⟩
  · subst hC
    exact ⟨(W₁.projModelVariableChangeIso C).symm,
      by rw [Iso.symm_hom, Iso.inv_comp_eq, projModelVariableChangeIso_hom_projModelOver],
      by rw [Iso.symm_hom, Iso.comp_inv_eq, projModelZero_projModelVariableChangeIso_hom]⟩

end WeierstrassCurve
