import LeanBridge.ForMathlib.AlgebraicGeometry.Curve.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import TauCeti.AlgebraicGeometry.Birational.KrullDimension
import TauCeti.AlgebraicGeometry.Curves.PlaneCurve.Smooth
import TauCeti.AlgebraicGeometry.Geometrically.Irreducible
import TauCeti.AlgebraicGeometry.Geometrically.Reduced
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ClosedImmersion

/-!
# Plane models of curves

A **plane model** of a smooth projective curve `X` over a field `k` (LMFDB `ag.plane_model`) is a
closed curve `G(x, y, z) = 0` in the projective plane `ℙ²_k` that is birational to `X`. Here the
equation `G ∈ k[X₀, X₁, X₂]` is homogeneous, the curve `G = 0` is Tau Ceti's projective plane curve
`Proj (k[X₀, X₁, X₂] ⧸ (G))` (`TauCeti.AlgebraicGeometry.projectivePlaneCurve`), and birationality
over `k` is Mathlib's `AlgebraicGeometry.Scheme.BirationalOver`. The curve `G = 0` is a closed
subscheme of `ℙ²_k = Proj k[X₀, X₁, X₂]`, through the closed immersion induced by the quotient map
`k[X₀, X₁, X₂] → k[X₀, X₁, X₂] ⧸ (G)` (Tau Ceti's `AlgebraicGeometry.Proj.isClosedImmersion_map`).
A curve in the LMFDB's sense (LMFDB `ag.curve`) is a variety, defined over the algebraic closure
`k̄` by a prime ideal (LMFDB `ag.variety`), that is a geometrically integral scheme over `k`; so the
curve `G = 0` of a plane model is geometrically integral over `k`. When `X` is an algebraic curve,
so is the curve `G = 0`, of dimension one as dimension is a birational invariant (Tau Ceti's
`AlgebraicGeometry.Scheme.Birational.topologicalKrullDim_eq_of_locallyOfFiniteType`).

A plane model is **singular** if `G` and its three partial derivatives have a common zero in
`ℙ²(k̄)`, that is a common nonzero zero in `k̄³` for the algebraic closure `k̄` of `k`, and
**smooth** otherwise. A smooth plane model is a smooth scheme of relative dimension one over `k`
(Tau Ceti's `TauCeti.AlgebraicGeometry.projectivePlaneCurve.smoothOfRelativeDimension`). Every
geometrically integral plane curve `G = 0` is a plane model of itself. Over an algebraically closed
field, the plane curve of every irreducible `G` is geometrically integral: the line `X₀ = 0` is then
a smooth plane model, and the cuspidal cubic `X₀ X₁² + X₂³ = 0`, singular at `(1 : 0 : 0)`, a
singular one.

## Main definitions

* `AlgebraicGeometry.Scheme.PlaneModel` (LMFDB `ag.plane_model`): a plane model of `X`.
* `AlgebraicGeometry.Scheme.PlaneModel.IsSingular` and
  `AlgebraicGeometry.Scheme.PlaneModel.IsSmooth` (LMFDB `ag.plane_model`).
* `AlgebraicGeometry.Scheme.PlaneModel.toProjectivePlane`: the closed immersion of the plane curve
  `G = 0` into `ℙ²_k`.
* `AlgebraicGeometry.Scheme.PlaneModel.ofEquation`: a geometrically integral plane curve `G = 0` as
  a plane model of itself.

## Main results

* The instance `IsClosedImmersion M.toProjectivePlane`: a plane model is a closed subscheme of
  `ℙ²_k`.
* `AlgebraicGeometry.Scheme.PlaneModel.isAlgebraicCurveOver`: a plane model of an algebraic curve is
  an algebraic curve.
* `AlgebraicGeometry.Scheme.PlaneModel.IsSmooth.smoothOfRelativeDimension`: a smooth plane model is
  smooth of relative dimension one over `k`.
* `AlgebraicGeometry.Scheme.PlaneModel.geometricallyIntegral_of_isAlgClosed`: over an algebraically
  closed field, the plane curve of an irreducible homogeneous polynomial is geometrically integral.
* `AlgebraicGeometry.Scheme.PlaneModel.isSmooth_ofEquation_X`: the line `X₀ = 0` is a smooth plane
  model.
* `AlgebraicGeometry.Scheme.PlaneModel.isSingular_ofEquation_cusp`: the cuspidal cubic
  `X₀ X₁² + X₂³ = 0` is a singular plane model.

## References

* W. Fulton, *Algebraic Curves*, Chapter 3, Section 1, and Chapter 4, Section 2.
-/

open CategoryTheory MvPolynomial TauCeti AlgebraicGeometry

attribute [local instance] MvPolynomial.gradedAlgebra

universe u

namespace AlgebraicGeometry.Scheme

variable {k : Type u} [Field k]

section

variable {X : Scheme.{u}} [X.Over (Spec (.of k))]

variable (k X) in
/-- A **plane model** (LMFDB `ag.plane_model`) of a scheme `X` over a field `k`, such as a smooth
projective curve: a projective plane curve `G = 0`, for a homogeneous polynomial
`G ∈ k[X₀, X₁, X₂]` of degree `d`, that is geometrically integral over `k`, as a curve is
(LMFDB `ag.curve`), and birational to `X` over `k`. The curve `G = 0` is Tau Ceti's
`Proj (k[X₀, X₁, X₂] ⧸ (G))` (`TauCeti.AlgebraicGeometry.projectivePlaneCurve`), a closed subscheme
of `ℙ²_k` (`PlaneModel.toProjectivePlane`), and an algebraic curve when `X` is one
(`PlaneModel.isAlgebraicCurveOver`). -/
structure PlaneModel where
  /-- The degree `d` of the equation. -/
  degree : ℕ
  /-- The equation `G(X₀, X₁, X₂) = 0` of the model. -/
  equation : MvPolynomial (Fin 3) k
  /-- The equation is homogeneous of degree `d`. -/
  isHomogeneous : equation.IsHomogeneous degree
  /-- The plane curve `G = 0` is geometrically integral over `k`. -/
  geometricallyIntegral : GeometricallyIntegral (projectivePlaneCurve isHomogeneous ↘ Spec (.of k))
  /-- The plane curve `G = 0` is birational to `X` over `k`. -/
  birationalOver :
    BirationalOver (projectivePlaneCurve isHomogeneous ↘ Spec (.of k)) (X ↘ Spec (.of k))

namespace PlaneModel

variable (M : X.PlaneModel k)

/-- A plane model is **singular** (LMFDB `ag.plane_model`) if the zero locus in `ℙ²_{k̄}` of its
equation `G` and of the partial derivatives of `G` is nonempty: `G` and its three partial
derivatives have a common nonzero zero `b ∈ k̄³`, for the algebraic closure `k̄` of `k`. -/
def IsSingular : Prop :=
  ∃ b : Fin 3 → AlgebraicClosure k, b ≠ 0 ∧ aeval b M.equation = 0 ∧
    ∀ j, aeval b (pderiv j M.equation) = 0

/-- A plane model is **smooth** (LMFDB `ag.plane_model`) if it is not singular: its equation `G`
and the partial derivatives of `G` have no common zero in `ℙ²_{k̄}`. Then the plane curve `G = 0`
is a smooth scheme of relative dimension one over `k`
(`PlaneModel.IsSmooth.smoothOfRelativeDimension`). -/
def IsSmooth : Prop :=
  ¬M.IsSingular

/-- The closed immersion of the plane curve `G = 0` of a plane model into the projective plane
`ℙ²_k = Proj k[X₀, X₁, X₂]`, induced by the quotient map `k[X₀, X₁, X₂] → k[X₀, X₁, X₂] ⧸ (G)`. -/
noncomputable def toProjectivePlane :
    projectivePlaneCurve M.isHomogeneous ⟶ Proj (homogeneousSubmodule (Fin 3) k) :=
  Proj.map ⟨Ideal.Quotient.mk _, fun hx ↦ (GradedAlgebra.mem_quotientPiece_iff _ _).mpr
    ⟨_, hx, rfl⟩⟩ (HomogeneousIdeal.irrelevant_le_map_of_surjective _ Ideal.Quotient.mk_surjective)

instance : IsClosedImmersion M.toProjectivePlane :=
  Proj.isClosedImmersion_map _ _ Ideal.Quotient.mk_surjective

variable [X.IsAlgebraicCurveOver k] in
/-- **A plane model of a curve is a curve**: the plane curve `G = 0` of a plane model of an
algebraic curve `X` over `k` is an algebraic curve over `k` (LMFDB `ag.curve`), dimension being a
birational invariant. It is proper over `k`, so also a curve in Tau Ceti's sense
(`AlgebraicGeometry.Scheme.IsCurveOver`). -/
lemma isAlgebraicCurveOver : (projectivePlaneCurve M.isHomogeneous).IsAlgebraicCurveOver k := by
  have : GeometricallyIntegral (projectivePlaneCurve M.isHomogeneous ↘ Spec (.of k)) :=
    M.geometricallyIntegral
  have : IsIntegral X := IsVarietyOver.isIntegral k
  exact { topologicalKrullDim_eq_one := (Birational.topologicalKrullDim_eq_of_locallyOfFiniteType
    ⟨M.birationalOver.choose⟩ (projectivePlaneCurve M.isHomogeneous ↘ Spec (.of k))
    (X ↘ Spec (.of k))).trans (IsAlgebraicCurveOver.topologicalKrullDim_eq_one k) }

variable {M} in
/-- **A smooth plane model is smooth of relative dimension one** over `k` (Tau Ceti's
`TauCeti.AlgebraicGeometry.projectivePlaneCurve.smoothOfRelativeDimension`). -/
lemma IsSmooth.smoothOfRelativeDimension (hM : M.IsSmooth) :
    SmoothOfRelativeDimension 1 (projectivePlaneCurve M.isHomogeneous ↘ Spec (.of k)) :=
  projectivePlaneCurve.smoothOfRelativeDimension (K := AlgebraicClosure k) M.isHomogeneous
    fun b hb h0 ↦ not_forall.mp fun h ↦ hM ⟨b, hb, h0, h⟩

end PlaneModel

end

namespace PlaneModel

variable {G : MvPolynomial (Fin 3) k} {d : ℕ}

variable [IsAlgClosed k] in
/-- **Over an algebraically closed field, an irreducible plane curve is geometrically integral**:
the plane curve `G = 0` of an irreducible homogeneous `G` is integral, geometrically reduced as `k`
is perfect, and geometrically irreducible as `k` is separably closed and the curve has a dense
affine chart `D₊(Xᵢ)` whose spectrum is irreducible. -/
lemma geometricallyIntegral_of_isAlgClosed (hG : G.IsHomogeneous d) (hirr : Irreducible G) :
    GeometricallyIntegral (projectivePlaneCurve hG ↘ Spec (.of k)) := by
  have : Fact (Irreducible G) := ⟨hirr⟩
  have : IrreducibleSpace (projectivePlaneCurve hG) := irreducibleSpace_of_isIntegral _
  rcases projectivePlaneCurve.exists_not_dvd_X hirr with ⟨i, hi⟩
  have : IsDomain (HomogeneousLocalization.Away (projectivePlaneCurve.ideal hG).quotientGrading
      (Ideal.Quotient.mk (projectivePlaneCurve.ideal hG).toIdeal (X i))) :=
    projectivePlaneCurve.isDomain_away hi
  have : IsDominant
      (Proj.awayι _ _ ((projectivePlaneCurve.ideal hG).mk_X_mem_quotientGrading i) one_pos) :=
    ⟨(Hom.isOpenEmbedding _).isOpen_range.dense (Set.range_nonempty _)⟩
  have : GeometricallyIrreducible (projectivePlaneCurve hG ↘ Spec (.of k)) :=
    GeometricallyIrreducible.of_comp_isDominant
      (Proj.awayι _ _ ((projectivePlaneCurve.ideal hG).mk_X_mem_quotientGrading i) one_pos) _
  exact .of_geometricallyReduced_of_geometricallyIrreducible _

/-- The projective plane curve `G = 0` of a homogeneous polynomial `G`, when it is geometrically
integral, is a plane model of itself. -/
def ofEquation (hG : G.IsHomogeneous d)
    (h : GeometricallyIntegral (projectivePlaneCurve hG ↘ Spec (.of k))) :
    (projectivePlaneCurve hG).PlaneModel k :=
  ⟨d, G, hG, h, .refl _⟩

lemma isHomogeneous_cusp : (X 0 * X 1 ^ 2 + X 2 ^ 3 : MvPolynomial (Fin 3) k).IsHomogeneous 3 :=
  ((isHomogeneous_X k 0).mul ((isHomogeneous_X k 1).pow 2)).add ((isHomogeneous_X k 2).pow 3)

lemma irreducible_cusp : Irreducible (X 0 * X 1 ^ 2 + X 2 ^ 3 : MvPolynomial (Fin 3) k) := by
  have h : IsRelPrime ((X 0 : MvPolynomial (Fin 2) k) ^ 2) (X 1 ^ 3) :=
    (prime_X.irreducible.isRelPrime_iff_not_dvd.mpr fun h ↦ absurd (X_dvd_X.mp h) (by decide)
      ).pow_left.pow_right
  rw [← MulEquiv.irreducible_iff (finSuccEquiv k 2), ← Fin.succ_zero_eq_one',
    ← Fin.succ_one_eq_two', map_add, map_mul, map_pow, map_pow, finSuccEquiv_X_zero,
    finSuccEquiv_X_succ, finSuccEquiv_X_succ, ← map_pow, ← map_pow, mul_comm]
  exact Polynomial.irreducible_C_mul_X_add_C (pow_ne_zero 2 (X_ne_zero 0)) h

variable [IsAlgClosed k]

/-- **The line `X₀ = 0` is a smooth plane model** of itself, over an algebraically closed field. -/
lemma isSmooth_ofEquation_X : (ofEquation (isHomogeneous_X k 0)
    (geometricallyIntegral_of_isAlgClosed _ prime_X.irreducible)).IsSmooth := by
  rintro ⟨b, -, -, h⟩
  simpa [ofEquation] using h 0

/-- **The cuspidal cubic `X₀ X₁² + X₂³ = 0` is a singular plane model** of itself, over an
algebraically closed field: its equation and the three partial derivatives vanish at
`(1 : 0 : 0)`. -/
lemma isSingular_ofEquation_cusp : (ofEquation isHomogeneous_cusp
    (geometricallyIntegral_of_isAlgClosed (k := k) _ irreducible_cusp)).IsSingular := by
  refine ⟨![1, 0, 0], fun h ↦ one_ne_zero (congrFun h 0), by simp [ofEquation], fun j ↦ ?_⟩
  fin_cases j <;> simp [ofEquation]

end PlaneModel

end AlgebraicGeometry.Scheme
