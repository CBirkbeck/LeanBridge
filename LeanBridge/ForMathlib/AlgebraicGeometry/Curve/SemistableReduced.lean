import LeanBridge.ForMathlib.AlgebraicGeometry.Curve.SemistableReduction
import TauCeti.AlgebraicGeometry.Curves.Node.Reduced

/-!
# Semistable curves are geometrically reduced

LMFDB `g2c.semistable_reduction` asks the special fibre of a model of a curve to be a geometrically
reduced curve with at most nodal singularities, each of whose components of geometric genus zero
has at least two singular points, counted with multiplicity. LeanBridge's
`AlgebraicGeometry.Scheme.IsSemistableOver` states the nodal condition by Tau Ceti's
`TauCeti.AlgebraicGeometry.AffineAtWorstNodalOfRelativeDimensionOne` and leaves the reducedness as a
consequence. This file proves it: an at worst nodal morphism of relative dimension one to a reduced
scheme has reduced source, and all its base changes to fields are reduced (Tau Ceti's
`TauCeti.AlgebraicGeometry.AtWorstNodalOfRelativeDimensionOne.isReduced` and
`TauCeti.AlgebraicGeometry.AtWorstNodalOfRelativeDimensionOne.geometricallyReduced`). So a
semistable curve over a field is reduced and geometrically reduced, and a curve with semistable
reduction has a proper model whose geometric special fibre is reduced.

## Main results

* `AlgebraicGeometry.Scheme.IsSemistableOver.isReduced`: a semistable curve is reduced.
* `AlgebraicGeometry.Scheme.IsSemistableOver.geometricallyReduced`: a semistable curve is
  geometrically reduced.
* `AlgebraicGeometry.Scheme.HasSemistableReduction.exists_isReduced` (LMFDB
  `g2c.semistable_reduction`): a curve with semistable reduction has a proper model whose geometric
  special fibre is reduced.
-/

open CategoryTheory TauCeti AlgebraicGeometry

namespace AlgebraicGeometry.Scheme

universe u

variable {F : Type u} [Field F] {X : Scheme.{u}} [X.Over (Spec (.of F))]

lemma IsSemistableOver.atWorstNodal (h : X.IsSemistableOver F) :
    AtWorstNodalOfRelativeDimensionOne (X ↘ Spec (.of F)) := by
  rw [atWorstNodalOfRelativeDimensionOne_iff_of_iso_spec _ (Iso.refl _)]
  simpa using h.nodal

/-- **A semistable curve is reduced.** -/
lemma IsSemistableOver.isReduced (h : X.IsSemistableOver F) : IsReduced X :=
  h.atWorstNodal.isReduced

/-- **A semistable curve is geometrically reduced**: its base change to every field is reduced. -/
lemma IsSemistableOver.geometricallyReduced (h : X.IsSemistableOver F) :
    GeometricallyReduced (X ↘ Spec (.of F)) :=
  h.atWorstNodal.geometricallyReduced

variable {R K : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K]
  [Algebra R K] [IsFractionRing R K] {C : Scheme.{u}} {toK : C ⟶ Spec (.of K)}

/-- **A curve with semistable reduction has a proper model with reduced geometric special fibre**
(LMFDB `g2c.semistable_reduction`, which asks the special fibre to be geometrically reduced, a
condition read here on the geometric special fibre). -/
lemma HasSemistableReduction.exists_isReduced (h : HasSemistableReduction R toK) :
    ∃ M : Model R K C toK, M.IsProper ∧ IsReduced M.geometricSpecialFiber :=
  h.imp fun _ ↦ And.imp_right IsSemistableOver.isReduced

end AlgebraicGeometry.Scheme
