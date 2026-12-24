import LeanBridge.ForMathlib.FieldTheory.FunctionField.Hyperelliptic.WeierstrassPoint
import TauCeti.AlgebraicGeometry.Curves.Category
import TauCeti.AlgebraicGeometry.Morphisms.Separated
import TauCeti.AlgebraicGeometry.Scheme.Place.Proper

/-!
# Rational Weierstrass points of a regular proper curve

For a regular proper curve `X` over a field `k`, such as a smooth projective curve, the closed
points of `X` are its codimension-one points, which correspond to the places of its function field
`k(X)` (Tau Ceti's `TauCeti.AlgebraicGeometry.CodimensionOnePoint.equivPlace`), the degree of a
place being the residue degree of its point. The `k`-rational points of `X` are its closed points
with residue field `k`, those of residue degree one, so they correspond to the places of degree
one. Hence the rational Weierstrass points of `k(X)` (LMFDB `g2c.num_rat_wpts`) are the
`k`-rational points of `X` whose place ramifies in a double cover of the projective line defined
over `k`.

## Main results

* `LeanBridge.ncard_setOfPred_toPlace_mem_weierstrassPlaces_and_residueDegree_eq_one` (LMFDB
  `g2c.num_rat_wpts`): the `k`-rational points of `X` that are Weierstrass points are as many as
  the rational Weierstrass points of `k(X)`.

## References

* Q. Liu, *Algebraic Geometry and Arithmetic Curves*, Oxford University Press, 2002, Section 3.2.
-/

open TauCeti AlgebraicGeometry Scheme

namespace LeanBridge

universe u

variable {k : Type u} [Field k]

/-- **The rational Weierstrass points of a regular proper curve** (LMFDB `g2c.num_rat_wpts`): for a
regular proper curve `X` over `k`, the closed points of `X` with residue field `k` whose place is a
Weierstrass place of `k(X)` are as many as the rational Weierstrass points of `k(X)`. -/
lemma ncard_setOfPred_toPlace_mem_weierstrassPlaces_and_residueDegree_eq_one
    (X : RegularProperCurveCat k) : {y : CodimensionOnePoint X.toScheme |
      X.toScheme.toPlace y.1 ∈ weierstrassPlaces k X.toScheme.functionField ∧
        (X.toScheme ↘ Spec (.of k)).residueDegree y.1 = 1}.ncard =
      numRationalWeierstrassPoints k X.toScheme.functionField := by
  have : X.toScheme.IsSeparated := .of_isSeparated (X.toScheme ↘ Spec (.of k))
  let e : CodimensionOnePoint X.toScheme ≃ Place k X.toScheme.functionField :=
    CodimensionOnePoint.equivPlace (IsCurveOver.valuativeCriterion_existence k _)
      (IsCurveOver.coheight_le_one (k := k))
  rw [numRationalWeierstrassPoints,
    ← Set.ncard_preimage_of_injective_subset_range e.injective fun P _ ↦ e.surjective P]
  congr 1
  ext y
  simp [e]

end LeanBridge
