import LeanBridge.ForMathlib.AlgebraicGeometry.EllipticCurve.WeierstrassModel
import LeanBridge.ForMathlib.AlgebraicGeometry.GenusTwo.NonsingularCoordinates

/-!
# Weierstrass coordinates under extension of the base field

Let `X` be a geometrically integral scheme over a field `K`, let `L / K` be an algebraic extension,
separable or not, and let `X_L = X ×_K Spec L` be the base change. If `x`, `y` are Weierstrass
coordinates of the function field `K(X)` for an equation `y² + h(x)y = f(x)` over `K`, then their
pullbacks to `X_L` are Weierstrass coordinates of `L(X_L)` for the same equation over `L`.

Indeed `L(X_L)` is the compositum `K(X) · L`, in which `K(X)` and `L` are linearly disjoint over
`K`. So the pullback of `x` is transcendental over `L` with `[L(X_L) : L(x)] = [K(X) : K(x)] = 2`,
and the pullbacks of `x` and `y` generate `L(X_L)` over `L`. Hence `y` is not in `L(x)`, as
otherwise this degree would be one.

## Main results

* `HyperellipticEquation.IsWeierstrassCoordinates.functionFieldMap_of_isPullback`: the pullbacks of
  Weierstrass coordinates to the base change are Weierstrass coordinates for the same equation.

## References

* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., GTM 254, Springer, 2009,
  Section 3.6.
-/

open CategoryTheory Polynomial AlgebraicGeometry Scheme

open scoped IntermediateField

universe u

variable {g : ℕ} {K L : Type u} [Field K] [Field L] [Algebra K L] [Algebra.IsAlgebraic K L]
  {E : HyperellipticEquation g K} {X P : Scheme.{u}} [X.Over (Spec (.of K))] [P.Over (Spec (.of L))]
  [IsIntegral X] [IsIntegral P] [GeometricallyIntegral (X ↘ Spec (.of K))] {f : P ⟶ X}
  [IsDominant f] {x y : X.functionField}

namespace HyperellipticEquation

/-- **Weierstrass coordinates pull back to Weierstrass coordinates under base change**: for a
geometrically integral scheme `X` over `K` and an algebraic extension `L / K`, if `x`, `y` are
Weierstrass coordinates of `K(X)` for `y² + h(x)y = f(x)`, then their pullbacks to `X_L` are
Weierstrass coordinates of `L(X_L)` for the same equation over `L`. -/
lemma IsWeierstrassCoordinates.functionFieldMap_of_isPullback (H : IsPullback f (P ↘ Spec (.of L))
    (X ↘ Spec (.of K)) (Spec.map (CommRingCat.ofHom (algebraMap K L))))
    (hW : E.IsWeierstrassCoordinates x y) : (E.map (algebraMap K L)).IsWeierstrassCoordinates
      (f.functionFieldMap x) (f.functionFieldMap y) := by
  have : FiniteDimensional K⟮x⟯ X.functionField :=
    Module.finite_of_finrank_eq_succ hW.finrank_adjoin
  have hdeg : Module.finrank L⟮f.functionFieldMap x⟯ P.functionField = 2 :=
    (finrank_adjoin_functionFieldMap_of_isPullback H x).trans hW.finrank_adjoin
  have hφ : f.functionFieldMap.hom.comp (algebraMap K X.functionField) =
      (algebraMap L P.functionField).comp (algebraMap K L) :=
    RingHom.ext fun c ↦ functionFieldMap_algebraMap_of_isPullback H c
  have hmap (p : K[X]) :
      f.functionFieldMap (aeval x p) = aeval (f.functionFieldMap x) (p.map (algebraMap K L)) := by
    rw [aeval_def, aeval_def, eval₂_map, ← hφ]
    exact hom_eval₂ ..
  refine ⟨transcendental_functionFieldMap_of_isPullback H hW.transcendental, hdeg, fun h ↦ ?_, ?_⟩
  · have htop : L⟮f.functionFieldMap x⟯ = ⊤ := top_le_iff.mp <|
      (adjoin_functionFieldMap_eq_top_of_isPullback H hW.adjoin_eq_top).ge.trans <|
        IntermediateField.adjoin_le_iff.mpr <|
          Set.pair_subset (IntermediateField.mem_adjoin_simple_self L _) h
    rw [htop, IntermediateField.finrank_top] at hdeg
    omega
  · rw [map_h, map_f, ← hmap, ← hmap, ← hW.equation]
    simp

end HyperellipticEquation
