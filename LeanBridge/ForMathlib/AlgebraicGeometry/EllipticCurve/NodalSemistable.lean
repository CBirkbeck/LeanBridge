import LeanBridge.ForMathlib.AlgebraicGeometry.Curve.SemistableIrreducible
import LeanBridge.ForMathlib.AlgebraicGeometry.EllipticCurve.NodalProjModel
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Integral

/-!
# Semistable reduction at multiplicative reduction

For an elliptic curve over the fraction field of a discrete valuation ring with a minimal
Weierstrass equation of multiplicative reduction, the projective model of the equation is a proper
flat model whose geometric special fibre is at worst nodal
(`WeierstrassCurve.HasMultiplicativeReduction.affineAtWorstNodal_geometricSpecialFiber`). This file
proves the remaining condition of LMFDB `g2c.semistable_reduction`, on the components of geometric
genus zero: the geometric special fibre is the projective nodal cubic, an integral scheme (Tau
Ceti's `WeierstrassCurve.geometricallyIntegral_projModelOver`) that is not smooth, since its
discriminant vanishes (Tau Ceti's `WeierstrassCurve.smooth_projModelOver_iff`). So it has a node,
and an integral nodal curve with a node is semistable
(`AlgebraicGeometry.Scheme.isSemistableOver_of_isIntegral`). No conductor and no Tate's algorithm
are used.

## Main results

* `WeierstrassCurve.HasMultiplicativeReduction.isSemistableOver_geometricSpecialFiber`: at
  multiplicative reduction, the geometric special fibre of the projective model of a minimal
  equation is semistable.
* `WeierstrassCurve.HasMultiplicativeReduction.hasSemistableReduction_weierstrassModel` (LMFDB
  `g2c.semistable_reduction`): at multiplicative reduction, the curve has semistable reduction.

## References

* J. H. Silverman, *The Arithmetic of Elliptic Curves*, VII.5.
* Q. Liu, *Algebraic Geometry and Arithmetic Curves*, 10.3.
-/

open CategoryTheory TauCeti AlgebraicGeometry IsLocalRing Limits Scheme

universe u

variable {R K : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K]
  [Algebra R K] [IsFractionRing R K] {V : WeierstrassCurve K}

namespace WeierstrassCurve

/-- **At multiplicative reduction, the geometric special fibre of the projective model of a minimal
equation is semistable** (LMFDB `g2c.semistable_reduction`): it is the projective nodal cubic over
an algebraic closure of the residue field, an integral curve with a node, whose normalisation has
two points over the node. -/
lemma HasMultiplicativeReduction.isSemistableOver_geometricSpecialFiber [IsMinimal R V]
    (h : V.HasMultiplicativeReduction R) :
    ((V.integralModel R).weierstrassModel R
      (V.baseChange_integralModel_eq R)).geometricSpecialFiber.IsSemistableOver
        (AlgebraicClosure (ResidueField R)) := by
  let M : Model R K V.projModel V.projModelOver :=
    (V.integralModel R).weierstrassModel R (V.baseChange_integralModel_eq R)
  have hn : AffineAtWorstNodalOfRelativeDimensionOne
      (M.geometricSpecialFiber ↘ Spec (.of (AlgebraicClosure (ResidueField R)))) :=
    h.affineAtWorstNodal_geometricSpecialFiber
  have : SyntomicOfRelativeDimension 1
      (M.geometricSpecialFiber ↘ Spec (.of (AlgebraicClosure (ResidueField R)))) := hn.syntomic
  have : GeometricallyIntegral M.toBase :=
    inferInstanceAs (GeometricallyIntegral (V.integralModel R).projModelOver)
  have : AlgebraicGeometry.IsIntegral M.geometricSpecialFiber :=
    GeometricallyIntegral.geometrically_isIntegral _ _ _ (.of_hasPullback _ _)
  rw [hasMultiplicativeReduction_iff_hasNode, hasNode_iff] at h
  have hW : (V.integralModel R).map (algebraMap R (AlgebraicClosure (ResidueField R))) =
      (V.reduction R).map (algebraMap (ResidueField R) _) := by
    rw [IsScalarTower.algebraMap_eq R (ResidueField R), reduction, map_map]
    rfl
  have hs : ¬Smooth (M.geometricSpecialFiber ↘ Spec (.of (AlgebraicClosure (ResidueField R)))) :=
    fun hs ↦ by
      have : Smooth (pullback.snd (V.integralModel R).projModelOver
          (Spec.map (CommRingCat.ofHom (algebraMap R (AlgebraicClosure (ResidueField R)))))) := hs
      have hE : ((V.integralModel R).map
          (algebraMap R (AlgebraicClosure (ResidueField R)))).IsElliptic := by
        rw [← smooth_projModelOver_iff, ← ((V.integralModel R).isPullback_projModelBaseChange
          (algebraMap R (AlgebraicClosure (ResidueField R)))).isoPullback_hom_snd]
        infer_instance
      have hu : IsUnit ((V.reduction R).map (algebraMap (ResidueField R) _)).Δ := hW ▸ hE.isUnit
      rw [map_Δ, h.1, map_zero] at hu
      exact not_isUnit_zero hu
  have hx : ∃ x, x ∉ (M.geometricSpecialFiber ↘
      Spec (.of (AlgebraicClosure (ResidueField R)))).smoothLocus := by
    by_contra hc
    push Not at hc
    exact hs (Hom.smoothLocus_eq_top_iff.mp (eq_top_iff.mpr fun x _ ↦ hc x))
  rcases hx with ⟨x, hx⟩
  exact isSemistableOver_of_isIntegral hn
    ((mem_support_singularLocus_iff_notMem_smoothLocus _ x).mpr hx)

/-- **At multiplicative reduction, an elliptic curve has semistable reduction** (LMFDB
`g2c.semistable_reduction`): for a minimal equation over a discrete valuation ring with
multiplicative reduction, the projective model of the integral model is a proper flat model whose
geometric special fibre is semistable. -/
lemma HasMultiplicativeReduction.hasSemistableReduction_weierstrassModel
    (h : V.HasMultiplicativeReduction R) : HasSemistableReduction R V.projModelOver := by
  have : IsMinimal R V := h.toIsMinimal
  exact ⟨_, isProper_weierstrassModel _ _, h.isSemistableOver_geometricSpecialFiber⟩

end WeierstrassCurve
