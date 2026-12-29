import LeanBridge.ForMathlib.Geometry.Manifold.Riemannian.Isometry.ConstantCurvature
import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Bianchi.UpperHalfSpace
import TauCeti.Geometry.Manifold.Riemannian.Hyperbolic.UpperHalfSpace.Distance
import TauCeti.Geometry.Manifold.Riemannian.Hyperbolic.UpperHalfSpace.Metric
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Curvature
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Distance

/-!
# The theorem of Killing and Hopf for hyperbolic 3-space

Hyperbolic 3-space `ℋ₃`, the upper half-space `{(x, y) ∈ ℂ × ℝ | y > 0}` with the metric
`ds² = (dx₁² + dx₂² + dy²) / y²` where `x = x₁ + i x₂`, is a complete, simply connected Riemannian
manifold of dimension 3 and constant sectional curvature `-1`, and by the theorem of Killing and
Hopf it is the only one up to isometry (LMFDB `mf.bianchi.hyperbolic3space`). The LMFDB leaves out
the word "complete", without which the uniqueness fails: an open ball in `ℋ₃` is connected, simply
connected and of constant sectional curvature `-1`.

That `ℋ₃` has these properties is proved in Tau Ceti for hyperbolic space in every dimension: its
distance is complete since its isometries act transitively on it, it is contractible as a convex
open subset of `ℂ × ℝ`, and its sectional curvature is computed from the Levi-Civita connection
(`TauCeti.UpperHalfSpace.hasConstantSectionalCurvature`); its metric, with the completeness and the
curvature, is `TauCeti.UpperHalfSpace.hyperbolicMetric`. The uniqueness is Cartan's theorem
(`Manifold.cartanIsometry`): if `M` has these properties too, let `p` be a point of `M` and `z` a
point of `ℋ₃`. The tangent spaces `T_p M` and `T_z ℋ₃` both have dimension 3, so there is a linear
isometry `L : T_p M ≃ T_z ℋ₃`, and `exp_z ∘ L ∘ exp_p⁻¹` is an isometry `M ≃ ℋ₃`.

## Main definitions

* `HyperbolicThreeSpace.killingHopfIsometry` (LMFDB `mf.bianchi.hyperbolic3space`): the isometry
  `exp_z ∘ L ∘ exp_p⁻¹ : M ≃ ℋ₃`.

## Main results

* `HyperbolicThreeSpace.nonempty_riemannianIsometry_iff` (LMFDB `mf.bianchi.hyperbolic3space`): a
  Riemannian manifold without boundary is isometric to `ℋ₃` if and only if it is complete, simply
  connected, of dimension 3 and of constant sectional curvature `-1`.

## References

* M. P. do Carmo, *Riemannian Geometry*, Birkhäuser (1992), Chapter 8, §4.
-/

open Bundle CovariantDerivative Module TauCeti Manifold

open scoped ContDiff

namespace HyperbolicThreeSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*} [EMetricSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]

variable [CompleteSpace M] [SimplyConnectedSpace M] in
/-- **The isometry of the theorem of Killing and Hopf** (LMFDB `mf.bianchi.hyperbolic3space`): a
complete, simply connected Riemannian manifold `M` of dimension 3 and constant sectional curvature
`-1` is isometric to hyperbolic 3-space `ℋ₃`, by the map `exp_z ∘ L ∘ exp_p⁻¹` for a point `p` of
`M`, a point `z` of `ℋ₃` and a linear isometry `L : T_p M ≃ T_z ℋ₃`, the one that matches two
orthonormal bases. -/
noncomputable def killingHopfIsometry (hE : finrank ℝ E = 3)
    (hM : (leviCivitaConnection I M).HasConstantSectionalCurvature
      (isMetricCompatible_leviCivitaConnection I) (-1)) (p : M) (z : HyperbolicThreeSpace) :
    RiemannianIsometry I 𝓘(ℝ, WithLp 2 (ℂ × ℝ)) M HyperbolicThreeSpace :=
  cartanIsometry ((stdOrthonormalBasis ℝ (TangentSpace I p)).equiv
    (stdOrthonormalBasis ℝ (TangentSpace 𝓘(ℝ, WithLp 2 (ℂ × ℝ)) z)) <| finCongr <| by
      rw [finrank_tangentSpace, hE, finrank_tangentSpace, UpperHalfSpace.finrank_model,
        Complex.finrank_real_complex]) hM UpperHalfSpace.hasConstantSectionalCurvature (by simp)

/-- **The theorem of Killing and Hopf for hyperbolic 3-space** (LMFDB
`mf.bianchi.hyperbolic3space`): a Riemannian manifold `M` without boundary is isometric to `ℋ₃` if
and only if it is complete, simply connected, of dimension 3 and of constant sectional curvature
`-1`. So `ℋ₃` is a complete, simply connected Riemannian manifold of dimension 3 and constant
sectional curvature `-1` (take `M = ℋ₃`), and the only one up to isometry. -/
lemma nonempty_riemannianIsometry_iff :
    Nonempty (RiemannianIsometry I 𝓘(ℝ, WithLp 2 (ℂ × ℝ)) M HyperbolicThreeSpace) ↔
      CompleteSpace M ∧ SimplyConnectedSpace M ∧ finrank ℝ E = 3 ∧
      (leviCivitaConnection I M).HasConstantSectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) (-1) := by
  refine ⟨fun ⟨Φ⟩ ↦ ⟨(Φ : M ≃ᵢ HyperbolicThreeSpace).completeSpace,
    (Φ : M ≃ᵢ HyperbolicThreeSpace).toHomeomorph.toHomotopyEquiv.simplyConnectedSpace, ?_,
    (Φ.hasConstantSectionalCurvature_iff (-1)).mp UpperHalfSpace.hasConstantSectionalCurvature⟩,
    fun ⟨_, _, hE, hM⟩ ↦ ⟨killingHopfIsometry hE hM (Classical.arbitrary M)
      UpperHalfSpace.basePoint⟩⟩
  let p : M := Φ.symm UpperHalfSpace.basePoint
  rw [← finrank_tangentSpace (I := I) p,
    (Φ.mfderivToLinearIsometryEquiv p).toLinearEquiv.finrank_eq, finrank_tangentSpace,
    UpperHalfSpace.finrank_model, Complex.finrank_real_complex]

end HyperbolicThreeSpace
