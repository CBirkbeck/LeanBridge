import TauCeti.Geometry.Manifold.Riemannian.Covering.CartanHadamard
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Basic
import TauCeti.Geometry.Manifold.Riemannian.Jacobi.Exponential.Metric.Basic

/-!
# Cartan's theorem in constant curvature `κ ≤ 0`

Let `M` and `N` be complete, simply connected Riemannian manifolds without boundary, of the same
constant sectional curvature `κ ≤ 0`. By the Cartan–Hadamard theorem (Tau Ceti's
`cartanHadamardDiffeomorph`), the exponential maps `exp_p : T_p M → M` and `exp_q : T_q N → N` are
diffeomorphisms. Cartan's theorem says that for every linear isometry `L : T_p M ≃ T_q N` the
diffeomorphism `exp_q ∘ L ∘ exp_p⁻¹ : M ≃ N` is a Riemannian isometry. Applied with hyperbolic space
as `N`, it gives the uniqueness of hyperbolic space among the complete, simply connected manifolds
of constant curvature `-1` (LMFDB `mf.bianchi.hyperbolic3space`).

The proof compares the pullbacks of the two metrics. By Tau Ceti's Jacobi field computation
(`inner_mfderiv_riemannianExp_of_hasSectionalCurvatureAt`), the pullback of the metric of `M` along
`exp_p` at `u ∈ T_p M` is determined by `κ`, `‖u‖`, the inner product of `T_p M` and the orthogonal
projection onto the line `ℝ ∙ u`, and `L` preserves all of them.

## Main definitions

* `Manifold.cartanIsometry`: the Riemannian isometry `exp_q ∘ L ∘ exp_p⁻¹ : M ≃ N`.

## Main results

* `Manifold.inner_mfderiv_riemannianExp_linearIsometryEquiv`: a linear isometry `L : T_p M ≃ T_q N`
  carries the pullback of the metric of `M` along `exp_p` to that of `N` along `exp_q`.
* `Manifold.cartanIsometry_riemannianExp`: `cartanIsometry` sends `exp_p v` to `exp_q (L v)`.

## References

* M. P. do Carmo, *Riemannian Geometry*, Birkhäuser (1992), Chapter 8, §2 (Cartan's theorem) and §4
  (the theorem of Killing and Hopf).
-/

open Bundle CovariantDerivative Filter Set TauCeti Manifold

open scoped ContDiff InnerProductSpace Topology

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*} [EMetricSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]
  [CompleteSpace M] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'} [J.Boundaryless] {N : Type*}
  [EMetricSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J ∞ F (fun y : N ↦ TangentSpace J y)] [IsRiemannianManifold J N]
  [CompleteSpace N] {κ : ℝ} {p : M} {q : N} (L : TangentSpace I p ≃ₗᵢ[ℝ] TangentSpace J q)

/-- **The metric in exponential coordinates depends only on the curvature** (LMFDB
`mf.bianchi.hyperbolic3space`): if `M` and `N` are complete, of the same constant sectional
curvature, a linear isometry `L : T_p M ≃ T_q N` carries the pullback of the metric of `M` along
`exp_p` at `u` to that of `N` along `exp_q` at `L u`. -/
lemma inner_mfderiv_riemannianExp_linearIsometryEquiv
    (hM : (leviCivitaConnection I M).HasConstantSectionalCurvature
      (isMetricCompatible_leviCivitaConnection I) κ)
    (hN : (leviCivitaConnection J N).HasConstantSectionalCurvature
      (isMetricCompatible_leviCivitaConnection J) κ) (u a b : TangentSpace I p) :
    ⟪mfderiv 𝓘(ℝ, TangentSpace J q) J (riemannianExp J N q) (L u) (L a),
      mfderiv 𝓘(ℝ, TangentSpace J q) J (riemannianExp J N q) (L u) (L b)⟫_ℝ =
        ⟪mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) u a,
          mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) u b⟫_ℝ := by
  rw [inner_mfderiv_riemannianExp_of_hasSectionalCurvatureAt
      (expDomain_eq_univ_of_completeSpace (I := J) q ▸ mem_univ (L u)) (fun _ _ ↦ hN _),
    inner_mfderiv_riemannianExp_of_hasSectionalCurvatureAt
      (expDomain_eq_univ_of_completeSpace (I := I) p ▸ mem_univ u) (fun _ _ ↦ hM _)]
  have hP (c : TangentSpace I p) :
      (ℝ ∙ L u).starProjection (L c) = L ((ℝ ∙ u).starProjection c) := by
    rw [Submodule.starProjection_singleton, Submodule.starProjection_singleton, map_smul,
      L.inner_map_map, L.norm_map]
  rw [hP a, hP b, ← map_sub, ← map_sub, L.inner_map_map, L.inner_map_map, L.norm_map]

variable [SimplyConnectedSpace M] [SimplyConnectedSpace N] in
/-- **Cartan's theorem** for `κ ≤ 0`: if `M` and `N` are complete, simply connected and of the same
constant sectional curvature `κ ≤ 0`, then for a linear isometry `L : T_p M ≃ T_q N` the map
`exp_q ∘ L ∘ exp_p⁻¹` is a Riemannian isometry `M ≃ N` (LMFDB `mf.bianchi.hyperbolic3space`). -/
noncomputable def cartanIsometry (hM : (leviCivitaConnection I M).HasConstantSectionalCurvature
    (isMetricCompatible_leviCivitaConnection I) κ)
    (hN : (leviCivitaConnection J N).HasConstantSectionalCurvature
      (isMetricCompatible_leviCivitaConnection J) κ) (hκ : κ ≤ 0) : RiemannianIsometry I J M N where
  toDiffeomorph := ((cartanHadamardDiffeomorph (fun x u w huw ↦
    ((hM x).sectionalCurvature_eq u w huw).trans_le hκ) p).symm.trans
      L.toContinuousLinearEquiv.toDiffeomorph).trans <| cartanHadamardDiffeomorph (fun y u w huw ↦
        ((hN y).sectionalCurvature_eq u w huw).trans_le hκ) q
  inner_mfderiv' := by
    set CHp : TangentSpace I p ≃ₘ^∞⟮𝓘(ℝ, TangentSpace I p), I⟯ M := cartanHadamardDiffeomorph
      (fun x u w huw ↦ ((hM x).sectionalCurvature_eq u w huw).trans_le hκ) p with hCHp
    set CHq : TangentSpace J q ≃ₘ^∞⟮𝓘(ℝ, TangentSpace J q), J⟯ N := cartanHadamardDiffeomorph
      (fun y u w huw ↦ ((hN y).sectionalCurvature_eq u w huw).trans_le hκ) q with hCHq
    intro x
    rcases EquivLike.surjective CHp x with ⟨u, rfl⟩
    intro v w
    rcases (CHp.mfderivToContinuousLinearEquiv (by simp) u).surjective v with ⟨a, rfl⟩
    rcases (CHp.mfderivToContinuousLinearEquiv (by simp) u).surjective w with ⟨b, rfl⟩
    have hfg : ⇑CHq ∘ ⇑L.toContinuousLinearEquiv.toDiffeomorph =ᶠ[𝓝 u]
        ⇑((CHp.symm.trans L.toContinuousLinearEquiv.toDiffeomorph).trans CHq) ∘ ⇑CHp :=
      Eventually.of_forall fun v ↦ by simp
    rw [CHp.mfderivToContinuousLinearEquiv_apply, CHp.mfderivToContinuousLinearEquiv_apply,
      CHp.mfderiv_apply_mfderiv_of_comp_eventuallyEq (by simp) hfg,
      CHp.mfderiv_apply_mfderiv_of_comp_eventuallyEq (by simp) hfg, Diffeomorph.coe_trans,
      Function.comp_apply, Diffeomorph.coe_trans, Function.comp_apply, Diffeomorph.symm_apply_apply,
      ContinuousLinearEquiv.coe_toDiffeomorph, ContinuousLinearEquiv.mfderiv_eq, hCHp, hCHq,
      coe_cartanHadamardDiffeomorph, coe_cartanHadamardDiffeomorph]
    exact inner_mfderiv_riemannianExp_linearIsometryEquiv L hM hN u a b

variable [SimplyConnectedSpace M] [SimplyConnectedSpace N] in
/-- **The isometry of Cartan's theorem in exponential coordinates** (LMFDB
`mf.bianchi.hyperbolic3space`) is `L`: it sends `exp_p v` to `exp_q (L v)`. -/
lemma cartanIsometry_riemannianExp (hM : (leviCivitaConnection I M).HasConstantSectionalCurvature
    (isMetricCompatible_leviCivitaConnection I) κ)
    (hN : (leviCivitaConnection J N).HasConstantSectionalCurvature
      (isMetricCompatible_leviCivitaConnection J) κ) (hκ : κ ≤ 0) (v : TangentSpace I p) :
    cartanIsometry L hM hN hκ (riemannianExp I M p v) = riemannianExp J N q (L v) := by
  rw [← RiemannianIsometry.coe_toDiffeomorph]
  simp [cartanIsometry]

end Manifold
