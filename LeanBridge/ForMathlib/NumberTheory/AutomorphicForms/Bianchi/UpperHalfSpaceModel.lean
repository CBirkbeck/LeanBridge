import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Bianchi.MoebiusIsometry
import Mathlib.Algebra.QuaternionBasis
import TauCeti.Algebra.Central.Quaternion
import TauCeti.Algebra.CentralSimple.TensorProduct
import TauCeti.Geometry.Manifold.Riemannian.Hyperbolic.UpperHalfSpace.Distance

/-!
# The hyperbolic distance on `ℋ₃`, and the quaternions as complex matrices

On the upper half-space model `ℋ₃ = {(x, y) ∈ ℂ × ℝ | y > 0}` of hyperbolic 3-space, the distance
`d(P, P')` of the metric `ds² = (dx₁² + dx₂² + dy²) / y²` (Tau Ceti's instance
`MetricSpace (TauCeti.UpperHalfSpace ℂ)`, the infimum of the hyperbolic lengths of paths) between
`P = (x₁, x₂, y)` and `P' = (x'₁, x'₂, y')` is given by

`cosh d(P, P') = 1 + ((x₁ - x'₁)² + (x₂ - x'₂)² + (y - y')²) / (2yy')`

(LMFDB `mf.bianchi.hyperbolic3space`), which is Tau Ceti's `TauCeti.UpperHalfSpace.cosh_dist`
written in the coordinates `HyperbolicThreeSpace.coords`.

The LMFDB regards `ℋ₃` inside the quaternions `ℍ` through `(x, y) ↦ x + yj`
(`HyperbolicThreeSpace.toQuaternion`), and `ℍ` inside `M₂(ℂ)` through `x + yj ↦ !![x, -y; ȳ, x̄]`
for `x, y ∈ ℂ`, an embedding that respects the ring operations. It is the homomorphism of
`ℝ`-algebras sending the quaternion units `i`, `j`, `k` to `!![I, 0; 0, -I]`, `!![0, -1; 1, 0]` and
`!![0, -I; -I, 0]`, and it is injective as `ℍ` is a division ring; Tau Ceti's
`Quaternion.toComplexMatrix` is its conjugate by `!![1, 0; 0, -1]`, which sends `x + yj` to
`!![x, y; -ȳ, x̄]`. Its `ℂ`-linear extension is an isomorphism of `ℂ`-algebras `ℂ ⊗_ℝ ℍ ≃ M₂(ℂ)`: it
is injective as `ℂ ⊗_ℝ ℍ` is simple, `ℍ` being central simple over `ℝ`, and surjective as both sides
have dimension `4` over `ℂ`. That the action of `PSL(2, ℂ)` on `ℋ₃` is `z ↦ (az + b)(cz + d)⁻¹` in
`ℍ` is `HyperbolicThreeSpace.toQuaternion_smul`. The uniqueness of hyperbolic 3-space (Killing–Hopf)
is proved in `LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Bianchi.KillingHopf`.

## Main definitions

* `HyperbolicThreeSpace.quaternionEmbedding` (LMFDB `mf.bianchi.hyperbolic3space`): the embedding
  `x + yj ↦ !![x, -y; ȳ, x̄]` of `ℍ` in `M₂(ℂ)`.
* `HyperbolicThreeSpace.tensorQuaternionEquiv` (LMFDB `mf.bianchi.hyperbolic3space`): its `ℂ`-linear
  extension, an isomorphism `ℂ ⊗_ℝ ℍ ≃ M₂(ℂ)` of `ℂ`-algebras.

## Main results

* `HyperbolicThreeSpace.cosh_dist` (LMFDB `mf.bianchi.hyperbolic3space`): the hyperbolic distance
  in coordinates.
* `HyperbolicThreeSpace.quaternionEmbedding_add_mul` and
  `HyperbolicThreeSpace.quaternionEmbedding_coe` (LMFDB `mf.bianchi.hyperbolic3space`): the
  embedding sends `x + yj` to `!![x, -y; ȳ, x̄]`, and `x ∈ ℂ` to `!![x, 0; 0, x̄]`.
* `HyperbolicThreeSpace.quaternionEmbedding_injective` (LMFDB `mf.bianchi.hyperbolic3space`): it
  is injective.
* `HyperbolicThreeSpace.tensorQuaternionEquiv_tmul` (LMFDB `mf.bianchi.hyperbolic3space`): the
  isomorphism `ℂ ⊗_ℝ ℍ ≃ M₂(ℂ)` sends `x ⊗ q` to `x` times the image of `q` under the embedding.
* `HyperbolicThreeSpace.quaternionEmbedding_toQuaternion` (LMFDB `mf.bianchi.hyperbolic3space`):
  the matrix of a point `(x, y)` of `ℋ₃` is `!![x, -y; y, x̄]`.

## References

* J. Elstrodt, F. Grunewald and J. Mennicke, *Groups Acting on Hyperbolic Space*, Springer (1998),
  Chapter 1.
-/

open Complex Matrix Module Quaternion QuaternionAlgebra TauCeti WithLp

open scoped ComplexConjugate TensorProduct

namespace HyperbolicThreeSpace

variable (z w : HyperbolicThreeSpace) (x y : ℂ)

/-- **The hyperbolic distance on `ℋ₃`** (LMFDB `mf.bianchi.hyperbolic3space`): the distance
`d(P, P')` between `P = (x₁, x₂, y)` and `P' = (x'₁, x'₂, y')` of the metric
`ds² = (dx₁² + dx₂² + dy²) / y²` is given by
`cosh d(P, P') = 1 + ((x₁ - x'₁)² + (x₂ - x'₂)² + (y - y')²) / (2yy')`. -/
lemma cosh_dist : Real.cosh (dist z w) = 1 + ((z.coords.1.re - w.coords.1.re) ^ 2 +
    (z.coords.1.im - w.coords.1.im) ^ 2 + (z.coords.2 - w.coords.2) ^ 2) /
      (2 * z.coords.2 * w.coords.2) := by
  rw [UpperHalfSpace.cosh_dist, prod_dist_eq_of_L2, Real.sq_sqrt (by positivity), Complex.dist_eq,
    Real.dist_eq, sq_abs, ← normSq_eq_norm_sq, normSq_apply, sub_re, sub_im, ← sq, ← sq]
  rfl

/-- The quaternion basis `i = !![I, 0; 0, -I]`, `j = !![0, -1; 1, 0]`, `k = !![0, -I; -I, 0]` of
`M₂(ℂ)`. -/
private noncomputable def quaternionMatrixBasis :
    QuaternionAlgebra.Basis (Matrix (Fin 2) (Fin 2) ℂ) (-1 : ℝ) 0 (-1) where
  i := !![I, 0; 0, -I]
  j := !![0, -1; 1, 0]
  k := !![0, -I; -I, 0]
  i_mul_i := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp
  j_mul_j := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp
  i_mul_j := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp
  j_mul_i := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp

/-- The **embedding of the quaternions in `M₂(ℂ)`** of the LMFDB (`mf.bianchi.hyperbolic3space`):
the homomorphism of `ℝ`-algebras `x + yj ↦ !![x, -y; ȳ, x̄]`, for `x, y ∈ ℂ`, which sends the
quaternion units `i`, `j`, `k` to `!![I, 0; 0, -I]`, `!![0, -1; 1, 0]` and `!![0, -I; -I, 0]`. -/
noncomputable def quaternionEmbedding : ℍ[ℝ] →ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
  quaternionMatrixBasis.liftHom

/-- **The embedding of the quaternions on `ℂ`** (LMFDB `mf.bianchi.hyperbolic3space`): it sends
`x ∈ ℂ` to `!![x, 0; 0, x̄]`. -/
lemma quaternionEmbedding_coe : quaternionEmbedding x = !![x, 0; 0, conj x] := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [quaternionEmbedding, Basis.lift, quaternionMatrixBasis, Algebra.algebraMap_eq_smul_one,
      Complex.ext_iff]

/-- **The embedding of the quaternions** (LMFDB `mf.bianchi.hyperbolic3space`): it sends
`x + yj` to `!![x, -y; ȳ, x̄]`, for `x, y ∈ ℂ`. -/
lemma quaternionEmbedding_add_mul :
    quaternionEmbedding (x + y * ⟨0, 0, 1, 0⟩) = !![x, -y; conj y, conj x] := by
  have hj : quaternionEmbedding ⟨0, 0, 1, 0⟩ = !![0, -1; 1, 0] := by
    simp [quaternionEmbedding, Basis.lift, quaternionMatrixBasis]
  rw [map_add, map_mul, quaternionEmbedding_coe, quaternionEmbedding_coe, hj]
  ext a b
  fin_cases a <;> fin_cases b <;> simp

/-- **The embedding of the quaternions in `M₂(ℂ)` is injective** (LMFDB
`mf.bianchi.hyperbolic3space`), as `ℍ` is a division ring. -/
lemma quaternionEmbedding_injective : Function.Injective quaternionEmbedding :=
  quaternionEmbedding.toRingHom.injective

/-- **`ℍ ⊗_ℝ ℂ ≃ M₂(ℂ)`** (LMFDB `mf.bianchi.hyperbolic3space`): the `ℂ`-linear extension of the
embedding `x + yj ↦ !![x, -y; ȳ, x̄]` is an isomorphism of `ℂ`-algebras `ℂ ⊗_ℝ ℍ ≃ M₂(ℂ)`. It is
injective as `ℂ ⊗_ℝ ℍ` is simple, and surjective as both sides have dimension `4` over `ℂ`. -/
noncomputable def tensorQuaternionEquiv : ℂ ⊗[ℝ] ℍ[ℝ] ≃ₐ[ℂ] Matrix (Fin 2) (Fin 2) ℂ :=
  letI f : ℂ ⊗[ℝ] ℍ[ℝ] →ₐ[ℂ] Matrix (Fin 2) (Fin 2) ℂ :=
    AlgHom.liftEquiv ℝ ℂ ℍ[ℝ] _ quaternionEmbedding
  .ofBijective f ⟨f.toRingHom.injective, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by rw [finrank_baseChange, Quaternion.finrank_eq_four, finrank_matrix, Fintype.card_fin,
      finrank_self])).mp f.toRingHom.injective⟩

/-- **`ℍ` inside `ℍ ⊗_ℝ ℂ ≃ M₂(ℂ)`** (LMFDB `mf.bianchi.hyperbolic3space`): the isomorphism sends
`x ⊗ q`, for `x ∈ ℂ` and `q ∈ ℍ`, to `x` times the image of `q` under the embedding, so that on `ℍ`
it is the embedding. -/
lemma tensorQuaternionEquiv_tmul (q : ℍ[ℝ]) :
    tensorQuaternionEquiv (x ⊗ₜ q) = x • quaternionEmbedding q :=
  rfl

/-- **The matrix of a point of `ℋ₃`** (LMFDB `mf.bianchi.hyperbolic3space`): the quaternion
`x + yj` of a point `(x, y)` of hyperbolic 3-space is sent to `!![x, -y; y, x̄]`. -/
lemma quaternionEmbedding_toQuaternion : quaternionEmbedding (toQuaternion z) =
    !![z.coords.1, -(z.coords.2 : ℂ); (z.coords.2 : ℂ), conj z.coords.1] := by
  have h : toQuaternion z = z.coords.1 + (z.coords.2 : ℂ) * ⟨0, 0, 1, 0⟩ := by
    ext <;> simp [toQuaternion]
  rw [h, quaternionEmbedding_add_mul, conj_ofReal]

end HyperbolicThreeSpace
