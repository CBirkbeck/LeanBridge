import TauCeti.Analysis.Complex.RiemannSurface.BelyiPair.Algebraization
import TauCeti.FieldTheory.RatFunc.Automorphism

/-!
# The analytic Belyi pair of an algebraic Belyi pair over `ℂ`

Let `X` be an algebraic Belyi pair over `ℂ`, and let `S` be a compact connected Riemann surface
whose field of meromorphic functions is identified with `X` by an isomorphism
`e : M(S) ≃ₐ[ℂ] X` of `ℂ`-algebras. The function `t` of `X` is then a nonconstant meromorphic
function on `S`, that is a finite holomorphic map `S → ℙ¹`. Its branch values lie in `{0, 1, ∞}`:
with `ℂ(t)` acting on `M(S)` by pullback, `e` is an isomorphism over `ℂ(t)`, so `M(S)` is an
algebraic Belyi pair, and the ramification index at the place of a point of `S` is the local
multiplicity of the map there. So `S` with this map is an analytic Belyi pair, whose function field
is `X` over `ℂ(t)`.

Such a surface exists for every `X`, by the analytification of the smooth proper curve with
function field `X`; this is used in
`LeanBridge.ForMathlib.AlgebraicGeometry.Curve.Belyi.Analytification`.

## Main definitions

* `TauCeti.AlgebraicBelyiPair.belyiMap`: the function `t` of `X` as a finite holomorphic map on `S`.
* `TauCeti.AlgebraicBelyiPair.analyticBelyiPair`: the analytic Belyi pair `(S, t)`.
* `TauCeti.AlgebraicBelyiPair.analyticBelyiPairAlgEquiv`: its function field is `X` over `ℂ(t)`.

## Main results

* `TauCeti.AlgebraicBelyiPair.algEquiv_comap`: under `e`, pulling back along the Belyi map is the
  action of `ℂ(t)` on `X`.
* `TauCeti.AlgebraicBelyiPair.degree_β_analyticBelyiPair`: the Belyi map has the degree of `X`.

## References

* E. Girondo and G. González-Diez, *Introduction to Compact Riemann Surfaces and Dessins
  d'Enfants*, LMS Student Texts 79, Cambridge University Press, 2012, §1.3.
-/

open TauCeti RiemannSurface MeromorphicFunction ThricePuncturedSphere

open scoped ContDiff Manifold

namespace TauCeti.AlgebraicBelyiPair

variable {X : AlgebraicBelyiPair ℂ} {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
  [IsManifold 𝓘(ℂ) ω S] [CompactSpace S] [ConnectedSpace S]
  (e : MeromorphicFunction S ≃ₐ[ℂ] X)

/-- The function `t` of an algebraic Belyi pair over `ℂ`, as a meromorphic function on a Riemann
surface `S` whose field of meromorphic functions is identified with the pair by `e`. -/
noncomputable def belyiFunction : MeromorphicFunction S :=
  e.symm (algebraMap (RatFunc ℂ) X RatFunc.X)

/-- The Belyi map of the analytic Belyi pair: the function `t` on `S`. It takes two distinct values,
being transcendental over `ℂ`. -/
noncomputable def belyiMap : FiniteHolomorphicMap S (OnePoint ℂ) :=
  .ofMDifferentiable (belyiFunction e).mdifferentiable <|
    exists_apply_ne_of_notMem_range_algebraMap fun ⟨c, hc⟩ ↦ RatFunc.transcendental_X (K := ℂ) <| by
      have h : e (algebraMap ℂ (MeromorphicFunction S) c) = e (belyiFunction e) := congrArg e hc
      rw [AlgEquiv.commutes, belyiFunction, AlgEquiv.apply_symm_apply,
        IsScalarTower.algebraMap_apply ℂ (RatFunc ℂ) X] at h
      rw [← (algebraMap (RatFunc ℂ) X).injective h]
      exact isAlgebraic_algebraMap c

/-- Pulling a rational function back along the Belyi map and identifying meromorphic functions
with `X` by `e` is the action of `ℂ(t)` on `X`. -/
lemma algEquiv_comap (r : RatFunc ℂ) :
    e (comap (belyiMap e) (belyiMap e).holomorphic (belyiMap e).nonconstant (ratFuncEquiv r)) =
      algebraMap (RatFunc ℂ) X r := by
  have h : comap (belyiMap e) (belyiMap e).holomorphic (belyiMap e).nonconstant coordinate =
      belyiFunction e :=
    MeromorphicFunction.ext fun _ ↦ rfl
  have key : e.toAlgHom.comp ((comap (belyiMap e) (belyiMap e).holomorphic
      (belyiMap e).nonconstant).comp ratFuncEquiv.toAlgHom) =
        IsScalarTower.toAlgHom ℂ (RatFunc ℂ) X :=
    RatFunc.algHom_ext (by simp [h, belyiFunction])
  exact AlgHom.congr_fun key r

variable [T2Space S] in
/-- The branch values of the Belyi map lie among `0`, `1` and `∞`: with `ℂ(t)` acting by pullback,
the meromorphic functions on `S` form an algebraic Belyi pair, isomorphic to `X` by `e`, and the
ramification index at the place of a point is the local multiplicity there. -/
private lemma branchValues_belyiMap_subset : (belyiMap e).branchValues ⊆ marked := by
  let : Algebra (RatFunc ℂ) (MeromorphicFunction S) :=
    ((comap (belyiMap e) (belyiMap e).holomorphic (belyiMap e).nonconstant).comp
      ratFuncEquiv.toAlgHom).toRingHom.toAlgebra
  have : IsScalarTower ℂ (RatFunc ℂ) (MeromorphicFunction S) :=
    isScalarTower_ratFunc (belyiMap e) rfl
  have : FiniteDimensional (RatFunc ℂ) (MeromorphicFunction S) :=
    finiteDimensional_ratFunc (belyiMap e) rfl
  have hS : IsAlgebraicBelyiPair ℂ (MeromorphicFunction S) :=
    X.isAlgebraicBelyiPair.of_algEquiv (AlgEquiv.ofCommutes e.symm.toRingEquiv
      fun r ↦ e.symm_apply_eq.mpr (algEquiv_comap e r).symm)
  intro y hy
  by_contra hy'
  rcases ((belyiMap e).mem_branchValues_iff y).mp hy with ⟨x, rfl, hx⟩
  have hP : (place x).restrict ℂ (RatFunc ℂ) ∉ Place.zeroOneInfty ℂ := by
    rwa [restrict_place (belyiMap e) rfl x, map_place_mem_zeroOneInfty_iff]
  rw [← ramificationIdx_place (belyiMap e) rfl x, hS.ramificationIdx_eq_one hP] at hx
  exact lt_irrefl 1 hx

variable [T2Space S] in
/-- **The analytic Belyi pair of an algebraic Belyi pair over `ℂ`** on a Riemann surface `S` whose
field of meromorphic functions is the pair: `S` with the function `t` as Belyi map. -/
noncomputable def analyticBelyiPair : AnalyticBelyiPair.{0} where
  X := S
  β := belyiMap e
  branchValues_subset := branchValues_belyiMap_subset e

variable [T2Space S] in
/-- **An algebraic Belyi pair over `ℂ` is the function field of its analytic Belyi pair**, over
`ℂ(t)`. -/
noncomputable def analyticBelyiPairAlgEquiv :
    (analyticBelyiPair e).toAlgebraicBelyiPair ≃ₐ[RatFunc ℂ] X :=
  AlgEquiv.ofCommutes ((analyticBelyiPair e).toAlgebraicBelyiPairEquiv.trans e).toRingEquiv
    (algEquiv_comap e)

variable [T2Space S] in
/-- The Belyi map of the analytic Belyi pair has the degree of `X` over `ℂ(t)`. -/
lemma degree_β_analyticBelyiPair :
    degree (analyticBelyiPair e).β = Module.finrank (RatFunc ℂ) X := by
  rw [← (analyticBelyiPair e).finrank_toAlgebraicBelyiPair,
    (analyticBelyiPairAlgEquiv e).toLinearEquiv.finrank_eq]

end TauCeti.AlgebraicBelyiPair
