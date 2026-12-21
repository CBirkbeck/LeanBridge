import TauCeti.Analysis.Complex.RiemannSurface.FunctionField.Place
import TauCeti.Analysis.Complex.RiemannSurface.Genus
import TauCeti.FieldTheory.FunctionField.Different.Hurwitz
import TauCeti.RingTheory.IntegralClosure.IntegrallyClosed

/-!
# The genus of the field of meromorphic functions of a compact Riemann surface

Let `X` be a compact connected Riemann surface. Its field `M(X)` of meromorphic functions is an
algebraic function field of one variable over `ℂ`, so it has a genus: the genus of a function field,
defined by the theorem of Riemann and Roch. This file proves that it is the genus of `X`.

Both genera are computed by the Riemann–Hurwitz formula for one finite holomorphic map
`β : X → ℙ¹(ℂ)`. On the surface it is `2 g(X) - 2 = -2 deg β + ∑ₓ (eₓ - 1)`, where `eₓ` is the local
multiplicity of `β` at `x`. For the finite extension `M(X) / ℂ(t)` given by `β`, all of whose places
are tame, it is `2 g(M(X)) - 2 = -2 [M(X) : ℂ(t)] + ∑_P (e_P - 1)`, where `e_P` is the ramification
index of the place `P`. The degrees agree, the places of `M(X)` are the points of `X`, and the
ramification index at a point is its local multiplicity.

## Main results

* `RiemannSurface.genus_meromorphicFunction`: the genus of the function field `M(X)` is the genus of
  the surface `X`.

## References

* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., GTM 254, Springer, 2009,
  Corollary 3.5.6.
* O. Forster, *Lectures on Riemann Surfaces*, GTM 81, Springer, 1981, §17.
-/

open TauCeti AlgebraicGeometry RiemannSurface MeromorphicFunction

open scoped Manifold

namespace RiemannSurface

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X] [CompactSpace X]
  [T2Space X] [ConnectedSpace X]

/-- Let `ℂ(t)` act on `M(X)` by pullback along a finite holomorphic map `β : X → ℙ¹(ℂ)`. Under the
bijection between the points of `X` and the places of `M(X)`, the ramification divisor of `β`
corresponds to the tame different of `M(X) / ℂ(t)`. -/
lemma pushforward_place_ramificationDivisor (β : FiniteHolomorphicMap X (OnePoint ℂ))
    [Algebra (RatFunc ℂ) (MeromorphicFunction X)]
    [IsScalarTower ℂ (RatFunc ℂ) (MeromorphicFunction X)]
    [FiniteDimensional (RatFunc ℂ) (MeromorphicFunction X)]
    (h : algebraMap (RatFunc ℂ) (MeromorphicFunction X) =
      ((comap β β.holomorphic β.nonconstant).comp ratFuncEquiv.toAlgHom).toRingHom) :
    WeilDivisor.pushforward place (ramificationDivisor β) =
      Divisor.tameDifferent ℂ (MeromorphicFunction X) (IsFunctionField.ratFunc ℂ) := by
  refine WeilDivisor.ext fun P ↦ ?_
  rcases place_surjective P with ⟨x, rfl⟩
  rw [WeilDivisor.coeff_pushforward_of_injective place_injective, coeff_ramificationDivisor,
    Divisor.coeff_tameDifferent, ramificationIdx_place β h]

variable (X) in
/-- **The genus of the field of meromorphic functions** of a compact connected Riemann surface `X`,
an algebraic function field of one variable over `ℂ`, is the genus of `X`. -/
lemma genus_meromorphicFunction :
    TauCeti.genus ℂ (MeromorphicFunction X) = RiemannSurface.genus X := by
  rcases exists_finiteHolomorphicMap_degree_le_analyticGenus_add_one (X := X) with ⟨β, -⟩
  let : Algebra (RatFunc ℂ) (MeromorphicFunction X) :=
    ((comap β β.holomorphic β.nonconstant).comp ratFuncEquiv.toAlgHom).toRingHom.toAlgebra
  have : IsScalarTower ℂ (RatFunc ℂ) (MeromorphicFunction X) := isScalarTower_ratFunc β rfl
  have : FiniteDimensional (RatFunc ℂ) (MeromorphicFunction X) := finiteDimensional_ratFunc β rfl
  have hF : 2 * (TauCeti.genus ℂ (MeromorphicFunction X) : ℤ) - 2 =
      -2 * degree β + ramificationDegree β := by
    rw [hurwitz_genus_formula_ratFunc isIntegrallyClosedIn_of_isAlgClosed,
      finrank_ratFunc_eq_degree β rfl, ← (Divisor.tameDifferent_eq_different_iff ..).mpr
        fun P ↦ P.isTame_of_charZero ℂ (RatFunc ℂ), ← pushforward_place_ramificationDivisor β rfl,
      Divisor.degree_eq_weilDivisorDegree_of_isAlgClosed isFunctionField,
      WeilDivisor.degree_pushforward, degree_ramificationDivisor]
  have hX : 2 * (RiemannSurface.genus X : ℤ) - 2 = -2 * degree β + ramificationDegree β := by
    rw [riemannHurwitz β, genus_onePoint_complex, Nat.cast_zero]
    ring1
  omega

end RiemannSurface
