import LeanBridge.ForMathlib.AlgebraicGeometry.AbelianVariety.EndomorphismField
import LeanBridge.ForMathlib.AlgebraicGeometry.AbelianVariety.FiniteField.CyclicPoints
import TauCeti.AlgebraicGeometry.GroupScheme.Reduction

/-!
# Points and endomorphisms of an abelian variety over a field extension

Let `A` be an abelian variety over a field `k` and `K` a field extension of `k`. The rational points
`A(k)`, the morphisms `Spec k ⟶ A` over `Spec k`, form a commutative group under the group law of
`A`, and so do the points `A(K)` with values in `K`, the morphisms `Spec K ⟶ A` over `Spec k`.
Composing a point with `Spec K ⟶ Spec k` is a homomorphism `A(k) → A(K)`
(`TauCeti.GroupScheme.restrictIntegralPointsHom`), and it is injective because `A` is separated and
`Spec K ⟶ Spec k` is scheme-theoretically dominant. This is the inclusion of abelian groups
`A(k) ⊆ A(K)`, also with `A(K)` read as the rational points of the base change `A_K`.

Pullback along `Spec K ⟶ Spec k`, which is flat, surjective and quasi-compact, is faithful, so base
change from `k` to `K` is injective on homomorphisms of abelian varieties: the natural map
`End(A) → End(A_K)` is an inclusion of rings, and so is `End(A_K) → End(A_M)` for a tower of fields
`k ⊆ K ⊆ M`. In particular, for a field `F` between `k` and an algebraic closure `k̄`, the ring of
endomorphisms of `A_k̄` defined over `F` is isomorphic to `End(A_F)`.

## Main definitions

* `TauCeti.AlgebraicGeometry.AbelianVariety.Point` (LMFDB `av.fq.group_structure`): the group `A(K)`
  of points of `A` with values in `K`.
* `TauCeti.AlgebraicGeometry.AbelianVariety.baseChangePointInclusion`: the homomorphism
  `A(k) → A_K(K)`.
* `TauCeti.AlgebraicGeometry.AbelianVariety.endRangeEquiv` (LMFDB `g2c.jac_end_lattice`): the
  isomorphism between `End(A_F)` and the ring of endomorphisms of `A_k̄` defined over `F`.

## Main results

* `TauCeti.AlgebraicGeometry.AbelianVariety.restrictIntegralPointsHom_injective` (LMFDB
  `av.fq.group_structure`): the inclusion of abelian groups `A(k) ⊆ A(K)`.
* `TauCeti.AlgebraicGeometry.AbelianVariety.baseChangePointInclusion_injective` (LMFDB
  `av.fq.group_structure`): the inclusion of abelian groups `A(k) ⊆ A_K(K)`.
* `TauCeti.AlgebraicGeometry.AbelianVariety.Hom.baseChange_injective`: base change from `k` to `K`
  is injective on homomorphisms of abelian varieties.
* `TauCeti.AlgebraicGeometry.AbelianVariety.End.baseChange_injective` (LMFDB
  `g2c.jac_end_lattice`): the natural inclusion `End(A) ⊆ End(A_K)`.
* `TauCeti.AlgebraicGeometry.AbelianVariety.End.baseChangeTower_injective` (LMFDB
  `g2c.jac_end_lattice`): the natural inclusion `End(A_K) ⊆ End(A_M)`.

That the rings `End(A_F)`, for `F` between `k` and the endomorphism field of `A`, form a lattice
under inclusion is not formalised: it rests on Galois descent for the endomorphisms of `A_k̄`.
-/

open CategoryTheory AlgebraicGeometry MonObj

namespace TauCeti.AlgebraicGeometry.AbelianVariety

universe u

variable {k : Type u} [Field k] (A : AbelianVariety k) (K : Type u) [Field K] [Algebra k K]

/-- The **points** `A(K)` (LMFDB `av.fq.group_structure`) of an abelian variety `A` over `k` with
values in a field extension `K` of `k`: the morphisms `Spec K ⟶ A` over `Spec k`, a commutative
group under the group law of `A`, and the target of the homomorphism `A(k) → A(K)`
(`TauCeti.GroupScheme.restrictIntegralPointsHom`). -/
abbrev Point : Type u :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k K))) ⟶ A.toOver

/-- **The inclusion of abelian groups `A(k) ⊆ A(K)`** (LMFDB `av.fq.group_structure`): for an
abelian variety `A` over a field `k` and a field extension `K` of `k`, the homomorphism
`A(k) → A(K)` that composes a point with `Spec K ⟶ Spec k`
(`TauCeti.GroupScheme.restrictIntegralPointsHom`) is injective, as `A` is separated and `k → K` is
injective. -/
lemma restrictIntegralPointsHom_injective :
    Function.Injective (GroupScheme.restrictIntegralPointsHom A.toOver K) :=
  GroupScheme.restrictIntegralPointsHom_injective A.toOver K (algebraMap k K).injective

/-- The inclusion `A(k) → A_K(K)` of the rational points of an abelian variety `A` over `k` into the
rational points of its base change `A_K` to a field extension `K` of `k`: the inclusion
`A(k) → A(K)` (`TauCeti.GroupScheme.restrictIntegralPointsHom`) followed by Tau Ceti's
identification of `A(K)` with `A_K(K)` (`TauCeti.GroupScheme.baseChangeSectionMulEquiv`). -/
noncomputable def baseChangePointInclusion : A.RationalPoint →* (A.baseChange K).RationalPoint :=
  (GroupScheme.baseChangeSectionMulEquiv _ (Grp.mk A.toOver)).symm.toMonoidHom.comp
    (GroupScheme.restrictIntegralPointsHom A.toOver K)

/-- **The inclusion of abelian groups `A(k) ⊆ A_K(K)`** (LMFDB `av.fq.group_structure`): for an
abelian variety `A` over a field `k` and a field extension `K` of `k`, the homomorphism
`A(k) → A_K(K)` is injective. -/
lemma baseChangePointInclusion_injective : Function.Injective (A.baseChangePointInclusion K) :=
  (GroupScheme.baseChangeSectionMulEquiv _ (Grp.mk A.toOver)).symm.injective.comp
    (A.restrictIntegralPointsHom_injective K)

variable {A} in
/-- Base change from `k` to a field extension `K` is injective on homomorphisms of abelian
varieties: pullback along `Spec K ⟶ Spec k`, which is flat, surjective and quasi-compact, is
faithful. -/
lemma Hom.baseChange_injective {B : AbelianVariety k} :
    Function.Injective fun f : A ⟶ B ↦ Hom.baseChange f K :=
  fun _ _ h ↦ Hom.toOverHom_injective <| (Over.pullback _).map_injective <| by
    simpa only [Hom.toOverHom_baseChange, cancel_epi, cancel_mono] using congrArg Hom.toOverHom h

namespace End

/-- **The natural inclusion of endomorphism rings `End(A) ⊆ End(A_K)`** (LMFDB
`g2c.jac_end_lattice`): base change of the endomorphisms of an abelian variety `A` over `k` to a
field extension `K` of `k` is an injective ring homomorphism. -/
lemma baseChange_injective : Function.Injective (baseChange A K) :=
  fun _ _ h ↦ toHom_injective <| Hom.baseChange_injective K <| by simpa using congrArg toHom h

/-- **The natural inclusion of endomorphism rings `End(A_K) ⊆ End(A_M)`** (LMFDB
`g2c.jac_end_lattice`): for an abelian variety `A` over `k` and a tower of fields `k ⊆ K ⊆ M`, the
natural map `End(A_K) → End(A_M)` is injective. -/
lemma baseChangeTower_injective (M : Type u) [Field M] [Algebra k M] [Algebra K M]
    [IsScalarTower k K M] : Function.Injective (baseChangeTower A K M) :=
  (congr _).injective.comp (baseChange_injective (A.baseChange K) M)

end End

/-- The **isomorphism** (LMFDB `g2c.jac_end_lattice`) between the ring `End(A_F)` of an abelian
variety `A` over `k`, for a field `F` between `k` and an algebraic closure `k̄`, and the ring of the
endomorphisms of `A_k̄` defined over `F` (`TauCeti.AlgebraicGeometry.AbelianVariety.endRange`),
given by the natural inclusion `End(A_F) → End(A_k̄)`. -/
noncomputable def endRangeEquiv (F : IntermediateField k (AlgebraicClosure k)) :
    End (A.baseChange F) ≃+* A.endRange F :=
  RingEquiv.ofLeftInverse (Function.leftInverse_invFun (End.baseChangeTower_injective A F _))

end TauCeti.AlgebraicGeometry.AbelianVariety
