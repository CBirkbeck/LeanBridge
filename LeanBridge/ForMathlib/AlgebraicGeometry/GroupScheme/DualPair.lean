import LeanBridge.ForMathlib.Algebra.Category.DualPairCat
import TauCeti.AlgebraicGeometry.GroupScheme.FiniteFlat.Affine

/-!
# Dual pairs of algebras and group schemes

Let `R` be a commutative ring. The LMFDB knowl `modlgal.dual_pair_of_algebras` says that dual pairs
of algebras and group schemes are related via an (anti)-equivalence of categories. This file proves
it for the dual pairs of algebras `(A, B, φ)` over `R` in which `A` has an antipode for the
comultiplication `μ₁` (`LeanBridge.HopfDualPairCat R`) and the finite locally free commutative group
schemes over `R` (Tau Ceti's `TauCeti.AlgebraicGeometry.FiniteFlatCommGroupScheme (Spec R)`: finite,
flat and locally of finite presentation over `Spec R`):

* the equivalence sends `(A, B, φ)` to the group scheme `Spec A`, with the group law given by `μ₁`,
  and a morphism `(f, g) : (A, B, φ) → (A', B', φ')` to `Spec f : Spec A → Spec A'`;
* the anti-equivalence sends `(A, B, φ)` to the Cartier dual of `Spec A`, which is the group scheme
  `Spec B`, with the group law given by `μ₂`, and `(f, g)` to `Spec g : Spec B' → Spec B`.

Conversely, the dual pair of algebras of a finite locally free commutative group scheme is
`(H, H^∨)`, where `H` is its coordinate Hopf algebra, and it determines the group scheme.

The equivalence is Corollary 3.2 of the article cited below, and the description of the Cartier dual
is the statement that follows it there. Like the knowl, the article omits the antipode. The
condition is needed: the identities of a dual pair of algebras make `Spec A` a commutative monoid
scheme only, such as the multiplicative monoid `{0, 1}`
(`LeanBridge.not_hasAntipode_convolutionDualPairing`).

Both equivalences are composites of the anti-equivalence of dual pairs of algebras and Hopf algebras
(`LeanBridge.HopfDualPairCat.hopfAlgEquivalence`) with Tau Ceti's anti-equivalence of finite locally
free commutative and cocommutative Hopf algebras and group schemes, the second one also with Tau
Ceti's Cartier duality.

## Main definitions

* `LeanBridge.HopfDualPairCat.groupSchemeEquivalence` (LMFDB `modlgal.dual_pair_of_algebras`): the
  equivalence `(A, B, φ) ↦ Spec A`.
* `LeanBridge.HopfDualPairCat.groupSchemeEquivalenceCompToGrpIso`: the group scheme of `(A, B, φ)`
  is the spectrum of the Hopf algebra `A`.
* `LeanBridge.HopfDualPairCat.cartierDualEquivalence` (LMFDB `modlgal.dual_pair_of_algebras`): the
  anti-equivalence that sends `(A, B, φ)` to the Cartier dual of `Spec A`.
* `LeanBridge.HopfDualPairCat.cartierDualEquivalenceFunctorIso`: the Cartier dual of `Spec A` is the
  group scheme `Spec B` of the transpose `(B, A, φᵗ)`, where `φᵗ(b, a) = φ(a, b)`.

## Main results

* `LeanBridge.HopfDualPairCat.groupSchemeEquivalence_functor_obj_toOver`: the underlying scheme over
  `R` of the group scheme of `(A, B, φ)` is `Spec A`.
* `LeanBridge.HopfDualPairCat.groupSchemeEquivalence_functor_map_left`: the homomorphism of group
  schemes of `(f, g)` is `Spec f`.
* `LeanBridge.HopfDualPairCat.groupSchemeEquivalence_inverse_obj`: the dual pair of algebras of a
  group scheme is `(H, H^∨)`, where `H` is its coordinate Hopf algebra.
* `LeanBridge.HopfDualPairCat.nonempty_iso_iff_groupSchemeEquivalence_inverse_obj` (LMFDB
  `modlgal.dual_pair_of_algebras`): group schemes are isomorphic if and only if their dual pairs of
  algebras are.

## References

* P. Bruin, *Dual pairs of algebras and finite commutative group schemes*, arXiv:1709.09847, Section
  3.3.
-/

open CategoryTheory Opposite TauCeti AlgebraicGeometry FiniteFlatCommGroupScheme
  FiniteLocallyFreeCommAffineGroupSchemeCat

universe u

namespace LeanBridge.HopfDualPairCat

variable (R : Type u) [CommRing R]

/-- **Dual pairs of algebras with an antipode are equivalent to finite locally free commutative
group schemes** (LMFDB `modlgal.dual_pair_of_algebras`): the equivalence of categories that sends a
dual pair of algebras `(A, B, φ)` over `R` in which `A` has an antipode to the group scheme `Spec A`
over `Spec R` (`groupSchemeEquivalence_functor_obj_toOver`), with the group law given by `μ₁`
(`groupSchemeEquivalenceCompToGrpIso`), and a morphism `(f, g)` to `Spec f`
(`groupSchemeEquivalence_functor_map_left`). The knowl omits the antipode, without which `Spec A` is
a monoid scheme only. -/
noncomputable def groupSchemeEquivalence :
    HopfDualPairCat R ≌ FiniteFlatCommGroupScheme (Spec (.of R)) :=
  hopfAlgEquivalence.trans <|
    (finiteLocallyFreeBicommutativeHopfAlgCatOpEquivFiniteLocallyFreeCommAffineGroupSchemeCat
      R).trans (affineEquivalence (.of R)).symm

/-- As a group scheme, the image of a dual pair of algebras `(A, B, φ)` with an antipode under
`groupSchemeEquivalence` is the spectrum of the Hopf algebra `A` with the comultiplication `μ₁`
(`comul_left`), naturally in `(A, B, φ)`. -/
noncomputable def groupSchemeEquivalenceCompToGrpIso : (groupSchemeEquivalence R).functor ⋙
    toGrp (Spec (.of R)) ≅ hopfAlgFunctor ⋙ (forget₂ _ (CommHopfAlgCat R)).op ⋙ hopfSpec (.of R) :=
  .refl _

/-- **Dual pairs of algebras with an antipode are anti-equivalent to finite locally free commutative
group schemes** (LMFDB `modlgal.dual_pair_of_algebras`): the anti-equivalence of categories that
sends a dual pair of algebras `(A, B, φ)` over `R` in which `A` has an antipode to the Cartier dual
of the group scheme `Spec A`. This is the group scheme `Spec B`, with the group law given by `μ₂`
(`cartierDualEquivalenceFunctorIso`). -/
noncomputable def cartierDualEquivalence :
    (HopfDualPairCat R)ᵒᵖ ≌ FiniteFlatCommGroupScheme (Spec (.of R)) :=
  ((groupSchemeEquivalence R).trans (affineEquivalence (.of R))).op.trans <|
    (cartierDuality R).trans (affineEquivalence (.of R)).symm

/-- **The Cartier dual of the group scheme `Spec A` of a dual pair of algebras `(A, B, φ)` with an
antipode is the group scheme `Spec B` of the transpose `(B, A, φᵗ)`** (`flipFunctor`), with the
group law given by `μ₂` (`comul_flipFunctor_obj`), naturally in `(A, B, φ)`. The isomorphism comes
from the isomorphism of Hopf algebras `B ≅ A^∨`, `b ↦ φ(·, b)` (`bialgEquivConvolutionDual`). -/
noncomputable def cartierDualEquivalenceFunctorIso :
    (cartierDualEquivalence R).functor ≅ flipFunctor ⋙ (groupSchemeEquivalence R).functor :=
  letI E : (FiniteLocallyFreeBicommutativeHopfAlgCat R)ᵒᵖ ≌
      FiniteLocallyFreeCommAffineGroupSchemeCat (.of R) :=
    finiteLocallyFreeBicommutativeHopfAlgCatOpEquivFiniteLocallyFreeCommAffineGroupSchemeCat R
  Functor.isoWhiskerLeft hopfAlgFunctor.leftOp (Functor.isoWhiskerRight E.rightOp.unitIso.symm <|
    FiniteLocallyFreeBicommutativeHopfAlgCat.dualFunctor.rightOp ⋙ E.functor ⋙ fromAffine _) ≪≫
      Functor.isoWhiskerRight hopfAlgFunctorCompDualFunctorIso (E.functor ⋙ fromAffine _)

variable {R} (X : HopfDualPairCat R) (G G' : FiniteFlatCommGroupScheme (Spec (.of R)))

/-- **The underlying scheme over `Spec R` of the group scheme of a dual pair of algebras `(A, B, φ)`
with an antipode is `Spec A`**. -/
lemma groupSchemeEquivalence_functor_obj_toOver :
    ((groupSchemeEquivalence R).functor.obj X).toOver =
      .mk (Spec.map <| CommRingCat.ofHom <| algebraMap R X.obj.left) :=
  rfl

variable {X} in
/-- **The homomorphism of group schemes of a morphism `(f, g)` of dual pairs of algebras with an
antipode is `Spec f`**. -/
lemma groupSchemeEquivalence_functor_map_left {Y : HopfDualPairCat R} (f : X ⟶ Y) :
    ((groupSchemeEquivalence R).functor.map f).hom.hom.hom.left =
      Spec.map (CommRingCat.ofHom f.hom.left.toRingHom) :=
  rfl

/-- **The dual pair of algebras of a finite locally free commutative group scheme `G` is
`(H, H^∨)`**, with the evaluation pairing, where `H` is the coordinate Hopf algebra of `G`. -/
lemma groupSchemeEquivalence_inverse_obj : (groupSchemeEquivalence R).inverse.obj G =
    ofHopfAlgFunctor.obj (op <| coordinateHopfAlgebra R <| (affineEquivalence _).functor.obj G) :=
  rfl

/-- **A finite locally free commutative group scheme is determined by its dual pair of algebras**
(LMFDB `modlgal.dual_pair_of_algebras`): two such group schemes over `Spec R` are isomorphic if and
only if their dual pairs of algebras are. -/
lemma nonempty_iso_iff_groupSchemeEquivalence_inverse_obj : Nonempty (G ≅ G') ↔ Nonempty
    ((groupSchemeEquivalence R).inverse.obj G ≅ (groupSchemeEquivalence R).inverse.obj G') :=
  (groupSchemeEquivalence R).fullyFaithfulInverse.isoEquiv.nonempty_congr

end LeanBridge.HopfDualPairCat
