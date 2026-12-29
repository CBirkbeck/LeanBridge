import LeanBridge.ForMathlib.RingTheory.HopfAlgebra.DualPair
import TauCeti.Algebra.HopfAlgebra.FiniteDual.CartierDuality.Basic

/-!
# The category of dual pairs of algebras

Let `R` be a commutative ring. The category `LeanBridge.DualPairCat R` has as objects the dual pairs
of algebras `(A, B, φ)` over `R` (LMFDB `modlgal.dual_pair_of_algebras`,
`LinearMap.IsDualPairOfAlgebras`). As in Section 3.2 of the article cited below, a morphism
`(A, B, φ) → (A', B', φ')` consists of algebra homomorphisms `f : A' → A` and `g : B → B'` with
`φ(f(a'), b) = φ'(a', g(b))` for all `a' ∈ A'` and `b ∈ B`. As the pairings are perfect, `f`
determines `g`.

The dual pairs of algebras in which `A` has an antipode (`LinearMap.HasAntipode`) form the full
subcategory `LeanBridge.HopfDualPairCat R`. It is equivalent to the opposite of the category of
finite locally free commutative and cocommutative Hopf algebras over `R` (Tau Ceti's
`TauCeti.FiniteLocallyFreeBicommutativeHopfAlgCat R`). The equivalence sends `(A, B, φ)` to the
algebra `A` with the comultiplication `μ₁` and the counit `φ(·, 1)`, and a morphism `(f, g)` to `f`.
Its inverse sends a Hopf algebra `H` to `(H, H^∨)`, with the evaluation pairing, and a homomorphism
`f` to `(f, f^∨)`. This is Theorem 3.1 of the article, which is stated there for all dual pairs of
algebras, without the antipode (see `LeanBridge.not_hasAntipode_convolutionDualPairing`).

The dual `A^∨` of the Hopf algebra `A` belongs to the transpose `(B, A, φᵗ)` of `(A, B, φ)`, where
`φᵗ(b, a) = φ(a, b)`: the isomorphism `B ≅ A^∨`, `b ↦ φ(·, b)`, is an isomorphism of Hopf algebras
for the comultiplication `μ₂` of `B`, natural in `(A, B, φ)`.

The equivalence with group schemes is in
`LeanBridge.ForMathlib.AlgebraicGeometry.GroupScheme.DualPair`.

## Main definitions

* `LeanBridge.DualPairCat`: the category of dual pairs of algebras over `R`.
* `LeanBridge.DualPairCat.Hom`: the morphisms of dual pairs of algebras over `R`.
* `LeanBridge.DualPairCat.hasAntipode`: the property that `A` has an antipode.
* `LeanBridge.HopfDualPairCat` (LMFDB `modlgal.dual_pair_of_algebras`): the category of dual pairs
  of algebras over `R` with an antipode.
* `LeanBridge.HopfDualPairCat.hopfAlgFunctor`: the functor `(A, B, φ) ↦ A` to Hopf algebras.
* `LeanBridge.HopfDualPairCat.ofHopfAlgFunctor`: the functor `H ↦ (H, H^∨)` from Hopf algebras.
* `LeanBridge.HopfDualPairCat.hopfAlgEquivalence`: the anti-equivalence of dual pairs of algebras
  with an antipode and finite locally free commutative and cocommutative Hopf algebras.
* `LeanBridge.HopfDualPairCat.flipFunctor`: the contravariant functor `(A, B, φ) ↦ (B, A, φᵗ)`.
* `LeanBridge.HopfDualPairCat.bialgEquivConvolutionDual`: the isomorphism of Hopf algebras
  `B ≅ A^∨`.
* `LeanBridge.HopfDualPairCat.hopfAlgFunctorCompDualFunctorIso`: this isomorphism as a natural
  isomorphism.

## Main results

* `LeanBridge.DualPairCat.hom_ext`: a morphism `(f, g)` of dual pairs of algebras is determined by
  `f`.

## References

* P. Bruin, *Dual pairs of algebras and finite commutative group schemes*, arXiv:1709.09847,
  Sections 3.2 and 3.3.
-/

open CategoryTheory Coalgebra LinearMap Opposite Quiver TauCeti
  FiniteLocallyFreeBicommutativeHopfAlgCat

universe u

namespace LeanBridge

variable (R : Type u) [CommRing R]

/-- The **category of dual pairs of algebras** over a commutative ring `R`: an object is a dual pair
of algebras `(A, B, φ)` (LMFDB `modlgal.dual_pair_of_algebras`, `LinearMap.IsDualPairOfAlgebras`),
and the morphisms are those of `LeanBridge.DualPairCat.Hom`. -/
structure DualPairCat where
  /-- The algebra `A` of a dual pair of algebras `(A, B, φ)`. -/
  left : Type u
  /-- The algebra `B` of a dual pair of algebras `(A, B, φ)`. -/
  right : Type u
  [commRingLeft : CommRing left]
  [commRingRight : CommRing right]
  [algebraLeft : Algebra R left]
  [algebraRight : Algebra R right]
  [finiteLeft : Module.Finite R left]
  [finiteRight : Module.Finite R right]
  [projectiveLeft : Module.Projective R left]
  [projectiveRight : Module.Projective R right]
  /-- The pairing `φ : A × B → R` of a dual pair of algebras `(A, B, φ)`. -/
  pairing : left →ₗ[R] right →ₗ[R] R
  [isPerfPair : pairing.IsPerfPair]
  /-- The pairing satisfies the identities of a dual pair of algebras. -/
  isDualPairOfAlgebras : pairing.IsDualPairOfAlgebras

namespace DualPairCat

attribute [instance] commRingLeft commRingRight algebraLeft algebraRight finiteLeft finiteRight
  projectiveLeft projectiveRight isPerfPair

variable {R} (X Y : DualPairCat R)

/-- A **morphism of dual pairs of algebras** `(A, B, φ) → (A', B', φ')` over `R`: algebra
homomorphisms `f : A' → A` and `g : B → B'` with `φ(f(a'), b) = φ'(a', g(b))` for all `a' ∈ A'` and
`b ∈ B`. -/
@[ext]
structure Hom where
  /-- The homomorphism `f : A' → A` of a morphism `(f, g)` of dual pairs of algebras. -/
  left : Y.left →ₐ[R] X.left
  /-- The homomorphism `g : B → B'` of a morphism `(f, g)` of dual pairs of algebras. -/
  right : X.right →ₐ[R] Y.right
  /-- The homomorphisms are adjoint: `φ(f(a'), b) = φ'(a', g(b))`. -/
  pairing_left (a : Y.left) (b : X.right) : X.pairing (left a) b = Y.pairing a (right b)

instance : Category (DualPairCat R) where
  Hom := Hom
  id X := ⟨.id R X.left, .id R X.right, fun _ _ ↦ rfl⟩
  comp f g := ⟨f.left.comp g.left, g.right.comp f.right, fun a b ↦
    (f.pairing_left (g.left a) b).trans <| g.pairing_left a (f.right b)⟩

variable {X Y}

/-- **A morphism `(f, g)` of dual pairs of algebras is determined by `f`**, since
`φ'(a', g(b)) = φ(f(a'), b)` for all `a' ∈ A'` and the pairing `φ'` is perfect. -/
lemma hom_ext {f g : X ⟶ Y} (h : f.left = g.left) : f = g :=
  Hom.ext h <| AlgHom.ext fun b ↦ (IsPerfPair.bijective_right Y.pairing).injective <|
    LinearMap.ext fun a ↦ (f.pairing_left a b).symm.trans <|
      congr(X.pairing ($h a) b).trans <| g.pairing_left a b

/-- The isomorphism of dual pairs of algebras `(A, B, φ) ≅ (A', B', φ')` given by isomorphisms of
algebras `f : A' ≅ A` and `g : B ≅ B'` with `φ(f(a'), b) = φ'(a', g(b))`. -/
def isoMk (f : Y.left ≃ₐ[R] X.left) (g : X.right ≃ₐ[R] Y.right)
    (h : ∀ a b, X.pairing (f a) b = Y.pairing a (g b)) : X ≅ Y where
  hom := ⟨f, g, h⟩
  inv := ⟨f.symm, g.symm, fun a b ↦ by simpa using (h (f.symm a) (g.symm b)).symm⟩
  hom_inv_id := hom_ext <| AlgHom.ext f.apply_symm_apply
  inv_hom_id := hom_ext <| AlgHom.ext f.symm_apply_apply

variable (R) in
/-- The property of a dual pair of algebras `(A, B, φ)` over `R` that `A` **has an antipode** for
the comultiplication `μ₁` (`LinearMap.HasAntipode`). -/
def hasAntipode : ObjectProperty (DualPairCat R) :=
  fun X ↦ X.pairing.HasAntipode

end DualPairCat

/-- The **category of dual pairs of algebras with an antipode** (LMFDB
`modlgal.dual_pair_of_algebras`) over a commutative ring `R`: the full subcategory of
`LeanBridge.DualPairCat R` of the dual pairs of algebras `(A, B, φ)` in which `A` has an antipode
for the comultiplication `μ₁` (`LinearMap.HasAntipode`). -/
abbrev HopfDualPairCat : Type _ :=
  (DualPairCat.hasAntipode R).FullSubcategory

namespace HopfDualPairCat

variable {R} (X : HopfDualPairCat R)

noncomputable instance : HopfAlgebra R X.obj.left :=
  X.obj.isDualPairOfAlgebras.leftHopfAlgebra X.property

/-- The comultiplication of the Hopf algebra `A` of a dual pair of algebras `(A, B, φ)` with an
antipode is the map `μ₁`. -/
lemma comul_left : comul = X.obj.pairing.leftComul :=
  rfl

/-- The counit of the Hopf algebra `A` of a dual pair of algebras `(A, B, φ)` with an antipode is
the map `φ(·, 1)`. -/
lemma counit_left : counit = X.obj.pairing.flip 1 :=
  rfl

instance : IsCocomm R X.obj.left :=
  X.obj.pairing.isCocomm_leftCoalgebra

/-- The contravariant functor from dual pairs of algebras with an antipode to finite locally free
commutative and cocommutative Hopf algebras that sends `(A, B, φ)` to `A`, with the comultiplication
`μ₁` and the counit `φ(·, 1)`, and a morphism `(f, g)` to `f`. -/
noncomputable def hopfAlgFunctor :
    HopfDualPairCat R ⥤ (FiniteLocallyFreeBicommutativeHopfAlgCat R)ᵒᵖ where
  obj X := op <| .of R X.obj.left
  map {_ Y} f := .op <| ofHom <| .ofAlgHom f.hom.left
    (AlgHom.ext fun a ↦ (f.hom.pairing_left a 1).trans congr(Y.obj.pairing a $(map_one _)))
    (AlgHom.ext <| map_leftComul f.hom.pairing_left)

/-- The contravariant functor from finite locally free commutative and cocommutative Hopf algebras
to dual pairs of algebras with an antipode that sends `H` to `(H, H^∨)`, with the evaluation
pairing, and a homomorphism `f` to `(f, f^∨)`. -/
noncomputable def ofHopfAlgFunctor :
    (FiniteLocallyFreeBicommutativeHopfAlgCat R)ᵒᵖ ⥤ HopfDualPairCat R where
  obj H :=
    { obj :=
        { left := H.unop
          right := ConvolutionDual R H.unop
          pairing := convolutionDualPairing R H.unop
          isDualPairOfAlgebras := isDualPairOfAlgebras_convolutionDualPairing R H.unop }
      property := (hasAntipode_convolutionDualPairing R H.unop).mpr
        ⟨HopfAlgebra.antipode R, HopfAlgebra.mul_antipode_rTensor_comul⟩ }
  map {H K} f := ObjectProperty.homMk
    { left := (toBialgHom f.unop : K.unop →ₐ[R] H.unop)
      right := (ConvolutionDual.map R (toBialgHom f.unop) :
        ConvolutionDual R H.unop →ₐ[R] ConvolutionDual R K.unop)
      pairing_left _ _ := rfl }
  map_id _ := ObjectProperty.hom_ext _ <| DualPairCat.hom_ext rfl
  map_comp _ _ := ObjectProperty.hom_ext _ <| DualPairCat.hom_ext rfl

/-- The natural isomorphism `(A, B, φ) ≅ (A, A^∨)` of dual pairs of algebras with an antipode given
by the identity of `A` and the isomorphism `B ≅ A^∨`, `b ↦ φ(·, b)`
(`LinearMap.algEquivConvolutionDual`). -/
noncomputable def unitIso : 𝟭 (HopfDualPairCat R) ≅ hopfAlgFunctor ⋙ ofHopfAlgFunctor :=
  NatIso.ofComponents (fun X ↦ ObjectProperty.isoMk _ <| DualPairCat.isoMk .refl
    X.obj.pairing.algEquivConvolutionDual fun _ _ ↦ rfl)
    fun _ ↦ ObjectProperty.hom_ext _ <| DualPairCat.hom_ext rfl

/-- The identity of `H`, as an isomorphism from a Hopf algebra `H` to the Hopf algebra of the dual
pair of algebras `(H, H^∨)`. -/
noncomputable def bialgEquivOfHopfAlg (H : (FiniteLocallyFreeBicommutativeHopfAlgCat R)ᵒᵖ) :
    H.unop ≃ₐc[R] (ofHopfAlgFunctor.obj H).obj.left :=
  .ofAlgEquiv (.refl : H.unop ≃ₐ[R] H.unop) rfl <|
    congr($(Algebra.TensorProduct.map_id).comp (Bialgebra.comulAlgHom R H.unop)).trans <|
      AlgHom.ext fun x ↦ congr($(leftComul_convolutionDualPairing R H.unop) x).symm

/-- The natural isomorphism between the Hopf algebra of the dual pair of algebras `(H, H^∨)` and `H`
given by the identity of `H`. -/
noncomputable def counitIso :
    ofHopfAlgFunctor ⋙ hopfAlgFunctor ≅ 𝟭 (FiniteLocallyFreeBicommutativeHopfAlgCat R)ᵒᵖ :=
  NatIso.ofComponents (fun H ↦ .op <| ObjectProperty.isoMk _ <| CommHopfAlgCat.isoMk <|
    bialgEquivOfHopfAlg H) fun _ ↦ rfl

/-- **Dual pairs of algebras with an antipode are anti-equivalent to finite locally free commutative
and cocommutative Hopf algebras**: `(A, B, φ)` goes to `A`, with the comultiplication `μ₁` and the
counit `φ(·, 1)`, and a morphism `(f, g)` to `f` (`hopfAlgFunctor`). The inverse sends `H` to
`(H, H^∨)`, with the evaluation pairing (`ofHopfAlgFunctor`). -/
noncomputable def hopfAlgEquivalence :
    HopfDualPairCat R ≌ (FiniteLocallyFreeBicommutativeHopfAlgCat R)ᵒᵖ where
  functor := hopfAlgFunctor
  inverse := ofHopfAlgFunctor
  unitIso := unitIso
  counitIso := counitIso
  functor_unitIso_comp _ := rfl

/-- The contravariant functor that sends a dual pair of algebras `(A, B, φ)` with an antipode to its
**transpose** `(B, A, φᵗ)`, where `φᵗ(b, a) = φ(a, b)`, and a morphism `(f, g)` to `(g, f)`. -/
def flipFunctor : (HopfDualPairCat R)ᵒᵖ ⥤ HopfDualPairCat R where
  obj X :=
    { obj :=
        { left := X.unop.obj.right
          right := X.unop.obj.left
          pairing := X.unop.obj.pairing.flip
          isDualPairOfAlgebras := X.unop.obj.isDualPairOfAlgebras.flip }
      property := X.unop.property.flip }
  map f := ObjectProperty.homMk
    { left := f.unop.hom.right
      right := f.unop.hom.left
      pairing_left b a := (f.unop.hom.pairing_left a b).symm }

/-- The comultiplication of the Hopf algebra `B` of the transpose `(B, A, φᵗ)` of a dual pair of
algebras `(A, B, φ)` with an antipode is the map `μ₂`. -/
lemma comul_flipFunctor_obj :
    (comul : (flipFunctor.obj (op X)).obj.left →ₗ[R] _) = X.obj.pairing.rightComul :=
  rfl

/-- The **isomorphism of Hopf algebras `B ≅ A^∨`**, `b ↦ φ(·, b)`, of a dual pair of algebras
`(A, B, φ)` with an antipode. Here `B` is the Hopf algebra of the transpose `(B, A, φᵗ)`
(`flipFunctor`), with the comultiplication `μ₂`, and `A^∨` is the dual of the Hopf algebra `A`, with
the comultiplication `μ₁`. -/
noncomputable def bialgEquivConvolutionDual :
    (flipFunctor.obj (op X)).obj.left ≃ₐc[R] ConvolutionDual R X.obj.left :=
  .ofAlgEquiv X.obj.pairing.algEquivConvolutionDual (AlgHom.ext fun _ ↦ rfl) <|
    AlgHom.ext fun b ↦ (map_leftComul (φ' := X.obj.pairing.flip) (g := .id R _)
      (fun _ _ ↦ rfl) b).trans congr($(rightComul_convolutionDualPairing R X.obj.left) _)

/-- The natural isomorphism between the dual `A^∨` of the Hopf algebra `A` of a dual pair of
algebras `(A, B, φ)` with an antipode and the Hopf algebra `B` of the transpose `(B, A, φᵗ)`, given
by `bialgEquivConvolutionDual`. -/
noncomputable def hopfAlgFunctorCompDualFunctorIso :
    hopfAlgFunctor.leftOp ⋙ (dualFunctor (k := R)).rightOp ≅ flipFunctor ⋙ hopfAlgFunctor :=
  NatIso.ofComponents (fun X ↦ .op <| ObjectProperty.isoMk _ <| CommHopfAlgCat.isoMk <|
    bialgEquivConvolutionDual X.unop) fun f ↦ Hom.unop_inj <| hom_ext <| BialgHom.ext fun b ↦
      WithConv.ext <| LinearMap.ext fun a ↦ f.unop.hom.pairing_left a b

end HopfDualPairCat

end LeanBridge
