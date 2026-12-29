import LeanBridge.ForMathlib.NumberTheory.ModEllGaloisRep.DualPairOfAlgebras
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Bialgebra.MonoidAlgebra
import TauCeti.Algebra.HopfAlgebra.FiniteDual.Basic

/-!
# The Hopf algebra of a dual pair of algebras

Let `φ : A × B → R` be a perfect `R`-bilinear pairing of finite locally free (finite projective)
commutative algebras over a commutative ring `R`. The isomorphism `A ≅ B^∨`, `a ↦ φ(a, ·)`, makes
`A` a cocommutative coalgebra, with the comultiplication `μ₁` (`LinearMap.leftComul`) and the counit
`φ(·, 1)`, and `b ↦ φ(·, b)` is then an isomorphism of algebras from `B` to the convolution algebra
`A^∨`. If `(A, B, φ)` is a dual pair of algebras (LMFDB `modlgal.dual_pair_of_algebras`,
`LinearMap.IsDualPairOfAlgebras`), then `A` is a bialgebra. If moreover `A` has an antipode
(`LinearMap.HasAntipode`), then `A` is a Hopf algebra. Both conditions are symmetric in `A` and `B`:
they pass to the transpose `(B, A, φᵗ)`, where `φᵗ(b, a) = φ(a, b)`.

Conversely, the evaluation `H × H^∨ → R` makes a finite locally free commutative and cocommutative
bialgebra `H` and its convolution dual `H^∨` (Tau Ceti's `TauCeti.ConvolutionDual`) a dual pair of
algebras. It has an antipode if and only if `H` has one.

The identities of a dual pair of algebras do not provide the antipode: over a nontrivial ring, the
monoid algebra of the multiplicative monoid `{0, 1}` and its convolution dual form a dual pair of
algebras without one. The article cited below does not state the condition: its Section 3.3 takes
`A` to be a Hopf algebra for every dual pair of algebras.

The resulting equivalence of categories is in `LeanBridge.ForMathlib.Algebra.Category.DualPairCat`.

## Main definitions

* `LinearMap.leftCoalgebra`: the coalgebra `A` with the comultiplication `μ₁`.
* `LinearMap.algEquivConvolutionDual`: the isomorphism of algebras `B ≅ A^∨`.
* `LinearMap.HasAntipode` (LMFDB `modlgal.dual_pair_of_algebras`): `A` has an antipode for `μ₁`.
* `LinearMap.IsDualPairOfAlgebras.leftBialgebra`: the bialgebra `A` of a dual pair of algebras.
* `LinearMap.IsDualPairOfAlgebras.leftHopfAlgebra`: the Hopf algebra `A` of a dual pair of algebras
  with an antipode.
* `LeanBridge.convolutionDualPairing`: the evaluation pairing `H × H^∨ → R`.

## Main results

* `LinearMap.eq_leftComul`: `μ₁(a)` is the only element of `A ⊗ A` with
  `Φ⁽²⁾(μ₁(a), b ⊗ b') = φ(a, b b')` for all `b` and `b'`.
* `LinearMap.HasAntipode.flip`: if `A` has an antipode for `μ₁`, then `B` has one for `μ₂`.
* `LinearMap.IsDualPairOfAlgebras.flip`: if `(A, B, φ)` is a dual pair of algebras, then so is its
  transpose `(B, A, φᵗ)`.
* `LinearMap.map_leftComul`: algebra homomorphisms `f` and `g` with `φ(f(a'), b) = φ'(a', g(b))`
  respect the comultiplications `μ₁`.
* `LeanBridge.isDualPairOfAlgebras_convolutionDualPairing`: a finite locally free commutative and
  cocommutative bialgebra and its convolution dual form a dual pair of algebras.
* `LeanBridge.hasAntipode_convolutionDualPairing`: this dual pair of algebras has an antipode if and
  only if the bialgebra has one.
* `LeanBridge.not_hasAntipode_convolutionDualPairing`: the dual pair of algebras of the monoid
  algebra of the multiplicative monoid `{0, 1}` has no antipode.

## References

* P. Bruin, *Dual pairs of algebras and finite commutative group schemes*, arXiv:1709.09847,
  Section 3.
-/

open Coalgebra LinearMap Module TauCeti TensorProduct Algebra

namespace LinearMap

variable {R A B : Type*} [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
  (φ : A →ₗ[R] B →ₗ[R] R)

/-- `Φ⁽²⁾(·, b ⊗ b')` is the tensor product of the forms `φ(·, b)` and `φ(·, b')`. -/
lemma tensorPairing_tmul (x : A ⊗[R] A) (b b' : B) :
    φ.tensorPairing x (b ⊗ₜ b') = mul' R R (map (φ.flip b) (φ.flip b') x) := by
  induction x with
  | tmul a a' => simp [tensorPairing_tmul_tmul]
  | add x x' hx hx' => simp [hx, hx']

/-- The pairing `Φ⁽²⁾` of the transpose `φᵗ(b, a) = φ(a, b)` of `φ` is the transpose of `Φ⁽²⁾`. -/
lemma tensorPairing_flip : φ.flip.tensorPairing = φ.tensorPairing.flip := by
  ext
  simp [tensorPairing_tmul_tmul]

variable [φ.IsPerfPair] in
/-- The isomorphism of `R`-modules `A ≅ B^∨`, `a ↦ φ(a, ·)`, of a perfect pairing `φ : A × B → R`,
with values in the convolution dual of `B`. -/
noncomputable def convolutionDualEquiv : A ≃ₗ[R] ConvolutionDual R B :=
  φ.toPerfPair.trans (WithConv.linearEquiv R _).symm

variable [φ.IsPerfPair] [Module.Finite R B] [Module.Projective R B]

/-- Under `A ≅ B^∨`, the pairing `Φ⁽²⁾` is the evaluation of `B^∨ ⊗ B^∨` on `B ⊗ B`. -/
lemma tensorPairing_congr_symm (y : ConvolutionDual R B ⊗[R] ConvolutionDual R B) : φ.tensorPairing
    (congr φ.convolutionDualEquiv.symm φ.convolutionDualEquiv.symm y) =
      ConvolutionDual.dualDistribEquiv R B y := by
  refine TensorProduct.ext' fun b b' ↦ ?_
  induction y with
  | tmul f g => simp [tensorPairing_tmul_tmul, convolutionDualEquiv]
  | add y y' hy hy' => simp [hy, hy']

/-- The pairing `Φ⁽²⁾` is nondegenerate: `x ∈ A ⊗ A` is determined by the form `Φ⁽²⁾(x, ·)`. -/
lemma tensorPairing_injective : Function.Injective φ.tensorPairing := by
  have h : φ.tensorPairing = ((congr φ.convolutionDualEquiv φ.convolutionDualEquiv).trans
      (ConvolutionDual.dualDistribEquiv R B)).toLinearMap := by
    ext a a' b b'
    simp [tensorPairing_tmul_tmul, convolutionDualEquiv]
  exact h ▸ LinearEquiv.injective _

/-- **`μ₁(a)` is determined by its pairings with `B ⊗ B`**: it is the only element of `A ⊗ A` with
`Φ⁽²⁾(μ₁(a), b ⊗ b') = φ(a, b b')` for all `b` and `b'`. -/
lemma eq_leftComul {a : A} {x : A ⊗[R] A}
    (h : ∀ b b' : B, φ.tensorPairing x (b ⊗ₜ b') = φ a (b * b')) : x = φ.leftComul a :=
  φ.tensorPairing_injective <| TensorProduct.ext' fun b b' ↦ by
    rw [h, tensorPairing_leftComul, mul'_apply]

/-- The **coalgebra `A`** of a perfect `R`-bilinear pairing `φ : A × B → R` of algebras, `B` finite
projective: the comultiplication is `μ₁` (`LinearMap.leftComul`) and the counit is `φ(·, 1)`. It is
the coalgebra `B^∨` transported along `A ≅ B^∨`. -/
@[instance_reducible]
noncomputable def leftCoalgebra : Coalgebra R A :=
  letI : CoalgebraStruct R A := ⟨φ.leftComul, φ.flip 1⟩
  CoalgEquiv.toCoalgebra
    { φ.convolutionDualEquiv.symm with
      counit_comp := LinearMap.ext fun f ↦ congr($(φ.apply_symm_toPerfPair_self f.ofConv) 1)
      map_comp_comul := LinearMap.ext fun f ↦ φ.eq_leftComul fun b b' ↦
        congr($(φ.tensorPairing_congr_symm _) (b ⊗ₜ b')).trans <| by
          rw [ConvolutionDual.dualDistribEquiv_comul_apply]
          exact congr($(φ.apply_symm_toPerfPair_self f.ofConv) (b * b')).symm }

/-- The coalgebra `A` is cocommutative, since `B` is commutative. -/
lemma isCocomm_leftCoalgebra :
    letI : Coalgebra R A := φ.leftCoalgebra
    IsCocomm R A := by
  let _ : Coalgebra R A := φ.leftCoalgebra
  refine ⟨LinearMap.ext fun a ↦ φ.eq_leftComul fun b b' ↦ ?_⟩
  have h (x : A ⊗[R] A) :
      φ.tensorPairing (TensorProduct.comm R A A x) (b ⊗ₜ b') = φ.tensorPairing x (b' ⊗ₜ b) := by
    induction x with
    | tmul a a' => simp [tensorPairing_tmul_tmul, mul_comm]
    | add x x' hx hx' => simp [hx, hx']
  exact (h _).trans <| (φ.tensorPairing_leftComul _ _).trans <| by rw [mul'_apply, mul_comm]

/-- The **isomorphism of algebras `B ≅ A^∨`**, `b ↦ φ(·, b)`, of a perfect `R`-bilinear pairing
`φ : A × B → R` of algebras, `B` finite projective, onto the convolution algebra of the coalgebra
`A` (`LinearMap.leftCoalgebra`). -/
noncomputable def algEquivConvolutionDual :
    letI : Coalgebra R A := φ.leftCoalgebra
    B ≃ₐ[R] ConvolutionDual R A :=
  letI : Coalgebra R A := φ.leftCoalgebra
  .ofLinearEquiv φ.flip.convolutionDualEquiv fun b b' ↦ WithConv.ext <| LinearMap.ext fun a ↦
    (φ.tensorPairing_leftComul a (b ⊗ₜ b')).symm.trans <| φ.tensorPairing_tmul _ b b'

/-- A perfect `R`-bilinear pairing `φ : A × B → R` of algebras, `B` finite projective, **has an
antipode** (LMFDB `modlgal.dual_pair_of_algebras`) if `A` has an antipode for the comultiplication
`μ₁` (`LinearMap.leftComul`) and the counit `φ(·, 1)`: an `R`-linear map `S : A → A` with
`m_A((S ⊗ id)(μ₁(a))) = φ(a, 1) 1_A` for all `a ∈ A`, where `m_A` is the multiplication of `A`. Then
also `m_A((id ⊗ S)(μ₁(a))) = φ(a, 1) 1_A`, as `A` is commutative and cocommutative. The condition is
symmetric in `A` and `B` (`LinearMap.HasAntipode.flip`). The knowl's claim that dual pairs of
algebras correspond to group schemes needs it. -/
def HasAntipode : Prop :=
  ∃ S : A →ₗ[R] A, mul' R A ∘ₗ S.rTensor A ∘ₗ φ.leftComul = Algebra.linearMap R A ∘ₗ φ.flip 1

variable {φ} in
/-- **The condition on the antipode is symmetric in `A` and `B`**: if `A` has an antipode `S` for
`μ₁`, then `B` has an antipode for `μ₂`, the transpose of `S` with respect to `φ`. -/
lemma HasAntipode.flip [Module.Finite R A] [Module.Projective R A] (h : φ.HasAntipode) :
    φ.flip.HasAntipode := by
  rcases h with ⟨S, hS⟩
  let T : B →ₗ[R] B := φ.flip.toPerfPair.symm.toLinearMap ∘ₗ S.dualMap ∘ₗ φ.flip
  have hT (a : A) (b : B) : φ a (T b) = φ (S a) b :=
    φ.apply_toPerfPair_flip (S.dualMap (φ.flip b)) a
  have h (x : A ⊗[R] A) (y : B ⊗[R] B) :
      φ.tensorPairing x (T.rTensor B y) = φ.tensorPairing (S.rTensor A x) y := by
    induction x with
    | tmul a a' =>
      induction y with
      | tmul b b' => simp [tensorPairing_tmul_tmul, hT]
      | add y y' hy hy' => simp [hy, hy']
    | add x x' hx hx' => simp [hx, hx']
  refine ⟨T, LinearMap.ext fun b ↦ (IsPerfPair.bijective_right φ).injective <| LinearMap.ext
    fun a ↦ (φ.tensorPairing_leftComul a _).symm.trans <| (h _ _).trans <|
      (φ.tensorPairing_rightComul _ b).trans <| congr(φ ($hS a) b).trans ?_⟩
  simp [algebraMap_eq_smul_one, mul_comm]

variable {φ} in
/-- **The transpose `(B, A, φᵗ)` of a dual pair of algebras `(A, B, φ)` is a dual pair of
algebras**, where `φᵗ(b, a) = φ(a, b)`. Its maps `μ₁` and `μ₂` are the maps `μ₂` and `μ₁` of
`(A, B, φ)`. -/
lemma IsDualPairOfAlgebras.flip [Module.Finite R A] [Module.Projective R A]
    (h : φ.IsDualPairOfAlgebras) : φ.flip.IsDualPairOfAlgebras where
  apply_one_one := h.apply_one_one
  apply_mul_one := h.apply_one_mul
  apply_one_mul := h.apply_mul_one
  tensorPairing_leftComul_mul b b' a a' :=
    congr($φ.tensorPairing_flip _ _).trans (h.apply_mul_mul_eq_tensorPairing a a' b b').symm
  apply_mul_mul_eq_tensorPairing b b' a a' :=
    (congr($φ.tensorPairing_flip _ _).trans (h.tensorPairing_leftComul_mul a a' b b')).symm

variable {φ} in
/-- **Adjoint homomorphisms respect the comultiplications `μ₁`**: if `f : A' → A` and `g : B → B'`
are algebra homomorphisms with `φ(f(a'), b) = φ'(a', g(b))`, then `(f ⊗ f)(μ₁(a')) = μ₁(f(a'))`. -/
lemma map_leftComul {A' B' : Type*} [CommRing A'] [CommRing B'] [Algebra R A'] [Algebra R B']
    [Module.Finite R B'] [Module.Projective R B'] {φ' : A' →ₗ[R] B' →ₗ[R] R} [φ'.IsPerfPair]
    {f : A' →ₐ[R] A} {g : B →ₐ[R] B'} (h : ∀ a b, φ (f a) b = φ' a (g b)) (a : A') :
    map f.toLinearMap f.toLinearMap (φ'.leftComul a) = φ.leftComul (f a) := by
  refine φ.eq_leftComul fun b b' ↦ ?_
  have h' (x : A' ⊗[R] A') : φ.tensorPairing (map f.toLinearMap f.toLinearMap x) (b ⊗ₜ b') =
      φ'.tensorPairing x (g b ⊗ₜ g b') := by
    induction x with
    | tmul a a' => simp [tensorPairing_tmul_tmul, h]
    | add x x' hx hx' => simp [hx, hx']
  rw [h', tensorPairing_leftComul, mul'_apply, ← map_mul, h]

namespace IsDualPairOfAlgebras

variable {φ} [Module.Finite R A] [Module.Projective R A] (h : φ.IsDualPairOfAlgebras)

/-- The **bialgebra `A`** of a dual pair of algebras `(A, B, φ)`: the algebra `A` with the
comultiplication `μ₁` (`LinearMap.leftComul`) and the counit `φ(·, 1)`. -/
@[instance_reducible]
noncomputable def leftBialgebra : Bialgebra R A :=
  letI : Coalgebra R A := φ.leftCoalgebra
  .mk' R A h.apply_one_one (h.apply_mul_one _ _)
    (φ.eq_leftComul fun b b' ↦ by
      rw [TensorProduct.one_def, tensorPairing_tmul_tmul, h.apply_one_mul]).symm
    fun {a a'} ↦ (φ.eq_leftComul <| h.tensorPairing_leftComul_mul a a').symm

/-- The **Hopf algebra `A`** of a dual pair of algebras `(A, B, φ)` with an antipode: the algebra
`A` with the comultiplication `μ₁` (`LinearMap.leftComul`) and the counit `φ(·, 1)`. -/
@[instance_reducible]
noncomputable def leftHopfAlgebra (hφ : φ.HasAntipode) : HopfAlgebra R A :=
  letI : Bialgebra R A := h.leftBialgebra
  haveI : IsCocomm R A := φ.isCocomm_leftCoalgebra
  haveI hS : WithConv.toConv hφ.choose * WithConv.toConv .id = 1 := WithConv.ext hφ.choose_spec
  .ofConvInverse hφ.choose hS <| (mul_comm _ _).trans hS

end IsDualPairOfAlgebras

end LinearMap

namespace LeanBridge

variable (R H : Type*) [CommRing R] [CommRing H] [Bialgebra R H]

/-- The **evaluation pairing** `H × H^∨ → R`, `(x, f) ↦ f(x)`, of a bialgebra `H` over `R` and its
convolution dual `H^∨`. -/
noncomputable def convolutionDualPairing : H →ₗ[R] ConvolutionDual R H →ₗ[R] R :=
  (WithConv.linearEquiv R (Dual R H)).toLinearMap.flip

/-- The evaluation pairing sends `(x, f)` to `f(x)`. -/
lemma convolutionDualPairing_apply_apply (x : H) (f : ConvolutionDual R H) :
    convolutionDualPairing R H x f = f.ofConv x :=
  rfl

variable [Module.Finite R H] [Module.Projective R H] in
instance : (convolutionDualPairing R H).IsPerfPair :=
  inferInstanceAs (WithConv.linearEquiv R (Dual R H)).toLinearMap.flip.IsPerfPair

variable [Module.Finite R H] [Module.Projective R H] [IsCocomm R H]

/-- The map `μ₁` of the evaluation pairing `H × H^∨ → R` is the comultiplication of `H`. -/
lemma leftComul_convolutionDualPairing : (convolutionDualPairing R H).leftComul = comul :=
  LinearMap.ext fun _ ↦ .symm <| (convolutionDualPairing R H).eq_leftComul fun f g ↦
    tensorPairing_tmul _ _ f g

/-- The map `μ₂` of the evaluation pairing `H × H^∨ → R` is the comultiplication of `H^∨`. -/
lemma rightComul_convolutionDualPairing : (convolutionDualPairing R H).rightComul = comul := by
  refine LinearMap.ext fun f ↦ .symm <| (convolutionDualPairing R H).flip.eq_leftComul fun x y ↦ ?_
  have h (w : ConvolutionDual R H ⊗[R] ConvolutionDual R H) :
      (convolutionDualPairing R H).flip.tensorPairing w (x ⊗ₜ y) =
        ConvolutionDual.dualDistribEquiv R H w (x ⊗ₜ y) := by
    induction w with
    | tmul f g => simp [tensorPairing_tmul_tmul, convolutionDualPairing_apply_apply]
    | add w w' hw hw' => simp [hw, hw']
  rw [h, ConvolutionDual.dualDistribEquiv_comul_apply, flip_apply,
    convolutionDualPairing_apply_apply]

/-- **A finite locally free commutative and cocommutative bialgebra `H` and its convolution dual
`H^∨` form a dual pair of algebras** with the evaluation pairing `H × H^∨ → R`. -/
lemma isDualPairOfAlgebras_convolutionDualPairing :
    (convolutionDualPairing R H).IsDualPairOfAlgebras where
  apply_one_one := by
    simp [convolutionDualPairing_apply_apply]
  apply_mul_one x y := by
    simp [convolutionDualPairing_apply_apply]
  apply_one_mul f g := by
    simp [convolutionDualPairing_apply_apply, TensorProduct.one_def]
  tensorPairing_leftComul_mul x y f g := by
    rw [leftComul_convolutionDualPairing, ← Bialgebra.comul_mul, ← leftComul_convolutionDualPairing,
      tensorPairing_leftComul, mul'_apply]
  apply_mul_mul_eq_tensorPairing x y f g := by
    rw [rightComul_convolutionDualPairing, ← Bialgebra.comul_mul,
      ← rightComul_convolutionDualPairing, tensorPairing_rightComul, mul'_apply]

/-- **The dual pair of algebras `(H, H^∨)` of a bialgebra `H` has an antipode if and only if `H` has
one**: an `R`-linear map `S : H → H` that is a convolution inverse of the identity. -/
lemma hasAntipode_convolutionDualPairing : (convolutionDualPairing R H).HasAntipode ↔
    ∃ S : H →ₗ[R] H, mul' R H ∘ₗ S.rTensor H ∘ₗ comul = Algebra.linearMap R H ∘ₗ counit := by
  rw [HasAntipode, leftComul_convolutionDualPairing]
  rfl

/-- If the dual pair of algebras `(R[M], R[M]^∨)` of the monoid algebra of a finite commutative
monoid `M` over a nontrivial ring `R` has an antipode, then `M` is a group. -/
lemma isUnit_of_hasAntipode_convolutionDualPairing [Nontrivial R] {M : Type*} [CommMonoid M]
    [Finite M] (h : (convolutionDualPairing R (MonoidAlgebra R M)).HasAntipode) (m : M) :
    IsUnit m := by
  rcases (hasAntipode_convolutionDualPairing R _).mp h with ⟨S, hS⟩
  by_contra hm
  have hm' (n : M) : n * m ≠ 1 := fun hn ↦ hm <| .of_mul_eq_one_right n hn
  simpa [hm'] using congr(($hS (.single m 1)).coeff 1)

/-- **The identities of a dual pair of algebras do not provide an antipode**: over a nontrivial ring
`R`, the dual pair of algebras `(R[M], R[M]^∨)` (`isDualPairOfAlgebras_convolutionDualPairing`) of
the multiplicative monoid `M = {0, 1}` of `ℤ/2ℤ` has none, as `0` is not a unit. -/
lemma not_hasAntipode_convolutionDualPairing [Nontrivial R] :
    ¬(convolutionDualPairing R (MonoidAlgebra R (ZMod 2))).HasAntipode :=
  fun h ↦ not_isUnit_zero <| isUnit_of_hasAntipode_convolutionDualPairing R h 0

end LeanBridge
