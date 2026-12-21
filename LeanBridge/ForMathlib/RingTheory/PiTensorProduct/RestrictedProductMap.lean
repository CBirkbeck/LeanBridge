import TauCeti.RingTheory.PiTensorProduct.Map
import TauCeti.RingTheory.PiTensorProduct.Restricted

/-!
# Morphisms from a restricted tensor product of algebras to a commutative algebra

Let `A_i` be algebras over `R` indexed by a possibly infinite set `ι`. Their restricted tensor
product `⨂'_i A_i` with respect to the identities `1 ∈ A_i` is the direct limit of the tensor
products `⨂_{i ∈ S} A_i` over the finite subsets `S` of `ι`, along the maps which adjoin identities
(`TauCeti.RestrictedTensorAlgebra`). Morphisms `f_i : A_i → B` to a commutative algebra `B` give a
morphism `⨂'_i A_i → B`, `⨂ a_i ↦ ∏ f_i(a_i)`, where all but finitely many factors are `1`. On the
finite stages it is Tau Ceti's `PiTensorProduct.productMap`, and it is injective if these are.

## Main definitions

* `PiTensorProduct.restrictedSingleHom`: the inclusion `A_i → ⨂'_j A_j` of a factor.
* `PiTensorProduct.restrictedProductMap`: the morphism `⨂'_i A_i → B`, `⨂ a_i ↦ ∏ f_i(a_i)`.

## Main results

* `PiTensorProduct.restrictedProductMap_restrictedSingleHom`,
  `PiTensorProduct.restrictedProductMap_tprod`: its values on the factors and on the pure tensors.
* `PiTensorProduct.restrictedProductMap_injective`: it is injective if its restrictions to the
  finite stages `⨂_{i ∈ S} A_i` are.
-/

open TauCeti

open scoped TensorProduct

variable {ι R B : Type*} [DecidableEq ι] [CommSemiring R] {A : ι → Type*} [∀ i, Semiring (A i)]
  [∀ i, Algebra R (A i)] [CommSemiring B] [Algebra R B] (f : ∀ i, A i →ₐ[R] B)

namespace PiTensorProduct

variable (R A) in
/-- The inclusion `A_i → ⨂'_j A_j`, `a ↦ a ⊗ 1 ⊗ 1 ⊗ ⋯`, of a factor in the restricted tensor
product with respect to the identities. -/
noncomputable def restrictedSingleHom (i : ι) :
    A i →ₙₐ[R] RestrictedTensorAlgebra R A (fun _ ↦ 1) (fun _ ↦ .one) :=
  (RestrictedTensorAlgebra.ofFinite _ {i}).comp <| AlgHom.toNonUnitalAlgHom <|
    singleAlgHom (A := fun j : ({i} : Finset ι) ↦ A j) ⟨i, Finset.mem_singleton_self i⟩

private lemma productMap_stageMap {S T : Finset ι} (h : S ⊆ T) (x : ⨂[R] i : S, A i) :
    productMap (fun i : T ↦ f i) (RestrictedTensor.stageMap (W := A) R (fun _ ↦ 1) h x) =
      productMap (fun i : S ↦ f i) x := by
  induction x using PiTensorProduct.induction_on with
  | smul_tprod r a =>
    let F (i : ι) : B := f i (Function.updateFinset (fun _ ↦ 1) S a i)
    have hS (i : S) : f i (a i) = F i := by
      simp [F]
    have hT : ∏ i : T, F i = ∏ i : S, F i := by
      rw [Finset.prod_coe_sort, Finset.prod_coe_sort, Finset.prod_subset h fun i _ hi ↦ by
        simp [F, Function.updateFinset_apply_of_notMem hi]]
    rw [map_smul, map_smul, map_smul, RestrictedTensor.stageMap_tprod, productMap_tprod,
      productMap_tprod, Fintype.prod_congr _ _ hS, ← hT]
    rfl
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add]

/-- The morphism `⨂'_i A_i → B`, `⨂ a_i ↦ ∏ f_i(a_i)`, from the restricted tensor product with
respect to the identities to a commutative algebra `B` which the morphisms `f_i : A_i → B` give. -/
noncomputable def restrictedProductMap :
    RestrictedTensorAlgebra R A (fun _ ↦ 1) (fun _ ↦ .one) →ₙₐ[R] B :=
  RestrictedTensorAlgebra.lift _ (fun S ↦ (productMap fun i : S ↦ f i).toNonUnitalAlgHom)
    fun _ _ h x ↦ productMap_stageMap f h x

lemma restrictedProductMap_ofFinite (S : Finset ι) (x : ⨂[R] i : S, A i) :
    restrictedProductMap f (RestrictedTensorAlgebra.ofFinite (R := R) (A := A) _ S x) =
      productMap (fun i : S ↦ f i) x :=
  RestrictedTensorAlgebra.lift_ofFinite _ _ _ _

/-- **The morphism `⨂'_j A_j → B` restricts to `f_i` on the factor `A_i`**. -/
lemma restrictedProductMap_restrictedSingleHom (i : ι) (a : A i) :
    restrictedProductMap f (restrictedSingleHom R A i a) = f i a :=
  (restrictedProductMap_ofFinite f _ _).trans <|
    productMap_singleAlgHom (fun j : ({i} : Finset ι) ↦ f j) ⟨i, Finset.mem_singleton_self i⟩ a

/-- **The morphism `⨂'_i A_i → B` maps a pure tensor `⨂ a_i`, where `a_i = 1` for all but finitely
many `i`, to the product of the `f_i(a_i)` with `a_i ≠ 1`**. -/
lemma restrictedProductMap_tprod (a : ∀ i, A i) (ha : {i | a i ≠ 1}.Finite) :
    restrictedProductMap f (RestrictedTensorAlgebra.tprod R _ a ha) =
      ∏ i ∈ ha.toFinset, f i (a i) :=
  (restrictedProductMap_ofFinite f _ _).trans <| (productMap_tprod _ _).trans <|
    Finset.prod_coe_sort _ fun i ↦ f i (a i)

/-- **The morphism `⨂'_i A_i → B` is injective if its restrictions `⨂_{i ∈ S} A_i → B` to the finite
stages are**. -/
lemma restrictedProductMap_injective
    (h : ∀ S : Finset ι, Function.Injective (productMap fun i : S ↦ f i)) :
    Function.Injective (restrictedProductMap f) := by
  intro x y hxy
  rcases RestrictedTensorAlgebra.exists_ofFinite x with ⟨S, x, rfl⟩
  rcases RestrictedTensorAlgebra.exists_ofFinite y with ⟨T, y, rfl⟩
  refine (RestrictedTensorAlgebra.ofFinite_eq_ofFinite_iff (R := R) (A := A) x y).mpr
    ⟨S ∪ T, Finset.subset_union_left, Finset.subset_union_right, h (S ∪ T) ?_⟩
  rwa [productMap_stageMap, productMap_stageMap, ← restrictedProductMap_ofFinite,
    ← restrictedProductMap_ofFinite]

end PiTensorProduct
