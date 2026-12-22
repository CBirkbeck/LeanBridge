import TauCeti.GroupTheory.Coxeter.Geometric.Sign
import TauCeti.GroupTheory.Perm.Coxeter
import TauCeti.GroupTheory.Perm.WreathProduct.Basic

/-!
# The Coxeter group of type `Bₙ` is the hyperoctahedral group

The Coxeter group `W(Bₙ)` of LMFDB `group.coxeter` has order `2ⁿ n!` and is the wreath product
`C₂ ≀ Sₙ`, the group of signed permutations of `n` coordinates. The isomorphism sends the first
`n - 1` generators of Mathlib's `CoxeterMatrix.B n` to the transpositions of adjacent coordinates
and the last one to the sign change of the last coordinate.

These elements act on `ℝⁿ` as the reflections in the vectors `eₖ - eₖ₊₁` and `√2 eₙ₋₁`, whose Gram
matrix is `-2 cos (π / mᵢⱼ)`. So they act as the simple reflections of the geometric representation
of the Coxeter group, transported along the basis of these vectors. As the geometric representation
is faithful (Tits' theorem, in Tau Ceti), and the action of signed permutations on `ℝⁿ` is
faithful, the elements satisfy the Coxeter relations, and the homomorphism they define from the
Coxeter group is injective. It is surjective since the transpositions of adjacent coordinates and
one sign change generate the signed permutations.

## Main definitions

* `LeanBridge.WreathProduct.toModuleEnd`: the linear action of signed permutations on `ι → R`.
* `CoxeterSystem.mulEquivWreathProduct` (LMFDB `group.coxeter`): `W(Bₙ)` is isomorphic to
  `C₂ ≀ Sₙ`.

## Main results

* `CoxeterMatrix.isLiftable_of_basis` and `CoxeterSystem.lift_injective_of_basis`: elements acting
  as the reflections in a basis with Gram matrix `-2 cos (π / mᵢⱼ)` satisfy the Coxeter relations,
  and define an injective homomorphism from the Coxeter group.
* `CoxeterSystem.nat_card_of_B` (LMFDB `group.coxeter`): `W(Bₙ)` has order `2ⁿ n!`.

## References

* N. Bourbaki, *Lie Groups and Lie Algebras, Chapters 4--6*, Chapter VI, §4, no. 5.
* J. E. Humphreys, *Reflection Groups and Coxeter Groups*, §1.1, §2.10 and §5.4.
-/

open Module Real Submodule TauCeti

variable {B W G X ι R : Type*} [Group W] [Group G] [AddCommGroup X] [Module ℝ X] [CommRing R]
  {M : CoxeterMatrix B} {L : G →* Module.End ℝ X} {b : LinearMap.BilinForm ℝ X} {v : Basis B ℝ X}
  {g : B → G} {n : ℕ}

namespace CoxeterMatrix

/-- Elements acting as the reflections `x ↦ x - b x (v i) • v i` in a basis `v` with Gram matrix
`-2 cos (π / M i j)` act as the simple reflections of the geometric representation of `M`,
transported along the basis. -/
lemma map_eq_conjRingEquiv_geometricReflection (hb : ∀ i j, b (v i) (v j) = -2 * cos (π / M i j))
    (hg : ∀ i x, L (g i) x = x - b x (v i) • v i) (i : B) :
    L (g i) = v.repr.symm.conjRingEquiv (M.geometricReflection i) :=
  v.ext fun j ↦ by simp [hg, hb, M.symmetric j i]

/-- Elements of a group acting faithfully on a real vector space as the reflections in a basis
with Gram matrix `-2 cos (π / M i j)` satisfy the Coxeter relations of `M`. -/
lemma isLiftable_of_basis (hL : Function.Injective L)
    (hb : ∀ i j, b (v i) (v j) = -2 * cos (π / M i j))
    (hg : ∀ i x, L (g i) x = x - b x (v i) • v i) : M.IsLiftable g :=
  fun i j ↦ hL <| by
    rw [map_pow, map_mul, map_eq_conjRingEquiv_geometricReflection hb hg,
      map_eq_conjRingEquiv_geometricReflection hb hg, ← map_mul, ← map_pow,
      M.isLiftable_geometricReflection i j, map_one, map_one]

end CoxeterMatrix

namespace CoxeterSystem

/-- **A realization of the geometric representation is faithful.** Elements of a group acting as
the reflections in a basis with Gram matrix `-2 cos (π / M i j)` define an injective homomorphism
from the Coxeter group, by Tits' theorem that the geometric representation is faithful. -/
lemma lift_injective_of_basis (cs : CoxeterSystem M W)
    (hb : ∀ i j, b (v i) (v j) = -2 * cos (π / M i j)) (hg : ∀ i x, L (g i) x = x - b x (v i) • v i)
    (hlift : M.IsLiftable g) : Function.Injective (cs.lift ⟨g, hlift⟩) := by
  have h : L.comp (cs.lift ⟨g, hlift⟩) =
      v.repr.symm.conjRingEquiv.toMonoidHom.comp cs.geometricRepresentation :=
    cs.ext_simple fun _ ↦ by simp [M.map_eq_conjRingEquiv_geometricReflection hb hg]
  refine .of_comp (f := L) ?_
  rw [← MonoidHom.coe_comp, h, MonoidHom.coe_comp]
  exact v.repr.symm.conjRingEquiv.injective.comp cs.geometricRepresentation_injective

end CoxeterSystem

namespace LeanBridge.WreathProduct

variable (ι R) in
/-- The linear action of the signed permutations of `ι` on `ι → R`, permuting the coordinates and
changing their signs. -/
def toModuleEnd : WreathProduct ℤˣ ι →* Module.End R (ι → R) where
  toFun w :=
    { toFun := (w • ·)
      map_add' x y := funext fun i ↦ smul_add (w.left i) (x (w.right⁻¹ i)) (y (w.right⁻¹ i))
      map_smul' c x := funext fun i ↦ smul_comm (w.left i) c (x (w.right⁻¹ i)) }
  map_one' := LinearMap.ext (one_smul _)
  map_mul' w w' := LinearMap.ext (mul_smul w w')

/-- `LeanBridge.WreathProduct.toModuleEnd` is the product action. -/
@[simp]
lemma toModuleEnd_apply (w : WreathProduct ℤˣ ι) (x : ι → R) : toModuleEnd ι R w x = w • x :=
  rfl

/-- The signed permutations act faithfully on `ι → R` when `ℤˣ` acts faithfully on `R`. -/
lemma toModuleEnd_injective [Nontrivial R] [FaithfulSMul ℤˣ R] :
    Function.Injective (toModuleEnd ι R) :=
  fun _ _ h ↦ FaithfulSMul.eq_of_smul_eq_smul fun x ↦ LinearMap.congr_fun h x

/-- A subgroup of `ℤˣ ≀ Sₙ` containing the transpositions of adjacent coordinates contains every
permutation of the coordinates. -/
lemma inr_mem_of_swap_mem {H : Subgroup (WreathProduct ℤˣ (Fin n))}
    (hswap : ∀ (k : Fin n) (hk : (k : ℕ) + 1 < n), SemidirectProduct.inr (.swap k ⟨k + 1, hk⟩) ∈ H)
    (σ : Equiv.Perm (Fin n)) : SemidirectProduct.inr σ ∈ H := by
  have hσ : σ ∈ Subgroup.closure (Set.range (permCoxeterSystem n).simple) := by
    rw [CoxeterSystem.subgroupClosure_range_simple]
    exact Subgroup.mem_top σ
  refine (Subgroup.closure_le (H.comap SemidirectProduct.inr)).mpr ?_ hσ
  rintro _ ⟨k, rfl⟩
  rw [SetLike.mem_coe, Subgroup.mem_comap, permCoxeterSystem_simple,
    BraidGroup.transposition_eq_swap]
  exact hswap (BraidGroup.strand k) (Nat.add_lt_of_lt_sub k.isLt)

/-- **Generators of the hyperoctahedral group.** A subgroup of `ℤˣ ≀ Sₙ` containing the
transpositions of adjacent coordinates and the sign change of the last coordinate is everything. -/
lemma eq_top_of_swap_mem_of_mulSingle_mem {H : Subgroup (WreathProduct ℤˣ (Fin n))}
    (hswap : ∀ (k : Fin n) (hk : (k : ℕ) + 1 < n), SemidirectProduct.inr (.swap k ⟨k + 1, hk⟩) ∈ H)
    (hsign : ∀ k : Fin n, (k : ℕ) + 1 = n → SemidirectProduct.inl (Pi.mulSingle k (-1)) ∈ H) :
    H = ⊤ := by
  refine eq_top_iff.mpr fun w _ ↦ WreathProduct.mem_of_inl_mulSingle_mem_of_inr_swap_mem
    (fun i d ↦ ?_) (fun _ _ _ ↦ inr_mem_of_swap_mem hswap _) w
  rcases Int.units_eq_one_or d with rfl | rfl
  · rw [Pi.mulSingle_one, map_one]
    exact one_mem H
  -- Conjugate the sign change of the last coordinate by the transposition taking it to `i`.
  have hℓ : n - 1 < n := Nat.sub_lt i.pos one_pos
  have hτ : SemidirectProduct.inr (.swap i ⟨n - 1, hℓ⟩) ∈ H := inr_mem_of_swap_mem hswap _
  convert mul_mem (mul_mem hτ (hsign ⟨n - 1, hℓ⟩ (Nat.sub_add_cancel i.pos))) (inv_mem hτ) using 1
  rw [← map_inv, ← SemidirectProduct.inl_aut]
  congr 1
  funext k
  simp [Pi.mulSingle_apply, Equiv.swap_apply_eq_iff]

end LeanBridge.WreathProduct

open LeanBridge

namespace CoxeterMatrix

variable (n) in
/-- The signed permutations realizing the generators of `CoxeterMatrix.B n`: the transposition of
the coordinates `i` and `i + 1` for `i + 1 < n`, and the sign change of the last coordinate. -/
def signedPermB (i : Fin n) : WreathProduct ℤˣ (Fin n) :=
  if h : (i : ℕ) + 1 < n then .inr (.swap i ⟨i + 1, h⟩) else .inl (Pi.mulSingle i (-1))

variable (n) in
/-- The simple roots of type `Bₙ` in `ℝⁿ`: `eᵢ - eᵢ₊₁` for `i + 1 < n`, and `√2 eₙ₋₁`. -/
noncomputable def rootB (i : Fin n) : Fin n → ℝ :=
  if h : (i : ℕ) + 1 < n then Pi.single i 1 - Pi.single ⟨i + 1, h⟩ 1 else √2 • Pi.single i 1

/-- The Gram matrix of the simple roots of type `Bₙ` is `-2 cos (π / mᵢⱼ)`. -/
lemma rootB_dotProduct_rootB (i j : Fin n) :
    rootB n i ⬝ᵥ rootB n j = -2 * cos (π / CoxeterMatrix.B n i j) := by
  simp only [rootB, CoxeterMatrix.B, Matrix.of_apply]
  split_ifs <;> simp_all <;> grind

/-- The signed permutation `CoxeterMatrix.signedPermB n i` is the reflection in the `i`-th simple
root of type `Bₙ`. -/
lemma toModuleEnd_signedPermB (i : Fin n) (x : Fin n → ℝ) :
    WreathProduct.toModuleEnd (Fin n) ℝ (signedPermB n i) x = x - (x ⬝ᵥ rootB n i) • rootB n i := by
  funext k
  simp only [signedPermB, rootB]
  split_ifs with h
  · rcases eq_or_ne k i with rfl | hki
    · simp [Fin.ext_iff]
    · rcases eq_or_ne k ⟨i + 1, h⟩ with rfl | hkj
      · simp [hki]
      · simp [Equiv.swap_apply_of_ne_of_ne hki hkj, hki, hkj]
  · rcases eq_or_ne k i with rfl | hki
    · simp [mul_right_comm _ (x k), two_mul]
    · simp [hki]

/-- A family of vectors of `ℝⁿ` which is `eₖ - eₖ₊₁` at every `k` with `k + 1 < n` spans `ℝⁿ` as
soon as its span contains the last coordinate vector. -/
lemma top_le_span_of_single_sub_single {r : Fin n → Fin n → ℝ}
    (hr : ∀ (k : Fin n) (h : (k : ℕ) + 1 < n), r k = Pi.single k 1 - Pi.single ⟨k + 1, h⟩ 1)
    (hlast : ∀ k : Fin n, (k : ℕ) + 1 = n → Pi.single k 1 ∈ span ℝ (Set.range r)) :
    ⊤ ≤ span ℝ (Set.range r) := by
  have key (d : ℕ) (k : Fin n) (hk : (k : ℕ) + d + 1 = n) :
      (Pi.single k 1 : Fin n → ℝ) ∈ span ℝ (Set.range r) := by
    induction d generalizing k with
    | zero => exact hlast k hk
    | succ d ih =>
      have h : (k : ℕ) + 1 < n := by omega
      rw [← sub_add_cancel (Pi.single k 1 : Fin n → ℝ) (Pi.single ⟨k + 1, h⟩ 1), ← hr k h]
      exact add_mem (subset_span ⟨k, rfl⟩) (ih ⟨k + 1, h⟩ (by rw [Fin.val_mk]; omega))
  rw [← (Pi.basisFun ℝ (Fin n)).span_eq, span_le]
  rintro _ ⟨k, rfl⟩
  rw [Pi.basisFun_apply]
  exact key (n - 1 - k) k (by omega)

/-- The simple roots of type `Bₙ` span `ℝⁿ`. -/
lemma top_le_span_rootB : ⊤ ≤ span ℝ (Set.range (rootB n)) :=
  top_le_span_of_single_sub_single (fun _ h ↦ dite_eq_left h) fun k hk ↦ by
    have hr : rootB n k = √2 • Pi.single k 1 := dite_eq_right hk.not_lt
    rw [← inv_smul_smul₀ (sqrt_ne_zero'.mpr zero_lt_two) (Pi.single k 1 : Fin n → ℝ), ← hr]
    exact smul_mem _ _ (subset_span ⟨k, rfl⟩)

variable (n) in
/-- The basis of `ℝⁿ` formed by the simple roots of type `Bₙ`. -/
noncomputable def basisB : Basis (Fin n) ℝ (Fin n → ℝ) :=
  .mk (linearIndependent_of_top_le_span_of_card_eq_finrank top_le_span_rootB (by simp))
    top_le_span_rootB

/-- The basis `CoxeterMatrix.basisB n` consists of the simple roots of type `Bₙ`. -/
@[simp]
lemma basisB_apply (i : Fin n) : basisB n i = rootB n i :=
  Basis.mk_apply ..

variable (n) in
/-- The signed permutations `CoxeterMatrix.signedPermB n i` satisfy the Coxeter relations of
`Bₙ`. -/
lemma isLiftable_signedPermB : (CoxeterMatrix.B n).IsLiftable (signedPermB n) :=
  isLiftable_of_basis (b := dotProductBilin ℝ ℝ) (v := basisB n) WreathProduct.toModuleEnd_injective
    (fun i j ↦ by simpa using rootB_dotProduct_rootB i j)
    fun i x ↦ by simpa using toModuleEnd_signedPermB i x

end CoxeterMatrix

namespace CoxeterSystem

/-- The homomorphism from a Coxeter group of type `Bₙ` to the signed permutations is injective. -/
lemma lift_signedPermB_injective (cs : CoxeterSystem (CoxeterMatrix.B n) W) :
    Function.Injective (cs.lift ⟨_, CoxeterMatrix.isLiftable_signedPermB n⟩) :=
  cs.lift_injective_of_basis (L := WreathProduct.toModuleEnd (Fin n) ℝ) (b := dotProductBilin ℝ ℝ)
    (v := CoxeterMatrix.basisB n)
    (fun i j ↦ by simpa using CoxeterMatrix.rootB_dotProduct_rootB i j)
    (fun i x ↦ by simpa using CoxeterMatrix.toModuleEnd_signedPermB i x) _

/-- The homomorphism from a Coxeter group of type `Bₙ` to the signed permutations is surjective:
the transpositions of adjacent coordinates and the sign change of the last coordinate generate the
signed permutations. -/
lemma lift_signedPermB_surjective (cs : CoxeterSystem (CoxeterMatrix.B n) W) :
    Function.Surjective (cs.lift ⟨_, CoxeterMatrix.isLiftable_signedPermB n⟩) := by
  rw [← MonoidHom.range_eq_top]
  refine WreathProduct.eq_top_of_swap_mem_of_mulSingle_mem (fun k hk ↦ ⟨cs.simple k, ?_⟩)
    fun k hk ↦ ⟨cs.simple k, ?_⟩
  · rw [lift_apply_simple, CoxeterMatrix.signedPermB, dite_eq_left hk]
  · rw [lift_apply_simple, CoxeterMatrix.signedPermB, dite_eq_right hk.not_lt]

/-- **`W(Bₙ)` is the wreath product `C₂ ≀ Sₙ`** (LMFDB `group.coxeter`): a Coxeter group of type
`Bₙ` is isomorphic to the group of signed permutations of `n` coordinates, the first `n - 1`
generators going to the transpositions of adjacent coordinates and the last one to the sign change
of the last coordinate. -/
noncomputable def mulEquivWreathProduct (cs : CoxeterSystem (CoxeterMatrix.B n) W) :
    W ≃* WreathProduct ℤˣ (Fin n) :=
  .ofBijective _ ⟨cs.lift_signedPermB_injective, cs.lift_signedPermB_surjective⟩

/-- `CoxeterSystem.mulEquivWreathProduct` sends the `i`-th generator to
`CoxeterMatrix.signedPermB n i`. -/
@[simp]
lemma mulEquivWreathProduct_simple (cs : CoxeterSystem (CoxeterMatrix.B n) W) (i : Fin n) :
    cs.mulEquivWreathProduct (cs.simple i) = CoxeterMatrix.signedPermB n i :=
  cs.lift_apply_simple _ i

/-- **`W(Bₙ)` has order `2ⁿ n!`** (LMFDB `group.coxeter`). -/
lemma nat_card_of_B (cs : CoxeterSystem (CoxeterMatrix.B n) W) :
    Nat.card W = 2 ^ n * n.factorial := by
  rw [Nat.card_congr cs.mulEquivWreathProduct.toEquiv, WreathProduct.card, Nat.card_eq_fintype_card,
    Fintype.card_units_int, Nat.card_fin]

end CoxeterSystem
