import TauCeti.LinearAlgebra.RootSystem.Weyl.TypeD.Basic
import LeanBridge.ForMathlib.GroupTheory.Coxeter.SignedPermutation

/-!
# The Coxeter group of type `Dₙ` is the even-sign hyperoctahedral group

The Coxeter group `W(Dₙ)` of LMFDB `group.coxeter` has order `2ⁿ⁻¹ n!` and the structure
`C₂ⁿ⁻¹.Sₙ`: it is the group of signed permutations of `n` coordinates with an even number of sign
changes, Tau Ceti's `TauCeti.DynkinType.typeDWeylSubgroup n`. The isomorphism sends the first
`n - 1` generators of Mathlib's `CoxeterMatrix.D n` to the transpositions of adjacent coordinates
and the last one to the transposition of the last two coordinates followed by the change of both
their signs. These are the reflections in the vectors `eₖ - eₖ₊₁` and `eₙ₋₂ + eₙ₋₁` of `ℝⁿ`, whose
Gram matrix is `-2 cos (π / mᵢⱼ)`, and the argument is that of type `Bₙ`.

The underlying permutation of the coordinates maps `W(Dₙ)` onto `Sₙ`, and its kernel, the even sign
changes, is the group `C₂ⁿ⁻¹ = (ℤˣ)ⁿ⁻¹` of the signs of the first `n - 1` coordinates, since the
last sign is their product. We assume `2 ≤ n`: Mathlib's `CoxeterMatrix.D 1` is the matrix of `A₁`,
of order `2` rather than `2⁰ 1! = 1`, and `CoxeterMatrix.D 0` is empty.

## Main definitions

* `CoxeterSystem.mulEquivTypeDWeylSubgroup` (LMFDB `group.coxeter`): `W(Dₙ)` is isomorphic to the
  group of signed permutations of `n` coordinates with an even number of sign changes.
* `CoxeterSystem.toPermOfD`: the homomorphism from `W(Dₙ)` onto `Sₙ`.
* `CoxeterSystem.kerToPermOfDMulEquiv` and `CoxeterSystem.quotientKerToPermOfDMulEquiv` (LMFDB
  `group.coxeter`): `W(Dₙ)` has the structure `C₂ⁿ⁻¹.Sₙ`, since the kernel of
  `CoxeterSystem.toPermOfD` is `C₂ⁿ⁻¹` and its quotient is `Sₙ`.

## Main results

* `CoxeterSystem.nat_card_of_D` (LMFDB `group.coxeter`): `W(Dₙ)` has order `2ⁿ⁻¹ n!`.
* `CoxeterSystem.nat_card_ker_toPermOfD` and `CoxeterSystem.sq_eq_one_of_mem_ker_toPermOfD`: the
  even sign changes have order `2ⁿ⁻¹` and exponent dividing `2`.

## References

* N. Bourbaki, *Lie Groups and Lie Algebras, Chapters 4--6*, Chapter VI, §4, no. 8.
* J. E. Humphreys, *Reflection Groups and Coxeter Groups*, §2.10.
-/

open Module Real Submodule TauCeti DynkinType LeanBridge

variable {W : Type*} [Group W] {n : ℕ}

namespace CoxeterMatrix

variable (n) in
/-- The signed permutations realizing the generators of `CoxeterMatrix.D n`: the transposition of
the coordinates `i` and `i + 1` for `i + 1 < n`, and the transposition of the last two coordinates
with both signs changed for the last index. -/
def signedPermD (i : Fin n) : WreathProduct ℤˣ (Fin n) :=
  if h : (i : ℕ) + 1 < n then .inr (.swap i ⟨i + 1, h⟩)
  else negSwap ⟨i - 1, (Nat.sub_le _ _).trans_lt i.isLt⟩ i

variable (n) in
/-- The simple roots of type `Dₙ` in `ℝⁿ`: `eᵢ - eᵢ₊₁` for `i + 1 < n`, and `eₙ₋₂ + eₙ₋₁`. -/
noncomputable def rootD (i : Fin n) : Fin n → ℝ :=
  if h : (i : ℕ) + 1 < n then Pi.single i 1 - Pi.single ⟨i + 1, h⟩ 1
  else Pi.single ⟨i - 1, (Nat.sub_le _ _).trans_lt i.isLt⟩ 1 + Pi.single i 1

/-- The Gram matrix of the simple roots of type `Dₙ` is `-2 cos (π / mᵢⱼ)`. -/
lemma rootD_dotProduct_rootD (hn : 2 ≤ n) (i j : Fin n) :
    rootD n i ⬝ᵥ rootD n j = -2 * cos (π / CoxeterMatrix.D n i j) := by
  simp only [rootD, CoxeterMatrix.D, Matrix.of_apply]
  split_ifs <;> simp_all <;> grind

/-- The signed permutation `CoxeterMatrix.signedPermD n i` is the reflection in the `i`-th simple
root of type `Dₙ`. -/
lemma toModuleEnd_signedPermD (hn : 2 ≤ n) (i : Fin n) (x : Fin n → ℝ) :
    WreathProduct.toModuleEnd (Fin n) ℝ (signedPermD n i) x = x - (x ⬝ᵥ rootD n i) • rootD n i := by
  funext k
  simp only [signedPermD, rootD]
  split_ifs with h
  · rcases eq_or_ne k i with rfl | hki
    · simp [Fin.ext_iff]
    · rcases eq_or_ne k ⟨i + 1, h⟩ with rfl | hkj
      · simp [hki]
      · simp [Equiv.swap_apply_of_ne_of_ne hki hkj, hki, hkj]
  · have hi : (⟨i - 1, (Nat.sub_le _ _).trans_lt i.isLt⟩ : Fin n) ≠ i := by
      rw [Ne, Fin.ext_iff, Fin.val_mk]
      omega
    rcases eq_or_ne k i with rfl | hki
    · simp [hi.symm]
    · rcases eq_or_ne k ⟨i - 1, (Nat.sub_le _ _).trans_lt i.isLt⟩ with rfl | hkj
      · simp [hi]
      · simp [Equiv.swap_apply_of_ne_of_ne hkj hki, hki, hkj]

/-- The simple roots of type `Dₙ` span `ℝⁿ`. -/
lemma top_le_span_rootD (hn : 2 ≤ n) : ⊤ ≤ span ℝ (Set.range (rootD n)) :=
  top_le_span_of_single_sub_single (fun _ h ↦ dite_eq_left h) fun k hk ↦ by
    have hk' : (k : ℕ) - 1 + 1 < n := by omega
    have hr : rootD n k - rootD n ⟨k - 1, by omega⟩ = (2 : ℝ) • Pi.single k 1 := by
      rw [rootD, dite_eq_right hk.not_lt, rootD, dite_eq_left hk']
      funext l
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.single_apply, Fin.ext_iff]
      split_ifs <;> first | omega | ring1
    rw [← inv_smul_smul₀ (two_ne_zero : (2 : ℝ) ≠ 0) (Pi.single k 1 : Fin n → ℝ), ← hr]
    exact smul_mem _ _ (sub_mem (subset_span ⟨k, rfl⟩) (subset_span ⟨_, rfl⟩))

/-- The basis of `ℝⁿ` formed by the simple roots of type `Dₙ`. -/
noncomputable def basisD (hn : 2 ≤ n) : Basis (Fin n) ℝ (Fin n → ℝ) :=
  .mk (linearIndependent_of_top_le_span_of_card_eq_finrank (top_le_span_rootD hn) (by simp))
    (top_le_span_rootD hn)

/-- The basis `CoxeterMatrix.basisD hn` consists of the simple roots of type `Dₙ`. -/
@[simp]
lemma basisD_apply (hn : 2 ≤ n) (i : Fin n) : basisD hn i = rootD n i :=
  Basis.mk_apply ..

/-- The signed permutations `CoxeterMatrix.signedPermD n i` satisfy the Coxeter relations of
`Dₙ`. -/
lemma isLiftable_signedPermD (hn : 2 ≤ n) : (CoxeterMatrix.D n).IsLiftable (signedPermD n) :=
  isLiftable_of_basis (b := dotProductBilin ℝ ℝ) (v := basisD hn)
    WreathProduct.toModuleEnd_injective (fun i j ↦ by simpa using rootD_dotProduct_rootD hn i j)
    fun i x ↦ by simpa using toModuleEnd_signedPermD hn i x

end CoxeterMatrix

namespace LeanBridge.WreathProduct

/-- A subgroup of `ℤˣ ≀ Sₙ` containing all permutations of the coordinates and the change of the
signs of two distinct coordinates contains the change of the signs of any two distinct
coordinates. -/
lemma inl_mulSingle_mul_mulSingle_mem {H : Subgroup (WreathProduct ℤˣ (Fin n))}
    (hinr : ∀ σ : Equiv.Perm (Fin n), SemidirectProduct.inr σ ∈ H) {a b : Fin n} (hab : a ≠ b)
    (h : SemidirectProduct.inl (Pi.mulSingle a (-1) * Pi.mulSingle b (-1)) ∈ H) {i j : Fin n}
    (hij : i ≠ j) : SemidirectProduct.inl (Pi.mulSingle i (-1) * Pi.mulSingle j (-1)) ∈ H := by
  -- Conjugating by a permutation `σ` moves the two sign changes to `σ x` and `σ y`.
  have hconj (σ : Equiv.Perm (Fin n)) {x y : Fin n}
      (hxy : SemidirectProduct.inl (Pi.mulSingle x (-1) * Pi.mulSingle y (-1)) ∈ H) :
      SemidirectProduct.inl (Pi.mulSingle (σ x) (-1) * Pi.mulSingle (σ y) (-1)) ∈ H := by
    convert mul_mem (mul_mem (hinr σ) hxy) (inv_mem (hinr σ)) using 1
    rw [← map_inv, ← SemidirectProduct.inl_aut]
    congr 1
    funext k
    simp [Pi.mulSingle_apply, Equiv.symm_apply_eq]
  -- First move `a` to `i`, then the image of `b` to `j`, which fixes `i`.
  have hb : i ≠ Equiv.swap a i b := fun hc ↦ hab
    ((Equiv.swap_apply_eq_iff.mp hc.symm).trans (Equiv.swap_apply_right a i)).symm
  simpa only [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hb hij] using
    hconj (.swap (Equiv.swap a i b) j) (hconj (.swap a i) h)

/-- **Generators of the even-sign subgroup.** A subgroup of `ℤˣ ≀ Sₙ` containing the
transpositions of adjacent coordinates and the transposition of the last two coordinates with both
signs changed contains the signed permutations with an even number of sign changes. -/
lemma typeDWeylSubgroup_le (hn : 2 ≤ n) {H : Subgroup (WreathProduct ℤˣ (Fin n))}
    (hswap : ∀ (k : Fin n) (hk : (k : ℕ) + 1 < n), SemidirectProduct.inr (.swap k ⟨k + 1, hk⟩) ∈ H)
    (hneg : negSwap ⟨n - 2, by omega⟩ ⟨n - 1, by omega⟩ ∈ H) : typeDWeylSubgroup n ≤ H := by
  have hinr (σ : Equiv.Perm (Fin n)) : SemidirectProduct.inr σ ∈ H := inr_mem_of_swap_mem hswap σ
  have hne : (⟨n - 2, by omega⟩ : Fin n) ≠ ⟨n - 1, by omega⟩ := by
    rw [Ne, Fin.ext_iff, Fin.val_mk, Fin.val_mk]
    omega
  exact WreathProduct.ker_baseProd_le_of_inl_mulSingle_mul_mulSingle_mem_of_inr_swap_mem
    (fun _ _ _ ↦ hinr _) fun _ _ hij ↦ inl_mulSingle_mul_mulSingle_mem hinr hne
      ((mul_mem_cancel_right (hinr _)).mp hneg) hij

end LeanBridge.WreathProduct

namespace CoxeterSystem

/-- The homomorphism from a Coxeter group of type `Dₙ` to the signed permutations is injective. -/
lemma lift_signedPermD_injective (cs : CoxeterSystem (CoxeterMatrix.D n) W) (hn : 2 ≤ n) :
    Function.Injective (cs.lift ⟨_, CoxeterMatrix.isLiftable_signedPermD hn⟩) :=
  cs.lift_injective_of_basis (L := WreathProduct.toModuleEnd (Fin n) ℝ) (b := dotProductBilin ℝ ℝ)
    (v := CoxeterMatrix.basisD hn)
    (fun i j ↦ by simpa using CoxeterMatrix.rootD_dotProduct_rootD hn i j)
    (fun i x ↦ by simpa using CoxeterMatrix.toModuleEnd_signedPermD hn i x) _

/-- The image of a Coxeter group of type `Dₙ` in the signed permutations is the even-sign
subgroup. -/
lemma range_lift_signedPermD (cs : CoxeterSystem (CoxeterMatrix.D n) W) (hn : 2 ≤ n) :
    (cs.lift ⟨_, CoxeterMatrix.isLiftable_signedPermD hn⟩).range = typeDWeylSubgroup n := by
  refine le_antisymm ?_ <| WreathProduct.typeDWeylSubgroup_le hn (fun k hk ↦ ⟨cs.simple k, ?_⟩)
    ⟨cs.simple ⟨n - 1, by omega⟩, ?_⟩
  · rw [MonoidHom.range_eq_map, ← cs.subgroupClosure_range_simple, MonoidHom.map_closure,
      Subgroup.closure_le]
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    rw [SetLike.mem_coe, lift_apply_simple, CoxeterMatrix.signedPermD]
    split_ifs <;> simp [Finset.prod_mul_distrib]
  · rw [lift_apply_simple, CoxeterMatrix.signedPermD, dite_eq_left hk]
  · rw [lift_apply_simple, CoxeterMatrix.signedPermD]
    exact dite_eq_right (by rw [Fin.val_mk]; omega)

/-- **`W(Dₙ)` is the group of even signed permutations** (LMFDB `group.coxeter`): for `2 ≤ n`, a
Coxeter group of type `Dₙ` is isomorphic to the group of signed permutations of `n` coordinates
with an even number of sign changes. -/
noncomputable def mulEquivTypeDWeylSubgroup (cs : CoxeterSystem (CoxeterMatrix.D n) W)
    (hn : 2 ≤ n) : W ≃* typeDWeylSubgroup n :=
  (MonoidHom.ofInjective (cs.lift_signedPermD_injective hn)).trans
    (.subgroupCongr (cs.range_lift_signedPermD hn))

/-- `CoxeterSystem.mulEquivTypeDWeylSubgroup` sends the `i`-th generator to
`CoxeterMatrix.signedPermD n i`. -/
@[simp]
lemma coe_mulEquivTypeDWeylSubgroup_simple (cs : CoxeterSystem (CoxeterMatrix.D n) W) (hn : 2 ≤ n)
    (i : Fin n) : (cs.mulEquivTypeDWeylSubgroup hn (cs.simple i) : WreathProduct ℤˣ (Fin n)) =
      CoxeterMatrix.signedPermD n i :=
  cs.lift_apply_simple _ i

/-- **`W(Dₙ)` has order `2ⁿ⁻¹ n!`** (LMFDB `group.coxeter`), for `2 ≤ n`. -/
lemma nat_card_of_D (cs : CoxeterSystem (CoxeterMatrix.D n) W) (hn : 2 ≤ n) :
    Nat.card W = 2 ^ (n - 1) * n.factorial := by
  rw [Nat.card_congr (cs.mulEquivTypeDWeylSubgroup hn).toEquiv, card_typeDWeylSubgroup (by omega)]

/-- The homomorphism from a Coxeter group of type `Dₙ` onto `Sₙ`: the permutation of the
coordinates underlying the corresponding even signed permutation. -/
noncomputable def toPermOfD (cs : CoxeterSystem (CoxeterMatrix.D n) W) (hn : 2 ≤ n) :
    W →* Equiv.Perm (Fin n) :=
  SemidirectProduct.rightHom.comp ((typeDWeylSubgroup n).subtype.comp
    (cs.mulEquivTypeDWeylSubgroup hn).toMonoidHom)

/-- `CoxeterSystem.toPermOfD` is surjective. -/
lemma toPermOfD_surjective (cs : CoxeterSystem (CoxeterMatrix.D n) W) (hn : 2 ≤ n) :
    Function.Surjective (cs.toPermOfD hn) :=
  fun σ ↦ ⟨(cs.mulEquivTypeDWeylSubgroup hn).symm ⟨.inr σ, by simp⟩, by simp [toPermOfD]⟩

/-- **`W(Dₙ)` modulo the even sign changes is `Sₙ`** (LMFDB `group.coxeter`). -/
noncomputable def quotientKerToPermOfDMulEquiv (cs : CoxeterSystem (CoxeterMatrix.D n) W)
    (hn : 2 ≤ n) : W ⧸ (cs.toPermOfD hn).ker ≃* Equiv.Perm (Fin n) :=
  QuotientGroup.quotientKerEquivOfSurjective _ (cs.toPermOfD_surjective hn)

/-- **The even sign changes in `W(Dₙ)` form a group of order `2ⁿ⁻¹`** (LMFDB `group.coxeter`). -/
lemma nat_card_ker_toPermOfD (cs : CoxeterSystem (CoxeterMatrix.D n) W) (hn : 2 ≤ n) :
    Nat.card (cs.toPermOfD hn).ker = 2 ^ (n - 1) := by
  refine Nat.eq_of_mul_eq_mul_right n.factorial_pos ?_
  rw [← cs.nat_card_of_D hn, ← (cs.toPermOfD hn).ker.card_mul_index, Subgroup.index,
    Nat.card_congr (cs.quotientKerToPermOfDMulEquiv hn).toEquiv, Nat.card_perm, Nat.card_fin]

/-- **The even sign changes in `W(Dₙ)` have exponent dividing `2`** (LMFDB `group.coxeter`), so that
they form an elementary abelian group `C₂ⁿ⁻¹`. -/
lemma sq_eq_one_of_mem_ker_toPermOfD (cs : CoxeterSystem (CoxeterMatrix.D n) W) (hn : 2 ≤ n) {w : W}
    (hw : w ∈ (cs.toPermOfD hn).ker) : w ^ 2 = 1 := by
  refine (cs.mulEquivTypeDWeylSubgroup hn).injective (Subtype.ext ?_)
  rw [map_pow, map_one, Subgroup.coe_pow, OneMemClass.coe_one]
  rw [MonoidHom.mem_ker, toPermOfD, MonoidHom.comp_apply, MonoidHom.comp_apply] at hw
  rw [← SemidirectProduct.inl_left_mul_inr_right
    (cs.mulEquivTypeDWeylSubgroup hn w : WreathProduct ℤˣ (Fin n))]
  simp only [MulEquiv.coe_toMonoidHom, Subgroup.coe_subtype, SemidirectProduct.rightHom_eq_right]
    at hw
  rw [hw, map_one, mul_one, ← map_pow, ← map_one SemidirectProduct.inl]
  exact congrArg _ (funext fun _ ↦ (sq _).trans (Int.units_mul_self _))

/-- The signs of the first `n - 1` coordinates of the even sign changes in `W(Dₙ)`. -/
noncomputable def kerToPermOfDToPi (cs : CoxeterSystem (CoxeterMatrix.D n) W) (hn : 2 ≤ n) :
    (cs.toPermOfD hn).ker →* (Fin (n - 1) → ℤˣ) :=
  .mk' (fun w i ↦ (cs.mulEquivTypeDWeylSubgroup hn w : WreathProduct ℤˣ (Fin n)).left
    (i.castLE (n.sub_le 1))) fun w _ ↦ funext fun _ ↦ by
      have hw : (cs.mulEquivTypeDWeylSubgroup hn w : WreathProduct ℤˣ (Fin n)).right = 1 := w.2
      simp [hw]

/-- `CoxeterSystem.kerToPermOfDToPi` is injective: the sign of the last coordinate is the product
of the others. -/
lemma kerToPermOfDToPi_injective (cs : CoxeterSystem (CoxeterMatrix.D n) W) (hn : 2 ≤ n) :
    Function.Injective (cs.kerToPermOfDToPi hn) := by
  refine (injective_iff_map_eq_one _).mpr fun w h ↦ Subtype.ext <|
    (cs.mulEquivTypeDWeylSubgroup hn).map_eq_one_iff.mp <| Subtype.ext <| SemidirectProduct.ext
      (funext fun i ↦ ?_) w.2
  have hlast : n - 1 < n := by omega
  have hl (i : Fin n) (hi : i ≠ ⟨n - 1, hlast⟩) :
      (cs.mulEquivTypeDWeylSubgroup hn w : WreathProduct ℤˣ (Fin n)).left i = 1 :=
    congrFun h ⟨i, (Nat.le_sub_one_of_lt i.isLt).lt_of_ne fun h ↦ hi (Fin.ext h)⟩
  rcases eq_or_ne i ⟨n - 1, hlast⟩ with rfl | hi
  · exact (Fintype.prod_eq_single _ hl).symm.trans
      (mem_typeDWeylSubgroup_iff.mp (cs.mulEquivTypeDWeylSubgroup hn w).2)
  · exact hl i hi

/-- **The even sign changes in `W(Dₙ)` form the group `C₂ⁿ⁻¹`** (LMFDB `group.coxeter`): for
`2 ≤ n`, the kernel of `CoxeterSystem.toPermOfD` is isomorphic to `(ℤˣ)ⁿ⁻¹` by the signs of the
first `n - 1` coordinates. -/
noncomputable def kerToPermOfDMulEquiv (cs : CoxeterSystem (CoxeterMatrix.D n) W) (hn : 2 ≤ n) :
    (cs.toPermOfD hn).ker ≃* (Fin (n - 1) → ℤˣ) :=
  .ofBijective _ <| (cs.kerToPermOfDToPi_injective hn).bijective_of_nat_card_le <| by
    rw [cs.nat_card_ker_toPermOfD hn, Nat.card_fun, Nat.card_eq_fintype_card,
      Fintype.card_units_int, Nat.card_fin]

end CoxeterSystem
