import LeanBridge.ForMathlib.GroupTheory.SpecificGroups.OmegaGroup
import TauCeti.LinearAlgebra.Matrix.Block
import TauCeti.LinearAlgebra.Matrix.IsometryMatrices.FiniteField
import TauCeti.LinearAlgebra.QuadraticForm.OrthogonalGroup.Coordinate

/-!
# The orders of the orthogonal groups over `𝔽_q`, `q` odd

Let `Q` be a nondegenerate quadratic form on a vector space `V` with a basis, over a field in which
`2` is invertible. An automorphism of `V` is orthogonal for `Q` exactly when its matrix `X`
satisfies `Xᵀ A X = A`, where `A` is the Gram matrix of the bilinear form associated to `Q`, so that
the coordinate matrices identify `O(Q)` with Tau Ceti's group `Matrix.isometryMatrices A`
(`QuadraticForm.orthogonalGroupEquivIsometryMatrices`). Over `𝔽_q`, `q` odd, this transfers Tau
Ceti's orders of these matrix groups to the orthogonal groups (LMFDB `group.lie_type`):
`O(2m + 1, q)` has order `2 q^{m²} ∏_{i=1}^{m} (q^{2i} - 1)`, and the orthogonal group of a form in
`2 m + 2` variables has order `2 q^{m(m+1)} (q^{m+1} - ε) ∏_{i=1}^{m} (q^{2i} - 1)`, where `ε = ±1`
according as `(-1)^{m+1}` times the discriminant of the form is a square or not.

The hyperbolic form `x₁ y₁ + ⋯ + x_{m+1} y_{m+1}` has discriminant `(-1/4)^{m+1}`, so that `ε = 1`,
and the elliptic form `x₁ y₁ + ⋯ + x_m y_m + (z² + z w + ζ w²)` has discriminant
`(-1/4)^m (ζ - 1/4)`, so that `ε = -1`: `1 - 4 ζ`, the discriminant of `t² + t + ζ`, is not a square
as this polynomial has no root. As `SO(Q)` has index `2` in `O(Q)`, the groups `O⁺(n, q)` and
`O⁻(n, q)`, and the groups `SO⁺(n, q)` and `SO⁻(n, q)`, have different orders for every even
`n ≥ 2`, so they are not isomorphic.

## Main definitions

* `QuadraticForm.orthogonalGroupEquivIsometryMatrices`: `O(Q)` as the group of the matrices `X` with
  `Xᵀ A X = A`.

## Main results

* `QuadraticForm.natCard_orthogonalGroup_of_finrank_eq_two_mul_add_one`,
  `QuadraticForm.natCard_orthogonalGroup_of_card_eq_two_mul_add_two`: the orders of the orthogonal
  groups of the nondegenerate quadratic forms over `𝔽_q`, `q` odd.
* `QuadraticForm.natCard_orthogonalGroup_parabolicForm`,
  `QuadraticForm.natCard_orthogonalGroup_hyperbolicForm_of_invertible_two`,
  `QuadraticForm.natCard_orthogonalGroup_ellipticForm_of_invertible_two` (LMFDB `group.lie_type`):
  the orders of `O(2m + 1, q)`, `O⁺(2m + 2, q)` and `O⁻(2m + 2, q)`. For every `q`, the orders of
  `O⁺(2m + 2, q)` and `O⁻(2m + 2, q)` are in `OrthogonalOrderTwo.lean`.
* `QuadraticForm.isEmpty_orthogonalGroup_hyperbolicForm_mulEquiv_ellipticForm_of_invertible_two`,
  `isEmpty_specialOrthogonalGroup_hyperbolicForm_mulEquiv_ellipticForm_of_invertible_two`
  (LMFDB `group.lie_type`): `O⁺(n, q) ≇ O⁻(n, q)` and `SO⁺(n, q) ≇ SO⁻(n, q)` for every even
  `n ≥ 2`.

## References

* D. E. Taylor, *The Geometry of the Classical Groups* (1992), Chapter 11.
-/

open Module Matrix TauCeti QuadraticMap

variable {F V ι : Type*} [Field F] [Invertible (2 : F)] [AddCommGroup V] [Module F V] [Fintype ι]
  [DecidableEq ι] {Q : QuadraticForm F V} (b : Basis ι F V) (m : ℕ)

namespace QuadraticForm

private lemma ringChar_ne_two : ringChar F ≠ 2 :=
  fun h ↦ Invertible.ne_zero (2 : F) <| by rw [← Nat.cast_ofNat, ← h, CharP.cast_eq_zero]

/-- The discriminant of a nondegenerate quadratic form in a basis is nonzero. -/
lemma discr_ne_zero (hQ : Q.Nondegenerate) : Q.discr b ≠ 0 :=
  (LinearMap.nondegenerate_iff_det_ne_zero b).mp (nondegenerate_associated_iff.mpr hQ)

/-- **The orthogonal group as a matrix group**: for a nondegenerate quadratic form `Q` and a basis
`b`, the coordinate matrices identify `O(Q)` with the group of the matrices `X` such that
`Xᵀ A X = A`, where `A` is the Gram matrix of the bilinear form associated to `Q`. -/
noncomputable def orthogonalGroupEquivIsometryMatrices (hQ : Q.Nondegenerate) :
    orthogonalGroup Q ≃* isometryMatrices (Q.toMatrix b) where
  toFun g := ⟨LinearMap.toMatrix b b g, (mem_orthogonalGroup_iff_toMatrix Q b g).mp g.2⟩
  invFun X := ⟨LinearEquiv.ofIsUnitDet (f := toLin b b X) <| by
      rw [LinearMap.toMatrix_toLin]
      exact isUnit_det_of_mem_isometryMatrices (.of_ne_zero (discr_ne_zero b hQ)) X.2,
    (mem_orthogonalGroup_iff_toMatrix Q b _).mpr <| by
      rw [LinearEquiv.coe_ofIsUnitDet, LinearMap.toMatrix_toLin]
      exact X.2⟩
  left_inv g := by
    ext v
    simp
  right_inv X := by
    ext : 1
    simp
  map_mul' g h := by
    ext : 1
    simp [LinearMap.toMatrix_mul]

variable [Finite F] {m} in
/-- **The order of `O(2m + 1, q)`**: the orthogonal group of a nondegenerate quadratic form in
`2 m + 1` variables over `𝔽_q`, `q` odd, has order `2 q^{m²} ∏_{i=1}^{m} (q^{2i} - 1)`. -/
lemma natCard_orthogonalGroup_of_finrank_eq_two_mul_add_one (hQ : Q.Nondegenerate)
    (hV : finrank F V = 2 * m + 1) : (Nat.card (orthogonalGroup Q) : ℤ) =
      2 * Nat.card F ^ m ^ 2 * ∏ i ∈ Finset.range m, ((Nat.card F : ℤ) ^ (2 * (i + 1)) - 1) := by
  let _ : Fintype F := Fintype.ofFinite F
  have : FiniteDimensional F V := Module.finite_of_finrank_eq_succ hV
  let b : Basis (Fin (finrank F V)) F V := Module.finBasis F V
  rw [Nat.card_congr (orthogonalGroupEquivIsometryMatrices b hQ).toEquiv,
    Nat.card_eq_fintype_card (α := F)]
  exact (isSymm_toMatrix b Q).natCard_isometryMatrices_eq_of_card_eq_two_mul_add_one
    ringChar_ne_two (discr_ne_zero b hQ) (by simpa using hV)

variable [Fintype F] [DecidableEq F] {m} in
/-- **The order of `O^ε(2m + 2, q)`**: the orthogonal group of a nondegenerate quadratic form in
`2 m + 2` variables over `𝔽_q`, `q` odd, has order
`2 q^{m(m+1)} (q^{m+1} - ε) ∏_{i=1}^{m} (q^{2i} - 1)`, where `ε = ±1` according as `(-1)^{m+1}`
times its discriminant in a basis is a square or not. -/
lemma natCard_orthogonalGroup_of_card_eq_two_mul_add_two (hQ : Q.Nondegenerate)
    (hι : Fintype.card ι = 2 * m + 2) : (Nat.card (orthogonalGroup Q) : ℤ) =
      2 * Fintype.card F ^ (m * (m + 1)) *
          (Fintype.card F ^ (m + 1) - quadraticChar F ((-1) ^ (m + 1) * Q.discr b)) *
          ∏ i ∈ Finset.range m, ((Fintype.card F : ℤ) ^ (2 * (i + 1)) - 1) := by
  rw [Nat.card_congr (orthogonalGroupEquivIsometryMatrices b hQ).toEquiv]
  exact (isSymm_toMatrix b Q).natCard_isometryMatrices_eq_of_card_eq_two_mul_add_two
    ringChar_ne_two (discr_ne_zero b hQ) hι

variable [FiniteDimensional F V] [Nontrivial V] in
/-- The orthogonal group of a nondegenerate quadratic form on a nonzero space has twice the order of
its special orthogonal group, of index `2`. -/
lemma natCard_specialOrthogonalGroup_mul_two (hQ : Q.Nondegenerate) :
    Nat.card (specialOrthogonalGroup Q) * 2 = Nat.card (orthogonalGroup Q) := by
  rw [← index_specialOrthogonalWithin hQ, ← Nat.card_congr (specialOrthogonalWithinEquiv Q).toEquiv]
  exact Subgroup.card_mul_index _

/-- The Gram matrix of a product of quadratic forms in a product basis is block diagonal. -/
lemma toMatrix_prod {V' ι' : Type*} [AddCommGroup V'] [Module F V'] [Fintype ι'] [DecidableEq ι']
    (Q' : QuadraticForm F V') (b' : Basis ι' F V') :
    toMatrix (b.prod b') (Q.prod Q') = fromBlocks (Q.toMatrix b) 0 0 (Q'.toMatrix b') := by
  ext (i | i) (j | j) <;> simp [toMatrix]

variable (F) in
/-- The discriminant of the hyperbolic form `x₁ y₁ + ⋯ + x_m y_m` in the basis of the coordinate
vectors is `(-1/4)^m`. -/
lemma discr_hyperbolicForm :
    (hyperbolicForm F m).discr (Pi.basis fun _ ↦ Basis.finTwoProd F) = (-4⁻¹) ^ m := by
  have h : (hyperbolicForm F m).toMatrix (Pi.basis fun _ ↦ Basis.finTwoProd F) =
      blockDiagonal' fun _ ↦ !![0, 2⁻¹; 2⁻¹, 0] := by
    ext ⟨i, a⟩ ⟨j, c⟩
    by_cases h : i = j
    · subst h
      fin_cases a <;> fin_cases c <;>
        simp [toMatrix, hyperbolicForm, Pi.single_apply, apply_ite Prod.fst, apply_ite Prod.snd]
    · simp +contextual [toMatrix, hyperbolicForm, Pi.single_apply, apply_ite Prod.fst,
        apply_ite Prod.snd, blockDiagonal'_apply_ne _ _ _ h, Ne.symm h]
  rw [discr, h, det_blockDiagonal']
  norm_num [← mul_inv]

variable (F) [Finite F] in
/-- The discriminant of the elliptic form `x₁ y₁ + ⋯ + x_m y_m + (z² + z w + ζ w²)` in the basis of
the coordinate vectors is `(-1/4)^m (ζ - 1/4)`. -/
lemma discr_ellipticForm :
    (ellipticForm F m).discr ((Pi.basis fun _ ↦ Basis.finTwoProd F).prod (Basis.finTwoProd F)) =
      (-4⁻¹) ^ m * (anisotropicCoeff F - 4⁻¹) := by
  have h :
      (anisotropicPlane F).toMatrix (Basis.finTwoProd F) = !![1, 2⁻¹; 2⁻¹, anisotropicCoeff F] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [toMatrix, anisotropicPlane]
  rw [discr, ellipticForm, toMatrix_prod, det_fromBlocks_zero₂₁, ← discr, discr_hyperbolicForm, h]
  norm_num [← mul_inv]

variable (F) [Finite F] in
/-- **The order of `O(2m + 1, q)`** (LMFDB `group.lie_type`), for odd `q`: the orthogonal group of
the parabolic form `z² + x₁ y₁ + ⋯ + x_m y_m` has order `2 q^{m²} ∏_{i=1}^{m} (q^{2i} - 1)`. -/
lemma natCard_orthogonalGroup_parabolicForm : (Nat.card (orthogonalGroup (parabolicForm F m)) : ℤ) =
    2 * Nat.card F ^ m ^ 2 * ∏ i ∈ Finset.range m, ((Nat.card F : ℤ) ^ (2 * (i + 1)) - 1) :=
  natCard_orthogonalGroup_of_finrank_eq_two_mul_add_one (nondegenerate_parabolicForm F m) <| by
    simp [Module.finrank_pi_fintype]
    omega

variable (F) [Finite F] in
/-- **The order of `O⁺(2m + 2, q)`** (LMFDB `group.lie_type`), for odd `q`: the orthogonal group of
the hyperbolic form `x₁ y₁ + ⋯ + x_{m+1} y_{m+1}` has order
`2 q^{m(m+1)} (q^{m+1} - 1) ∏_{i=1}^{m} (q^{2i} - 1)`. -/
lemma natCard_orthogonalGroup_hyperbolicForm_of_invertible_two :
    (Nat.card (orthogonalGroup (hyperbolicForm F (m + 1))) : ℤ) = 2 * Nat.card F ^ (m * (m + 1)) *
        (Nat.card F ^ (m + 1) - 1) *
        ∏ i ∈ Finset.range m, ((Nat.card F : ℤ) ^ (2 * (i + 1)) - 1) := by
  classical
  let _ : Fintype F := Fintype.ofFinite F
  let b : Basis (Σ _ : Fin (m + 1), Fin 2) F (Fin (m + 1) → F × F) :=
    Pi.basis fun _ ↦ Basis.finTwoProd F
  have h4 : (4 : F)⁻¹ = 2⁻¹ ^ 2 := by
    rw [inv_pow]
    norm_num
  have h : (-1) ^ (m + 1) * (hyperbolicForm F (m + 1)).discr b = (2⁻¹ ^ (m + 1)) ^ 2 := by
    rw [discr_hyperbolicForm, h4, ← mul_pow, neg_one_mul, neg_neg, pow_right_comm]
  rw [natCard_orthogonalGroup_of_card_eq_two_mul_add_two b (nondegenerate_hyperbolicForm F _)
    (m := m) (by simp [add_mul, mul_comm]), h,
    quadraticChar_sq_one' (pow_ne_zero _ (inv_ne_zero two_ne_zero)), Nat.card_eq_fintype_card]

variable (F) [Finite F] in
/-- **The order of `O⁻(2m + 2, q)`** (LMFDB `group.lie_type`), for odd `q`: the orthogonal group of
the elliptic form `x₁ y₁ + ⋯ + x_m y_m + (z² + z w + ζ w²)` has order
`2 q^{m(m+1)} (q^{m+1} + 1) ∏_{i=1}^{m} (q^{2i} - 1)`. -/
lemma natCard_orthogonalGroup_ellipticForm_of_invertible_two :
    (Nat.card (orthogonalGroup (ellipticForm F m)) : ℤ) = 2 * Nat.card F ^ (m * (m + 1)) *
        (Nat.card F ^ (m + 1) + 1) *
        ∏ i ∈ Finset.range m, ((Nat.card F : ℤ) ^ (2 * (i + 1)) - 1) := by
  classical
  let _ : Fintype F := Fintype.ofFinite F
  let b : Basis ((Σ _ : Fin m, Fin 2) ⊕ Fin 2) F ((Fin m → F × F) × (F × F)) :=
    (Pi.basis fun _ ↦ Basis.finTwoProd F).prod (Basis.finTwoProd F)
  have h4 : (4 : F)⁻¹ = 2⁻¹ ^ 2 := by
    rw [inv_pow]
    norm_num
  have hm : (-1 : F) ^ (2 * m) = 1 := by
    rw [pow_mul, neg_one_sq, one_pow]
  have h : (-1) ^ (m + 1) * (ellipticForm F m).discr b =
      (2⁻¹ ^ m) ^ 2 * (2⁻¹ ^ 2 - anisotropicCoeff F) := by
    rw [discr_ellipticForm, h4]
    linear_combination (-(2⁻¹ ^ 2) ^ m * (anisotropicCoeff F - 2⁻¹ ^ 2)) * hm
  have hs : ¬IsSquare (2⁻¹ ^ 2 - anisotropicCoeff F) := by
    rintro ⟨s, hs⟩
    refine sq_add_add_anisotropicCoeff_ne_zero F (s - 2⁻¹) ?_
    linear_combination -hs + (2⁻¹ - s) * mul_inv_cancel₀ (two_ne_zero (α := F))
  rw [natCard_orthogonalGroup_of_card_eq_two_mul_add_two b (nondegenerate_ellipticForm F m)
    (m := m) (by simp [mul_comm]), h, map_mul,
    quadraticChar_sq_one' (pow_ne_zero _ (inv_ne_zero two_ne_zero)), one_mul,
    quadraticChar_neg_one_iff_not_isSquare.mpr hs, Nat.card_eq_fintype_card, sub_neg_eq_add]

variable (F) [Finite F] in
/-- `O⁺(2m + 2, q)` and `O⁻(2m + 2, q)` have different orders for odd `q`. -/
lemma natCard_orthogonalGroup_hyperbolicForm_ne_ellipticForm_of_invertible_two :
    Nat.card (orthogonalGroup (hyperbolicForm F (m + 1))) ≠
      Nat.card (orthogonalGroup (ellipticForm F m)) := by
  intro h
  have hq : (1 : ℤ) < Nat.card F := by exact_mod_cast Finite.one_lt_card
  have hP : ∏ i ∈ Finset.range m, ((Nat.card F : ℤ) ^ (2 * (i + 1)) - 1) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ sub_ne_zero.mpr (one_lt_pow₀ hq (by omega)).ne'
  have h2 : 2 * (Nat.card F : ℤ) ^ (m * (m + 1)) ≠ 0 :=
    mul_ne_zero two_ne_zero (pow_ne_zero _ (by omega))
  have h' : (Nat.card F : ℤ) ^ (m + 1) - 1 = Nat.card F ^ (m + 1) + 1 := by
    refine mul_left_cancel₀ h2 (mul_right_cancel₀ hP ?_)
    rw [← natCard_orthogonalGroup_hyperbolicForm_of_invertible_two,
      ← natCard_orthogonalGroup_ellipticForm_of_invertible_two, h]
  linarith

variable (F) [Finite F] in
/-- **`O⁺(n, q) ≇ O⁻(n, q)`** (LMFDB `group.lie_type`) for every even `n = 2 m + 2` and odd `q`: the
orthogonal groups of the hyperbolic and the elliptic forms have different orders. -/
lemma isEmpty_orthogonalGroup_hyperbolicForm_mulEquiv_ellipticForm_of_invertible_two :
    IsEmpty (orthogonalGroup (hyperbolicForm F (m + 1)) ≃* orthogonalGroup (ellipticForm F m)) :=
  ⟨fun e ↦ natCard_orthogonalGroup_hyperbolicForm_ne_ellipticForm_of_invertible_two F m
    (Nat.card_congr e.toEquiv)⟩

variable (F) [Finite F] in
/-- **`SO⁺(n, q) ≇ SO⁻(n, q)`** (LMFDB `group.lie_type`) for every even `n = 2 m + 2` and odd `q`:
the special orthogonal groups of the hyperbolic and the elliptic forms have index `2` in groups of
different orders. -/
lemma isEmpty_specialOrthogonalGroup_hyperbolicForm_mulEquiv_ellipticForm_of_invertible_two :
    IsEmpty (specialOrthogonalGroup (hyperbolicForm F (m + 1)) ≃*
      specialOrthogonalGroup (ellipticForm F m)) :=
  ⟨fun e ↦ natCard_orthogonalGroup_hyperbolicForm_ne_ellipticForm_of_invertible_two F m <| by
    rw [← natCard_specialOrthogonalGroup_mul_two (nondegenerate_hyperbolicForm F _),
      ← natCard_specialOrthogonalGroup_mul_two (nondegenerate_ellipticForm F m),
      Nat.card_congr e.toEquiv]⟩

end QuadraticForm
