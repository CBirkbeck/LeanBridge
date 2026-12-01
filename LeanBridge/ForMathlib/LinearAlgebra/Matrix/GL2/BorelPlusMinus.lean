import LeanBridge.ForMathlib.LinearAlgebra.Matrix.GL2.Borel
import LeanBridge.ForMathlib.LinearAlgebra.Matrix.GL2.SplitCartanConjugacy

/-!
# The upper triangular matrices `(a b; 0 ±a)` of `GL₂`

The invertible upper triangular `2 × 2` matrices whose two diagonal entries agree up to sign,
`(a b; 0 ±a)`, form a subgroup of the Borel subgroup of `GL₂(R)`. Up to conjugation it is the image
of a maximal mod-`ℓ` Galois representation of an elliptic curve over `ℚ` with complex
multiplication by an order in which `ℓ` ramifies (LMFDB `ec.maximal_galois_rep`): the Cartan
subgroup of the dual numbers `𝔽_ℓ[ε]`, of the matrices `(a b; 0 a)`, together with the matrix
`(-1 0; 0 1)` of the conjugation `ε ↦ -ε`.

Over `𝔽_p` it is the whole Borel subgroup exactly when `p ≤ 3`: the units of `𝔽₂` and `𝔽₃` are
`±1`, while for `p ≥ 5` the matrix `(1 0; 0 2)` is upper triangular with `2 ≠ ±1`. So a conjugate of
it is a Borel subgroup exactly when `p ≤ 3`, both groups having `p (p - 1)²` elements then, and the
Borel subgroup being larger otherwise.

For a free algebra of rank `2` over a field with a basis `(ε, 1)` such that `ε² = 0`, a ring of
dual numbers, the Cartan subgroup (the image of the units in `GL₂`) consists of the matrices
`(a b; 0 a)`.

## Main definitions

* `Matrix.GeneralLinearGroup.upperTriangularPlusMinus`: the subgroup of the matrices `(a b; 0 ±a)`.

## Main results

* `Matrix.GeneralLinearGroup.upperTriangularPlusMinus_le_gl2Borel`: it lies in the Borel subgroup.
* `Matrix.GeneralLinearGroup.upperTriangularPlusMinus_eq_gl2Borel_iff` (LMFDB
  `ec.maximal_galois_rep`): over `𝔽_p` it is the Borel subgroup exactly when `p ≤ 3`.
* `Matrix.GeneralLinearGroup.isBorelSubgroup_map_conj_upperTriangularPlusMinus_iff` (LMFDB
  `ec.maximal_galois_rep`): a conjugate of it is a Borel subgroup of `GL₂(𝔽_p)` exactly when
  `p ≤ 3`.
* `Matrix.GeneralLinearGroup.mem_cartanSubgroup_iff_of_mul_self_eq_zero` (LMFDB
  `ec.maximal_galois_rep`): the Cartan subgroup of the dual numbers in the basis `(ε, 1)`.
-/

open Matrix Module TauCeti

namespace Matrix.GeneralLinearGroup

variable {R : Type*} [CommRing R] {p : ℕ} [Fact p.Prime] {F : Type*} [Field F] {A : Type*}
  [CommRing A] [Algebra F A] (b : Basis (Fin 2) F A) (u : A)

/-- The subgroup of `GL₂(R)` of the **upper triangular matrices `(a b; 0 ±a)`** whose diagonal
entries agree up to sign. Up to conjugation it is the image of a maximal mod-`ℓ` Galois
representation of an elliptic curve over `ℚ` with complex multiplication by an order in which `ℓ`
ramifies (LMFDB `ec.maximal_galois_rep`). -/
def upperTriangularPlusMinus : Subgroup (GL (Fin 2) R) where
  carrier := {g | g 1 0 = 0 ∧ (g 1 1 = g 0 0 ∨ g 1 1 = -g 0 0)}
  one_mem' := ⟨by simp, .inl (by simp)⟩
  mul_mem' := by
    rintro g h ⟨hg, hg'⟩ ⟨hh, hh'⟩
    refine ⟨by simp [Matrix.mul_apply, hg, hh], ?_⟩
    simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, hg, hh, zero_mul, mul_zero,
      add_zero, zero_add]
    rcases hg' with hg' | hg' <;> rcases hh' with hh' | hh' <;> rw [hg', hh']
    · exact .inl rfl
    · exact .inr (by ring1)
    · exact .inr (by ring1)
    · exact .inl (by ring1)
  inv_mem' := by
    rintro g ⟨hg, hg' | hg'⟩ <;> simp [inv_def, adjugate_fin_two, hg, hg']

lemma mem_upperTriangularPlusMinus {g : GL (Fin 2) R} :
    g ∈ upperTriangularPlusMinus ↔ g 1 0 = 0 ∧ (g 1 1 = g 0 0 ∨ g 1 1 = -g 0 0) :=
  Iff.rfl

/-- **The matrices `(a b; 0 ±a)` are upper triangular.** -/
lemma upperTriangularPlusMinus_le_gl2Borel : upperTriangularPlusMinus ≤ GL2Borel R :=
  fun _ hg ↦ GL2Borel.mem_iff.mpr hg.1

/-- **Over `𝔽_p` the matrices `(a b; 0 ±a)` form the Borel subgroup exactly when `p ≤ 3`**
(LMFDB `ec.maximal_galois_rep`): the units of `𝔽₂` and `𝔽₃` are `±1`, while for `p ≥ 5` the
diagonal matrix `(1 0; 0 2)` is upper triangular but `2 ≠ ±1`. -/
lemma upperTriangularPlusMinus_eq_gl2Borel_iff :
    upperTriangularPlusMinus = GL2Borel (ZMod p) ↔ p ≤ 3 := by
  refine ⟨fun h ↦ ?_, fun hp ↦ le_antisymm upperTriangularPlusMinus_le_gl2Borel fun g hg ↦
    ⟨GL2Borel.mem_iff.mp hg, ?_⟩⟩
  · by_contra! hp
    have hne (n : ℕ) (hn₀ : n ≠ 0) (hn : n ≤ 3) : (n : ZMod p) ≠ 0 := fun h ↦ by
      have hpn : p ≤ n :=
        Nat.le_of_dvd (Nat.pos_of_ne_zero hn₀) ((ZMod.natCast_eq_zero_iff n p).mp h)
      omega
    have h2 : (2 : ZMod p) ≠ 0 := by exact_mod_cast hne 2 two_ne_zero (by norm_num)
    have hg : mkOfDetNeZero !![1, 0; 0, 2] (by simpa using h2) ∈ GL2Borel (ZMod p) :=
      GL2Borel.mem_iff.mpr (by simp)
    rw [← h, mem_upperTriangularPlusMinus] at hg
    rcases hg.2 with h' | h'
    · have h'' : (2 : ZMod p) = 1 := by simpa using h'
      exact hne 1 one_ne_zero (by norm_num) (by push_cast; linear_combination h'')
    · have h'' : (2 : ZMod p) = -1 := by simpa using h'
      exact hne 3 three_ne_zero le_rfl (by push_cast; linear_combination h'')
  · have hdet : g 0 0 * g 1 1 ≠ 0 := by
      have h : (g : Matrix (Fin 2) (Fin 2) (ZMod p)).det ≠ 0 := g.det_ne_zero
      rwa [det_fin_two, GL2Borel.mem_iff.mp hg, mul_zero, sub_zero] at h
    have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
    revert hdet
    generalize g 0 0 = x
    generalize g 1 1 = y
    interval_cases p <;> decide +revert

/-- **A conjugate of the matrices `(a b; 0 ±a)` is a Borel subgroup of `GL₂(𝔽_p)` exactly when
`p ≤ 3`** (LMFDB `ec.maximal_galois_rep`): a Borel subgroup has as many elements as the upper
triangular subgroup, which contains the matrices `(a b; 0 ±a)`, so it is one of their conjugates
only when the two subgroups are equal. -/
lemma isBorelSubgroup_map_conj_upperTriangularPlusMinus_iff (g : GL (Fin 2) (ZMod p)) :
    IsBorelSubgroup (upperTriangularPlusMinus.map (MulAut.conj g).toMonoidHom) ↔ p ≤ 3 := by
  refine ⟨fun ⟨k, hk⟩ ↦ upperTriangularPlusMinus_eq_gl2Borel_iff.mp ?_, fun hp ↦ ?_⟩
  · refine Subgroup.eq_of_le_of_card_ge upperTriangularPlusMinus_le_gl2Borel ?_
    have h : Nat.card (upperTriangularPlusMinus.map (MulAut.conj g).toMonoidHom) =
        Nat.card ((GL2Borel (ZMod p)).map (MulAut.conj k).toMonoidHom) := by
      rw [hk]
    rw [Subgroup.card_map_of_injective (f := (MulAut.conj g).toMonoidHom) (MulAut.conj g).injective,
      Subgroup.card_map_of_injective (f := (MulAut.conj k).toMonoidHom) (MulAut.conj k).injective]
      at h
    exact h.ge
  · rw [upperTriangularPlusMinus_eq_gl2Borel_iff.mpr hp]
    exact isBorelSubgroup_upperTriangularGroup.map_conj g

lemma repr_mul_basis_zero (hb₀ : b 0 * b 0 = 0) (hb₁ : b 1 = 1) :
    b.repr (u * b 0) = Finsupp.single 0 (b.repr u 1) := by
  conv_lhs => rw [← b.sum_repr u]
  rw [Fin.sum_univ_two, add_mul, smul_mul_assoc, smul_mul_assoc, hb₀, hb₁, one_mul, smul_zero,
    zero_add, map_smul, b.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one]

lemma leftMulMatrix_apply_one_zero (hb₀ : b 0 * b 0 = 0) (hb₁ : b 1 = 1) :
    Algebra.leftMulMatrix b u 1 0 = 0 := by
  simp [Algebra.leftMulMatrix_eq_repr_mul, repr_mul_basis_zero b u hb₀ hb₁]

lemma leftMulMatrix_apply_one_one (hb₀ : b 0 * b 0 = 0) (hb₁ : b 1 = 1) :
    Algebra.leftMulMatrix b u 1 1 = Algebra.leftMulMatrix b u 0 0 := by
  simp [Algebra.leftMulMatrix_eq_repr_mul, repr_mul_basis_zero b u hb₀ hb₁, hb₁]

/-- **The Cartan subgroup of the dual numbers** (LMFDB `ec.maximal_galois_rep`): for a basis
`(ε, 1)` of a rank-2 algebra with `ε² = 0`, the Cartan subgroup, the image of the units of the
algebra, consists of the matrices `(a b; 0 a)`: multiplication by `a + b ε` sends `ε` to `a ε` and
`1` to `a + b ε`. -/
lemma mem_cartanSubgroup_iff_of_mul_self_eq_zero (hb₀ : b 0 * b 0 = 0) (hb₁ : b 1 = 1)
    {g : GL (Fin 2) F} : g ∈ cartanSubgroup b ↔ g 1 0 = 0 ∧ g 1 1 = g 0 0 := by
  refine ⟨?_, fun ⟨h₁, h₂⟩ ↦ ?_⟩
  · rintro ⟨v, rfl⟩
    rw [coe_unitsLeftMulMatrix]
    exact ⟨leftMulMatrix_apply_one_zero b _ hb₀ hb₁, leftMulMatrix_apply_one_one b _ hb₀ hb₁⟩
  · have hr₁ : b.repr 1 = Finsupp.single 1 1 := by
      rw [← hb₁, b.repr_self]
    have hx : Algebra.leftMulMatrix b (g 0 1 • b 0 + g 0 0 • b 1) = g := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Algebra.leftMulMatrix_eq_repr_mul, repr_mul_basis_zero b _ hb₀ hb₁, hb₁, hr₁, h₁, h₂]
    have hu : IsUnit (g 0 1 • b 0 + g 0 0 • b 1) :=
      (isUnit_iff_det_leftMulMatrix_ne_zero b _).mpr (by rw [hx]; exact g.det_ne_zero)
    exact ⟨hu.unit, Units.ext (by rw [coe_unitsLeftMulMatrix, IsUnit.unit_spec, hx])⟩

end Matrix.GeneralLinearGroup
