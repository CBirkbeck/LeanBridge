import TauCeti.InformationTheory.Coding.Binary.Generators
import TauCeti.InformationTheory.Coding.MinimumDistance.Basic
import TauCeti.LinearAlgebra.IntegralLattice.ConstructionA.Even
import TauCeti.LinearAlgebra.IntegralLattice.PosDef.SmallRankUnimodular

/-!
# The extended binary Hamming code and the root lattice `E₈`

The extended binary Hamming code is the binary linear code of length eight spanned by the rows of
the generator matrix `[I₄ | J₄ - I₄]`: the `[7, 4]` Hamming code with generator matrix `[I₄ | A]` of
Huffman and Pless, followed by an overall parity bit. It is also the code checked by the matrix
whose first row is the all-ones word and whose other three rows, on the first seven coordinates,
form the parity-check matrix `[Aᵀ | I₃]` of the `[7, 4]` Hamming code, whose columns are the seven
nonzero vectors of `𝔽₂³`. It has dimension four and minimum distance four, so it corrects one error,
and it is a Type II code: doubly even and Euclidean self-dual.

Construction A at the modulus two (Tau Ceti's `TauCeti.ConstructionA.integralLattice`) attaches to a
self-orthogonal binary code `C` of length `n` the lattice of the integer vectors of `ℚⁿ` that reduce
to a word of `C` modulo two, with the dot product halved. For a Type II code this lattice is even,
unimodular and positive definite, so in length eight it is the root lattice `E₈`, the only such
lattice of rank eight. In particular the root lattice `E₈` (LMFDB label `8.1.1.1.1`) is isometric to
the Construction A lattice of the extended Hamming code: this is how `E₈` corresponds to the Hamming
code in the LMFDB knowl `lattice.history`.

## Main definitions

* `LeanBridge.ExtendedHamming.generator` and `LeanBridge.ExtendedHamming.parityCheck`: a generator
  matrix and a parity-check matrix of the extended binary Hamming code.
* `LeanBridge.extendedHammingCode`: the extended binary Hamming code, of length eight.
* `LeanBridge.ExtendedHamming.constructionALattice`: its Construction A lattice.

## Main results

* `LeanBridge.ConstructionA.nonempty_isometry_typeE₈RootLattice_integralLattice_of_isTypeII`: the
  Construction A lattice of a binary Type II code of length eight is isometric to `E₈`.
* `LeanBridge.ExtendedHamming.generator_mul_transpose_eq_zero` and
  `LeanBridge.ExtendedHamming.vecMulLinear_generator_injective`: the rows of `generator` are
  orthogonal, each to itself too, and linearly independent.
* `LeanBridge.ExtendedHamming.finrank_extendedHammingCode` and
  `LeanBridge.ExtendedHamming.hammingMinDist_extendedHammingCode`: the code has dimension four and
  minimum distance four.
* `LeanBridge.ExtendedHamming.isDoublyEven_extendedHammingCode`,
  `LeanBridge.ExtendedHamming.isSelfDual_extendedHammingCode` and
  `LeanBridge.ExtendedHamming.isTypeII_extendedHammingCode`: the code is doubly even and Euclidean
  self-dual, so it is Type II.
* `LeanBridge.ExtendedHamming.generatedBy_parityCheck` and
  `LeanBridge.ExtendedHamming.checkedBy_parityCheck`: the rows of `parityCheck` span the code, and
  they check it.
* `LeanBridge.ExtendedHamming.isPosDef_constructionALattice`,
  `LeanBridge.ExtendedHamming.isEven_constructionALattice`,
  `LeanBridge.ExtendedHamming.isUnimodular_constructionALattice` and
  `LeanBridge.ExtendedHamming.finrank_constructionALattice`: its Construction A lattice is positive
  definite, even and unimodular of rank eight.
* `LeanBridge.ExtendedHamming.nonempty_isometry_typeE₈RootLattice_constructionALattice` (LMFDB
  `lattice.history`): the root lattice `E₈` corresponds to the extended Hamming code, as its
  Construction A lattice.

## References

* W. C. Huffman and V. Pless, *Fundamentals of Error-Correcting Codes*, Chapter 1, for the Hamming
  codes and their extensions.
* W. Ebeling, *Lattices and Codes*, §1.3, for Construction A.
* J. H. Conway and N. J. A. Sloane, *Sphere Packings, Lattices and Groups*, Chapter 7, §2, for
  Construction A.
-/

open Matrix Module TauCeti IntegralLattice ConstructionA

namespace LeanBridge.ConstructionA

variable {ι : Type*} [Fintype ι] {C : LinearCode (ZMod 2) ι}

/-- **The Construction A lattice of a binary Type II code of length eight is the root lattice
`E₈`**: it is even, unimodular and positive definite of rank eight. -/
lemma nonempty_isometry_typeE₈RootLattice_integralLattice_of_isTypeII (hC : BinaryCode.IsTypeII C)
    (hι : Fintype.card ι = 8) : Nonempty (Isometry typeE₈RootLattice
      (integralLattice 2 C.toAddSubgroup (TwoPowCode.isTypeII_one_iff.mpr hC).le_euclideanDual)) :=
  (isPosDef_integralLattice 2 _ _).nonempty_isometry_typeE₈RootLattice_of_isEven
    (isUnimodular_integralLattice_toAddSubgroup_of_isSelfDual 2 hC.isSelfDual)
    (isEven_integralLattice_two_of_isDoublyEven hC.isDoublyEven)
    ((finrank_carrier _).trans <| (finrank_fintype_fun_eq_card ℚ).trans hι)

end LeanBridge.ConstructionA

namespace LeanBridge

namespace ExtendedHamming

/-- The generator matrix `[I₄ | J₄ - I₄]` of the extended binary Hamming code: the generator matrix
`[I₄ | A]` of the `[7, 4]` Hamming code, with `A` the matrix of the first three columns of
`J₄ - I₄`, followed by the column of parity bits. -/
def generator : Matrix (Fin 4) (Fin 8) (ZMod 2) :=
  !![1, 0, 0, 0, 0, 1, 1, 1;
     0, 1, 0, 0, 1, 0, 1, 1;
     0, 0, 1, 0, 1, 1, 0, 1;
     0, 0, 0, 1, 1, 1, 1, 0]

/-- The parity-check matrix of the extended binary Hamming code: the all-ones row, and below it the
parity-check matrix `[Aᵀ | I₃]` of the `[7, 4]` Hamming code, whose columns are the seven nonzero
vectors of `𝔽₂³`, followed by a zero column. -/
def parityCheck : Matrix (Fin 4) (Fin 8) (ZMod 2) :=
  !![1, 1, 1, 1, 1, 1, 1, 1;
     0, 1, 1, 1, 1, 0, 0, 0;
     1, 0, 1, 1, 0, 1, 0, 0;
     1, 1, 0, 1, 0, 0, 1, 0]

end ExtendedHamming

/-- **The extended binary Hamming code** `[8, 4, 4]`, the code of length eight over `𝔽₂` spanned by
the rows of `generator`. -/
def extendedHammingCode : LinearCode (ZMod 2) (Fin 8) :=
  ExtendedHamming.generator.generatedBy

namespace ExtendedHamming

/-- The rows of `generator` are pairwise orthogonal, and each is orthogonal to itself. -/
lemma generator_mul_transpose_eq_zero : generator * generatorᵀ = 0 := by
  decide +kernel

/-- Encoding by `generator` is injective: its rows are linearly independent. -/
lemma vecMulLinear_generator_injective : Function.Injective generator.vecMulLinear := by
  decide +kernel

/-- **The extended Hamming code has dimension four.** -/
lemma finrank_extendedHammingCode : finrank (ZMod 2) extendedHammingCode = 4 :=
  (LinearMap.finrank_range_of_inj vecMulLinear_generator_injective).trans <| finrank_fin_fun _

/-- The extended Hamming code is doubly even: its weights are divisible by four. -/
lemma isDoublyEven_extendedHammingCode : BinaryCode.IsDoublyEven extendedHammingCode :=
  BinaryCode.isDoublyEven_generatedBy_iff.mpr ⟨by decide +kernel, generator_mul_transpose_eq_zero⟩

/-- The extended Hamming code is Euclidean self-dual. -/
lemma isSelfDual_extendedHammingCode : extendedHammingCode.IsSelfDual :=
  isDoublyEven_extendedHammingCode.isSelfOrthogonal.isSelfDual_of_card_le_two_mul_finrank <| by
    simp [finrank_extendedHammingCode]

/-- **The extended Hamming code is a Type II code**: doubly even and Euclidean self-dual. -/
lemma isTypeII_extendedHammingCode : BinaryCode.IsTypeII extendedHammingCode :=
  isDoublyEven_extendedHammingCode.isTypeII isSelfDual_extendedHammingCode

/-- The rows of `parityCheck` also span the extended Hamming code. -/
lemma generatedBy_parityCheck : parityCheck.generatedBy = extendedHammingCode := by
  refine le_antisymm ?_ ?_ <;>
    simp only [extendedHammingCode, generatedBy_le_iff, mem_generatedBy_iff] <;> decide +kernel

/-- **The extended Hamming code is the code checked by `parityCheck`**: its words are those of even
weight whose first seven coordinates lie in the `[7, 4]` Hamming code. -/
lemma checkedBy_parityCheck : parityCheck.checkedBy = extendedHammingCode :=
  (checkedBy_eq_euclideanDual_generatedBy _).trans <|
    generatedBy_parityCheck ▸ isSelfDual_extendedHammingCode.euclideanDual_eq

/-- **The extended Hamming code has minimum distance four**, so it corrects one error. -/
lemma hammingMinDist_extendedHammingCode :
    (extendedHammingCode : Set (Fin 8 → ZMod 2)).hammingMinDist = 4 := by
  have h0 : generator.row 0 ≠ 0 := by decide
  have hrow : generator.row 0 ∈ extendedHammingCode := generator.row_mem_generatedBy 0
  refine ((Set.hammingMinDist_le_hammingNorm extendedHammingCode.zero_mem hrow h0).trans_eq
    ?_).antisymm ?_
  · decide
  · rw [← Submodule.coe_toAddSubgroup, Set.le_hammingMinDist_iff_hammingNorm fun h ↦ h0 <|
      AddSubgroup.mem_bot.mp <| h ▸ hrow]
    exact fun x hx hx0 ↦ Nat.le_of_dvd (hammingNorm_pos_iff.mpr hx0)
      (isDoublyEven_extendedHammingCode x hx)

/-- **The Construction A lattice of the extended Hamming code**: the integer vectors of `ℚ⁸` whose
reduction modulo two lies in `extendedHammingCode`, with the dot product halved. -/
def constructionALattice : IntegralLattice (Fin 8 → ℚ) :=
  integralLattice 2 extendedHammingCode.toAddSubgroup
    (TwoPowCode.isTypeII_one_iff.mpr isTypeII_extendedHammingCode).le_euclideanDual

/-- **The Construction A lattice of the extended Hamming code is positive definite.** -/
lemma isPosDef_constructionALattice : constructionALattice.IsPosDef :=
  isPosDef_integralLattice 2 _ _

/-- **The Construction A lattice of the extended Hamming code is even.** -/
lemma isEven_constructionALattice : constructionALattice.IsEven :=
  isEven_integralLattice_two_of_isDoublyEven isDoublyEven_extendedHammingCode

/-- **The Construction A lattice of the extended Hamming code is unimodular.** -/
lemma isUnimodular_constructionALattice : constructionALattice.IsUnimodular :=
  isUnimodular_integralLattice_toAddSubgroup_of_isSelfDual 2 isSelfDual_extendedHammingCode

/-- **The Construction A lattice of the extended Hamming code has rank eight.** -/
lemma finrank_constructionALattice : finrank ℤ constructionALattice = 8 :=
  (finrank_carrier _).trans <| finrank_fin_fun _

/-- **The root lattice `E₈` corresponds to the extended Hamming code** (LMFDB `lattice.history`): it
is isometric to the Construction A lattice of the extended binary Hamming code. -/
lemma nonempty_isometry_typeE₈RootLattice_constructionALattice :
    Nonempty (Isometry typeE₈RootLattice constructionALattice) :=
  ConstructionA.nonempty_isometry_typeE₈RootLattice_integralLattice_of_isTypeII
    isTypeII_extendedHammingCode <| Fintype.card_fin 8

end ExtendedHamming

end LeanBridge
