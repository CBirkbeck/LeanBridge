import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-!
# Proper intermediate fields

For a field extension `L / K`, Mathlib's `IntermediateField K L` consists of all the fields `F` with
`K ⊆ F ⊆ L`, with `K` as its least element `⊥` and `L` as its greatest element `⊤`. The LMFDB only
calls `F` an intermediate field if `K ⊊ F ⊊ L`, for a number field `L` over `K = ℚ` (LMFDB
`nf.intermediate_fields`) and for a finite extension `L` of `K = ℚ_p` (LMFDB
`lf.intermediate_fields`). This is the predicate `IntermediateField.IsProper`, for every field
extension.

## Main definitions

* `IntermediateField.IsProper` (LMFDB `nf.intermediate_fields`, `lf.intermediate_fields`): an
  intermediate field `F` of `L / K` is proper if `K ⊊ F ⊊ L`.

## Main results

* `IntermediateField.isProper_iff_ne`: an intermediate field of `L / K` is proper exactly when it is
  neither `K` nor `L`.
* `IntermediateField.isProper_iff_finrank_ne_one`: an intermediate field `F` of `L / K` is proper
  exactly when neither `[F : K]` nor `[L : F]` is `1`.
-/

open Module (finrank)

namespace IntermediateField

variable {K L : Type*} [Field K] [Field L] [Algebra K L] (F : IntermediateField K L)

/-- An intermediate field `F` of a field extension `L / K` is **proper** if `K ⊊ F ⊊ L`. For a
number field `L` over `K = ℚ`, and for a finite extension `L` of `K = ℚ_p`, these are the
intermediate fields of the LMFDB (LMFDB `nf.intermediate_fields`, `lf.intermediate_fields`). -/
def IsProper : Prop :=
  ⊥ < F ∧ F < ⊤

/-- **An intermediate field of `L / K` is proper exactly when it is neither `K` nor `L`.** -/
lemma isProper_iff_ne : F.IsProper ↔ F ≠ ⊥ ∧ F ≠ ⊤ :=
  and_congr bot_lt_iff_ne_bot lt_top_iff_ne_top

/-- **An intermediate field `F` of `L / K` is proper exactly when neither `[F : K]` nor `[L : F]` is
`1`.** -/
lemma isProper_iff_finrank_ne_one : F.IsProper ↔ finrank K F ≠ 1 ∧ finrank F L ≠ 1 :=
  F.isProper_iff_ne.trans <| and_congr finrank_eq_one_iff.not.symm
    finrank_eq_one_iff_eq_top.not.symm

end IntermediateField
