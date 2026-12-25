import LeanBridge.LMFDB.EllipticCurves.CongruentNumberRank
import LeanBridge.LMFDB.EllipticCurves.CongruentNumberRankOne

/-!
# The congruent integers below `100`

The LMFDB lists the integers below `100` that are congruent numbers (LMFDB `ec.congruent_number`).
Each of them is congruent here because the congruent number curve `E_n : y² = x³ - n² x` has rank at
least `1`, which `LeanBridge.LMFDB.EllipticCurves.CongruentNumberRankOne` and
`LeanBridge.LMFDB.EllipticCurves.CongruentNumberRank` prove from the generators that the LMFDB
lists. That 43 of the other 49 integers below `100` are not congruent is proved by 2-descent in
`LeanBridge.LMFDB.EllipticCurves.CongruentNumberDescentBelowHundred`, and that `17`, `68`, `73`,
`82`, `89` and `97` are not is proved by a second descent in
`LeanBridge.LMFDB.EllipticCurves.CongruentNumberSecondDescentBelowHundred`, which proves that an
integer below `100` is congruent if and only if the LMFDB lists it.

## Main results

* `Rat.isCongruentNumber_natCast_of_mem` (LMFDB `ec.congruent_number`): the integers below `100`
  that the LMFDB lists are congruent numbers.
-/

namespace Rat

/-- **The congruent integers below `100`** (LMFDB `ec.congruent_number`): the fifty integers below
`100` that the LMFDB lists are congruent numbers. -/
lemma isCongruentNumber_natCast_of_mem {n : ℕ} (hn : n ∈ ({5, 6, 7, 13, 14, 15, 20, 21, 22, 23, 24,
    28, 29, 30, 31, 34, 37, 38, 39, 41, 45, 46, 47, 52, 53, 54, 55, 56, 60, 61, 62, 63, 65, 69, 70,
    71, 77, 78, 79, 80, 84, 85, 86, 87, 88, 92, 93, 94, 95, 96} : Finset ℕ)) :
    (n : ℚ).IsCongruentNumber := by
  fin_cases hn
  exacts [isCongruentNumber_5, isCongruentNumber_6, isCongruentNumber_7, isCongruentNumber_13,
    isCongruentNumber_14, isCongruentNumber_15, isCongruentNumber_20, isCongruentNumber_21,
    isCongruentNumber_22, isCongruentNumber_23, isCongruentNumber_24, isCongruentNumber_28,
    isCongruentNumber_29, isCongruentNumber_30, isCongruentNumber_31, isCongruentNumber_34,
    isCongruentNumber_37, isCongruentNumber_38, isCongruentNumber_39, isCongruentNumber_41,
    isCongruentNumber_45, isCongruentNumber_46, isCongruentNumber_47, isCongruentNumber_52,
    isCongruentNumber_53, isCongruentNumber_54, isCongruentNumber_55, isCongruentNumber_56,
    isCongruentNumber_60, isCongruentNumber_61, isCongruentNumber_62, isCongruentNumber_63,
    isCongruentNumber_65, isCongruentNumber_69, isCongruentNumber_70, isCongruentNumber_71,
    isCongruentNumber_77, isCongruentNumber_78, isCongruentNumber_79, isCongruentNumber_80,
    isCongruentNumber_84, isCongruentNumber_85, isCongruentNumber_86, isCongruentNumber_87,
    isCongruentNumber_88, isCongruentNumber_92, isCongruentNumber_93, isCongruentNumber_94,
    isCongruentNumber_95, isCongruentNumber_96]

end Rat
