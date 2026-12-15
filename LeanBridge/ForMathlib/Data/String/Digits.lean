import Mathlib.Data.Int.Notation
import Mathlib.Data.Nat.Notation

/-!
# The characters of a number in decimal

The decimal representation `toString n` of a natural number `n` consists of digits, and that of an
integer of digits and possibly the sign `-`. So a separator such as `.` or `_` between the entries
of a label does not occur inside an entry that is a number.
-/

variable {c : Char}

lemma Nat.isDigit_of_mem_toList_toString {n : ℕ} (h : c ∈ (toString n).toList) : c.isDigit := by
  rw [toString_eq_repr, toList_repr] at h
  exact isDigit_of_mem_toDigits (by decide) (by decide) h

lemma Int.eq_or_isDigit_of_mem_toList_toString {m : ℤ} (h : c ∈ (toString m).toList) :
    c = '-' ∨ c.isDigit := by
  cases m with
  | ofNat n =>
    exact .inr <| Nat.isDigit_of_mem_toList_toString h
  | negSucc n =>
    rw [toString_eq_repr, Int.repr, String.toList_append, List.mem_append] at h
    exact h.imp (by simpa using ·) Nat.isDigit_of_mem_toList_toString
