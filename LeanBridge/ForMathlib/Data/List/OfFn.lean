import Mathlib.Order.Fin.Tuple

/-!
# The lexicographic order of tuples and of the lists of their entries

Tuples `v w : Fin n → α` with entries in a linear order compare lexicographically
(`toLex v < toLex w`) exactly as the lists `List.ofFn v` and `List.ofFn w` of their entries.

## Main results

* `List.ofFn_lt_ofFn_iff`: tuples compare lexicographically as the lists of their entries.
-/

namespace List

variable {α : Type*} [LinearOrder α]

/-- **Tuples compare lexicographically as the lists of their entries.** -/
lemma ofFn_lt_ofFn_iff : ∀ {n : ℕ} {v w : Fin n → α}, ofFn v < ofFn w ↔ toLex v < toLex w
  | 0, v, w => by
    rw [Subsingleton.elim v w]
    exact iff_of_false (List.lt_irrefl _) (lt_irrefl _)
  | n + 1, v, w => by
    rw [← Fin.cons_self_tail v, ← Fin.cons_self_tail w, ofFn_succ, ofFn_succ, Fin.cons_zero,
      Fin.cons_zero, cons_lt_cons_iff, ofFn_lt_ofFn_iff]
    exact (Fin.pi_lex_lt_cons_cons fun {_} ↦ (· < ·)).symm

end List
