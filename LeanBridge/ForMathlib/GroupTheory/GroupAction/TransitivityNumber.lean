import Mathlib.GroupTheory.GroupAction.MultipleTransitivity

/-!
# The transitivity number of a group action

An action of a group `G` on a set `α` of order `n` is `k`-transitive, for `k ≤ n`, if `G` acts
transitively on the `k`-tuples of distinct elements of `α`, Mathlib's
`MulAction.IsMultiplyPretransitive G α k`. The largest such `k` is the transitivity number of the
action (LMFDB `gg.transitivity`). The bound `k ≤ n` is needed, since for `k > n` there are no
`k`-tuples of distinct elements and Mathlib's predicate holds trivially. A `k`-transitive action is
`m`-transitive for every `m ≤ k`, so for `k ≤ n` the action is `k`-transitive exactly when `k` is at
most its transitivity number.

## Main definitions

* `MulAction.transitivityNumber` (LMFDB `gg.transitivity`): the transitivity number.

## Main results

* `MulAction.isGreatest_transitivityNumber` (LMFDB `gg.transitivity`): it is the largest `k ≤ n` for
  which the action is `k`-transitive.
* `MulAction.transitivityNumber_perm`: the symmetric group on `n` elements has transitivity number
  `n`.
* `MulAction.isMultiplyPretransitive_iff_le_transitivityNumber`: for `k ≤ n` the action is
  `k`-transitive exactly when `k` is at most the transitivity number.
-/

open Equiv

namespace MulAction

variable (G α : Type*) [Group G] [MulAction G α]

/-- The **transitivity number** (LMFDB `gg.transitivity`) of an action of a group `G` on a finite
set `α` of order `n`: the largest `k ≤ n` for which the action is `k`-transitive, that is, for which
`G` acts transitively on the `k`-tuples of distinct elements of `α`. If `α` is infinite it is `0`,
as `Nat.card α` is. -/
noncomputable def transitivityNumber : ℕ :=
  sSup {k | k ≤ Nat.card α ∧ IsMultiplyPretransitive G α k}

/-- **The transitivity number of an action on `n` elements is the largest `k ≤ n` for which the
action is `k`-transitive** (LMFDB `gg.transitivity`). -/
lemma isGreatest_transitivityNumber :
    IsGreatest {k | k ≤ Nat.card α ∧ IsMultiplyPretransitive G α k} (transitivityNumber G α) :=
  ⟨Nat.sSup_mem ⟨0, Nat.zero_le _, is_zero_pretransitive'⟩ ⟨_, fun _ hk ↦ hk.1⟩, fun _ hk ↦
    le_csSup ⟨_, fun _ hk ↦ hk.1⟩ hk⟩

/-- **The symmetric group on `n` elements has transitivity number `n`.** -/
lemma transitivityNumber_perm : transitivityNumber (Perm α) α = Nat.card α :=
  (isGreatest_transitivityNumber _ α).unique
    ⟨⟨le_rfl, Perm.isMultiplyPretransitive α _⟩, fun _ hk ↦ hk.1⟩

variable {G α} in
/-- **An action on `n` elements is `k`-transitive, for `k ≤ n`, exactly when `k` is at most its
transitivity number.** -/
lemma isMultiplyPretransitive_iff_le_transitivityNumber [Finite α] {k : ℕ} (hk : k ≤ Nat.card α) :
    IsMultiplyPretransitive G α k ↔ k ≤ transitivityNumber G α := by
  rcases isGreatest_transitivityNumber G α with ⟨⟨h₁, _⟩, h₂⟩
  exact ⟨fun h ↦ h₂ ⟨hk, h⟩, fun h ↦ isMultiplyPretransitive_of_le h h₁⟩

end MulAction
