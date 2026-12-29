import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Data.Nat.Find
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.ReduceModChar

/-!
# Pseudo-random elements of a group

To label the divisions and the conjugacy classes of a finite group, the LMFDB picks pseudo-random
elements of the group (LMFDB `group.pseudo_random_elements`). This file defines the sequence of
these elements, for any nonempty tuple `(g₁, …, g_k)` of elements of any group, as the LMFDB's code
computes it (`Code/random.m` and `Code/orderCC.m` of `roed314/FiniteGroups`, commit `39b5995`).

* The pseudo-random integers are `a_j = a₀ b ^ j mod p`, where `a₀ = 123`,
  `b = 25096281518912105342191851917838718629` and `p = 340282366920938463463374607431768211297` is
  the largest prime less than `2 ^ 128` (`Nat.isGreatest_prime_lt_two_pow_128`).
* The process starts with the `(k + 5)`-tuple `v` with `vᵢ = gᵢ`, taking subscripts modulo `k`.
* Each round picks two distinct subscripts `i` and `j` and replaces `vᵢ` by `vᵢ vⱼ`. The knowl does
  not say how the integers give the subscripts. In the code an integer `a` gives the subscript
  `1 + (a mod (k + 5))`; the next integer of the sequence, starting from `a₁`, gives `i`, and the
  integers after it are tried in order until one of them gives a subscript `j ≠ i`.
* The first `20` rounds are the initialisation. Each later round returns the new `vᵢ`, and these are
  the elements of the sequence.

The search for `j` ends, for tuples of every length `n ≥ 2`: the sequence of integers is periodic,
and it is not constant modulo `n`, as `a₁ - a₀` and `a₂ - a₀` are coprime. The multiplier `b` is a
square modulo `p`, so it is not a primitive root, and the period is `(p - 1) / 2` at most. In Lean,
subscripts and rounds are numbered from `0`.

## Main definitions

* `PseudoRandom.integer`: the pseudo-random integers `a_j`.
* `PseudoRandom.drawCount`: the number of integers that the first rounds use.
* `PseudoRandom.fstIndex` and `PseudoRandom.sndIndex`: the subscripts `i` and `j` of a round.
* `PseudoRandom.tuple`: the tuple `v` after some number of rounds.
* `PseudoRandom.element` (LMFDB `group.pseudo_random_elements`): the sequence of group elements.

## Main results

* `PseudoRandom.integer_eq`: the formula `a_j = a₀ b ^ j mod p`.
* `PseudoRandom.periodic_integer`: the sequence `a_j` has the period `(p - 1) / 2`.
* `PseudoRandom.exists_integer_mod_ne`: the search for the second subscript ends.
* `PseudoRandom.sndIndex_ne_fstIndex`: the two subscripts of a round are distinct.
* `PseudoRandom.closure_range_tuple`: after any number of rounds, the entries of `v` generate the
  same subgroup as `g₁, …, g_k`.
* `PseudoRandom.element_eq_mul`: the element number `m` is the product `vᵢ vⱼ` that round `m + 20`
  forms.
* `PseudoRandom.element_mem_closure`: the elements of the sequence lie in the subgroup that
  `g₁, …, g_k` generate.

## References

* LMFDB knowl `group.pseudo_random_elements`.
* https://github.com/roed314/FiniteGroups, commit `39b5995`: `ResetRandomSeed` and `ourrand` in
  `Code/random.m` (lines 29–39), `initRandomizer` and `randomG` in `Code/orderCC.m` (lines 31–51).
-/

open Function Nat Subgroup

namespace PseudoRandom

variable (n r : ℕ) [n.AtLeastTwo] {G : Type*} [Group G] {k : ℕ} [NeZero k] (g : Fin k → G)

/-- The **pseudo-random integers** `a_j` (LMFDB `group.pseudo_random_elements`): `a₀ = 123`, and
each later term is the one before it times `b = 25096281518912105342191851917838718629`, modulo
`p = 340282366920938463463374607431768211297`. -/
def integer : ℕ → ℕ
  | 0 => 123
  | j + 1 => integer j * 25096281518912105342191851917838718629 %
      340282366920938463463374607431768211297

/-- **The formula `a_j = a₀ b ^ j mod p`** for the pseudo-random integers (LMFDB
`group.pseudo_random_elements`). -/
lemma integer_eq (j : ℕ) : integer j =
    123 * 25096281518912105342191851917838718629 ^ j % 340282366920938463463374607431768211297 := by
  induction j with grind [integer]

/-- **The sequence of pseudo-random integers has the period `(p - 1) / 2`**, as
`b ^ ((p - 1) / 2) = 1` modulo `p`. In particular `b` is not a primitive root modulo `p`. -/
lemma periodic_integer : Periodic integer 170141183460469231731687303715884105648 := by
  intro j
  rw [integer_eq, integer_eq, ← ZMod.natCast_eq_natCast_iff']
  push_cast
  rw [pow_add]
  reduce_mod_char

/-- **The search for the second subscript ends**: for every `n ≥ 2` and every `i`, infinitely many
of the pseudo-random integers have a residue modulo `n` other than `i`. Otherwise all of them would
have the residue `i`, as they are periodic, and `n` would divide `a₁ - a₀` and `a₂ - a₀`, which are
coprime. -/
lemma exists_integer_mod_ne (c i : ℕ) : ∃ j > c, integer j % n ≠ i := by
  by_contra! h
  have hi (j : ℕ) : integer j % n = i := periodic_integer.nat_mul (c + 1) j ▸ h _ (by grind)
  exact (AtLeastTwo.ne_one : n ≠ 1) <| Nat.dvd_one.mp <| Nat.dvd_gcd
    ((Nat.modEq_iff_dvd' (by decide)).mp ((hi 0).trans (hi 1).symm))
    ((Nat.modEq_iff_dvd' (by decide)).mp ((hi 0).trans (hi 2).symm))

/-- The number of pseudo-random integers that the first `r` rounds use, for tuples of length `n`. A
round that starts after `c` integers uses `a_{c + 1}` for its first subscript, and then the integers
up to the first one that gives another subscript, that is, has another residue modulo `n`. -/
def drawCount : ℕ → ℕ
  | 0 => 0
  | r + 1 => Nat.find <| exists_integer_mod_ne n (drawCount r + 1) (integer (drawCount r + 1) % n)

/-- The first subscript `i` of round `r`, for tuples of length `n`: the residue modulo `n` of the
first integer that the round uses. -/
def fstIndex : Fin n :=
  Fin.ofNat n (integer (drawCount n r + 1))

/-- The second subscript `j` of round `r`, for tuples of length `n`: the residue modulo `n` of the
last integer that the round uses, the first one that differs from `i`. -/
def sndIndex : Fin n :=
  Fin.ofNat n (integer (drawCount n (r + 1)))

/-- **The two subscripts of a round are distinct** (LMFDB `group.pseudo_random_elements`). -/
lemma sndIndex_ne_fstIndex : sndIndex n r ≠ fstIndex n r :=
  fun h ↦ (Nat.find_spec (exists_integer_mod_ne n _ _)).2 (congrArg Fin.val h)

/-- The **tuple `v` after `r` rounds** (LMFDB `group.pseudo_random_elements`). It starts as the
`(k + 5)`-tuple with `vᵢ = gᵢ`, taking subscripts modulo `k`, and round `r` replaces `vᵢ` by
`vᵢ vⱼ`, where `i` and `j` are the subscripts of the round. -/
def tuple : ℕ → Fin (k + 5) → G
  | 0 => fun i ↦ g (Fin.ofNat k i)
  | r + 1 => update (tuple r) (fstIndex (k + 5) r)
      (tuple r (fstIndex (k + 5) r) * tuple r (sndIndex (k + 5) r))

lemma tuple_succ_fstIndex : tuple g (r + 1) (fstIndex (k + 5) r) =
    tuple g r (fstIndex (k + 5) r) * tuple g r (sndIndex (k + 5) r) :=
  update_self ..

variable {r} in
lemma tuple_succ_of_ne {i : Fin (k + 5)} (hi : i ≠ fstIndex (k + 5) r) :
    tuple g (r + 1) i = tuple g r i :=
  update_of_ne hi ..

/-- **After any number of rounds, the entries of `v` generate the same subgroup as the elements
`g`**, because the two subscripts of each round are distinct. -/
lemma closure_range_tuple : closure (Set.range (tuple g r)) = closure (Set.range g) := by
  induction r with
  | zero =>
    have h : Surjective fun i : Fin (k + 5) ↦ Fin.ofNat k i :=
      fun i ↦ ⟨i.castAdd 5, Fin.ext (Nat.mod_eq_of_lt i.isLt)⟩
    exact congrArg closure (h.range_comp g)
  | succ r ih =>
    rw [← ih]
    refine le_antisymm ((closure_le _).mpr ?_) ((closure_le _).mpr ?_)
    · rintro _ ⟨i, rfl⟩
      by_cases hi : i = fstIndex (k + 5) r
      · rw [hi, tuple_succ_fstIndex]
        exact mul_mem (subset_closure ⟨_, rfl⟩) (subset_closure ⟨_, rfl⟩)
      · exact tuple_succ_of_ne g hi ▸ subset_closure ⟨i, rfl⟩
    · rintro _ ⟨i, rfl⟩
      by_cases hi : i = fstIndex (k + 5) r
      · rw [hi, eq_mul_inv_of_mul_eq (tuple_succ_fstIndex r g).symm,
          ← tuple_succ_of_ne g (sndIndex_ne_fstIndex _ r)]
        exact mul_mem (subset_closure ⟨_, rfl⟩) (inv_mem (subset_closure ⟨_, rfl⟩))
      · exact tuple_succ_of_ne g hi ▸ subset_closure ⟨i, rfl⟩

/-- The **sequence of pseudo-random group elements** (LMFDB `group.pseudo_random_elements`) of a
nonempty tuple `g` of elements of a group. The first `20` rounds are the initialisation, and the
element number `m` is the new `vᵢ` of round `m + 20`, where `i` is the first subscript of that round
and rounds are numbered from `0`. -/
def element (m : ℕ) : G :=
  tuple g (m + 21) (fstIndex (k + 5) (m + 20))

/-- **The element number `m` is the product `vᵢ vⱼ` that round `m + 20` forms** (LMFDB
`group.pseudo_random_elements`), where `i` and `j` are the subscripts of that round and `v` is the
tuple before it. -/
lemma element_eq_mul (m : ℕ) : element g m =
    tuple g (m + 20) (fstIndex (k + 5) (m + 20)) * tuple g (m + 20) (sndIndex (k + 5) (m + 20)) :=
  tuple_succ_fstIndex ..

/-- **The elements of the sequence lie in the subgroup that the elements `g` generate.** -/
lemma element_mem_closure (m : ℕ) : element g m ∈ closure (Set.range g) :=
  closure_range_tuple (m + 21) g ▸ subset_closure ⟨_, rfl⟩

end PseudoRandom
