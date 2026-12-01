import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.RingTheory.ZMod.UnitsCyclic

/-!
# Sixteen is an eighth power modulo every odd integer

Let `p` be an odd prime. The units of `ZMod (p ^ n)` form a cyclic group, in which the product of
two non-squares is a square, so one of `2`, `-1` and `-2 = 2 · (-1)` is a square modulo `p ^ n`.
Each case makes `16` an eighth power: `16 = s ^ 8` if `s ^ 2 = 2`, `16 = (1 + i) ^ 8` if
`i ^ 2 = -1`, as `(1 + i) ^ 2 = 2 i`, and `16 = t ^ 8` if `t ^ 2 = -2`. By the Chinese remainder
theorem, `16` is an eighth power modulo every odd integer.

This is the arithmetic of Wang's counterexample to Grunwald's theorem: no cyclic extension of `ℚ` of
degree `8` has `2` inert, since the Frobenius element at `2` of such an extension inside a
cyclotomic field `ℚ(ζ_m)`, `m` odd, is the restriction of `ζ ↦ ζ ^ 2`, whose fourth power
`ζ ↦ ζ ^ 16` is an eighth power in `Gal(ℚ(ζ_m)/ℚ)`.

## Main results

* `IsCyclic.isSquare_mul_of_not_isSquare`: in a cyclic group, the product of two non-squares is a
  square.
* `ZMod.exists_pow_eight_eq_sixteen`: `16` is an eighth power modulo every power of an odd prime.
* `Nat.exists_pow_eight_modEq_sixteen`: `16` is an eighth power modulo every odd integer.

## References

* S. Wang, *A counter-example to Grunwald's theorem*, Annals of Mathematics 49 (1948), 1008–1009.
* E. Artin and J. Tate, *Class Field Theory*, Chapter X.
-/

/-- **In a cyclic group, the product of two non-squares is a square**: writing both as powers of a
generator, their exponents are odd, so the exponent of the product is even. -/
lemma IsCyclic.isSquare_mul_of_not_isSquare {G : Type*} [Group G] [IsCyclic G] {a b : G}
    (ha : ¬IsSquare a) (hb : ¬IsSquare b) : IsSquare (a * b) := by
  rcases IsCyclic.exists_generator (α := G) with ⟨g, hg⟩
  rcases Subgroup.mem_zpowers_iff.mp (hg a) with ⟨i, rfl⟩
  rcases Subgroup.mem_zpowers_iff.mp (hg b) with ⟨j, rfl⟩
  rw [← zpow_add]
  exact ((Int.not_even_iff_odd.mp fun h ↦ ha (h.isSquare_zpow g)).add_odd
    (Int.not_even_iff_odd.mp fun h ↦ hb (h.isSquare_zpow g))).isSquare_zpow g

/-- **Sixteen is an eighth power modulo every power of an odd prime**: one of `2`, `-1` and `-2`
is a square modulo `p ^ n`, as the units of `ZMod (p ^ n)` form a cyclic group. -/
lemma ZMod.exists_pow_eight_eq_sixteen {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (n : ℕ) :
    ∃ y : ZMod (p ^ n), y ^ 8 = 16 := by
  have : IsCyclic (ZMod (p ^ n))ˣ := ZMod.isCyclic_units_of_prime_pow p hp hp2 n
  have h2 : IsUnit (2 : ZMod (p ^ n)) := by
    rw [← Nat.cast_ofNat, ZMod.isUnit_iff_coprime]
    exact ((Nat.coprime_primes Nat.prime_two hp).mpr hp2.symm).pow_right n
  by_cases hu : IsSquare h2.unit
  · rcases hu with ⟨s, hs⟩
    have h : (s : ZMod (p ^ n)) * s = 2 := by rw [← Units.val_mul, ← hs, IsUnit.unit_spec]
    exact ⟨s, by linear_combination (s * s * (s * s) + 4) * (s * s + 2) * h⟩
  by_cases hv : IsSquare (-1 : (ZMod (p ^ n))ˣ)
  · rcases hv with ⟨i, hi⟩
    have h : (i : ZMod (p ^ n)) * i = -1 := by
      rw [← Units.val_mul, ← hi, Units.val_neg, Units.val_one]
    refine ⟨1 + i, ?_⟩
    linear_combination (i ^ 6 + 8 * i ^ 5 + 27 * i ^ 4 + 48 * i ^ 3 + 43 * i ^ 2 + 8 * i - 15) * h
  rcases IsCyclic.isSquare_mul_of_not_isSquare hu hv with ⟨t, ht⟩
  have h : (t : ZMod (p ^ n)) * t = -2 := by
    rw [← Units.val_mul, ← ht, Units.val_mul, IsUnit.unit_spec, Units.val_neg, Units.val_one,
      mul_neg_one]
  exact ⟨t, by linear_combination (t * t * (t * t) + 4) * (t * t - 2) * h⟩

/-- **Sixteen is an eighth power modulo every odd integer**, by the Chinese remainder theorem and
`ZMod.exists_pow_eight_eq_sixteen`. -/
lemma Nat.exists_pow_eight_modEq_sixteen {m : ℕ} (hm : Odd m) : ∃ y, y ^ 8 ≡ 16 [MOD m] := by
  induction m using Nat.recOnPrimeCoprime with
  | zero => exact absurd hm Nat.not_odd_zero
  | prime_pow p n hp =>
    rcases eq_or_ne p 2 with rfl | hp2
    · rcases n with _ | n
      · exact ⟨0, Nat.modEq_one⟩
      · exact absurd hm (Nat.not_odd_iff_even.mpr ((Nat.even_pow' n.succ_ne_zero).mpr even_two))
    have : NeZero (p ^ n) := ⟨pow_ne_zero n hp.ne_zero⟩
    rcases ZMod.exists_pow_eight_eq_sixteen hp hp2 n with ⟨y, hy⟩
    refine ⟨y.val, (ZMod.natCast_eq_natCast_iff _ _ _).mp ?_⟩
    rw [Nat.cast_pow, ZMod.natCast_zmod_val, hy]
    rfl
  | coprime a b _ _ hab ha hb =>
    rcases Nat.odd_mul.mp hm with ⟨hma, hmb⟩
    rcases ha hma with ⟨ya, hya⟩
    rcases hb hmb with ⟨yb, hyb⟩
    rcases Nat.chineseRemainder hab ya yb with ⟨y, hy₁, hy₂⟩
    exact ⟨y, (Nat.modEq_and_modEq_iff_modEq_mul hab).mp
      ⟨(hy₁.pow 8).trans hya, (hy₂.pow 8).trans hyb⟩⟩
