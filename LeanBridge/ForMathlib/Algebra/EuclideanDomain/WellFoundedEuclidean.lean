import LeanBridge.ForMathlib.Algebra.EuclideanDomain.NatEuclidean
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Rings that are Euclidean for a well-founded relation

A Euclidean function on a ring need not take its values in `ℕ`: it is enough that the remainders of
divisions descend for some well-founded relation, as in the transfinite Euclidean domains introduced
by Motzkin and in Mathlib's `EuclideanDomain`. Here `IsWellFoundedEuclidean R` says that there is a
well-founded relation `r` on the commutative ring `R` such that every `a` can be divided by every
`b ≠ 0` with a remainder `c` that is `0` or satisfies `r c b`. A ring with a Euclidean function `φ`
to `ℕ`, as in the LMFDB (`IsNatEuclidean`, LMFDB `ring.euclidean_domain`), or to any well-ordered
set has this property, for the relation `φ c < φ b`, and so has every Mathlib `EuclideanDomain`.

Such a ring has a *universal side divisor* (Motzkin) if it is nontrivial and not a field: a nonzero
non-unit `u` such that every residue class modulo `u` contains `0` or a unit. Take `u` minimal for
`r` among the nonzero non-units: the remainder of a division by `u` is `0` or below `u` for `r`, so
it is `0` or a unit. So `R ⧸ (u)` has at most `|Rˣ| + 1` elements, if `R` has finitely many units.
This is the first step of Motzkin's proof that only five imaginary quadratic fields have a Euclidean
ring of integers (`NumberField.isWellFoundedEuclidean_ringOfIntegers_iff`).

## Main definitions

* `IsWellFoundedEuclidean` (LMFDB `dq.ecnf.source`, `dq.ecnf.extent`): the ring is Euclidean for a
  well-founded relation.
* `IsUniversalSideDivisor`: a nonzero non-unit `u` such that every element is congruent modulo `u`
  to `0` or to a unit.

## Main results

* `IsWellFoundedEuclidean.of_forall_exists_lt`: a ring with a Euclidean function to a well-ordered
  set is Euclidean for a well-founded relation.
* `IsNatEuclidean.isWellFoundedEuclidean`: so is every ring that is Euclidean in the sense of the
  LMFDB.
* `EuclideanDomain.isWellFoundedEuclidean`: so is every Mathlib `EuclideanDomain`.
* `IsWellFoundedEuclidean.exists_isUniversalSideDivisor`: a nontrivial ring that is Euclidean for a
  well-founded relation and is not a field has a universal side divisor.
* `IsUniversalSideDivisor.natCard_quotient_le`: the quotient by a universal side divisor `u` has at
  most `|Rˣ| + 1` elements.

## References

* Th. Motzkin, *The Euclidean algorithm*, Bull. Amer. Math. Soc. **55** (1949), 1142–1146.
-/

variable {R : Type*} [CommRing R] {u : R}

variable (R) in
/-- A commutative ring `R` is **Euclidean for a well-founded relation** (LMFDB `dq.ecnf.source`,
`dq.ecnf.extent`) if there is a well-founded relation `r` on `R` such that for all `a` and all
`b ≠ 0` there are `q` and `c` with `a = b q + c` and `c = 0` or `r c b`. The relation may be the one
of a Mathlib `EuclideanDomain`, or `φ c < φ b` for a Euclidean function `φ` to a well-ordered set,
for instance to `ℕ` as in the LMFDB's `ring.euclidean_domain` (`IsNatEuclidean`). -/
def IsWellFoundedEuclidean : Prop :=
  ∃ r : R → R → Prop, WellFounded r ∧ ∀ a b : R, b ≠ 0 → ∃ q c : R, a = b * q + c ∧ (c = 0 ∨ r c b)

variable (u) in
/-- A **universal side divisor** of `R` (Motzkin): a nonzero non-unit `u` such that every element of
`R` is congruent modulo `u` to `0` or to a unit. -/
structure IsUniversalSideDivisor : Prop where
  /-- A universal side divisor is not `0`. -/
  ne_zero : u ≠ 0
  /-- A universal side divisor is not a unit. -/
  not_isUnit : ¬IsUnit u
  /-- Every element is congruent to `0` or to a unit modulo a universal side divisor. -/
  exists_dvd_sub (a : R) : ∃ c : R, (c = 0 ∨ IsUnit c) ∧ u ∣ a - c

/-- **A ring with a Euclidean function to a well-ordered set is Euclidean for a well-founded
relation**: for a Euclidean function `φ` on `R` with values in a type whose `<` is well-founded,
such as `ℕ` or the ordinals, the relation `φ c < φ b` is well-founded. -/
lemma IsWellFoundedEuclidean.of_forall_exists_lt {α : Type*} [LT α] [WellFoundedLT α] {φ : R → α}
    (hφ : ∀ a b : R, b ≠ 0 → ∃ q c : R, a = b * q + c ∧ (c = 0 ∨ φ c < φ b)) :
    IsWellFoundedEuclidean R :=
  ⟨InvImage (· < ·) φ, InvImage.wf φ wellFounded_lt, hφ⟩

/-- **A ring that is Euclidean in the sense of the LMFDB is Euclidean for a well-founded relation**:
for a Euclidean function `ν : R → ℕ`, as in the LMFDB's `ring.euclidean_domain`, the relation
`ν c < ν b` is well-founded. -/
lemma IsNatEuclidean.isWellFoundedEuclidean (h : IsNatEuclidean R) : IsWellFoundedEuclidean R :=
  h.elim fun _ ↦ .of_forall_exists_lt

/-- **A Mathlib Euclidean domain is Euclidean for a well-founded relation**: its relation
`EuclideanDomain.r`, with the quotient `a / b` and the remainder `a % b`. -/
lemma EuclideanDomain.isWellFoundedEuclidean {R : Type*} [EuclideanDomain R] :
    IsWellFoundedEuclidean R :=
  ⟨EuclideanDomain.r, r_wellFounded, fun a b hb ↦ ⟨a / b, a % b, (div_add_mod a b).symm,
    .inr (mod_lt a hb)⟩⟩

variable [Nontrivial R] in
/-- **Motzkin's universal side divisor**: a nontrivial ring that is Euclidean for a well-founded
relation `r` and is not a field has a universal side divisor. Any `u` minimal for `r` among the
nonzero non-units will do, as the remainder of a division by `u` is `0` or below `u` for `r`. -/
lemma IsWellFoundedEuclidean.exists_isUniversalSideDivisor (h : IsWellFoundedEuclidean R)
    (hR : ¬IsField R) : ∃ u : R, IsUniversalSideDivisor u := by
  rcases h with ⟨r, hr, h⟩
  have hS : ∃ x : R, x ≠ 0 ∧ ¬IsUnit x := by
    by_contra! hS
    exact hR ⟨exists_pair_ne R, mul_comm, fun hx ↦ (hS _ hx).exists_right_inv⟩
  rcases hr.has_min {x | x ≠ 0 ∧ ¬IsUnit x} hS with ⟨u, ⟨hu₀, hu⟩, hmin⟩
  refine ⟨u, hu₀, hu, fun a ↦ ?_⟩
  rcases h a u hu₀ with ⟨q, c, rfl, hc⟩
  refine ⟨c, (eq_or_ne c 0).imp_right fun hc₀ ↦ ?_, q, add_sub_cancel_right _ _⟩
  exact of_not_not fun hcu ↦ hmin c ⟨hc₀, hcu⟩ (hc.resolve_left hc₀)

variable [Finite Rˣ] in
/-- **The quotient by a universal side divisor `u` has at most `|Rˣ| + 1` elements**, if `R` has
finitely many units: every residue class modulo `u` contains `0` or a unit. -/
lemma IsUniversalSideDivisor.natCard_quotient_le (hu : IsUniversalSideDivisor u) :
    Nat.card (R ⧸ Ideal.span {u}) ≤ Nat.card Rˣ + 1 := by
  rw [← Finite.card_option]
  refine Nat.card_le_card_of_surjective (fun c ↦ c.elim 0 fun v ↦ Ideal.Quotient.mk _ v) fun x ↦ ?_
  rcases Ideal.Quotient.mk_surjective x with ⟨a, rfl⟩
  rcases hu.exists_dvd_sub a with ⟨c, rfl | hc, hac⟩
  · exact ⟨none, (Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr hac)).symm⟩
  · exact ⟨some hc.unit, (Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr hac)).symm⟩
