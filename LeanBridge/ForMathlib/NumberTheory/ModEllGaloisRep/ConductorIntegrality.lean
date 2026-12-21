import LeanBridge.ForMathlib.NumberTheory.Artin.ConductorIntegrality
import LeanBridge.ForMathlib.NumberTheory.ModEllGaloisRep.ConductorPositivity
import LeanBridge.ForMathlib.RepresentationTheory.BrauerLift
import TauCeti.NumberTheory.NumberField.PrimeIdeal
import TauCeti.RingTheory.Ideal.Span.Basic

/-!
# Integrality of the conductor of a mod-`ℓ` Galois representation

Let `K/ℚ` be a finite Galois extension and `ρ` a representation of `Gal(K/ℚ)` on a
finite-dimensional vector space `V` over a field `k` of characteristic `ℓ`, such as `𝔽_ℓ` or its
algebraic closure. Its conductor (LMFDB `modlgal.conductor`, `Representation.modEllConductor`) is
`∏_{p ≠ ℓ} p ^ f(ρ, p)`, where for a prime `Q` of `𝓞 K` above `p` with ramification groups `G_i`, of
orders `g_i`,

`f(ρ, p) = ∑_{i ≥ 0} (g_i / g_0) (dim V - dim V^{G_i})`.

We prove that `f(ρ, p)` is a natural number for every prime number `p ≠ ℓ`, so that the conductor is
a positive integer, coprime to `ℓ` if `ℓ` is prime, as the knowl says.

The proof transfers Artin's theorem on complex representations
(`Representation.natCast_floor_artinConductorExponent`) to `ρ`. There are complex representations
`A` and `B` of `Gal(K/ℚ)` with `dim V^H + dim B^H = dim A^H` for every subgroup `H` of order prime
to `ℓ` (`Representation.exists_fdRep_finrank_invariants_add_eq`, from Green's theorem on the general
linear groups over finite fields). For `i ≥ 1` the group `G_i` is a `p`-group, so the `i`-th term of
`f(ρ, p)` is the difference of those of `f(A, p)` and `f(B, p)`. The terms `i = 0`, with coefficient
`g_0 / g_0 = 1`, are integers. Hence `f(ρ, p)` differs from `f(A, p) - f(B, p)` by an integer.

## Main results

* `Representation.finite_support_conductorExponent` (LMFDB `modlgal.conductor`): `f(ρ, p) = 0` for
  all but finitely many `p`.
* `Representation.conductorExponentAt_eq_artinConductorExponentAt_sub_add`: the comparison of
  `f(ρ, Q)` with the exponents of two complex representations.
* `Representation.natCast_floor_conductorExponent` (LMFDB `modlgal.conductor`): `f(ρ, p)` is a
  natural number for `p ≠ ℓ`.
* `Representation.modEllConductor_eq_natCast` (LMFDB `modlgal.conductor`): the conductor of `ρ` is
  the natural number `∏_{p ≠ ℓ} p ^ f(ρ, p)`.
* `Representation.finprod_pow_floor_conductorExponent_pos` and
  `Representation.coprime_finprod_pow_floor_conductorExponent` (LMFDB `modlgal.conductor`): this
  natural number is positive, and coprime to `ℓ` if `ℓ` is prime.

## References

* J.-P. Serre, *Local Fields*, Graduate Texts in Mathematics 67, Springer (1979), Chapters IV and
  VI.
* J.-P. Serre, *Sur les représentations modulaires de degré 2 de Gal(ℚ̄/ℚ)*, Duke Mathematical
  Journal 54 (1987), 179–230, §1.2.
-/

open Function IsDedekindDomain Module TauCeti NumberField

namespace Representation

variable {k K V : Type*} [Field k] [Field K] [NumberField K] [AddCommGroup V] [Module k V]
  (ρ : Representation k Gal(K/ℚ) V) (ℓ : ℕ)

variable [IsGalois ℚ K] in
/-- **The exponents of the conductor vanish at all but finitely many primes** (LMFDB
`modlgal.conductor`): `f(ρ, p) = 0` unless `p` ramifies in `K`, so the product `∏_p p ^ f(ρ, p)` is
finite. -/
lemma finite_support_conductorExponent : (support ρ.conductorExponent).Finite := by
  refine ((finite_ramifiedPrimes (K := K)).preimage Subtype.val_injective.injOn).subset fun p hp ↦
    ⟨p.prop, fun h ↦ hp ?_⟩
  have : (Ideal.span {((p : ℕ) : ℤ)}).IsPrime := isPrime_span_natCast p
  rcases Ideal.nonempty_primesOver (S := 𝓞 K) (Ideal.span {((p : ℕ) : ℤ)}) with ⟨Q, hQ, hQp⟩
  have : Algebra.IsUnramifiedAt ℤ Q := h Q hQ hQp
  have : Algebra.IsUnramifiedAt (𝓞 ℚ) Q := .of_restrictScalars ℤ Q
  exact ρ.conductorExponent_eq_zero Q p

variable [IsGalois ℚ K] in
/-- **Comparison of the exponent of the conductor with those of complex representations**: let `σ`
and `τ` be complex representations of `Gal(K/ℚ)` with `dim ρ^H + dim τ^H = dim σ^H` for every
subgroup `H` whose order is nonzero in `k`. At a prime `Q` of `𝓞 K` above a prime number `p` nonzero
in `k`, `f(ρ, Q) = f(σ, Q) - f(τ, Q) + (dim σ^{G_0} - dim ρ^{G_0} - dim τ^{G_0})`: the ramification
groups `G_i`, `i ≥ 1`, are `p`-groups, so only the terms `i = 0`, of coefficient `1`, differ. -/
lemma conductorExponentAt_eq_artinConductorExponentAt_sub_add {W U : Type*} [AddCommGroup W]
    [Module ℂ W] [AddCommGroup U] [Module ℂ U] {σ : Representation ℂ Gal(K/ℚ) W}
    {τ : Representation ℂ Gal(K/ℚ) U} (h : ∀ H : Subgroup Gal(K/ℚ), (Nat.card H : k) ≠ 0 →
      ρ.finrankInvariantsField H + τ.finrankInvariants H = σ.finrankInvariants H) (Q : Ideal (𝓞 K))
    [Q.IsPrime] {p : ℕ} [Fact p.Prime] [Q.LiesOver (Ideal.span {(p : ℤ)})] (hp : (p : k) ≠ 0) :
    ρ.conductorExponentAt Q = σ.artinConductorExponentAt Q - τ.artinConductorExponentAt Q +
      (σ.finrankInvariants (Q.ramificationGroup Gal(K/ℚ) 0) -
        ρ.finrankInvariantsField (Q.ramificationGroup Gal(K/ℚ) 0) -
          τ.finrankInvariants (Q.ramificationGroup Gal(K/ℚ) 0)) := by
  have : FaithfulSMul Gal(K/ℚ) (𝓞 K) := IsGaloisGroup.faithful (A := 𝓞 ℚ)
  let R : ℕ → Subgroup Gal(K/ℚ) := Q.ramificationGroup Gal(K/ℚ)
  have hR : IsPGroup p (R 1) := HeightOneSpectrum.isPGroup_ramificationGroup_one
    ⟨Q, ‹_›, Ideal.ne_bot_of_liesOver_of_ne_bot (NeZero.ne (Ideal.span {(p : ℤ)})) Q⟩ p
    ((liesOver_span_natCast_iff ‹Q.IsPrime›.ne_top).mp ‹_›)
  have hinv {i : ℕ} (hi : i ≠ 0) : (ρ.finrankInvariantsField (R i) : ℚ) +
      τ.finrankInvariants (R i) = σ.finrankInvariants (R i) := by
    rcases IsPGroup.iff_card.mp (hR.to_le (Ideal.ramificationGroup_antitone _ Q
      (Nat.one_le_iff_ne_zero.mpr hi))) with ⟨n, hn⟩
    have hcard : (Nat.card (R i) : k) ≠ 0 := by
      rw [hn, Nat.cast_pow]
      exact pow_ne_zero n hp
    exact_mod_cast h (R i) hcard
  have hbot : (finrank k V : ℚ) + finrank ℂ U = finrank ℂ W := by
    rw [← ρ.finrankInvariantsField_bot, ← τ.finrankInvariants_bot, ← σ.finrankInvariants_bot]
    exact_mod_cast h ⊥ (by simp)
  rcases Ideal.exists_forall_ramificationGroup_eq_bot (G := Gal(K/ℚ)) ‹Q.IsPrime›.ne_top
    with ⟨N, hN⟩
  have hfin {n : ℕ} {d : Subgroup Gal(K/ℚ) → ℕ} (hd : d ⊥ = n) :
      HasFiniteSupport fun i : ℕ ↦ (Nat.card (R i) : ℚ) / Nat.card (R 0) * (n - d (R i)) :=
    (Set.finite_Iio N).subset fun i hi ↦ by
      by_contra hiN
      exact hi (by simp [R, hN i (not_lt.mp hiN), hd])
  rw [← sub_eq_iff_eq_add', conductorExponentAt, artinConductorExponentAt, artinConductorExponentAt,
    ← finsum_sub_distrib (hfin σ.finrankInvariants_bot) (hfin τ.finrankInvariants_bot),
    ← finsum_sub_distrib (hfin ρ.finrankInvariantsField_bot)
      ((hfin σ.finrankInvariants_bot).fun_sub (hfin τ.finrankInvariants_bot)),
    finsum_eq_single _ 0 fun i hi ↦ by
      linear_combination (Nat.card (R i) : ℚ) / Nat.card (R 0) * (hbot - hinv hi),
    div_self (Nat.cast_ne_zero.mpr Nat.card_pos.ne')]
  linear_combination hbot

variable {ℓ} [IsGalois ℚ K] [FiniteDimensional k V] in
/-- **The exponents of the conductor are natural numbers** (LMFDB `modlgal.conductor`): for a
representation `ρ` of `Gal(K/ℚ)` on a finite-dimensional vector space over a field of characteristic
`ℓ`, `f(ρ, p)` is a natural number at every prime number `p ≠ ℓ`. By the comparison with two complex
representations it is an integer, as Artin's theorem holds for these
(`Representation.natCast_floor_artinConductorExponent`), and it is not negative. For `ℓ = 0` this is
Artin's theorem over an arbitrary field of characteristic `0`. -/
lemma natCast_floor_conductorExponent [CharP k ℓ] {p : Nat.Primes} (hp : (p : ℕ) ≠ ℓ) :
    (⌊ρ.conductorExponent p⌋₊ : ℚ) = ρ.conductorExponent p := by
  have : Fact (p : ℕ).Prime := ⟨p.prop⟩
  have : (Ideal.span {((p : ℕ) : ℤ)}).IsPrime := isPrime_span_natCast p
  rcases Ideal.nonempty_primesOver (S := 𝓞 K) (Ideal.span {((p : ℕ) : ℤ)}) with ⟨Q, hQ, hQp⟩
  rcases ρ.exists_fdRep_finrank_invariants_add_eq with ⟨A, B, h⟩
  rw [natCast_floor_eq_intCast_floor (ρ.conductorExponent_nonneg p), ρ.conductorExponent_eq Q p,
    ρ.conductorExponentAt_eq_artinConductorExponentAt_sub_add h Q
      (CharP.cast_ne_zero_of_ne_of_prime k p.prop hp.symm), ← artinConductorExponent_eq A.ρ Q p,
    ← artinConductorExponent_eq B.ρ Q p, ← natCast_floor_artinConductorExponent A.ρ,
    ← natCast_floor_artinConductorExponent B.ρ]
  norm_cast

variable [IsGalois ℚ K] [FiniteDimensional k V] in
/-- **The conductor of a mod-`ℓ` representation is a natural number** (LMFDB `modlgal.conductor`):
the conductor `∏_{p ≠ ℓ} p ^ f(ρ, p)` of a representation of `Gal(K/ℚ)` on a finite-dimensional
vector space over a field of characteristic `ℓ` is the natural number `∏_{p ≠ ℓ} p ^ ⌊f(ρ, p)⌋`, the
exponents being natural numbers. -/
lemma modEllConductor_eq_natCast [CharP k ℓ] : ρ.modEllConductor ℓ = ((∏ᶠ p : Nat.Primes,
    if (p : ℕ) = ℓ then 1 else (p : ℕ) ^ ⌊ρ.conductorExponent p⌋₊ : ℕ) : ℝ) := by
  refine (finprod_congr fun p ↦ ?_).trans
    ((Nat.castRingHom ℝ).toMonoidHom.map_finprod_of_injective Nat.cast_injective _).symm
  split_ifs with hp
  · exact Nat.cast_one.symm
  · rw [← ρ.natCast_floor_conductorExponent hp]
    simp

/-- **The conductor of a mod-`ℓ` representation is positive** (LMFDB `modlgal.conductor`): the
natural number `∏_{p ≠ ℓ} p ^ ⌊f(ρ, p)⌋`, which is the conductor by
`Representation.modEllConductor_eq_natCast`, is a product of powers of prime numbers. -/
lemma finprod_pow_floor_conductorExponent_pos :
    0 < ∏ᶠ p : Nat.Primes, if (p : ℕ) = ℓ then 1 else (p : ℕ) ^ ⌊ρ.conductorExponent p⌋₊ :=
  finprod_induction (0 < ·) one_pos (fun _ _ ↦ Nat.mul_pos) fun p ↦ by
    split_ifs
    exacts [one_pos, pow_pos p.prop.pos _]

variable {ℓ} in
/-- **The conductor of a mod-`ℓ` representation is coprime to `ℓ`** (LMFDB `modlgal.conductor`): the
natural number `∏_{p ≠ ℓ} p ^ ⌊f(ρ, p)⌋`, which is the conductor by
`Representation.modEllConductor_eq_natCast`, is a product of powers of prime numbers `p ≠ ℓ`. -/
lemma coprime_finprod_pow_floor_conductorExponent (hℓ : ℓ.Prime) :
    (∏ᶠ p : Nat.Primes, if (p : ℕ) = ℓ then 1 else (p : ℕ) ^ ⌊ρ.conductorExponent p⌋₊).Coprime ℓ :=
  finprod_induction (Nat.Coprime · ℓ) ℓ.coprime_one_left (fun _ _ h ↦ h.mul_left) fun p ↦ by
    split_ifs with hp
    exacts [ℓ.coprime_one_left, ((Nat.coprime_primes p.prop hℓ).mpr hp).pow_left _]

end Representation
