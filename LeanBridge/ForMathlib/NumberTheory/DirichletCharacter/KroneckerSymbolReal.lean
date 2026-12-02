import TauCeti.NumberTheory.DirichletCharacter.Quadratic
import TauCeti.NumberTheory.DirichletCharacter.Quadratic.PrimitiveDiscriminant
import TauCeti.NumberTheory.LegendreSymbol.KroneckerSymbol
import TauCeti.NumberTheory.MulChar.Real
import TauCeti.NumberTheory.Multiquadratic.FundamentalDiscriminant.Realization

/-!
# Real Dirichlet characters are Kronecker symbols

The LMFDB defines the Kronecker symbol `(a / n)` of two integers by its values at `n = -1`, `2`
and `0`, by the Legendre symbol at the odd primes, and by the product
`(a / n) = (a / sgn(n)) (a / p₁) ^ e₁ ⋯ (a / p_r) ^ e_r` over the factorization
`n = sgn(n) p₁ ^ e₁ ⋯ p_r ^ e_r` of a nonzero `n`. Tau Ceti's `TauCeti.kroneckerSym` is defined
through the Jacobi symbol of the odd part of `n`. It has the LMFDB's values at `-1`, `2` and `0`
and the Legendre symbol at the odd primes, and `LeanBridge.kroneckerSym_eq_sign_mul_prod` shows
that it is the product over the factorization, so it is the LMFDB's symbol. It is multiplicative in
`n` over nonzero factors, but not on all of `ℤ`: `(-1 / 0 · 3) = 1` while
`(-1 / 0) (-1 / 3) = -1`, which a lemma below records.

A Dirichlet character `χ` modulo `N ≥ 1` can be written as a Kronecker symbol, that is
`χ n = (a / n)` for some integer `a` and every integer `n`, exactly when it is real
(`DirichletCharacter.exists_kroneckerSym_iff_range_subset`). A Kronecker symbol takes only the
values `0`, `1` and `-1`. Conversely a real character is quadratic
(`DirichletCharacter.isQuadratic_iff_range_subset`), so by Tau Ceti it agrees at the
integers prime to `N` with the Kronecker character of its primitive discriminant `D`, the
conductor of `χ` with the sign of `χ (-1)`. Multiplying `D` by `N²` changes no value at the
integers prime to `N` and makes the symbol vanish at all the others, so `χ n = (D N² / n)` for
every integer `n` (`DirichletCharacter.apply_eq_kroneckerSym_signedConductor_mul_sq`). This holds
for a quadratic character with values in any commutative ring
(`DirichletCharacter.isQuadratic_iff_exists_kroneckerSym`). For a primitive `χ`, `a = D` already
works (Tau Ceti's `DirichletCharacter.IsPrimitive.exists_isFundamentalDiscr_apply_eq`): it is the
symbol the LMFDB shows on the page of a primitive character of order `2`, and on the page of an
imprimitive one beside the primitive character that induces it.

## Main results

* `LeanBridge.kroneckerSym_eq_sign_mul_prod` (LMFDB `character.dirichlet.kronecker_symbol`): the
  Kronecker symbol at a nonzero `n` is the product over the factorization of `n`.
* `DirichletCharacter.isQuadratic_iff_range_subset`: a complex Dirichlet character is quadratic
  exactly when it is real.
* `DirichletCharacter.apply_eq_kroneckerSym_signedConductor_mul_sq`: a quadratic Dirichlet
  character modulo `N ≠ 0` with signed conductor `D` is the Kronecker symbol `(D N² / ·)` on all
  of `ℤ`.
* `DirichletCharacter.isQuadratic_iff_exists_kroneckerSym`: a Dirichlet character modulo `N ≠ 0` is
  quadratic exactly when it is a Kronecker symbol `(a / ·)` on all of `ℤ`.
* `DirichletCharacter.exists_kroneckerSym_iff_range_subset` (LMFDB
  `character.dirichlet.kronecker_symbol`): a complex Dirichlet character modulo `N ≥ 1` is a
  Kronecker symbol exactly when it is real.

## References

* H. Cohen, *A Course in Computational Algebraic Number Theory*, §1.4.2.
* H. L. Montgomery and R. C. Vaughan, *Multiplicative Number Theory I. Classical Theory*, §9.3.
-/

open TauCeti Multiquadratic

namespace LeanBridge

variable (a : ℤ)

/-! ### The Kronecker symbol over a factorization -/

lemma kroneckerSym_prod {ι : Type*} (s : Finset ι) {f : ι → ℤ} (hf : ∀ i ∈ s, f i ≠ 0) :
    kroneckerSym a (∏ i ∈ s, f i) = ∏ i ∈ s, kroneckerSym a (f i) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s _ ih =>
    rw [Finset.forall_mem_cons] at hf
    rw [Finset.prod_cons, Finset.prod_cons, kroneckerSym_mul_right a hf.1
      (Finset.prod_ne_zero_iff.mpr hf.2), ih hf.2]

/-- **The Kronecker symbol over a factorization** (LMFDB `character.dirichlet.kronecker_symbol`):
at a nonzero integer `b = sgn(b) p₁ ^ e₁ ⋯ p_r ^ e_r`, the Kronecker symbol `(a / b)` is the
product of `(a / sgn(b))` and the powers `(a / p_i) ^ e_i`. -/
lemma kroneckerSym_eq_sign_mul_prod {b : ℤ} (hb : b ≠ 0) : kroneckerSym a b =
    kroneckerSym a b.sign * b.natAbs.factorization.prod fun p e ↦ kroneckerSym a p ^ e := by
  have hp (p : ℕ) (h : p ∈ b.natAbs.primeFactors) : ((p ^ b.natAbs.factorization p : ℕ) : ℤ) ≠ 0 :=
    Int.natCast_ne_zero.mpr (pow_ne_zero _ (Nat.prime_of_mem_primeFactors h).ne_zero)
  conv_lhs => rw [← Int.sign_mul_natAbs b, Nat.prod_primeFactors_pow_factorization
    (Int.natAbs_ne_zero.mpr hb), Nat.cast_prod]
  rw [kroneckerSym_mul_right a (mt Int.sign_eq_zero_iff_zero.mp hb)
    (Finset.prod_ne_zero_iff.mpr hp), kroneckerSym_prod a _ hp,
    Nat.prod_factorization_eq_prod_primeFactors]
  simp_rw [Nat.cast_pow, kroneckerSym_pow_right]

lemma kroneckerSym_neg_one_zero_mul_three_ne :
    kroneckerSym (-1) (0 * 3) ≠ kroneckerSym (-1) 0 * kroneckerSym (-1) 3 := by
  rw [zero_mul, kroneckerSym_of_odd (-1) (by decide : Odd (3 : ℤ))]
  norm_num

end LeanBridge

namespace DirichletCharacter

/-- **A complex Dirichlet character is quadratic exactly when it is real**: its values lie in
`{0, 1, -1}` exactly when they lie in `ℝ`, by Tau Ceti's
`MulChar.isQuadratic_iff_forall_im_eq_zero`. -/
lemma isQuadratic_iff_range_subset {N : ℕ} {χ : DirichletCharacter ℂ N} :
    χ.IsQuadratic ↔ Set.range χ ⊆ Set.range ((↑) : ℝ → ℂ) := by
  rw [MulChar.isQuadratic_iff_forall_im_eq_zero, Set.range_subset_iff]
  exact forall_congr' fun x ↦ ⟨fun h ↦ ⟨(χ x).re, Complex.ext rfl h.symm⟩,
    fun ⟨r, hr⟩ ↦ hr ▸ Complex.ofReal_im r⟩

/-! ### Quadratic characters as Kronecker symbols -/

variable {N : ℕ} [NeZero N]

section CommRing

variable {R : Type*} [CommRing R] (χ : DirichletCharacter R N)

open scoped Classical in
/-- **A quadratic Dirichlet character is a Kronecker symbol.** If `D` is the signed conductor of a
quadratic Dirichlet character `χ` modulo `N ≠ 0`, the conductor of `χ` with the sign of `χ (-1)`,
then `χ n = (D N² / n)` at every integer `n`. -/
lemma apply_eq_kroneckerSym_signedConductor_mul_sq (hχ : χ.IsQuadratic) (n : ℤ) :
    χ n = kroneckerSym ((if χ (-1) = 1 then (χ.conductor : ℤ) else -χ.conductor) * N ^ 2) n := by
  by_cases hn : IsCoprime n N
  · rw [hχ.apply_eq_fundamentalDiscriminantCharCast_conductor_ite hn,
      fundamentalDiscriminantCharCast_apply, fundamentalDiscriminantChar_intCast,
      kroneckerSym_mul_sq (Nat.cast_ne_zero.mpr (NeZero.ne N))
        (Int.isCoprime_iff_gcd_eq_one.mp hn.symm)]
  · rw [χ.map_nonunit fun h ↦ hn ((ZMod.isUnit_intCast_iff_isCoprime n N).mp h).symm,
      kroneckerSym_eq_zero_iff.mpr fun h ↦ hn ?_, Int.cast_zero]
    exact ((IsCoprime.pow_left_iff two_pos).mp
      (Int.isCoprime_iff_gcd_eq_one.mpr h).of_mul_left_right).symm

/-- A Dirichlet character modulo `N ≠ 0` is quadratic exactly when it is a Kronecker symbol
`(a / ·)` on all of `ℤ`. -/
lemma isQuadratic_iff_exists_kroneckerSym :
    χ.IsQuadratic ↔ ∃ a : ℤ, ∀ n : ℤ, χ n = (kroneckerSym a n : R) := by
  refine ⟨fun hχ ↦ ⟨_, χ.apply_eq_kroneckerSym_signedConductor_mul_sq hχ⟩, ?_⟩
  rintro ⟨a, ha⟩ x
  rcases ZMod.intCast_surjective x with ⟨n, rfl⟩
  rcases kroneckerSym_trichotomy a n with h | h | h <;> simp [ha, h]

end CommRing

/-! ### Real characters -/

variable (χ : DirichletCharacter ℂ N)

/-- **Real Dirichlet characters are Kronecker symbols**
(LMFDB `character.dirichlet.kronecker_symbol`): a Dirichlet character modulo `N ≥ 1` can be
written as a Kronecker symbol `(a / ·)`, that is `χ n = (a / n)` at every integer `n`, if and only
if it is real, its image lying in `ℝ`. -/
lemma exists_kroneckerSym_iff_range_subset :
    (∃ a : ℤ, ∀ n : ℤ, χ n = kroneckerSym a n) ↔ Set.range χ ⊆ Set.range ((↑) : ℝ → ℂ) :=
  χ.isQuadratic_iff_exists_kroneckerSym.symm.trans isQuadratic_iff_range_subset

end DirichletCharacter
