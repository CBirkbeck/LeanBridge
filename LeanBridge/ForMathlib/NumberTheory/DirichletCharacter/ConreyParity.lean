import LeanBridge.ForMathlib.NumberTheory.DirichletCharacter.ConreyFactorisation
import Mathlib.NumberTheory.LegendreSymbol.Basic
import TauCeti.NumberTheory.DirichletCharacter.Even

/-!
# The parity of a Dirichlet character from its Conrey label

Let `χ_q(n, ·) = ∏_{p ∣ q} χ_{p ^ e}(n, ·)` be the factorisation of the Conrey character
`χ_q(n, ·)` into the Conrey characters of the prime powers `p ^ e` exactly dividing `q`
(`DirichletCharacter.localFactor_conreyCharacter`). This file computes the parity of `χ_q(n, ·)`
from its label, as the LMFDB knowl `character.dirichlet.conrey.parity` does.

The parity of `χ_q(n, ·)` is the sum, in `ℤ/2`, of the parities of the `χ_{p ^ e}(n, ·)`: its value
at `-1` is the product of theirs, so it is odd exactly when an odd number of them are odd. The
parity of a factor is read off `n`:
* for an odd prime `p`, `χ_{p ^ e}(n, ·)` is even exactly when `n` is a square modulo `p`: writing
  `n ≡ g_p ^ a` for the Conrey generator `g_p`, its value at `-1` is `(-1) ^ a`;
* for `p = 2` and `e ≥ 2`, `χ_{2 ^ e}(n, ·)` is even exactly when `n` is a square modulo `4`,
  that is `n ≡ 1 mod 4`: writing `n ≡ ±5 ^ a`, its value at `-1` is the sign;
* for `p = 2` and `e = 1`, `χ_2(n, ·) = χ_2(1, ·)` is the trivial character, which is even.

## Main results

* `DirichletCharacter.conreyCharacter_apply_neg_one`: `χ_q(n, -1) = ∏_{p ∣ q} χ_{p ^ e}(n, -1)`.
* `DirichletCharacter.odd_conreyCharacter_iff`: `χ_q(n, ·)` is odd exactly when an odd number of
  the `χ_{p ^ e}(n, ·)` are odd.
* `DirichletCharacter.even_conreyCharacter_prime_pow_iff`: for an odd prime `p`, `χ_{p ^ e}(n, ·)`
  is even exactly when `n` is a square modulo `p`.
* `DirichletCharacter.even_localFactor_conreyCharacter_iff`: the same for the factor at an odd
  prime `p ∣ q` of `χ_q(n, ·)`, with `n` read modulo `p`.
* `DirichletCharacter.even_conreyCharacter_two_pow_iff`: for `e ≥ 2`, `χ_{2 ^ e}(n, ·)` is even
  exactly when `n` is a square modulo `4`.
* `DirichletCharacter.conreyCharacter_two_eq`, `DirichletCharacter.even_conreyCharacter_two`:
  `χ_2(n, ·) = χ_2(1, ·)`, and it is even.

## References

* LMFDB Collaboration, *Parity of a Dirichlet character from its Conrey label*,
  <https://www.lmfdb.org/knowledge/show/character.dirichlet.conrey.parity>.
-/

open Complex DirichletCharacter Finset LeanBridge TauCeti

open scoped Real

variable {q p e : ℕ} [NeZero q]

namespace LeanBridge

lemma apply_neg_one_eq_prod_localFactor {R : Type*} [CommMonoidWithZero R]
    (χ : DirichletCharacter R q) : χ (-1) = ∏ p ∈ q.primeFactors, localFactor p χ (-1) := by
  conv_lhs => rw [← prod_changeLevel_localFactor χ]
  have h (ψ : DirichletCharacter R q) : ψ (-1) = (MulChar.mulEquivToUnitHom ψ (-1) : R) := by
    simp
  rw [h, map_prod, MonoidHom.finsetProd_apply, Units.coe_prod]
  exact Finset.prod_congr rfl fun p _ ↦ (h _).symm.trans (changeLevel_apply_neg_one _ _)

lemma apply_neg_one_eq_ite {d : ℕ} (ψ : DirichletCharacter ℂ d) [Decidable ψ.Odd] :
    ψ (-1) = if ψ.Odd then -1 else 1 := by
  split_ifs with h
  exacts [h, ψ.even_or_odd.resolve_right h]

end LeanBridge

namespace DirichletCharacter

/-- **The value of a Conrey character at `-1`** is the product of the values at `-1` of its
prime-power factors: `χ_q(n, -1) = ∏_{p ∣ q} χ_{p ^ e}(n, -1)`. -/
lemma conreyCharacter_apply_neg_one (n : (ZMod q)ˣ) : conreyCharacter q n (-1) =
    ∏ p ∈ q.primeFactors, conreyCharacter (ordProj[p] q) (ZMod.unitsMap (Nat.ordProj_dvd q p) n)
    (-1) := by
  rw [apply_neg_one_eq_prod_localFactor]
  exact Finset.prod_congr rfl fun p _ ↦ by rw [localFactor_conreyCharacter]

open scoped Classical in
/-- **The parity of a Conrey character is the sum of the parities of its prime-power factors**
(LMFDB `character.dirichlet.conrey.parity`), parities read in `ℤ/2`: `χ_q(n, ·)` is odd exactly
when an odd number of the characters `χ_{p ^ e}(n, ·)`, `p ∣ q`, are odd. -/
lemma odd_conreyCharacter_iff (n : (ZMod q)ˣ) : (conreyCharacter q n).Odd ↔ #{p ∈ q.primeFactors |
    (conreyCharacter (ordProj[p] q) (ZMod.unitsMap (Nat.ordProj_dvd q p) n)).Odd} % 2 = 1 := by
  rw [DirichletCharacter.Odd, conreyCharacter_apply_neg_one]
  simp_rw [apply_neg_one_eq_ite]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  exact (neg_one_pow_eq_neg_one_iff_odd (by norm_num)).trans Nat.odd_iff

variable [Fact p.Prime]

/-- **The parity of a Conrey character modulo an odd prime power** (LMFDB
`character.dirichlet.conrey.parity`): for an odd prime `p` and `e ≠ 0`, `χ_{p ^ e}(n, ·)` is even
exactly when `n` is a square modulo `p`. -/
lemma even_conreyCharacter_prime_pow_iff (hp2 : p ≠ 2) (he : e ≠ 0) (n : (ZMod (p ^ e))ˣ) :
    (conreyCharacter (p ^ e) n).Even ↔ IsSquare (ZMod.castHom (dvd_pow_self p he) (ZMod p) n) := by
  have hp : p.Prime := Fact.out
  have : Fact (2 < p ^ e) :=
    ⟨(hp.two_le.lt_of_ne hp2.symm).trans_le (Nat.le_self_pow he p)⟩
  -- The character `χ_{p ^ e}(-1, ·)` takes the value `-1` at the generator `g`.
  have hg : conreyCharacter (p ^ e) (-1)
      (ZMod.unitOfCoprime _ (conreyGenerator_coprime_pow e hp2)) = -1 := by
    have hsq : conreyCharacter (p ^ e) (-1)
        (ZMod.unitOfCoprime _ (conreyGenerator_coprime_pow e hp2)) ^ 2 = 1 := by
      rw [← MulChar.pow_apply_coe, ← map_pow, neg_one_sq, map_one, MulChar.one_apply_coe]
    refine (sq_eq_one_iff.mp hsq).resolve_left fun h1 ↦ ZMod.neg_one_ne_one (n := p ^ e) ?_
    -- Otherwise `χ_{p ^ e}(-1, ·)` would be trivial on the generator, so `-1 = 1`.
    simpa using congrArg Units.val ((conreyCharacter_apply_conreyGenerator_eq_one_iff hp2 _).mp h1)
  rcases exists_unitOfCoprime_conreyGenerator_pow_eq hp2 n with ⟨a, rfl⟩
  have hval : conreyCharacter (p ^ e) (ZMod.unitOfCoprime _ (conreyGenerator_coprime_pow e hp2) ^ a)
      (-1) = (-1) ^ a := by
    rw [← Units.coe_neg_one (α := ZMod (p ^ e)), conreyCharacter_comm, Units.val_pow_eq_pow_val,
      map_pow, hg]
  have h1 : orderOf (conreyGenerator p : ZMod p) = p.totient := by
    have h : orderOf (conreyGenerator p : ZMod (p ^ 1)) = (p ^ 1).totient :=
      orderOf_conreyGenerator hp hp2 1
    rwa [pow_one] at h
  rw [DirichletCharacter.Even, hval, neg_one_pow_eq_one_iff_even (by norm_num),
    Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime, map_pow, map_natCast,
    ZMod.euler_criterion p (pow_ne_zero a (ZMod.isUnit_of_orderOf_eq_totient h1).ne_zero),
    ← pow_mul, ← orderOf_dvd_iff_pow_eq_one, h1, Nat.totient_prime hp,
    ← Nat.two_mul_odd_div_two (Nat.odd_iff.mp (hp.odd_of_ne_two hp2)),
    Nat.mul_dvd_mul_iff_right (Nat.div_pos hp.two_le two_pos), even_iff_two_dvd]

/-- **The parity of the factor of a Conrey character at an odd prime** (LMFDB
`character.dirichlet.conrey.parity`): for an odd prime `p ∣ q`, the factor `χ_{p ^ e}(n, ·)` of
`χ_q(n, ·)` is even exactly when `n` is a square modulo `p`. -/
lemma even_localFactor_conreyCharacter_iff (hp2 : p ≠ 2) (hpq : p ∣ q) (n : (ZMod q)ˣ) :
    (localFactor p (conreyCharacter q n)).Even ↔ IsSquare (ZMod.castHom hpq (ZMod p) n) := by
  have he : q.factorization p ≠ 0 :=
    ((Fact.out : p.Prime).factorization_pos_of_dvd (NeZero.ne q) hpq).ne'
  have hcast : ZMod.castHom (dvd_pow_self p he) (ZMod p) (ZMod.unitsMap (Nat.ordProj_dvd q p) n) =
      ZMod.castHom hpq (ZMod p) n :=
    RingHom.congr_fun (ZMod.castHom_comp (dvd_pow_self p he) (Nat.ordProj_dvd q p)) n
  rw [localFactor_conreyCharacter, even_conreyCharacter_prime_pow_iff hp2 he, hcast]

/-- **The parity of a Conrey character modulo a power of two** (LMFDB
`character.dirichlet.conrey.parity`): for `e ≥ 2`, `χ_{2 ^ e}(n, ·)` is even exactly when `n` is a
square modulo `4`. -/
lemma even_conreyCharacter_two_pow_iff (he : 2 ≤ e) (n : (ZMod (2 ^ e))ˣ) :
    (conreyCharacter (2 ^ e) n).Even ↔
    IsSquare (ZMod.castHom (pow_dvd_pow 2 he : 4 ∣ 2 ^ e) (ZMod 4) n) := by
  rcases Nat.exists_eq_add_of_le' he with ⟨e, rfl⟩
  rcases (⟨_, ZMod.val_lt _, _, eq_neg_one_pow_mul_unitFive_pow n⟩ :
    ∃ x < 2, ∃ a : ℕ, n = (-1) ^ x * ZMod.unitFive ^ a) with ⟨x, hx, a, rfl⟩
  have h5 : ZMod.castHom (pow_dvd_pow 2 he : 4 ∣ 2 ^ (e + 2)) (ZMod 4) 5 = 1 := by
    rw [map_ofNat]
    decide
  rw [DirichletCharacter.Even, ← Units.coe_neg_one (α := ZMod (2 ^ (e + 2))),
    conreyCharacter_prime_pow_apply, conreyLocal_two_apply (x := x) (y := 1) (a := a) (b := 0)
      (coe_neg_one_pow_mul_unitFive_pow x a) (by simp), coe_neg_one_pow_mul_unitFive_pow, map_mul,
    map_pow, map_pow, map_neg, map_one, h5, one_pow, mul_one]
  interval_cases x
  · simp
  · simp only [Nat.cast_one, mul_one]
    rw [show 2 * (π : ℂ) * I / 2 = π * I by ring1, exp_pi_mul_I]
    refine iff_of_false (by norm_num) ?_
    rintro ⟨r, hr⟩
    revert r
    decide

/-- **The Conrey characters modulo `2`**: `χ_2(n, ·) = χ_2(1, ·)` (LMFDB
`character.dirichlet.conrey.parity`). -/
lemma conreyCharacter_two_eq (n : (ZMod 2)ˣ) : conreyCharacter 2 n = conreyCharacter 2 1 := by
  have : Subsingleton (DirichletCharacter ℂ 2) := subsingleton_of_le_two le_rfl
  exact Subsingleton.elim _ _

/-- **The Conrey characters modulo `2` are even** (LMFDB `character.dirichlet.conrey.parity`). -/
lemma even_conreyCharacter_two (n : (ZMod 2)ˣ) : (conreyCharacter 2 n).Even :=
  even_of_le_two le_rfl _

end DirichletCharacter
