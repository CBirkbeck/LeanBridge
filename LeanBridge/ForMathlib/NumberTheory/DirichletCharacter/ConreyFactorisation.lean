import TauCeti.NumberTheory.DirichletCharacter.Conrey
import TauCeti.NumberTheory.DirichletCharacter.LocalFactor
import TauCeti.RingTheory.ZMod.UnitsTwoPow

/-!
# The prime-power factorisation of the Conrey characters

Tau Ceti's Conrey labelling `TauCeti.conreyCharacter N : (ℤ/N)ˣ ≃* DirichletCharacter ℂ N`,
`m ↦ χ_N(m, ·)` (LMFDB `character.dirichlet.conrey`), is built from the pairings
`TauCeti.conreyLocal p v` on the prime powers `p ^ v` exactly dividing `N`: `χ_N(m, n)` is the
product of the values of these pairings at the reductions of `m` and `n`. This file reads that
construction back in terms of Conrey characters of prime-power modulus; the instance
`NeZero (ordProj[p] N)` lets the labelling apply to these prime powers.

Modulo a prime power `p ^ e` the Conrey character `χ_{p ^ e}(m, ·)` is the pairing
`conreyLocal p e m`, so its values are the knowl's: `e(a b / φ(p ^ e))` at `g_p ^ a` and `g_p ^ b`
for odd `p`, and `e((1 - ε_a)(1 - ε_b) / 8 + a b / 2 ^ (e - 2))` at `ε_a 5 ^ a` and `ε_b 5 ^ b`,
`ε_a, ε_b = ±1`, for `p = 2` and `e ≥ 2`. The pairing is multiplicative in the modulus,
`χ_{q₁ q₂}(m, n) = χ_{q₁}(m, n) χ_{q₂}(m, n)` for coprime `q₁` and `q₂`, which is how the knowl
defines it for a general modulus. Consequently `χ_N(m, ·)` is the product over the primes `p ∣ N`
of the lifts of the Conrey characters `χ_{p ^ v}(m, ·)`, and these are its local factors
`DirichletCharacter.localFactor p`: this is the unique factorisation of `χ_N(m, ·)` into characters
of prime-power modulus (`DirichletCharacter.localFactor_prod_changeLevel`), on which the LMFDB
knowls `character.dirichlet.conrey.parity` and `character.dirichlet.conrey.conductor` are built.

## Main results

* `DirichletCharacter.conreyCharacter_mul_apply`: multiplicativity in the modulus.
* `DirichletCharacter.prod_changeLevel_conreyCharacter`: `χ_N(m, ·)` is the product of the lifts
  of the `χ_{p ^ v}(m, ·)`.
* `DirichletCharacter.localFactor_conreyCharacter`: the local factor of `χ_N(m, ·)` at `p` is
  `χ_{p ^ v}(m, ·)`.
* `DirichletCharacter.conreyCharacter_prime_pow_apply`: `χ_{p ^ e}(m, n)` is the value of
  `conreyLocal p e`.
* `DirichletCharacter.conreyCharacter_prime_pow_apply_of_eq_pow`: the knowl's formula for odd `p`.
* `DirichletCharacter.conreyCharacter_two_pow_apply`: the knowl's formula for `p = 2`.

## References

* B. Conrey, as described by the LMFDB Collaboration, *Conrey labels for Dirichlet characters*,
  <https://www.lmfdb.org/knowledge/show/character.dirichlet.conrey>.
-/

open Complex TauCeti

open scoped Real

variable {N p e q₁ q₂ : ℕ}

namespace LeanBridge

instance : NeZero (ordProj[p] N) :=
  ⟨(Nat.ordProj_pos N p).ne'⟩

lemma eq_neg_one_pow_mul_unitFive_pow (n : (ZMod (2 ^ (e + 2)))ˣ) : n =
    (-1) ^ (ZMod.unitsTwoPowEquiv e n).toAdd.1.val *
        ZMod.unitFive ^ (ZMod.unitsTwoPowEquiv e n).toAdd.2.val := by
  rw [← ZMod.unitsTwoPowEquiv_symm_apply, ofAdd_toAdd, MulEquiv.symm_apply_apply]

lemma coe_neg_one_pow_mul_unitFive_pow (x a : ℕ) :
    (((-1) ^ x * ZMod.unitFive ^ a : (ZMod (2 ^ e))ˣ) : ZMod (2 ^ e)) = (-1) ^ x * 5 ^ a := by
  rw [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, Units.val_neg,
    Units.val_one, ZMod.coe_unitFive]

end LeanBridge

namespace DirichletCharacter

lemma conreyLocal_unitsMap_unitsMap {M M' j k : ℕ} (hjk : j = k) (hj : p ^ j ∣ M) (hk : p ^ k ∣ M')
    (hM : M' ∣ M) (m n : (ZMod M)ˣ) : conreyLocal p j (ZMod.unitsMap hj m) (ZMod.unitsMap hj n) =
    conreyLocal p k (ZMod.unitsMap hk (ZMod.unitsMap hM m))
    (ZMod.unitsMap hk (ZMod.unitsMap hM n)) := by
  subst hjk
  rw [← MonoidHom.comp_apply (ZMod.unitsMap hk), ← MonoidHom.comp_apply (ZMod.unitsMap hk),
    ZMod.unitsMap_comp]

variable (N) in
lemma conreyPairing_apply_eq_prod (m n : (ZMod N)ˣ) : conreyPairing N m n = ∏ p ∈ N.primeFactors,
    conreyLocal p (N.factorization p) (ZMod.unitsMap (Nat.ordProj_dvd N p) m)
    (ZMod.unitsMap (Nat.ordProj_dvd N p) n) :=
  (conreyPairing_apply N m n).trans <| Finset.prod_coe_sort N.primeFactors fun p ↦
    conreyLocal p (N.factorization p) (ZMod.unitsMap (Nat.ordProj_dvd N p) m)
      (ZMod.unitsMap (Nat.ordProj_dvd N p) n)

lemma conreyPairing_prime_pow (hp : p.Prime) (m n : (ZMod (p ^ e))ˣ) :
    conreyPairing (p ^ e) m n = conreyLocal p e m n := by
  rcases eq_or_ne e 0 with rfl | he
  · have : Subsingleton (ZMod (p ^ 0))ˣ := by
      rw [pow_zero]
      infer_instance
    rw [Subsingleton.elim m 1, map_one, map_one, MonoidHom.one_apply]
  · rw [conreyPairing_apply_eq_prod, Nat.primeFactors_prime_pow he hp, Finset.prod_singleton,
      conreyLocal_unitsMap_unitsMap (by simp [hp.factorization_pow]) _ dvd_rfl dvd_rfl]
    simp only [ZMod.unitsMap_self, MonoidHom.id_apply]

lemma conreyPairing_mul_apply (h : q₁.Coprime q₂) (m n : (ZMod (q₁ * q₂))ˣ) :
    conreyPairing (q₁ * q₂) m n = conreyPairing q₁ (ZMod.unitsMap (dvd_mul_right q₁ q₂) m)
    (ZMod.unitsMap (dvd_mul_right q₁ q₂) n) * conreyPairing q₂
    (ZMod.unitsMap (dvd_mul_left q₂ q₁) m) (ZMod.unitsMap (dvd_mul_left q₂ q₁) n) := by
  rw [conreyPairing_apply_eq_prod, conreyPairing_apply_eq_prod, conreyPairing_apply_eq_prod,
    h.primeFactors_mul, Finset.prod_union h.disjoint_primeFactors]
  congr 1
  · refine Finset.prod_congr rfl fun p hp ↦ conreyLocal_unitsMap_unitsMap ?_ _ _ _ m n
    have h2 : q₂.factorization p = 0 := by
      rw [← Finsupp.notMem_support_iff, Nat.support_factorization]
      exact Finset.disjoint_left.mp h.disjoint_primeFactors hp
    rw [Nat.factorization_mul_of_coprime h, Finsupp.add_apply, h2, add_zero]
  · refine Finset.prod_congr rfl fun p hp ↦ conreyLocal_unitsMap_unitsMap ?_ _ _ _ m n
    have h1 : q₁.factorization p = 0 := by
      rw [← Finsupp.notMem_support_iff, Nat.support_factorization]
      exact Finset.disjoint_right.mp h.disjoint_primeFactors hp
    rw [Nat.factorization_mul_of_coprime h, Finsupp.add_apply, h1, zero_add]

variable [NeZero q₁] [NeZero q₂] in
/-- **The Conrey characters are multiplicative in the modulus** (LMFDB
`character.dirichlet.conrey`): for coprime `q₁` and `q₂`,
`χ_{q₁ q₂}(m, n) = χ_{q₁}(m, n) χ_{q₂}(m, n)`, where `m` and `n` are read modulo `q₁` and `q₂` on
the right. -/
lemma conreyCharacter_mul_apply (h : q₁.Coprime q₂) (m n : (ZMod (q₁ * q₂))ˣ) :
    conreyCharacter (q₁ * q₂) m n = conreyCharacter q₁ (ZMod.unitsMap (dvd_mul_right q₁ q₂) m)
    (ZMod.unitsMap (dvd_mul_right q₁ q₂) n) * conreyCharacter q₂
    (ZMod.unitsMap (dvd_mul_left q₂ q₁) m) (ZMod.unitsMap (dvd_mul_left q₂ q₁) n) := by
  rw [conreyCharacter_apply, conreyCharacter_apply, conreyCharacter_apply,
    conreyPairing_mul_apply h, Circle.coe_mul]

variable [NeZero N] in
/-- **A Conrey character is the product of its prime-power Conrey characters**: for `N ≠ 0`,
`χ_N(m, ·)` is the product over the primes `p ∣ N` of the lifts to level `N` of the Conrey
characters `χ_{p ^ v}(m, ·)` modulo the prime powers `p ^ v` exactly dividing `N`. -/
lemma prod_changeLevel_conreyCharacter (m : (ZMod N)ˣ) : ∏ p ∈ N.primeFactors, changeLevel
    (Nat.ordProj_dvd N p) (conreyCharacter (ordProj[p] N) (ZMod.unitsMap (Nat.ordProj_dvd N p) m)) =
    conreyCharacter N m := by
  refine MulChar.ext fun u ↦ ?_
  have h (χ : DirichletCharacter ℂ N) : χ u = (MulChar.mulEquivToUnitHom χ u : ℂ) := by
    simp
  rw [h, map_prod, MonoidHom.finsetProd_apply, Units.coe_prod, conreyCharacter_apply,
    conreyPairing_apply_eq_prod]
  refine (Finset.prod_congr rfl fun p hp ↦ ?_).trans (map_prod Circle.coeHom _ _).symm
  rw [← h, changeLevel_eq_cast_of_dvd, ← ZMod.unitsMap_val (Nat.ordProj_dvd N p),
    conreyCharacter_apply, conreyPairing_prime_pow (Nat.prime_of_mem_primeFactors hp)]
  rfl

variable (p) [NeZero N] in
/-- **The local factors of a Conrey character are Conrey characters**: the local factor at `p` of
`χ_N(m, ·)` is the Conrey character `χ_{p ^ v}(m, ·)` modulo the exact power `p ^ v` of `p`
dividing `N`. With `DirichletCharacter.prod_changeLevel_conreyCharacter` and
`DirichletCharacter.localFactor_prod_changeLevel`, the characters `χ_{p ^ v}(m, ·)` are the unique
factorisation of `χ_N(m, ·)` into characters of prime-power modulus. -/
lemma localFactor_conreyCharacter (m : (ZMod N)ˣ) : localFactor p (conreyCharacter N m) =
    conreyCharacter (ordProj[p] N) (ZMod.unitsMap (Nat.ordProj_dvd N p) m) := by
  by_cases hp : p ∈ N.primeFactors
  · rw [← prod_changeLevel_conreyCharacter m]
    exact localFactor_prod_changeLevel _ hp
  · have h0 : N.factorization p = 0 := by
      rwa [← Finsupp.notMem_support_iff, Nat.support_factorization]
    have h1 : ordProj[p] N = 1 := by
      rw [h0, pow_zero]
    exact (level_one' _ h1).trans (level_one' _ h1).symm

variable [Fact p.Prime]

variable (e) in
lemma conreyGenerator_coprime_pow (hp2 : p ≠ 2) : (conreyGenerator p).Coprime (p ^ e) :=
  (ZMod.isUnit_iff_coprime _ _).mp <|
    ZMod.isUnit_of_orderOf_eq_totient (orderOf_conreyGenerator Fact.out hp2 e)

variable (e) in
lemma orderOf_unitOfCoprime_conreyGenerator (hp2 : p ≠ 2) :
    orderOf (ZMod.unitOfCoprime _ (conreyGenerator_coprime_pow e hp2)) = (p ^ e).totient := by
  rw [← orderOf_units, ZMod.coe_unitOfCoprime, orderOf_conreyGenerator Fact.out hp2]

lemma exists_unitOfCoprime_conreyGenerator_pow_eq (hp2 : p ≠ 2) (u : (ZMod (p ^ e))ˣ) :
    ∃ a : ℕ, ZMod.unitOfCoprime _ (conreyGenerator_coprime_pow e hp2) ^ a = u :=
  Submonoid.mem_powers_iff _ _ |>.mp <| mem_powers_iff_mem_zpowers.mpr <|
    (Subgroup.eq_top_iff' _).mp
      (ZMod.zpowers_eq_top_of_orderOf_eq_totient (orderOf_unitOfCoprime_conreyGenerator e hp2)) u

/-- **The Conrey character modulo a prime power** `p ^ e` takes the values of the prime-power
pairing `TauCeti.conreyLocal p e`. -/
lemma conreyCharacter_prime_pow_apply (m n : (ZMod (p ^ e))ˣ) :
    conreyCharacter (p ^ e) m n = conreyLocal p e m n := by
  rw [conreyCharacter_apply, conreyPairing_prime_pow Fact.out]

lemma conreyCharacter_apply_conreyGenerator_eq_one_iff (hp2 : p ≠ 2) (m : (ZMod (p ^ e))ˣ) :
    conreyCharacter (p ^ e) m (ZMod.unitOfCoprime _ (conreyGenerator_coprime_pow e hp2)) = 1 ↔
    m = 1 := by
  refine ⟨fun h ↦ (conreyCharacter (p ^ e)).map_eq_one_iff.mp <| MulChar.ext fun u ↦ ?_,
    fun h ↦ by rw [h, map_one, MulChar.one_apply_coe]⟩
  rcases exists_unitOfCoprime_conreyGenerator_pow_eq hp2 u with ⟨b, rfl⟩
  rw [MulChar.one_apply_coe, Units.val_pow_eq_pow_val, map_pow, h, one_pow]

/-- **The Conrey character modulo an odd prime power** (LMFDB `character.dirichlet.conrey`): if
`m ≡ g_p ^ a` and `n ≡ g_p ^ b` modulo `p ^ e`, where `g_p` is the Conrey generator, then
`χ_{p ^ e}(m, n) = e(a b / φ(p ^ e))`. -/
lemma conreyCharacter_prime_pow_apply_of_eq_pow (hp2 : p ≠ 2) {m n : (ZMod (p ^ e))ˣ} {a b : ℕ}
    (hm : (m : ZMod (p ^ e)) = (conreyGenerator p : ZMod (p ^ e)) ^ a)
    (hn : (n : ZMod (p ^ e)) = (conreyGenerator p : ZMod (p ^ e)) ^ b) :
    conreyCharacter (p ^ e) m n = exp (2 * π * I * (a * b) / (p ^ e).totient) := by
  rw [conreyCharacter_prime_pow_apply, conreyLocal_apply_of_eq_pow Fact.out hp2 hm hn]

/-- **The Conrey character modulo a power of two** (LMFDB `character.dirichlet.conrey`): for
`e ≥ 2`, if `m ≡ ε_a 5 ^ a` and `n ≡ ε_b 5 ^ b` modulo `2 ^ e` with `ε_a, ε_b ∈ {±1}`, then
`χ_{2 ^ e}(m, n) = e((1 - ε_a)(1 - ε_b) / 8 + a b / 2 ^ (e - 2))`. -/
lemma conreyCharacter_two_pow_apply (he : 2 ≤ e) {m n : (ZMod (2 ^ e))ˣ} {εa εb : ℤ} {a b : ℕ}
    (hεa : εa = 1 ∨ εa = -1) (hεb : εb = 1 ∨ εb = -1) (hm : (m : ZMod (2 ^ e)) = εa * 5 ^ a)
    (hn : (n : ZMod (2 ^ e)) = εb * 5 ^ b) : conreyCharacter (2 ^ e) m n =
    exp (2 * π * I * ((1 - εa) * (1 - εb) / 8 + a * b / 2 ^ (e - 2))) := by
  rcases Nat.exists_eq_add_of_le' he with ⟨e, rfl⟩
  have hε (ε : ℤ) (h : ε = 1 ∨ ε = -1) : ∃ x : ℕ, x ≤ 1 ∧ ε = (-1) ^ x := by
    rcases h with rfl | rfl
    exacts [⟨0, by norm_num⟩, ⟨1, by norm_num⟩]
  rcases hε εa hεa with ⟨x, hx, rfl⟩
  rcases hε εb hεb with ⟨y, hy, rfl⟩
  rw [conreyCharacter_prime_pow_apply, conreyLocal_two_apply (x := x) (y := y) (a := a) (b := b)
    (by exact_mod_cast hm) (by exact_mod_cast hn), Nat.add_sub_cancel, mul_add, exp_add]
  interval_cases x <;> interval_cases y <;> push_cast <;> congr 2 <;> ring1

end DirichletCharacter
