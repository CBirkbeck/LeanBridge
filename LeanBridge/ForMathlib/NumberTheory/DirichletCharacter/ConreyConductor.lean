import LeanBridge.ForMathlib.NumberTheory.DirichletCharacter.ConreyFactorisation
import TauCeti.NumberTheory.DirichletCharacter.Basic

/-!
# The conductor of a Dirichlet character from its Conrey label

Let `χ_q(n, ·) = ∏_{p ∣ q} χ_{p ^ e}(n, ·)` be the factorisation of the Conrey character
`χ_q(n, ·)` into the Conrey characters of the prime powers `p ^ e` exactly dividing `q`
(`DirichletCharacter.localFactor_conreyCharacter`). This file computes the conductor of
`χ_q(n, ·)` from its label, as the LMFDB knowl `character.dirichlet.conrey.conductor` does.

The conductor of `χ_q(n, ·)` is the product of the conductors of the `χ_{p ^ e}(n, ·)`. For an odd
prime `p` and `1 ≤ f ≤ e`, the map `x ↦ x ^ p ^ (e - f)` induces an isomorphism from `(ℤ/p ^ f)ˣ`
onto its image in `(ℤ/p ^ e)ˣ`, compatible with the Conrey labelling:
`χ_{p ^ e}(x ^ p ^ (e - f), ·)` is the lift of `χ_{p ^ f}(x, ·)`. The character `χ_{p ^ e}(n, ·)`
factors through `p ^ f` exactly when `n ^ φ(p ^ f) = 1`, which gives its conductor:
* `1` if `n ≡ 1 mod p ^ e`;
* otherwise `p ^ f`, where `n ^ (p - 1)` has order `p ^ (f - 1)` modulo `p ^ e`.

For `p = 2` and `e ≥ 2`, write `n ≡ ε 5 ^ a` with `ε = ±1`, so that `ε n ≡ 5 ^ a`; then
`χ_{2 ^ e}(n, ·)` factors through `2 ^ f`, `2 ≤ f ≤ e`, exactly when `(ε n) ^ 2 ^ (f - 2) = 1`, and
its conductor is
* `1` if `n ≡ 1 mod 2 ^ e`;
* otherwise `2 ^ (f + 2)`, where `ε n` has order `2 ^ f` modulo `2 ^ e`; in particular `4` when
  `e = 2` and `n ≡ 3 mod 4`.

The knowl's lists of cases are read in order: its second bullet at odd `p`, and its third bullet
at `p = 2`, would give `p` and `4` for `n ≡ 1`.

## Main definitions

* `DirichletCharacter.unitsPowRangeEquiv`: the isomorphism `(ℤ/p ^ f)ˣ ≃* {x ^ p ^ (e - f)}`.

## Main results

* `DirichletCharacter.conductor_conreyCharacter_eq_prod`: the conductor of `χ_q(n, ·)` is the
  product of the conductors of its prime-power factors.
* `DirichletCharacter.unitsPowRangeEquiv_unitsMap`: the isomorphism is induced by
  `x ↦ x ^ p ^ (e - f)`.
* `DirichletCharacter.conreyCharacter_pow_eq_changeLevel`,
  `DirichletCharacter.conreyCharacter_unitsPowRangeEquiv`: the compatibility of the isomorphism
  with the Conrey labelling.
* `DirichletCharacter.conductor_conreyCharacter_one`: the conductor of `χ_q(1, ·)` is `1`.
* `DirichletCharacter.conductor_conreyCharacter_prime_pow`: the conductor at an odd prime.
* `DirichletCharacter.conductor_conreyCharacter_two_pow`,
  `DirichletCharacter.conductor_conreyCharacter_four`: the conductor at `p = 2`.

## References

* LMFDB Collaboration, *Conductor of a Dirichlet character from its Conrey label*,
  <https://www.lmfdb.org/knowledge/show/character.dirichlet.conrey.conductor>.
-/

open Complex DirichletCharacter LeanBridge TauCeti

open scoped Real

variable {q p e f : ℕ} [NeZero q] [Fact p.Prime]

namespace LeanBridge

lemma eq_one_of_factorsThrough_two {N : ℕ} {χ : DirichletCharacter ℂ N} (h : χ.FactorsThrough 2) :
    χ = 1 := by
  rcases h with ⟨_, ψ, rfl⟩
  have : Subsingleton (DirichletCharacter ℂ 2) := subsingleton_of_le_two le_rfl
  rw [Subsingleton.elim ψ 1, map_one]

lemma unitsMap_neg_one {m n : ℕ} (h : n ∣ m) : ZMod.unitsMap h (-1) = -1 :=
  Units.map_neg_one _

lemma exists_eq_unitFive_pow_of_unitsMap_eq_one (hf : 2 ≤ f) (hfe : f ≤ e + 2)
    {x : (ZMod (2 ^ (e + 2)))ˣ} (hx : ZMod.unitsMap (pow_dvd_pow 2 hfe) x = 1) :
    ∃ b : ℕ, x = ZMod.unitFive ^ (2 ^ (f - 2) * b) := by
  have h4 : ZMod.unitsMap (pow_dvd_pow 2 (hf.trans hfe)) x = 1 := by
    rw [← ZMod.unitsMap_comp (pow_dvd_pow 2 hf) (pow_dvd_pow 2 hfe), MonoidHom.comp_apply, hx,
      map_one]
  rcases (⟨_, ZMod.val_lt _, _, eq_neg_one_pow_mul_unitFive_pow x⟩ :
    ∃ y < 2, ∃ b : ℕ, x = (-1) ^ y * ZMod.unitFive ^ b) with ⟨y, hy, b, rfl⟩
  rw [map_mul, map_pow, map_pow, unitsMap_neg_one, ZMod.unitsMap_unitFive,
    ZMod.unitFive_eq_one le_rfl, one_pow, mul_one] at h4
  interval_cases y
  · rw [pow_zero, one_mul] at hx ⊢
    rw [map_pow, ZMod.unitsMap_unitFive, ← orderOf_dvd_iff_pow_eq_one, ZMod.orderOf_unitFive] at hx
    rcases hx with ⟨c, rfl⟩
    exact ⟨c, rfl⟩
  · exact absurd h4 (by decide)

end LeanBridge

namespace DirichletCharacter

/-- **The conductor of a Conrey character is the product of the conductors of its prime-power
factors** (LMFDB `character.dirichlet.conrey.conductor`). -/
lemma conductor_conreyCharacter_eq_prod (n : (ZMod q)ˣ) : (conreyCharacter q n).conductor =
    ∏ p ∈ q.primeFactors,
    (conreyCharacter (ordProj[p] q) (ZMod.unitsMap (Nat.ordProj_dvd q p) n)).conductor := by
  rw [conductor_eq_prod_conductor_localFactor]
  exact Finset.prod_congr rfl fun p _ ↦ by rw [localFactor_conreyCharacter]

/-- **The conductor of `χ_q(1, ·)` is `1`** (LMFDB `character.dirichlet.conrey.conductor`). -/
lemma conductor_conreyCharacter_one : (conreyCharacter q 1).conductor = 1 := by
  rw [map_one, conductor_one]

/-! ### Odd primes -/

lemma coe_unitsMap_unitOfCoprime_conreyGenerator (hp2 : p ≠ 2) (hfe : f ≤ e) :
    (ZMod.unitsMap (pow_dvd_pow p hfe) (ZMod.unitOfCoprime _ (conreyGenerator_coprime_pow e hp2)) :
    ZMod (p ^ f)) = conreyGenerator p := by
  rw [ZMod.unitsMap_val, ZMod.coe_unitOfCoprime, ZMod.cast_natCast (pow_dvd_pow p hfe)]

/-- **The compatibility of the powers with the Conrey labelling** (LMFDB
`character.dirichlet.conrey.conductor`): for an odd prime `p` and `1 ≤ f ≤ e`, the Conrey character
`χ_{p ^ e}(x ^ p ^ (e - f), ·)` is the lift of `χ_{p ^ f}(x, ·)`, for every unit `x` modulo
`p ^ e`. -/
lemma conreyCharacter_pow_eq_changeLevel (hp2 : p ≠ 2) (hf : f ≠ 0) (hfe : f ≤ e)
    (x : (ZMod (p ^ e))ˣ) : conreyCharacter (p ^ e) (x ^ p ^ (e - f)) = changeLevel
    (pow_dvd_pow p hfe) (conreyCharacter (p ^ f) (ZMod.unitsMap (pow_dvd_pow p hfe) x)) := by
  have hp : p.Prime := Fact.out
  refine MulChar.ext fun m ↦ ?_
  rcases exists_unitOfCoprime_conreyGenerator_pow_eq hp2 x with ⟨a, rfl⟩
  rcases exists_unitOfCoprime_conreyGenerator_pow_eq hp2 m with ⟨b, rfl⟩
  have hgf : ∀ c : ℕ, (ZMod.unitsMap (pow_dvd_pow p hfe)
      (ZMod.unitOfCoprime _ (conreyGenerator_coprime_pow e hp2) ^ c) : ZMod (p ^ f)) =
      (conreyGenerator p : ZMod (p ^ f)) ^ c := fun c ↦ by
    rw [map_pow, Units.val_pow_eq_pow_val, coe_unitsMap_unitOfCoprime_conreyGenerator hp2 hfe]
  have hge : ∀ c : ℕ, ((ZMod.unitOfCoprime _ (conreyGenerator_coprime_pow e hp2) ^ c :
      (ZMod (p ^ e))ˣ) : ZMod (p ^ e)) = (conreyGenerator p : ZMod (p ^ e)) ^ c := fun c ↦ by
    rw [Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime]
  have htot : (p ^ e).totient = p ^ (e - f) * (p ^ f).totient := by
    rw [Nat.totient_prime_pow hp (by omega), Nat.totient_prime_pow hp (by omega), ← mul_assoc,
      ← pow_add]
    congr 2
    omega
  rw [changeLevel_eq_cast_of_dvd, ← ZMod.unitsMap_val (pow_dvd_pow p hfe), ← pow_mul,
    conreyCharacter_prime_pow_apply_of_eq_pow hp2 (hge _) (hge b),
    conreyCharacter_prime_pow_apply_of_eq_pow hp2 (hgf a) (hgf b), htot]
  congr 1
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have ht0 : ((p ^ f).totient : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (pow_pos hp.pos f)).ne'
  push_cast
  field_simp

lemma ker_unitsMap_eq_ker_powMonoidHom (hp2 : p ≠ 2) (hf : f ≠ 0) (hfe : f ≤ e) :
    (ZMod.unitsMap (pow_dvd_pow p hfe)).ker =
    (powMonoidHom (p ^ (e - f)) : (ZMod (p ^ e))ˣ →* (ZMod (p ^ e))ˣ).ker := by
  ext x
  rw [MonoidHom.mem_ker, MonoidHom.mem_ker, powMonoidHom_apply,
    ← (conreyCharacter (p ^ e)).map_eq_one_iff, conreyCharacter_pow_eq_changeLevel hp2 hf hfe,
    changeLevel_eq_one_iff, MulEquiv.map_eq_one_iff]

/-- **The isomorphism between `(ℤ/p ^ f)ˣ` and the image of `x ↦ x ^ p ^ (e - f)` in
`(ℤ/p ^ e)ˣ`** (LMFDB `character.dirichlet.conrey.conductor`), for an odd prime `p` and
`1 ≤ f ≤ e`: it sends the class modulo `p ^ f` of a unit `x` modulo `p ^ e` to `x ^ p ^ (e - f)`
(`DirichletCharacter.unitsPowRangeEquiv_unitsMap`). -/
noncomputable def unitsPowRangeEquiv (hp2 : p ≠ 2) (hf : f ≠ 0) (hfe : f ≤ e) :
    (ZMod (p ^ f))ˣ ≃* (powMonoidHom (p ^ (e - f)) : (ZMod (p ^ e))ˣ →* (ZMod (p ^ e))ˣ).range :=
  (QuotientGroup.quotientKerEquivOfSurjective _ (ZMod.unitsMap_surjective (pow_dvd_pow p hfe))).symm
    |>.trans (QuotientGroup.quotientMulEquivOfEq (ker_unitsMap_eq_ker_powMonoidHom hp2 hf hfe))
    |>.trans (QuotientGroup.quotientKerEquivRange _)

/-- **The isomorphism `(ℤ/p ^ f)ˣ ≃* {x ^ p ^ (e - f)}` is induced by `x ↦ x ^ p ^ (e - f)`**: it
sends the class modulo `p ^ f` of a unit `x` modulo `p ^ e` to `x ^ p ^ (e - f)`. -/
lemma unitsPowRangeEquiv_unitsMap (hp2 : p ≠ 2) (hf : f ≠ 0) (hfe : f ≤ e) (x : (ZMod (p ^ e))ˣ) :
    (unitsPowRangeEquiv hp2 hf hfe (ZMod.unitsMap (pow_dvd_pow p hfe) x) : (ZMod (p ^ e))ˣ) =
    x ^ p ^ (e - f) := by
  have h1 : (QuotientGroup.quotientKerEquivOfSurjective _
      (ZMod.unitsMap_surjective (pow_dvd_pow p hfe))).symm (ZMod.unitsMap (pow_dvd_pow p hfe) x) =
      QuotientGroup.mk x :=
    (MulEquiv.symm_apply_eq _).mpr rfl
  rw [unitsPowRangeEquiv, MulEquiv.trans_apply, MulEquiv.trans_apply, h1]
  rfl

/-- **The isomorphism `(ℤ/p ^ f)ˣ ≃* {x ^ p ^ (e - f)}` is compatible with the Conrey labelling**
(LMFDB `character.dirichlet.conrey.conductor`): the Conrey character of the image of `y` modulo
`p ^ e` is the lift of `χ_{p ^ f}(y, ·)`. -/
lemma conreyCharacter_unitsPowRangeEquiv (hp2 : p ≠ 2) (hf : f ≠ 0) (hfe : f ≤ e)
    (y : (ZMod (p ^ f))ˣ) : conreyCharacter (p ^ e) (unitsPowRangeEquiv hp2 hf hfe y) =
    changeLevel (pow_dvd_pow p hfe) (conreyCharacter (p ^ f) y) := by
  rcases ZMod.unitsMap_surjective (pow_dvd_pow p hfe) y with ⟨x, rfl⟩
  rw [unitsPowRangeEquiv_unitsMap, conreyCharacter_pow_eq_changeLevel hp2 hf hfe]

lemma factorsThrough_conreyCharacter_prime_pow_iff (hp2 : p ≠ 2) (hfe : f ≤ e)
    (n : (ZMod (p ^ e))ˣ) :
    (conreyCharacter (p ^ e) n).FactorsThrough (p ^ f) ↔ n ^ (p ^ f).totient = 1 := by
  have hord : orderOf (ZMod.unitsMap (pow_dvd_pow p hfe)
      (ZMod.unitOfCoprime _ (conreyGenerator_coprime_pow e hp2))) = (p ^ f).totient := by
    rw [← orderOf_units, coe_unitsMap_unitOfCoprime_conreyGenerator hp2 hfe,
      orderOf_conreyGenerator Fact.out hp2]
  have hval : ∀ b : ℕ, conreyCharacter (p ^ e) n
      ↑(ZMod.unitOfCoprime _ (conreyGenerator_coprime_pow e hp2) ^ b) = 1 ↔ n ^ b = 1 :=
    fun b ↦ by
      rw [Units.val_pow_eq_pow_val, map_pow, ← MulChar.pow_apply_coe, ← map_pow,
        conreyCharacter_apply_conreyGenerator_eq_one_iff hp2]
  rw [factorsThrough_iff_ker_unitsMap (pow_dvd_pow p hfe)]
  refine ⟨fun h ↦ ?_, fun h x hx ↦ ?_⟩
  · have hx : ZMod.unitOfCoprime _ (conreyGenerator_coprime_pow e hp2) ^ (p ^ f).totient ∈
        (ZMod.unitsMap (pow_dvd_pow p hfe)).ker := by
      rw [MonoidHom.mem_ker, map_pow, ← hord, pow_orderOf_eq_one]
    exact (hval _).mp <| (MulChar.coe_toUnitHom _ _).symm.trans <| Units.val_eq_one.mpr (h hx)
  · rcases exists_unitOfCoprime_conreyGenerator_pow_eq hp2 x with ⟨b, rfl⟩
    rw [MonoidHom.mem_ker, map_pow, ← orderOf_dvd_iff_pow_eq_one, hord] at hx
    rcases hx with ⟨c, rfl⟩
    rw [MonoidHom.mem_ker, ← Units.val_eq_one, MulChar.coe_toUnitHom, hval, pow_mul, h, one_pow]

lemma conductor_conreyCharacter_prime_pow_of_orderOf (hp2 : p ≠ 2) {n : (ZMod (p ^ e))ˣ}
    (hn : n ≠ 1) (hf : orderOf (n ^ (p - 1)) = p ^ f) :
    (conreyCharacter (p ^ e) n).conductor = p ^ (f + 1) := by
  have hp : p.Prime := Fact.out
  have he : e ≠ 0 := by
    rintro rfl
    have : Subsingleton (ZMod (p ^ 0))ˣ := by
      rw [pow_zero]
      infer_instance
    exact hn (Subsingleton.elim n 1)
  have hfe : f + 1 ≤ e := by
    have hdvd : p ^ f ∣ p ^ (e - 1) := hf ▸ orderOf_dvd_of_pow_eq_one (by
      rw [← pow_mul, mul_comm, ← Nat.totient_prime_pow hp (Nat.pos_of_ne_zero he),
        ZMod.pow_totient])
    rw [Nat.pow_dvd_pow_iff_le_right hp.one_lt] at hdvd
    omega
  have htot : (p ^ (f + 1)).totient = (p - 1) * p ^ f := by
    rw [Nat.totient_prime_pow hp (by omega : 0 < f + 1), Nat.add_sub_cancel, mul_comm]
  have h1 : (conreyCharacter (p ^ e) n).conductor ∣ p ^ (f + 1) :=
    (mem_conductorSet_iff_conductor_dvd _ (pow_dvd_pow p hfe)).mp <|
      (factorsThrough_conreyCharacter_prime_pow_iff hp2 hfe n).mpr <| by
        rw [htot, pow_mul, ← hf, pow_orderOf_eq_one]
  have h2 : ¬(conreyCharacter (p ^ e) n).conductor ∣ p ^ f := fun h ↦ by
    have hχ : n ^ (p ^ f).totient = 1 :=
      (factorsThrough_conreyCharacter_prime_pow_iff hp2 (by omega) n).mp
        ((mem_conductorSet_iff_conductor_dvd _ (pow_dvd_pow p (by omega))).mpr h)
    rcases Nat.eq_zero_or_pos f with rfl | hf0
    · exact hn (by simpa using hχ)
    · rw [Nat.totient_prime_pow hp hf0, mul_comm, pow_mul, ← orderOf_dvd_iff_pow_eq_one, hf,
        Nat.pow_dvd_pow_iff_le_right hp.one_lt] at hχ
      omega
  rcases (Nat.dvd_prime_pow hp).mp h1 with ⟨j, hj, hcond⟩
  rw [hcond, Nat.pow_dvd_pow_iff_le_right hp.one_lt] at h2
  rw [hcond]
  congr 1
  omega

/-- **The conductor of a Conrey character modulo an odd prime power** (LMFDB
`character.dirichlet.conrey.conductor`): for an odd prime `p`, if `n ≢ 1 mod p ^ e` and
`n ^ (p - 1)` has order `p ^ (f - 1)` modulo `p ^ e`, with `1 ≤ f`, then the conductor of
`χ_{p ^ e}(n, ·)` is `p ^ f`. -/
lemma conductor_conreyCharacter_prime_pow (hp2 : p ≠ 2) {n : (ZMod (p ^ e))ˣ} (hn : n ≠ 1)
    (hf : 1 ≤ f) (hord : orderOf (n ^ (p - 1)) = p ^ (f - 1)) :
    (conreyCharacter (p ^ e) n).conductor = p ^ f := by
  rw [conductor_conreyCharacter_prime_pow_of_orderOf hp2 hn hord, Nat.sub_add_cancel hf]

/-! ### The prime `2` -/

lemma conreyCharacter_two_pow_unitFive_pow_eq_one_iff (x a c : ℕ) : conreyCharacter (2 ^ (e + 2))
    ((-1) ^ x * ZMod.unitFive ^ a) ↑(ZMod.unitFive ^ c : (ZMod (2 ^ (e + 2)))ˣ) = 1 ↔
    (ZMod.unitFive ^ a : (ZMod (2 ^ (e + 2)))ˣ) ^ c = 1 := by
  have h : exp (2 * π * I * (a * c) / 2 ^ e) = 1 ↔ 2 ^ e ∣ a * c := by
    exact_mod_cast exp_two_pi_mul_I_mul_div_eq_one_iff (k := a * c) (N := 2 ^ e) (by positivity)
  rw [conreyCharacter_prime_pow_apply, conreyLocal_two_apply (x := x) (y := 0) (a := a) (b := c)
    (coe_neg_one_pow_mul_unitFive_pow x a)
    (by rw [pow_zero, one_mul, Units.val_pow_eq_pow_val, ZMod.coe_unitFive])]
  simp only [Nat.cast_zero, mul_zero, zero_div, exp_zero, one_mul]
  rw [h, ← pow_mul, ← orderOf_dvd_iff_pow_eq_one, ZMod.orderOf_unitFive, Nat.add_sub_cancel]

lemma factorsThrough_conreyCharacter_two_pow_iff (x a : ℕ) (hf : 2 ≤ f) (hfe : f ≤ e + 2) :
    (conreyCharacter (2 ^ (e + 2)) ((-1) ^ x * ZMod.unitFive ^ a)).FactorsThrough (2 ^ f) ↔
    (ZMod.unitFive ^ a : (ZMod (2 ^ (e + 2)))ˣ) ^ 2 ^ (f - 2) = 1 := by
  rw [factorsThrough_iff_ker_unitsMap (pow_dvd_pow 2 hfe)]
  refine ⟨fun h ↦ ?_, fun h y hy ↦ ?_⟩
  · have hx : (ZMod.unitFive ^ 2 ^ (f - 2) : (ZMod (2 ^ (e + 2)))ˣ) ∈
        (ZMod.unitsMap (pow_dvd_pow 2 hfe)).ker := by
      rw [MonoidHom.mem_ker, map_pow, ZMod.unitsMap_unitFive, ← orderOf_dvd_iff_pow_eq_one,
        ZMod.orderOf_unitFive]
    exact (conreyCharacter_two_pow_unitFive_pow_eq_one_iff x a _).mp <|
      (MulChar.coe_toUnitHom _ _).symm.trans <| Units.val_eq_one.mpr (h hx)
  · rw [MonoidHom.mem_ker] at hy
    rcases exists_eq_unitFive_pow_of_unitsMap_eq_one hf hfe hy with ⟨b, rfl⟩
    rw [MonoidHom.mem_ker, ← Units.val_eq_one, MulChar.coe_toUnitHom,
      conreyCharacter_two_pow_unitFive_pow_eq_one_iff, pow_mul, h, one_pow]

lemma conductor_conreyCharacter_two_pow_of_orderOf {x a : ℕ}
    (hn : ((-1) ^ x * ZMod.unitFive ^ a : (ZMod (2 ^ (e + 2)))ˣ) ≠ 1)
    (hf : orderOf (ZMod.unitFive ^ a : (ZMod (2 ^ (e + 2)))ˣ) = 2 ^ f) :
    (conreyCharacter (2 ^ (e + 2)) ((-1) ^ x * ZMod.unitFive ^ a)).conductor = 2 ^ (f + 2) := by
  have hfe : f + 2 ≤ e + 2 := by
    have hdvd : 2 ^ f ∣ 2 ^ e := by
      rw [← hf, ← Nat.add_sub_cancel e 2, ← ZMod.orderOf_unitFive (e + 2)]
      exact orderOf_pow_dvd a
    rw [Nat.pow_dvd_pow_iff_le_right one_lt_two] at hdvd
    omega
  have h1 :
      (conreyCharacter (2 ^ (e + 2)) ((-1) ^ x * ZMod.unitFive ^ a)).conductor ∣ 2 ^ (f + 2) :=
    (mem_conductorSet_iff_conductor_dvd _ (pow_dvd_pow 2 hfe)).mp <|
      (factorsThrough_conreyCharacter_two_pow_iff x a (by omega) hfe).mpr <| by
        rw [Nat.add_sub_cancel, ← hf, pow_orderOf_eq_one]
  have h2 :
      ¬(conreyCharacter (2 ^ (e + 2)) ((-1) ^ x * ZMod.unitFive ^ a)).conductor ∣ 2 ^ (f + 1) := by
    intro h
    have hχ : (conreyCharacter (2 ^ (e + 2)) ((-1) ^ x * ZMod.unitFive ^ a)).FactorsThrough
        (2 ^ (f + 1)) :=
      (mem_conductorSet_iff_conductor_dvd _ (pow_dvd_pow 2 (by omega))).mpr h
    rcases Nat.eq_zero_or_pos f with rfl | hf0
    · exact hn ((conreyCharacter _).map_eq_one_iff.mp (eq_one_of_factorsThrough_two hχ))
    · rw [factorsThrough_conreyCharacter_two_pow_iff x a (by omega) (by omega),
        ← orderOf_dvd_iff_pow_eq_one, hf, Nat.pow_dvd_pow_iff_le_right one_lt_two] at hχ
      omega
  rcases (Nat.dvd_prime_pow Nat.prime_two).mp h1 with ⟨j, hj, hcond⟩
  rw [hcond, Nat.pow_dvd_pow_iff_le_right one_lt_two] at h2
  rw [hcond]
  congr 1
  omega

/-- **The conductor of a Conrey character modulo a power of two** (LMFDB
`character.dirichlet.conrey.conductor`): for `e ≥ 2`, if `n ≢ 1 mod 2 ^ e`, `ε ∈ {±1}` satisfies
`n ≡ ε mod 4` and `ε n` has order `2 ^ f` modulo `2 ^ e`, then the conductor of `χ_{2 ^ e}(n, ·)` is
`2 ^ (f + 2)`. -/
lemma conductor_conreyCharacter_two_pow (he : 2 ≤ e) {n ε : (ZMod (2 ^ e))ˣ} (hn : n ≠ 1)
    (hε : ε = 1 ∨ ε = -1)
    (hnε : ZMod.unitsMap (pow_dvd_pow 2 he) n = ZMod.unitsMap (pow_dvd_pow 2 he) ε)
    (hf : orderOf (ε * n) = 2 ^ f) : (conreyCharacter (2 ^ e) n).conductor = 2 ^ (f + 2) := by
  rcases Nat.exists_eq_add_of_le' he with ⟨e, rfl⟩
  rcases (⟨_, ZMod.val_lt _, _, eq_neg_one_pow_mul_unitFive_pow n⟩ :
    ∃ x < 2, ∃ a : ℕ, n = (-1) ^ x * ZMod.unitFive ^ a) with ⟨x, hx, a, rfl⟩
  have h5 : ZMod.unitsMap (pow_dvd_pow 2 he) (ZMod.unitFive : (ZMod (2 ^ (e + 2)))ˣ) = 1 := by
    rw [ZMod.unitsMap_unitFive, ZMod.unitFive_eq_one le_rfl]
  have hεn : ε * ((-1) ^ x * ZMod.unitFive ^ a) = ZMod.unitFive ^ a := by
    interval_cases x <;> rcases hε with rfl | rfl
    · rw [one_mul, pow_zero, one_mul]
    · rw [pow_zero, one_mul, map_pow, h5, one_pow, unitsMap_neg_one] at hnε
      exact absurd hnε (by decide)
    · rw [pow_one, map_mul, map_pow, h5, one_pow, mul_one, unitsMap_neg_one, map_one] at hnε
      exact absurd hnε (by decide)
    · rw [pow_one, neg_one_mul, neg_one_mul, neg_neg]
  rw [hεn] at hf
  exact conductor_conreyCharacter_two_pow_of_orderOf hn hf

/-- **The conductor of `χ_4(3, ·)` is `4`** (LMFDB `character.dirichlet.conrey.conductor`): for
`e = 2` and `n ≡ 3 mod 4`, the conductor of `χ_{2 ^ e}(n, ·)` is `4`. -/
lemma conductor_conreyCharacter_four {n : (ZMod (2 ^ 2))ˣ} (hn : (n : ZMod (2 ^ 2)) = 3) :
    (conreyCharacter (2 ^ 2) n).conductor = 4 := by
  have hn' : n = -1 := Units.ext <| hn.trans (by decide)
  subst hn'
  exact (conductor_conreyCharacter_two_pow le_rfl (f := 0) (by decide) (Or.inr rfl) rfl
    (by rw [neg_one_mul, neg_neg, orderOf_one, pow_zero])).trans (by norm_num)

end DirichletCharacter
