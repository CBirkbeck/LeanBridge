import LeanBridge.ForMathlib.NumberTheory.ModularForms.Eisenstein.SpanNewOld
import TauCeti.NumberTheory.ModularForms.EisensteinSeries.Bernoulli
import TauCeti.NumberTheory.ModularForms.HeckeSlash.BadPrime.Eigenvector
import TauCeti.NumberTheory.ModularForms.HeckeSlash.Nebentypus.Composite
import TauCeti.NumberTheory.ModularForms.HeckeSlash.Nebentypus.Eigenvector
import TauCeti.NumberTheory.ModularForms.HeckeSlash.Nebentypus.Prime.Recurrence

/-!
# Eisenstein newforms

An **Eisenstein newform** of level `N`, weight `k ≥ 1` and character `χ` (LMFDB
`cmf.eisenstein_newform`) is a form of the new Eisenstein subspace `E_k^new(N, χ)` (LMFDB
`cmf.eisenstein_newspace`, `ModularForm.eisensteinSpanNew`, the span of the new Eisenstein series)
that is an eigenform of all the Hecke operators `T_n`, `n ≥ 1`, normalised so that its first
Fourier coefficient is `a₁ = 1`. The Hecke operators are those of LMFDB `cmf.hecke_operator`, acting
on `M_k(N, χ)` by `a_m(T_n f) = ∑_{d ∣ (m, n)} χ(d) d^{k - 1} a_{mn/d²}(f)`: the action of the
element `HeckeRing.GL2.heckeTCompositeGamma0 N n` of the Hecke ring of `Γ₀(N)` on `M_k(N, χ)`
(`HeckeRing.GL2.heckeRingHomCharSpace`), whose coefficients `a_m`, `m ≥ 1`, are given by that
formula at the pin
(`HeckeRing.GL2.qExpansion_coeff_heckeRingHomCharSpace_heckeTCompositeGamma0_of_ne_zero`), and
these determine a form of nonzero weight. It is `U_n` when the primes dividing `n` divide `N`, and
at a prime `p` it is the operator `HeckeRing.GL2.heckeTNat k p` of `M_k(Γ₁(N))`.

The new series `E_k^{χ₁, χ₂}` of primitive characters `χ₁` modulo `N₁` and `χ₂` modulo `N₂` with
`N₁ N₂ = N` are Hecke eigenforms, `T_p E_k^{χ₁, χ₂} = (χ₁(p) + χ₂(p) p^{k - 1}) E_k^{χ₁, χ₂}` at
every prime `p`, `U_p` at the primes `p ∣ N` included (`ModularForm.heckeTNat_charIndexSeries`):
their positive coefficients are the twisted divisor sums `σ_{k-1}^{χ₁, χ₂}(n)`, which satisfy the
recurrence of the Hecke operators (`DirichletCharacter.twistedDivisorSum_prime_mul`), and their
constant term vanishes unless `χ₁ = 1` (or `χ₂ = 1` in weight `1`), where the recurrence holds at
`n = 0` too (`ModularForm.heckeTNat_eq_smul_of_forall_qExpansion_coeff`). So does the series
`E₂(z) - p E₂(p z)` of weight `2` and prime level `p`, whose coefficients are `-24` times the
twisted divisor sums of the trivial characters modulo `1` and `p`
(`ModularForm.heckeTNat_charIndexSeries_of_eq_one`); divided by `-24` it is
`E_2^{1, 1}(z) - p E_2^{1, 1}(p z)` (`ModularForm.normalizedCharIndexSeries_apply_of_eq_one`). An
eigenform of the `T_p` at the primes is an eigenform of all the `T_n`, the Hecke ring acting through
a ring homomorphism (`ModularForm.exists_heckeRingHomCharSpace_eq_smul`), and the eigenvalue of
`T_n` on an Eisenstein newform is its coefficient `aₙ`
(`ModularForm.EisensteinNewform.heckeRingHomCharSpace_eq_coeff_smul`). Each new series is
therefore, divided by its first coefficient, an Eisenstein newform
(`ModularForm.EisensteinNewform.ofCharIndex`); for `t = 1` it is the series itself
(`ModularForm.EisensteinNewform.toModularForm_ofCharIndex_of_t_eq_one`).

Conversely every Eisenstein newform is one of them
(`ModularForm.EisensteinNewform.exists_eq_ofCharIndex`): written in the linearly independent new
series of its character, it has a nonzero coefficient on one of them, whose eigenvalues at the
primes are then its own; two forms of `M_k(N, χ)` with the same eigenvalues and the same `a₁` have
the same coefficients `aₙ`, `n ≥ 1`, and a modular form of nonzero weight whose positive
coefficients vanish is zero (Tau Ceti's
`TauCeti.ModularForm.eq_zero_of_forall_pos_qExpansion_coeff_eq_zero`). So the Eisenstein newforms
are linearly independent (`ModularForm.EisensteinNewform.linearIndependent_toModularForm`), those
of character `χ` span `E_k^new(N, χ)` (`ModularForm.EisensteinNewform.span_toModularForm`), and
they are a basis of it (`ModularForm.EisensteinNewform.basis`,
`ModularForm.EisensteinNewform.coe_basis_apply`), as LMFDB `cmf.eisenstein_newform` states.

In weight `2` and trivial character, the new pairs `(χ₁, χ₂) ≠ (1, 1)` are the `(ψ, ψ⁻¹)` with
`cond(ψ)² = N` (`ModularForm.charIndex_two_one_iff`, `ModularForm.charIndexInv`), so that
`E_2^new(N, 1)` is spanned by the `E_2^{ψ, ψ⁻¹}` and, at a prime level `p`, by
`E₂(z) - p E₂(p z)` (`ModularForm.eisensteinSpanNew_two_one_eq_sup`), the corrected text of LMFDB
`cmf.eisenstein_newspace`.

In weight `k ≥ 3` LeanBridge also has `ModularForm.IsEisensteinNewform`, which asks for eigenforms
of the double-coset operators `T(1, n)` of `Γ₁(N)` (`HeckeRing.GL2.heckeTNat`) at every `n`. These
are the Hecke operators of the knowl at the primes and at the `n` whose prime factors divide `N`,
but not at the `n` divisible by the square of a prime `p ∤ N`. A form satisfying
`ModularForm.IsEisensteinNewform` is an Eisenstein newform
(`ModularForm.EisensteinNewform.ofIsEisensteinNewform`); the converse would need the operators
`T(1, n)` at those `n`, which are not computed at the pin.

## Main definitions

* `ModularForm.EisensteinNewform` (LMFDB `cmf.eisenstein_newform`): the Eisenstein newforms of
  level `N` and weight `k`, of every character.
* `ModularForm.normalizedCharIndexSeries`: the Eisenstein series of an index, divided by its first
  Fourier coefficient.
* `ModularForm.EisensteinNewform.ofCharIndex`: the Eisenstein newform of a new index.
* `ModularForm.EisensteinNewform.basis` (LMFDB `cmf.eisenstein_newform`): the basis of
  `E_k^new(N, χ)` made of the Eisenstein newforms of character `χ`.
* `ModularForm.EisensteinNewform.ofIsEisensteinNewform`: the Eisenstein newform of a form satisfying
  `ModularForm.IsEisensteinNewform`.
* `ModularForm.charIndexInv`: the index `(ψ, ψ⁻¹, 1)` of weight `2` and level `cond(ψ)²`.

## Main results

* `DirichletCharacter.twistedDivisorSum_prime_mul`: the Hecke recurrence of twisted divisor sums.
* `ModularForm.heckeTNat_eq_smul_of_forall_qExpansion_coeff`: twisted divisor sums as coefficients
  give a Hecke eigenform.
* `ModularForm.exists_heckeRingHomCharSpace_eq_smul`: an eigenform of the `T_p` at the primes is an
  eigenform of all the `T_n`.
* `ModularForm.heckeTNat_charIndexSeries`, `ModularForm.heckeTNat_charIndexSeries_of_eq_one` (LMFDB
  `cmf.eisenstein_newspace`): the new Eisenstein series are Hecke eigenforms.
* `ModularForm.normalizedCharIndexSeries_apply_of_eq_one`: the normalised `E₂(z) - p E₂(p z)` is
  `E_2^{1, 1}(z) - p E_2^{1, 1}(p z)`.
* `ModularForm.charIndex_two_one_iff`, `ModularForm.eisensteinSpanNew_two_one_eq_sup` (LMFDB
  `cmf.eisenstein_newspace`): the new space of weight `2` and trivial character.
* `ModularForm.EisensteinNewform.ext`: an Eisenstein newform is determined by its modular form.
* `ModularForm.EisensteinNewform.heckeRingHomCharSpace_eq_coeff_smul`: `T_n f = aₙ(f) f`.
* `ModularForm.EisensteinNewform.toModularForm_ofCharIndex_of_t_eq_one` (LMFDB
  `cmf.eisenstein_newspace`): the new series `E_k^{χ₁, χ₂}` are Eisenstein newforms.
* `ModularForm.EisensteinNewform.exists_eq_ofCharIndex`: every Eisenstein newform is a normalised
  new Eisenstein series.
* `ModularForm.EisensteinNewform.linearIndependent_toModularForm`,
  `ModularForm.EisensteinNewform.span_toModularForm`,
  `ModularForm.EisensteinNewform.coe_basis_apply` (LMFDB `cmf.eisenstein_newform`): the Eisenstein
  newforms are a basis of `E_k^new(N, χ)`.

## References

* [F. Diamond and J. Shurman, *A first course in modular forms*][diamondshurman2005],
  Sections 4.5–4.8 and 5.2–5.3.
-/

open Matrix SpecialLinearGroup UpperHalfPlane CongruenceSubgroup TauCeti EisensteinSeries HeckeRing
  GL2 Module

namespace DirichletCharacter

variable {u v : ℕ} (e : ℕ) (ψ : DirichletCharacter ℂ u) (φ : DirichletCharacter ℂ v) {p : ℕ}

lemma twistedDivisorSum_prime_pow_eq_sum (hp : p.Prime) (r : ℕ) : twistedDivisorSum e ψ φ (p ^ r) =
    ∑ j ∈ Finset.range (r + 1), ψ p ^ (r - j) * (φ p * p ^ e) ^ j := by
  rw [twistedDivisorSum_apply_prime_pow e ψ φ r hp]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_pow, ← pow_mul, mul_comm e j, mul_assoc]

lemma twistedDivisorSum_prime_pow_succ (hp : p.Prime) (r : ℕ) :
    twistedDivisorSum e ψ φ (p ^ (r + 1)) = ψ p * twistedDivisorSum e ψ φ (p ^ r) +
      (φ p * p ^ e) ^ (r + 1) := by
  rw [twistedDivisorSum_prime_pow_eq_sum e ψ φ hp, twistedDivisorSum_prime_pow_eq_sum e ψ φ hp,
    Finset.sum_range_succ, Nat.sub_self, pow_zero, one_mul, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Nat.sub_add_comm (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)), pow_succ]
  ring1

lemma twistedDivisorSum_prime_pow_add_two (hp : p.Prime) (r : ℕ) :
    twistedDivisorSum e ψ φ (p ^ (r + 2)) =
      (ψ p + φ p * p ^ e) * twistedDivisorSum e ψ φ (p ^ (r + 1)) -
        ψ p * φ p * p ^ e * twistedDivisorSum e ψ φ (p ^ r) := by
  have h₂ : twistedDivisorSum e ψ φ (p ^ (r + 2)) = ψ p * twistedDivisorSum e ψ φ (p ^ (r + 1)) +
      (φ p * p ^ e) ^ (r + 2) :=
    twistedDivisorSum_prime_pow_succ e ψ φ hp (r + 1)
  linear_combination h₂ - φ p * p ^ e * twistedDivisorSum_prime_pow_succ e ψ φ hp r

/-- **The Hecke recurrence of twisted divisor sums**: for a prime `p` and `m ≥ 1`,
`σ(p m) = (ψ(p) + φ(p) p^e) σ(m) - ψ(p) φ(p) p^e σ(m / p)`, the last term present only when
`p ∣ m`, for the twisted divisor sum `σ = σ_e^{ψ, φ}`. -/
lemma twistedDivisorSum_prime_mul (hp : p.Prime) {m : ℕ} (hm : m ≠ 0) :
    twistedDivisorSum e ψ φ (p * m) = (ψ p + φ p * p ^ e) * twistedDivisorSum e ψ φ m -
      if p ∣ m then ψ p * φ p * p ^ e * twistedDivisorSum e ψ φ (m / p) else 0 := by
  rcases Nat.exists_eq_pow_mul_and_not_dvd hm p hp.ne_one with ⟨r, n, hpn, rfl⟩
  have hmul (s : ℕ) : twistedDivisorSum e ψ φ (p ^ s * n) =
      twistedDivisorSum e ψ φ (p ^ s) * twistedDivisorSum e ψ φ n :=
    (isMultiplicative_twistedDivisorSum e ψ φ).map_mul_of_coprime
      ((hp.coprime_iff_not_dvd.mpr hpn).pow_left s)
  rw [← mul_assoc, ← pow_succ', hmul, hmul]
  rcases r with _ | r
  · simp only [zero_add, pow_one, pow_zero, one_mul, twistedDivisorSum_one, hpn, ite_false,
      sub_zero, twistedDivisorSum_apply_prime e ψ φ hp]
  · have hdiv : p ^ (r + 1) * n / p = p ^ r * n := by
      rw [pow_succ', mul_assoc, Nat.mul_div_cancel_left _ hp.pos]
    rw [ite_eq_left (dvd_mul_of_dvd_left (dvd_pow_self p r.succ_ne_zero) n), hdiv, hmul,
      twistedDivisorSum_prime_pow_add_two e ψ φ hp r]
    ring1

lemma twistedDivisorSum_one_one (hp : p.Prime) (n : ℕ) :
    twistedDivisorSum 1 (1 : DirichletCharacter ℂ 1) (1 : DirichletCharacter ℂ p) n =
      (ArithmeticFunction.sigma 1 n : ℂ) -
        if p ∣ n then p * (ArithmeticFunction.sigma 1 (n / p) : ℂ) else 0 := by
  have : Fact (1 < p) := ⟨hp.one_lt⟩
  have h₁ (d : ℕ) : (1 : DirichletCharacter ℂ 1) d = 1 := by
    rw [Subsingleton.elim (d : ZMod 1) 1, map_one]
  have hp₁ (d : ℕ) : (1 : DirichletCharacter ℂ p) d = if p ∣ d then 0 else 1 := by
    split_ifs with hd
    · rw [(ZMod.natCast_eq_zero_iff d p).mpr hd, MulChar.map_zero]
    · exact MulChar.one_apply ((ZMod.isUnit_iff_coprime d p).mpr
        (Nat.coprime_comm.mp (hp.coprime_iff_not_dvd.mpr hd)))
  have hdvd : ∑ d ∈ n.divisors, (if p ∣ d then (d : ℂ) else 0) =
      if p ∣ n then p * (ArithmeticFunction.sigma 1 (n / p) : ℂ) else 0 := by
    rw [← Finset.sum_filter]
    split_ifs with hpn
    · rw [ArithmeticFunction.sigma_one_apply, Nat.cast_sum, Finset.mul_sum]
      refine Finset.sum_nbij' (· / p) (p * ·) (fun d hd ↦ ?_) (fun d hd ↦ ?_) (fun d hd ↦ ?_)
        (fun d _ ↦ Nat.mul_div_cancel_left d hp.pos) (fun d hd ↦ ?_)
      · rcases Finset.mem_filter.mp hd with ⟨hdn, hpd⟩
        rcases Nat.mem_divisors.mp hdn with ⟨hdn, hn⟩
        exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_div hpd hdn,
          (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hpn) hp.pos).ne'⟩
      · rcases Nat.mem_divisors.mp hd with ⟨hdn, hn⟩
        refine Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨?_, ?_⟩, dvd_mul_right p d⟩
        · rw [← Nat.mul_div_cancel' hpn]
          exact mul_dvd_mul_left p hdn
        · rintro rfl
          exact hn (Nat.zero_div p)
      · exact Nat.mul_div_cancel' (Finset.mem_filter.mp hd).2
      · rw [← Nat.cast_mul, Nat.mul_div_cancel' (Finset.mem_filter.mp hd).2]
    · exact Finset.sum_eq_zero fun d hd ↦ absurd ((Finset.mem_filter.mp hd).2.trans
        (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd).1)) hpn
  rw [twistedDivisorSum_apply, ArithmeticFunction.sigma_one_apply, Nat.cast_sum, ← hdvd,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [h₁, hp₁, pow_one]
  split_ifs <;> ring1

end DirichletCharacter

namespace ModularForm

variable {N k : ℕ} {χ : (ZMod N)ˣ →* ℂˣ} (a : CharIndex N k)
    {F : ModularForm ((Gamma1 N).map (mapGL ℝ)) k} {p : ℕ} [NeZero p]

lemma eq_of_mem_modFormCharSpace_of_ne_zero {χ' : (ZMod N)ˣ →* ℂˣ} (hF : F ∈ modFormCharSpace k χ)
    (hF' : F ∈ modFormCharSpace k χ') (h0 : F ≠ 0) : χ = χ' :=
  MonoidHom.ext fun d ↦ Units.ext <| smul_left_injective ℂ h0 <|
    (diamondOp_apply_of_mem_modFormCharSpace k χ d hF).symm.trans
      (diamondOp_apply_of_mem_modFormCharSpace k χ' d hF')

lemma ofUnitHom_one_eq_one :
    (MulChar.ofUnitHom (1 : (ZMod N)ˣ →* ℂˣ) : DirichletCharacter ℂ N) = 1 :=
  MulChar.ext fun u ↦ by
    rw [MulChar.ofUnitHom_coe, MonoidHom.one_apply, Units.val_one, MulChar.one_apply_coe]

lemma ofUnitHom_nebentypus_apply (huv : a.u * a.v = N) {ℓ : ℕ} (hℓ : ℓ.Prime) :
    (MulChar.ofUnitHom a.nebentypus : DirichletCharacter ℂ N) ℓ = a.psi ℓ * a.phi ℓ := by
  rw [CharIndex.nebentypus_def, MulChar.ofUnitHom_eq, MulChar.toUnitHom_eq, Equiv.symm_apply_apply,
    MulChar.mul_apply]
  by_cases hℓN : ℓ.Coprime N
  · rw [DirichletCharacter.changeLevel_natCast_of_coprime a.u_dvd a.psi hℓN,
      DirichletCharacter.changeLevel_natCast_of_coprime a.v_dvd a.phi hℓN]
  · have hunit (M : ℕ) (hM : ℓ ∣ M) (χ' : DirichletCharacter ℂ M) : χ' ℓ = 0 :=
      χ'.map_nonunit fun h ↦ hℓ.coprime_iff_not_dvd.mp ((ZMod.isUnit_iff_coprime ℓ M).mp h) hM
    have hdvd : ℓ ∣ a.u * a.v := by
      rw [huv]
      exact hℓ.dvd_iff_not_coprime.mpr hℓN
    rw [hunit N (hℓ.dvd_iff_not_coprime.mpr hℓN), zero_mul]
    rcases hℓ.dvd_mul.mp hdvd with h | h
    · rw [hunit _ h, zero_mul]
    · rw [hunit _ h, mul_zero]

section

variable {m : ℕ} (ψ : DirichletCharacter ℂ m) (hψ : ψ.IsPrimitive) (hm : m * m = N)

/-- The index `(ψ, ψ⁻¹, 1)` of weight `2` and level `N = m²`, for a primitive character `ψ`
modulo `m`. -/
noncomputable def charIndexInv : CharIndex N 2 where
  u := m
  v := m
  t := 1
  psi := ψ
  phi := ψ⁻¹
  psi_primitive := hψ
  phi_primitive := hψ.inv
  parity := by
    rw [mul_comm, ← MulChar.mul_apply, MulChar.inv_mul, MulChar.one_apply isUnit_one.neg]
    norm_num
  level_dvd := by rw [one_mul, hm]

lemma charIndexInv_mem (hψ₁ : ψ ≠ 1) : charIndexInv ψ hψ hm ∈ {c : CharIndex N 2 | c.t = 1 ∧
    c.u * c.u = N ∧ c.psi ≠ 1 ∧ c.phi.changeLevel c.v_dvd = (c.psi.changeLevel c.u_dvd)⁻¹} :=
  ⟨rfl, hm, hψ₁, map_inv _ ψ⟩

end

variable [NeZero N] {x : modFormCharSpace k χ}

variable (χ) in
lemma eisensteinSpanNew_le_modFormCharSpace : eisensteinSpanNew k χ ≤ modFormCharSpace k χ :=
  (eisensteinSpanNew_le_eisensteinSpan χ).trans (eisensteinSpan_le_modFormCharSpace χ)

/-- **A coefficient recurrence of twisted divisor sums gives a Hecke eigenform**: a form `F` of
`M_k(N, χ)`, `k ≥ 1`, whose Fourier coefficients are `aₙ(F) = c σ_{k-1}^{ψ, φ}(n)` for `n ≥ 1`,
where `χ(ℓ) = ψ(ℓ) φ(ℓ)` at every prime `ℓ` and `a₀(F) (1 - ψ(ℓ)) (1 - φ(ℓ) ℓ^{k-1}) = 0`, is an
eigenform of `T_p` with eigenvalue `ψ(p) + φ(p) p^{k-1}` at every prime `p`, `U_p` at the primes
dividing `N` included. -/
lemma heckeTNat_eq_smul_of_forall_qExpansion_coeff {u v : ℕ} (ψ : DirichletCharacter ℂ u)
    (φ : DirichletCharacter ℂ v) (c : ℂ) (hk : k ≠ 0) (hF : F ∈ modFormCharSpace k χ)
    (hc : ∀ n, n ≠ 0 → (qExpansion 1 F).coeff n =
      c * DirichletCharacter.twistedDivisorSum (k - 1) ψ φ n)
    (hχ : ∀ ℓ : ℕ, ℓ.Prime → (MulChar.ofUnitHom χ : DirichletCharacter ℂ N) ℓ = ψ ℓ * φ ℓ)
    (h₀ : ∀ ℓ : ℕ, (qExpansion 1 F).coeff 0 * ((1 - ψ ℓ) * (1 - φ ℓ * ℓ ^ (k - 1))) = 0)
    (hp : p.Prime) : heckeTNat k p F = (ψ p + φ p * p ^ (k - 1)) • F := by
  have hpow : (p : ℂ) ^ ((k : ℤ) - 1) = (p : ℂ) ^ (k - 1) := by
    rw [← zpow_natCast, Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hk), Nat.cast_one]
  refine (heckeTNat_eq_smul_iff_forall_qExpansion_coeff_prime_mul_ofUnitHom hp hF _).mpr
    fun m ↦ ?_
  rw [hχ p hp, hpow]
  rcases eq_or_ne m 0 with rfl | hm
  · rw [mul_zero, ite_eq_left (dvd_zero p), Nat.zero_div]
    linear_combination h₀ p
  · rw [hc _ (mul_ne_zero hp.ne_zero hm), hc m hm, DirichletCharacter.twistedDivisorSum_prime_mul
      _ _ _ hp hm]
    split_ifs with hpm
    · rw [hc _ (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hm) hpm) hp.pos).ne']
      ring1
    · ring1

variable (x) in
lemma heckeRingHomCharSpace_heckeTGeneratorGamma0_eq_smul_iff (hp : p.Prime) (c : ℂ) :
    heckeRingHomCharSpace k χ (heckeTGeneratorGamma0 N p) x = c • x ↔
      heckeTNat k p (x : ModularForm ((Gamma1 N).map (mapGL ℝ)) k) = c • x := by
  rw [Subtype.ext_iff, coe_heckeRingHomCharSpace_heckeTGeneratorGamma0 k χ hp, Submodule.coe_smul]

/-- **An eigenform of the Hecke operators at the primes is an eigenform of all the Hecke
operators**: if the generator `T_p` of the Hecke ring of `Γ₀(N)` acts on `x ∈ M_k(N, χ)` by a
scalar at every prime `p`, then so does the operator `T_n` at every `n`, the Hecke ring acting
through a ring homomorphism, its elements `T_n` being products of the `T_{p^r}`, and these
polynomials in `T_p` and the scalar `p S_p`. -/
lemma exists_heckeRingHomCharSpace_eq_smul (h : ∀ p : ℕ, p.Prime →
    ∃ c : ℂ, heckeRingHomCharSpace k χ (heckeTGeneratorGamma0 N p) x = c • x) (n : ℕ) :
    ∃ c : ℂ, heckeRingHomCharSpace k χ (heckeTCompositeGamma0 N n) x = c • x := by
  have hone : ∃ c : ℂ, heckeRingHomCharSpace k χ 1 x = c • x :=
    ⟨1, by rw [map_one, one_apply_eq_self, one_smul]⟩
  have hmul (y z) (hy : ∃ c : ℂ, heckeRingHomCharSpace k χ y x = c • x)
      (hz : ∃ c : ℂ, heckeRingHomCharSpace k χ z x = c • x) :
      ∃ c : ℂ, heckeRingHomCharSpace k χ (y * z) x = c • x := by
    rcases hy with ⟨a, ha⟩
    rcases hz with ⟨b, hb⟩
    exact ⟨a * b, by rw [map_mul, mul_apply_eq_comp, hb, map_smul, ha, smul_smul, mul_comm]⟩
  induction n using Nat.recOnPosPrimePosCoprime with
  | prime_pow p r hp hr =>
    clear hr
    rw [heckeTCompositeGamma0_prime_pow N hp]
    by_cases hpN : p.Coprime N
    · induction r using Nat.twoStepInduction with
      | zero => rwa [heckeTGeneratorRecGamma0_zero]
      | one => rw [heckeTGeneratorRecGamma0_one]; exact h p hp
      | more r ih₀ ih₁ =>
        rcases ih₀ with ⟨a, ha⟩
        rcases ih₁ with ⟨b, hb⟩
        rcases h p hp with ⟨c, hc⟩
        refine ⟨c * b - (χ (ZMod.unitOfCoprime p hpN) : ℂ) * (p : ℂ) ^ ((k : ℤ) - 1) * a, ?_⟩
        rw [heckeRingHomCharSpace_heckeTGeneratorRecGamma0_succ_succ k χ hpN r]
        simp only [LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.smul_apply, ha, hb,
          map_smul, hc, smul_smul, sub_smul, mul_comm c b]
    · rw [heckeTGeneratorRecGamma0_eq_generator_pow_of_not_coprime N hpN]
      induction r with
      | zero => rwa [pow_zero]
      | succ r ih => rw [pow_succ]; exact hmul _ _ ih (h p hp)
  | zero => rwa [heckeTCompositeGamma0_zero]
  | one => rwa [heckeTCompositeGamma0_one]
  | coprime a b _ _ hab iha ihb =>
    rw [heckeTCompositeGamma0_mul_of_coprime N hab]
    exact hmul _ _ iha ihb

variable (N k) in
/-- An **Eisenstein newform** of level `N` and weight `k` (LMFDB `cmf.eisenstein_newform`): a form
`f` of the new Eisenstein subspace `E_k^new(N, χ)` (`ModularForm.eisensteinSpanNew`) of a character
`χ` that is an eigenform of all the Hecke operators `T_n`, `n ≥ 1`, of LMFDB `cmf.hecke_operator`
(Tau Ceti's `HeckeRing.GL2.heckeTCompositeGamma0 N n`, acting on `M_k(N, χ)`), normalised by
`a₁(f) = 1`. -/
structure EisensteinNewform where
  /-- The underlying modular form. -/
  toModularForm : ModularForm ((Gamma1 N).map (mapGL ℝ)) k
  /-- The character. -/
  χ : (ZMod N)ˣ →* ℂˣ
  /-- The form lies in the new Eisenstein subspace `E_k^new(N, χ)`. -/
  mem_eisensteinSpanNew : toModularForm ∈ eisensteinSpanNew k χ
  /-- The form is an eigenform of every Hecke operator `T_n`, `n ≥ 1`. -/
  isEigen : ∀ n : ℕ+, ∃ c : ℂ, heckeRingHomCharSpace k χ (heckeTCompositeGamma0 N n)
    ⟨toModularForm, eisensteinSpanNew_le_modFormCharSpace χ mem_eisensteinSpanNew⟩ =
      c • ⟨toModularForm, eisensteinSpanNew_le_modFormCharSpace χ mem_eisensteinSpanNew⟩
  /-- The form is normalised: its first Fourier coefficient is `1`. -/
  coeff_one : (qExpansion 1 toModularForm).coeff 1 = 1

namespace EisensteinNewform

variable (f : EisensteinNewform N k)

lemma mem_modFormCharSpace : f.toModularForm ∈ modFormCharSpace k f.χ :=
  eisensteinSpanNew_le_modFormCharSpace f.χ f.mem_eisensteinSpanNew

lemma toModularForm_ne_zero : f.toModularForm ≠ 0 := by
  intro h0
  have h1 : (qExpansion 1 f.toModularForm).coeff 1 = 1 := f.coeff_one
  rw [h0, FunLike.coe_zero, UpperHalfPlane.qExpansion_zero, map_zero] at h1
  exact zero_ne_one h1

variable {f} in
/-- **An Eisenstein newform is determined by its modular form**, which determines its character. -/
@[ext]
lemma ext {g : EisensteinNewform N k} (h : f.toModularForm = g.toModularForm) : f = g := by
  have hχ : f.χ = g.χ := eq_of_mem_modFormCharSpace_of_ne_zero f.mem_modFormCharSpace
    (h ▸ g.mem_modFormCharSpace) f.toModularForm_ne_zero
  rcases f with ⟨F, χ, _, _, _⟩
  rcases g with ⟨G, χ', _, _, _⟩
  dsimp only at h hχ
  subst h hχ
  rfl

lemma toModularForm_injective :
    Function.Injective (toModularForm : EisensteinNewform N k → ModularForm _ k) :=
  fun _ _ ↦ ext

/-- **The Hecke eigenvalues of an Eisenstein newform are its Fourier coefficients**:
`T_n f = aₙ(f) f` for every `n ≥ 1`. -/
lemma heckeRingHomCharSpace_eq_coeff_smul (n : ℕ+) : heckeRingHomCharSpace k f.χ
    (heckeTCompositeGamma0 N n) ⟨f.toModularForm, f.mem_modFormCharSpace⟩ =
      (qExpansion 1 f.toModularForm).coeff n • ⟨f.toModularForm, f.mem_modFormCharSpace⟩ := by
  rcases f.isEigen n with ⟨c, hc⟩
  rw [hc, ← qExpansion_coeff_one_heckeRingHomCharSpace_heckeTCompositeGamma0 n.ne_zero
    ⟨f.toModularForm, f.mem_modFormCharSpace⟩, hc, Submodule.coe_smul, FunLike.coe_smul,
    ModularForm.qExpansion_smul one_pos (one_mem_strictPeriods_Gamma1_map N), map_smul, smul_eq_mul,
    f.coeff_one, mul_one]

lemma heckeTNat_eq_coeff_smul (hp : p.Prime) :
    heckeTNat k p f.toModularForm = (qExpansion 1 f.toModularForm).coeff p • f.toModularForm := by
  have h : heckeRingHomCharSpace k f.χ (heckeTGeneratorGamma0 N p)
      ⟨f.toModularForm, f.mem_modFormCharSpace⟩ =
        (qExpansion 1 f.toModularForm).coeff p • ⟨f.toModularForm, f.mem_modFormCharSpace⟩ := by
    rw [← heckeTCompositeGamma0_prime N hp]
    exact f.heckeRingHomCharSpace_eq_coeff_smul ⟨p, hp.pos⟩
  rwa [heckeRingHomCharSpace_heckeTGeneratorGamma0_eq_smul_iff _ hp] at h

lemma weight_ne_zero (g : EisensteinNewform N k) : k ≠ 0 := by
  rintro rfl
  refine g.toModularForm_ne_zero ((Submodule.mem_bot ℂ).mp
    (Submodule.span_le.mpr ?_ g.mem_eisensteinSpanNew))
  rintro _ ⟨b, -, rfl⟩
  exact zero_mem _

end EisensteinNewform

lemma eq_div_of_heckeTNat_eq_smul (hp : p.Prime) {c : ℂ} (hc : heckeTNat k p F = c • F)
    (h1 : (qExpansion 1 F).coeff 1 ≠ 0) :
    c = (qExpansion 1 F).coeff p / (qExpansion 1 F).coeff 1 := by
  have h : (qExpansion 1 (heckeSlashGamma1ModularFormEnd k (diagCosetGamma1 N p) F)).coeff 1 =
      (qExpansion 1 F).coeff p :=
    qExpansion_coeff_one_heckeSlashGamma1ModularFormEnd_diagCosetGamma1 k hp F
  rw [← heckeTNat_def, hc, FunLike.coe_smul, ModularForm.qExpansion_smul one_pos
    (one_mem_strictPeriods_Gamma1_map N), map_smul, smul_eq_mul] at h
  rw [← h, mul_div_cancel_right₀ _ h1]

variable {n : ℕ}

lemma qExpansion_coeff_eq_zero_of_forall_heckeTNat (hF : F ∈ modFormCharSpace k χ)
    (h : ∀ p (hp : p.Prime), haveI : NeZero p := ⟨hp.ne_zero⟩
      ∃ c : ℂ, heckeTNat k p F = c • F) (h1 : (qExpansion 1 F).coeff 1 = 0) (hn : n ≠ 0) :
    (qExpansion 1 F).coeff n = 0 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases eq_or_ne n 1 with rfl | hn1
    · exact h1
    have hp : n.minFac.Prime := Nat.minFac_prime hn1
    have : NeZero n.minFac := ⟨hp.ne_zero⟩
    rcases h n.minFac hp with ⟨c, hc⟩
    have hm : n / n.minFac ≠ 0 :=
      (Nat.div_pos (Nat.minFac_le (Nat.pos_of_ne_zero hn)) hp.pos).ne'
    have hlt : n / n.minFac < n := Nat.div_lt_self (Nat.pos_of_ne_zero hn) hp.one_lt
    rw [← Nat.mul_div_cancel' (Nat.minFac_dvd n),
      (heckeTNat_eq_smul_iff_forall_qExpansion_coeff_prime_mul_ofUnitHom hp hF c).mp hc,
      ih _ hlt hm, mul_zero, zero_sub, neg_eq_zero]
    split_ifs with hdvd
    · rw [ih _ ((Nat.div_le_self _ _).trans_lt hlt)
        (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hm) hdvd) hp.pos).ne', mul_zero]
    · rfl

lemma qExpansion_charIndexSeries_coeff (hk : k ≠ 0) (ha : k = 2 → a.psi ≠ 1 ∨ a.phi ≠ 1)
    (hn : n ≠ 0) : (qExpansion 1 (charIndexSeries a)).coeff n = if a.t ∣ n then
      DirichletCharacter.twistedDivisorSum (k - 1) a.psi a.phi (n / a.t) else 0 := by
  rcases k with _ | _ | _ | k
  · exact absurd rfl hk
  · exact a.qExpansion_weightOneForm_coeff hn
  · exact a.qExpansion_weightTwoForm_coeff_of_ne_one (ha rfl) hn
  · exact a.qExpansion_form_coeff _ hn

lemma qExpansion_charIndexSeries_coeff_zero_mul (ℓ : ℕ) :
    (qExpansion 1 (charIndexSeries a)).coeff 0 * ((1 - a.psi ℓ) * (1 - a.phi ℓ * ℓ ^ (k - 1))) =
      0 := by
  by_cases hu : a.u = 1
  · have : Subsingleton (ZMod a.u) := ZMod.subsingleton_iff.mpr hu
    rw [Subsingleton.elim (ℓ : ZMod a.u) 1, map_one, sub_self, zero_mul, mul_zero]
  have : NeZero a.u := NeZero.of_dvd a.u_dvd
  have : NeZero a.v := NeZero.of_dvd a.v_dvd
  rcases k with _ | _ | _ | k
  · have h0 : charIndexSeries a = 0 := rfl
    rw [h0, FunLike.coe_zero, UpperHalfPlane.qExpansion_zero, map_zero, zero_mul]
  · by_cases hv : a.v = 1
    · have : Subsingleton (ZMod a.v) := ZMod.subsingleton_iff.mpr hv
      rw [Subsingleton.elim (ℓ : ZMod a.v) 1, map_one]
      simp
    · rw [charIndexSeries_one, CharIndex.weightOneForm_def,
        qExpansion_normalizedCharE1MFRaise_coeff_zero a.psi a.phi a.level_dvd
          (a.parity.trans (by norm_num)) a.phi_primitive, ite_eq_right hv, ite_eq_right hu]
      simp
  · have hpair : a.psi ≠ 1 ∨ a.phi ≠ 1 :=
      not_and_or.mp fun h ↦ hu (CharIndex.u_eq_one_of_psi_eq_one h.1)
    rw [charIndexSeries_two, CharIndex.weightTwoForm_of_ne_one a hpair,
      qExpansion_normalizedCharG2MFRaise_coeff_zero a.psi a.phi a.level_dvd hpair a.phi_primitive,
      ite_eq_right hu, zero_mul]
  · rw [charIndexSeries_add_three, CharIndex.form_def,
      qExpansion_normalizedCharEisensteinSeriesMFRaise_coeff_zero a.psi a.phi _ a.level_dvd a.parity
        a.phi_primitive, ite_eq_right hu, zero_mul]

/-- **The new Eisenstein series are Hecke eigenforms** (LMFDB `cmf.eisenstein_newspace`,
`cmf.eisenstein_newform`): for primitive characters `χ₁` modulo `N₁` and `χ₂` modulo `N₂` with
`N₁ N₂ = N` (an index with `t = 1`), the series `E_k^{χ₁, χ₂}` satisfies
`T_p E_k^{χ₁, χ₂} = (χ₁(p) + χ₂(p) p^{k - 1}) E_k^{χ₁, χ₂}` at every prime `p`, `U_p` at the primes
`p ∣ N` included. -/
lemma heckeTNat_charIndexSeries (ht : a.t = 1) (huv : a.u * a.v = N) (hk : k ≠ 0)
    (ha : k = 2 → a.psi ≠ 1 ∨ a.phi ≠ 1) (hp : p.Prime) :
    heckeTNat k p (charIndexSeries a) = (a.psi p + a.phi p * p ^ (k - 1)) • charIndexSeries a :=
  heckeTNat_eq_smul_of_forall_qExpansion_coeff a.psi a.phi 1 hk
    (charIndexSeries_mem_modFormCharSpace a) (fun n hn ↦ by
      rw [qExpansion_charIndexSeries_coeff a hk ha hn, ht, ite_eq_left (one_dvd n), Nat.div_one,
        one_mul]) (fun _ hℓ ↦ ofUnitHom_nebentypus_apply a huv hℓ)
    (qExpansion_charIndexSeries_coeff_zero_mul a) hp

variable (c : CharIndex N 2)

/-- **The series `E₂(z) - p E₂(p z)` is a Hecke eigenform** (LMFDB `cmf.eisenstein_newspace`): at a
prime level `p`, the weight-two series of the trivial pair `(1, 1, p)` satisfies
`T_ℓ (E₂ - p E₂(p ·)) = (1 + ℓ) (E₂ - p E₂(p ·))` at the primes `ℓ ≠ p`, and is fixed by `U_p`: its
eigenvalue at `ℓ` is `1 + 1_p(ℓ) ℓ`, for the trivial character `1_p` modulo `p`. -/
lemma heckeTNat_charIndexSeries_of_eq_one (hc : c.psi = 1 ∧ c.phi = 1) (ht : c.t = N) (hN : N.Prime)
    (hp : p.Prime) : heckeTNat 2 p (charIndexSeries c) =
      (1 + (1 : DirichletCharacter ℂ N) p * p) • charIndexSeries c := by
  have h₁ (d : ℕ) : (1 : DirichletCharacter ℂ 1) d = 1 := by
    rw [Subsingleton.elim (d : ZMod 1) 1, map_one]
  have hcoeff (n : ℕ) (hn : n ≠ 0) : (qExpansion 1 (charIndexSeries c)).coeff n = -24 *
      DirichletCharacter.twistedDivisorSum 1 (1 : DirichletCharacter ℂ 1)
        (1 : DirichletCharacter ℂ N) n := by
    rw [charIndexSeries_two, c.qExpansion_weightTwoForm_coeff_of_eq_one hc hn, ht,
      DirichletCharacter.twistedDivisorSum_one_one hN n]
  have hχ (ℓ : ℕ) : (MulChar.ofUnitHom c.nebentypus : DirichletCharacter ℂ N) ℓ =
      (1 : DirichletCharacter ℂ 1) ℓ * (1 : DirichletCharacter ℂ N) ℓ := by
    rw [CharIndex.nebentypus_eq_one c hc, ofUnitHom_one_eq_one, h₁, one_mul]
  have h₀ (ℓ : ℕ) : (qExpansion 1 (charIndexSeries c)).coeff 0 *
      ((1 - (1 : DirichletCharacter ℂ 1) ℓ) * (1 - (1 : DirichletCharacter ℂ N) ℓ * ℓ ^ 1)) =
        0 := by
    rw [h₁, sub_self, zero_mul, mul_zero]
  simpa using heckeTNat_eq_smul_of_forall_qExpansion_coeff _ _ (-24) two_ne_zero
    (charIndexSeries_mem_modFormCharSpace c) hcoeff (fun ℓ _ ↦ hχ ℓ) h₀ hp

lemma ne_one_of_charIndexSeries_ne_zero (ht : a.t = 1) (h0 : charIndexSeries a ≠ 0) :
    k = 2 → a.psi ≠ 1 ∨ a.phi ≠ 1 := by
  rintro rfl
  exact not_and_or.mp fun hpair ↦ h0 ((CharIndex.weightTwoForm_eq_zero_iff a).mpr
    ⟨hpair.1, hpair.2, ht⟩)

lemma k_ne_zero_of_charIndexSeries_ne_zero (h0 : charIndexSeries a ≠ 0) : k ≠ 0 := by
  rintro rfl
  exact h0 rfl

lemma exists_heckeTNat_charIndexSeries_eq_smul (ha : IsNewCharIndex a) (h0 : charIndexSeries a ≠ 0)
    (hp : p.Prime) : ∃ c : ℂ, heckeTNat k p (charIndexSeries a) = c • charIndexSeries a := by
  rcases ha with ⟨ht, huv⟩ | ⟨rfl, hpsi, hphi, ht, hN⟩
  · exact ⟨_, heckeTNat_charIndexSeries a ht huv (k_ne_zero_of_charIndexSeries_ne_zero a h0)
      (ne_one_of_charIndexSeries_ne_zero a ht h0) hp⟩
  · exact ⟨_, heckeTNat_charIndexSeries_of_eq_one a ⟨hpsi, hphi⟩ ht hN hp⟩

lemma qExpansion_charIndexSeries_coeff_one_ne_zero (ha : IsNewCharIndex a)
    (h0 : charIndexSeries a ≠ 0) : (qExpansion 1 (charIndexSeries a)).coeff 1 ≠ 0 := by
  rcases ha with ⟨ht, -⟩ | ⟨rfl, hpsi, hphi, ht, hN⟩
  · rw [qExpansion_charIndexSeries_coeff a (k_ne_zero_of_charIndexSeries_ne_zero a h0)
      (ne_one_of_charIndexSeries_ne_zero a ht h0) one_ne_zero, ht, ite_eq_left (one_dvd 1),
      Nat.div_one, DirichletCharacter.twistedDivisorSum_one]
    exact one_ne_zero
  · rw [charIndexSeries_two, a.qExpansion_weightTwoForm_coeff_of_eq_one ⟨hpsi, hphi⟩ one_ne_zero,
      ht, ite_eq_right hN.not_dvd_one]
    simp

/-- The **normalised Eisenstein series** of an index: its series divided by its first Fourier
coefficient. For a new index whose series is not zero this is the series itself, except for the
series `E₂(z) - p E₂(p z)` of the trivial pair at a prime level `p`, which is divided by `-24` and
becomes `E_2^{1, 1}(z) - p E_2^{1, 1}(p z)`. -/
noncomputable def normalizedCharIndexSeries : ModularForm ((Gamma1 N).map (mapGL ℝ)) k :=
  ((qExpansion 1 (charIndexSeries a)).coeff 1)⁻¹ • charIndexSeries a

lemma qExpansion_normalizedCharIndexSeries_coeff (n : ℕ) :
    (qExpansion 1 (normalizedCharIndexSeries a)).coeff n =
      ((qExpansion 1 (charIndexSeries a)).coeff 1)⁻¹ *
          (qExpansion 1 (charIndexSeries a)).coeff n := by
  rw [normalizedCharIndexSeries, FunLike.coe_smul, ModularForm.qExpansion_smul one_pos
    (one_mem_strictPeriods_Gamma1_map N), map_smul, smul_eq_mul]

lemma normalizedCharIndexSeries_mem_eisensteinSpanNew (ha : IsNewCharIndex a) :
    normalizedCharIndexSeries a ∈ eisensteinSpanNew k a.nebentypus :=
  Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, ⟨rfl, ha⟩, rfl⟩)

lemma normalizedCharIndexSeries_of_t_eq_one (ht : a.t = 1) (h0 : charIndexSeries a ≠ 0) :
    normalizedCharIndexSeries a = charIndexSeries a := by
  rw [normalizedCharIndexSeries, qExpansion_charIndexSeries_coeff a
    (k_ne_zero_of_charIndexSeries_ne_zero a h0) (ne_one_of_charIndexSeries_ne_zero a ht h0)
    one_ne_zero, ht, ite_eq_left (one_dvd 1), Nat.div_one, DirichletCharacter.twistedDivisorSum_one,
    inv_one, one_smul]

/-- **The normalised series `E₂(z) - p E₂(p z)` is `E_2^{1, 1}(z) - p E_2^{1, 1}(p z)`** (LMFDB
`cmf.eisenstein_newspace`): at a prime level `p`, the series of the trivial pair `(1, 1, p)` in
weight `2`, divided by its first coefficient `-24`, is `E_2^{1, 1}(z) - p E_2^{1, 1}(p z)` for the
LMFDB's series `E_2^{1, 1}` (`EisensteinSeries.charEisensteinSeries`) of the characters modulo
`1`. -/
lemma normalizedCharIndexSeries_apply_of_eq_one (hc : c.psi = 1 ∧ c.phi = 1) (ht : c.t = N)
    (hN : N.Prime) (ψ φ : DirichletCharacter ℂ 1) (z : ℍ) :
    haveI : NeZero c.t := NeZero.of_dvd c.t_dvd
    normalizedCharIndexSeries c z = charEisensteinSeries 2 ψ φ z -
      c.t * charEisensteinSeries 2 ψ φ (scaleGL c.t • z) := by
  have h1 : (qExpansion 1 (charIndexSeries c)).coeff 1 = -24 := by
    rw [charIndexSeries_two, c.qExpansion_weightTwoForm_coeff_of_eq_one hc one_ne_zero, ht,
      ite_eq_right hN.not_dvd_one]
    simp
  rw [normalizedCharIndexSeries, FunLike.coe_smul, Pi.smul_apply, h1,
    charIndexSeries_apply_eq_charEisensteinSeries_one c z hc ψ φ, smul_eq_mul,
    inv_mul_cancel_left₀ (by norm_num)]

/-- **The pairs of weight `2` and trivial character in `E_2^new(N, 1)` are the `(ψ, ψ⁻¹)`**
(LMFDB `cmf.eisenstein_newspace`, corrected text): an index `(χ₁, χ₂, 1)` of trivial nebentypus
with `N₁ N₂ = N` and `(χ₁, χ₂) ≠ (1, 1)` is one with `N₁ = N₂ = m`, `m² = N`, `χ₁ ≠ 1` and
`χ₂ = χ₁⁻¹` (compared at the level `N`), and conversely. Every primitive `ψ ≠ 1` of modulus `m`
with `m² = N` occurs, as `charIndexInv ψ`. -/
lemma charIndex_two_one_iff : c.nebentypus = 1 ∧ c.t = 1 ∧ c.u * c.v = N ∧ (c.psi ≠ 1 ∨ c.phi ≠ 1) ↔
    c.t = 1 ∧ c.u * c.u = N ∧ c.psi ≠ 1 ∧ c.phi.changeLevel c.v_dvd =
      (c.psi.changeLevel c.u_dvd)⁻¹ := by
  have hvu (h : c.phi.changeLevel c.v_dvd = (c.psi.changeLevel c.u_dvd)⁻¹) : c.v = c.u := by
    have h' : (c.phi.changeLevel c.v_dvd).conductor = ((c.psi.changeLevel c.u_dvd)⁻¹).conductor :=
      congrArg DirichletCharacter.conductor h
    rwa [DirichletCharacter.conductor_inv, DirichletCharacter.conductor_changeLevel,
      DirichletCharacter.conductor_changeLevel, c.phi_primitive, c.psi_primitive] at h'
  constructor
  · rintro ⟨hχ, ht, hN, hne⟩
    have h1 : c.psi.changeLevel c.u_dvd * c.phi.changeLevel c.v_dvd = 1 := by
      rw [← ofUnitHom_one_eq_one, ← hχ, CharIndex.nebentypus_def, MulChar.ofUnitHom_eq,
        MulChar.toUnitHom_eq, Equiv.symm_apply_apply]
    have hinv : c.phi.changeLevel c.v_dvd = (c.psi.changeLevel c.u_dvd)⁻¹ :=
      eq_inv_of_mul_eq_one_right h1
    refine ⟨ht, by rwa [hvu hinv] at hN, fun hψ ↦ ?_, hinv⟩
    rw [hψ, map_one, inv_one] at hinv
    exact hne.elim (· hψ) (· (DirichletCharacter.changeLevel_injective c.v_dvd
      (hinv.trans (map_one _).symm)))
  · rintro ⟨ht, hN, hψ, hinv⟩
    refine ⟨?_, ht, by rwa [hvu hinv], .inl hψ⟩
    rw [CharIndex.nebentypus_def, hinv, mul_inv_cancel]
    ext u
    simp

/-- **The new Eisenstein subspace of weight `2` and trivial character** (LMFDB
`cmf.eisenstein_newspace`, the corrected exception): `E_2^new(N, 1)` is spanned by the series
`E_2^{ψ, ψ⁻¹}` of the primitive characters `ψ ≠ 1` of modulus `m` with `m² = N`, together with
`E₂(z) - p E₂(p z)` when `N = p` is prime (LeanBridge's
`ModularForm.eisensteinFormsNewWeightTwo`). -/
lemma eisensteinSpanNew_two_one_eq_sup : eisensteinSpanNew 2 (1 : (ZMod N)ˣ →* ℂˣ) =
    Submodule.span ℂ (charIndexSeries '' {c : CharIndex N 2 | c.t = 1 ∧ c.u * c.u = N ∧ c.psi ≠ 1 ∧
      c.phi.changeLevel c.v_dvd = (c.psi.changeLevel c.u_dvd)⁻¹}) ⊔
        eisensteinFormsNewWeightTwo N := by
  rw [eisensteinSpanNew_two_one]
  congr 3
  ext c
  exact charIndex_two_one_iff c

namespace EisensteinNewform

/-- The **Eisenstein newform of a new index** `(ψ, φ, t)` whose series is not zero: its normalised
Eisenstein series (`normalizedCharIndexSeries`), of character the nebentypus of the index. -/
noncomputable def ofCharIndex (ha : IsNewCharIndex a) (h0 : charIndexSeries a ≠ 0) :
    EisensteinNewform N k where
  toModularForm := normalizedCharIndexSeries a
  χ := a.nebentypus
  mem_eisensteinSpanNew := normalizedCharIndexSeries_mem_eisensteinSpanNew a ha
  isEigen n := exists_heckeRingHomCharSpace_eq_smul (fun p hp ↦ by
    have : NeZero p := ⟨hp.ne_zero⟩
    rcases exists_heckeTNat_charIndexSeries_eq_smul a ha h0 hp with ⟨c, hc⟩
    refine ⟨c, (heckeRingHomCharSpace_heckeTGeneratorGamma0_eq_smul_iff _ hp c).mpr ?_⟩
    dsimp only
    rw [normalizedCharIndexSeries, map_smul, hc, smul_comm]) n
  coeff_one := by
    rw [qExpansion_normalizedCharIndexSeries_coeff,
      inv_mul_cancel₀ (qExpansion_charIndexSeries_coeff_one_ne_zero a ha h0)]

variable (ha : IsNewCharIndex a) (h0 : charIndexSeries a ≠ 0)

@[simp]
lemma toModularForm_ofCharIndex :
    (ofCharIndex a ha h0).toModularForm = normalizedCharIndexSeries a :=
  rfl

@[simp]
lemma χ_ofCharIndex : (ofCharIndex a ha h0).χ = a.nebentypus :=
  rfl

/-- **The new Eisenstein series `E_k^{χ₁, χ₂}` are Eisenstein newforms** (LMFDB
`cmf.eisenstein_newspace`, `cmf.eisenstein_newform`): for a new index `(χ₁, χ₂, 1)` with
`N₁ N₂ = N` whose series is not zero, the Eisenstein newform `ofCharIndex` is the series itself. -/
lemma toModularForm_ofCharIndex_of_t_eq_one (ht : a.t = 1) :
    (ofCharIndex a ha h0).toModularForm = charIndexSeries a :=
  normalizedCharIndexSeries_of_t_eq_one a ht h0

end EisensteinNewform

lemma linearIndepOn_id_range_charIndexSeries (hk : k ≠ 0) :
    LinearIndepOn ℂ id (Set.range (charIndexSeries : CharIndex N k → _) \ {0}) := by
  rcases k with _ | _ | _ | k
  · exact absurd rfl hk
  · rcases Finite.exists_equiv_fin (CharIndex N 1) with ⟨n, ⟨ι⟩⟩
    let R : Set (CharIndex N 1) := {b | ι b < ι b.swap}
    have hR : ∀ b ∈ R, b.swap ∉ R := fun b hb hbs ↦
      lt_asymm (hb : ι b < ι b.swap) (by simpa [R] using hbs)
    refine (CharIndex.linearIndepOn_weightOneForm hR).id_image.mono ?_
    rintro _ ⟨⟨b, rfl⟩, -⟩
    rcases lt_or_gt_of_ne (ι.injective.ne (b.swap_ne_self odd_one).symm) with h | h
    · exact ⟨b, h, rfl⟩
    · exact ⟨b.swap, by simpa [R] using h, b.weightOneForm_swap⟩
  · refine CharIndex.linearIndepOn_weightTwoForm.id_image.mono ?_
    rintro _ ⟨⟨b, rfl⟩, h0⟩
    exact ⟨b, h0, rfl⟩
  · exact (CharIndex.linearIndependent_form (by omega)).linearIndepOn_id.mono Set.sdiff_subset

namespace EisensteinNewform

variable (f : EisensteinNewform N k)

/-- **Every Eisenstein newform is a normalised new Eisenstein series**: it is the Eisenstein
newform `ofCharIndex b` of a new index `b`. Written in the linearly independent new series of its
character, it has a nonzero coefficient on one of them, whose Hecke eigenvalues at the primes are
then its own; the two forms have the same first coefficient `1`, hence the same coefficients `aₙ`,
`n ≥ 1`, and they are equal, a modular form of nonzero weight with vanishing positive coefficients
being zero. -/
lemma exists_eq_ofCharIndex : ∃ (b : CharIndex N k) (hb : IsNewCharIndex b)
    (h0 : charIndexSeries b ≠ 0), f = ofCharIndex b hb h0 := by
  classical
  let S : Set (ModularForm ((Gamma1 N).map (mapGL ℝ)) k) :=
    charIndexSeries '' {b | b.nebentypus = f.χ ∧ IsNewCharIndex b} \ {0}
  have hS : LinearIndepOn ℂ id S := (linearIndepOn_id_range_charIndexSeries f.weight_ne_zero).mono
    (Set.sdiff_subset_sdiff_left (Set.image_subset_range _ _))
  let _ : Fintype S := ((Set.toFinite _).image _).sdiff.fintype
  have hmem : f.toModularForm ∈
      Submodule.span ℂ (Set.range ((↑) : S → ModularForm ((Gamma1 N).map (mapGL ℝ)) k)) := by
    rw [Subtype.range_coe, Submodule.span_sdiff_singleton_zero]
    exact f.mem_eisensteinSpanNew
  rcases (Submodule.mem_span_range_iff_exists_fun ℂ).mp hmem with ⟨c, hc⟩
  have hser (s : S) : ∃ (b : CharIndex N k) (hb : IsNewCharIndex b) (h0 : charIndexSeries b ≠ 0),
      b.nebentypus = f.χ ∧ charIndexSeries b = s.1 := by
    rcases s with ⟨_, ⟨b, ⟨hχ, hb⟩, rfl⟩, h0⟩
    exact ⟨b, hb, h0, hχ, rfl⟩
  have heig (s : S) {p : ℕ} [NeZero p] (hp : p.Prime) :
      heckeTNat k p s.1 = ((qExpansion 1 s.1).coeff p / (qExpansion 1 s.1).coeff 1) • s.1 := by
    rcases hser s with ⟨b, hb, h0, -, hs⟩
    rcases exists_heckeTNat_charIndexSeries_eq_smul b hb h0 hp with ⟨d, hd⟩
    rw [← hs, hd, eq_div_of_heckeTNat_eq_smul hp hd
      (qExpansion_charIndexSeries_coeff_one_ne_zero b hb h0)]
  have hcoef (s : S) {p : ℕ} [NeZero p] (hp : p.Prime) : c s * ((qExpansion 1 s.1).coeff p /
      (qExpansion 1 s.1).coeff 1 - (qExpansion 1 f.toModularForm).coeff p) = 0 := by
    have hT : heckeTNat k p (∑ i, c i • i.1) =
        (qExpansion 1 f.toModularForm).coeff p • ∑ i, c i • i.1 := by
      rw [hc]
      exact f.heckeTNat_eq_coeff_smul hp
    rw [map_sum, Finset.smul_sum, ← sub_eq_zero, ← Finset.sum_sub_distrib] at hT
    refine Fintype.linearIndependent_iff.mp hS (fun i ↦ c i * ((qExpansion 1 i.1).coeff p /
      (qExpansion 1 i.1).coeff 1 - (qExpansion 1 f.toModularForm).coeff p)) ?_ s
    rw [← hT]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, heig i hp, smul_smul, smul_smul, ← sub_smul, id]
    congr 1
    ring1
  have hne : ∃ s, c s ≠ 0 := by
    by_contra! hzero
    exact f.toModularForm_ne_zero (by rw [← hc]; simp [hzero])
  rcases hne with ⟨s, hs⟩
  rcases hser s with ⟨b, hb, h0, hχ, hbs⟩
  refine ⟨b, hb, h0, ext ?_⟩
  have hcoeff (p : ℕ) [NeZero p] (hp : p.Prime) :
      (qExpansion 1 (ofCharIndex b hb h0).toModularForm).coeff p =
        (qExpansion 1 f.toModularForm).coeff p := by
    rw [toModularForm_ofCharIndex, qExpansion_normalizedCharIndexSeries_coeff, hbs, inv_mul_eq_div,
      ← sub_eq_zero]
    exact (mul_eq_zero.mp (hcoef s hp)).resolve_left hs
  refine sub_eq_zero.mp (ModularForm.eq_zero_of_forall_pos_qExpansion_coeff_eq_zero one_pos
    (one_mem_strictPeriods_Gamma1_map N) (Nat.cast_ne_zero.mpr f.weight_ne_zero) fun n hn ↦
      qExpansion_coeff_eq_zero_of_forall_heckeTNat (sub_mem f.mem_modFormCharSpace ?_)
        (fun p hp ↦ ?_) ?_ hn.ne')
  · rw [← hχ]
    exact (ofCharIndex b hb h0).mem_modFormCharSpace
  · have : NeZero p := ⟨hp.ne_zero⟩
    refine ⟨(qExpansion 1 f.toModularForm).coeff p, ?_⟩
    rw [map_sub, f.heckeTNat_eq_coeff_smul hp, (ofCharIndex b hb h0).heckeTNat_eq_coeff_smul hp,
      hcoeff p hp, smul_sub]
  · rw [FunLike.coe_sub, ModularForm.qExpansion_sub one_pos (one_mem_strictPeriods_Gamma1_map N),
      map_sub, f.coeff_one, (ofCharIndex b hb h0).coeff_one, sub_self]

/-- **The Eisenstein newforms are linearly independent** (LMFDB `cmf.eisenstein_newform`): those of
all characters, of a given level and weight. -/
lemma linearIndependent_toModularForm : LinearIndependent ℂ
    (toModularForm : EisensteinNewform N k → ModularForm ((Gamma1 N).map (mapGL ℝ)) k) := by
  rcases eq_or_ne k 0 with rfl | hk
  · have : IsEmpty (EisensteinNewform N 0) := ⟨fun g ↦ g.weight_ne_zero rfl⟩
    exact linearIndependent_empty_type
  let S : Set (ModularForm ((Gamma1 N).map (mapGL ℝ)) k) :=
    charIndexSeries '' {b | IsNewCharIndex b} \ {0}
  have hS : LinearIndepOn ℂ id S := (linearIndepOn_id_range_charIndexSeries hk).mono
    (Set.sdiff_subset_sdiff_left (Set.image_subset_range _ _))
  have h1 (s : S) : (qExpansion 1 s.1).coeff 1 ≠ 0 := by
    rcases s with ⟨_, ⟨b, hb, rfl⟩, h0⟩
    exact qExpansion_charIndexSeries_coeff_one_ne_zero b hb h0
  have hS' : LinearIndepOn ℂ (fun s : ModularForm ((Gamma1 N).map (mapGL ℝ)) k ↦
      ((qExpansion 1 s).coeff 1)⁻¹ • s) S :=
    LinearIndependent.units_smul hS fun s ↦ Units.mk0 _ (inv_ne_zero (h1 s))
  refine (linearIndepOn_id_range_iff toModularForm_injective).mp (hS'.id_image.mono ?_)
  rintro _ ⟨g, rfl⟩
  rcases g.exists_eq_ofCharIndex with ⟨b, hb, h0, rfl⟩
  exact ⟨charIndexSeries b, ⟨⟨b, hb, rfl⟩, h0⟩, rfl⟩

variable (χ) in
/-- **The Eisenstein newforms of character `χ` span the new Eisenstein subspace** `E_k^new(N, χ)`
(LMFDB `cmf.eisenstein_newform`): each new series is a multiple of an Eisenstein newform. -/
lemma span_toModularForm :
    Submodule.span ℂ (toModularForm '' {g : EisensteinNewform N k | g.χ = χ}) =
      eisensteinSpanNew k χ := by
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · rintro _ ⟨g, rfl, rfl⟩
    exact g.mem_eisensteinSpanNew
  · rintro _ ⟨b, ⟨rfl, hb⟩, rfl⟩
    by_cases h0 : charIndexSeries b = 0
    · rw [SetLike.mem_coe, h0]
      exact zero_mem _
    · have hser : charIndexSeries b = (qExpansion 1 (charIndexSeries b)).coeff 1 •
          (ofCharIndex b hb h0).toModularForm := by
        rw [toModularForm_ofCharIndex, normalizedCharIndexSeries, smul_smul,
          mul_inv_cancel₀ (qExpansion_charIndexSeries_coeff_one_ne_zero b hb h0), one_smul]
      rw [SetLike.mem_coe, hser]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl, rfl⟩)

variable (χ) in
/-- The **basis of the new Eisenstein subspace** `E_k^new(N, χ)` made of the Eisenstein newforms of
character `χ` (LMFDB `cmf.eisenstein_newform`). -/
noncomputable def basis : Basis {g : EisensteinNewform N k // g.χ = χ} ℂ (eisensteinSpanNew k χ) :=
  (Basis.span (linearIndependent_toModularForm.comp Subtype.val Subtype.val_injective)).map
    (LinearEquiv.ofEq _ _ (by rw [Set.range_comp, Subtype.range_coe_subtype, span_toModularForm]))

variable (χ) in
/-- **The Eisenstein newforms are a basis of the new Eisenstein subspace** (LMFDB
`cmf.eisenstein_newform`): the basis `basis χ` of `E_k^new(N, χ)` is made of the Eisenstein newforms
of character `χ`. -/
lemma coe_basis_apply (g : {g : EisensteinNewform N k // g.χ = χ}) :
    (basis χ g : ModularForm ((Gamma1 N).map (mapGL ℝ)) k) = g.1.toModularForm := by
  simp only [basis, Basis.map_apply, LinearEquiv.coe_ofEq_apply, Basis.span_apply,
    Function.comp_apply]

/-- **A form satisfying LeanBridge's `ModularForm.IsEisensteinNewform` is an Eisenstein newform**,
in weight `k ≥ 3`: it lies in `E_k^new(N, χ)`, is normalised, and is an eigenform of the operators
`T(1, p)`, which are the Hecke operators `T_p` at the primes, hence of all the `T_n`. -/
noncomputable def ofIsEisensteinNewform {G : ModularForm ((Gamma1 N).map (mapGL ℝ)) (k + 3)}
    (hG : IsEisensteinNewform (k + 3) χ (by simp) G) : EisensteinNewform N (k + 3) where
  toModularForm := G
  χ := χ
  mem_eisensteinSpanNew := (eisensteinSpanNew_eq_eisensteinFormsNew χ).ge hG.1
  isEigen n := exists_heckeRingHomCharSpace_eq_smul (fun p hp ↦ by
    have : NeZero p := ⟨hp.ne_zero⟩
    rcases hG.2.1 p with ⟨c, hc⟩
    exact ⟨c, (heckeRingHomCharSpace_heckeTGeneratorGamma0_eq_smul_iff _ hp c).mpr hc⟩) n
  coeff_one := hG.2.2

end EisensteinNewform

end ModularForm
