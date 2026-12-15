import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Maass.NewformParity
import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Maass.UpOperatorEigenvalue
import LeanBridge.ForMathlib.NumberTheory.LFunction.Basic
import TauCeti.NumberTheory.LSeries.EulerProduct

/-!
# The Euler product of an even or odd Maass newform

Let `F` be a Maass newform of weight `0` on `Γ₀(N)`, `N ≠ 0`, with trivial character
(`UpperHalfPlane.IsMaassNewform`), with a cosine or a sine expansion with coefficients `c(n)`, as
every even or odd cusp newform has. Then, for every prime `p` and every `n ≥ 1`,

* `c(pn) c(1) = c(p) c(n)` if `p ∣ N`, by the eigenvalue of the operator `U_p`
  (`UpperHalfPlane.IsMaassNewform.smul_maassUpOperator_eq_of_cosine` and the sine version);
* `(c(pn) + c(n/p)) c(1) = c(p) c(n)` if `p ∤ N`, where `c(n/p) = 0` if `p ∤ n`.

So if `c(1) = 1`, the coefficients are multiplicative, and the Dirichlet series `∑ c(n) n^{-s}`, as
far as it converges absolutely, is the Euler product of degree `2` with the factors
`1 - c(p) p^{-s} + p^{-2s}` at the primes `p ∤ N` and `1 - c(p) p^{-s}` at the primes `p ∣ N`.

Let `G` be a second such newform, perhaps of the other parity, with the Hecke eigenvalues of `F` at
the primes `p ∤ N` and with coefficients `c'(n)`, `c'(1) = 1`. The two Dirichlet series then have
the same Euler factors at the primes `p ∤ N`, so that
`(∑ c(n) n^{-s}) ∏_{p ∣ N} (1 - c(p) p^{-s}) = (∑ c'(n) n^{-s}) ∏_{p ∣ N} (1 - c'(p) p^{-s})`. This
applies to the even and odd parts of a cusp newform, if both are nonzero.

In all statements the Dirichlet coefficients are `fun n : ℕ ↦ c n.toPNat'`, as in
`UpperHalfPlane.maassLFunction`.

## Main definitions

* `UpperHalfPlane.maassEulerPolynomial`: the Euler factor `1 - c(p) X + X²` for `p ∤ N`, and
  `1 - c(p) X` for `p ∣ N`.

## Main results

* `UpperHalfPlane.mul_eq_of_coprime_of_forall_prime`: a recursion of degree two at every prime
  implies multiplicativity.
* `UpperHalfPlane.IsMaassNewform.coeff_mul_mul_coeff_one_of_dvd`,
  `UpperHalfPlane.IsMaassNewform.coeff_mul_add_mul_coeff_one_of_not_dvd`: the relations at the
  primes `p ∣ N` and `p ∤ N`.
* `UpperHalfPlane.IsMaassNewform.coeff_prime_mul`,
  `UpperHalfPlane.IsMaassNewform.coeff_prime_pow_add_two`: the relations of the normalised
  coefficients at every prime, and at its powers.
* `UpperHalfPlane.IsMaassNewform.coeff_mul_of_coprime`: the normalised coefficients are
  multiplicative.
* `UpperHalfPlane.natDegree_maassEulerPolynomial_eq_two_iff`: the Euler factor at `p` has degree `2`
  exactly when `p ∤ N`.
* `UpperHalfPlane.IsMaassNewform.maassEulerPolynomial_mul_mk`: the Euler factor at `p` is the
  inverse of `∑ c(p^k) X^k`.
* `UpperHalfPlane.IsMaassNewform.hasProd_LSeries`: the Euler product.
* `UpperHalfPlane.IsMaassHeckeEquivalent.LSeries_mul_prod_eq`,
  `UpperHalfPlane.IsMaassCuspNewform.maassLFunction_mul_prod_eq`: the Dirichlet series of two
  newforms with the same Hecke eigenvalues away from `N`.

## References

* A. O. L. Atkin and J. Lehner, *Hecke operators on `Γ₀(m)`*, Math. Ann. 185 (1970), 134–160.
* F. Diamond and J. Shurman, *A first course in modular forms*, Section 5.9.
-/

open Polynomial TauCeti

namespace UpperHalfPlane

variable {N m n p : ℕ} {F G : ℍ → ℂ} {eigenvalue eigenvalue' R R' s : ℂ} {c c' : ℕ+ → ℂ}
  {a e : ℕ → ℂ}

/-- **A recursion of degree two at every prime implies multiplicativity**: let `a(1) = 1` and
`a(pm) = a(p) a(m) - e(p) a(m/p)` for every prime `p` and every `m ≥ 1`, where `a(m/p) = 0` if
`p ∤ m`. Then `a(mn) = a(m) a(n)` for coprime `m, n ≥ 1`, by induction on `m`. -/
lemma mul_eq_of_coprime_of_forall_prime (h1 : a 1 = 1) (h : ∀ p m : ℕ, p.Prime → m ≠ 0 →
      a (p * m) = a p * a m - if p ∣ m then e p * a (m / p) else 0) (hm : m ≠ 0) (hn : n ≠ 0)
    (hmn : m.Coprime n) : a (m * n) = a m * a n := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases eq_or_ne m 1 with rfl | hm1
    · rw [one_mul, h1, one_mul]
    · rcases m.exists_prime_and_dvd hm1 with ⟨p, hp, k, rfl⟩
      have hk : k ≠ 0 := right_ne_zero_of_mul hm
      have hpn : ¬p ∣ n := hp.coprime_iff_not_dvd.mp (hmn.of_dvd_left (dvd_mul_right p k))
      have hkn : k.Coprime n := hmn.of_dvd_left (dvd_mul_left k p)
      have hdvd : p ∣ k * n ↔ p ∣ k := hp.dvd_mul.trans <| or_iff_left hpn
      have hlt : k < p * k := lt_mul_of_one_lt_left hk.pos hp.one_lt
      rw [mul_assoc, h p _ hp (mul_ne_zero hk hn), h p k hp hk, ih k hlt hk hkn]
      simp only [hdvd]
      split_ifs with hpk
      · rcases hpk with ⟨l, rfl⟩
        have hl : l ≠ 0 := right_ne_zero_of_mul hk
        rw [mul_assoc, Nat.mul_div_cancel_left _ hp.pos, Nat.mul_div_cancel_left _ hp.pos,
          ih l ((lt_mul_of_one_lt_left hl.pos hp.one_lt).trans hlt) hl
            (hkn.of_dvd_left (dvd_mul_left l p))]
        ring1
      · ring1

variable (N p c) in
/-- The **Euler factor** at a prime `p` of the Dirichlet series `∑ c(n) n^{-s}` of a Maass newform
of weight `0` on `Γ₀(N)` with trivial character, normalised by `c(1) = 1`, as a polynomial in
`X = p^{-s}`: `1 - c(p) X + X²` if `p ∤ N`, and `1 - c(p) X` if `p ∣ N`. -/
noncomputable def maassEulerPolynomial : ℂ[X] :=
  1 - C (c p.toPNat') * X + C (if p ∣ N then 0 else 1) * X ^ 2

lemma natDegree_maassEulerPolynomial_le : (maassEulerPolynomial N p c).natDegree ≤ 2 := by
  rw [maassEulerPolynomial]
  compute_degree

/-- **The Euler factor has degree `2` exactly at the primes not dividing the level**. -/
lemma natDegree_maassEulerPolynomial_eq_two_iff :
    (maassEulerPolynomial N p c).natDegree = 2 ↔ ¬p ∣ N := by
  refine ⟨fun h hpN ↦ ?_, fun hpN ↦ ?_⟩
  · have h1 : (maassEulerPolynomial N p c).natDegree ≤ 1 := by
      rw [maassEulerPolynomial, ite_eq_left hpN, map_zero, zero_mul, add_zero]
      compute_degree
    omega
  · rw [maassEulerPolynomial, ite_eq_right hpN]
    compute_degree!

/-- **The coefficients of an even or odd newform at a prime not dividing the level**: for a Maass
newform `F` of weight `0` on `Γ₀(N)` with trivial character, with a cosine or a sine expansion with
coefficients `c(n)`, and a prime `p ∤ N`, `(c(pk) + c(k/p)) c(1) = c(p) c(k)` for every `k ≥ 1`,
where `c(k/p) = 0` if `p ∤ k`. -/
lemma IsMaassNewform.coeff_mul_add_mul_coeff_one_of_not_dvd (hF : IsMaassNewform N 1 eigenvalue F)
    (hc : HasMaassCosineExpansion (F ∘ ofComplex) R c ∨ HasMaassSineExpansion (F ∘ ofComplex) R c)
    (hp : p.Prime) (hpN : ¬p ∣ N) (k : ℕ+) :
    (c (p.toPNat' * k) + if p ∣ (k : ℕ) then c ((k : ℕ) / p).toPNat' else 0) * c 1 =
      c p.toPNat' * c k := by
  rcases hF.2.2 p hp hpN with ⟨e, he⟩
  rw [maassHeckeOperatorChar_one (hp.coprime_iff_not_dvd.mpr hpN)] at he
  have h : c p.toPNat' = e * c 1 := by
    simpa [hp.ne_one] using coeff_mul_add_eq_of_cosine_or_sine hc hp he 1
  rw [coeff_mul_add_eq_of_cosine_or_sine hc hp he, h]
  ring1

variable [NeZero N]

/-- **The coefficients of an even or odd newform at a prime dividing the level**: for a Maass
newform `F` of weight `0` on `Γ₀(N)` with trivial character, `N ≠ 0`, with a cosine or a sine
expansion with coefficients `c(n)`, and a prime `p ∣ N`, `c(pk) c(1) = c(p) c(k)` for every `k ≥ 1`,
as `F` is an eigenfunction of `U_p` with eigenvalue `c(p) / c(1)`. -/
lemma IsMaassNewform.coeff_mul_mul_coeff_one_of_dvd (hF : IsMaassNewform N 1 eigenvalue F)
    (hc : HasMaassCosineExpansion (F ∘ ofComplex) R c ∨ HasMaassSineExpansion (F ∘ ofComplex) R c)
    (hp : p.Prime) (hpN : p ∣ N) (k : ℕ+) : c (p.toPNat' * k) * c 1 = c p.toPNat' * c k := by
  have hp0 : (√p : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hp.pos)).ne'
  have hc1 : c 1 ≠ 0 := hc.elim hF.coeff_one_ne_zero_of_cosine hF.coeff_one_ne_zero_of_sine
  have h : c (p.toPNat' * k) = c p.toPNat' / c 1 * c k := by
    rw [← inv_mul_cancel_left₀ hp0 (c _)]
    rcases hc with hc | hc
    · have hU : HasMaassCosineExpansion (((√p : ℂ)⁻¹ • maassUpOperator p F) ∘ ofComplex) R
          fun k ↦ (√p : ℂ)⁻¹ * (√p * c (p.toPNat' * k)) :=
        (hc.maassUpOperator hp.ne_zero).const_mul _
      rw [hF.smul_maassUpOperator_eq_of_cosine hc hp hpN] at hU
      exact congrFun (hU.unique (hc.const_mul _)) k
    · have hU : HasMaassSineExpansion (((√p : ℂ)⁻¹ • maassUpOperator p F) ∘ ofComplex) R
          fun k ↦ (√p : ℂ)⁻¹ * (√p * c (p.toPNat' * k)) :=
        (hc.maassUpOperator hp.ne_zero).const_mul _
      rw [hF.smul_maassUpOperator_eq_of_sine hc hp hpN] at hU
      exact congrFun (hU.unique (hc.const_mul _)) k
  rw [h]
  field_simp

/-- **The Hecke relations of a normalised newform at every prime**: for a Maass newform `F` of
weight `0` on `Γ₀(N)` with trivial character, `N ≠ 0`, with a cosine or a sine expansion with
coefficients `c(n)`, `c(1) = 1`, a prime `p` and `m ≥ 1`, `c(pm) = c(p) c(m) - e(p) c(m/p)`, with
`e(p) = 0` if `p ∣ N` and `1` otherwise, and `c(m/p) = 0` if `p ∤ m`. -/
lemma IsMaassNewform.coeff_prime_mul (hF : IsMaassNewform N 1 eigenvalue F)
    (hc : HasMaassCosineExpansion (F ∘ ofComplex) R c ∨ HasMaassSineExpansion (F ∘ ofComplex) R c)
    (hc1 : c 1 = 1) (hp : p.Prime) (hm : m ≠ 0) : c (p * m).toPNat' = c p.toPNat' * c m.toPNat' -
      if p ∣ m then (if p ∣ N then 0 else 1) * c (m / p).toPNat' else 0 := by
  have hpm : (p * m).toPNat' = p.toPNat' * m.toPNat' := PNat.eq <| by simp [hp.pos, hm.pos]
  by_cases hpN : p ∣ N
  · simpa [hpN, hpm, hc1] using hF.coeff_mul_mul_coeff_one_of_dvd hc hp hpN m.toPNat'
  · simpa [hpN, hpm, hc1, hm.pos, eq_sub_iff_add_eq] using
      hF.coeff_mul_add_mul_coeff_one_of_not_dvd hc hp hpN m.toPNat'

/-- **The coefficients of a normalised newform are multiplicative**: for a Maass newform `F` of
weight `0` on `Γ₀(N)` with trivial character, `N ≠ 0`, with a cosine or a sine expansion with
coefficients `c(n)`, `c(1) = 1`, `c(mn) = c(m) c(n)` for coprime `m` and `n`. The junk value
`c(0) = c(1)` obeys this rule too. -/
lemma IsMaassNewform.coeff_mul_of_coprime (hF : IsMaassNewform N 1 eigenvalue F)
    (hc : HasMaassCosineExpansion (F ∘ ofComplex) R c ∨ HasMaassSineExpansion (F ∘ ofComplex) R c)
    (hc1 : c 1 = 1) (h : m.Coprime n) : c (m * n).toPNat' = c m.toPNat' * c n.toPNat' := by
  have h1 : c (1 : ℕ).toPNat' = 1 := hc1
  rcases eq_or_ne m 0 with rfl | hm
  · simp [(Nat.coprime_zero_left n).mp h, h1]
  rcases eq_or_ne n 0 with rfl | hn
  · simp [(Nat.coprime_zero_right m).mp h, h1]
  exact mul_eq_of_coprime_of_forall_prime (a := fun n ↦ c n.toPNat') h1
    (fun _ _ ↦ hF.coeff_prime_mul hc hc1) hm hn h

/-- **The coefficients of a normalised newform at the powers of a prime**: for a Maass newform `F`
of weight `0` on `Γ₀(N)` with trivial character, `N ≠ 0`, with a cosine or a sine expansion with
coefficients `c(n)`, `c(1) = 1`, and a prime `p`,
`c(p ^ (r + 2)) = c(p) c(p ^ (r + 1)) - e(p) c(p ^ r)`, with `e(p) = 0` if `p ∣ N` and `1`
otherwise. -/
lemma IsMaassNewform.coeff_prime_pow_add_two (hF : IsMaassNewform N 1 eigenvalue F)
    (hc : HasMaassCosineExpansion (F ∘ ofComplex) R c ∨ HasMaassSineExpansion (F ∘ ofComplex) R c)
    (hc1 : c 1 = 1) (hp : p.Prime) (r : ℕ) : c (p ^ (r + 2)).toPNat' =
      c p.toPNat' * c (p ^ (r + 1)).toPNat' - (if p ∣ N then 0 else 1) * c (p ^ r).toPNat' := by
  rw [pow_succ' p (r + 1), hF.coeff_prime_mul hc hc1 hp (pow_ne_zero _ hp.ne_zero),
    ite_eq_left (dvd_pow_self p r.succ_ne_zero), pow_succ' p r, Nat.mul_div_cancel_left _ hp.pos]

/-- **The Euler factor at a prime is the inverse of the series of the coefficients at its powers**:
for a Maass newform `F` of weight `0` on `Γ₀(N)` with trivial character, `N ≠ 0`, with a cosine or a
sine expansion with coefficients `c(n)`, `c(1) = 1`, and a prime `p`, the polynomial
`1 - c(p) X + X²` (`p ∤ N`) or `1 - c(p) X` (`p ∣ N`) times the power series `∑ c(p^k) X^k` is
`1`. -/
lemma IsMaassNewform.maassEulerPolynomial_mul_mk (hF : IsMaassNewform N 1 eigenvalue F)
    (hc : HasMaassCosineExpansion (F ∘ ofComplex) R c ∨ HasMaassSineExpansion (F ∘ ofComplex) R c)
    (hc1 : c 1 = 1) (hp : p.Prime) :
    (maassEulerPolynomial N p c : PowerSeries ℂ) * PowerSeries.mk (fun k ↦ c (p ^ k).toPNat') = 1 :=
  coe_one_sub_C_mul_X_add_C_mul_X_sq_mul_mk hc1 (by rw [pow_one])
    (hF.coeff_prime_pow_add_two hc hc1 hp)

/-- **The Dirichlet series of an even or odd Maass newform is an Euler product**: for a Maass
newform `F` of weight `0` on `Γ₀(N)` with trivial character, `N ≠ 0`, with a cosine or a sine
expansion with coefficients `c(n)`, `c(1) = 1`, wherever `∑ c(n) n^{-s}` converges absolutely, it is
the product over the primes of the inverses of `1 - c(p) p^{-s} + p^{-2s}` for `p ∤ N` and of
`1 - c(p) p^{-s}` for `p ∣ N`. -/
lemma IsMaassNewform.hasProd_LSeries (hF : IsMaassNewform N 1 eigenvalue F)
    (hc : HasMaassCosineExpansion (F ∘ ofComplex) R c ∨ HasMaassSineExpansion (F ∘ ofComplex) R c)
    (hc1 : c 1 = 1) (hs : LSeriesSummable (fun n ↦ c n.toPNat') s) :
    HasProd (fun p : Nat.Primes ↦ (1 - c (p : ℕ).toPNat' * (p : ℂ) ^ (-s) +
      (if (p : ℕ) ∣ N then 0 else 1) * (p : ℂ) ^ (-2 * s))⁻¹) (LSeries (fun n ↦ c n.toPNat') s) :=
  LSeries.LSeries_eulerProduct_hasProd_of_recurrence (a := fun n ↦ c n.toPNat')
    (c := fun p ↦ if p ∣ N then 0 else 1) hc1 (fun _ _ ↦ hF.coeff_mul_of_coprime hc hc1)
      (fun _ ↦ hF.coeff_prime_pow_add_two hc hc1) hs

lemma IsMaassNewform.LSeries_coprime_eq (hF : IsMaassNewform N 1 eigenvalue F)
    (hc : HasMaassCosineExpansion (F ∘ ofComplex) R c ∨ HasMaassSineExpansion (F ∘ ofComplex) R c)
    (hc1 : c 1 = 1) (hs : LSeriesSummable (fun n ↦ c n.toPNat') s) :
    LSeries (fun n ↦ if n.Coprime N then c n.toPNat' else 0) s = LSeries (fun n ↦ c n.toPNat') s *
      ∏ p ∈ N.primeFactors, (1 - c p.toPNat' * (p : ℂ) ^ (-s)) := by
  rw [LSeries.LSeries_coprime_eq_mul_prod_of_recurrence (fun _ _ ↦ hF.coeff_mul_of_coprime hc hc1)
    (fun _ ↦ hF.coeff_prime_pow_add_two hc hc1) hs (NeZero.ne N)]
  refine congrArg _ <| Finset.prod_congr rfl fun p hp ↦ ?_
  rw [ite_eq_left (Nat.dvd_of_mem_primeFactors hp), zero_mul, add_zero]

/-- **The Dirichlet series of two newforms with the same Hecke eigenvalues away from `N`**: let `F`
and `G` be Maass newforms of weight `0` on `Γ₀(N)` with trivial character, `N ≠ 0`, with the same
Hecke eigenvalues at the primes `p ∤ N`, each with a cosine or a sine expansion, with coefficients
`c(n)` and `c'(n)`, `c(1) = c'(1) = 1`. Wherever both series converge absolutely,
`(∑ c(n) n^{-s}) ∏_{p ∣ N} (1 - c(p) p^{-s}) = (∑ c'(n) n^{-s}) ∏_{p ∣ N} (1 - c'(p) p^{-s})`. -/
lemma IsMaassHeckeEquivalent.LSeries_mul_prod_eq (h : IsMaassHeckeEquivalent N F G)
    (hF : IsMaassNewform N 1 eigenvalue F) (hG : IsMaassNewform N 1 eigenvalue' G)
    (hcF : HasMaassCosineExpansion (F ∘ ofComplex) R c ∨ HasMaassSineExpansion (F ∘ ofComplex) R c)
    (hcG : HasMaassCosineExpansion (G ∘ ofComplex) R' c' ∨
      HasMaassSineExpansion (G ∘ ofComplex) R' c') (hc1 : c 1 = 1) (hc1' : c' 1 = 1)
    (hs : LSeriesSummable (fun n ↦ c n.toPNat') s)
    (hs' : LSeriesSummable (fun n ↦ c' n.toPNat') s) : LSeries (fun n ↦ c n.toPNat') s *
      ∏ p ∈ N.primeFactors, (1 - c p.toPNat' * (p : ℂ) ^ (-s)) = LSeries (fun n ↦ c' n.toPNat') s *
        ∏ p ∈ N.primeFactors, (1 - c' p.toPNat' * (p : ℂ) ^ (-s)) := by
  rw [← hF.LSeries_coprime_eq hcF hc1 hs, ← hG.LSeries_coprime_eq hcG hc1' hs']
  refine LSeries_congr (fun {n} hn ↦ ?_) s
  split_ifs with hnN
  · have h1 : c 1 * c' n.toPNat' = c' 1 * c n.toPNat' :=
      h.coeff_one_mul_eq_of_coprime hcF hcG <| by rwa [PNat.toPNat'_coe hn.pos]
    rw [hc1, hc1', one_mul, one_mul] at h1
    exact h1.symm
  · rfl

/-- **The `L`-functions of two cusp newforms with the same Hecke eigenvalues away from `N`**: let
`F` and `G` be Maass cusp newforms of weight `0` on `Γ₀(N)` with trivial character, `N ≠ 0`, each of
them even or odd, with the same Hecke eigenvalues at the primes `p ∤ N`, and let `a(n)` and `b(n)`
be the coefficients of the normalised newforms (`maassNormalisedNewform`). Wherever both `L`-series
converge absolutely, `L(F, s) ∏_{p ∣ N} (1 - a(p) p^{-s}) = L(G, s) ∏_{p ∣ N} (1 - b(p) p^{-s})`.
For example, `F` and `G` may be the even and odd parts of a cusp newform
(`IsMaassNewform.isMaassHeckeEquivalent_evenPart_oddPart`), if both are nonzero. -/
lemma IsMaassCuspNewform.maassLFunction_mul_prod_eq (hF : IsMaassCuspNewform N R F)
    (hG : IsMaassCuspNewform N R' G)
    (hsF : IsEvenMaassForm (F ∘ ofComplex) ∨ IsOddMaassForm (F ∘ ofComplex))
    (hsG : IsEvenMaassForm (G ∘ ofComplex) ∨ IsOddMaassForm (G ∘ ofComplex))
    (h : IsMaassHeckeEquivalent N F G) (hs : LSeriesSummable
      (fun n ↦ maassCoefficients R (maassNormalisedNewform R F ∘ ofComplex) n.toPNat') s)
    (hs' : LSeriesSummable
      (fun n ↦ maassCoefficients R' (maassNormalisedNewform R' G ∘ ofComplex) n.toPNat') s) :
    maassLFunction R (maassNormalisedNewform R F ∘ ofComplex) s * ∏ p ∈ N.primeFactors,
        (1 - maassCoefficients R (maassNormalisedNewform R F ∘ ofComplex) p.toPNat' *
          (p : ℂ) ^ (-s)) =
      maassLFunction R' (maassNormalisedNewform R' G ∘ ofComplex) s * ∏ p ∈ N.primeFactors,
        (1 - maassCoefficients R' (maassNormalisedNewform R' G ∘ ofComplex) p.toPNat' *
          (p : ℂ) ^ (-s)) :=
  (h.smul _ _).LSeries_mul_prod_eq (hF.normalisedNewform hsF).1 (hG.normalisedNewform hsG).1
    (hF.hasMaassExpansion_normalisedNewform hsF) (hG.hasMaassExpansion_normalisedNewform hsG)
    (hF.maassCoefficients_normalisedNewform_one hsF)
    (hG.maassCoefficients_normalisedNewform_one hsG) hs hs'

end UpperHalfPlane
