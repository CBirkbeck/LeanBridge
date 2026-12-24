import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Jacobi.HalfIntegralWeight
import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Jacobi.WeightTwoVanishing
import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Siegel.SaitoKurokawaHeckeConverse
import LeanBridge.ForMathlib.NumberTheory.ModularForms.Multiplier.ShimuraLiftTheorem
import LeanBridge.ForMathlib.NumberTheory.ModularForms.Newform.PrimeLevelDescent

/-!
# The newform of a Jacobi cusp form of index 1 that is a Hecke eigenform

Let `φ ∈ J_{k+1,1}^cusp` be nonzero, with coefficients `c(N)` by discriminant, and suppose that `φ`
is an eigenform of every Hecke operator `T(p)`, that is,
`c(p²N) + (-N/p) p^{k-1} c(N) + p^{2k-1} c(N/p²) = a_p c(N)` for `N ≡ 0, 3 (mod 4)`. This file
proves that the `a_p` are the Hecke eigenvalues of a normalised eigenform `f ∈ S_{2k}(SL(2, ℤ))`.
This is the Shimura correspondence of Eichler and Zagier (§5 and §6) and of Kohnen, on eigenforms:

* `h(τ) = ∑ c(N) e(Nτ)` is a cusp form of weight `k + 1/2` on `Γ₀(4)`
  (`ModularForm.jacobiPlusForm_mem_halfIntegralWeightCuspSpace`), and for odd `p` the operator
  `T(p)` of Jacobi forms is Shimura's operator `T_{p²}`
  (`ModularForm.halfIntegralHeckeCoeff_jacobiDiscrCoeff`);
* some `c(N)` with `N ≡ 3 (mod 4)` is not `0`, and `N = t m²` with `t ≡ 3 (mod 4)` square-free. The
  Shimura lift `g = Sh_t(h)` is a nonzero cusp form of weight `2k` on `Γ₀(2)`, an eigenform of
  `T(p)` with the eigenvalue `a_p` for every odd `p`;
* the coefficient of `g` at `2^i` is `c(4^i t)`, so that the relations for `p = 2` at `N = t, 4t`
  and `16t` are the hypotheses of `ModularForm.exists_newform_one_coeff_prime_eq`: `g` comes from
  level `1`.

For `k + 1 ≤ 0`, for `k + 1 = 2` and for odd `k + 1` there is no such `φ`, since `J_{k+1,1} = 0`.

## Main results

* `ModularForm.halfIntegralHeckeCoeff_jacobiDiscrCoeff`: for odd `p`, Shimura's operator `T_{p²}` is
  the operator `T(p)` of Jacobi forms of index `1`.
* `ModularForm.shimuraCoeff_jacobiDiscrCoeff_prime_mul`: the Shimura lifts of a Jacobi eigenform are
  eigenforms of `T(p)` for odd `p`.
* `ModularForm.exists_newform_coeff_prime_eq`: the eigenvalues of a Jacobi eigenform are those of a
  newform of level `1`.

## References

* M. Eichler and D. Zagier, *The theory of Jacobi forms*, Birkhäuser, 1985, §5 and §6.
* W. Kohnen, *Modular forms of half-integral weight on `Γ₀(4)`*, Math. Ann. 248 (1980), 249–266.
* G. Shimura, *On modular forms of half integral weight*, Ann. of Math. 97 (1973), 440–481.
-/

open UpperHalfPlane hiding I

open CongruenceSubgroup HeckeRing GL2 Matrix SpecialLinearGroup TauCeti

namespace ModularForm

variable {p : ℕ} [Fact p.Prime] {k : ℤ} {l t : ℕ} {φ : ℍ × ℂ → ℂ} {a : ℂ} {e : ℕ → ℂ}

/-- **Shimura's operator `T_{p²}` is the operator `T(p)` of Jacobi forms of index `1`**: for odd `l`
and an odd prime `p`, both have the coefficient `c(p²N) + (-N/p) p^{l-1} c(N) + p^{2l-1} c(N/p²)` at
`N`, in weights `l + 1/2` and `l + 1` (Eichler and Zagier, Theorem 5.4). -/
lemma halfIntegralHeckeCoeff_jacobiDiscrCoeff (hp₂ : p ≠ 2) (hl : Odd l) (N : ℕ) :
    halfIntegralHeckeCoeff (1 : DirichletCharacter ℂ 4) (2 * l + 1) p (jacobiDiscrCoeff φ) N =
      jacobiHeckeCoeff p l φ N := by
  have hp : p.Prime := Fact.out
  have hu : IsUnit (p : ZMod 4) := by
    rw [ZMod.isUnit_iff_coprime]
    exact ((Nat.coprime_primes hp Nat.prime_two).mpr hp₂).pow_right 2
  have e₁ : (2 * (l : ℤ) + 1 - 1) / 2 = l := by omega
  have e₂ : 2 * (l : ℤ) + 1 - 2 = 2 * l - 1 := by ring1
  rw [halfIntegralHeckeCoeff, jacobiHeckeCoeff, negKronecker, ite_eq_right hp₂,
    jacobiSym.legendreSym.to_jacobiSym, map_pow, MulChar.one_apply hu, one_pow, one_mul, one_mul,
    e₁, e₂, Int.toNat_natCast, hl.neg_one_pow, neg_one_mul]

/-- If the coefficients `c(N)` of `φ ∈ J_{l+1,1}^cusp`, `l` odd, are an eigenvector of `T(p)` for an
odd prime `p` at the `N ≡ 0, 3 (mod 4)`, then they are one of `T_{p²}` in weight `l + 1/2`. -/
lemma halfIntegralHeckeCoeff_jacobiDiscrCoeff_eq_smul (hp₂ : p ≠ 2) (hl : Odd l)
    (hφ : φ ∈ jacobiCuspFormSpace (l + 1) 1) (h : ∀ N : ℕ, 0 < N → (N % 4 = 0 ∨ N % 4 = 3) →
      jacobiHeckeCoeff p l φ N = a * jacobiDiscrCoeff φ N) :
    halfIntegralHeckeCoeff (1 : DirichletCharacter ℂ 4) (2 * l + 1) p (jacobiDiscrCoeff φ) =
      a • jacobiDiscrCoeff φ := by
  have hp : p.Prime := Fact.out
  ext N
  rw [halfIntegralHeckeCoeff_jacobiDiscrCoeff hp₂ hl, Pi.smul_apply, smul_eq_mul]
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [jacobiHeckeCoeff, jacobiDiscrCoeff_zero hφ]
  by_cases h₄ : N % 4 = 0 ∨ N % 4 = 3
  · exact h N hN h₄
  have hN₄ : N % 4 = 1 ∨ N % 4 = 2 := by omega
  have hp₄ : p ^ 2 % 4 = 1 := by
    have h₁ : p % 4 = 1 ∨ p % 4 = 3 := by
      have h₂ : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp₂
      omega
    rcases h₁ with h₁ | h₁ <;> rw [Nat.pow_mod, h₁]
  have hmod (m : ℕ) : p ^ 2 * m % 4 = m % 4 := by
    rw [Nat.mul_mod, hp₄, one_mul, Nat.mod_mod]
  have hdiv : (if p ^ 2 ∣ N then jacobiDiscrCoeff φ (N / p ^ 2) else 0) = 0 := by
    refine ite_eq_right_iff.mpr fun hd ↦ jacobiDiscrCoeff_eq_zero_of_emod_four ?_
    rcases hd with ⟨m, rfl⟩
    rwa [Nat.mul_div_cancel_left m (pow_pos hp.pos 2), ← hmod m]
  rw [jacobiHeckeCoeff, hdiv, jacobiDiscrCoeff_eq_zero_of_emod_four hN₄,
    jacobiDiscrCoeff_eq_zero_of_emod_four (by rwa [hmod N])]
  simp

/-- **The Shimura lifts of a Jacobi eigenform are eigenforms**: if the coefficients `c(N)` of
`φ ∈ J_{l+1,1}^cusp`, `l` odd, are an eigenvector of `T(p)` for an odd prime `p` with the eigenvalue
`a`, then the coefficients `b` of the Shimura lift `Sh_t`, `p² ∤ t`, of `∑ c(N) q^N` satisfy
`b(p n) = a b(n) - p^{2l-1} b(n/p)`, with `b(n/p) = 0` unless `p ∣ n`. -/
lemma shimuraCoeff_jacobiDiscrCoeff_prime_mul (hp₂ : p ≠ 2) (hl : Odd l)
    (hφ : φ ∈ jacobiCuspFormSpace (l + 1) 1) (h : ∀ N : ℕ, 0 < N → (N % 4 = 0 ∨ N % 4 = 3) →
      jacobiHeckeCoeff p l φ N = a * jacobiDiscrCoeff φ N) (ht : ¬p ^ 2 ∣ t) (n : ℕ) :
    shimuraCoeff (1 : DirichletCharacter ℂ 4) (2 * l + 1) t (jacobiDiscrCoeff φ) (p * n) =
      a * shimuraCoeff (1 : DirichletCharacter ℂ 4) (2 * l + 1) t (jacobiDiscrCoeff φ) n -
        if p ∣ n then (p : ℂ) ^ (2 * (l : ℤ) - 1) *
          shimuraCoeff (1 : DirichletCharacter ℂ 4) (2 * l + 1) t (jacobiDiscrCoeff φ) (n / p)
        else 0 := by
  have hp : p.Prime := Fact.out
  rcases eq_or_ne n 0 with rfl | hn
  · simp [shimuraCoeff]
  have hu : IsUnit (p : ZMod 4) := by
    rw [ZMod.isUnit_iff_coprime]
    exact ((Nat.coprime_primes hp Nat.prime_two).mpr hp₂).pow_right 2
  have e₁ : 2 * (l : ℤ) + 1 - 2 = 2 * l - 1 := by ring1
  rw [← smul_eq_mul a, ← Pi.smul_apply, ← shimuraCoeff_smul,
    ← halfIntegralHeckeCoeff_jacobiDiscrCoeff_eq_smul hp₂ hl hφ h,
    shimuraCoeff_halfIntegralHeckeCoeff hp ht (by omega) hn, map_pow, MulChar.one_apply hu, one_pow,
    one_mul, e₁]
  split_ifs <;> ring1

/-- **The coefficients of the Shimura lift at the powers of a prime of the level**: for a prime
`p ∣ N`, the coefficient of `Sh_t(∑ c(n) qⁿ)` at `p^i` is `c(t p^{2i})`, since `χ_t(p) = 0` for a
character `χ` modulo `N`. -/
lemma shimuraCoeff_prime_pow {N : ℕ} {χ : DirichletCharacter ℂ N} {c : ℕ → ℂ} (hpN : p ∣ N)
    (i : ℕ) : shimuraCoeff χ k t c (p ^ i) = c (t * (p ^ i) ^ 2) := by
  have hp : p.Prime := Fact.out
  rw [shimuraCoeff_apply, Finset.sum_eq_single 1]
  · simp [shimuraCharacter]
  · intro d hd hd₁
    rcases (Nat.dvd_prime_pow hp).mp (Nat.dvd_of_mem_divisors hd) with ⟨j, -, rfl⟩
    have hj : j ≠ 0 := by
      rintro rfl
      exact hd₁ (pow_zero p)
    have hu : ¬IsUnit ((p ^ j : ℕ) : ZMod N) := fun hu ↦ hp.not_dvd_one <|
      ((ZMod.isUnit_iff_coprime _ _).mp hu) ▸ Nat.dvd_gcd (dvd_pow_self p hj) hpN
    rw [shimuraCharacter, χ.map_nonunit hu, zero_mul, zero_mul, zero_mul, zero_mul]
  · exact fun h₁ ↦ absurd (Nat.one_mem_divisors.mpr (pow_ne_zero i hp.ne_zero)) h₁

private lemma exists_newform_coeff_prime_eq_of_odd (hl : Odd l) (hl₂ : 2 ≤ l)
    (hφ : φ ∈ jacobiCuspFormSpace (l + 1) 1) (h₀ : φ ≠ 0)
    (h : ∀ (p : ℕ) [Fact p.Prime] (N : ℕ), 0 < N → (N % 4 = 0 ∨ N % 4 = 3) →
      jacobiHeckeCoeff p l φ N = e p * jacobiDiscrCoeff φ N) :
    ∃ f : Newform 1 (2 * (l : ℤ)), ∀ p, p.Prime → (qExpansion 1 f.toCuspForm).coeff p = e p := by
  rcases exists_jacobiDiscrCoeff_ne_zero hφ.1 h₀ with ⟨N, hN, hcN⟩
  rcases Nat.sq_mul_squarefree_of_pos (by omega : 0 < N) with ⟨t, m, ht, -, rfl, hsq⟩
  have ht₄ : t % 4 = 3 := by
    rw [Nat.mul_mod, Nat.pow_mod] at hN
    have hm : m % 4 < 4 := Nat.mod_lt m (by norm_num)
    interval_cases m % 4 <;> omega
  have hmem :
      jacobiPlusForm φ ∈ halfIntegralWeightCuspSpace (1 : DirichletCharacter ℂ 4) (2 * l + 1) :=
    (by ring1 : 2 * ((l : ℤ) + 1) - 1 = 2 * l + 1) ▸
      jacobiPlusForm_mem_halfIntegralWeightCuspSpace hφ
  let g : CuspForm ((Gamma1 2).map (mapGL ℝ)) (2 * (l : ℤ)) :=
    shimuraLiftCusp 1 (dvd_refl 4) hl₂ ht hsq ⟨_, hmem⟩
  have hg (n : ℕ) : (qExpansion 1 g).coeff n =
      shimuraCoeff (1 : DirichletCharacter ℂ 4) (2 * l + 1) t (jacobiDiscrCoeff φ) n := by
    refine (coeff_qExpansion_shimuraLift ⟨_, hmem⟩ (dvd_refl 4) (by omega) ht hsq n).trans ?_
    simp [coeff_qExpansion_jacobiPlusForm hφ]
  have hχ : g ∈ cuspFormCharSpace (2 * (l : ℤ)) (1 : (ZMod 2)ˣ →* ℂˣ) := by
    let χ : (ZMod 2)ˣ →* ℂˣ :=
      (shimuraLiftCharacter (1 : DirichletCharacter ℂ 4) (dvd_refl 4)).toUnitHom
    have h₁ : χ = 1 := MonoidHom.ext fun u ↦ by rw [Subsingleton.elim u 1, map_one, map_one]
    have h₂ : g ∈ cuspFormCharSpace (2 * (l : ℤ)) χ :=
      shimuraLiftCusp_mem_cuspFormCharSpace ⟨_, hmem⟩ (dvd_refl 4) hl₂ ht hsq
    rwa [h₁] at h₂
  have hg₀ : g ≠ 0 := by
    have hb : ∃ m, jacobiDiscrCoeff φ (t * m ^ 2) ≠ 0 := ⟨m, by rwa [mul_comm]⟩
    have hm₀ : Nat.find hb ≠ 0 := fun h ↦ Nat.find_spec hb (by
      rw [h, zero_pow two_ne_zero, mul_zero, jacobiDiscrCoeff_zero hφ])
    intro h₁
    refine Nat.find_spec hb ?_
    rw [← shimuraCoeff_eq_of_forall_lt (χ := (1 : DirichletCharacter ℂ 4)) (k := 2 * l + 1) hm₀
      fun m' hm' _ ↦ not_not.mp (Nat.find_min hb hm'), ← hg, h₁]
    simp [qExpansion_zero]
  have hpow (i : ℕ) : (qExpansion 1 g).coeff (2 ^ i) = jacobiDiscrCoeff φ (t * (2 ^ i) ^ 2) := by
    rw [hg, shimuraCoeff_prime_pow (by norm_num)]
  have hκ : (negKronecker 2 t : ℂ) ^ 2 = 1 := by
    rw [negKronecker, ite_eq_left rfl, Int.cast_natCast, ZMod.χ₈_nat_eq_if_mod_eight,
      ite_eq_right (by omega)]
    split_ifs <;> norm_num
  have hc₀ : (qExpansion 1 g).coeff 1 = jacobiDiscrCoeff φ t :=
    (hpow 0).trans (by rw [pow_zero, one_pow, mul_one])
  have hc₁ : (qExpansion 1 g).coeff 2 = jacobiDiscrCoeff φ (2 ^ 2 * t) :=
    (hpow 1).trans (by rw [pow_one, mul_comm])
  have hc₂ : (qExpansion 1 g).coeff (2 ^ 2) = jacobiDiscrCoeff φ (2 ^ 2 * (2 ^ 2 * t)) :=
    (hpow 2).trans (congrArg _ (by ring1))
  have hc₃ : (qExpansion 1 g).coeff (2 ^ 3) = jacobiDiscrCoeff φ (2 ^ 2 * (2 ^ 2 * (2 ^ 2 * t))) :=
    (hpow 3).trans (congrArg _ (by ring1))
  have hrec (M : ℕ) (hM : 0 < M) : jacobiDiscrCoeff φ (2 ^ 2 * (2 ^ 2 * M)) =
      e 2 * jacobiDiscrCoeff φ (2 ^ 2 * M) - 2 ^ (2 * (l : ℤ) - 1) * jacobiDiscrCoeff φ M := by
    have h₁ : jacobiHeckeCoeff 2 l φ (2 ^ 2 * M) = e 2 * jacobiDiscrCoeff φ (2 ^ 2 * M) :=
      h 2 (2 ^ 2 * M) (by omega) (Or.inl (by omega))
    rw [jacobiHeckeCoeff, negKronecker_eq_zero_of_dvd (by push_cast; omega),
      ite_eq_left (dvd_mul_right _ _), Nat.mul_div_cancel_left M (by norm_num)] at h₁
    push_cast at h₁
    linear_combination h₁
  have h₁ : (qExpansion 1 g).coeff 2 =
      (e 2 - negKronecker 2 t * 2 ^ ((l : ℤ) - 1)) * (qExpansion 1 g).coeff 1 := by
    have h₁ : jacobiHeckeCoeff 2 l φ t = e 2 * jacobiDiscrCoeff φ t := h 2 t ht (Or.inr ht₄)
    rw [jacobiHeckeCoeff, ite_eq_right (by omega)] at h₁
    push_cast at h₁
    rw [hc₀, hc₁]
    linear_combination h₁
  have h₂ : (qExpansion 1 g).coeff (2 ^ 2) = e 2 * (qExpansion 1 g).coeff 2 -
      2 ^ (2 * (l : ℤ) - 1) * (qExpansion 1 g).coeff 1 := by
    rw [hc₀, hc₁, hc₂, hrec t ht]
  have h₃ : (qExpansion 1 g).coeff (2 ^ 3) = e 2 * (qExpansion 1 g).coeff (2 ^ 2) -
      2 ^ (2 * (l : ℤ) - 1) * (qExpansion 1 g).coeff 2 := by
    rw [hc₁, hc₂, hc₃, hrec _ (by omega)]
  refine exists_newform_one_coeff_prime_eq (ℓ := 2) hχ hg₀ (fun p hp hp₂ ↦ ?_)
    (s := negKronecker 2 t * 2 ^ ((l : ℤ) - 1)) ?_ h₁ h₂ h₃
  · have : Fact p.Prime := ⟨hp⟩
    have hodd : Odd p := hp.eq_two_or_odd'.resolve_left hp₂
    refine (heckeTCuspNat_eq_smul_iff_forall_qExpansion_coeff_prime_mul_ofUnitHom hp hχ _).mpr
      fun n ↦ ?_
    rw [hodd.natCast_zmod_two, map_one, one_mul, hg, hg, hg]
    exact shimuraCoeff_jacobiDiscrCoeff_prime_mul hp₂ hl hφ (h p)
      (fun hpt ↦ hp.not_isUnit (hsq p (by rwa [← sq]))) n
  · rw [mul_pow, hκ, one_mul, sq, ← zpow_add₀ two_ne_zero]
    push_cast
    congr 1
    ring1

/-- **The newform of a Jacobi Hecke eigenform of index `1`** (Eichler and Zagier, §6; Kohnen): if
`φ ≠ 0` in `J_{k+1,1}^cusp` is an eigenform of `T(p)` with the eigenvalue `e_p` for every prime `p`,
that is, `c(p²N) + (-N/p) p^{k-1} c(N) + p^{2k-1} c(N/p²) = e_p c(N)` for `N ≡ 0, 3 (mod 4)`, then
there is a normalised Hecke eigenform `f ∈ S_{2k}(SL(2, ℤ))` with `a_p(f) = e_p` for every `p`. -/
lemma exists_newform_coeff_prime_eq (hφ : φ ∈ jacobiCuspFormSpace (k + 1) 1) (h₀ : φ ≠ 0)
    (h : ∀ (p : ℕ) [Fact p.Prime] (N : ℕ), 0 < N → (N % 4 = 0 ∨ N % 4 = 3) →
      jacobiHeckeCoeff p k φ N = e p * jacobiDiscrCoeff φ N) :
    ∃ f : Newform 1 (2 * k), ∀ p, p.Prime → (qExpansion 1 f.toCuspForm).coeff p = e p := by
  have hk₀ : 0 < k + 1 := by
    by_contra hk
    exact h₀ (eq_zero_of_mem_jacobiFormSpace_of_nonpos one_pos hφ.1 (not_lt.mp hk))
  have hk₁ : k ≠ 1 := by
    rintro rfl
    exact h₀ (eq_zero_of_mem_jacobiFormSpace_two hφ.1)
  have hodd : Odd k := by
    by_contra hk
    exact h₀ (eq_zero_of_mem_jacobiFormSpace_one_of_odd hφ.1 (Int.not_odd_iff_even.mp hk).add_one)
  lift k to ℕ using by omega
  exact exists_newform_coeff_prime_eq_of_odd (mod_cast hodd) (by
    rcases hodd with ⟨j, hj⟩
    omega) hφ h₀ h

end ModularForm
