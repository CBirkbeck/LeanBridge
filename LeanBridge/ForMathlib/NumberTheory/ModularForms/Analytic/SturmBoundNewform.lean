import LeanBridge.ForMathlib.NumberTheory.ModularForms.Analytic.SturmBound
import TauCeti.NumberTheory.ModularForms.Newforms.FullEigenform

/-!
# The Sturm bound of `M_k(N, χ)`: closed form, cusp forms and newforms

The LMFDB's Sturm bound of the spaces `M_k(N, χ)` is `B = ⌊k m / 12⌋`, where
`m = [SL₂(ℤ) : Γ₀(N)] = N ∏_{p ∣ N} (1 + 1 / p)` (LMFDB `cmf.sturm_bound`). LeanBridge defines it as
`ModularForm.sturmBound` and proves that it separates the forms of each space `M_k(N, χ)`
(`ModularForm.eq_of_sturmBound`) and the newforms of one level, weight and character
(`HeckeRing.GL2.Newform.eq_of_sturmBound`). This file adds the knowl's closed form of `B`, from
Dedekind's formula for the index (Tau Ceti's
`CongruenceSubgroup.Gamma0_index_mul_prod_primeFactors`), the bound for the cusp forms of each
space `S_k(N, χ)`, which contains the summand `S_k^{new}(N, χ)` of a newspace, and one of the
better bounds for newforms that the knowl mentions.

That better bound is the case `I = ∅` of Sturm's theorem for newforms (Stein, Theorem 9.21), over
`ℂ` and at every level: two newforms of the same level, weight and character are equal as soon as
their coefficients `a_p` agree at the primes `p ≤ B`. Their other coefficients up to `B` follow,
since `a_1 = 1`, `a_{mn} = a_m a_n` for coprime `m` and `n`, and
`a_{p^{r+2}} = a_p a_{p^{r+1}} - χ(p) p^{k-1} a_{p^r}`. So the bound can be lowered to the largest
prime not exceeding `B` (when `B ≥ 2`), which is smaller whenever `B` is composite.

## Main results

* `CongruenceSubgroup.index_Gamma0_eq_mul_prod` (LMFDB `cmf.sturm_bound`):
  `[SL₂(ℤ) : Γ₀(N)] = N ∏_{p ∣ N} (1 + 1 / p)`.
* `ModularForm.sturmBound_eq` (LMFDB `cmf.sturm_bound`): the Sturm bound is
  `⌊k N ∏_{p ∣ N} (1 + 1 / p) / 12⌋`.
* `CuspForm.eq_of_sturmBound`: two cusp forms of `S_k(N, χ)` whose `q`-expansions agree up to the
  Sturm bound are equal.
* `HeckeRing.GL2.Newform.eq_of_forall_prime_le_sturmBound`: two newforms of the same level, weight
  and character whose coefficients `a_p` agree at the primes `p` up to the Sturm bound are equal.
* `HeckeRing.GL2.Newform.eq_of_coeff_eq_of_forall_prime_le`: so do two such newforms whose
  `q`-expansions agree up to any index `m` that every prime up to the Sturm bound is at most.

## References

* W. Stein, *Modular forms, a computational approach*, Graduate Studies in Mathematics 79, AMS,
  2007, Corollary 9.20 and Theorem 9.21.
-/

open CongruenceSubgroup Matrix SpecialLinearGroup UpperHalfPlane TauCeti

namespace CongruenceSubgroup

/-- **Dedekind's formula for the index of `Γ₀(N)`** (LMFDB `cmf.sturm_bound`):
`[SL₂(ℤ) : Γ₀(N)] = N ∏_{p ∣ N} (1 + 1 / p)`. At `N = 0` both sides vanish. -/
lemma index_Gamma0_eq_mul_prod (N : ℕ) :
    ((Gamma0 N).index : ℚ) = N * ∏ p ∈ N.primeFactors, (1 + 1 / (p : ℚ)) := by
  have hp (p : ℕ) (hpN : p ∈ N.primeFactors) : (p : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hpN).ne_zero
  have h : ((Gamma0 N).index : ℚ) * ∏ p ∈ N.primeFactors, (p : ℚ) =
      N * ∏ p ∈ N.primeFactors, ((p : ℚ) + 1) := by
    simpa using congrArg (Nat.cast : ℕ → ℚ) Gamma0_index_mul_prod_primeFactors
  rw [eq_div_of_mul_eq (Finset.prod_ne_zero_iff.mpr hp) h, mul_div_assoc,
    ← Finset.prod_div_distrib]
  exact congrArg _ <| Finset.prod_congr rfl fun p hpN ↦ by rw [add_div, div_self (hp p hpN)]

end CongruenceSubgroup

namespace ModularForm

/-- **The Sturm bound in closed form** (LMFDB `cmf.sturm_bound`): in weight `k ≥ 0`,
`B(M_k(N, χ)) = ⌊k N ∏_{p ∣ N} (1 + 1 / p) / 12⌋`. -/
lemma sturmBound_eq {N : ℕ} {k : ℤ} (hk : 0 ≤ k) :
    (sturmBound N k : ℤ) = ⌊(k : ℚ) * (N * ∏ p ∈ N.primeFactors, (1 + 1 / (p : ℚ))) / 12⌋ := by
  rw [← index_Gamma0_eq_mul_prod, sturmBound, Int.natCast_div,
    Int.toNat_of_nonneg (mul_nonneg hk (Nat.cast_nonneg _))]
  exact_mod_cast (Rat.floor_intCast_div_natCast (k * (Gamma0 N).index) 12).symm

end ModularForm

namespace CuspForm

variable {N : ℕ} [NeZero N] {k : ℤ} {χ : (ZMod N)ˣ →* ℂˣ}
  {f g : CuspForm ((Gamma1 N).map (mapGL ℝ)) k}

/-- **The Sturm bound applies to each space `S_k(N, χ)`** (LMFDB `cmf.sturm_bound`), and so to the
summand `S_k^{new}(N, χ)` of a newspace: two cusp forms of level `N`, weight `k` and character `χ`
whose `q`-expansions agree up to the Sturm bound `ModularForm.sturmBound N k` are equal. -/
lemma eq_of_sturmBound (hf : f ∈ cuspFormCharSpace k χ) (hg : g ∈ cuspFormCharSpace k χ)
    (h : ∀ n ≤ ModularForm.sturmBound N k, (qExpansion 1 f).coeff n = (qExpansion 1 g).coeff n) :
    f = g :=
  toModularFormₗ_injective <| ModularForm.eq_of_sturmBound
    ((coe_mem_modFormCharSpace_iff k χ f).mpr hf) ((coe_mem_modFormCharSpace_iff k χ g).mpr hg) h

end CuspForm

namespace HeckeRing.GL2.Newform

variable {N : ℕ} [NeZero N] {k : ℤ} {f g : Newform N k}

/-- **Newforms are determined by their prime coefficients up to the Sturm bound** (LMFDB
`cmf.sturm_bound`; Stein, Theorem 9.21 with `I = ∅`, over `ℂ` and at every level): two newforms of
level `N`, weight `k` and the same character whose coefficients `a_p` agree at every prime
`p ≤ B(M_k(N, χ))` are equal. -/
lemma eq_of_forall_prime_le_sturmBound (hχ : f.χ = g.χ) (h : ∀ p ≤ ModularForm.sturmBound N k,
    p.Prime → (qExpansion 1 f.toCuspForm).coeff p = (qExpansion 1 g.toCuspForm).coeff p) :
    f = g := by
  refine eq_of_sturmBound hχ fun n hn ↦ ?_
  induction n using Nat.recOnPrimeCoprime with
  | zero =>
    simp only [CuspFormClass.qExpansion_coeff_zero _ one_pos (one_mem_strictPeriods_Gamma1_map N)]
  | prime_pow p r hp =>
    induction r using Nat.twoStepInduction with
    | zero => simp
    | one => simpa using h p (by simpa using hn) hp
    | more r ih₁ ih₂ =>
      have hr₁ : p ^ r ≤ p ^ (r + 2) := Nat.pow_le_pow_right hp.pos (by omega)
      have hr₂ : p ^ (r + 1) ≤ p ^ (r + 2) := Nat.pow_le_pow_right hp.pos (by omega)
      have hr₃ : p ≤ p ^ (r + 2) := Nat.le_self_pow (by omega) p
      rw [← f.toEigenform_toCuspForm, ← g.toEigenform_toCuspForm,
        f.toEigenform.qExpansion_coeff_prime_pow_add_two f.toEigenform_qExpansion_coeff_one hp r,
        g.toEigenform.qExpansion_coeff_prime_pow_add_two g.toEigenform_qExpansion_coeff_one hp r,
        toEigenform_toCuspForm, toEigenform_toCuspForm, toEigenform_χ, toEigenform_χ,
        ih₁ (hr₁.trans hn), ih₂ (hr₂.trans hn), h p (hr₃.trans hn) hp, hχ]
  | coprime a b ha hb hab iha ihb =>
    rw [← f.toEigenform_toCuspForm, ← g.toEigenform_toCuspForm,
      f.toEigenform.qExpansion_coeff_mul f.toEigenform_qExpansion_coeff_one hab,
      g.toEigenform.qExpansion_coeff_mul g.toEigenform_qExpansion_coeff_one hab,
      toEigenform_toCuspForm, toEigenform_toCuspForm,
      iha ((Nat.le_mul_of_pos_right a (by omega)).trans hn),
      ihb ((Nat.le_mul_of_pos_left b (by omega)).trans hn)]

/-- **A better Sturm bound for newforms** (LMFDB `cmf.sturm_bound`): two newforms of level `N`,
weight `k` and the same character whose `q`-expansions agree up to an index `m` are equal as soon
as every prime `p ≤ B(M_k(N, χ))` is at most `m`. When the Sturm bound is at least `2`, the least
such `m` is the largest prime not exceeding it, which is smaller than the Sturm bound whenever the
latter is composite. -/
lemma eq_of_coeff_eq_of_forall_prime_le (hχ : f.χ = g.χ) {m : ℕ}
    (hm : ∀ p ≤ ModularForm.sturmBound N k, p.Prime → p ≤ m) (h : ∀ n ≤ m,
    (qExpansion 1 f.toCuspForm).coeff n = (qExpansion 1 g.toCuspForm).coeff n) : f = g :=
  eq_of_forall_prime_le_sturmBound hχ fun p hp hpp ↦ h p (hm p hp hpp)

end HeckeRing.GL2.Newform
