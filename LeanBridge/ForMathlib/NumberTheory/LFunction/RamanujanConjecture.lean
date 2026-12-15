import LeanBridge.ForMathlib.NumberTheory.LFunction.Dirichlet

/-!
# The Ramanujan conjecture for analytic L-functions

For `re s > 1`, an analytic L-function of degree `d` and conductor `N` is the product of its Euler
factors `L_p(s) = ∏ₙ (1 - αₙ(p) p ^ (-s))⁻¹` over the reciprocal roots `αₙ(p)` of the polynomial
Euler factor (`AnalyticLFunction.satakeParameters`), of which there are `d` for `p ∤ N` and fewer
than `d` for `p ∣ N`. The LMFDB (`lfunction.euler_product`) expects moreover that `|αₙ(p)| = 1` for
`p ∤ N` and `|αₙ(p)| ≤ 1` for `p ∣ N`. This is the **Ramanujan conjecture** for the L-function, in
its analytic normalisation, whose central point is `s = 1 / 2`. It is the Ramanujan bound in the
temperedness axiom of Farmer, Pitale, Ryan and Schmidt, who ask for more at the primes `p ∣ N`,
where `|αₙ(p)|` should be a power of `p ^ (-1 / 2)`.

The conjecture is stated here and not proved. It is open in general, for instance for the
L-functions of Maass cusp forms. It holds for the L-function of a primitive Dirichlet character `χ`,
whose only reciprocal root at a prime `p ∤ N` is `χ(p)`, and for the Riemann zeta function.

## Main definitions

* `AnalyticLFunction.RamanujanConjecture` (LMFDB `lfunction.euler_product`): the Ramanujan
  conjecture for an analytic L-function.
* `AnalyticLFunction.GeneralizedRamanujanConjecture` (LMFDB `lfunction.euler_product`): the
  Ramanujan conjecture for every analytic L-function.

## Main results

* `AnalyticLFunction.ramanujanConjecture_dirichlet`: the L-functions of primitive Dirichlet
  characters satisfy the Ramanujan conjecture.
* `AnalyticLFunction.ramanujanConjecture_zeta`: the Riemann zeta function satisfies the Ramanujan
  conjecture.

## References

* D. W. Farmer, A. Pitale, N. C. Ryan and R. Schmidt, *Analytic L-functions: definitions, theorems,
  and connections*, arXiv:1711.10375, Section 2.1, Axiom 4.
-/

open DirichletCharacter Polynomial

namespace AnalyticLFunction

variable (L : AnalyticLFunction) {N p : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
  (hχ : χ.IsPrimitive) {α : ℂ}

/-- The **Ramanujan conjecture** (LMFDB `lfunction.euler_product`) for an analytic L-function of
conductor `N`: the reciprocal roots `αₙ(p)` of its Euler factors
`L_p(s) = ∏ₙ (1 - αₙ(p) p ^ (-s))⁻¹` (`satakeParameters`) satisfy `|αₙ(p)| = 1` for every prime
`p ∤ N` and `|αₙ(p)| ≤ 1` for every prime `p ∣ N`. -/
def RamanujanConjecture : Prop :=
  ∀ p : ℕ, p.Prime → ∀ α ∈ L.satakeParameters p,
    (¬p ∣ L.conductor → ‖α‖ = 1) ∧ (p ∣ L.conductor → ‖α‖ ≤ 1)

/-- The **generalized Ramanujan conjecture** (LMFDB `lfunction.euler_product`): every analytic
L-function satisfies the Ramanujan conjecture, that is, the reciprocal roots of its Euler factors
have absolute value `1` at the primes not dividing the conductor and at most `1` at the others. -/
def GeneralizedRamanujanConjecture : Prop :=
  ∀ L : AnalyticLFunction, L.RamanujanConjecture

lemma eq_of_mem_satakeParameters_dirichlet (hp : p.Prime)
    (hα : α ∈ (dirichlet hχ).satakeParameters p) : α = χ p := by
  rcases Multiset.mem_map.mp hα with ⟨r, hr, rfl⟩
  rw [eulerPolynomial_dirichlet hχ hp, mem_roots', IsRoot.def, eval_sub, eval_one, eval_mul, eval_C,
    eval_X, sub_eq_zero] at hr
  exact inv_eq_of_mul_eq_one_left hr.2.symm

/-- **The Ramanujan conjecture holds for Dirichlet L-functions**: the only reciprocal root of the
Euler factor of `L(s, χ)` at a prime `p`, for a primitive character `χ` modulo `N`, is the root of
unity `χ(p)` for `p ∤ N`, and there is none for `p ∣ N`. -/
lemma ramanujanConjecture_dirichlet : (dirichlet hχ).RamanujanConjecture := by
  intro p hp α hα
  rw [eq_of_mem_satakeParameters_dirichlet hχ hp hα]
  exact ⟨fun hpN ↦ χ.unit_norm_eq_one ((ZMod.isUnit_prime_iff_not_dvd hp).mpr hpN).unit,
    fun _ ↦ χ.norm_le_one p⟩

/-- **The Ramanujan conjecture holds for the Riemann zeta function**, the L-function of the
character modulo `1`. -/
lemma ramanujanConjecture_zeta : zeta.RamanujanConjecture :=
  dirichlet_eq_zeta isPrimitive_one_level_one rfl ▸ ramanujanConjecture_dirichlet _

end AnalyticLFunction
