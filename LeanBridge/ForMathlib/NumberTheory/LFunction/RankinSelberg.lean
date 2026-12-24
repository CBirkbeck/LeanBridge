import LeanBridge.ForMathlib.NumberTheory.LFunction.ExteriorPower

/-!
# Rankin–Selberg products of L-functions

Let `L` and `L'` be analytic L-functions (`AnalyticLFunction`) of degrees `d` and `d'` and
conductors `N` and `N'`, with Satake parameters `α₁(p), …, α_d(p)` and `β₁(p), …, β_{d'}(p)` at a
prime `p ∤ N N'`. If they come from automorphic representations of `GL(d)` and `GL(d')`, the
L-function of the tensor product of these representations, the Rankin–Selberg product of `L` and
`L'` (LMFDB `lfunction.underlying_object`), has at `p ∤ N N'` the Euler factor

`L_p(T, L × L') = ∏ᵢ ∏ⱼ (1 - αᵢ(p) βⱼ(p) T)`.

As for symmetric and exterior powers (`AnalyticLFunction.IsSymmetricPower`,
`AnalyticLFunction.IsExteriorPower`), an analytic L-function `M` is the Rankin–Selberg product of
`L` and `L'` when its Euler factors at the primes `p ∤ N N'` are these. The Euler factors at the
primes `p ∣ N N'` are not constrained, and the existence of `M`, that is the analytic continuation
and the functional equation of `L(s, L × L')`, is not formalised here. The degree of `M` is `d d'`,
the product is symmetric in `L` and `L'`, and the product of `L` with the Riemann zeta function,
whose only Satake parameter is `1`, is `L`.

## Main definitions

* `AnalyticLFunction.rankinSelbergSatakeParameters` (LMFDB `lfunction.underlying_object`): the
  products `αᵢ βⱼ` of the Satake parameters of two analytic L-functions.
* `AnalyticLFunction.rankinSelbergEulerFactor` (LMFDB `lfunction.underlying_object`): the Euler
  factor `∏ᵢ ∏ⱼ (1 - αᵢ βⱼ T)` of the Rankin–Selberg product at a prime dividing neither conductor.
* `AnalyticLFunction.IsRankinSelbergProduct` (LMFDB `lfunction.underlying_object`): an analytic
  L-function is the Rankin–Selberg product of two others.

## Main results

* `AnalyticLFunction.card_rankinSelbergSatakeParameters`: there are `r r'` products of one of `r`
  Satake parameters and one of `r'`.
* `AnalyticLFunction.IsRankinSelbergProduct.symm`: the Rankin–Selberg product is symmetric.
* `AnalyticLFunction.satakeParameters_zeta`: the only Satake parameter of the Riemann zeta function
  at a prime is `1`.
* `AnalyticLFunction.isRankinSelbergProduct_zeta`: the Rankin–Selberg product of an analytic
  L-function with the Riemann zeta function is the L-function itself.
* `AnalyticLFunction.IsRankinSelbergProduct.degree_eq`: the Rankin–Selberg product of analytic
  L-functions of degrees `d` and `d'` has degree `d d'`.
-/

open Polynomial

open scoped PowerSeries

namespace AnalyticLFunction

variable {L L' M : AnalyticLFunction} {p : ℕ}

variable (L L' p) in
/-- The **Satake parameters of the Rankin–Selberg product** (LMFDB `lfunction.underlying_object`)
of two analytic L-functions `L` and `L'` at `p`: the products `αᵢ βⱼ` of a Satake parameter `αᵢ`
of `L` and a Satake parameter `βⱼ` of `L'` at `p`, one for each pair `(i, j)` of indices. -/
noncomputable def rankinSelbergSatakeParameters : Multiset ℂ :=
  (L.satakeParameters p ×ˢ L'.satakeParameters p).map fun x ↦ x.1 * x.2

variable (L L' p) in
/-- The **Euler factor of the Rankin–Selberg product** (LMFDB `lfunction.underlying_object`) of two
analytic L-functions `L` and `L'` at a prime `p` dividing neither conductor:
`∏ᵢ ∏ⱼ (1 - αᵢ βⱼ T)`, for the Satake parameters `αᵢ` of `L` and `βⱼ` of `L'` at `p`. -/
noncomputable def rankinSelbergEulerFactor : ℂ[X] :=
  ((L.rankinSelbergSatakeParameters L' p).map fun m ↦ 1 - C m * X).prod

variable (L L' M) in
/-- An analytic L-function `M` is the **Rankin–Selberg product** `L(s, L × L')` of two analytic
L-functions `L` and `L'` of conductors `N` and `N'` (LMFDB `lfunction.underlying_object`), the
L-function of the tensor product of their representations, if its Euler factor at every prime
`p ∤ N N'` is `∏ᵢ ∏ⱼ (1 - αᵢ βⱼ T)`, for the Satake parameters `αᵢ` of `L` and `βⱼ` of `L'` at `p`.
As for symmetric powers (`AnalyticLFunction.IsSymmetricPower`), the Euler factors at the primes
dividing `N N'` need more information than `L` and `L'` and are not constrained, and the existence
of `M` is not formalised. -/
def IsRankinSelbergProduct : Prop :=
  ∀ p : ℕ, p.Prime → ¬p ∣ L.conductor * L'.conductor →
    M.eulerFactor p = L.rankinSelbergEulerFactor L' p

/-- **There are `r r'` Satake parameters of the Rankin–Selberg product** at `p` when the two
L-functions have `r` and `r'` Satake parameters at `p`. -/
lemma card_rankinSelbergSatakeParameters : (L.rankinSelbergSatakeParameters L' p).card =
    (L.satakeParameters p).card * (L'.satakeParameters p).card := by
  rw [rankinSelbergSatakeParameters, Multiset.card_map, Multiset.card_product]

lemma zero_notMem_rankinSelbergSatakeParameters :
    (0 : ℂ) ∉ L.rankinSelbergSatakeParameters L' p := by
  intro h
  rcases Multiset.mem_map.mp h with ⟨_, hx, h₀⟩
  rcases Multiset.mem_product.mp hx with ⟨hx₁, hx₂⟩
  exact mul_ne_zero (ne_zero_of_mem_satakeParameters hx₁) (ne_zero_of_mem_satakeParameters hx₂) h₀

variable (L L' p) in
lemma rankinSelbergSatakeParameters_comm :
    L.rankinSelbergSatakeParameters L' p = L'.rankinSelbergSatakeParameters L p := by
  rw [rankinSelbergSatakeParameters, rankinSelbergSatakeParameters,
    ← Multiset.map_swap_product, Multiset.map_map]
  exact Multiset.map_congr rfl fun _ _ ↦ mul_comm _ _

variable (L L' p) in
lemma rankinSelbergEulerFactor_comm :
    L.rankinSelbergEulerFactor L' p = L'.rankinSelbergEulerFactor L p := by
  rw [rankinSelbergEulerFactor, rankinSelbergEulerFactor, rankinSelbergSatakeParameters_comm]

lemma natDegree_rankinSelbergEulerFactor :
    (L.rankinSelbergEulerFactor L' p).natDegree = (L.rankinSelbergSatakeParameters L' p).card :=
  natDegree_multiset_prod_one_sub_C_mul_X zero_notMem_rankinSelbergSatakeParameters

/-- **The Rankin–Selberg product is symmetric**: the Rankin–Selberg product of `L` and `L'` is the
Rankin–Selberg product of `L'` and `L`. -/
lemma IsRankinSelbergProduct.symm (h : L.IsRankinSelbergProduct L' M) :
    L'.IsRankinSelbergProduct L M :=
  fun p hp hpN ↦ by rw [h p hp (mul_comm L'.conductor L.conductor ▸ hpN),
    rankinSelbergEulerFactor_comm]

lemma eulerPolynomial_zeta (hp : p.Prime) : zeta.eulerPolynomial p = 1 - X :=
  eulerPolynomial_eq hp <| by
    rw [mul_comm, coe_sub, coe_one, coe_X]
    exact PowerSeries.mk_one_mul_one_sub_eq_one ℂ

/-- **The only Satake parameter of the Riemann zeta function at a prime is `1`**: its Euler factor
is `1 - T`. -/
lemma satakeParameters_zeta (hp : p.Prime) : zeta.satakeParameters p = {1} := by
  rw [satakeParameters, eulerPolynomial_zeta hp, ← neg_sub, ← C_1, roots_neg, roots_X_sub_C,
    Multiset.map_singleton, inv_one]

variable (L) in
lemma rankinSelbergSatakeParameters_zeta (hp : p.Prime) :
    L.rankinSelbergSatakeParameters zeta p = L.satakeParameters p := by
  rw [rankinSelbergSatakeParameters, satakeParameters_zeta hp, ← Multiset.cons_zero,
    Multiset.product_cons, Multiset.product_zero, add_zero, Multiset.map_map]
  simp

variable (L) in
/-- **The Rankin–Selberg product of an analytic L-function with the Riemann zeta function is the
L-function itself**: the only Satake parameter of `ζ` at a prime is `1`. -/
lemma isRankinSelbergProduct_zeta : L.IsRankinSelbergProduct zeta L :=
  fun _ hp _ ↦ by rw [rankinSelbergEulerFactor, rankinSelbergSatakeParameters_zeta L hp,
    prod_one_sub_C_mul_X_satakeParameters, coe_eulerPolynomial hp]

/-- **The Rankin–Selberg product of analytic L-functions of degrees `d` and `d'` has degree
`d d'`**: at a prime dividing none of the three conductors, both sides are the degree of the Euler
factor, a product of `d d'` factors `1 - m T` with `m ≠ 0`. -/
lemma IsRankinSelbergProduct.degree_eq (h : L.IsRankinSelbergProduct L' M) :
    M.degree = L.degree * L'.degree := by
  rcases Nat.exists_infinite_primes (L.conductor * L'.conductor * M.conductor + 1) with ⟨p, hpN, hp⟩
  have hp' : ¬p ∣ L.conductor * L'.conductor * M.conductor :=
    Nat.not_dvd_of_pos_of_lt (Nat.mul_pos (Nat.mul_pos L.selbergData.conductor_pos
      L'.selbergData.conductor_pos) M.selbergData.conductor_pos) hpN
  have hpLL' : ¬p ∣ L.conductor * L'.conductor :=
    fun h ↦ hp' (h.mul_right _)
  rw [← natDegree_eulerPolynomial hp fun h ↦ hp' (h.mul_left _),
    ← card_satakeParameters hp fun h ↦ hpLL' (h.mul_right _),
    ← card_satakeParameters hp fun h ↦ hpLL' (h.mul_left _), ← card_rankinSelbergSatakeParameters,
    ← natDegree_rankinSelbergEulerFactor,
    coe_inj.mp <| (coe_eulerPolynomial hp).trans (h p hp hpLL')]

end AnalyticLFunction
