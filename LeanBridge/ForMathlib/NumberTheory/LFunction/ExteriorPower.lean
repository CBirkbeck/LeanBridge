import LeanBridge.ForMathlib.NumberTheory.LFunction.SymmetricPower

/-!
# Exterior powers of an L-function

Let `L` be an analytic L-function (`AnalyticLFunction`) of degree `d` and conductor `N`, with Satake
parameters `α₁(p), …, α_d(p)` at a prime `p ∤ N`, the reciprocal roots of its Euler factor
`L_p(T) = ∏ⱼ (1 - αⱼ(p) T)`. If `L` comes from an automorphic representation of `GL(d)`, the
L-function of the `n`-th exterior power of that representation (LMFDB `lfunction.underlying_object`)
has at `p ∤ N` the Euler factor

`L_p(T, ∧ⁿ) = ∏ (1 - α_{i₁}(p) ⋯ α_{iₙ}(p) T)`,

the product over the `n`-element sets `{i₁, …, iₙ}` of indices. As for symmetric powers
(`AnalyticLFunction.IsSymmetricPower`), an analytic L-function `M` is the `n`-th exterior power of
`L` when its Euler factors at the primes `p ∤ N` are these. The Euler factors at the primes `p ∣ N`
need more information on the representation than `L`, and are not constrained. The existence of
`M`, that is the analytic continuation and the functional equation of `L(s, ∧ⁿ)`, is a question of
functoriality, which is not formalised here. The degree of `M` is the number `d.choose n` of
`n`-element sets of indices, the first exterior power of `L` is `L`, the zeroth exterior power of
`L` is the Riemann zeta function, and at `p ∤ N` the top exterior power has the Euler factor
`1 - χ(p) T`, where `χ` is the central character of `L`.

## Main definitions

* `AnalyticLFunction.exteriorPowerSatakeParameters` (LMFDB `lfunction.underlying_object`): the
  products of the Satake parameters over the `n`-element sets of indices.
* `AnalyticLFunction.exteriorPowerEulerFactor` (LMFDB `lfunction.underlying_object`): the Euler
  factor `∏ (1 - α_{i₁} ⋯ α_{iₙ} T)` of the `n`-th exterior power at a prime not dividing the
  conductor.
* `AnalyticLFunction.IsExteriorPower` (LMFDB `lfunction.underlying_object`): an analytic L-function
  is the `n`-th exterior power of another.

## Main results

* `AnalyticLFunction.card_exteriorPowerSatakeParameters`: there are `r.choose n` products of `n`
  of `r` Satake parameters.
* `AnalyticLFunction.isExteriorPower_one`: an analytic L-function is its own first exterior power.
* `AnalyticLFunction.isExteriorPower_zero_zeta`: the Riemann zeta function is the zeroth exterior
  power of every analytic L-function.
* `AnalyticLFunction.IsExteriorPower.degree_eq`: the `n`-th exterior power of an analytic
  L-function of degree `d` has degree `d.choose n`.
* `AnalyticLFunction.IsCentralCharacter.prod_satakeParameters`: at a prime not dividing the
  conductor, the product of the Satake parameters is the value of the central character.
* `AnalyticLFunction.IsExteriorPower.eulerFactor_eq_of_isCentralCharacter`: at a prime `p` not
  dividing the conductor, the top exterior power has the Euler factor `1 - χ(p) T`.
-/

open Polynomial

open scoped PowerSeries

lemma Polynomial.natDegree_multiset_prod_one_sub_C_mul_X {R : Type*} [CommRing R] [IsDomain R]
    {s : Multiset R} (hs : (0 : R) ∉ s) : (s.map fun m ↦ 1 - C m * X).prod.natDegree = s.card := by
  have h (m : R) (hm : m ∈ s) : (natDegree ∘ fun a ↦ 1 - C a * X) m = 1 := by
    have hm₀ : m ≠ 0 :=
      ne_of_mem_of_not_mem hm hs
    rw [Function.comp_apply, natDegree_sub_eq_right_of_natDegree_lt (by simp [hm₀]),
      natDegree_C_mul_X m hm₀]
  rw [natDegree_multiset_prod, Multiset.map_map, Multiset.map_congr rfl h, Multiset.map_const',
    Multiset.sum_replicate, smul_eq_mul, mul_one]
  intro h₀
  rcases Multiset.mem_map.mp h₀ with ⟨_, -, hm⟩
  simpa using congrArg (fun q : R[X] ↦ q.coeff 0) hm

namespace AnalyticLFunction

variable {L : AnalyticLFunction} {n p : ℕ} {M : AnalyticLFunction}
  {χ : DirichletCharacter ℂ L.conductor}

variable (L n p) in
/-- The **Satake parameters of the `n`-th exterior power** (LMFDB `lfunction.underlying_object`) of
an analytic L-function at `p`: the products `α_{i₁} ⋯ α_{iₙ}` of its Satake parameters
`α₁, …, α_r` over the `n`-element sets `{i₁, …, iₙ}` of indices, of which there are `r.choose n`
(`card_exteriorPowerSatakeParameters`). The indices are the positions of the parameters in the
multiset of Satake parameters, so that a repeated parameter is counted as often as it occurs. -/
noncomputable def exteriorPowerSatakeParameters : Multiset ℂ :=
  ((L.satakeParameters p).powersetCard n).map Multiset.prod

variable (L n p) in
/-- The **Euler factor of the `n`-th exterior power** (LMFDB `lfunction.underlying_object`) of an
analytic L-function at a prime `p` not dividing its conductor: `∏ (1 - α_{i₁} ⋯ α_{iₙ} T)`, the
product over the `n`-element sets `{i₁, …, iₙ}` of indices of the Satake parameters at `p`. -/
noncomputable def exteriorPowerEulerFactor : ℂ[X] :=
  ((L.exteriorPowerSatakeParameters n p).map fun m ↦ 1 - C m * X).prod

variable (L n M) in
/-- An analytic L-function `M` is the **`n`-th exterior power** `L(s, ∧ⁿ)` of an analytic
L-function `L` (LMFDB `lfunction.underlying_object`) if its Euler factor at every prime `p` not
dividing the conductor of `L` is `∏ (1 - α_{i₁} ⋯ α_{iₙ} T)`, the product over the `n`-element
sets `{i₁, …, iₙ}` of indices of the Satake parameters of `L` at `p`. As for symmetric powers
(`AnalyticLFunction.IsSymmetricPower`), the Euler factors at the primes dividing the conductor of
`L` need more information than `L` and are not constrained, and the existence of `M`, a question
of functoriality, is not formalised. -/
def IsExteriorPower : Prop :=
  ∀ p : ℕ, p.Prime → ¬p ∣ L.conductor → M.eulerFactor p = L.exteriorPowerEulerFactor n p

/-- **There are `r.choose n` products of `n` of `r` Satake parameters**, one for each `n`-element
set of indices. -/
lemma card_exteriorPowerSatakeParameters :
    (L.exteriorPowerSatakeParameters n p).card = (L.satakeParameters p).card.choose n := by
  rw [exteriorPowerSatakeParameters, Multiset.card_map, Multiset.card_powersetCard]

lemma zero_notMem_satakeParameters : (0 : ℂ) ∉ L.satakeParameters p :=
  fun h ↦ ne_zero_of_mem_satakeParameters h rfl

lemma zero_notMem_exteriorPowerSatakeParameters :
    (0 : ℂ) ∉ L.exteriorPowerSatakeParameters n p := by
  intro h
  rcases Multiset.mem_map.mp h with ⟨_, hs, h₀⟩
  exact Multiset.prod_ne_zero (fun h ↦ zero_notMem_satakeParameters
    (Multiset.mem_of_le (Multiset.mem_powersetCard.mp hs).1 h)) h₀

lemma exteriorPowerSatakeParameters_zero : L.exteriorPowerSatakeParameters 0 p = {1} := by
  simp [exteriorPowerSatakeParameters]

lemma exteriorPowerSatakeParameters_one :
    L.exteriorPowerSatakeParameters 1 p = L.satakeParameters p := by
  simp [exteriorPowerSatakeParameters, Multiset.powersetCard_one]

lemma exteriorPowerEulerFactor_zero : L.exteriorPowerEulerFactor 0 p = 1 - X := by
  simp [exteriorPowerEulerFactor, exteriorPowerSatakeParameters_zero]

lemma exteriorPowerEulerFactor_one : L.exteriorPowerEulerFactor 1 p = L.eulerPolynomial p := by
  rw [exteriorPowerEulerFactor, exteriorPowerSatakeParameters_one,
    prod_one_sub_C_mul_X_satakeParameters]

lemma natDegree_exteriorPowerEulerFactor :
    (L.exteriorPowerEulerFactor n p).natDegree = (L.exteriorPowerSatakeParameters n p).card :=
  natDegree_multiset_prod_one_sub_C_mul_X zero_notMem_exteriorPowerSatakeParameters

variable (L) in
/-- **An analytic L-function is its own first exterior power**: the products of one Satake
parameter are the Satake parameters. -/
lemma isExteriorPower_one : L.IsExteriorPower 1 L :=
  fun _ hp _ ↦ by rw [exteriorPowerEulerFactor_one, coe_eulerPolynomial hp]

variable (L) in
/-- **The Riemann zeta function is the zeroth exterior power of every analytic L-function**: the
only product of no Satake parameters is `1`, which gives the Euler factors `1 - T` of `ζ`. -/
lemma isExteriorPower_zero_zeta : L.IsExteriorPower 0 zeta :=
  fun p hp hpN ↦ by
    rw [exteriorPowerEulerFactor_zero, L.isSymmetricPower_zero_zeta p hp hpN,
      symmetricPowerEulerFactor_zero]

/-- **The `n`-th exterior power of an analytic L-function of degree `d` has degree `d.choose n`**:
at a prime dividing neither conductor, both sides are the degree of the Euler factor, a product of
`d.choose n` factors `1 - m T` with `m ≠ 0`. -/
lemma IsExteriorPower.degree_eq (h : L.IsExteriorPower n M) : M.degree = L.degree.choose n := by
  rcases Nat.exists_infinite_primes (L.conductor * M.conductor + 1) with ⟨p, hpN, hp⟩
  have hpL : ¬p ∣ L.conductor :=
    Nat.not_dvd_of_pos_of_lt L.selbergData.conductor_pos
      ((Nat.le_mul_of_pos_right _ M.selbergData.conductor_pos).trans_lt hpN)
  have hpM : ¬p ∣ M.conductor :=
    Nat.not_dvd_of_pos_of_lt M.selbergData.conductor_pos
      ((Nat.le_mul_of_pos_left _ L.selbergData.conductor_pos).trans_lt hpN)
  rw [← natDegree_eulerPolynomial hp hpM, ← card_satakeParameters hp hpL,
    ← card_exteriorPowerSatakeParameters, ← natDegree_exteriorPowerEulerFactor,
    coe_inj.mp <| (coe_eulerPolynomial hp).trans (h p hp hpL)]

lemma exteriorPowerSatakeParameters_degree (hp : p.Prime) (hpN : ¬p ∣ L.conductor) :
    L.exteriorPowerSatakeParameters L.degree p = {(L.satakeParameters p).prod} := by
  rw [exteriorPowerSatakeParameters, ← card_satakeParameters hp hpN, Multiset.powersetCard_self,
    Multiset.map_singleton]

/-- **At a prime not dividing the conductor, the product of the Satake parameters is `χ(p)`**, for
the central character `χ`: the coefficient of `T ^ d` of `L_p(T) = ∏ⱼ (1 - αⱼ(p) T)`, of degree
`d`, is `(-1) ^ d ∏ⱼ αⱼ(p)`, and it is `(-1) ^ d χ(p)`. -/
lemma IsCentralCharacter.prod_satakeParameters (hχ : L.IsCentralCharacter χ) (hp : p.Prime)
    (hpN : ¬p ∣ L.conductor) : (L.satakeParameters p).prod = χ p := by
  have h :
      (L.eulerPolynomial p).coeff L.degree = (-1) ^ L.degree * (L.satakeParameters p).prod := by
    rw [← prod_one_sub_C_mul_X_satakeParameters, ← card_satakeParameters hp hpN,
      ← Multiset.prod_map_neg,
      ← natDegree_multiset_prod_one_sub_C_mul_X zero_notMem_satakeParameters, coeff_natDegree,
      leadingCoeff_multiset_prod, Multiset.map_map]
    refine congrArg Multiset.prod (Multiset.map_congr rfl fun α hα ↦ ?_)
    have e : (1 - C α * X : ℂ[X]) = C (-α) * X + C 1 := by
      rw [C_neg, C_1]
      ring1
    rw [Function.comp_apply, e]
    exact leadingCoeff_linear (neg_ne_zero.mpr (ne_zero_of_mem_satakeParameters hα))
  have hχp : (L.eulerPolynomial p).coeff L.degree = (-1) ^ L.degree * χ p := by
    rw [← Polynomial.coeff_coe, coe_eulerPolynomial hp, hχ p hp]
  exact mul_left_cancel₀ (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (h.symm.trans hχp)

/-- **The top exterior power has the Euler factor `1 - χ(p) T`** at every prime `p` not dividing
the conductor, for the central character `χ`: its only Satake parameter is the product of the `d`
Satake parameters, which is `χ(p)`. -/
lemma IsExteriorPower.eulerFactor_eq_of_isCentralCharacter (h : L.IsExteriorPower L.degree M)
    (hχ : L.IsCentralCharacter χ) (hp : p.Prime) (hpN : ¬p ∣ L.conductor) :
    M.eulerFactor p = ((1 - C (χ p) * X : ℂ[X]) : ℂ⟦X⟧) := by
  rw [h p hp hpN, exteriorPowerEulerFactor, exteriorPowerSatakeParameters_degree hp hpN,
    hχ.prod_satakeParameters hp hpN, Multiset.map_singleton, Multiset.prod_singleton]

end AnalyticLFunction
