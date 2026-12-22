import LeanBridge.ForMathlib.AlgebraicGeometry.GenusTwo.IgusaIntegrality
import TauCeti.RingTheory.Polynomial.Resultant.RootCoordinates
import TauCeti.RingTheory.Polynomial.Resultant.Trinomial

/-!
# The Igusa invariants at the prime `2`: examples

Three genus two equations over `ℤ` illustrate the Igusa invariants `J₂, J₄, J₆, J₈, J₁₀` (LMFDB
`g2c.igusa_invariants`) at the prime `2`. The equations `y² + y = x⁵` and `y² + y = x⁶ + x⁵` have
the integral Igusa invariants `(0, 0, 0, 0, 3125)` and `(-120, 330, 320, -36825, -8539)`. Their
discriminants `3125` and `-8539` are odd, so that both reduce to genus two curves over `𝔽₂`, and
their invariants agree modulo `2` except for `J₈`: modulo `2`, the invariant `J₈`, which is
`(J₂J₆ - J₄²) / 4` when `2` is invertible, is not determined by the others. The invariants
`(0, 0, 0, 0, 200000)` of `y² + y = 2x⁵` normalise to `(0, 0, 0, 0, 2)`, so that the prime `2`
divides its normalised `J₁₀`, while over `ℚ(2^(1/5))` it becomes `y² + y = x⁵`.

## Main definitions

* `HyperellipticEquation.xPowFive`, `HyperellipticEquation.xPowSixAddXPowFive` and
  `HyperellipticEquation.twoMulXPowFive`: the equations `y² + y = x⁵`, `y² + y = x⁶ + x⁵` and
  `y² + y = 2x⁵` over `ℤ`.

## Main results

* `HyperellipticEquation.igusa_toRat_xPowFive`,
  `HyperellipticEquation.igusa_toRat_xPowSixAddXPowFive` and
  `HyperellipticEquation.igusa_toRat_twoMulXPowFive` (LMFDB `g2c.igusa_invariants`): the Igusa
  invariants of the three equations.
* `HyperellipticEquation.igusa_xPowFive_modEq_igusa_xPowSixAddXPowFive_iff` (LMFDB
  `g2c.igusa_invariants`): the invariants of `y² + y = x⁵` and `y² + y = x⁶ + x⁵` agree modulo `2`
  except for `J₈`.
* `HyperellipticEquation.normalizeWeighted_igusa_twoMulXPowFive` (LMFDB `g2c.igusa_invariants`): the
  normalised Igusa invariants of `y² + y = 2x⁵` are `(0, 0, 0, 0, 2)`.

## References

* J.-I. Igusa, *Arithmetic variety of moduli for genus two*, Ann. of Math. 72 (1960), 612–649.
-/

open Polynomial

namespace Polynomial

/-- The discriminant of `cx⁵ + 1` as a binary sextic. -/
private lemma binaryDiscr_C_mul_X_pow_five_add_C_one {c : ℤ} (hc : c ≠ 0) :
    (C c * X ^ 5 + C 1).binaryDiscr 6 = 3125 * c ^ 6 := by
  have hd : (C c * X ^ 5 + C 1).natDegree = 5 := by
    rw [natDegree_add_C, natDegree_C_mul_X_pow 5 c hc]
  have hr : (C c * X ^ 5 + C 1).reverse = X ^ 5 - C (-c) := by
    rw [reverse_add_C, reverse_mul_X_pow, reverse_C, natDegree_C_mul_X_pow 5 c hc, C_neg, C_1]
    ring1
  rw [binaryDiscr_of_natDegree_add_one_eq (by rw [hd]), leadingCoeff, hd,
    ← discr_reverse _ (by simp), hr, discr_X_pow_sub_C, coeff_add, coeff_C_mul_X_pow, coeff_C]
  norm_num
  ring1

/-- The discriminant of `4x⁶ + 4x⁵ + 1` as a binary sextic, from that of `x⁶ + 4x + 4`. -/
private lemma binaryDiscr_C_four_mul_X_pow_six_add_C_four_mul_X_pow_five_add_C_one :
    (C 4 * X ^ 6 + C 4 * X ^ 5 + C 1 : ℤ[X]).binaryDiscr 6 = -34975744 := by
  have hd : (C 4 * X ^ 6 + C 4 * X ^ 5 + C 1 : ℤ[X]).natDegree = 6 := by
    compute_degree!
  have hr : (C 4 * X ^ 6 + C 4 * X ^ 5 + C 1 : ℤ[X]).reverse = X ^ 6 + C 4 * X + C 4 := by
    rw [reverse, hd, reflect_add, reflect_add, reflect_C_mul_X_pow, reflect_C_mul_X_pow, reflect_C]
    simp
    ring1
  rw [binaryDiscr_of_natDegree_eq hd, ← discr_reverse _ (by simp), hr,
    discr_X_pow_add_C_mul_X_add_C (by norm_num)]
  norm_num

/-- The numerators of the Igusa invariants of a sextic `ax⁶ + bx⁵ + 1`. -/
private lemma binaryIgusaNum_of_coeff {p : ℤ[X]} (a : ℤ) (hp : ∀ j, j ≠ 0 → j < 5 → p.coeff j = 0)
    (h0 : p.coeff 0 = 1) (h6 : p.coeff 6 = a) {k : Fin 5} (hk : k ≠ 4) :
    p.binaryIgusaNum k = ![-120 * a, 2640 * a ^ 2, 5120 * a ^ 3, -9427200 * a ^ 4, 0] k := by
  rcases (by fin_cases k <;> simp at hk ⊢ : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with
    rfl | rfl | rfl | rfl
  all_goals simp only [binaryIgusaNum, Matrix.cons_val]
  all_goals simp only [hp 1 one_ne_zero (by norm_num), hp 2 two_ne_zero (by norm_num),
    hp 3 three_ne_zero (by norm_num), hp 4 four_ne_zero (by norm_num), h0, h6]
  all_goals ring1

end Polynomial

namespace HyperellipticEquation

/-- The genus two Weierstrass equation `y² + y = x⁵` over `ℤ`. -/
noncomputable def xPowFive : HyperellipticEquation 2 ℤ :=
  ⟨1, X ^ 5, by compute_degree!, by compute_degree!⟩

/-- The genus two Weierstrass equation `y² + y = x⁶ + x⁵` over `ℤ`. -/
noncomputable def xPowSixAddXPowFive : HyperellipticEquation 2 ℤ :=
  ⟨1, X ^ 6 + X ^ 5, by compute_degree!, by compute_degree!⟩

/-- The genus two Weierstrass equation `y² + y = 2x⁵` over `ℤ`. -/
noncomputable def twoMulXPowFive : HyperellipticEquation 2 ℤ :=
  ⟨1, C 2 * X ^ 5, by compute_degree!, by compute_degree!⟩

/-- The discriminant `Δ` of an integral genus two equation from that of its sextic `4f + h²`. -/
private lemma toModel_Δ_eq {E : HyperellipticEquation 2 ℤ} {d : ℤ}
    (h : E.simplifiedPolynomial.binaryDiscr 6 = 4096 * d) : E.toModel.Δ = d := by
  have h' : (2 : ℚ) ^ (4 * 2 + 4) * E.toModel.Δ = (E.simplifiedPolynomial.binaryDiscr 6 : ℚ) := by
    rw [← discriminant_toRat]
    exact E.two_pow_mul_discriminant_toRat
  rw [h] at h'
  norm_num at h'
  exact h'

private lemma simplifiedPolynomial_xPowFive :
    xPowFive.simplifiedPolynomial = C 4 * X ^ 5 + C 1 := by
  simp [simplifiedPolynomial, xPowFive]

private lemma simplifiedPolynomial_xPowSixAddXPowFive :
    xPowSixAddXPowFive.simplifiedPolynomial = C 4 * X ^ 6 + C 4 * X ^ 5 + C 1 := by
  simp [simplifiedPolynomial, xPowSixAddXPowFive]
  ring1

private lemma simplifiedPolynomial_twoMulXPowFive :
    twoMulXPowFive.simplifiedPolynomial = C 8 * X ^ 5 + C 1 := by
  simp [simplifiedPolynomial, twoMulXPowFive]
  ring1

/-- The discriminant of `y² + y = x⁵` is `5⁵`. -/
lemma toModel_Δ_xPowFive : xPowFive.toModel.Δ = 3125 :=
  toModel_Δ_eq (by
    rw [simplifiedPolynomial_xPowFive, binaryDiscr_C_mul_X_pow_five_add_C_one four_ne_zero]
    norm_num)

/-- The discriminant of `y² + y = x⁶ + x⁵` is `-8539`, which is odd. -/
lemma toModel_Δ_xPowSixAddXPowFive : xPowSixAddXPowFive.toModel.Δ = -8539 :=
  toModel_Δ_eq (by
    rw [simplifiedPolynomial_xPowSixAddXPowFive,
      binaryDiscr_C_four_mul_X_pow_six_add_C_four_mul_X_pow_five_add_C_one]
    norm_num)

/-- The discriminant of `y² + y = 2x⁵` is `2⁶5⁵`. -/
lemma toModel_Δ_twoMulXPowFive : twoMulXPowFive.toModel.Δ = 200000 :=
  toModel_Δ_eq (by
    rw [simplifiedPolynomial_twoMulXPowFive, binaryDiscr_C_mul_X_pow_five_add_C_one (by norm_num)]
    norm_num)

/-- **The Igusa invariants of `y² + y = x⁵`** (LMFDB `g2c.igusa_invariants`) are
`(0, 0, 0, 0, 3125)`. -/
lemma igusa_toRat_xPowFive (k : Fin 5) : xPowFive.toRat.igusa k = (![0, 0, 0, 0, 3125] k : ℤ) := by
  rcases eq_or_ne k 4 with rfl | hk
  · rw [igusa_four_toRat, toModel_Δ_xPowFive]
    rfl
  have h : ((xPowFive.simplifiedPolynomial.binaryIgusaNum k : ℤ) : ℚ) / 2 ^ ![2, 7, 10, 16, 12] k =
      ((![0, 0, 0, 0, 3125] k : ℤ) : ℚ) := by
    have hc (j : ℕ) : xPowFive.simplifiedPolynomial.coeff j = (if j = 5 then 4 else 0) +
        if j = 0 then 1 else 0 := by
      rw [simplifiedPolynomial_xPowFive, coeff_add, coeff_C_mul_X_pow, coeff_C]
    rw [binaryIgusaNum_of_coeff 0 (fun _ hj hj5 ↦ by simp [hc, hj, hj5.ne]) (by simp [hc])
      (by simp [hc]) hk]
    rcases (by fin_cases k <;> simp at hk ⊢ : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with
      rfl | rfl | rfl | rfl <;> norm_num
  rw [igusa_toRat, h, map_intCast]

/-- **The Igusa invariants of `y² + y = x⁶ + x⁵`** (LMFDB `g2c.igusa_invariants`) are
`(-120, 330, 320, -36825, -8539)`. -/
lemma igusa_toRat_xPowSixAddXPowFive (k : Fin 5) :
    xPowSixAddXPowFive.toRat.igusa k = (![-120, 330, 320, -36825, -8539] k : ℤ) := by
  rcases eq_or_ne k 4 with rfl | hk
  · rw [igusa_four_toRat, toModel_Δ_xPowSixAddXPowFive]
    rfl
  have h : ((xPowSixAddXPowFive.simplifiedPolynomial.binaryIgusaNum k : ℤ) : ℚ) /
      2 ^ ![2, 7, 10, 16, 12] k = ((![-120, 330, 320, -36825, -8539] k : ℤ) : ℚ) := by
    have hc (j : ℕ) : xPowSixAddXPowFive.simplifiedPolynomial.coeff j = (if j = 6 then 4 else 0) +
        (if j = 5 then 4 else 0) + if j = 0 then 1 else 0 := by
      rw [simplifiedPolynomial_xPowSixAddXPowFive, coeff_add, coeff_add, coeff_C_mul_X_pow,
        coeff_C_mul_X_pow, coeff_C]
    rw [binaryIgusaNum_of_coeff 4 (fun j hj hj5 ↦ by simp [hc, hj, hj5.ne, show j ≠ 6 by omega])
      (by simp [hc]) (by simp [hc]) hk]
    rcases (by fin_cases k <;> simp at hk ⊢ : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with
      rfl | rfl | rfl | rfl <;> norm_num
  rw [igusa_toRat, h, map_intCast]

/-- **The Igusa invariants of `y² + y = 2x⁵`** (LMFDB `g2c.igusa_invariants`) are
`(0, 0, 0, 0, 200000)`. -/
lemma igusa_toRat_twoMulXPowFive (k : Fin 5) :
    twoMulXPowFive.toRat.igusa k = (![0, 0, 0, 0, 200000] k : ℤ) := by
  rcases eq_or_ne k 4 with rfl | hk
  · rw [igusa_four_toRat, toModel_Δ_twoMulXPowFive]
    rfl
  have h : ((twoMulXPowFive.simplifiedPolynomial.binaryIgusaNum k : ℤ) : ℚ) /
      2 ^ ![2, 7, 10, 16, 12] k = ((![0, 0, 0, 0, 200000] k : ℤ) : ℚ) := by
    have hc (j : ℕ) : twoMulXPowFive.simplifiedPolynomial.coeff j = (if j = 5 then 8 else 0) +
        if j = 0 then 1 else 0 := by
      rw [simplifiedPolynomial_twoMulXPowFive, coeff_add, coeff_C_mul_X_pow, coeff_C]
    rw [binaryIgusaNum_of_coeff 0 (fun _ hj hj5 ↦ by simp [hc, hj, hj5.ne]) (by simp [hc])
      (by simp [hc]) hk]
    rcases (by fin_cases k <;> simp at hk ⊢ : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with
      rfl | rfl | rfl | rfl <;> norm_num
  rw [igusa_toRat, h, map_intCast]

/-- **The invariant `J₈` is not determined by the others modulo `2`** (LMFDB `g2c.igusa_invariants`:
"The invariant `J₈` may appear redundant, but is crucial when reducing to a field of even
characteristic"): the integral Igusa invariants `J` of `y² + y = x⁵` and `J'` of `y² + y = x⁶ + x⁵`,
two equations with odd discriminants, agree modulo `2` except for `J₈`. They are
`(0, 0, 0, 0, 3125)` and `(-120, 330, 320, -36825, -8539)`
(`HyperellipticEquation.igusa_toRat_xPowFive`,
`HyperellipticEquation.igusa_toRat_xPowSixAddXPowFive`). When `2` is invertible,
`J₈ = (J₂J₆ - J₄²) / 4` is determined by `J₂, J₄, J₆`. -/
lemma igusa_xPowFive_modEq_igusa_xPowSixAddXPowFive_iff {J J' : Fin 5 → ℤ}
    (hJ : ∀ k, xPowFive.toRat.igusa k = J k) (hJ' : ∀ k, xPowSixAddXPowFive.toRat.igusa k = J' k)
    (k : Fin 5) : J k ≡ J' k [ZMOD 2] ↔ k ≠ 3 := by
  have h : J = ![0, 0, 0, 0, 3125] :=
    funext fun j ↦ Int.cast_injective <| (hJ j).symm.trans (igusa_toRat_xPowFive j)
  have h' : J' = ![-120, 330, 320, -36825, -8539] :=
    funext fun j ↦ Int.cast_injective <| (hJ' j).symm.trans (igusa_toRat_xPowSixAddXPowFive j)
  rw [h, h']
  fin_cases k <;> decide

/-- **The normalised Igusa invariants of `y² + y = 2x⁵`** (LMFDB `g2c.igusa_invariants`): its
integral Igusa invariants `J`, which are `(0, 0, 0, 0, 200000)`
(`HyperellipticEquation.igusa_toRat_twoMulXPowFive`), normalise to `(0, 0, 0, 0, 2)`, so that the
prime `2` divides the normalised `J₁₀`. -/
lemma normalizeWeighted_igusa_twoMulXPowFive {J : Fin 5 → ℤ}
    (hJ : ∀ k, twoMulXPowFive.toRat.igusa k = J k) :
    normalizeWeighted (fun j : Fin 5 ↦ (j : ℕ) + 1) J = ![0, 0, 0, 0, 2] := by
  have h : J = ![0, 0, 0, 0, 200000] :=
    funext fun j ↦ Int.cast_injective <| (hJ j).symm.trans (igusa_toRat_twoMulXPowFive j)
  rw [h]
  have hd : Nat.findGreatest
      (fun d : ℕ ↦ ∀ j : Fin 5, (d : ℤ) ^ ((j : ℕ) + 1) ∣ ![0, 0, 0, 0, 200000] j)
      (∑ j : Fin 5, (![0, 0, 0, 0, 200000] j : ℤ).natAbs) = 10 := by
    rw [Nat.findGreatest_eq_iff]
    refine ⟨by simp [Fin.sum_univ_succ], fun _ j ↦ ?_, fun k hk _ h ↦ ?_⟩
    · fin_cases j <;> norm_num
    · have h4 : (k : ℤ) ^ 5 ∣ 200000 := by
        simpa using h 4
      rcases (by omega : k = 11 ∨ 12 ≤ k) with rfl | hk
      · norm_num at h4
      · have h12 : (12 : ℤ) ^ 5 ≤ (k : ℤ) ^ 5 :=
          pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hk) 5
        have h5 : (k : ℤ) ^ 5 ≤ 200000 := Int.le_of_dvd (by norm_num) h4
        norm_num at h12
        omega
  unfold normalizeWeighted
  simp only [hd]
  ext j
  fin_cases j <;> decide

end HyperellipticEquation
