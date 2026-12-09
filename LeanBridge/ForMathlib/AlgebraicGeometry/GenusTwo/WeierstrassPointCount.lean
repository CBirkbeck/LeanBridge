import LeanBridge.ForMathlib.AlgebraicGeometry.GenusTwo.FunctionField
import LeanBridge.ForMathlib.FieldTheory.FunctionField.Hyperelliptic.WeierstrassPoint

/-!
# Curves over `ℚ` with any possible number of rational Weierstrass points

The function field of a Weierstrass equation `y² + h(x)y = f(x)` of genus `g ≥ 2` with nonzero
discriminant, over a field of characteristic other than two, has as many rational Weierstrass
points as `4f + h²` has roots, plus one when `4f + h²` has odd degree. A hyperelliptic curve of
genus `g` over `ℚ` has at most `2g + 2` rational Weierstrass points, and never exactly `2g + 1`
(`LeanBridge.numRationalWeierstrassPoints_le` and
`LeanBridge.numRationalWeierstrassPoints_ne_two_mul_genus_add_one`). Every other number occurs
(LMFDB `g2c.num_rat_wpts`): for `n ≤ 2g + 2` with `n ≠ 2g + 1`, the curve
`y² = x (x - 1) ⋯ (x - n + 1) (x^(2g + 2 - n) - 2)` has genus `g` and exactly `n` rational
Weierstrass points, the points `(i, 0)` for `0 ≤ i < n`, since `2` has no rational `m`-th root for
`m ≠ 1`.

## Main definitions

* `LeanBridge.weierstrassCountPolynomial`: the polynomial `x (x - 1) ⋯ (x - n + 1) (x^m - 2)` over
  `ℚ`.
* `LeanBridge.weierstrassCountEquation`: the Weierstrass equation
  `y² = x (x - 1) ⋯ (x - n + 1) (x^(2g + 2 - n) - 2)` of genus `g` over `ℚ`.

## Main results

* `HyperellipticEquation.numRationalWeierstrassPoints_functionField` (LMFDB `g2c.num_rat_wpts`):
  the number of rational Weierstrass points of a Weierstrass equation is the number of roots of
  `4f + h²`, plus one when its degree is odd.
* `LeanBridge.numRationalWeierstrassPoints_weierstrassCountEquation` (LMFDB `g2c.num_rat_wpts`):
  for `g ≥ 2`, `n ≤ 2g + 2` and `n ≠ 2g + 1`, the function field of this equation, of genus `g`,
  has exactly `n` rational Weierstrass points.

## References

* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., GTM 254, Springer, 2009,
  Proposition 6.2.3.
-/

open Polynomial LeanBridge

variable {g n m : ℕ} {K : Type*} [Field K] [Invertible (2 : K)] [DecidableEq K]
  {E : HyperellipticEquation g K} (hn : n ≤ 2 * g + 2)

namespace HyperellipticEquation

/-- **The number of rational Weierstrass points of a Weierstrass equation** (LMFDB
`g2c.num_rat_wpts`): the function field of a Weierstrass equation `y² + h(x)y = f(x)` of genus
`g ≥ 2` with nonzero discriminant, away from characteristic two, has as many rational Weierstrass
points as `4f + h²` has roots in `K`, plus one, the point at infinity, when `4f + h²` has odd
degree `2g + 1`. -/
lemma numRationalWeierstrassPoints_functionField (hE : E.discriminant ≠ 0) (hg : 2 ≤ g) :
    haveI : Fact (Irreducible E.equationPolynomial) := ⟨irreducible_equationPolynomial hE⟩
    numRationalWeierstrassPoints K E.FunctionField = E.simplifiedPolynomial.roots.toFinset.card +
      E.simplifiedPolynomial.natDegree % 2 := by
  have : Fact (Irreducible E.equationPolynomial) := ⟨irreducible_equationPolynomial hE⟩
  have h5 : 5 ≤ E.simplifiedPolynomial.natDegree := by
    rcases natDegree_simplifiedPolynomial_eq hE with h | h <;> omega
  exact numRationalWeierstrassPoints_eq two_ne_zero (squarefree_simplifiedPolynomial hE) h5
    adjoin_w_eq_top E.w_sq

end HyperellipticEquation

namespace LeanBridge

lemma pow_ne_two_of_ne_one {r : ℚ} (hm : m ≠ 1) : r ^ m ≠ 2 := by
  intro h
  have hnum : r.num.natAbs ^ m = 2 := by
    rw [← Int.natAbs_pow, ← Rat.num_pow, h]
    rfl
  exact hm (Nat.prime_two.pow_eq_iff.mp hnum).2

variable (m) in
lemma separable_X_pow_sub_C_two : (X ^ m - C (2 : ℚ)).Separable := by
  rcases eq_or_ne m 0 with rfl | hm
  · rw [pow_zero, ← C_1, ← C_sub, separable_C]
    norm_num
  · exact separable_X_pow_sub_C _ (Nat.cast_ne_zero.mpr hm) two_ne_zero

lemma roots_X_pow_sub_C_two (hm : m ≠ 1) : (X ^ m - C (2 : ℚ)).roots = 0 :=
  Multiset.eq_zero_of_forall_notMem fun r hr ↦ pow_ne_two_of_ne_one hm <| by
    rwa [mem_roots (separable_X_pow_sub_C_two m).ne_zero, IsRoot.def, eval_sub, eval_pow, eval_X,
      eval_C, sub_eq_zero] at hr

variable (n m) in
/-- The polynomial `x (x - 1) ⋯ (x - n + 1) (x^m - 2)` over `ℚ`: for `m ≠ 1` it is separable, of
degree `n + m`, with exactly the `n` rational roots `0, 1, …, n - 1`. -/
noncomputable def weierstrassCountPolynomial : ℚ[X] :=
  (∏ a ∈ (Finset.range n).image (Nat.cast : ℕ → ℚ), (X - C a)) * (X ^ m - C 2)

variable (n m) in
lemma natDegree_weierstrassCountPolynomial :
    (weierstrassCountPolynomial n m).natDegree = n + m := by
  rw [weierstrassCountPolynomial, natDegree_mul
    (monic_prod_of_monic _ _ fun a _ ↦ monic_X_sub_C a).ne_zero
    (separable_X_pow_sub_C_two m).ne_zero, natDegree_X_pow_sub_C, Finset.prod_eq_multiset_prod,
    natDegree_multiset_prod_X_sub_C_eq_card, Finset.card_val,
    Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]

lemma separable_weierstrassCountPolynomial (hm : m ≠ 1) :
    (weierstrassCountPolynomial n m).Separable := by
  refine (separable_prod_X_sub_C_iff'.mpr fun _ _ _ _ h ↦ h).mul (separable_X_pow_sub_C_two m)
    (IsCoprime.prod_left fun a _ ↦ (irreducible_X_sub_C a).coprime_iff_not_dvd.mpr ?_)
  rw [dvd_iff_isRoot, IsRoot.def, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero]
  exact pow_ne_two_of_ne_one hm

lemma card_toFinset_roots_weierstrassCountPolynomial (hm : m ≠ 1) :
    (weierstrassCountPolynomial n m).roots.toFinset.card = n := by
  rw [weierstrassCountPolynomial, roots_mul (separable_weierstrassCountPolynomial hm).ne_zero,
    roots_prod_X_sub_C, roots_X_pow_sub_C_two hm, add_zero, Finset.val_toFinset,
    Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]

variable (g n) in
/-- The Weierstrass equation `y² = x (x - 1) ⋯ (x - n + 1) (x^(2g + 2 - n) - 2)` of genus `g` over
`ℚ`, for `n ≤ 2g + 2`. -/
noncomputable def weierstrassCountEquation : HyperellipticEquation g ℚ where
  h := 0
  f := weierstrassCountPolynomial n (2 * g + 2 - n)
  natDegree_h_le := by
    rw [natDegree_zero]
    omega
  natDegree_f_le := by
    rw [natDegree_weierstrassCountPolynomial]
    omega

lemma simplifiedPolynomial_weierstrassCountEquation :
    (weierstrassCountEquation g n hn).simplifiedPolynomial =
      C 4 * weierstrassCountPolynomial n (2 * g + 2 - n) := by
  simp [HyperellipticEquation.simplifiedPolynomial, weierstrassCountEquation, C_ofNat]

lemma discriminant_weierstrassCountEquation_ne_zero (hn' : n ≠ 2 * g + 1) :
    (weierstrassCountEquation g n hn).discriminant ≠ 0 := by
  have hrhs :
      (weierstrassCountEquation g n hn).rhs = weierstrassCountPolynomial n (2 * g + 2 - n) := by
    simp [HyperellipticEquation.rhs, weierstrassCountEquation]
  have hsep : (weierstrassCountPolynomial n (2 * g + 2 - n)).Separable :=
    separable_weierstrassCountPolynomial (by omega)
  have hdeg : (weierstrassCountEquation g n hn).rhs.natDegree = 2 * g + 2 := by
    rw [hrhs, natDegree_weierstrassCountPolynomial]
    omega
  rw [(weierstrassCountEquation g n hn).discriminant_of_natDegree_eq hdeg, hrhs]
  exact mul_ne_zero (pow_ne_zero _ two_ne_zero) ((discr_ne_zero_iff hsep.ne_zero).mpr hsep)

/-- **Every number of rational Weierstrass points other than `2g + 1` occurs over `ℚ`** (LMFDB
`g2c.num_rat_wpts`): for `g ≥ 2`, `n ≤ 2g + 2` and `n ≠ 2g + 1`, the function field of
`y² = x (x - 1) ⋯ (x - n + 1) (x^(2g + 2 - n) - 2)`, hyperelliptic of genus `g`
(`HyperellipticEquation.genus_functionField`), has exactly `n` rational Weierstrass points. -/
lemma numRationalWeierstrassPoints_weierstrassCountEquation (hg : 2 ≤ g) (hn' : n ≠ 2 * g + 1) :
    haveI : Fact (Irreducible (weierstrassCountEquation g n hn).equationPolynomial) :=
      ⟨HyperellipticEquation.irreducible_equationPolynomial
        (discriminant_weierstrassCountEquation_ne_zero hn hn')⟩
    numRationalWeierstrassPoints ℚ (weierstrassCountEquation g n hn).FunctionField = n := by
  convert (weierstrassCountEquation g n hn).numRationalWeierstrassPoints_functionField
    (discriminant_weierstrassCountEquation_ne_zero hn hn') hg using 2
  · exact Subsingleton.elim _ _
  rw [simplifiedPolynomial_weierstrassCountEquation, roots_C_mul _ four_ne_zero,
    natDegree_C_mul four_ne_zero, card_toFinset_roots_weierstrassCountPolynomial (by omega),
    natDegree_weierstrassCountPolynomial]
  omega

end LeanBridge
