import LeanBridge.ForMathlib.AlgebraicGeometry.GenusTwo.IgusaIntegrality

/-!
# The integrality of the Igusa invariants `J₆` and `J₈` at the prime `2`

For a genus two Weierstrass equation `y² + h(x)y = f(x)` with integer coefficients, the Igusa
invariants `J₆` and `J₈` (LMFDB `g2c.igusa_invariants`) are the numerators `P₆` and `4P₂P₆ - P₄²`
of the sextic `4f + h²` divided by `2¹⁰` and `2¹⁶` (`HyperellipticEquation.igusa_toRat`). This
file shows that these divisions are exact, so that `J₆` and `J₈`, like `J₂`, `J₄` and `J₁₀`, are
integers.

The proof is a computation modulo `2¹⁰` and `2¹⁶`, with no quotient written out. Writing
`h = r + 2g` with the coefficients of `r` in `{0, 1}`, the sextic is `4f + h² = 4F + r²` with
`F = f + rg + g²`, the image of `4f + h²` under `y ↦ y + g(x)`. For each of the sixteen polynomials
`r`, the numerator of `4F + r²` vanishes in `ZMod (2¹⁰)[F₀, …, F₆]` (resp. `ZMod (2¹⁶)`), which
`grind` checks in a few seconds.

## Main results

* `HyperellipticEquation.two_pow_ten_dvd_binaryIgusaNum_two` and
  `HyperellipticEquation.two_pow_sixteen_dvd_binaryIgusaNum_three`: the numerators `P₆` and
  `4P₂P₆ - P₄²` of `4f + h²` are divisible by `2¹⁰` and `2¹⁶`.
* `HyperellipticEquation.igusa_two_toRat` and `HyperellipticEquation.igusa_three_toRat` (LMFDB
  `g2c.igusa_invariants`): `J₆` and `J₈` of an integral equation are integers.
-/

open Finset Polynomial

namespace Polynomial

variable {R S : Type*} [CommRing R] [CommRing S]

/-- The numerators `P₂, P₄, P₆, 4P₂P₆ - P₄²` commute with every ring homomorphism. -/
private lemma binaryIgusaNum_map_of_ne (p : R[X]) (φ : R →+* S) {k : Fin 5} (hk : k ≠ 4) :
    (p.map φ).binaryIgusaNum k = φ (p.binaryIgusaNum k) := by
  fin_cases k <;> simp [binaryIgusaNum, map_ofNat] at hk ⊢

/-- The certificate for `J₆`: the numerator `P₆` of a sextic `4F + r²` over `ZMod 1024`, where the
coefficients of `r` are `0` or `1`, vanishes. -/
private lemma binaryIgusaNum_two_eq_zero {p : (ZMod 1024)[X]} (F r : ℕ → ZMod 1024)
    (hr : ∀ i, r i = 0 ∨ r i = 1) (hr' : ∀ i, 4 ≤ i → r i = 0)
    (hp : ∀ j, j ≤ 6 → p.coeff j = 4 * F j + ∑ i ∈ range (j + 1), r i * r (j - i)) :
    p.binaryIgusaNum 2 = 0 := by
  simp only [binaryIgusaNum, Matrix.cons_val, hp 0 (by norm_num), hp 1 (by norm_num),
    hp 2 (by norm_num), hp 3 (by norm_num), hp 4 (by norm_num), hp 5 (by norm_num), hp 6 le_rfl,
    sum_range_succ, sum_range_zero, hr' 4 le_rfl, hr' 5 (by norm_num), hr' 6 (by norm_num)]
  rcases hr 0 with h0 | h0 <;> rcases hr 1 with h1 | h1 <;> rcases hr 2 with h2 | h2 <;>
    rcases hr 3 with h3 | h3 <;> simp only [h0, h1, h2, h3] <;> grind

/-- The certificate for `J₈`: the numerator `4P₂P₆ - P₄²` of a sextic `4F + r²` over `ZMod 65536`,
where the coefficients of `r` are `0` or `1`, vanishes. -/
private lemma binaryIgusaNum_three_eq_zero {p : (ZMod 65536)[X]} (F r : ℕ → ZMod 65536)
    (hr : ∀ i, r i = 0 ∨ r i = 1) (hr' : ∀ i, 4 ≤ i → r i = 0)
    (hp : ∀ j, j ≤ 6 → p.coeff j = 4 * F j + ∑ i ∈ range (j + 1), r i * r (j - i)) :
    p.binaryIgusaNum 3 = 0 := by
  simp only [binaryIgusaNum, Matrix.cons_val, hp 0 (by norm_num), hp 1 (by norm_num),
    hp 2 (by norm_num), hp 3 (by norm_num), hp 4 (by norm_num), hp 5 (by norm_num), hp 6 le_rfl,
    sum_range_succ, sum_range_zero, hr' 4 le_rfl, hr' 5 (by norm_num), hr' 6 (by norm_num)]
  rcases hr 0 with h0 | h0 <;> rcases hr 1 with h1 | h1 <;> rcases hr 2 with h2 | h2 <;>
    rcases hr 3 with h3 | h3 <;> simp only [h0, h1, h2, h3] <;> grind

end Polynomial

namespace HyperellipticEquation

variable (E : HyperellipticEquation 2 ℤ)

/-- The sextic `4f + h²` of an integral equation with `h = r + 2g` is `4F + r²` for
`F = f + rg + g²`, the image of `4f + h²` under `y ↦ y + g(x)`, in its coefficients of degree at
most `6`, read in `ZMod n`. -/
private lemma coeff_map_simplifiedPolynomial (n : ℕ) {r g : ℕ → ℤ}
    (hh : ∀ i, E.h.coeff i = r i + 2 * g i) (j : ℕ) (hj : j ≤ 6) :
    (E.simplifiedPolynomial.map (Int.castRingHom (ZMod n))).coeff j = 4 * (fun j ↦
      ((E.f.coeff j + ∑ i ∈ range (j + 1), (r i * g (j - i) + g i * g (j - i)) : ℤ) : ZMod n)) j +
      ∑ i ∈ range (j + 1), (fun i ↦ (r i : ZMod n)) i * (fun i ↦ (r i : ZMod n)) (j - i) := by
  have h : E.simplifiedPolynomial.coeff j = 4 * (E.f.coeff j + ∑ i ∈ range (j + 1),
      (r i * g (j - i) + g i * g (j - i))) + ∑ i ∈ range (j + 1), r i * r (j - i) := by
    rw [simplifiedPolynomial, coeff_add, coeff_ofNat_mul, sq, coeff_mul,
      Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    interval_cases j <;> simp only [sum_range_succ, hh] <;> ring1
  rw [coeff_map, h, eq_intCast]
  push_cast
  rfl

private lemma intCast_emod_two_eq {n : ℕ} (i : ℕ) :
    ((E.h.coeff i % 2 : ℤ) : ZMod n) = 0 ∨ ((E.h.coeff i % 2 : ℤ) : ZMod n) = 1 := by
  rcases Int.emod_two_eq_zero_or_one (E.h.coeff i) with h | h <;> simp [h]

private lemma intCast_emod_two_eq_zero {n : ℕ} (i : ℕ) (hi : 4 ≤ i) :
    ((E.h.coeff i % 2 : ℤ) : ZMod n) = 0 := by
  simp [coeff_eq_zero_of_natDegree_lt (E.natDegree_h_le.trans_lt hi)]

/-- **The numerator of `J₆` is divisible by `2¹⁰`**: for a genus two Weierstrass equation
`y² + h(x)y = f(x)` with integer coefficients, the numerator `P₆` of the sextic `4f + h²`
(`Polynomial.binaryIgusaNum`) is divisible by `2¹⁰`. -/
lemma two_pow_ten_dvd_binaryIgusaNum_two : 2 ^ 10 ∣ E.simplifiedPolynomial.binaryIgusaNum 2 := by
  have h : (E.simplifiedPolynomial.map (Int.castRingHom (ZMod 1024))).binaryIgusaNum 2 = 0 :=
    binaryIgusaNum_two_eq_zero _ _ E.intCast_emod_two_eq E.intCast_emod_two_eq_zero <|
      E.coeff_map_simplifiedPolynomial 1024 fun _ ↦ (Int.emod_add_mul_ediv _ _).symm
  rw [binaryIgusaNum_map_of_ne _ _ (by decide), eq_intCast,
    ZMod.intCast_zmod_eq_zero_iff_dvd] at h
  exact_mod_cast h

/-- **The numerator of `J₈` is divisible by `2¹⁶`**: for a genus two Weierstrass equation
`y² + h(x)y = f(x)` with integer coefficients, the numerator `4P₂P₆ - P₄²` of the sextic `4f + h²`
(`Polynomial.binaryIgusaNum`) is divisible by `2¹⁶`. -/
lemma two_pow_sixteen_dvd_binaryIgusaNum_three :
    2 ^ 16 ∣ E.simplifiedPolynomial.binaryIgusaNum 3 := by
  have h : (E.simplifiedPolynomial.map (Int.castRingHom (ZMod 65536))).binaryIgusaNum 3 = 0 :=
    binaryIgusaNum_three_eq_zero _ _ E.intCast_emod_two_eq E.intCast_emod_two_eq_zero <|
      E.coeff_map_simplifiedPolynomial 65536 fun _ ↦ (Int.emod_add_mul_ediv _ _).symm
  rw [binaryIgusaNum_map_of_ne _ _ (by decide), eq_intCast,
    ZMod.intCast_zmod_eq_zero_iff_dvd] at h
  exact_mod_cast h

/-- **The Igusa invariant `J₆` of an integral equation is an integer** (LMFDB
`g2c.igusa_invariants`: "These invariants will be integral whenever `f` is integral"): for a genus
two Weierstrass equation `y² + h(x)y = f(x)` with integer coefficients, `J₆` is the integer
`P₆ / 2¹⁰`, for the numerator `P₆` of the sextic `4f + h²`. -/
lemma igusa_two_toRat :
    E.toRat.igusa 2 = (E.simplifiedPolynomial.binaryIgusaNum 2 / 2 ^ 10 : ℤ) := by
  rw [igusa_toRat, ← map_intCast (algebraMap ℚ E.toRat.simplifiedPolynomial.SplittingField),
    Int.cast_div E.two_pow_ten_dvd_binaryIgusaNum_two (by norm_num)]
  norm_num

/-- **The Igusa invariant `J₈` of an integral equation is an integer** (LMFDB
`g2c.igusa_invariants`: "These invariants will be integral whenever `f` is integral"): for a genus
two Weierstrass equation `y² + h(x)y = f(x)` with integer coefficients, `J₈` is the integer
`(4P₂P₆ - P₄²) / 2¹⁶`, for the numerators `P₂, P₄, P₆` of the sextic `4f + h²`. -/
lemma igusa_three_toRat :
    E.toRat.igusa 3 = (E.simplifiedPolynomial.binaryIgusaNum 3 / 2 ^ 16 : ℤ) := by
  rw [igusa_toRat, ← map_intCast (algebraMap ℚ E.toRat.simplifiedPolynomial.SplittingField),
    Int.cast_div E.two_pow_sixteen_dvd_binaryIgusaNum_three (by norm_num)]
  norm_num

end HyperellipticEquation
