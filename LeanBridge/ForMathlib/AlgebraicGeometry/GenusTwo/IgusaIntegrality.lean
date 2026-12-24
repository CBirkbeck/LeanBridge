import LeanBridge.ForMathlib.AlgebraicGeometry.GenusTwo.CurveDiscriminant
import LeanBridge.ForMathlib.AlgebraicGeometry.GenusTwo.IgusaCoefficients

/-!
# The integrality of the Igusa invariants

The Igusa invariants `J₂, J₄, J₆, J₈, J₁₀` (LMFDB `g2c.igusa_invariants`) of a binary sextic are
defined from its Igusa–Clebsch invariants by formulas that divide by `8`, `96`, `576`, `4` and
`4096`. With the Igusa–Clebsch invariants as polynomials in the coefficients
(`Polynomial.igusaClebsch_eq_algebraMap_binaryIgusaClebsch`), this file shows that the factors `3`
cancel: `J₂, J₄, J₆, J₈, J₁₀` are polynomials with integer coefficients in the coefficients of the
sextic, divided by `2²`, `2⁷`, `2¹⁰`, `2¹⁶` and `2¹²`. For a Weierstrass equation
`y² + h(x)y = f(x)`, whose sextic is `4f + h²`, the powers of `2` cancel too for `J₂` and `J₄`: they
are polynomials with integer coefficients in the coefficients of `f` and `h`, with `19` and `235`
terms, and so integers for an integral equation, as `J₁₀ = Δ` is
(`HyperellipticEquation.igusa_four_toRat`). `J₆` and `J₈` are integers too, by a computation modulo
`2¹⁰` and `2¹⁶` (`LeanBridge.ForMathlib.AlgebraicGeometry.GenusTwo.IgusaIntegralityTwo`). Replacing
an integral equation `y² + h(x)y = f(x)` by `y² + 2h(x)y = 4f(x)` multiplies `J₂ₖ` by `2⁴ᵏ`, which
clears the denominators, so that every genus two curve over `ℚ` has an integral equation whose Igusa
invariants are integers. Over a ring in which `2` and the discriminant are invertible, the
G2-invariants are integral, in residue characteristic `3` too.

## Main definitions

* `Polynomial.binaryIgusaNum`: the numerators of the Igusa invariants of a binary sextic,
  polynomials with integer coefficients in its coefficients.
* `HyperellipticEquation.J₂` and `HyperellipticEquation.J₄` (LMFDB `g2c.igusa_invariants`): the
  Igusa invariants `J₂` and `J₄` of a genus two Weierstrass equation over a commutative ring, as
  polynomials with integer coefficients in the coefficients of `f` and `h`.
* `HyperellipticEquation.twoMulY`: the equation `y² + 2h(x)y = 4f(x)`, the image of
  `y² + h(x)y = f(x)` under `y ↦ 2y`.

## Main results

* `Polynomial.igusa_eq_algebraMap_binaryIgusaNum` (LMFDB `g2c.igusa_invariants`): the Igusa
  invariants of a polynomial of degree at most `6` are its numerators divided by powers of `2`.
* `HyperellipticEquation.igusa_zero` and `HyperellipticEquation.igusa_one` (LMFDB
  `g2c.igusa_invariants`): `J₂` and `J₄` of a genus two equation are the polynomials `J₂` and `J₄`
  in its coefficients.
* `HyperellipticEquation.igusa_zero_toRat` and `HyperellipticEquation.igusa_one_toRat` (LMFDB
  `g2c.igusa_invariants`): `J₂` and `J₄` of an integral equation are integers.
* `HyperellipticEquation.igusa_toRat` (LMFDB `g2c.igusa_invariants`): the Igusa invariants of an
  integral equation are integers divided by powers of `2`.
* `HyperellipticEquation.nonempty_algEquiv_twoMulY`: the equation `y² + 2h(x)y = 4f(x)` is
  isomorphic to `y² + h(x)y = f(x)` over `ℚ`.
* `HyperellipticEquation.igusa_toRat_twoMulY` (LMFDB `g2c.igusa_invariants`): the Igusa invariants
  of `y² + 2h(x)y = 4f(x)` are integers for an integral equation.
* `HyperellipticEquation.isIntegral_g2Invariants_map_of_isUnit_two` (LMFDB `g2c.g2_invariants`): the
  G2-invariants of an equation over a ring in which `2` and the discriminant are invertible are
  integral over it, in residue characteristic `3` too. Deprecated in favour of
  `HyperellipticEquation.isIntegral_g2Invariants_map_of_injective` (`IgusaIntegralityAtTwo.lean`).

## References

* J.-I. Igusa, *Arithmetic variety of moduli for genus two*, Ann. of Math. 72 (1960), 612–649.
* Q. Liu, *Courbes stables de genre 2 et leur schéma de modules*, Math. Ann. 295 (1993), 201–222.
-/

open Finset Polynomial

variable {R S K : Type*} [CommRing R] [CommRing S] [Field K]

namespace Polynomial

/-- The **numerators of the Igusa invariants** (LMFDB `g2c.igusa_invariants`) of a polynomial
`p = a₀ + a₁x + ⋯ + a₆x⁶` over a commutative ring, read as a binary sextic: polynomials with integer
coefficients in its coefficients, `P₂ = -120a₀a₆ + 20a₁a₅ - 8a₂a₄ + 3a₃²`, `P₄` and `P₆` with `18`
and `53` terms, `4P₂P₆ - P₄²` and the discriminant of the binary sextic. Over a field in which
`6 ≠ 0`, the Igusa invariants `J₂, J₄, J₆, J₈, J₁₀` are these numerators divided by `2²`, `2⁷`,
`2¹⁰`, `2¹⁶` and `2¹²` (`Polynomial.igusa_eq_algebraMap_binaryIgusaNum`). -/
noncomputable def binaryIgusaNum (p : R[X]) : Fin 5 → R :=
  letI a : ℕ → R := p.coeff
  letI P₂ : R := -120 * a 0 * a 6 + 20 * a 1 * a 5 - 8 * a 2 * a 4 + 3 * a 3 ^ 2
  letI P₄ : R := 2640 * a 0 ^ 2 * a 6 ^ 2 - 880 * a 0 * a 1 * a 5 * a 6 +
    1312 * a 0 * a 2 * a 4 * a 6 - 400 * a 0 * a 2 * a 5 ^ 2 - 672 * a 0 * a 3 ^ 2 * a 6 +
    240 * a 0 * a 3 * a 4 * a 5 - 64 * a 0 * a 4 ^ 3 - 400 * a 1 ^ 2 * a 4 * a 6 +
    240 * a 1 ^ 2 * a 5 ^ 2 + 240 * a 1 * a 2 * a 3 * a 6 - 112 * a 1 * a 2 * a 4 * a 5 -
    8 * a 1 * a 3 ^ 2 * a 5 + 16 * a 1 * a 3 * a 4 ^ 2 - 64 * a 2 ^ 3 * a 6 +
    16 * a 2 ^ 2 * a 3 * a 5 + 16 * a 2 ^ 2 * a 4 ^ 2 - 16 * a 2 * a 3 ^ 2 * a 4 + 3 * a 3 ^ 4
  letI P₆ : R := 5120 * a 0 ^ 3 * a 6 ^ 3 - 2560 * a 0 ^ 2 * a 1 * a 5 * a 6 ^ 2 -
    14336 * a 0 ^ 2 * a 2 * a 4 * a 6 ^ 2 + 6400 * a 0 ^ 2 * a 2 * a 5 ^ 2 * a 6 -
    2544 * a 0 ^ 2 * a 3 ^ 2 * a 6 ^ 2 + 10560 * a 0 ^ 2 * a 3 * a 4 * a 5 * a 6 -
    4000 * a 0 ^ 2 * a 3 * a 5 ^ 3 - 4096 * a 0 ^ 2 * a 4 ^ 3 * a 6 +
    1600 * a 0 ^ 2 * a 4 ^ 2 * a 5 ^ 2 + 6400 * a 0 * a 1 ^ 2 * a 4 * a 6 ^ 2 -
    2240 * a 0 * a 1 ^ 2 * a 5 ^ 2 * a 6 + 10560 * a 0 * a 1 * a 2 * a 3 * a 6 ^ 2 -
    6528 * a 0 * a 1 * a 2 * a 4 * a 5 * a 6 + 1600 * a 0 * a 1 * a 2 * a 5 ^ 3 -
    4432 * a 0 * a 1 * a 3 ^ 2 * a 5 * a 6 + 2624 * a 0 * a 1 * a 3 * a 4 ^ 2 * a 6 +
    640 * a 0 * a 1 * a 3 * a 4 * a 5 ^ 2 - 384 * a 0 * a 1 * a 4 ^ 3 * a 5 -
    4096 * a 0 * a 2 ^ 3 * a 6 ^ 2 + 2624 * a 0 * a 2 ^ 2 * a 3 * a 5 * a 6 +
    1024 * a 0 * a 2 ^ 2 * a 4 ^ 2 * a 6 - 640 * a 0 * a 2 ^ 2 * a 4 * a 5 ^ 2 -
    1568 * a 0 * a 2 * a 3 ^ 2 * a 4 * a 6 + 80 * a 0 * a 2 * a 3 ^ 2 * a 5 ^ 2 +
    192 * a 0 * a 2 * a 3 * a 4 ^ 2 * a 5 + 312 * a 0 * a 3 ^ 4 * a 6 -
    48 * a 0 * a 3 ^ 3 * a 4 * a 5 - 4000 * a 1 ^ 3 * a 3 * a 6 ^ 2 +
    1600 * a 1 ^ 3 * a 4 * a 5 * a 6 - 320 * a 1 ^ 3 * a 5 ^ 3 +
    1600 * a 1 ^ 2 * a 2 ^ 2 * a 6 ^ 2 + 640 * a 1 ^ 2 * a 2 * a 3 * a 5 * a 6 -
    640 * a 1 ^ 2 * a 2 * a 4 ^ 2 * a 6 + 64 * a 1 ^ 2 * a 2 * a 4 * a 5 ^ 2 +
    80 * a 1 ^ 2 * a 3 ^ 2 * a 4 * a 6 + 176 * a 1 ^ 2 * a 3 ^ 2 * a 5 ^ 2 -
    224 * a 1 ^ 2 * a 3 * a 4 ^ 2 * a 5 + 64 * a 1 ^ 2 * a 4 ^ 4 - 384 * a 1 * a 2 ^ 3 * a 5 * a 6 +
    192 * a 1 * a 2 ^ 2 * a 3 * a 4 * a 6 - 224 * a 1 * a 2 ^ 2 * a 3 * a 5 ^ 2 +
    128 * a 1 * a 2 ^ 2 * a 4 ^ 2 * a 5 - 48 * a 1 * a 2 * a 3 ^ 3 * a 6 +
    112 * a 1 * a 2 * a 3 ^ 2 * a 4 * a 5 - 64 * a 1 * a 2 * a 3 * a 4 ^ 3 -
    28 * a 1 * a 3 ^ 4 * a 5 + 16 * a 1 * a 3 ^ 3 * a 4 ^ 2 + 64 * a 2 ^ 4 * a 5 ^ 2 -
    64 * a 2 ^ 3 * a 3 * a 4 * a 5 + 16 * a 2 ^ 2 * a 3 ^ 3 * a 5 +
    16 * a 2 ^ 2 * a 3 ^ 2 * a 4 ^ 2 - 8 * a 2 * a 3 ^ 4 * a 4 + a 3 ^ 6
  ![P₂, P₄, P₆, 4 * P₂ * P₆ - P₄ ^ 2, p.binaryDiscr 6]

private lemma binaryIgusaNum_three (p : R[X]) :
    p.binaryIgusaNum 3 = 4 * p.binaryIgusaNum 0 * p.binaryIgusaNum 2 - p.binaryIgusaNum 1 ^ 2 :=
  rfl

/-- The numerators of the Igusa invariants commute with every injective ring homomorphism. -/
lemma binaryIgusaNum_map (p : R[X]) {φ : R →+* S} (hφ : Function.Injective φ) (k : Fin 5) :
    (p.map φ).binaryIgusaNum k = φ (p.binaryIgusaNum k) := by
  fin_cases k <;> simp [binaryIgusaNum, binaryDiscr_map_of_injective hφ, map_ofNat]

/-- The numerators of `J₂, J₄, J₆, J₈` are homogeneous of degrees `2, 4, 6, 8`. -/
private lemma binaryIgusaNum_C_mul_of_ne (p : R[X]) (c : R) {k : Fin 5} (hk : k ≠ 4) :
    (C c * p).binaryIgusaNum k = c ^ (2 * (k + 1 : ℕ)) * p.binaryIgusaNum k := by
  fin_cases k <;> simp [binaryIgusaNum] at hk ⊢ <;> grind

private lemma binaryIgusaClebsch_zero_eq (p : R[X]) :
    p.binaryIgusaClebsch 0 = 2 * p.binaryIgusaNum 0 := by
  simp only [binaryIgusaClebsch, binaryIgusaNum, Matrix.cons_val]
  ring1

private lemma binaryIgusaClebsch_one_eq (p : R[X]) :
    4 * p.binaryIgusaClebsch 1 = p.binaryIgusaNum 0 ^ 2 - 3 * p.binaryIgusaNum 1 := by
  simp only [binaryIgusaClebsch, binaryIgusaNum, Matrix.cons_val]
  ring1

private lemma binaryIgusaClebsch_two_eq (p : R[X]) : 16 * p.binaryIgusaClebsch 2 =
    2 * p.binaryIgusaNum 0 ^ 3 - 5 * p.binaryIgusaNum 0 * p.binaryIgusaNum 1 -
      9 * p.binaryIgusaNum 2 := by
  simp only [binaryIgusaClebsch, binaryIgusaNum, Matrix.cons_val]
  grind

/-- **The Igusa invariants are polynomials in the coefficients divided by powers of `2`** (LMFDB
`g2c.igusa_invariants`): for a polynomial `p` of degree at most `6` over a field in which `6 ≠ 0`,
the Igusa invariants `J₂, J₄, J₆, J₈, J₁₀` of `p` are its numerators `Polynomial.binaryIgusaNum`,
polynomials with integer coefficients in its coefficients, divided by `2²`, `2⁷`, `2¹⁰`, `2¹⁶` and
`2¹²`. In particular they are integral away from `2`. -/
lemma igusa_eq_algebraMap_binaryIgusaNum {p : K[X]} (hp : p.natDegree ≤ 6) (h6 : (6 : K) ≠ 0)
    (k : Fin 5) : p.igusa k = algebraMap K _ (p.binaryIgusaNum k / 2 ^ ![2, 7, 10, 16, 12] k) := by
  have h23 : (2 : K) * 3 ≠ 0 := by
    rwa [show (2 : K) * 3 = 6 by norm_num]
  have h2 : (2 : p.SplittingField) ≠ 0 := map_ofNat (algebraMap K p.SplittingField) 2 ▸
    (map_ne_zero_iff _ (algebraMap K _).injective).mpr (left_ne_zero_of_mul h23)
  have h3 : (3 : p.SplittingField) ≠ 0 := map_ofNat (algebraMap K p.SplittingField) 3 ▸
    (map_ne_zero_iff _ (algebraMap K _).injective).mpr (right_ne_zero_of_mul h23)
  have hn (a b : ℕ) (n : p.SplittingField) (hn : n = 2 ^ a * 3 ^ b) : n ≠ 0 := by
    rw [hn]
    exact mul_ne_zero (pow_ne_zero a h2) (pow_ne_zero b h3)
  have hI (j : Fin 4) : p.igusaClebsch j = algebraMap K _ (p.binaryIgusaClebsch j) :=
    igusaClebsch_eq_algebraMap_binaryIgusaClebsch hp j
  have e₀ : p.igusaClebsch 0 = 2 * algebraMap K _ (p.binaryIgusaNum 0) := by
    rw [hI, binaryIgusaClebsch_zero_eq, map_mul, map_ofNat]
  have e₁ : p.igusaClebsch 1 = (algebraMap K _ (p.binaryIgusaNum 0) ^ 2 -
      3 * algebraMap K _ (p.binaryIgusaNum 1)) / 4 := by
    have h : 4 * algebraMap K p.SplittingField (p.binaryIgusaClebsch 1) =
        algebraMap K _ (p.binaryIgusaNum 0) ^ 2 - 3 * algebraMap K _ (p.binaryIgusaNum 1) := by
      simpa [map_ofNat] using congrArg (algebraMap K p.SplittingField) p.binaryIgusaClebsch_one_eq
    rw [eq_div_iff (hn 2 0 4 (by norm_num)), hI]
    linear_combination h
  have e₂ : p.igusaClebsch 2 = (2 * algebraMap K _ (p.binaryIgusaNum 0) ^ 3 -
      5 * algebraMap K _ (p.binaryIgusaNum 0) * algebraMap K _ (p.binaryIgusaNum 1) -
      9 * algebraMap K _ (p.binaryIgusaNum 2)) / 16 := by
    have h : 16 * algebraMap K p.SplittingField (p.binaryIgusaClebsch 2) =
        2 * algebraMap K _ (p.binaryIgusaNum 0) ^ 3 -
        5 * algebraMap K _ (p.binaryIgusaNum 0) * algebraMap K _ (p.binaryIgusaNum 1) -
        9 * algebraMap K _ (p.binaryIgusaNum 2) := by
      simpa [map_ofNat] using congrArg (algebraMap K p.SplittingField) p.binaryIgusaClebsch_two_eq
    rw [eq_div_iff (hn 4 0 16 (by norm_num)), hI]
    linear_combination h
  have e₃ : p.igusaClebsch 3 = algebraMap K _ (p.binaryIgusaNum 4) :=
    hI 3
  rcases (by fin_cases k <;> simp : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4) with
    rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [igusa, e₀, e₁, e₂, e₃, Matrix.cons_val, binaryIgusaNum_three, map_div₀, map_pow,
      map_ofNat, map_sub, map_mul]
    field_simp [hn 3 0 8 (by norm_num), hn 5 1 96 (by norm_num), hn 6 2 576 (by norm_num),
      hn 2 0 4 (by norm_num), hn 12 0 4096 (by norm_num), hn 4 0 16 (by norm_num)]
    ring1

end Polynomial

namespace HyperellipticEquation

/-- The **Igusa invariant `J₂`** (LMFDB `g2c.igusa_invariants`) of a genus two Weierstrass equation
`y² + h(x)y = f(x)` over a commutative ring, as a polynomial with integer coefficients in the
coefficients `f₀, …, f₆` of `f` and `h₀, …, h₃` of `h`, with `19` terms. Over a field in which
`2 ≠ 0` it is the invariant `J₂` of the equation (`HyperellipticEquation.igusa_zero`). -/
noncomputable def J₂ (E : HyperellipticEquation 2 R) : R :=
  letI f : ℕ → R := E.f.coeff
  letI h : ℕ → R := E.h.coeff
  80 * f 1 * f 5 - 480 * f 0 * f 6 - 120 * f 0 * h 3 ^ 2 + 40 * f 1 * h 2 * h 3 - 32 * f 2 * f 4 -
    16 * f 2 * h 1 * h 3 - 8 * f 2 * h 2 ^ 2 + 12 * f 3 ^ 2 + 12 * f 3 * h 0 * h 3 +
    12 * f 3 * h 1 * h 2 - 16 * f 4 * h 0 * h 2 - 8 * f 4 * h 1 ^ 2 + 40 * f 5 * h 0 * h 1 -
    120 * f 6 * h 0 ^ 2 - 27 * h 0 ^ 2 * h 3 ^ 2 + 18 * h 0 * h 1 * h 2 * h 3 - 4 * h 0 * h 2 ^ 3 -
    4 * h 1 ^ 3 * h 3 + h 1 ^ 2 * h 2 ^ 2

/-- The 57 terms of `HyperellipticEquation.J₄` with a factor `f₀`. -/
private noncomputable def J₄part₀ (E : HyperellipticEquation 2 R) : R :=
  letI f : ℕ → R := E.f.coeff
  letI h : ℕ → R := E.h.coeff
  5280 * f 0 ^ 2 * f 6 ^ 2 + 2640 * f 0 ^ 2 * f 6 * h 3 ^ 2 + 330 * f 0 ^ 2 * h 3 ^ 4 -
    1760 * f 0 * f 1 * f 5 * f 6 - 440 * f 0 * f 1 * f 5 * h 3 ^ 2 -
    880 * f 0 * f 1 * f 6 * h 2 * h 3 - 220 * f 0 * f 1 * h 2 * h 3 ^ 3 +
    2624 * f 0 * f 2 * f 4 * f 6 + 656 * f 0 * f 2 * f 4 * h 3 ^ 2 - 800 * f 0 * f 2 * f 5 ^ 2 -
    800 * f 0 * f 2 * f 5 * h 2 * h 3 + 1312 * f 0 * f 2 * f 6 * h 1 * h 3 +
    656 * f 0 * f 2 * f 6 * h 2 ^ 2 + 328 * f 0 * f 2 * h 1 * h 3 ^ 3 -
    36 * f 0 * f 2 * h 2 ^ 2 * h 3 ^ 2 - 1344 * f 0 * f 3 ^ 2 * f 6 -
    336 * f 0 * f 3 ^ 2 * h 3 ^ 2 + 480 * f 0 * f 3 * f 4 * f 5 +
    240 * f 0 * f 3 * f 4 * h 2 * h 3 + 240 * f 0 * f 3 * f 5 * h 1 * h 3 +
    120 * f 0 * f 3 * f 5 * h 2 ^ 2 - 1344 * f 0 * f 3 * f 6 * h 0 * h 3 -
    1344 * f 0 * f 3 * f 6 * h 1 * h 2 - 336 * f 0 * f 3 * h 0 * h 3 ^ 3 -
    216 * f 0 * f 3 * h 1 * h 2 * h 3 ^ 2 + 60 * f 0 * f 3 * h 2 ^ 3 * h 3 - 128 * f 0 * f 4 ^ 3 -
    192 * f 0 * f 4 ^ 2 * h 1 * h 3 - 96 * f 0 * f 4 ^ 2 * h 2 ^ 2 +
    240 * f 0 * f 4 * f 5 * h 0 * h 3 + 240 * f 0 * f 4 * f 5 * h 1 * h 2 +
    1312 * f 0 * f 4 * f 6 * h 0 * h 2 + 656 * f 0 * f 4 * f 6 * h 1 ^ 2 +
    448 * f 0 * f 4 * h 0 * h 2 * h 3 ^ 2 + 68 * f 0 * f 4 * h 1 ^ 2 * h 3 ^ 2 +
    24 * f 0 * f 4 * h 1 * h 2 ^ 2 * h 3 - 24 * f 0 * f 4 * h 2 ^ 4 -
    400 * f 0 * f 5 ^ 2 * h 0 * h 2 - 200 * f 0 * f 5 ^ 2 * h 1 ^ 2 -
    880 * f 0 * f 5 * f 6 * h 0 * h 1 - 100 * f 0 * f 5 * h 0 * h 1 * h 3 ^ 2 -
    340 * f 0 * f 5 * h 0 * h 2 ^ 2 * h 3 - 80 * f 0 * f 5 * h 1 ^ 2 * h 2 * h 3 +
    60 * f 0 * f 5 * h 1 * h 2 ^ 3 + 2640 * f 0 * f 6 ^ 2 * h 0 ^ 2 +
    984 * f 0 * f 6 * h 0 ^ 2 * h 3 ^ 2 - 456 * f 0 * f 6 * h 0 * h 1 * h 2 * h 3 +
    328 * f 0 * f 6 * h 0 * h 2 ^ 3 + 328 * f 0 * f 6 * h 1 ^ 3 * h 3 -
    172 * f 0 * f 6 * h 1 ^ 2 * h 2 ^ 2 + 81 * f 0 * h 0 ^ 2 * h 3 ^ 4 -
    54 * f 0 * h 0 * h 1 * h 2 * h 3 ^ 3 + 12 * f 0 * h 0 * h 2 ^ 3 * h 3 ^ 2 +
    66 * f 0 * h 1 ^ 3 * h 3 ^ 3 - 57 * f 0 * h 1 ^ 2 * h 2 ^ 2 * h 3 ^ 2 +
    18 * f 0 * h 1 * h 2 ^ 4 * h 3 - 2 * f 0 * h 2 ^ 6

/-- The 58 terms of `HyperellipticEquation.J₄` with a factor `f₁` but none `f₀`. -/
private noncomputable def J₄part₁ (E : HyperellipticEquation 2 R) : R :=
  letI f : ℕ → R := E.f.coeff
  letI h : ℕ → R := E.h.coeff
  480 * f 1 ^ 2 * f 5 ^ 2 - 800 * f 1 ^ 2 * f 4 * f 6 - 200 * f 1 ^ 2 * f 4 * h 3 ^ 2 +
    480 * f 1 ^ 2 * f 5 * h 2 * h 3 - 400 * f 1 ^ 2 * f 6 * h 1 * h 3 -
    200 * f 1 ^ 2 * f 6 * h 2 ^ 2 - 100 * f 1 ^ 2 * h 1 * h 3 ^ 3 +
    70 * f 1 ^ 2 * h 2 ^ 2 * h 3 ^ 2 + 480 * f 1 * f 2 * f 3 * f 6 +
    120 * f 1 * f 2 * f 3 * h 3 ^ 2 - 224 * f 1 * f 2 * f 4 * f 5 -
    112 * f 1 * f 2 * f 4 * h 2 * h 3 - 112 * f 1 * f 2 * f 5 * h 1 * h 3 -
    56 * f 1 * f 2 * f 5 * h 2 ^ 2 + 240 * f 1 * f 2 * f 6 * h 0 * h 3 +
    240 * f 1 * f 2 * f 6 * h 1 * h 2 + 60 * f 1 * f 2 * h 0 * h 3 ^ 3 +
    4 * f 1 * f 2 * h 1 * h 2 * h 3 ^ 2 - 28 * f 1 * f 2 * h 2 ^ 3 * h 3 -
    16 * f 1 * f 3 ^ 2 * f 5 - 8 * f 1 * f 3 ^ 2 * h 2 * h 3 + 32 * f 1 * f 3 * f 4 ^ 2 +
    32 * f 1 * f 3 * f 4 * h 1 * h 3 + 16 * f 1 * f 3 * f 4 * h 2 ^ 2 -
    16 * f 1 * f 3 * f 5 * h 0 * h 3 - 16 * f 1 * f 3 * f 5 * h 1 * h 2 +
    240 * f 1 * f 3 * f 6 * h 0 * h 2 + 120 * f 1 * f 3 * f 6 * h 1 ^ 2 +
    52 * f 1 * f 3 * h 0 * h 2 * h 3 ^ 2 + 38 * f 1 * f 3 * h 1 ^ 2 * h 3 ^ 2 +
    2 * f 1 * f 3 * h 2 ^ 4 + 16 * f 1 * f 4 ^ 2 * h 0 * h 3 + 16 * f 1 * f 4 ^ 2 * h 1 * h 2 -
    112 * f 1 * f 4 * f 5 * h 0 * h 2 - 56 * f 1 * f 4 * f 5 * h 1 ^ 2 -
    800 * f 1 * f 4 * f 6 * h 0 * h 1 - 184 * f 1 * f 4 * h 0 * h 1 * h 3 ^ 2 -
    48 * f 1 * f 4 * h 0 * h 2 ^ 2 * h 3 - 12 * f 1 * f 4 * h 1 ^ 2 * h 2 * h 3 +
    8 * f 1 * f 4 * h 1 * h 2 ^ 3 + 480 * f 1 * f 5 ^ 2 * h 0 * h 1 -
    440 * f 1 * f 5 * f 6 * h 0 ^ 2 - 114 * f 1 * f 5 * h 0 ^ 2 * h 3 ^ 2 +
    416 * f 1 * f 5 * h 0 * h 1 * h 2 * h 3 - 28 * f 1 * f 5 * h 0 * h 2 ^ 3 -
    28 * f 1 * f 5 * h 1 ^ 3 * h 3 - 18 * f 1 * f 5 * h 1 ^ 2 * h 2 ^ 2 -
    100 * f 1 * f 6 * h 0 ^ 2 * h 2 * h 3 - 340 * f 1 * f 6 * h 0 * h 1 ^ 2 * h 3 -
    80 * f 1 * f 6 * h 0 * h 1 * h 2 ^ 2 + 60 * f 1 * f 6 * h 1 ^ 3 * h 2 -
    27 * f 1 * h 0 ^ 2 * h 2 * h 3 ^ 3 - 81 * f 1 * h 0 * h 1 ^ 2 * h 3 ^ 3 +
    72 * f 1 * h 0 * h 1 * h 2 ^ 2 * h 3 ^ 2 - 13 * f 1 * h 0 * h 2 ^ 4 * h 3 +
    5 * f 1 * h 1 ^ 3 * h 2 * h 3 ^ 2 - 5 * f 1 * h 1 ^ 2 * h 2 ^ 3 * h 3 + f 1 * h 1 * h 2 ^ 5

/-- The 52 terms of `HyperellipticEquation.J₄` with a factor `f₂` but none `f₀, f₁`. -/
private noncomputable def J₄part₂ (E : HyperellipticEquation 2 R) : R :=
  letI f : ℕ → R := E.f.coeff
  letI h : ℕ → R := E.h.coeff
  32 * f 2 ^ 2 * f 3 * f 5 - 128 * f 2 ^ 3 * f 6 - 32 * f 2 ^ 3 * h 3 ^ 2 +
    16 * f 2 ^ 2 * f 3 * h 2 * h 3 + 32 * f 2 ^ 2 * f 4 ^ 2 + 32 * f 2 ^ 2 * f 4 * h 1 * h 3 +
    16 * f 2 ^ 2 * f 4 * h 2 ^ 2 + 16 * f 2 ^ 2 * f 5 * h 0 * h 3 + 16 * f 2 ^ 2 * f 5 * h 1 * h 2 -
    192 * f 2 ^ 2 * f 6 * h 0 * h 2 - 96 * f 2 ^ 2 * f 6 * h 1 ^ 2 -
    40 * f 2 ^ 2 * h 0 * h 2 * h 3 ^ 2 - 16 * f 2 ^ 2 * h 1 ^ 2 * h 3 ^ 2 +
    16 * f 2 ^ 2 * h 1 * h 2 ^ 2 * h 3 + 2 * f 2 ^ 2 * h 2 ^ 4 - 32 * f 2 * f 3 ^ 2 * f 4 -
    16 * f 2 * f 3 ^ 2 * h 1 * h 3 - 8 * f 2 * f 3 ^ 2 * h 2 ^ 2 -
    32 * f 2 * f 3 * f 4 * h 0 * h 3 - 32 * f 2 * f 3 * f 4 * h 1 * h 2 +
    32 * f 2 * f 3 * f 5 * h 0 * h 2 + 16 * f 2 * f 3 * f 5 * h 1 ^ 2 +
    240 * f 2 * f 3 * f 6 * h 0 * h 1 + 44 * f 2 * f 3 * h 0 * h 1 * h 3 ^ 2 +
    8 * f 2 * f 3 * h 0 * h 2 ^ 2 * h 3 - 8 * f 2 * f 3 * h 1 ^ 2 * h 2 * h 3 -
    8 * f 2 * f 3 * h 1 * h 2 ^ 3 + 32 * f 2 * f 4 ^ 2 * h 0 * h 2 + 16 * f 2 * f 4 ^ 2 * h 1 ^ 2 -
    112 * f 2 * f 4 * f 5 * h 0 * h 1 + 656 * f 2 * f 4 * f 6 * h 0 ^ 2 +
    156 * f 2 * f 4 * h 0 ^ 2 * h 3 ^ 2 - 40 * f 2 * f 4 * h 0 * h 1 * h 2 * h 3 +
    16 * f 2 * f 4 * h 0 * h 2 ^ 3 + 16 * f 2 * f 4 * h 1 ^ 3 * h 3 -
    200 * f 2 * f 5 ^ 2 * h 0 ^ 2 - 184 * f 2 * f 5 * h 0 ^ 2 * h 2 * h 3 -
    48 * f 2 * f 5 * h 0 * h 1 ^ 2 * h 3 - 12 * f 2 * f 5 * h 0 * h 1 * h 2 ^ 2 +
    8 * f 2 * f 5 * h 1 ^ 3 * h 2 + 448 * f 2 * f 6 * h 0 ^ 2 * h 1 * h 3 +
    68 * f 2 * f 6 * h 0 ^ 2 * h 2 ^ 2 + 24 * f 2 * f 6 * h 0 * h 1 ^ 2 * h 2 -
    24 * f 2 * f 6 * h 1 ^ 4 + 108 * f 2 * h 0 ^ 2 * h 1 * h 3 ^ 3 -
    27 * f 2 * h 0 ^ 2 * h 2 ^ 2 * h 3 ^ 2 - 18 * f 2 * h 0 * h 1 ^ 2 * h 2 * h 3 ^ 2 -
    2 * f 2 * h 0 * h 1 * h 2 ^ 3 * h 3 + 2 * f 2 * h 0 * h 2 ^ 5 - 2 * f 2 * h 1 ^ 4 * h 3 ^ 2 +
    4 * f 2 * h 1 ^ 3 * h 2 ^ 2 * h 3 - f 2 * h 1 ^ 2 * h 2 ^ 4

/-- The 32 terms of `HyperellipticEquation.J₄` with a factor `f₃` but none `f₀, f₁, f₂`. -/
private noncomputable def J₄part₃ (E : HyperellipticEquation 2 R) : R :=
  letI f : ℕ → R := E.f.coeff
  letI h : ℕ → R := E.h.coeff
  6 * f 3 ^ 4 + 12 * f 3 ^ 3 * h 0 * h 3 + 12 * f 3 ^ 3 * h 1 * h 2 -
    16 * f 3 ^ 2 * f 4 * h 0 * h 2 - 8 * f 3 ^ 2 * f 4 * h 1 ^ 2 - 8 * f 3 ^ 2 * f 5 * h 0 * h 1 -
    336 * f 3 ^ 2 * f 6 * h 0 ^ 2 - 75 * f 3 ^ 2 * h 0 ^ 2 * h 3 ^ 2 +
    6 * f 3 ^ 2 * h 0 * h 1 * h 2 * h 3 - 4 * f 3 ^ 2 * h 0 * h 2 ^ 3 -
    4 * f 3 ^ 2 * h 1 ^ 3 * h 3 + 7 * f 3 ^ 2 * h 1 ^ 2 * h 2 ^ 2 + 16 * f 3 * f 4 ^ 2 * h 0 * h 1 +
    120 * f 3 * f 4 * f 5 * h 0 ^ 2 + 44 * f 3 * f 4 * h 0 ^ 2 * h 2 * h 3 +
    8 * f 3 * f 4 * h 0 * h 1 ^ 2 * h 3 - 8 * f 3 * f 4 * h 0 * h 1 * h 2 ^ 2 -
    8 * f 3 * f 4 * h 1 ^ 3 * h 2 + 52 * f 3 * f 5 * h 0 ^ 2 * h 1 * h 3 +
    38 * f 3 * f 5 * h 0 ^ 2 * h 2 ^ 2 + 2 * f 3 * f 5 * h 1 ^ 4 - 336 * f 3 * f 6 * h 0 ^ 3 * h 3 -
    216 * f 3 * f 6 * h 0 ^ 2 * h 1 * h 2 + 60 * f 3 * f 6 * h 0 * h 1 ^ 3 -
    81 * f 3 * h 0 ^ 3 * h 3 ^ 3 - 27 * f 3 * h 0 ^ 2 * h 1 * h 2 * h 3 ^ 2 +
    15 * f 3 * h 0 ^ 2 * h 2 ^ 3 * h 3 + 15 * f 3 * h 0 * h 1 ^ 3 * h 3 ^ 2 +
    3 * f 3 * h 0 * h 1 ^ 2 * h 2 ^ 2 * h 3 - 3 * f 3 * h 0 * h 1 * h 2 ^ 4 -
    3 * f 3 * h 1 ^ 4 * h 2 * h 3 + f 3 * h 1 ^ 3 * h 2 ^ 3

/-- The 36 terms of `HyperellipticEquation.J₄` with none of `f₀, f₁, f₂, f₃`. -/
private noncomputable def J₄part₄ (E : HyperellipticEquation 2 R) : R :=
  letI f : ℕ → R := E.f.coeff
  letI h : ℕ → R := E.h.coeff
  16 * f 4 ^ 2 * h 0 * h 1 ^ 2 * h 2 - 32 * f 4 ^ 3 * h 0 ^ 2 - 40 * f 4 ^ 2 * h 0 ^ 2 * h 1 * h 3 -
    16 * f 4 ^ 2 * h 0 ^ 2 * h 2 ^ 2 + 2 * f 4 ^ 2 * h 1 ^ 4 + 60 * f 4 * f 5 * h 0 ^ 3 * h 3 +
    4 * f 4 * f 5 * h 0 ^ 2 * h 1 * h 2 - 28 * f 4 * f 5 * h 0 * h 1 ^ 3 +
    328 * f 4 * f 6 * h 0 ^ 3 * h 2 - 36 * f 4 * f 6 * h 0 ^ 2 * h 1 ^ 2 +
    108 * f 4 * h 0 ^ 3 * h 2 * h 3 ^ 2 - 27 * f 4 * h 0 ^ 2 * h 1 ^ 2 * h 3 ^ 2 -
    18 * f 4 * h 0 ^ 2 * h 1 * h 2 ^ 2 * h 3 - 2 * f 4 * h 0 ^ 2 * h 2 ^ 4 -
    2 * f 4 * h 0 * h 1 ^ 3 * h 2 * h 3 + 4 * f 4 * h 0 * h 1 ^ 2 * h 2 ^ 3 +
    2 * f 4 * h 1 ^ 5 * h 3 - f 4 * h 1 ^ 4 * h 2 ^ 2 - 100 * f 5 ^ 2 * h 0 ^ 3 * h 2 +
    70 * f 5 ^ 2 * h 0 ^ 2 * h 1 ^ 2 - 220 * f 5 * f 6 * h 0 ^ 3 * h 1 -
    27 * f 5 * h 0 ^ 3 * h 1 * h 3 ^ 2 - 81 * f 5 * h 0 ^ 3 * h 2 ^ 2 * h 3 +
    72 * f 5 * h 0 ^ 2 * h 1 ^ 2 * h 2 * h 3 + 5 * f 5 * h 0 ^ 2 * h 1 * h 2 ^ 3 -
    13 * f 5 * h 0 * h 1 ^ 4 * h 3 - 5 * f 5 * h 0 * h 1 ^ 3 * h 2 ^ 2 + f 5 * h 1 ^ 5 * h 2 +
    330 * f 6 ^ 2 * h 0 ^ 4 + 81 * f 6 * h 0 ^ 4 * h 3 ^ 2 - 54 * f 6 * h 0 ^ 3 * h 1 * h 2 * h 3 +
    66 * f 6 * h 0 ^ 3 * h 2 ^ 3 + 12 * f 6 * h 0 ^ 2 * h 1 ^ 3 * h 3 -
    57 * f 6 * h 0 ^ 2 * h 1 ^ 2 * h 2 ^ 2 + 18 * f 6 * h 0 * h 1 ^ 4 * h 2 - 2 * f 6 * h 1 ^ 6

/-- The **Igusa invariant `J₄`** (LMFDB `g2c.igusa_invariants`) of a genus two Weierstrass equation
`y² + h(x)y = f(x)` over a commutative ring, as a polynomial with integer coefficients in the
coefficients `f₀, …, f₆` of `f` and `h₀, …, h₃` of `h`, with `235` terms, written in five parts by
the first coefficient of `f` in each term. Over a field in which `6 ≠ 0` it is the invariant `J₄` of
the equation (`HyperellipticEquation.igusa_one`). -/
noncomputable def J₄ (E : HyperellipticEquation 2 R) : R :=
  E.J₄part₀ + E.J₄part₁ + E.J₄part₂ + E.J₄part₃ + E.J₄part₄

/-- The polynomial `J₂` in the coefficients commutes with every ring homomorphism. -/
lemma J₂_map (E : HyperellipticEquation 2 R) (φ : R →+* S) : (E.map φ).J₂ = φ E.J₂ := by
  simp [J₂, map_ofNat]

/-- The polynomial `J₄` in the coefficients commutes with every ring homomorphism. -/
lemma J₄_map (E : HyperellipticEquation 2 R) (φ : R →+* S) : (E.map φ).J₄ = φ E.J₄ := by
  simp [J₄, J₄part₀, J₄part₁, J₄part₂, J₄part₃, J₄part₄, map_ofNat]

/-- The coefficients of the sextic `4f + h²`. -/
lemma coeff_simplifiedPolynomial (E : HyperellipticEquation 2 R) (j : ℕ) :
    E.simplifiedPolynomial.coeff j = 4 * E.f.coeff j +
      ∑ i ∈ range (j + 1), E.h.coeff i * E.h.coeff (j - i) := by
  rw [simplifiedPolynomial, coeff_add, coeff_ofNat_mul, sq, coeff_mul,
    Nat.sum_antidiagonal_eq_sum_range_succ_mk]

private lemma binaryIgusaNum_simplifiedPolynomial_zero (E : HyperellipticEquation 2 R) :
    E.simplifiedPolynomial.binaryIgusaNum 0 = 4 * E.J₂ := by
  have h (j : ℕ) (hj : 4 ≤ j) : E.h.coeff j = 0 :=
    coeff_eq_zero_of_natDegree_lt (E.natDegree_h_le.trans_lt hj)
  simp only [binaryIgusaNum, Matrix.cons_val]
  simp only [coeff_simplifiedPolynomial, sum_range_succ, sum_range_zero, h 4 le_rfl,
    h 5 (by norm_num), h 6 (by norm_num), J₂]
  ring1

private lemma binaryIgusaNum_simplifiedPolynomial_one (E : HyperellipticEquation 2 R) :
    E.simplifiedPolynomial.binaryIgusaNum 1 = 128 * E.J₄ := by
  have h (j : ℕ) (hj : 4 ≤ j) : E.h.coeff j = 0 :=
    coeff_eq_zero_of_natDegree_lt (E.natDegree_h_le.trans_lt hj)
  simp only [binaryIgusaNum, Matrix.cons_val]
  simp only [coeff_simplifiedPolynomial, sum_range_succ, sum_range_zero, h 4 le_rfl,
    h 5 (by norm_num), h 6 (by norm_num), J₄, J₄part₀, J₄part₁, J₄part₂, J₄part₃, J₄part₄]
  grind

/-- **The Igusa invariant `J₂` is a polynomial with integer coefficients in the coefficients**
(LMFDB `g2c.igusa_invariants`): for a genus two Weierstrass equation `y² + h(x)y = f(x)` over a
field in which `2 ≠ 0`, the invariant `J₂` is the polynomial `HyperellipticEquation.J₂` in the
coefficients of `f` and `h`. -/
lemma igusa_zero (E : HyperellipticEquation 2 K) (h2 : (2 : K) ≠ 0) :
    E.igusa 0 = algebraMap K _ E.J₂ := by
  have h8 : (8 : E.simplifiedPolynomial.SplittingField) ≠ 0 := by
    have h : algebraMap K E.simplifiedPolynomial.SplittingField (2 ^ 3) ≠ 0 :=
      (map_ne_zero_iff _ (algebraMap K _).injective).mpr (pow_ne_zero 3 h2)
    rwa [map_pow, map_ofNat, show (2 : E.simplifiedPolynomial.SplittingField) ^ 3 = 8 by norm_num]
      at h
  have hI : E.simplifiedPolynomial.igusaClebsch 0 =
      algebraMap K _ (E.simplifiedPolynomial.binaryIgusaClebsch 0) :=
    E.igusaClebsch_eq_algebraMap_binaryIgusaClebsch 0
  rw [igusa, Polynomial.igusa, Matrix.cons_val_zero, hI, binaryIgusaClebsch_zero_eq,
    binaryIgusaNum_simplifiedPolynomial_zero, ← mul_assoc, show (2 : K) * 4 = 8 by norm_num,
    map_mul, map_ofNat, mul_div_cancel_left₀ _ h8]

/-- **The Igusa invariant `J₄` is a polynomial with integer coefficients in the coefficients**
(LMFDB `g2c.igusa_invariants`): for a genus two Weierstrass equation `y² + h(x)y = f(x)` over a
field in which `6 ≠ 0`, the invariant `J₄` is the polynomial `HyperellipticEquation.J₄` in the
coefficients of `f` and `h`. -/
lemma igusa_one (E : HyperellipticEquation 2 K) (h6 : (6 : K) ≠ 0) :
    E.igusa 1 = algebraMap K _ E.J₄ := by
  have h128 : (128 : K) ≠ 0 := by
    rw [show (128 : K) = 2 ^ 7 by norm_num]
    exact pow_ne_zero 7 (left_ne_zero_of_mul (show (2 : K) * 3 ≠ 0 by
      rwa [show (2 : K) * 3 = 6 by norm_num]))
  have hp : E.simplifiedPolynomial.natDegree ≤ 6 :=
    E.toModel.natDegree_weierstrassForm_le
  rw [igusa, igusa_eq_algebraMap_binaryIgusaNum hp h6, binaryIgusaNum_simplifiedPolynomial_one,
    show (2 : K) ^ ![2, 7, 10, 16, 12] 1 = 128 by norm_num, mul_div_cancel_left₀ _ h128]

/-- **The Igusa invariants of an integral equation are integers divided by powers of `2`** (LMFDB
`g2c.igusa_invariants`): for a genus two Weierstrass equation `y² + h(x)y = f(x)` with integer
coefficients, `J₂, J₄, J₆, J₈, J₁₀` are the integers `Polynomial.binaryIgusaNum` of the sextic
`4f + h²` divided by `2²`, `2⁷`, `2¹⁰`, `2¹⁶` and `2¹²`. In particular they are integral at every
odd prime. -/
lemma igusa_toRat (E : HyperellipticEquation 2 ℤ) (k : Fin 5) : E.toRat.igusa k =
    algebraMap ℚ _ (E.simplifiedPolynomial.binaryIgusaNum k / 2 ^ ![2, 7, 10, 16, 12] k) := by
  have hp : E.toRat.simplifiedPolynomial.natDegree ≤ 6 :=
    E.toRat.toModel.natDegree_weierstrassForm_le
  rw [igusa, igusa_eq_algebraMap_binaryIgusaNum hp (by norm_num), simplifiedPolynomial_map,
    binaryIgusaNum_map _ (RingHom.injective_int _), eq_intCast]

/-- **The Igusa invariant `J₂` of an integral equation is an integer** (LMFDB
`g2c.igusa_invariants`: "These invariants will be integral whenever `f` is integral"): for a genus
two Weierstrass equation `y² + h(x)y = f(x)` with integer coefficients, `J₂` is the integer
`HyperellipticEquation.J₂`. -/
lemma igusa_zero_toRat (E : HyperellipticEquation 2 ℤ) : E.toRat.igusa 0 = E.J₂ := by
  rw [igusa_zero _ two_ne_zero, J₂_map, eq_intCast, map_intCast]

/-- **The Igusa invariant `J₄` of an integral equation is an integer** (LMFDB
`g2c.igusa_invariants`: "These invariants will be integral whenever `f` is integral"): for a genus
two Weierstrass equation `y² + h(x)y = f(x)` with integer coefficients, `J₄` is the integer
`HyperellipticEquation.J₄`. -/
lemma igusa_one_toRat (E : HyperellipticEquation 2 ℤ) : E.toRat.igusa 1 = E.J₄ := by
  rw [igusa_one _ (by norm_num), J₄_map, eq_intCast, map_intCast]

/-- The genus two Weierstrass equation `y² + 2h(x)y = 4f(x)`, the image of `y² + h(x)y = f(x)` under
`y ↦ 2y`. -/
noncomputable def twoMulY (E : HyperellipticEquation 2 R) : HyperellipticEquation 2 R :=
  ⟨C 2 * E.h, C 4 * E.f, (natDegree_C_mul_le _ _).trans E.natDegree_h_le,
    (natDegree_C_mul_le _ _).trans E.natDegree_f_le⟩

private lemma toRat_twoMulY (E : HyperellipticEquation 2 ℤ) :
    E.twoMulY.toRat = E.toRat.changeOfVariables 1 0 0 1 2⁻¹ 0 (by simp) := by
  have hh : (E.h.map (Int.castRingHom ℚ)).binaryComp 3 1 0 0 1 = E.h.map (Int.castRingHom ℚ) :=
    binaryComp_one_zero_zero_one E.toRat.natDegree_h_le
  have hf : (E.f.map (Int.castRingHom ℚ)).binaryComp 6 1 0 0 1 = E.f.map (Int.castRingHom ℚ) :=
    binaryComp_one_zero_zero_one E.toRat.natDegree_f_le
  ext1
  · simp [twoMulY, changeOfVariables, hh, map_ofNat]
  · norm_num [twoMulY, changeOfVariables, hf, map_ofNat]

/-- **The equation `y² + 2h(x)y = 4f(x)` is isomorphic to `y² + h(x)y = f(x)`** over `ℚ`, by
`y ↦ 2y`, for an integral equation of nonzero discriminant. -/
lemma nonempty_algEquiv_twoMulY (E : HyperellipticEquation 2 ℤ) (hE : E.toRat.discriminant ≠ 0) :
    Nonempty (E.twoMulY.toRat.FunctionField ≃ₐ[ℚ] E.toRat.FunctionField) := by
  rcases E.toRat.nonempty_algEquiv_changeOfVariables (natDegree_zero.trans_le (Nat.zero_le _)) hE
    (by norm_num : (1 : ℚ) * 1 - 0 * 0 ≠ 0) (inv_ne_zero two_ne_zero) with ⟨τ⟩
  rw [← toRat_twoMulY] at τ
  exact ⟨(RingEquiv.ofClass τ).symm.toRatAlgEquiv⟩

/-- **The Igusa invariants of `y² + 2h(x)y = 4f(x)` are integers** (LMFDB `g2c.igusa_invariants`:
"For genus 2 curves over `ℚ` we may assume that the Igusa invariants are integral"): for an integral
equation `y² + h(x)y = f(x)`, the invariants `J₂, J₄, J₆, J₈, J₁₀` of `y² + 2h(x)y = 4f(x)`, an
integral equation isomorphic to it over `ℚ` (`HyperellipticEquation.nonempty_algEquiv_twoMulY`), are
the integers `2²P₂, 2P₄, 2²P₆, 4P₂P₆ - P₄²` and `2⁸D` in the numerators `P₂, P₄, P₆, 4P₂P₆ - P₄²`
and `D` (`Polynomial.binaryIgusaNum`) of `4f + h²`, as its sextic is `4(4f + h²)`. As every genus
two curve over `ℚ` has an integral equation (`GenusTwoCurve.exists_isMinimalEquation`), every such
curve has an integral equation with integral Igusa invariants. -/
lemma igusa_toRat_twoMulY (E : HyperellipticEquation 2 ℤ) (k : Fin 5) : E.twoMulY.toRat.igusa k =
    (2 ^ ![2, 1, 2, 0, 8] k * E.simplifiedPolynomial.binaryIgusaNum k : ℤ) := by
  have hs : E.twoMulY.simplifiedPolynomial = C 4 * E.simplifiedPolynomial := by
    simp only [simplifiedPolynomial, twoMulY, map_ofNat]
    ring1
  have h : ((C 4 * E.simplifiedPolynomial).binaryIgusaNum k : ℚ) / 2 ^ ![2, 7, 10, 16, 12] k =
      ((2 ^ ![2, 1, 2, 0, 8] k * E.simplifiedPolynomial.binaryIgusaNum k : ℤ) : ℚ) := by
    rcases eq_or_ne k 4 with rfl | hk
    · have hD : ((C 4 * E.simplifiedPolynomial).map (Int.castRingHom ℚ)).binaryIgusaNum 4 =
          4 ^ (2 * 6 - 2) * (E.simplifiedPolynomial.map (Int.castRingHom ℚ)).binaryIgusaNum 4 := by
        rw [Polynomial.map_mul, map_C, map_ofNat]
        exact binaryDiscr_C_mul (by norm_num) four_ne_zero
      rw [binaryIgusaNum_map _ (RingHom.injective_int _),
        binaryIgusaNum_map _ (RingHom.injective_int _), eq_intCast (Int.castRingHom ℚ),
        eq_intCast (Int.castRingHom ℚ)] at hD
      rw [hD]
      push_cast
      ring1
    rw [binaryIgusaNum_C_mul_of_ne _ _ hk]
    fin_cases k <;> simp at hk ⊢ <;> ring1
  rw [igusa_toRat, hs, h, map_intCast]

/-- **The G2-invariants of an equation with invertible discriminant are integral away from `2`**
(LMFDB `g2c.g2_invariants`: "if one of the invariants contains a prime in its denominator, then the
curve will have bad reduction at that prime over any extension of the base field"): let `E₀` be a
genus two Weierstrass equation over a subring `R` of a field `K` in which `6 ≠ 0`, with `2` and the
discriminant of `E₀` invertible in `R`. Then its G2-invariants over `K` are integral over `R`. This
extends `HyperellipticEquation.isIntegral_g2Invariants_map` to residue characteristic `3`: for a
valuation ring `R` of `K` of residue characteristic other than `2`, they lie in `R`. -/
@[deprecated
  "use `HyperellipticEquation.isIntegral_g2Invariants_map_of_injective`, which drops `h2`"
  (since := "2026-12-24")]
lemma isIntegral_g2Invariants_map_of_isUnit_two [Algebra R K]
    (hR : Function.Injective (algebraMap R K)) (h2 : IsUnit (2 : R)) (h6 : (6 : K) ≠ 0)
    {E₀ : HyperellipticEquation 2 R} (hE₀ : IsUnit E₀.toModel.Δ) (k : Fin 3) :
    IsIntegral R ((E₀.map (algebraMap R K)).g2Invariants k) := by
  have hJ (j : Fin 5) :
      (E₀.map (algebraMap R K)).simplifiedPolynomial.igusa j ∈ integralClosure R _ := by
    rcases h2.pow (![2, 7, 10, 16, 12] j) with ⟨u, hu⟩
    rw [igusa_eq_algebraMap_binaryIgusaNum (p := (E₀.map (algebraMap R K)).simplifiedPolynomial)
      (E₀.map _).toModel.natDegree_weierstrassForm_le h6, simplifiedPolynomial_map,
      binaryIgusaNum_map _ hR, ← map_ofNat (algebraMap R K) 2, ← map_pow, ← hu, div_eq_mul_inv,
      ← map_units_inv, ← map_mul, ← IsScalarTower.algebraMap_apply]
    exact isIntegral_algebraMap
  let _ : Invertible (2 : K) :=
    invertibleOfNonzero (left_ne_zero_of_mul (by norm_num [h6] : (2 : K) * 3 ≠ 0))
  have hd : ((E₀.map (algebraMap R K)).simplifiedPolynomial.igusa 4)⁻¹ ∈ integralClosure R _ := by
    rcases hE₀ with ⟨u, hu⟩
    rw [← igusa, igusa_four, ← Δ_toModel, toModel_map, E₀.toModel.map_Δ,
      ← IsScalarTower.algebraMap_apply, ← hu, ← map_units_inv]
    exact isIntegral_algebraMap
  rw [← mem_integralClosure_iff, g2Invariants, Polynomial.g2Invariants]
  split_ifs <;> fin_cases k <;>
    simp (maxDischargeDepth := 3) [div_eq_mul_inv, ← inv_pow, mul_mem, pow_mem, hJ, hd]

end HyperellipticEquation
