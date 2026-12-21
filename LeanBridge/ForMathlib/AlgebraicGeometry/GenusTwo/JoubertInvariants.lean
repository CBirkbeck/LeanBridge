import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# Joubert's functions of six points of the projective line

Six points `rᵢ = (xᵢ:zᵢ)` of the projective line over a commutative ring, with brackets
`(ij) = xᵢ zⱼ - xⱼ zᵢ`, have fifteen synthemes: the products `(ij)(kl)(mn)` of the brackets along
the fifteen perfect matchings of the six indices. Each of Sylvester's six synthematic totals
consists of five synthemes whose matchings partition the fifteen pairs of indices. Any two totals
share exactly one syntheme, and each syntheme lies in exactly two totals. With suitable signs, the
sums `x₀, …, x₅` of the synthemes of each total are Joubert's functions of the six points. They
carry the Igusa–Clebsch invariants of the binary sextic `∏ (zᵢ x - xᵢ z)`, and they determine the
six points up to a Möbius transformation:

* the syntheme `m_ab` shared by the totals `a ≠ b` satisfies `x_a + x_b = 4 m_ab`, and `∑ x_a = 0`;
* `∑ x_a³ = 0`;
* a permutation of the six points permutes Joubert's functions, up to a common sign, through the
  outer automorphism of `S₆`, and every permutation of Joubert's functions arises in this way;
* a monic sextic whose roots `y_a` satisfy `∑ y_a = ∑ y_a³ = 0` is determined, if `6` is invertible,
  by `∑ y_a²`, `∑ y_a⁴`, `∑ y_a⁶` and `∏_{b ≠ 0} (y₀ + y_b)`.

## Main definitions

* `Polynomial.sexticBracket`: the bracket `(ij) = xᵢ zⱼ - xⱼ zᵢ` of two of six points.
* `Polynomial.joubertSyntheme`: the syntheme `m_ab` shared by the synthematic totals `a` and `b`.
* `Polynomial.joubert`: Joubert's function `x_a = ∑_b m_ab` of the synthematic total `a`.
* `Polynomial.joubertSwap`: the permutation of the totals induced by a transposition of the points.

## Main results

* `Polynomial.joubert_add_joubert`: `x_a + x_b = 4 m_ab`.
* `Polynomial.sum_joubert`, `Polynomial.sum_joubert_pow_three`: `∑ x_a = ∑ x_a³ = 0`.
* `Polynomial.joubert_comp_swap`, `Polynomial.exists_joubert_comp_eq`: the action of `S₆` on
  Joubert's functions.
* `Polynomial.thirty_two_mul_sexticBracket_triangles`: the product of the brackets along two
  disjoint triangles in terms of Joubert's functions.
* `Polynomial.C_mul_prod_X_sub_C_eq_of_sum_eq_zero`: a sextic from the power sums of its roots.

## References

* J. J. Sylvester, *Elementary researches in the analysis of combinatorial aggregation*, Philos.
  Mag. 24 (1844), 285–296.
* J.-I. Igusa, *Arithmetic variety of moduli for genus two*, Ann. of Math. 72 (1960), 612–649.
-/

open Equiv

variable {R : Type*} [CommRing R] (r : Fin 6 → R × R)

namespace Polynomial

/-- The **bracket** `(ij) = xᵢ zⱼ - xⱼ zᵢ` of the points `rᵢ = (xᵢ:zᵢ)` and `rⱼ = (xⱼ:zⱼ)` of the
projective line. -/
def sexticBracket (i j : Fin 6) : R :=
  (r i).1 * (r j).2 - (r j).1 * (r i).2

lemma sexticBracket_anticomm (i j : Fin 6) : -sexticBracket r i j = sexticBracket r j i := by
  rw [sexticBracket, sexticBracket]
  ring1

/-- The **synthemes of six points**: the entry `(a, b)`, for `a ≠ b`, is the signed product of the
brackets along the perfect matching shared by the synthematic totals `a` and `b`. The total `0`
consists of `(01)(23)(45)`, `(05)(12)(34)`, `(04)(13)(25)`, `(03)(15)(24)` and `(02)(14)(35)`. The
matrix is symmetric, with zero diagonal. -/
def joubertSyntheme : Fin 6 → Fin 6 → R :=
  letI b : Fin 6 → Fin 6 → R := sexticBracket r
  ![![0, b 0 1 * b 2 3 * b 4 5, b 0 5 * b 1 2 * b 3 4, b 0 4 * b 1 3 * b 2 5,
      b 0 3 * b 1 5 * b 2 4, b 0 2 * b 1 4 * b 3 5],
    ![b 0 1 * b 2 3 * b 4 5, 0, b 3 0 * b 1 4 * b 2 5, b 2 0 * b 1 5 * b 3 4,
      b 4 0 * b 1 2 * b 3 5, b 5 0 * b 1 3 * b 2 4],
    ![b 0 5 * b 1 2 * b 3 4, b 3 0 * b 1 4 * b 2 5, 0, b 1 0 * b 2 4 * b 3 5,
      b 2 0 * b 1 3 * b 4 5, b 4 0 * b 1 5 * b 2 3],
    ![b 0 4 * b 1 3 * b 2 5, b 2 0 * b 1 5 * b 3 4, b 1 0 * b 2 4 * b 3 5, 0,
      b 0 5 * b 1 4 * b 2 3, b 0 3 * b 1 2 * b 4 5],
    ![b 0 3 * b 1 5 * b 2 4, b 4 0 * b 1 2 * b 3 5, b 2 0 * b 1 3 * b 4 5,
      b 0 5 * b 1 4 * b 2 3, 0, b 0 1 * b 2 5 * b 3 4],
    ![b 0 2 * b 1 4 * b 3 5, b 5 0 * b 1 3 * b 2 4, b 4 0 * b 1 5 * b 2 3,
      b 0 3 * b 1 2 * b 4 5, b 0 1 * b 2 5 * b 3 4, 0]]

/-- **Joubert's function** `x_a` of six points: the sum of the five synthemes of the synthematic
total `a`. -/
def joubert (a : Fin 6) : R :=
  ∑ b, joubertSyntheme r a b

/-- The permutation of the six synthematic totals that the transposition of the points `i` and
`3 + j` induces on Joubert's functions: a product of three disjoint transpositions, through the
outer automorphism of `S₆`. -/
def joubertSwap : Fin 3 → Fin 3 → Perm (Fin 6) :=
  ![![swap 0 4 * swap 1 2 * swap 3 5, swap 0 3 * swap 1 4 * swap 2 5,
      swap 0 2 * swap 1 5 * swap 3 4],
    ![swap 0 3 * swap 1 5 * swap 2 4, swap 0 5 * swap 1 2 * swap 3 4,
      swap 0 4 * swap 1 3 * swap 2 5],
    ![swap 0 1 * swap 2 5 * swap 3 4, swap 0 4 * swap 1 5 * swap 2 3,
      swap 0 3 * swap 1 2 * swap 4 5]]

/-- **Two of Joubert's functions add up to four times their common syntheme**: `x_a + x_b = 4 m_ab`
for `a < b`. -/
lemma joubert_add_joubert {a b : Fin 6} (h : a < b) :
    joubert r a + joubert r b = 4 * joubertSyntheme r a b := by
  fin_cases a <;> fin_cases b <;> simp only [Fin.reduceFinMk, Fin.reduceLT] at h ⊢ <;>
    simp only [joubert, joubertSyntheme, sexticBracket, Fin.sum_univ_six, Matrix.cons_val] <;>
    ring1

/-- **Joubert's functions add up to zero.** -/
lemma sum_joubert : ∑ a, joubert r a = 0 := by
  simp only [joubert, joubertSyntheme, sexticBracket, Fin.sum_univ_six, Matrix.cons_val]
  ring1

private lemma sexticBracket_triangles : sexticBracket r 0 1 * sexticBracket r 1 2 *
    sexticBracket r 2 0 * (sexticBracket r 3 4 * sexticBracket r 4 5 * sexticBracket r 5 3) =
      joubertSyntheme r 3 5 * joubertSyntheme r 4 5 -
        joubertSyntheme r 0 1 * joubertSyntheme r 0 2 := by
  simp only [joubertSyntheme, sexticBracket, Matrix.cons_val]
  ring1

/-- **The product of the brackets along two disjoint triangles**:
`32 (01)(12)(20)(34)(45)(53) = x₁² + x₂² + x₅² - x₀² - x₃² - x₄²`. -/
lemma thirty_two_mul_sexticBracket_triangles : 32 * (sexticBracket r 0 1 * sexticBracket r 1 2 *
    sexticBracket r 2 0 * (sexticBracket r 3 4 * sexticBracket r 4 5 * sexticBracket r 5 3)) =
      joubert r 1 ^ 2 + joubert r 2 ^ 2 + joubert r 5 ^ 2 - joubert r 0 ^ 2 - joubert r 3 ^ 2 -
        joubert r 4 ^ 2 := by
  have h : ∑ a, joubert r a = 0 := sum_joubert r
  rw [Fin.sum_univ_six] at h
  rw [sexticBracket_triangles]
  linear_combination (-2 * (joubert r 4 + joubert r 5)) * joubert_add_joubert r
    (by decide : (3 : Fin 6) < 5) - 8 * joubertSyntheme r 3 5 * joubert_add_joubert r
    (by decide : (4 : Fin 6) < 5) + 2 * (joubert r 0 + joubert r 2) * joubert_add_joubert r
    (by decide : (0 : Fin 6) < 1) + 8 * joubertSyntheme r 0 1 * joubert_add_joubert r
    (by decide : (0 : Fin 6) < 2) - (joubert r 0 + joubert r 1 + joubert r 2 - joubert r 3 -
    joubert r 4 - joubert r 5) * h

/-- **The cubes of Joubert's functions add up to zero.** -/
lemma sum_joubert_pow_three : ∑ a, joubert r a ^ 3 = 0 := by
  have hP : (joubertSyntheme r 3 5 * joubertSyntheme r 4 5 -
      joubertSyntheme r 0 1 * joubertSyntheme r 0 2) * joubertSyntheme r 1 2 +
        joubertSyntheme r 3 5 * joubertSyntheme r 0 5 * joubertSyntheme r 4 5 = 0 := by
    rw [← sexticBracket_triangles]
    simp only [joubertSyntheme, Matrix.cons_val]
    rw [← sexticBracket_anticomm r 0 2, ← sexticBracket_anticomm r 3 5,
      ← sexticBracket_anticomm r 0 3]
    ring1
  have h : (joubert r 3 + joubert r 5) * (joubert r 4 + joubert r 5) * (joubert r 1 + joubert r 2) -
      (joubert r 0 + joubert r 1) * (joubert r 0 + joubert r 2) * (joubert r 1 + joubert r 2) +
        (joubert r 3 + joubert r 5) * (joubert r 0 + joubert r 5) * (joubert r 4 + joubert r 5) =
          0 := by
    rw [joubert_add_joubert r (by decide : (3 : Fin 6) < 5),
      joubert_add_joubert r (by decide : (4 : Fin 6) < 5),
      joubert_add_joubert r (by decide : (1 : Fin 6) < 2),
      joubert_add_joubert r (by decide : (0 : Fin 6) < 1),
      joubert_add_joubert r (by decide : (0 : Fin 6) < 2),
      joubert_add_joubert r (by decide : (0 : Fin 6) < 5)]
    linear_combination 64 * hP
  have h₅ :
      joubert r 5 = -(joubert r 0 + joubert r 1 + joubert r 2 + joubert r 3 + joubert r 4) := by
    linear_combination (Fin.sum_univ_six _).symm.trans (sum_joubert r)
  rw [Fin.sum_univ_six, h₅]
  rw [h₅] at h
  linear_combination 3 * h

/-- **Joubert's functions under a transposition of the points**: swapping the points `i` and `3 + j`
permutes Joubert's functions by `joubertSwap i j` and changes their sign. -/
lemma joubert_comp_swap (i j : Fin 3) :
    joubert (r ∘ swap (i.castAdd 3) (j.natAdd 3)) = -(joubert r ∘ joubertSwap i j) := by
  funext a
  fin_cases i <;> fin_cases j <;> fin_cases a <;>
    simp only [Fin.reduceFinMk, Fin.reduceCastAdd, Fin.reduceNatAdd, joubertSwap, Matrix.cons_val,
      Function.comp_apply, Pi.neg_apply, Perm.coe_mul, swap_apply_def, Fin.reduceEq, ↓reduceIte,
      joubert, joubertSyntheme, sexticBracket, Fin.sum_univ_six] <;>
    ring1

/-- **Every permutation of Joubert's functions comes from a permutation of the points**, up to a
common sign: the transpositions of the points `i` and `3 + j` induce the permutations
`joubertSwap i j`, which generate `S₆`. -/
lemma exists_joubert_comp_eq (π : Perm (Fin 6)) : ∃ σ : Perm (Fin 6), ∃ n : ℕ, ∀ r : Fin 6 → R × R,
    joubert (r ∘ σ) = (-1) ^ n • (joubert r ∘ π) := by
  let S : Submonoid (Perm (Fin 6)) :=
    { carrier := {π | ∃ σ : Perm (Fin 6), ∃ n : ℕ, ∀ r : Fin 6 → R × R,
        joubert (r ∘ σ) = (-1) ^ n • (joubert r ∘ π)}
      mul_mem' := by
        rintro π π' ⟨σ, n, h⟩ ⟨σ', n', h'⟩
        refine ⟨σ * σ', n + n', fun r ↦ ?_⟩
        rw [Perm.coe_mul, ← Function.comp_assoc, h', h]
        funext a
        simp only [Function.comp_apply, Pi.smul_apply, Perm.coe_mul]
        ring1
      one_mem' := ⟨1, 0, fun r ↦ by
        rw [Perm.coe_one, Function.comp_id, Function.comp_id, pow_zero, one_smul]⟩ }
  have hS (i j : Fin 3) : joubertSwap i j ∈ S :=
    ⟨swap (i.castAdd 3) (j.natAdd 3), 1, fun r ↦ by rw [joubert_comp_swap, pow_one, neg_one_smul]⟩
  have h : ∀ k : Fin 5, swap k.castSucc k.succ = ((![[(0, 1), (0, 2), (1, 1), (0, 1), (2, 0)],
      [(0, 0), (1, 1), (2, 2)], [(0, 0), (0, 2), (1, 0), (0, 0), (2, 1)], [(0, 2), (1, 1), (2, 0)],
      [(0, 0), (0, 1), (1, 0), (0, 0), (2, 2)]] k).map fun p : Fin 3 × Fin 3 ↦
        joubertSwap p.1 p.2).prod := by
    decide
  have hle : Submonoid.closure (Set.range fun k : Fin 5 ↦ swap k.castSucc k.succ) ≤ S := by
    rw [Submonoid.closure_le]
    rintro _ ⟨k, rfl⟩
    dsimp only
    rw [h k]
    exact S.list_prod_mem (List.forall_mem_map.mpr fun p _ ↦ hS p.1 p.2)
  exact hle (Perm.mclosure_swap_castSucc_succ 5 ▸ Submonoid.mem_top π)

/-- **A sextic from the power sums of its roots**: if `∑ y_a = ∑ y_a³ = 0`, then `48 ∏ (X - y_a)` is
`48 X⁶ - 24 p₂ X⁴ + (6 p₂² - 12 p₄) X² - 48 ∏_{b ≠ 0} (y₀ + y_b) X + 6 p₂ p₄ - p₂³ - 8 p₆`, where
`pₖ = ∑ y_aᵏ`. -/
lemma C_mul_prod_X_sub_C_eq_of_sum_eq_zero {y : Fin 6 → R} (h₁ : ∑ a, y a = 0)
    (h₃ : ∑ a, y a ^ 3 = 0) : C 48 * ∏ a, (X - C (y a)) = C 48 * X ^ 6 -
      C (24 * ∑ a, y a ^ 2) * X ^ 4 + C (6 * (∑ a, y a ^ 2) ^ 2 - 12 * ∑ a, y a ^ 4) * X ^ 2 -
        C (48 * ∏ b : Fin 5, (y 0 + y b.succ)) * X +
          C (6 * (∑ a, y a ^ 2) * ∑ a, y a ^ 4 - (∑ a, y a ^ 2) ^ 3 - 8 * ∑ a, y a ^ 6) := by
  have h₅ : y 5 = -(y 0 + y 1 + y 2 + y 3 + y 4) := by
    linear_combination (Fin.sum_univ_six y).symm.trans h₁
  have h : C (∑ a, y a ^ 3) = (0 : R[X]) := by
    rw [h₃, map_zero]
  simp only [Fin.sum_univ_six, Fin.prod_univ_six, Fin.prod_univ_five, Fin.reduceSucc, h₅, map_add,
    map_sub, map_mul, map_neg, map_pow, map_ofNat] at h ⊢
  linear_combination (16 * C (y 0) ^ 2 * X - 16 * X ^ 3 + 8 * (C (y 0) * C (y 1) * C (y 2) +
    C (y 0) * C (y 1) * C (y 3) + C (y 0) * C (y 1) * C (y 4) + C (y 0) * C (y 2) * C (y 3) +
    C (y 0) * C (y 2) * C (y 4) + C (y 0) * C (y 3) * C (y 4) + C (y 1) * C (y 2) * C (y 3) +
    C (y 1) * C (y 2) * C (y 4) + C (y 1) * C (y 3) * C (y 4) + C (y 2) * C (y 3) * C (y 4) -
    (C (y 0) + C (y 1) + C (y 2) + C (y 3) + C (y 4)) * (C (y 0) * C (y 1) + C (y 0) * C (y 2) +
    C (y 0) * C (y 3) + C (y 0) * C (y 4) + C (y 1) * C (y 2) + C (y 1) * C (y 3) +
    C (y 1) * C (y 4) + C (y 2) * C (y 3) + C (y 2) * C (y 4) + C (y 3) * C (y 4)))) * h

end Polynomial
