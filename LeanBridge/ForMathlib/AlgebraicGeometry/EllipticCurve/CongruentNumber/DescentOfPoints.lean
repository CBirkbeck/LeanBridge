import LeanBridge.ForMathlib.AlgebraicGeometry.EllipticCurve.CongruentNumber.Descent

/-!
# Rank zero from the descent classes of rational points

Let `n` be a positive integer with `4 ∤ n`, and `E_n : y² = x³ - n² x` the congruent number curve.
For a point `(x, y)` of `E_n(ℚ)` with `y ≠ 0` and `v₂(x) < v₂(n)`, write `x = A / D²` in lowest
terms, `A = U² b₁` and `A - n D² = V² b₂` with `b₁` and `b₂` squarefree: `(b₁, b₂)` is the class of
`(x, y)` under the complete 2-descent. This file proves that `E_n(ℚ)` has rank `0` when every such
point has class `(1, 1)` (`WeierstrassCurve.IsTrivialCongruentDescentOfPoints n`), with the lemmas
of `LeanBridge.ForMathlib.AlgebraicGeometry.EllipticCurve.CongruentNumber.Descent`: such a point is
twice a rational point, and translating by a point of order `2` brings every point to one with
`v₂(x) < v₂(n)` without changing its double, so that `2 E_n(ℚ) ⊆ 4 E_n(ℚ)`.

Unlike `WeierstrassCurve.IsTrivialCongruentDescent n`, which concerns every pair `(b₁, b₂)` that
meets the local conditions of the 2-descent, the hypothesis here concerns only the classes of
rational points, so that a second descent can exclude the pairs that meet the local conditions but
are not classes of points (as in
`LeanBridge.ForMathlib.AlgebraicGeometry.EllipticCurve.CongruentNumber.SecondDescent`).

## Main definitions

* `WeierstrassCurve.IsTrivialCongruentDescentOfPoints`: every point of `E_n(ℚ)` with `y ≠ 0` and
  `v₂(x) < v₂(n)` has descent class `(1, 1)`.

## Main results

* `WeierstrassCurve.finrank_congruentNumberCurve_eq_zero_of_isTrivialCongruentDescentOfPoints`
  (LMFDB `ec.congruent_number`, `ec.congruent_number_curve`): then `E_n(ℚ)` has rank `0`.

## References

* [J. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], X.1.4 (complete 2-descent).
-/

open WeierstrassCurve Affine

variable {n : ℤ}

namespace WeierstrassCurve

variable (n) in
/-- **The descent classes of the points of `E_n` are trivial** (LMFDB `ec.congruent_number`,
`ec.congruent_number_curve`): for coprime integers `A` and `D` with `A` odd and `D` or `n` even
(that is, `v₂(A / D²) < v₂(n)`, when `4 ∤ n`) such that `A (A - n D²) (A + n D²)` is a square, as
for the `x`-coordinate `A / D²` of a point of `E_n(ℚ)` with `y ≠ 0`, if `A = U² b₁` and
`A - n D² = V² b₂` with `U, V ≠ 0` and `b₁`, `b₂` squarefree, then `b₁ = b₂ = 1`. -/
def IsTrivialCongruentDescentOfPoints : Prop :=
  ∀ A D U V b₁ b₂ : ℤ, IsCoprime A D → Odd A → Even D ∨ Even n → U ^ 2 * b₁ = A → U ≠ 0 →
    Squarefree b₁ → V ^ 2 * b₂ = A - n * D ^ 2 → V ≠ 0 → Squarefree b₂ →
    IsSquare (A * ((A - n * D ^ 2) * (A + n * D ^ 2))) → b₁ = 1 ∧ b₂ = 1

lemma exists_two_nsmul_eq_four_nsmul_of_isTrivialCongruentDescentOfPoints (hn : 0 < n) (h4 : ¬4 ∣ n)
    (h : IsTrivialCongruentDescentOfPoints n) (P : (congruentNumberCurve (n : ℚ)).toAffine.Point) :
    ∃ Q, 2 • P = 4 • Q := by
  have hn' : (n : ℚ) ≠ 0 :=
    Int.cast_ne_zero.mpr hn.ne'
  rcases exists_two_nsmul_eq_zero_and_padicValRat_lt hn' P with ⟨t, ht, hP | ⟨x, y, h', hP, hy, hx⟩⟩
  · exact ⟨0, by rw [eq_neg_of_add_eq_zero_left hP, neg_nsmul, ht, neg_zero, nsmul_zero]⟩
  rcases exists_congruentDescent_of_padicValRat_lt hn h4 ((equation_congruentNumberCurve_iff x y).mp
    h'.1) hy hx with ⟨A, D, U, V, b₁, b₂, -, hAD, hA, hD, hU, hU0, hb₁, hV, hV0, hb₂, hB, -, hs⟩
  rcases h A D U V b₁ b₂ hAD hA hD hU hU0 hb₁ hV hV0 hb₂ hB with ⟨rfl, rfl⟩
  exact ((exists_two_nsmul_eq_some_congruentNumberCurve_iff hn' h').mpr (by simpa using hs)).imp
    fun Q hQ ↦ by rw [← add_zero (2 • P), ← ht, ← nsmul_add, hP, ← hQ, smul_smul]; norm_num

/-- **Rank zero from the classes of points** (LMFDB `ec.congruent_number`,
`ec.congruent_number_curve`): if `n > 0`, `4 ∤ n` and every point `(x, y)` of `E_n(ℚ)` with `y ≠ 0`
and `v₂(x) < v₂(n)` has descent class `(1, 1)`, then `E_n(ℚ)` has rank `0`. -/
lemma finrank_congruentNumberCurve_eq_zero_of_isTrivialCongruentDescentOfPoints (hn : 0 < n)
    (h4 : ¬4 ∣ n) (h : IsTrivialCongruentDescentOfPoints n) :
    Module.finrank ℤ (congruentNumberCurve (n : ℚ)).toAffine.Point = 0 := by
  have : (congruentNumberCurve (n : ℚ)).IsElliptic :=
    isElliptic_congruentNumberCurve _ (isUnit_iff_ne_zero.mpr two_ne_zero)
      (isUnit_iff_ne_zero.mpr (Int.cast_ne_zero.mpr hn.ne'))
  exact Module.finrank_eq_zero_of_two_nsmul_eq_four_nsmul
    (exists_two_nsmul_eq_four_nsmul_of_isTrivialCongruentDescentOfPoints hn h4 h)

end WeierstrassCurve
