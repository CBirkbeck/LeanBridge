import LeanBridge.ForMathlib.AlgebraicGeometry.GenusTwo.FieldOfDefinition
import LeanBridge.ForMathlib.AlgebraicGeometry.GenusTwo.IgusaClebschJoubert
import LeanBridge.ForMathlib.AlgebraicGeometry.GenusTwo.IgusaRationality

/-!
# Igusa's theorem

Two genus two curves over an algebraically closed field in which `6` is invertible are isomorphic if
and only if their Igusa–Clebsch invariants `I₂, I₄, I₆, I₁₀` are the same point of weighted
projective space, of weights `1, 2, 3, 5` (Igusa). The invariants of isomorphic curves are such
points (`HyperellipticEquation.exists_igusaClebsch_eq_of_algEquiv`), and this file proves the
converse. For genus two Weierstrass equations over a field `K` in which `6` is invertible, such as
`ℚ`, it holds over every algebraically closed field `L` containing `K`, such as `ℚ̄`, with the
invariants read in `L` through any `K`-embeddings of the splitting fields where they are defined. So
do the versions for the Igusa invariants `J₂, …, J₁₀`, of weights `1, …, 5`, and for the
G2-invariants, which are equal for isomorphic curves. For genus two curves over a field of
characteristic `0`, such as `ℚ`, with integral invariants, the invariants normalised as in the LMFDB
(`Polynomial.normalizeWeighted`) identify the geometric isomorphism class in the same way.

The proof goes through the roots of the sextics `4f + h²` of the equations `y² + h(x)y = f(x)`, read
as binary sextics. By Igusa's theorem for six points
(`Polynomial.exists_prod_eq_binaryComp_of_sexticOrbitSum_eq`), two such sextics whose invariants are
the same point of weighted projective space differ over `L` by a substitution
`(x, z) ↦ (ax + bz, cx + dz)` with `ad - bc ≠ 0` and a nonzero scalar, which is a square in `L`.
Then the two equations differ by a change of variables over `L`, so their function fields are
isomorphic over `L` (`HyperellipticEquation.nonempty_algEquiv_iff_exists_changeOfVariables`), and so
are their weighted projective models over `L`
(`HyperellipticEquation.exists_iso_projModel_iff_exists_changeOfVariables`), which are the base
changes to `L` of their models over `K` when `K` and `L` lie in one universe
(`HyperellipticEquation.isPullback_projModelBaseChange`).

## Main results

* `Polynomial.exists_map_eq_binaryComp_of_igusaClebsch_eq`: two polynomials of degree at most `6`
  whose Igusa–Clebsch invariants are the same point of weighted projective space, with `I₁₀ ≠ 0`,
  differ by a substitution and a scalar as binary sextics.
* `HyperellipticEquation.nonempty_algEquiv_iff_exists_igusaClebsch_eq` (LMFDB
  `g2c.igusa_clebsch_invariants`, `g2c.invariants`): Igusa's theorem for genus two equations.
* `HyperellipticEquation.exists_iso_projModel_iff_exists_igusaClebsch_eq` (LMFDB
  `g2c.igusa_clebsch_invariants`, `g2c.geom_iso_class`): the same for the weighted projective models
  of the equations over `L`.
* `HyperellipticEquation.nonempty_algEquiv_iff_exists_igusa_eq` (LMFDB `g2c.igusa_invariants`,
  `g2c.invariants`): the same for the Igusa invariants.
* `HyperellipticEquation.nonempty_algEquiv_iff_g2Invariants_eq` (LMFDB `g2c.g2_invariants`,
  `g2c.invariants`): two genus two equations define curves that are isomorphic over `L` if and only
  if they have the same G2-invariants.
* `GenusTwoCurve.nonempty_algEquiv_iff_exists_igusaClebsch_eq`,
  `GenusTwoCurve.nonempty_algEquiv_iff_exists_igusa_eq`,
  `GenusTwoCurve.nonempty_algEquiv_iff_g2Invariants_eq` (LMFDB `g2c.igusa_clebsch_invariants`,
  `g2c.igusa_invariants`, `g2c.g2_invariants`, `g2c.invariants`): the same for genus two curves over
  `K`, with invariants in `K`.
* `GenusTwoCurve.nonempty_algEquiv_iff_exists_normalizeWeighted_igusaClebsch_eq`,
  `GenusTwoCurve.nonempty_algEquiv_iff_exists_normalizeWeighted_igusa_eq` (LMFDB
  `g2c.igusa_clebsch_invariants`, `g2c.igusa_invariants`): the integral invariants normalised as in
  the LMFDB identify the geometric isomorphism class.

## References

* J.-I. Igusa, *Arithmetic variety of moduli for genus two*, Ann. of Math. 72 (1960), 612–649.
-/

open AlgebraicGeometry Polynomial

variable {K L : Type*} [Field K] [Field L] [Invertible (2 : K)] [Algebra K L]
  {E E' : HyperellipticEquation 2 K} (φ : E.simplifiedPolynomial.SplittingField →ₐ[K] L)
  (φ' : E'.simplifiedPolynomial.SplittingField →ₐ[K] L)

namespace Polynomial

private lemma ofNat_ne_zero_of_ne_zero {F : Type*} [Field F] [Algebra F L] {n : ℕ} [n.AtLeastTwo]
    (h : (OfNat.ofNat n : F) ≠ 0) : (OfNat.ofNat n : L) ≠ 0 := by
  rw [← map_ofNat (algebraMap F L) n]
  exact (not_congr (map_eq_zero _)).mpr h

private lemma map_igusaClebsch {F G : Type*} [Field F] (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0)
    (p : F[X]) [FunLike G p.SplittingField L] [RingHomClass G p.SplittingField L] (ψ : G)
    (k : Fin 4) : ψ (p.igusaClebsch k) = ![8 * ψ (p.igusa 0),
      4 * ψ (p.igusa 0) ^ 2 - 96 * ψ (p.igusa 1),
      8 * ψ (p.igusa 0) ^ 3 - 160 * ψ (p.igusa 0) * ψ (p.igusa 1) - 576 * ψ (p.igusa 2),
      4096 * ψ (p.igusa 4)] k := by
  have h2 : (2 : p.SplittingField) ≠ 0 := ofNat_ne_zero_of_ne_zero h2
  have h3 : (3 : p.SplittingField) ≠ 0 := ofNat_ne_zero_of_ne_zero h3
  have h₀ : p.igusaClebsch 0 = 8 * p.igusa 0 := by
    rw [igusa, Matrix.cons_val_zero,
      mul_div_cancel₀ _ (ne_of_eq_of_ne (by norm_num) (pow_ne_zero 3 h2))]
  have h₁ : p.igusaClebsch 1 = 4 * p.igusa 0 ^ 2 - 96 * p.igusa 1 := by
    rw [igusa, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val_zero,
      mul_div_cancel₀ _ (ne_of_eq_of_ne (by norm_num) (mul_ne_zero (pow_ne_zero 5 h2) h3))]
    ring1
  have h₂ :
      p.igusaClebsch 2 = 8 * p.igusa 0 ^ 3 - 160 * p.igusa 0 * p.igusa 1 - 576 * p.igusa 2 := by
    rw [igusa, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Matrix.cons_val_one,
      Matrix.cons_val_zero, Matrix.cons_val_zero, mul_div_cancel₀ _
        (ne_of_eq_of_ne (by norm_num) (mul_ne_zero (pow_ne_zero 6 h2) (pow_ne_zero 2 h3)))]
    ring1
  have h₃ : p.igusaClebsch 3 = 4096 * p.igusa 4 := by
    rw [igusa, Matrix.cons_val_four, Matrix.tail_cons, Matrix.tail_cons, Matrix.tail_cons,
      Matrix.head_cons, mul_div_cancel₀ _ (ne_of_eq_of_ne (by norm_num) (pow_ne_zero 12 h2))]
  fin_cases k <;> simp [h₀, h₁, h₂, h₃, map_ofNat ψ]

/-- **Igusa's theorem for sextics**: two polynomials `p` and `p'` of degree at most `6` over a field
`K` in which `6` is invertible, whose Igusa–Clebsch invariants, read in a field `L` through
`K`-embeddings of their splitting fields, satisfy `I₂ₖ' = l^(2k) I₂ₖ` for the weights
`k = 1, 2, 3, 5` and some `l ≠ 0`, with `I₁₀ ≠ 0`, differ over `L` by a substitution
`(x, z) ↦ (ax + bz, cx + dz)` with `ad - bc ≠ 0` and a nonzero scalar, as binary sextics. -/
lemma exists_map_eq_binaryComp_of_igusaClebsch_eq {p p' : K[X]} (h3 : (3 : K) ≠ 0)
    (hp : p.natDegree ≤ 6) (hp' : p'.natDegree ≤ 6) (ψ : p.SplittingField →ₐ[K] L)
    (ψ' : p'.SplittingField →ₐ[K] L) (hI : p.igusaClebsch 3 ≠ 0) {l : L} (hl : l ≠ 0)
    (h : ∀ k, ψ' (p'.igusaClebsch k) = l ^ (2 * ![1, 2, 3, 5] k) * ψ (p.igusaClebsch k)) :
    ∃ a b c d : L, a * d - b * c ≠ 0 ∧ ∃ v : L, v ≠ 0 ∧ p'.map (algebraMap K L) =
      C v * (p.map (algebraMap K L)).binaryComp 6 a b c d := by
  have h2L : (2 : L) ≠ 0 := ofNat_ne_zero_of_ne_zero (Invertible.ne_zero (2 : K))
  have h3L : (3 : L) ≠ 0 := ofNat_ne_zero_of_ne_zero h3
  have hε (n : ℕ) : C ((-1 : L) ^ n) * C ((-1) ^ n) = 1 := by
    rw [← C_mul, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, C_1]
  rcases exists_prod_eq_binaryComp_of_sexticOrbitSum_eq h2L h3L
    (r := fun i ↦ (ψ (p.sexticRoots i).1, ψ (p.sexticRoots i).2))
    (s := fun i ↦ (ψ' (p'.sexticRoots i).1, ψ' (p'.sexticRoots i).2))
    (ne_of_eq_of_ne (map_sexticOrbitSum ψ _ _).symm ((not_congr (map_eq_zero ψ)).mpr hI)) hl
    (fun k ↦ by
      rw [← map_sexticOrbitSum, ← map_sexticOrbitSum]
      exact h k) with
    ⟨a, b, c, d, hdet, u, hu, he⟩
  rw [prod_binaryRootForm_algHom_sexticRoots ψ hp, prod_binaryRootForm_algHom_sexticRoots ψ' hp',
    binaryComp_C_mul] at he
  refine ⟨a, b, c, d, hdet, (-1) ^ (6 - p'.natDegree) * u * (-1) ^ (6 - p.natDegree),
    mul_ne_zero (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hu)
      (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)), ?_⟩
  rw [map_mul, map_mul]
  linear_combination C ((-1 : L) ^ (6 - p'.natDegree)) * he -
    p'.map (algebraMap K L) * hε (6 - p'.natDegree)

open scoped Classical in
/-- The G2-invariants as functions of the Igusa invariants `J₂, …, J₁₀`, as in `g2Invariants`. -/
private noncomputable def g2OfIgusa (J : Fin 5 → L) : Fin 3 → L :=
  if J 0 ≠ 0 then ![J 0 ^ 5 / J 4, J 0 ^ 3 * J 1 / J 4, J 0 ^ 2 * J 2 / J 4]
  else if J 1 ≠ 0 then ![0, J 1 ^ 5 / J 4 ^ 2, J 1 * J 2 / J 4]
  else ![0, 0, J 2 ^ 5 / J 4 ^ 3]

open scoped Classical in
private lemma map_g2OfIgusa {M G : Type*} [Field M] [FunLike G M L] [RingHomClass G M L] (ψ : G)
    (J : Fin 5 → M) (k : Fin 3) : ψ (g2OfIgusa J k) = g2OfIgusa (fun j ↦ ψ (J j)) k := by
  unfold g2OfIgusa
  simp only [ne_eq, map_eq_zero]
  split_ifs <;> fin_cases k <;> simp

private lemma map_igusa_three {F G : Type*} [Field F] (p : F[X]) [FunLike G p.SplittingField L]
    [RingHomClass G p.SplittingField L] (ψ : G) :
    ψ (p.igusa 3) = (ψ (p.igusa 0) * ψ (p.igusa 2) - ψ (p.igusa 1) ^ 2) / 4 := by
  rw [igusa, Matrix.cons_val_three, Matrix.tail_cons, Matrix.tail_cons, Matrix.head_cons,
    Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
    Matrix.cons_val_one, Matrix.cons_val_zero, map_div₀, map_sub, map_mul, map_pow, map_ofNat]

private lemma g2OfIgusa_zero_eq_zero_iff {J : Fin 5 → L} (h4 : J 4 ≠ 0) :
    g2OfIgusa J 0 = 0 ↔ J 0 = 0 := by
  unfold g2OfIgusa
  split_ifs <;> simp_all

private lemma g2OfIgusa_one_eq_zero_iff {J : Fin 5 → L} (h0 : J 0 = 0) (h4 : J 4 ≠ 0) :
    g2OfIgusa J 1 = 0 ↔ J 1 = 0 := by
  unfold g2OfIgusa
  split_ifs <;> simp_all

private lemma g2OfIgusa_two_eq_zero_iff {J : Fin 5 → L} (h0 : J 0 = 0) (h1 : J 1 = 0)
    (h4 : J 4 ≠ 0) : g2OfIgusa J 2 = 0 ↔ J 2 = 0 := by
  unfold g2OfIgusa
  split_ifs <;> simp_all

private lemma eq_pow_mul_of_eq {x y : Fin 5 → L} (hx3 : x 3 = (x 0 * x 2 - x 1 ^ 2) / 4)
    (hy3 : y 3 = (y 0 * y 2 - y 1 ^ 2) / 4) {l : L} (h0 : y 0 = l * x 0) (h1 : y 1 = l ^ 2 * x 1)
    (h2 : y 2 = l ^ 3 * x 2) (h4 : y 4 = l ^ 5 * x 4) (k : Fin 5) :
    y k = l ^ ((k : ℕ) + 1) * x k := by
  have h3 : y 3 = l ^ 4 * x 3 := by
    rw [hy3, hx3, h0, h1, h2]
    ring1
  fin_cases k <;> simp [h0, h1, h2, h3, h4]

variable [IsAlgClosed L] in
private lemma exists_eq_of_g2OfIgusa_eq {x y : Fin 5 → L} (hx : x 4 ≠ 0) (hy : y 4 ≠ 0)
    (hx3 : x 3 = (x 0 * x 2 - x 1 ^ 2) / 4) (hy3 : y 3 = (y 0 * y 2 - y 1 ^ 2) / 4)
    (h : g2OfIgusa y = g2OfIgusa x) :
    ∃ l : L, l ≠ 0 ∧ ∀ k : Fin 5, y k = l ^ ((k : ℕ) + 1) * x k := by
  have hz0 : y 0 = 0 ↔ x 0 = 0 := by
    rw [← g2OfIgusa_zero_eq_zero_iff hy, ← g2OfIgusa_zero_eq_zero_iff hx, h]
  rcases eq_or_ne (x 0) 0 with hx0 | hx0
  · have hy0 : y 0 = 0 := hz0.mpr hx0
    have hz1 : y 1 = 0 ↔ x 1 = 0 := by
      rw [← g2OfIgusa_one_eq_zero_iff hy0 hy, ← g2OfIgusa_one_eq_zero_iff hx0 hx, h]
    rcases eq_or_ne (x 1) 0 with hx1 | hx1
    · have hy1 : y 1 = 0 := hz1.mpr hx1
      have hz2 : y 2 = 0 ↔ x 2 = 0 := by
        rw [← g2OfIgusa_two_eq_zero_iff hy0 hy1 hy, ← g2OfIgusa_two_eq_zero_iff hx0 hx1 hx, h]
      rcases eq_or_ne (x 2) 0 with hx2 | hx2
      · rcases IsAlgClosed.exists_pow_nat_eq (y 4 / x 4) (by norm_num : 0 < 5) with ⟨l, hl⟩
        refine ⟨l, fun h ↦ div_ne_zero hy hx (by rw [← hl, h, zero_pow (by norm_num)]),
          eq_pow_mul_of_eq hx3 hy3 (by rw [hx0, hy0, mul_zero]) (by rw [hx1, hy1, mul_zero])
            (by rw [hx2, hz2.mpr hx2, mul_zero]) (by rw [hl, div_mul_cancel₀ _ hx])⟩
      · have hy2 : y 2 ≠ 0 := (not_congr hz2).mpr hx2
        have e : y 2 ^ 5 * x 4 ^ 3 = x 2 ^ 5 * y 4 ^ 3 := by
          rw [← div_eq_div_iff (pow_ne_zero 3 hy) (pow_ne_zero 3 hx)]
          simpa [g2OfIgusa, hx0, hx1, hy0, hy1] using congrFun h 2
        have hd : x 4 ^ 2 * y 2 ^ 3 ≠ 0 := mul_ne_zero (pow_ne_zero 2 hx) (pow_ne_zero 3 hy2)
        refine ⟨y 4 ^ 2 * x 2 ^ 3 / (x 4 ^ 2 * y 2 ^ 3),
          div_ne_zero (mul_ne_zero (pow_ne_zero 2 hy) (pow_ne_zero 3 hx2)) hd,
          eq_pow_mul_of_eq hx3 hy3 (by rw [hx0, hy0, mul_zero]) (by rw [hx1, hy1, mul_zero]) ?_ ?_⟩
        · rw [div_pow, div_mul_eq_mul_div, eq_div_iff (pow_ne_zero 3 hd)]
          linear_combination (y 2 ^ 5 * x 4 ^ 3 + x 2 ^ 5 * y 4 ^ 3) * e
        · rw [div_pow, div_mul_eq_mul_div, eq_div_iff (pow_ne_zero 5 hd)]
          linear_combination y 4 * x 4 * ((y 2 ^ 5 * x 4 ^ 3) ^ 2 +
            y 2 ^ 5 * x 4 ^ 3 * (x 2 ^ 5 * y 4 ^ 3) + (x 2 ^ 5 * y 4 ^ 3) ^ 2) * e
    · have hy1 : y 1 ≠ 0 := (not_congr hz1).mpr hx1
      have e₁ : y 1 ^ 5 * x 4 ^ 2 = x 1 ^ 5 * y 4 ^ 2 := by
        rw [← div_eq_div_iff (pow_ne_zero 2 hy) (pow_ne_zero 2 hx)]
        simpa [g2OfIgusa, hx0, hx1, hy0, hy1] using congrFun h 1
      have e₂ : y 1 * y 2 * x 4 = x 1 * x 2 * y 4 := by
        rw [← div_eq_div_iff hy hx]
        simpa [g2OfIgusa, hx0, hx1, hy0, hy1] using congrFun h 2
      have hd : x 4 * y 1 ^ 2 ≠ 0 := mul_ne_zero hx (pow_ne_zero 2 hy1)
      refine ⟨y 4 * x 1 ^ 2 / (x 4 * y 1 ^ 2), div_ne_zero (mul_ne_zero hy (pow_ne_zero 2 hx1)) hd,
        eq_pow_mul_of_eq hx3 hy3 (by rw [hx0, hy0, mul_zero]) ?_ ?_ ?_⟩
      · rw [div_pow, div_mul_eq_mul_div, eq_div_iff (pow_ne_zero 2 hd)]
        linear_combination e₁
      · rw [div_pow, div_mul_eq_mul_div, eq_div_iff (pow_ne_zero 3 hd)]
        linear_combination y 1 ^ 5 * x 4 ^ 2 * e₂ + x 1 * x 2 * y 4 * e₁
      · rw [div_pow, div_mul_eq_mul_div, eq_div_iff (pow_ne_zero 5 hd)]
        linear_combination y 4 * x 4 * (y 1 ^ 5 * x 4 ^ 2 + x 1 ^ 5 * y 4 ^ 2) * e₁
  · have hy0 : y 0 ≠ 0 := (not_congr hz0).mpr hx0
    have e₀ : y 0 ^ 5 * x 4 = x 0 ^ 5 * y 4 := by
      rw [← div_eq_div_iff hy hx]
      simpa [g2OfIgusa, hx0, hy0] using congrFun h 0
    have e₁ : y 0 ^ 3 * y 1 * x 4 = x 0 ^ 3 * x 1 * y 4 := by
      rw [← div_eq_div_iff hy hx]
      simpa [g2OfIgusa, hx0, hy0] using congrFun h 1
    have e₂ : y 0 ^ 2 * y 2 * x 4 = x 0 ^ 2 * x 2 * y 4 := by
      rw [← div_eq_div_iff hy hx]
      simpa [g2OfIgusa, hx0, hy0] using congrFun h 2
    refine ⟨y 0 / x 0, div_ne_zero hy0 hx0,
      eq_pow_mul_of_eq hx3 hy3 (div_mul_cancel₀ _ hx0).symm ?_ ?_ ?_⟩
    · rw [div_pow, div_mul_eq_mul_div, eq_div_iff (pow_ne_zero 2 hx0)]
      refine mul_left_cancel₀
        (mul_ne_zero (mul_ne_zero (pow_ne_zero 3 hy0) (pow_ne_zero 3 hx0)) hx) ?_
      linear_combination x 0 ^ 5 * e₁ - x 0 ^ 3 * x 1 * e₀
    · rw [div_pow, div_mul_eq_mul_div, eq_div_iff (pow_ne_zero 3 hx0)]
      refine mul_left_cancel₀
        (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hy0) (pow_ne_zero 2 hx0)) hx) ?_
      linear_combination x 0 ^ 5 * e₂ - x 0 ^ 2 * x 2 * e₀
    · rw [div_pow, div_mul_eq_mul_div, eq_div_iff (pow_ne_zero 5 hx0)]
      linear_combination -e₀

private lemma exists_eq_pow_mul_iff {n : ℕ} (w : Fin n → ℕ) {x x' y y' : Fin n → L} {c c' : L}
    (hc : c ≠ 0) (hc' : c' ≠ 0) (hy : ∀ k, y k = c ^ w k * x k)
    (hy' : ∀ k, y' k = c' ^ w k * x' k) :
    (∃ l : L, l ≠ 0 ∧ ∀ k, x' k = l ^ w k * x k) ↔ ∃ l : L, l ≠ 0 ∧ ∀ k, y' k = l ^ w k * y k := by
  refine ⟨fun ⟨l, hl, h⟩ ↦ ⟨c' * l / c, div_ne_zero (mul_ne_zero hc' hl) hc, fun k ↦ ?_⟩,
    fun ⟨l, hl, h⟩ ↦ ⟨l * c / c', div_ne_zero (mul_ne_zero hl hc) hc', fun k ↦ ?_⟩⟩
  · rw [div_pow, mul_pow, div_mul_eq_mul_div, eq_div_iff (pow_ne_zero _ hc)]
    linear_combination c ^ w k * hy' k + c' ^ w k * c ^ w k * h k - c' ^ w k * l ^ w k * hy k
  · rw [div_pow, mul_pow, div_mul_eq_mul_div, eq_div_iff (pow_ne_zero _ hc')]
    linear_combination h k - hy' k + l ^ w k * hy k

end Polynomial

namespace HyperellipticEquation

private lemma igusa_four_ne_zero (hE : E.discriminant ≠ 0) : E.igusa 4 ≠ 0 := by
  rw [igusa_four]
  exact (not_congr (map_eq_zero _)).mpr hE

private lemma igusaClebsch_three_ne_zero (hE : E.discriminant ≠ 0) : E.igusaClebsch 3 ≠ 0 := by
  have h : E.igusa 4 ≠ 0 := igusa_four_ne_zero hE
  rw [igusa, Polynomial.igusa, Matrix.cons_val_four, Matrix.tail_cons, Matrix.tail_cons,
    Matrix.tail_cons, Matrix.head_cons] at h
  exact (div_ne_zero_iff.mp h).1

variable [IsAlgClosed L] in
/-- **Igusa's theorem** (LMFDB `g2c.igusa_clebsch_invariants`: the Igusa–Clebsch invariants
"identify the same geometric isomorphism class"; LMFDB `g2c.invariants`): two genus two Weierstrass
equations over a field `K` in which `6` is invertible define curves that are isomorphic over an
algebraically closed field `L` containing `K` if and only if their Igusa–Clebsch invariants, read in
`L` through any `K`-embeddings of the splitting fields where they are defined, are the same point of
weighted projective space: `I₂ₖ' = λᵏ I₂ₖ` for the weights `k = 1, 2, 3, 5` and some `λ ≠ 0`. -/
lemma nonempty_algEquiv_iff_exists_igusaClebsch_eq (h3 : (3 : K) ≠ 0) (hE : E.discriminant ≠ 0)
    (hE' : E'.discriminant ≠ 0) : Nonempty ((E.map (algebraMap K L)).FunctionField ≃ₐ[L]
      (E'.map (algebraMap K L)).FunctionField) ↔ ∃ l : L, l ≠ 0 ∧ ∀ k, φ' (E'.igusaClebsch k) =
        l ^ ![1, 2, 3, 5] k * φ (E.igusaClebsch k) := by
  refine ⟨fun ⟨τ⟩ ↦ exists_igusaClebsch_eq_of_algEquiv φ φ' hE hE' τ, ?_⟩
  rintro ⟨l, hl, h⟩
  let _ : Invertible (2 : L) := (Invertible.map (algebraMap K L) 2).copy 2 (map_ofNat _ 2).symm
  have hEL : (E.map (algebraMap K L)).discriminant ≠ 0 := by
    simpa [discriminant_map] using hE
  have hE'L : (E'.map (algebraMap K L)).discriminant ≠ 0 := by
    simpa [discriminant_map] using hE'
  rcases IsAlgClosed.exists_pow_nat_eq l two_pos with ⟨μ, hμ⟩
  have hμ₀ : μ ≠ 0 := ne_zero_pow two_ne_zero (hμ ▸ hl)
  rcases exists_map_eq_binaryComp_of_igusaClebsch_eq h3
    (E.natDegree_simplifiedPolynomial.trans_le E.natDegree_rhs_le)
    (E'.natDegree_simplifiedPolynomial.trans_le E'.natDegree_rhs_le) φ φ'
    (igusaClebsch_three_ne_zero hE) hμ₀ (fun k ↦ by
      rw [pow_mul, hμ]
      exact h k) with
    ⟨a, b, c, d, hdet, v, hv, hp⟩
  rcases IsAlgClosed.exists_pow_nat_eq v⁻¹ two_pos with ⟨e, he⟩
  have he₀ : e ≠ 0 := ne_zero_pow two_ne_zero (he ▸ inv_ne_zero hv)
  have heq : (E.map (algebraMap K L)).simplifiedPolynomial.binaryComp (2 * 2 + 2) a b c d =
      C (e ^ 2) * (E'.map (algebraMap K L)).simplifiedPolynomial := by
    rw [simplifiedPolynomial_map, simplifiedPolynomial_map, hp, he, ← mul_assoc, ← C_mul,
      inv_mul_cancel₀ hv, C_1, one_mul]
  exact (nonempty_algEquiv_iff_exists_changeOfVariables le_rfl hEL hE'L).mpr ⟨a, b, c, d, e,
    C ⅟2 * (C e * (E'.map (algebraMap K L)).h -
      (E.map (algebraMap K L)).h.binaryComp (2 + 1) a b c d),
    natDegree_changeOfVariablesShift_le, hdet, he₀, eq_changeOfVariables_of_binaryComp_eq _ he₀
      (by rw [← mul_assoc, ← C_mul, mul_invOf_self, C_1, one_mul]) heq⟩

variable [IsAlgClosed L] in
/-- **Igusa's theorem for the weighted projective models** (LMFDB `g2c.igusa_clebsch_invariants`,
`g2c.geom_iso_class`): two genus two Weierstrass equations with nonzero discriminant over a field
`K` in which `6` is invertible have weighted projective models over an algebraically closed field
`L` containing `K` that are isomorphic over `L` if and only if their Igusa–Clebsch invariants, read
in `L`, are the same point of weighted projective space. The model
`(E.map (algebraMap K L)).projModel` over `L` is the base change of the model `E.projModel` over `K`
along `Spec L ⟶ Spec K` when `K` and `L` lie in one universe
(`HyperellipticEquation.isPullback_projModelBaseChange`), so for an algebraic closure `L` of `K`
this compares the geometric isomorphism classes of the two curves. -/
lemma exists_iso_projModel_iff_exists_igusaClebsch_eq (h3 : (3 : K) ≠ 0) (hE : E.discriminant ≠ 0)
    (hE' : E'.discriminant ≠ 0) : (∃ i : (E.map (algebraMap K L)).projModel ≅
      (E'.map (algebraMap K L)).projModel, i.hom.IsOver (Spec (.of L))) ↔ ∃ l : L, l ≠ 0 ∧ ∀ k,
        φ' (E'.igusaClebsch k) = l ^ ![1, 2, 3, 5] k * φ (E.igusaClebsch k) := by
  let _ : Invertible (2 : L) := (Invertible.map (algebraMap K L) 2).copy 2 (map_ofNat _ 2).symm
  have hEL : (E.map (algebraMap K L)).discriminant ≠ 0 := by
    simpa [discriminant_map] using hE
  have hE'L : (E'.map (algebraMap K L)).discriminant ≠ 0 := by
    simpa [discriminant_map] using hE'
  rw [exists_iso_projModel_iff_exists_changeOfVariables le_rfl hEL hE'L,
    ← nonempty_algEquiv_iff_exists_changeOfVariables le_rfl hEL hE'L]
  exact nonempty_algEquiv_iff_exists_igusaClebsch_eq φ φ' h3 hE hE'

variable [IsAlgClosed L] in
/-- **Igusa's theorem for the Igusa invariants** (LMFDB `g2c.igusa_invariants`: the Igusa invariants
"identify the same geometric isomorphism class"; LMFDB `g2c.invariants`): two genus two Weierstrass
equations over a field `K` in which `6` is invertible define curves that are isomorphic over an
algebraically closed field `L` containing `K` if and only if their Igusa invariants, read in `L`,
are the same point of weighted projective space: `J₂ₖ' = λᵏ J₂ₖ` for the weights `k = 1, …, 5` and
some `λ ≠ 0`. -/
lemma nonempty_algEquiv_iff_exists_igusa_eq (h3 : (3 : K) ≠ 0) (hE : E.discriminant ≠ 0)
    (hE' : E'.discriminant ≠ 0) : Nonempty ((E.map (algebraMap K L)).FunctionField ≃ₐ[L]
      (E'.map (algebraMap K L)).FunctionField) ↔ ∃ l : L, l ≠ 0 ∧ ∀ k : Fin 5, φ' (E'.igusa k) =
        l ^ ((k : ℕ) + 1) * φ (E.igusa k) := by
  refine ⟨fun ⟨τ⟩ ↦ exists_igusa_eq_of_algEquiv φ φ' hE hE' τ, ?_⟩
  rintro ⟨l, hl, h⟩
  have h₀ : φ' (E'.simplifiedPolynomial.igusa 0) = l ^ 1 * φ (E.simplifiedPolynomial.igusa 0) :=
    h 0
  have h₁ : φ' (E'.simplifiedPolynomial.igusa 1) = l ^ 2 * φ (E.simplifiedPolynomial.igusa 1) :=
    h 1
  have h₂ : φ' (E'.simplifiedPolynomial.igusa 2) = l ^ 3 * φ (E.simplifiedPolynomial.igusa 2) :=
    h 2
  have h₄ : φ' (E'.simplifiedPolynomial.igusa 4) = l ^ 5 * φ (E.simplifiedPolynomial.igusa 4) :=
    h 4
  refine (nonempty_algEquiv_iff_exists_igusaClebsch_eq φ φ' h3 hE hE').mpr ⟨l, hl, fun k ↦ ?_⟩
  rw [igusaClebsch, igusaClebsch, map_igusaClebsch (Invertible.ne_zero (2 : K)) h3,
    map_igusaClebsch (Invertible.ne_zero (2 : K)) h3]
  fin_cases k <;> simp [h₀, h₁, h₂, h₄] <;> ring1

private lemma map_igusa_four_ne_zero (hE : E.discriminant ≠ 0) : φ (E.igusa 4) ≠ 0 :=
  (map_ne_zero φ).mpr (igusa_four_ne_zero hE)

variable [IsAlgClosed L] in
/-- **The G2-invariants determine the geometric isomorphism class** (LMFDB `g2c.g2_invariants`:
"absolute invariants associated to the geometric isomorphism class"; LMFDB `g2c.invariants`): two
genus two Weierstrass equations over a field `K` in which `6` is invertible define curves that are
isomorphic over an algebraically closed field `L` containing `K` if and only if their G2-invariants,
read in `L`, are equal. -/
lemma nonempty_algEquiv_iff_g2Invariants_eq (h3 : (3 : K) ≠ 0) (hE : E.discriminant ≠ 0)
    (hE' : E'.discriminant ≠ 0) : Nonempty ((E.map (algebraMap K L)).FunctionField ≃ₐ[L]
      (E'.map (algebraMap K L)).FunctionField) ↔ ∀ k, φ' (E'.g2Invariants k) =
        φ (E.g2Invariants k) := by
  refine ⟨fun ⟨τ⟩ ↦ g2Invariants_eq_of_algEquiv φ φ' hE hE' τ, fun h ↦ ?_⟩
  refine (nonempty_algEquiv_iff_exists_igusa_eq φ φ' h3 hE hE').mpr <|
    exists_eq_of_g2OfIgusa_eq (x := fun j ↦ φ (E.simplifiedPolynomial.igusa j))
      (y := fun j ↦ φ' (E'.simplifiedPolynomial.igusa j)) (map_igusa_four_ne_zero φ hE)
      (map_igusa_four_ne_zero φ' hE') (map_igusa_three _ φ) (map_igusa_three _ φ')
      (funext fun k ↦ ?_)
  exact (map_g2OfIgusa φ' E'.simplifiedPolynomial.igusa k).symm.trans
    ((h k).trans (map_g2OfIgusa φ E.simplifiedPolynomial.igusa k))

end HyperellipticEquation

namespace GenusTwoCurve

variable [IsAlgClosed L] in
/-- **Igusa's theorem for genus two curves** (LMFDB `g2c.igusa_clebsch_invariants`,
`g2c.invariants`): two genus two curves over a field `K` in which `6` is invertible, with
Igusa–Clebsch invariants `I` and `I'` in `K`, as they are
(`HyperellipticEquation.igusaClebsch_mem_range_algebraMap`), are isomorphic over an algebraically
closed field `L` containing `K` if and only if `I` and `I'` are the same `L`-point of weighted
projective space. For `K = ℚ` and `L = ℚ̄`: two genus two curves over `ℚ` are geometrically
isomorphic if and only if their Igusa–Clebsch invariants are the same `ℚ̄`-point. -/
lemma nonempty_algEquiv_iff_exists_igusaClebsch_eq (h3 : (3 : K) ≠ 0) {C C' : GenusTwoCurve K}
    {I I' : Fin 4 → K} (hI : ∀ k, C.igusaClebsch k = algebraMap K _ (I k))
    (hI' : ∀ k, C'.igusaClebsch k = algebraMap K _ (I' k)) :
    Nonempty ((C.map (algebraMap K L)).FunctionField ≃ₐ[L]
      (C'.map (algebraMap K L)).FunctionField) ↔ ∃ l : L, l ≠ 0 ∧ ∀ k, algebraMap K L (I' k) =
        l ^ ![1, 2, 3, 5] k * algebraMap K L (I k) := by
  rw [HyperellipticEquation.nonempty_algEquiv_iff_exists_igusaClebsch_eq (L := L) IsAlgClosed.lift
    IsAlgClosed.lift h3 C.discriminant_ne_zero C'.discriminant_ne_zero]
  simp [hI, hI']

variable [IsAlgClosed L] in
/-- **Igusa's theorem for genus two curves and the Igusa invariants** (LMFDB `g2c.igusa_invariants`,
`g2c.invariants`): two genus two curves over a field `K` in which `6` is invertible, with Igusa
invariants `J` and `J'` in `K`, as they are (`HyperellipticEquation.igusa_mem_range_algebraMap`),
are isomorphic over an algebraically closed field `L` containing `K` if and only if `J` and `J'` are
the same `L`-point of weighted projective space, of weights `1, …, 5`. -/
lemma nonempty_algEquiv_iff_exists_igusa_eq (h3 : (3 : K) ≠ 0) {C C' : GenusTwoCurve K}
    {J J' : Fin 5 → K} (hJ : ∀ k, C.igusa k = algebraMap K _ (J k))
    (hJ' : ∀ k, C'.igusa k = algebraMap K _ (J' k)) :
    Nonempty ((C.map (algebraMap K L)).FunctionField ≃ₐ[L]
      (C'.map (algebraMap K L)).FunctionField) ↔ ∃ l : L, l ≠ 0 ∧ ∀ k : Fin 5,
        algebraMap K L (J' k) = l ^ ((k : ℕ) + 1) * algebraMap K L (J k) := by
  rw [HyperellipticEquation.nonempty_algEquiv_iff_exists_igusa_eq (L := L) IsAlgClosed.lift
    IsAlgClosed.lift h3 C.discriminant_ne_zero C'.discriminant_ne_zero]
  simp [hJ, hJ']

variable [IsAlgClosed L] in
/-- **The G2-invariants of genus two curves determine their geometric isomorphism class** (LMFDB
`g2c.g2_invariants`, `g2c.invariants`): two genus two curves over a field `K` in which `6` is
invertible, with G2-invariants `g` and `g'` in `K`, as they are
(`HyperellipticEquation.g2Invariants_mem_range_algebraMap`), are isomorphic over an algebraically
closed field `L` containing `K` if and only if `g = g'`. -/
lemma nonempty_algEquiv_iff_g2Invariants_eq (h3 : (3 : K) ≠ 0) {C C' : GenusTwoCurve K}
    {g g' : Fin 3 → K} (hg : ∀ k, C.g2Invariants k = algebraMap K _ (g k))
    (hg' : ∀ k, C'.g2Invariants k = algebraMap K _ (g' k)) :
    Nonempty ((C.map (algebraMap K L)).FunctionField ≃ₐ[L]
      (C'.map (algebraMap K L)).FunctionField) ↔ g' = g := by
  rw [HyperellipticEquation.nonempty_algEquiv_iff_g2Invariants_eq (L := L) IsAlgClosed.lift
    IsAlgClosed.lift h3 C.discriminant_ne_zero C'.discriminant_ne_zero]
  simp [hg, hg', funext_iff]

private lemma ne_zero_of_igusaClebsch_eq_intCast {C : GenusTwoCurve K} {I : Fin 4 → ℤ}
    (hI : ∀ k, C.igusaClebsch k = I k) : I ≠ 0 := fun h ↦
  HyperellipticEquation.igusaClebsch_three_ne_zero C.discriminant_ne_zero <| by
    rw [hI, h, Pi.zero_apply, Int.cast_zero]

private lemma ne_zero_of_igusa_eq_intCast {C : GenusTwoCurve K} {J : Fin 5 → ℤ}
    (hJ : ∀ k, C.igusa k = J k) : J ≠ 0 := fun h ↦
  HyperellipticEquation.igusa_four_ne_zero C.discriminant_ne_zero <| by
    rw [hJ, h, Pi.zero_apply, Int.cast_zero]

variable [IsAlgClosed L] [CharZero K] in
/-- **The LMFDB's normalised Igusa–Clebsch invariants identify the geometric isomorphism class**
(LMFDB `g2c.igusa_clebsch_invariants`: the normalised invariants "are equivalent as `ℚ̄`-points in
weighted projective space and identify the same geometric isomorphism class"): two genus two curves
over a field `K` of characteristic `0`, such as `ℚ`, with integral Igusa–Clebsch invariants `I` and
`I'`, as for integral equations (`HyperellipticEquation.exists_igusaClebsch_toRat_eq_intCast`), are
isomorphic over an algebraically closed field `L` containing `K`, such as `ℚ̄`, if and only if the
normalised invariants `normalizeWeighted ![1, 2, 3, 5] I` and `normalizeWeighted ![1, 2, 3, 5] I'`
are the same `L`-point of weighted projective space, in particular if they are equal. -/
lemma nonempty_algEquiv_iff_exists_normalizeWeighted_igusaClebsch_eq {C C' : GenusTwoCurve K}
    {I I' : Fin 4 → ℤ} (hI : ∀ k, C.igusaClebsch k = I k) (hI' : ∀ k, C'.igusaClebsch k = I' k) :
    Nonempty ((C.map (algebraMap K L)).FunctionField ≃ₐ[L]
      (C'.map (algebraMap K L)).FunctionField) ↔ ∃ l : L, l ≠ 0 ∧ ∀ k : Fin 4,
        (normalizeWeighted ![1, 2, 3, 5] I' k : L) =
          l ^ ![1, 2, 3, 5] k * normalizeWeighted ![1, 2, 3, 5] I k := by
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  rcases exists_normalizeWeighted_eq ![1, 2, 3, 5] (ne_zero_of_igusaClebsch_eq_intCast hI) with
    ⟨t, ht, hN⟩
  rcases exists_normalizeWeighted_eq ![1, 2, 3, 5] (ne_zero_of_igusaClebsch_eq_intCast hI') with
    ⟨t', ht', hN'⟩
  rw [nonempty_algEquiv_iff_exists_igusaClebsch_eq three_ne_zero
    (fun k ↦ (hI k).trans (map_intCast _ _).symm) (fun k ↦ (hI' k).trans (map_intCast _ _).symm)]
  simp only [map_intCast]
  exact exists_eq_pow_mul_iff _ (Rat.cast_ne_zero.mpr ht) (Rat.cast_ne_zero.mpr ht')
    (fun k ↦ by exact_mod_cast hN k) (fun k ↦ by exact_mod_cast hN' k)

variable [IsAlgClosed L] [CharZero K] in
/-- **The LMFDB's normalised Igusa invariants identify the geometric isomorphism class** (LMFDB
`g2c.igusa_invariants`): two genus two curves over a field `K` of characteristic `0`, such as `ℚ`,
with integral Igusa invariants `J` and `J'` are isomorphic over an algebraically closed field `L`
containing `K`, such as `ℚ̄`, if and only if their normalisations, of weights `1, …, 5`, are the
same `L`-point of weighted projective space, in particular if they are equal. -/
lemma nonempty_algEquiv_iff_exists_normalizeWeighted_igusa_eq {C C' : GenusTwoCurve K}
    {J J' : Fin 5 → ℤ} (hJ : ∀ k, C.igusa k = J k) (hJ' : ∀ k, C'.igusa k = J' k) :
    Nonempty ((C.map (algebraMap K L)).FunctionField ≃ₐ[L]
      (C'.map (algebraMap K L)).FunctionField) ↔ ∃ l : L, l ≠ 0 ∧ ∀ k,
        (normalizeWeighted (fun j : Fin 5 ↦ (j : ℕ) + 1) J' k : L) =
          l ^ ((k : ℕ) + 1) * normalizeWeighted (fun j : Fin 5 ↦ (j : ℕ) + 1) J k := by
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  rcases exists_normalizeWeighted_eq (fun j : Fin 5 ↦ (j : ℕ) + 1)
    (ne_zero_of_igusa_eq_intCast hJ) with ⟨t, ht, hN⟩
  rcases exists_normalizeWeighted_eq (fun j : Fin 5 ↦ (j : ℕ) + 1)
    (ne_zero_of_igusa_eq_intCast hJ') with ⟨t', ht', hN'⟩
  rw [nonempty_algEquiv_iff_exists_igusa_eq three_ne_zero
    (fun k ↦ (hJ k).trans (map_intCast _ _).symm) (fun k ↦ (hJ' k).trans (map_intCast _ _).symm)]
  simp only [map_intCast]
  exact exists_eq_pow_mul_iff (fun j : Fin 5 ↦ (j : ℕ) + 1) (Rat.cast_ne_zero.mpr ht)
    (Rat.cast_ne_zero.mpr ht') (fun k ↦ by exact_mod_cast hN k) (fun k ↦ by exact_mod_cast hN' k)

end GenusTwoCurve
