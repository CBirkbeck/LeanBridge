import LeanBridge.ForMathlib.AlgebraicGeometry.GenusTwo.BadReduction
import LeanBridge.ForMathlib.AlgebraicGeometry.GenusTwo.GeometricInvariants

/-!
# The Igusa invariant `J₁₀` is the discriminant

The Igusa–Clebsch invariant `I₁₀ = c¹⁰ ∏ (ij)²` of a polynomial `p` of degree at most `6`, read as
a binary sextic, is the discriminant of that binary sextic (LMFDB `g2c.igusa_clebsch_invariants`):
`disc p` if `p` has degree `6`, `lc(p)² disc p` if it has degree `5`, and `0` otherwise. In
particular it lies in the base field. The complete graph on six vertices is its own `S₆`-orbit, and
the product of the squared brackets `(ij)²` over its edges is the discriminant of the product of
the linear forms of the roots.

For a genus two Weierstrass equation `y² + h(x)y = f(x)` over a field of characteristic not two,
the invariants are those of `4f + h²`, whose discriminant as a binary sextic is `2¹² Δ`, with `Δ`
the discriminant of the equation (Tau Ceti's `TauCeti.HyperellipticCurve.Model.two_pow_mul_Δ`).
So the Igusa invariant `J₁₀ = I₁₀/4096` (LMFDB `g2c.igusa_invariants`) is `Δ`, and for an integral
equation it is the integer `Δ`, Tau Ceti's discriminant `TauCeti.HyperellipticCurve.Model.Δ` of
the equation. For integral equations, `J₂, …, J₈` are integers divided by powers of `2`, and `J₂`
and `J₄` are integers (`HyperellipticEquation.igusa_toRat`,
`HyperellipticEquation.igusa_zero_toRat`, `HyperellipticEquation.igusa_one_toRat`), as are all five
invariants of the equation `y² + 2h(x)y = 4f(x)`, isomorphic to it over `ℚ`
(`HyperellipticEquation.igusa_toRat_twoMulY`). The integrality at `2` of `J₆` and `J₈` of the
equation itself, and the bad reduction at the primes dividing the normalised `J₁₀`, are not proved.

## Main results

* `Polynomial.igusaClebsch_three` (LMFDB `g2c.igusa_clebsch_invariants`): `I₁₀` is the
  discriminant of the binary sextic.
* `Polynomial.igusaClebsch_three_of_natDegree_eq` (LMFDB `g2c.igusa_clebsch_invariants`): `I₁₀` of
  a sextic is its discriminant.
* `HyperellipticEquation.igusa_four` (LMFDB `g2c.igusa_invariants`): `J₁₀` is the discriminant of
  the equation.
* `HyperellipticEquation.igusa_four_toRat` (LMFDB `g2c.igusa_invariants`): `J₁₀` of an integral
  equation is the integer `Δ`.

## References

* J.-I. Igusa, *Arithmetic variety of moduli for genus two*, Ann. of Math. 72 (1960), 612–649.
-/

open Finset Polynomial

variable {K : Type*} [Field K] {p : K[X]}

namespace Polynomial

lemma igusaClebschGraph_three : igusaClebschGraph 3 = univ.filter fun e ↦ ¬e.IsDiag :=
  rfl

lemma sexticOrbit_igusaClebschGraph_three :
    sexticOrbit (igusaClebschGraph 3) = {igusaClebschGraph 3} := by
  have h (σ : Equiv.Perm (Fin 6)) :
      (igusaClebschGraph 3).image (Sym2.map σ) = igusaClebschGraph 3 := by
    ext e
    simp only [igusaClebschGraph_three, mem_image, mem_filter, mem_univ, true_and]
    refine ⟨fun ⟨a, ha, he⟩ ↦ he ▸ (Sym2.isDiag_map σ.injective).not.mpr ha, fun he ↦
      ⟨e.map σ.symm, (Sym2.isDiag_map σ.symm.injective).not.mpr he, ?_⟩⟩
    rw [Sym2.map_map, σ.self_comp_symm, Sym2.map_id, id_eq]
  simp only [sexticOrbit, h, image_const univ_nonempty]

lemma prod_igusaClebschGraph_three (b : Sym2 (Fin 6) → K) :
    ∏ e ∈ igusaClebschGraph 3, b e = ∏ i, ∏ j ∈ Ioi i, b s(i, j) := by
  have hG : igusaClebschGraph 3 = (univ.sigma fun i ↦ Ioi i).image fun x ↦ s(x.1, x.2) := by
    decide
  have hinj : ∀ x ∈ univ.sigma fun i : Fin 6 ↦ Ioi i, ∀ y ∈ univ.sigma fun i ↦ Ioi i,
      s(x.1, x.2) = s(y.1, y.2) → x = y := by
    decide
  rw [hG, prod_image hinj, prod_sigma]

/-- **The Igusa–Clebsch invariant `I₁₀` is the discriminant** (LMFDB
`g2c.igusa_clebsch_invariants`): for a polynomial `p` of degree at most `6`, `I₁₀ = c¹⁰ ∏ (ij)²` is
the discriminant of `p` as a binary sextic, that is `disc p` if `p` has degree `6` and
`lc(p)² disc p` if it has degree `5`. In particular it lies in the base field. -/
lemma igusaClebsch_three (hp : p.natDegree ≤ 6) :
    p.igusaClebsch 3 = algebraMap K p.SplittingField (p.binaryDiscr 6) := by
  have h : (∏ i, binaryRootForm (p.sexticRoots i)).binaryDiscr 6 = p.igusaClebsch 3 := by
    simp only [binaryRootForm, sub_eq_add_neg, ← C_neg]
    rw [binaryDiscr_prod _ _ (by norm_num : 2 ≤ 6), igusaClebsch, sexticOrbitSum,
      sexticOrbit_igusaClebschGraph_three, sum_singleton, prod_igusaClebschGraph_three]
    refine prod_congr rfl fun i _ ↦ prod_congr rfl fun j _ ↦ ?_
    rw [sexticBracketSq, Sym2.lift_mk]
    ring1
  have h₁ : (-1 : p.SplittingField) ^ (6 - p.natDegree) ≠ 0 :=
    pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  have h₂ : ((-1 : p.SplittingField) ^ (6 - p.natDegree)) ^ (2 * 6 - 2) = 1 :=
    (pow_right_comm _ _ _).trans (by norm_num)
  rw [← h, prod_binaryRootForm_sexticRoots hp, binaryDiscr_C_mul (by norm_num : 2 ≤ 6) h₁, h₂,
    one_mul, binaryDiscr_map]

/-- **The Igusa–Clebsch invariant `I₁₀` of a sextic is its discriminant** (LMFDB
`g2c.igusa_clebsch_invariants`): for a polynomial `f` of degree `6`, `I₁₀ = c¹⁰ ∏ (ij)²` is the
discriminant of `f`. -/
lemma igusaClebsch_three_of_natDegree_eq (hp : p.natDegree = 6) :
    p.igusaClebsch 3 = algebraMap K p.SplittingField p.discr :=
  binaryDiscr_of_natDegree_eq hp ▸ igusaClebsch_three hp.le

lemma igusa_four (hp : p.natDegree ≤ 6) :
    p.igusa 4 = algebraMap K p.SplittingField (p.binaryDiscr 6) / 4096 := by
  rw [igusa, Matrix.cons_val_four, Matrix.tail_cons, Matrix.tail_cons, Matrix.tail_cons,
    Matrix.head_cons, igusaClebsch_three hp]

end Polynomial

namespace HyperellipticEquation

/-- **The Igusa invariant `J₁₀` is the discriminant** (LMFDB `g2c.igusa_invariants`): for a genus
two Weierstrass equation `y² + h(x)y = f(x)` over a field of characteristic not two,
`J₁₀ = I₁₀/4096` is the discriminant `Δ` of the equation, as `I₁₀` is the discriminant of `4f + h²`
as a binary sextic, which is `2¹² Δ`. -/
lemma igusa_four [Invertible (2 : K)] (E : HyperellipticEquation 2 K) :
    E.igusa 4 = algebraMap K _ E.discriminant := by
  have hp : E.simplifiedPolynomial.natDegree ≤ 6 :=
    E.toModel.natDegree_weierstrassForm_le
  have h : E.simplifiedPolynomial.binaryDiscr 6 = 2 ^ (4 * (2 + 1)) * E.discriminant := by
    rw [binaryDiscr_eq_formDiscr (by norm_num) hp, ← Δ_toModel, ← weierstrassForm_toModel,
      ← E.toModel.two_pow_mul_Δ]
  have h₀ : (4096 : E.simplifiedPolynomial.SplittingField) ≠ 0 := by
    rw [← map_ofNat (algebraMap K _) 4096, ← map_zero (algebraMap K _),
      (algebraMap K _).injective.ne_iff, (by norm_num : (4096 : K) = 2 ^ 12)]
    exact pow_ne_zero 12 (Invertible.ne_zero 2)
  rw [igusa, Polynomial.igusa_four hp, h, map_mul, map_pow, map_ofNat, div_eq_iff h₀]
  ring1

/-- **The Igusa invariant `J₁₀` of an integral equation is an integer** (LMFDB
`g2c.igusa_invariants`): for an integral genus two Weierstrass equation `y² + h(x)y = f(x)`, the
invariant `J₁₀` of the equation over `ℚ` is the integer `Δ`, Tau Ceti's discriminant
`TauCeti.HyperellipticCurve.Model.Δ` of the equation. -/
lemma igusa_four_toRat (E : HyperellipticEquation 2 ℤ) : E.toRat.igusa 4 = E.toModel.Δ := by
  rw [igusa_four, discriminant_toRat, map_intCast]

end HyperellipticEquation
