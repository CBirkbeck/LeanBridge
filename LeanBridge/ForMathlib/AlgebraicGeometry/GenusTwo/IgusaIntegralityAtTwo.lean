import LeanBridge.ForMathlib.AlgebraicGeometry.GenusTwo.IgusaIntegrality
import LeanBridge.ForMathlib.AlgebraicGeometry.GenusTwo.IgusaRationality

/-!
# The integrality of the G2-invariants in every residue characteristic

The G2-invariants (LMFDB `g2c.g2_invariants`) of a genus two Weierstrass equation
`y² + h(x)y = f(x)` are built from its Igusa invariants `J₂, J₄, J₆` and `J₁₀`. Of these, `J₂` and
`J₄` are polynomials with integer coefficients in the coefficients of `f` and `h`
(`HyperellipticEquation.igusa_zero`, `HyperellipticEquation.igusa_one`), and `J₁₀` is the
discriminant. This file shows that so is `J₆`: the numerator `P₆` of the sextic `4f + h²` is `2¹⁰`
times a polynomial with integer coefficients in the coefficients of `f` and `h`. The proof checks
that `P₆` vanishes over every ring of characteristic `2¹⁰` (by `grind`), applies this to the
universal equation over `ℤ[f₀, …, f₆, h₀, …, h₃]`, and specialises.

So the G2-invariants of an equation with invertible discriminant are integral over its base ring,
with no condition on `2` or `3` in that ring, in particular in residue characteristic `2`.

## Main results

* `HyperellipticEquation.exists_binaryIgusaNum_two_eq_two_pow_ten_mul`: over every commutative ring,
  the numerator `P₆` of `4f + h²` is divisible by `2¹⁰`.
* `HyperellipticEquation.isIntegral_g2Invariants_map_of_injective` (LMFDB `g2c.g2_invariants`): the
  G2-invariants of an equation over a subring `R` of a field `K` in which `6 ≠ 0`, with invertible
  discriminant, are integral over `R`.
* `HyperellipticEquation.exists_g2Invariants_eq_algebraMap` (LMFDB `g2c.g2_invariants`): for a
  valuation ring of such a field, of any residue characteristic, they lie in the valuation ring.
-/

open Finset Polynomial

variable {R S K : Type*} [CommRing R] [CommRing S] [Field K]

namespace HyperellipticEquation

/-- The numerator `P₆` commutes with every ring homomorphism. -/
private lemma binaryIgusaNum_two_map (p : R[X]) (φ : R →+* S) :
    (p.map φ).binaryIgusaNum 2 = φ (p.binaryIgusaNum 2) := by
  simp [binaryIgusaNum, map_ofNat]

/-- The certificate: over a ring of characteristic `2¹⁰`, the numerator `P₆` of `4f + h²`
vanishes. -/
private lemma binaryIgusaNum_two_eq_zero [CharP S 1024] (E : HyperellipticEquation 2 S) :
    E.simplifiedPolynomial.binaryIgusaNum 2 = 0 := by
  have h (j : ℕ) (hj : 4 ≤ j) : E.h.coeff j = 0 :=
    coeff_eq_zero_of_natDegree_lt (E.natDegree_h_le.trans_lt hj)
  simp only [binaryIgusaNum, Matrix.cons_val, coeff_simplifiedPolynomial, sum_range_succ,
    sum_range_zero, h 4 le_rfl, h 5 (by norm_num), h 6 (by norm_num)]
  grind

private lemma natDegree_sum_le (n : ℕ) (a : ℕ → R) :
    (∑ i ∈ range (n + 1), C (a i) * X ^ i).natDegree ≤ n :=
  natDegree_sum_le_of_forall_le _ _ fun _ hi ↦
    (natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.mp (mem_range.mp hi))

/-- The universal genus two equation, over `ℤ[f₀, …, f₆, h₀, …, h₃]`. -/
private noncomputable def universal : HyperellipticEquation 2 (MvPolynomial (ℕ ⊕ ℕ) ℤ) where
  h := ∑ i ∈ range 4, C (MvPolynomial.X (.inr i)) * X ^ i
  f := ∑ i ∈ range 7, C (MvPolynomial.X (.inl i)) * X ^ i
  natDegree_h_le := natDegree_sum_le 3 _
  natDegree_f_le := natDegree_sum_le 6 _

private lemma eq_sum {p : R[X]} {n : ℕ} (hp : p.natDegree ≤ n) :
    p = ∑ i ∈ range (n + 1), C (p.coeff i) * X ^ i := by
  simp_rw [C_mul_X_pow_eq_monomial]
  exact as_sum_range' p (n + 1) (Nat.lt_succ_of_le hp)

private lemma simplifiedPolynomial_universal_map (E : HyperellipticEquation 2 R) :
    universal.simplifiedPolynomial.map
      (MvPolynomial.eval₂Hom (Int.castRingHom R) (Sum.elim E.f.coeff E.h.coeff)) =
      E.simplifiedPolynomial := by
  simp only [simplifiedPolynomial, universal, Polynomial.map_add, Polynomial.map_mul,
    Polynomial.map_pow, Polynomial.map_sum, Polynomial.map_ofNat, map_C, Polynomial.map_X,
    MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X, Sum.elim_inl, Sum.elim_inr]
  rw [← eq_sum E.natDegree_f_le, ← eq_sum E.natDegree_h_le]

/-- **The numerator of `J₆` is `2¹⁰` times a polynomial in the coefficients**: for a genus two
Weierstrass equation `y² + h(x)y = f(x)` over any commutative ring, the numerator `P₆` of the
sextic `4f + h²` (`Polynomial.binaryIgusaNum`) is divisible by `2¹⁰`. -/
lemma exists_binaryIgusaNum_two_eq_two_pow_ten_mul (E : HyperellipticEquation 2 R) :
    ∃ q, E.simplifiedPolynomial.binaryIgusaNum 2 = 2 ^ 10 * q := by
  have hu : MvPolynomial.C (1024 : ℤ) ∣ universal.simplifiedPolynomial.binaryIgusaNum 2 := by
    rw [MvPolynomial.C_dvd_iff_map_hom_eq_zero (Int.castRingHom (ZMod 1024)) _
      fun r ↦ by simpa using ZMod.intCast_zmod_eq_zero_iff_dvd r 1024, ← binaryIgusaNum_two_map,
      ← simplifiedPolynomial_map]
    exact binaryIgusaNum_two_eq_zero _
  rcases hu with ⟨q, hq⟩
  refine ⟨MvPolynomial.eval₂Hom (Int.castRingHom R) (Sum.elim E.f.coeff E.h.coeff) q, ?_⟩
  rw [← simplifiedPolynomial_universal_map, binaryIgusaNum_two_map, hq, map_mul]
  norm_num

/-- **The G2-invariants of an equation with invertible discriminant are integral** (LMFDB
`g2c.g2_invariants`: "if one of the invariants contains a prime in its denominator, then the curve
will have bad reduction at that prime over any extension of the base field"): let `E₀` be a genus
two Weierstrass equation over a subring `R` of a field `K` in which `6 ≠ 0`, with invertible
discriminant. Then its G2-invariants over `K` are integral over `R`. This extends
`HyperellipticEquation.isIntegral_g2Invariants_map_of_isUnit_two` to residue characteristic `2`. -/
lemma isIntegral_g2Invariants_map_of_injective [Algebra R K]
    (hR : Function.Injective (algebraMap R K)) (h6 : (6 : K) ≠ 0) {E₀ : HyperellipticEquation 2 R}
    (hE₀ : IsUnit E₀.toModel.Δ) (k : Fin 3) :
    IsIntegral R ((E₀.map (algebraMap R K)).g2Invariants k) := by
  have h2 : (2 : K) ≠ 0 := left_ne_zero_of_mul (by norm_num [h6] : (2 : K) * 3 ≠ 0)
  have hJ₀ : (E₀.map (algebraMap R K)).simplifiedPolynomial.igusa 0 ∈ integralClosure R _ := by
    rw [← igusa, igusa_zero _ h2, J₂_map, ← IsScalarTower.algebraMap_apply]
    exact isIntegral_algebraMap
  have hJ₁ : (E₀.map (algebraMap R K)).simplifiedPolynomial.igusa 1 ∈ integralClosure R _ := by
    rw [← igusa, igusa_one _ h6, J₄_map, ← IsScalarTower.algebraMap_apply]
    exact isIntegral_algebraMap
  have hJ₂ : (E₀.map (algebraMap R K)).simplifiedPolynomial.igusa 2 ∈ integralClosure R _ := by
    rcases E₀.exists_binaryIgusaNum_two_eq_two_pow_ten_mul with ⟨q, hq⟩
    rw [igusa_eq_algebraMap_binaryIgusaNum (p := (E₀.map (algebraMap R K)).simplifiedPolynomial)
      (E₀.map _).toModel.natDegree_weierstrassForm_le h6,
      simplifiedPolynomial_map, binaryIgusaNum_map _ hR, hq, map_mul, map_pow, map_ofNat,
      show ![2, 7, 10, 16, 12] 2 = 10 from rfl, mul_div_cancel_left₀ _ (pow_ne_zero 10 h2),
      ← IsScalarTower.algebraMap_apply]
    exact isIntegral_algebraMap
  let _ : Invertible (2 : K) := invertibleOfNonzero h2
  have hd : ((E₀.map (algebraMap R K)).simplifiedPolynomial.igusa 4)⁻¹ ∈ integralClosure R _ := by
    rcases hE₀ with ⟨u, hu⟩
    rw [← igusa, igusa_four, ← Δ_toModel, toModel_map, E₀.toModel.map_Δ,
      ← IsScalarTower.algebraMap_apply, ← hu, ← map_units_inv]
    exact isIntegral_algebraMap
  rw [← mem_integralClosure_iff, g2Invariants, Polynomial.g2Invariants]
  split_ifs <;> fin_cases k <;>
    simp (maxDischargeDepth := 3) [div_eq_mul_inv, ← inv_pow, mul_mem, pow_mem, hJ₀, hJ₁, hJ₂, hd]

/-- **The G2-invariants of an equation with unit discriminant lie in the valuation ring** (LMFDB
`g2c.g2_invariants`): let `V` be a valuation ring of a field `K` in which `6 ≠ 0`, of any residue
characteristic, `2` included, and `E₀` a genus two Weierstrass equation over `V` with invertible
discriminant. Then its G2-invariants over `K` lie in `V`. -/
lemma exists_g2Invariants_eq_algebraMap (V : ValuationSubring K) (h6 : (6 : K) ≠ 0)
    {E₀ : HyperellipticEquation 2 V} (hE₀ : IsUnit E₀.toModel.Δ) (k : Fin 3) :
    ∃ v : V, (E₀.map (algebraMap V K)).g2Invariants k = algebraMap V _ v := by
  let _ : Invertible (2 : K) :=
    invertibleOfNonzero (left_ne_zero_of_mul (by norm_num [h6] : (2 : K) * 3 ≠ 0))
  have hE : (E₀.map (algebraMap V K)).discriminant ≠ 0 := by
    rw [← Δ_toModel, toModel_map, E₀.toModel.map_Δ]
    exact (hE₀.map _).ne_zero
  rcases g2Invariants_mem_range_algebraMap hE k with ⟨x, hx⟩
  have hi : IsIntegral V ((E₀.map (algebraMap V K)).g2Invariants k) :=
    isIntegral_g2Invariants_map_of_injective Subtype.val_injective h6 hE₀ k
  rw [← hx] at hi
  rcases IsIntegrallyClosed.isIntegral_iff.mp
    ((isIntegral_algHom_iff (IsScalarTower.toAlgHom V K _) (algebraMap K _).injective).mp hi)
    with ⟨v, rfl⟩
  exact ⟨v, hx.symm.trans (IsScalarTower.algebraMap_apply V K _ v).symm⟩

end HyperellipticEquation
