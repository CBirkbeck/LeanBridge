import LeanBridge.ForMathlib.AlgebraicGeometry.EllipticCurve.EndomorphismRing
import LeanBridge.ForMathlib.NumberTheory.SatoTateGroup.FourthTraceMoment
import LeanBridge.ForMathlib.NumberTheory.SatoTateGroup.NormalizerCircle

/-!
# The second trace moment of the Sato–Tate group of an elliptic curve

The second trace moment (LMFDB `st_group.second_trace_moment`) of a Sato–Tate group `G` is the
expected value `E[t²]` of the square of the trace of a Haar-random element of `G`
(`SatoTateGroup.secondTraceMoment`). By the knowl, for the Sato–Tate group of an abelian variety
`A` over a number field `K` it is the dimension over `ℚ` of the endomorphism algebra `End(A) ⊗ ℚ`
(LMFDB `ag.endomorphism_algebra`), for the endomorphisms defined over `K`. LeanBridge has no
Sato–Tate groups of abelian varieties, but it describes those of elliptic curves explicitly, as
LMFDB `ag.sato_tate_group` does (`WeierstrassCurve.satoTateGroup`: `SU(2)`, `U(1)` or `N(U(1))`,
according to complex multiplication), and for them the statement is proved here, over every field
of characteristic zero.

The three groups are computed first.
* On `USp(2g)` with `g ≥ 1`, `E[t²] = 1`: the trace is the irreducible character of highest weight
  `e₁`, and the moment matrix of `USp(2g)` is the identity.
* On `U(1)`, `E[t²] = 2`, and on its normaliser `N(U(1))` in `SU(2)`, `E[t²] = 1`. Both groups
  contain `D = diag(i, -i)`, and left translation by `D` multiplies the rows of a matrix by `i` and
  `-i`. On `U(1)` it negates `t² - 2 = g₀₀² + g₁₁²` (as `g₀₀ g₁₁ = det g = 1`), so `E[t² - 2] = 0`.
  On `N(U(1))`, which also contains `J = (0, 1; -1, 0)`, it negates `t(g)² + t(J g)² - 2`, the sum
  of the squares of the entries of `g` (as `det g = 1`), and translation by `J` preserves the Haar
  measure, so `2 E[t²] - 2 = 0`. The arguments use only these elements, so they hold for every
  compact subgroup of `U(1)` containing `D`, and for every compact subgroup of `SU(2)` containing
  `D` and `J`.

For an elliptic curve `E` over a field `K` of characteristic zero, the endomorphism algebra
`ℚ ⊗[ℤ] End(E)` is isomorphic to the fraction field `WeierstrassCurve.EndFractionField` of `End(E)`,
so it has dimension `2` when `E` has complex multiplication over `K`, where the Sato–Tate group is
`U(1)`, and `1` otherwise, where it is `N(U(1))` or `SU(2)`. So the second trace moment is the
dimension of the endomorphism algebra in all three cases. The endomorphisms must be those defined
over `K`: on `N(U(1))` the geometric endomorphism algebra has dimension `2`.

## Main definitions

* `WeierstrassCurve.satoTateD`: the matrix `D = diag(i, -i)` of `U(1)`.
* `WeierstrassCurve.endAlgebraEquiv`: the isomorphism of the endomorphism algebra `ℚ ⊗[ℤ] End(E)`
  with the fraction field of `End(E)`.

## Main results

* `SatoTateGroup.secondTraceMoment_eq_one` (LMFDB `st_group.second_trace_moment`): `E[t²] = 1` on
  `USp(2g)` for `g ≥ 1`.
* `WeierstrassCurve.integral_trace_sq_eq_two_of_le_satoTateTorus`: `E[t²] = 2` on every compact
  subgroup of `U(1)` containing `D`.
* `WeierstrassCurve.integral_trace_sq_eq_one_of_le_ambientGroup`: `E[t²] = 1` on every compact
  subgroup of `SU(2)` containing `D` and `J`.
* `WeierstrassCurve.secondTraceMoment_satoTateSU2`, `WeierstrassCurve.secondTraceMoment_satoTateU1`
  and `WeierstrassCurve.secondTraceMoment_satoTateNU1` (LMFDB `st_group.second_trace_moment`):
  `E[t²]` is `1` on `SU(2)`, `2` on `U(1)` and `1` on `N(U(1))`.
* `WeierstrassCurve.secondTraceMoment_satoTateGroup` (LMFDB `st_group.second_trace_moment`): the
  second trace moment of the Sato–Tate group of an elliptic curve is the dimension of its
  endomorphism algebra `ℚ ⊗[ℤ] End(E)`.

## References

* arXiv:1910.00518 and MR 4038255, the sources of LMFDB `st_group.second_trace_moment`.
-/

open Algebra Complex Matrix MeasureTheory Module SatoTateGroup TauCeti Isogeny

open scoped ComplexConjugate IsMulCommutative TensorProduct

variable {G : SatoTateGroup} {H : Subgroup (unitaryGroup (Fin 2) ℂ)} {_ : CompactSpace H}
  {_ : MeasurableSpace H} {_ : BorelSpace H} {K : Type*} [Field K] [CharZero K]
  (W : WeierstrassCurve K) [W.IsElliptic]

namespace SatoTateGroup

/-- **The second trace moment of `USp(2g)` is `1`** for `g ≥ 1` (LMFDB
`st_group.second_trace_moment`): the trace is the irreducible character of highest weight `e₁`
(`SatoTateGroup.symplecticMomentMatrix_single_single`), and the moment matrix of `USp(2g)` is the
identity (`SatoTateGroup.symplecticMomentMatrix_eq_one`). -/
lemma secondTraceMoment_eq_one (hw : Odd G.weight) (hd : 0 < G.degree)
    (h : G.toSubgroup = G.ambient) : G.secondTraceMoment = 1 := by
  have hd' : G.degree = G.degree / 2 + G.degree / 2 := G.degree_eq_of_odd hw
  rw [← G.symplecticMomentMatrix_single_single (by omega), symplecticMomentMatrix_eq_one hw h,
    one_apply_eq]

end SatoTateGroup

namespace WeierstrassCurve

/-- The matrix **`D = diag(i, -i)`** of the circle `U(1) ⊆ SU(2)` (`satoTateTorus`), so also of its
normaliser `N(U(1))`. Left translation by `D` multiplies the first row of a matrix by `i` and the
second by `-i`, so it negates the square of every entry. -/
def satoTateD : unitaryGroup (Fin 2) ℂ :=
  ⟨diagonal ![I, conj I],
    (mem_specialUnitaryGroup_iff.mp (diagonal_mem_specialUnitaryGroup norm_I)).1⟩

lemma isSatoTateTorusMatrix_satoTateD : IsSatoTateTorusMatrix satoTateD :=
  ⟨rfl, rfl, rfl⟩

private lemma integrable_trace_sq :
    Integrable (fun g : H ↦ (g : Matrix (Fin 2) (Fin 2) ℂ).trace ^ 2) (haarProb H) :=
  ((continuous_subtypeVal.comp continuous_subtypeVal).matrix_trace.pow 2)
    |>.integrable_of_hasCompactSupport (.of_compactSpace _)

/-- **The second trace moment is `2` on every compact subgroup of `U(1)` containing `D`**: left
translation by `D = diag(i, -i)` negates `t² - 2 = g₀₀² + g₁₁²`, as `g₀₀ g₁₁ = det g = 1`. -/
lemma integral_trace_sq_eq_two_of_le_satoTateTorus (hH : H ≤ satoTateTorus) (hD : satoTateD ∈ H) :
    ∫ g : H, (g : Matrix (Fin 2) (Fin 2) ℂ).trace ^ 2 ∂haarProb H = 2 := by
  have h : ∫ g : H, ((g : Matrix (Fin 2) (Fin 2) ℂ).trace ^ 2 - 2) ∂haarProb H = 0 := by
    refine integral_eq_zero_of_mul_left_eq_neg (g := ⟨satoTateD, hD⟩) fun g ↦ ?_
    have hg : (g : Matrix (Fin 2) (Fin 2) ℂ) 0 0 * (g : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = 1 := by
      simpa [det_fin_two, (hH g.2).1] using det_eq_one_of_isSatoTateTorusMatrix (hH g.2)
    simp only [satoTateD, conj_I, Subgroup.coe_mul, Submonoid.coe_mul, trace_fin_two, diagonal_mul,
      cons_val_zero, cons_val_one]
    linear_combination 4 * hg +
      ((g : Matrix (Fin 2) (Fin 2) ℂ) 0 0 - (g : Matrix (Fin 2) (Fin 2) ℂ) 1 1) ^ 2 * I_sq
  rw [integral_sub integrable_trace_sq (integrable_const 2), integral_const, probReal_univ,
    one_smul] at h
  linear_combination h

/-- **The second trace moment is `1` on every compact subgroup of `SU(2)` containing `D` and `J`**:
left translation by `D = diag(i, -i)` negates `t(g)² + t(J g)² - 2`, the sum of the squares of the
entries of `g` (as `det g = 1`), and left translation by `J = (0, 1; -1, 0)` preserves the Haar
measure. -/
lemma integral_trace_sq_eq_one_of_le_ambientGroup (hH : H ≤ ambientGroup 1 2) (hD : satoTateD ∈ H)
    (hJ : satoTateJ ∈ H) : ∫ g : H, (g : Matrix (Fin 2) (Fin 2) ℂ).trace ^ 2 ∂haarProb H = 1 := by
  have h : ∫ g : H, ((g : Matrix (Fin 2) (Fin 2) ℂ).trace ^ 2 +
      ((⟨satoTateJ, hJ⟩ * g : H) : Matrix (Fin 2) (Fin 2) ℂ).trace ^ 2 - 2) ∂haarProb H = 0 := by
    refine integral_eq_zero_of_mul_left_eq_neg (g := ⟨satoTateD, hD⟩) fun g ↦ ?_
    have hg : (g : Matrix (Fin 2) (Fin 2) ℂ).det = 1 := (mem_satoTateSU2_iff _).mp (hH g.2)
    rw [det_fin_two] at hg
    simp only [satoTateD, satoTateJ, conj_I, Subgroup.coe_mul, Submonoid.coe_mul, trace_fin_two,
      Matrix.mul_apply, Fin.sum_univ_two, diagonal_apply_eq, diagonal_apply_ne, of_apply,
      cons_val_zero, cons_val_one, ne_eq, zero_ne_one, one_ne_zero, not_false_eq_true]
    linear_combination 4 * hg +
      (((g : Matrix (Fin 2) (Fin 2) ℂ) 0 0 - (g : Matrix (Fin 2) (Fin 2) ℂ) 1 1) ^ 2 +
        ((g : Matrix (Fin 2) (Fin 2) ℂ) 1 0 + (g : Matrix (Fin 2) (Fin 2) ℂ) 0 1) ^ 2) * I_sq
  have hT : Integrable (fun g : H ↦ (g : Matrix (Fin 2) (Fin 2) ℂ).trace ^ 2 +
      ((⟨satoTateJ, hJ⟩ * g : H) : Matrix (Fin 2) (Fin 2) ℂ).trace ^ 2) (haarProb H) :=
    integrable_trace_sq.add (integrable_trace_sq.comp_mul_left _)
  rw [integral_sub hT (integrable_const 2), integral_add integrable_trace_sq
    (integrable_trace_sq.comp_mul_left _), integral_mul_left_eq_self
    (fun g : H ↦ (g : Matrix (Fin 2) (Fin 2) ℂ).trace ^ 2), integral_const, probReal_univ,
    one_smul] at h
  linear_combination h / 2

/-- **The second trace moment of `SU(2)` is `1`** (LMFDB `st_group.second_trace_moment`), the
dimension of the endomorphism algebra `ℚ` of an elliptic curve without potential complex
multiplication. -/
lemma secondTraceMoment_satoTateSU2 : satoTateSU2.secondTraceMoment = 1 :=
  secondTraceMoment_eq_one odd_one two_pos rfl

/-- **The second trace moment of `U(1)` is `2`** (LMFDB `st_group.second_trace_moment`), the
dimension of the endomorphism algebra, an imaginary quadratic field, of an elliptic curve with
complex multiplication over its field of definition. -/
lemma secondTraceMoment_satoTateU1 : satoTateU1.secondTraceMoment = 2 :=
  integral_trace_sq_eq_two_of_le_satoTateTorus (H := satoTateU1.toSubgroup) le_rfl
    isSatoTateTorusMatrix_satoTateD

/-- **The second trace moment of `N(U(1))` is `1`** (LMFDB `st_group.second_trace_moment`), the
dimension of the endomorphism algebra `ℚ` of an elliptic curve with potential complex
multiplication not defined over its field of definition. -/
lemma secondTraceMoment_satoTateNU1 : satoTateNU1.secondTraceMoment = 1 :=
  integral_trace_sq_eq_one_of_le_ambientGroup (H := satoTateNU1.toSubgroup)
    satoTateNU1.le_ambientGroup (.inl isSatoTateTorusMatrix_satoTateD)
    satoTateJ_mem_satoTateTorusNormalizer

/-- The isomorphism of the **endomorphism algebra `End(E) ⊗ ℚ`** (LMFDB `ag.endomorphism_algebra`)
of an elliptic curve with the fraction field `WeierstrassCurve.EndFractionField` of `End(E)`, in
characteristic zero. The endomorphism algebra is written `ℚ ⊗[ℤ] End(E)`, with the rational numbers
on the left, as for abelian varieties (`TauCeti.AlgebraicGeometry.AbelianVariety.EndAlgebra`). As
`End(E)` is a domain, finite over `ℤ`, tensoring with `ℚ` inverts its nonzero elements
(`Algebra.IsPushout.equiv`). -/
noncomputable def endAlgebraEquiv : ℚ ⊗[ℤ] Hom W.toAffine W.toAffine ≃ₐ[ℚ] W.EndFractionField :=
  IsPushout.equiv ℤ ℚ _ _

/-- **The second trace moment of the Sato–Tate group of an elliptic curve is the dimension of its
endomorphism algebra** (LMFDB `st_group.second_trace_moment`), `End(E) ⊗ ℚ` for the endomorphisms
defined over the base field `K` of characteristic zero: `2` with complex multiplication over `K`,
where the group is `U(1)`, and `1` otherwise, where it is `N(U(1))` or `SU(2)`. -/
lemma secondTraceMoment_satoTateGroup :
    W.satoTateGroup.secondTraceMoment = finrank ℚ (ℚ ⊗[ℤ] Hom W.toAffine W.toAffine) := by
  rw [W.endAlgebraEquiv.toLinearEquiv.finrank_eq]
  by_cases h : W.HasCM
  · rw [satoTateGroup_of_hasCM h, secondTraceMoment_satoTateU1, finrank_endFractionField_eq_two h,
      Nat.cast_ofNat]
  · rw [finrank_endFractionField_eq_one h, Nat.cast_one]
    by_cases h' : W.HasGeometricCM
    · rw [satoTateGroup_of_not_hasCM_of_hasGeometricCM h h', secondTraceMoment_satoTateNU1]
    · rw [satoTateGroup_of_not_hasGeometricCM h', secondTraceMoment_satoTateSU2]

end WeierstrassCurve
