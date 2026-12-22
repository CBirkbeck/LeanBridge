import LeanBridge.ForMathlib.AlgebraicGeometry.AbelianVariety.ComplexMultiplication
import TauCeti.AlgebraicGeometry.AbelianVariety.End.TangentSpace

/-!
# No abelian variety over `ℚ` has complex multiplication over `ℚ`

A simple abelian variety `A` of dimension `g` has complex multiplication (LMFDB
`ag.complex_multiplication`, `HasComplexMultiplication`) if its endomorphism algebra `End(A) ⊗ ℚ`,
with the endomorphisms defined over the base field, is a CM field of degree `2g`. Over `ℚ` this
never happens: through the differential at the identity, such a field would act faithfully on the
tangent space, a `ℚ`-vector space of dimension `g`, so `2g` would divide `g` (Ribet's argument, as
in `TauCeti.AlgebraicGeometry.AbelianVariety.finrank_dvd_finrank_tangentSpace`). The abelian
surfaces over `ℚ` that LMFDB `g2c.end_alg` calls CM, those whose endomorphism algebra is an
imaginary quadratic field, have complex multiplication in another sense.

## Main results

* `LeanBridge.not_hasComplexMultiplication` (LMFDB `g2c.end_alg`): no abelian variety over `ℚ` has
  complex multiplication in the sense of LMFDB `ag.complex_multiplication`.

## References

* K. A. Ribet, *Abelian varieties over `ℚ` and modular forms*, Algebra and Topology 1992
  (Taejon), §2.
-/

open Module TauCeti AlgebraicGeometry AbelianVariety

namespace LeanBridge

/-- **No abelian variety over `ℚ` has complex multiplication** in the sense of LMFDB
`ag.complex_multiplication`, with its endomorphisms over `ℚ`: a CM field of degree `2g` would act
faithfully on the tangent space, a `ℚ`-vector space of dimension `g`, so `2g` would divide `g`. So
the abelian surfaces that LMFDB `g2c.end_alg` calls CM are not CM in this sense. -/
lemma not_hasComplexMultiplication {A : AbelianVariety ℚ} : ¬A.HasComplexMultiplication := by
  rintro ⟨hA, F, _, _, -, hF, ⟨e⟩⟩
  have h : (finrank ℚ A.TangentSpace : WithBot ℕ∞) = A.dim := finrank_tangentSpace_eq_dim A
  have h0 : finrank ℚ A.TangentSpace ≠ 0 :=
    fun h' ↦ hA.not_isZero <| (isZero_iff_dim_eq_zero A).mpr <| by rw [← h, h', Nat.cast_zero]
  rw [← h] at hF
  have hF2 : finrank ℚ F = 2 * finrank ℚ A.TangentSpace := mod_cast hF
  have h2 : 2 * finrank ℚ A.TangentSpace ≤ finrank ℚ A.TangentSpace :=
    Nat.le_of_dvd (Nat.pos_of_ne_zero h0) (hF2 ▸ finrank_dvd_finrank_tangentSpace A e.symm.toAlgHom)
  omega

end LeanBridge
