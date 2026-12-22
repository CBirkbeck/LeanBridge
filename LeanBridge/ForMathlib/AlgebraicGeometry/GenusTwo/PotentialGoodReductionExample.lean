import LeanBridge.ForMathlib.AlgebraicGeometry.GenusTwo.FieldOfDefinition
import LeanBridge.ForMathlib.AlgebraicGeometry.GenusTwo.GoodReduction
import LeanBridge.ForMathlib.AlgebraicGeometry.GenusTwo.IgusaExamples
import Mathlib.FieldTheory.KummerPolynomial

/-!
# Potential good reduction of `y² + y = 2x⁵` at `2`

The Igusa invariants `(0, 0, 0, 0, 200000)` of the genus two equation `y² + y = 2x⁵` over `ℤ`
normalise to `(0, 0, 0, 0, 2)`, so that the prime `2` divides its normalised `J₁₀`. Over the number
field `ℚ(2^(1/5))`, the change of variables `x ↦ 2^(-1/5)x` turns it into `y² + y = x⁵`, whose
discriminant `5⁵` is prime to `2`, so that the curve has potential good reduction at `2` (LMFDB
`g2c.igusa_invariants`: "though it may still have potentially good reduction").

## Main results

* `HyperellipticEquation.hasPotentialGoodReductionAt_twoMulXPowFive` (LMFDB `g2c.igusa_invariants`):
  the curve `y² + y = 2x⁵` over `ℚ` has potential good reduction at `2`.

## References

* J.-I. Igusa, *Arithmetic variety of moduli for genus two*, Ann. of Math. 72 (1960), 612–649.
-/

open AlgebraicGeometry CategoryTheory IsDedekindDomain NumberField Polynomial Scheme TauCeti
  HyperellipticCurve

namespace HyperellipticEquation

/-- **The curve `y² + y = 2x⁵` has potential good reduction at `2`** (LMFDB `g2c.igusa_invariants`:
"if in our normalized representation of the Igusa invariants a prime divides `I₁₀`, then the curve
does not have good reduction at that prime, though it may still have potentially good reduction"):
the prime `2` divides the normalised `J₁₀` of `y² + y = 2x⁵`, whose normalised Igusa invariants are
`(0, 0, 0, 0, 2)` (`HyperellipticEquation.normalizeWeighted_igusa_twoMulXPowFive`), and over the
number field `L = ℚ(θ)` with `θ⁵ = 2` the change of variables `x ↦ θ⁻¹x` turns it into
`y² + y = x⁵`, whose discriminant `5⁵` is a unit at every prime of `L` above `2`. -/
lemma hasPotentialGoodReductionAt_twoMulXPowFive {𝔭 : HeightOneSpectrum (𝓞 ℚ)}
    (h𝔭 : (2 : 𝓞 ℚ) ∈ 𝔭.asIdeal) :
    HasPotentialGoodReductionAt (twoMulXPowFive.toRat.projModel ↘ Spec (.of ℚ)) 𝔭 := by
  have : Fact (Irreducible (X ^ 5 - C 2 : ℚ[X])) :=
    ⟨irreducible_X_pow_sub_C_of_prime Nat.prime_five fun b hb ↦ by
      have h : padicValRat 2 (b ^ 5) = 1 := by
        rw [hb]
        simpa using padicValRat.self one_lt_two
      rw [padicValRat.pow] at h
      omega⟩
  let L : Type := AdjoinRoot (X ^ 5 - C (2 : ℚ))
  refine ⟨L, inferInstance, inferInstance, inferInstance, fun 𝔮 h𝔮 ↦ ?_⟩
  let θ : L := AdjoinRoot.root (X ^ 5 - C 2)
  have hθ : θ ^ 5 = 2 := (root_X_pow_sub_C_pow 5 (2 : ℚ)).trans (map_ofNat _ 2)
  have h2 : (2 : 𝓞 L) ∈ 𝔮.asIdeal := by
    rwa [← h𝔮, Ideal.mem_comap, map_ofNat (algebraMap (𝓞 ℚ) (𝓞 L)) 2] at h𝔭
  let E₁ : HyperellipticEquation 2 ℚ := twoMulXPowFive.toRat
  let E₂ : HyperellipticEquation 2 (𝓞 L) := xPowFive.map (algebraMap ℤ (𝓞 L))
  have hpb : IsPullback (E₁.projModelBaseChange L)
      ((E₁.map (algebraMap ℚ L)).projModel ↘ Spec (.of L)) (E₁.projModel ↘ Spec (.of ℚ))
      (Spec.map (CommRingCat.ofHom (algebraMap ℚ L))) :=
    E₁.isPullback_projModelBaseChange L
  have hE₁ : (E₁.map (algebraMap ℚ L)).discriminant ≠ 0 := by
    rw [← Δ_toModel, toModel_map, Model.map_Δ, toModel_map, Model.map_Δ, toModel_Δ_twoMulXPowFive]
    norm_num
  have hE₂ : (E₂.map (algebraMap (𝓞 L) L)).discriminant ≠ 0 := by
    rw [← Δ_toModel, toModel_map, Model.map_Δ, toModel_map, Model.map_Δ, toModel_Δ_xPowFive]
    norm_num
  have hh : (1 : L[X]).binaryComp 3 θ⁻¹ 0 0 1 = 1 := by
    rw [binaryComp_zero_one (by simp), one_comp]
  have hf : (2 * X ^ 5 : L[X]).binaryComp 6 θ⁻¹ 0 0 1 = X ^ 5 := by
    rw [← map_ofNat C 2, binaryComp_C_mul, binaryComp_zero_one (by simp), C_0, add_zero,
      X_pow_comp, mul_pow, ← mul_assoc, ← C_pow, ← C_mul, inv_pow, hθ, mul_inv_cancel₀ two_ne_zero,
      C_1, one_mul]
  rcases (exists_iso_projModel_iff_exists_changeOfVariables le_rfl hE₁ hE₂).mpr
    ⟨θ⁻¹, 0, 0, 1, 1, 0, by simp, by simpa using root_X_pow_sub_C_ne_zero (by norm_num) _,
      one_ne_zero, by ext1 <;> simp [E₁, E₂, xPowFive, twoMulXPowFive, changeOfVariables, hh, hf]⟩
    with ⟨i, _⟩
  have : (hpb.isoPullback.symm ≪≫ i).hom.IsOver (Spec (.of L)) := by
    constructor
    rw [Iso.trans_hom, Category.assoc, comp_over, Iso.symm_hom, hpb.isoPullback_inv_snd]
    rfl
  refine hasGoodReductionAt_of_iso_projModel (hpb.isoPullback.symm ≪≫ i) fun h ↦ 𝔮.isPrime.ne_top ?_
  rw [toModel_map, Model.map_Δ, toModel_Δ_xPowFive, map_ofNat (algebraMap ℤ (𝓞 L)) 3125] at h
  rw [Ideal.eq_top_iff_one, show (1 : 𝓞 L) = 3125 - 1562 * 2 by norm_num]
  exact 𝔮.asIdeal.sub_mem h (𝔮.asIdeal.mul_mem_left 1562 h2)

end HyperellipticEquation
