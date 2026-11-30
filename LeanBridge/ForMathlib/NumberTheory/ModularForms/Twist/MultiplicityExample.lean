import LeanBridge.ForMathlib.NumberTheory.ModularForms.Newform.Delta
import LeanBridge.ForMathlib.NumberTheory.ModularForms.Twist.Uniqueness

/-!
# Twists of newform orbits with multiplicity

The newform orbit `[g]` is a twist of the newform orbit `[f]` by the orbit `[ψ]` of a primitive
Dirichlet character if some `g' ∈ [g]` is the twist `f ⊗ ψ'` for some `ψ' ∈ [ψ]` (LMFDB
`cmf.twist`), and the LMFDB adds that this may occur with multiplicity: the number of the
`ψ' ∈ [ψ]` with `f ⊗ ψ' ∈ [g]` (`HeckeRing.GL2.Newform.twistMultiplicity`, LMFDB
`cmf.twist_multiplicity`) can exceed `1`. This file proves it.

If `σ ∈ Gal(ℂ/ℚ)` fixes the coefficients of `f` but not the character `ψ`, then
`σ(f ⊗ ψ) = f ⊗ σ(ψ)` (`HeckeRing.GL2.Newform.IsTwistBy.map`), so `ψ` and `σ(ψ) ≠ ψ` both twist `f`
into the orbit of `f ⊗ ψ`. The newform `Δ` of level one and weight twelve has integer
coefficients, and complex conjugation sends a character `ψ` of order `3` modulo `7` to
`ψ⁻¹ ≠ ψ`: the orbit of `Δ ⊗ ψ` is a twist of the orbit of `Δ` by `[ψ]` with multiplicity at
least `2`.

## Main results

* `HeckeRing.GL2.Newform.one_lt_twistMultiplicity_primitiveTwist`: if `σ` fixes `f` but not `ψ`,
  then the orbit of `f ⊗ ψ` is a twist of the orbit of `f` by `[ψ]` with multiplicity at least `2`.
* `HeckeRing.GL2.Newform.exists_one_lt_twistMultiplicity` (LMFDB `cmf.twist`): twists of newform
  orbits occur with multiplicity, for `Δ` and a character modulo `7`.
-/

open UpperHalfPlane TauCeti

namespace HeckeRing.GL2.Newform

variable {N M : ℕ} [NeZero N] [NeZero M] {k : ℤ} {f : Newform N k} {ψ : DirichletCharacter ℂ M}
    {σ : Gal(ℂ/ℚ)}

variable (σ) in
lemma isGaloisConjugateBy_deltaNewform : deltaNewform.IsGaloisConjugateBy σ deltaNewform :=
  isGaloisConjugateBy_iff.mpr fun n ↦ by
    rcases ModularForm.exists_discriminant_qExpansion_coeff_eq_intCast n with ⟨m, hm⟩
    have h : (qExpansion 1 deltaNewform.toCuspForm).coeff n = m := hm
    rw [h, map_intCast]

/-- **A twist with multiplicity** (LMFDB `cmf.twist`): if `σ ∈ Gal(ℂ/ℚ)` fixes the coefficients of
the newform `f` but not the primitive character `ψ`, then the orbit of `f ⊗ ψ` is a twist of the
orbit of `f` by the orbit of `ψ` with multiplicity at least `2`, through `ψ` and `σ(ψ)`, since
`σ(f ⊗ ψ) = f ⊗ σ(ψ)`. -/
lemma one_lt_twistMultiplicity_primitiveTwist (hf : f.IsGaloisConjugateBy σ f) (hψ : ψ.IsPrimitive)
    (hσψ : ψ.ringHomComp σ ≠ ψ) : 1 < f.twistMultiplicity ψ (f.primitiveTwist ψ) := by
  have hg : f.IsTwistBy ψ (f.primitiveTwist ψ) := isTwistBy_primitiveTwist hψ
  rcases exists_isGaloisConjugateBy (f.primitiveTwist ψ) σ with ⟨h, hh⟩
  exact (Set.one_lt_ncard (ψ.finite_galoisOrbit.inter_of_left _)).mpr ⟨ψ,
    ⟨ψ.mem_galoisOrbit_self, _, (f.primitiveTwist ψ).self_mem_galoisOrbit, hg⟩, ψ.ringHomComp σ,
    ⟨ψ.ringHomComp_mem_galoisOrbit (RingHom.injective _), h, hh.isGaloisConjugate, hg.map hf hh⟩,
    hσψ.symm⟩

/-- **Twists of newform orbits occur with multiplicity** (LMFDB `cmf.twist`): for a character `ψ`
modulo `7` of order `3`, the orbit of `Δ ⊗ ψ` is a twist of the orbit of the newform `Δ` of level
one and weight twelve by the orbit of `ψ` with multiplicity at least `2`, as complex conjugation
fixes the integer coefficients of `Δ` and sends `ψ` to `ψ⁻¹ ≠ ψ`. -/
lemma exists_one_lt_twistMultiplicity : ∃ ψ : DirichletCharacter ℂ 7, 1 <
    deltaNewform.twistMultiplicity ψ (deltaNewform.primitiveTwist ψ) := by
  have : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  rcases MulChar.exists_mulChar_orderOf (ZMod 7) (n := 3) (by simp)
    (Complex.isPrimitiveRoot_exp 3 (by norm_num)) with ⟨ψ, hψ⟩
  have h1 : ψ ≠ 1 := by
    rintro rfl
    rw [orderOf_one] at hψ
    omega
  refine ⟨ψ, one_lt_twistMultiplicity_primitiveTwist
    (isGaloisConjugateBy_deltaNewform (Complex.conjAe.restrictScalars ℚ))
    (DirichletCharacter.isPrimitive_of_ne_one_of_prime Nat.prime_seven h1) fun h ↦ ?_⟩
  have hinv : ψ⁻¹ = ψ := (MulChar.ext' fun a ↦ ψ.star_apply' a).symm.trans h
  have h3 : 3 ∣ 2 := hψ ▸ orderOf_dvd_of_pow_eq_one ((sq ψ).trans (inv_eq_iff_mul_eq_one.mp hinv))
  omega

end HeckeRing.GL2.Newform
