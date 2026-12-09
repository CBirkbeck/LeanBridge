import LeanBridge.ForMathlib.NumberTheory.NumberField.SerreOdlyzkoInequality
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import TauCeti.FieldTheory.Kummer.Capelli

/-!
# The least root discriminant is a minimum

Let `C_n` be the least root discriminant of a number field of degree `n`, defined as an infimum
over the subfields of `ℚ̄` (`NumberField.minRootDiscr`). This file shows that `C_n` is the minimum
of the root discriminants of the number fields of degree `n`, as the LMFDB knowl
`nf.serre_odlyzko_bound` defines it: `C_n` is at most the root discriminant of every number field
of degree `n`, and for `n ≥ 1` some subfield of `ℚ̄` of degree `n` attains it.

A number field embeds into `ℚ̄`, and its image has the same degree and root discriminant. For
`n ≥ 1`, a root of `Xⁿ - 2` generates a subfield of `ℚ̄` of degree `n`, as `Xⁿ - 2` is irreducible
over `ℚ` by Capelli's theorem (`TauCeti.X_pow_sub_C_irreducible_of_forall_prime`). By Hermite's
theorem (`NumberField.finite_of_discr_bdd`), only finitely many subfields of `ℚ̄` have a
discriminant at most that one in absolute value, and the least root discriminant among those of
degree `n` is `C_n`.

## Main results

* `NumberField.minRootDiscr_le` (LMFDB `nf.serre_odlyzko_bound`): `C_n` is at most the root
  discriminant of every number field of degree `n`.
* `NumberField.exists_rootDiscr_eq_minRootDiscr` (LMFDB `nf.serre_odlyzko_bound`): for `n ≥ 1`,
  some subfield of `ℚ̄` of degree `n` has root discriminant `C_n`.

## References

* J. Neukirch, *Algebraic Number Theory*, Springer, 1999, Chapter III, (2.16) (Hermite's theorem).
-/

open IntermediateField Module Polynomial Real TauCeti

namespace NumberField

variable {n : ℕ}

private lemma exists_finrank_eq (hn : n ≠ 0) :
    ∃ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) (_ : NumberField K), finrank ℚ K = n := by
  have hirr : Irreducible (X ^ n - C (2 : ℚ)) := X_pow_sub_C_irreducible_of_forall_prime hn
    (fun p hp _ b hb ↦ hp.one_lt.ne' <| by
      have h : (p : ℤ) * padicValRat 2 b = 1 := by
        rw [← padicValRat.pow, hb]
        simpa using padicValRat.self one_lt_two
      exact_mod_cast Int.eq_one_of_mul_eq_one_right (Int.natCast_nonneg p) h)
    fun _ b hb ↦ by nlinarith [sq_nonneg (b ^ 2)]
  rcases IsAlgClosed.exists_aeval_eq_zero (AlgebraicClosure ℚ) (X ^ n - C (2 : ℚ))
    (degree_pos_of_irreducible hirr).ne' with ⟨α, hα⟩
  have hα' : IsIntegral ℚ α := ⟨_, monic_X_pow_sub_C 2 hn, hα⟩
  have : FiniteDimensional ℚ ℚ⟮α⟯ := adjoin.finiteDimensional hα'
  refine ⟨ℚ⟮α⟯, ⟨⟩, ?_⟩
  rw [adjoin.finrank hα', ← minpoly.eq_of_irreducible_of_monic hirr hα (monic_X_pow_sub_C 2 hn),
    natDegree_X_pow_sub_C]

/-- The least root discriminant `C_n` (LMFDB `nf.serre_odlyzko_bound`) is at most the root
discriminant (LMFDB `nf.root_discriminant`) of every number field `K` of degree `n`, whether or not
`K` is a subfield of `ℚ̄`: the image of an embedding of `K` into `ℚ̄` has the same degree and root
discriminant. -/
lemma minRootDiscr_le (K : Type*) [Field K] [NumberField K] :
    minRootDiscr (finrank ℚ K) ≤ rootDiscr K := by
  let φ : K →ₐ[ℚ] AlgebraicClosure ℚ := IsAlgClosed.lift
  let e : K ≃ₐ[ℚ] φ.fieldRange := AlgEquiv.ofInjectiveField φ
  have : FiniteDimensional ℚ φ.fieldRange := e.toLinearEquiv.finiteDimensional
  have : NumberField φ.fieldRange := ⟨⟩
  have hd : finrank ℚ φ.fieldRange = finrank ℚ K := e.toLinearEquiv.finrank_eq.symm
  refine csInf_le ⟨0, ?_⟩ ⟨φ.fieldRange, this, hd, ?_⟩
  · rintro r ⟨L, hL, -, rfl⟩
    rw [rootDiscr_def]
    positivity
  · rw [rootDiscr_def, rootDiscr_def, hd, ← discr_eq_discr_of_algEquiv K e]

/-- The least root discriminant `C_n` (LMFDB `nf.serre_odlyzko_bound`) is attained for `n ≥ 1`:
some subfield of `ℚ̄` of degree `n` has root discriminant (LMFDB `nf.root_discriminant`) `C_n`, so
that `C_n` is a minimum, by Hermite's theorem that only finitely many subfields of `ℚ̄` have a
bounded discriminant. -/
lemma exists_rootDiscr_eq_minRootDiscr (hn : n ≠ 0) :
    ∃ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) (_ : NumberField K), finrank ℚ K = n ∧
      rootDiscr K = minRootDiscr n := by
  rcases exists_finrank_eq hn with ⟨K₀, hK₀, h₀⟩
  rcases Set.exists_min_image _
    (fun K : {F : IntermediateField ℚ (AlgebraicClosure ℚ) // FiniteDimensional ℚ F} ↦
      have : NumberField K.1 := { to_finiteDimensional := K.2 }; rootDiscr K.1)
    ((finite_of_discr_bdd (AlgebraicClosure ℚ) (discr K₀).natAbs).inter_of_left
      {K | finrank ℚ K.1 = n})
    ⟨⟨K₀, hK₀.to_finiteDimensional⟩, (Int.abs_eq_natAbs _).le, h₀⟩ with ⟨⟨K, hK⟩, ⟨-, hKn⟩, hmin⟩
  have : NumberField K := { to_finiteDimensional := hK }
  refine ⟨K, this, hKn, le_antisymm (le_csInf ⟨_, K, this, hKn, rfl⟩ ?_) (hKn ▸ minRootDiscr_le K)⟩
  rintro r ⟨L, hL, hLn, rfl⟩
  rcases le_total |discr L| (discr K₀).natAbs with h | h
  · exact hmin ⟨L, hL.to_finiteDimensional⟩ ⟨h, hLn⟩
  · refine (hmin ⟨K₀, hK₀.to_finiteDimensional⟩ ⟨(Int.abs_eq_natAbs _).le, h₀⟩).trans ?_
    simp only [rootDiscr_def, h₀, hLn]
    exact rpow_le_rpow (by positivity)
      (by exact_mod_cast (Int.abs_eq_natAbs (discr K₀)).trans_le h) (by positivity)

end NumberField
