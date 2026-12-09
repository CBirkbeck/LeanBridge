import TauCeti.NumberTheory.IntegralLattice.Binary.Determinant23.Genus

/-!
# The integral Hasse principle fails for definite lattices

Hasse's local-global principle for representations, that a rational quadratic form represents a
number when it does so over every completion of `ℚ` (Tau Ceti's
`QuadraticForm.represents_iff_locallyRepresentsScalar`), has no direct integral analogue for
definite lattices (LMFDB `lattice.history`): a positive definite integral lattice `L` can fail to
represent an integer `n`, that is to have a vector `v` with `Q(v) = B(v, v) = n`, although `n` is
represented by `L ⊗ ℚ` and by `L ⊗ ℤ_p` for every prime `p`.

The standard example is the genus of the even lattice `L = !![4, 1; 1, 6]` of determinant `23`
(Tau Ceti's `TauCeti.IntegralLattice.binaryDeterminant23`), which also contains the lattice
`!![2, 1; 1, 12]`, so that its class number is `2`
(`TauCeti.IntegralLattice.classNumber_binaryDeterminant23`). The second lattice represents `2` by
its first basis vector, so `L ⊗ ℤ_p`, isometric to its localisation, represents `2` for every `p`;
and `2 = Q(2/3, -1/3)` in `L ⊗ ℚ`. But every nonzero vector of `L` has norm at least `4`, so `L`
does not represent `2`.

The asymptotic versions for definite lattices, and the integral analogue for indefinite lattices,
which the knowl also mentions, are not proved here.

## Main results

* `LeanBridge.IntegralLattice.binaryDeterminant23_norm_eq_two` (LMFDB `lattice.history`): the
  lattice `!![4, 1; 1, 6]` represents `2` over `ℚ`.
* `LeanBridge.IntegralLattice.represents_localIntegralForm_binaryDeterminant23_two` (LMFDB
  `lattice.history`): it represents `2` over `ℤ_p` for every prime `p`.
* `LeanBridge.IntegralLattice.not_represents_integralNorm_binaryDeterminant23_two` (LMFDB
  `lattice.history`): it does not represent `2`.
* `LeanBridge.IntegralLattice.not_forall_represents_integralNorm` (LMFDB `lattice.history`): the
  integral Hasse principle fails for positive definite lattices.

## References

* R. Schulze-Pillot, *Representation by integral quadratic forms — a survey*, Contemp. Math. 344
  (2004), 303–321.
* J. W. S. Cassels, *Rational Quadratic Forms*, Chapter 9.
-/

open QuadraticMap LinearMap BilinMap TauCeti IntegralLattice

namespace LeanBridge.IntegralLattice

/-- **`!![4, 1; 1, 6]` represents `2` over `ℚ`** (LMFDB `lattice.history`): `Q(2/3, -1/3) = 2`. -/
lemma binaryDeterminant23_norm_eq_two : binaryDeterminant23.norm ![2 / 3, -1 / 3] = 2 := by
  rw [norm_apply, binaryDeterminant23_form_apply]
  norm_num

/-- **`!![4, 1; 1, 6]` represents `2` over `ℤ_p` for every prime `p`** (LMFDB `lattice.history`):
its localisation is isometric to that of `!![2, 1; 1, 12]`, whose first basis vector has norm `2`,
as the two lattices lie in one genus. -/
lemma represents_localIntegralForm_binaryDeterminant23_two (p : ℕ) [Fact p.Prime] :
    (binaryDeterminant23.localIntegralForm p).toQuadraticMap.Represents 2 := by
  rcases sameGenus_binaryDeterminant23_binaryDeterminant23Principal.localIntegralForm_equivalent p
    with ⟨e⟩
  refine ⟨e.symm (1 ⊗ₜ binaryDeterminant23PrincipalBasis 0), ?_⟩
  rw [toQuadraticMap_apply, e.symm.map_app, localIntegralForm_tmul, ← integralNorm_apply,
    binaryDeterminant23Principal_integralNorm_basis_zero]
  norm_num

/-- **`!![4, 1; 1, 6]` does not represent `2`** (LMFDB `lattice.history`): its nonzero vectors
have norm at least `4`. -/
lemma not_represents_integralNorm_binaryDeterminant23_two :
    ¬binaryDeterminant23.integralNorm.Represents 2 := by
  rintro ⟨v, hv⟩
  rcases eq_or_ne v 0 with rfl | h
  · rw [map_zero] at hv
    omega
  · linarith [binaryDeterminant23_four_le_integralNorm h]

/-- **The integral Hasse principle fails for definite lattices** (LMFDB `lattice.history`: "in the
definite case a direct integral analogue of Hasse's local-global result does not exist for
lattices"): a positive definite integral lattice need not represent an integer `n` which it
represents over `ℚ` and over `ℤ_p` for every prime `p`, already in rank two, as for `n = 2` and
`!![4, 1; 1, 6]`. -/
lemma not_forall_represents_integralNorm : ¬∀ (L : IntegralLattice (Fin 2 → ℚ)) (n : ℤ),
    L.IsPosDef → L.norm.Represents (n : ℚ) →
      (∀ (p : ℕ) [Fact p.Prime], (L.localIntegralForm p).toQuadraticMap.Represents (n : ℤ_[p])) →
        L.integralNorm.Represents n :=
  fun h ↦ not_represents_integralNorm_binaryDeterminant23_two <|
    h _ 2 binaryDeterminant23_isPosDef ⟨_, binaryDeterminant23_norm_eq_two⟩ fun p _ ↦ by
      exact_mod_cast represents_localIntegralForm_binaryDeterminant23_two p

end LeanBridge.IntegralLattice
