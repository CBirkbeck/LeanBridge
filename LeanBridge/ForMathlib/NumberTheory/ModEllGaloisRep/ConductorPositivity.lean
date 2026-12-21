import LeanBridge.ForMathlib.NumberTheory.ModEllGaloisRep.Conductor

/-!
# Non-negativity and positivity of the conductor exponents of a mod-`ℓ` representation

Let `K/ℚ` be a finite Galois extension and `ρ` a representation of `Gal(K/ℚ)` on a
finite-dimensional vector space `V` over a field `k`, typically `𝔽_ℓ`. The exponent
`f(ρ, p) = ∑_{i ≥ 0} (g_i / g_0) (dim V - dim V^{G_i})` of its conductor at a prime number `p`
(`Representation.conductorExponent`) is a sum of non-negative terms, so it is non-negative, and the
conductor `∏_{p ≠ ℓ} p^f(ρ, p)` (`Representation.modEllConductor`) is at least `1`. If `ρ` is
faithful and `p` is ramified in `K`, the inertia group `G_0` of a prime above `p` is nontrivial and
acts faithfully on `V`, so it fixes a proper subspace: the term `i = 0`, `dim V - dim V^{G_0}`, is
positive, and so is `f(ρ, p)` (LMFDB `modlgal.conductor`). This is the argument of
`Representation.artinConductorExponent_pos` for complex representations, over any field.

Over a field `k` of characteristic `ℓ`, the exponents `f(ρ, p)`, `p ≠ ℓ`, are natural numbers, so
that the conductor is a positive integer, coprime to `ℓ` if `ℓ` is prime
(`Representation.natCast_floor_conductorExponent` and `Representation.modEllConductor_eq_natCast`).

## Main results

* `Representation.conductorExponent_nonneg`: the exponent `f(ρ, p)` is non-negative.
* `Representation.one_le_modEllConductor`: the conductor is at least `1`.
* `Representation.conductorExponentAt_pos` and `Representation.conductorExponent_pos`: the exponent
  of a faithful representation is positive at a prime ramified in `K`.
-/

open Module NumberField

namespace Representation

variable {k K V : Type*} [Field k] [Field K] [NumberField K] [AddCommGroup V] [Module k V]
  [FiniteDimensional k V] (ρ : Representation k Gal(K/ℚ) V) (H : Subgroup Gal(K/ℚ))
  (Q : Ideal (𝓞 K)) (p : Nat.Primes)

lemma finrankInvariantsField_le : ρ.finrankInvariantsField H ≤ finrank k V :=
  Submodule.finrank_le _

variable {H} in
lemma finrankInvariantsField_lt (hρ : Function.Injective ρ) (hH : H ≠ ⊥) :
    ρ.finrankInvariantsField H < finrank k V := by
  refine Submodule.finrank_lt fun htop ↦ ?_
  rcases Subgroup.ne_bot_iff_exists_ne_one.mp hH with ⟨h, hh⟩
  refine hh (Subtype.ext (hρ (LinearMap.ext fun v ↦ ?_)))
  have hv : v ∈ invariants (ρ.comp H.subtype) := htop ▸ Submodule.mem_top
  rw [Subgroup.coe_one, map_one, one_apply_eq_self]
  exact hv h

lemma conductorExponentAt_nonneg : 0 ≤ ρ.conductorExponentAt Q :=
  finsum_nonneg fun _ ↦ mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    (sub_nonneg.mpr (Nat.cast_le.mpr (ρ.finrankInvariantsField_le _)))

/-- **The exponent `f(ρ, p)` of the conductor is non-negative** (LMFDB `modlgal.conductor`): it is a
sum of the non-negative terms `(g_i / g_0) (dim V - dim V^{G_i})`. -/
lemma conductorExponent_nonneg : 0 ≤ ρ.conductorExponent p :=
  ρ.conductorExponentAt_nonneg _

/-- **The conductor of a mod-`ℓ` representation is at least `1`** (LMFDB `modlgal.conductor`): its
exponents are non-negative. -/
lemma one_le_modEllConductor (ℓ : ℕ) : 1 ≤ ρ.modEllConductor ℓ :=
  one_le_finprod fun p ↦ one_le_ite le_rfl (Real.one_le_rpow (Nat.one_le_cast.mpr p.prop.one_lt.le)
    (Rat.cast_nonneg.mpr (ρ.conductorExponent_nonneg p)))

variable [IsGalois ℚ K] [Q.IsPrime] in
/-- **The exponent of the conductor of a faithful representation is positive at a ramified prime**
`Q` of `𝓞 K`: the inertia group `G_0` of `Q` is nontrivial and acts faithfully, so the term
`dim V - dim V^{G_0}` is positive. -/
lemma conductorExponentAt_pos (hρ : Function.Injective ρ) (hQ : ¬Algebra.IsUnramifiedAt (𝓞 ℚ) Q) :
    0 < ρ.conductorExponentAt Q := by
  have : FaithfulSMul Gal(K/ℚ) (𝓞 K) := IsGaloisGroup.faithful (A := 𝓞 ℚ)
  rcases Ideal.exists_forall_ramificationGroup_eq_bot (G := Gal(K/ℚ)) ‹Q.IsPrime›.ne_top
    with ⟨N, hN⟩
  refine finsum_pos (fun _ ↦ mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    (sub_nonneg.mpr (Nat.cast_le.mpr (ρ.finrankInvariantsField_le _)))) ⟨0, ?_⟩
    ((Set.finite_Iio N).subset fun i hi ↦ ?_)
  · rw [div_self (Nat.cast_ne_zero.mpr Nat.card_pos.ne'), one_mul, sub_pos, Nat.cast_lt]
    exact ρ.finrankInvariantsField_lt hρ
      (mt (Ideal.ramificationGroup_zero_eq_bot_iff_isUnramifiedAt Q).mp hQ)
  · by_contra h
    simp [hN i (not_lt.mp h), finrankInvariantsField_bot] at hi

variable [IsGalois ℚ K] [Q.IsPrime] [Q.LiesOver (Ideal.span {(p : ℤ)})] in
/-- **The exponent of the conductor of a faithful representation is positive at a prime ramified in
`K`** (LMFDB `modlgal.conductor`): `f(ρ, p) > 0` when `ρ` is faithful and a prime `Q` of `𝓞 K` above
`p` is ramified, hence all of them, `K/ℚ` being Galois. -/
lemma conductorExponent_pos (hρ : Function.Injective ρ) (hQ : ¬Algebra.IsUnramifiedAt (𝓞 ℚ) Q) :
    0 < ρ.conductorExponent p :=
  (ρ.conductorExponentAt_pos Q hρ hQ).trans_eq (ρ.conductorExponent_eq Q p).symm

end Representation
