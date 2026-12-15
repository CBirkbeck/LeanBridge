import LeanBridge.ForMathlib.AlgebraicGeometry.GenusTwo.BadReduction

/-!
# A criterion for minimal equations, and the curves `y² + y = x^(2g + 1)`

Two integral Weierstrass equations of genus `g ≥ 2` of the same curve over `ℚ` are related by a
change of variables `x = (aX + b) / (cX + d)`, `y = (eY + t(X)) / (cX + d)^(g + 1)` over `ℚ`, so
their discriminants satisfy `Δ' = μ^(4g + 2) Δ` for the rational number `μ = e⁻² (ad - bc)^(g + 1)`.
If no `(4g + 2)`-th power of a prime divides `Δ`, then `μ` is an integer, since `Δ'` is, and
`|Δ| ≤ |Δ'|`. So an integral equation whose discriminant is divisible by no `(4g + 2)`-th power of a
prime is minimal (LMFDB `g2c.minimal_equation`).

The equation `y² + y = x^(2g + 1)` has discriminant `(-1)^g (2g + 1)^(2g + 1)`, so it is minimal
when `2g + 1` is squarefree. For `g = 2` it is `y² + y = x⁵`, of discriminant `5⁵`, the minimal
equation of the genus 2 curve `3125.a.3125.1` of the LMFDB. The discriminant is odd, whereas the
simplified equation `y² = 4x^(2g + 1) + 1` has bad reduction at `2`, like every simplified equation
(`HyperellipticEquation.hasBadReductionAt_two_simplified`). So the simplified equation of a minimal
equation "may have bad reduction at primes that do not divide the minimal discriminant".

## Main definitions

* `HyperellipticEquation.ySqAddYEqXPow`: the equation `y² + y = x^(2g + 1)` of genus `g`.

## Main results

* `HyperellipticEquation.exists_discriminant_eq_pow_mul`: the discriminants of two equations of the
  same curve differ by a `(4g + 2)`-th power.
* `HyperellipticEquation.isMinimal_of_not_pow_dvd` (LMFDB `g2c.minimal_equation`): an integral
  equation whose discriminant is divisible by no `(4g + 2)`-th power of a prime is minimal.
* `HyperellipticEquation.Δ_toModel_ySqAddYEqXPow`: the discriminant of `y² + y = x^(2g + 1)`.
* `HyperellipticEquation.isMinimal_ySqAddYEqXPow` (LMFDB `g2c.minimal_equation`): the equation
  `y² + y = x^(2g + 1)` is minimal when `2g + 1` is squarefree.
* `HyperellipticEquation.exists_isMinimal_hasBadReductionAt_two_simplified` (LMFDB
  `g2c.minimal_equation`): the simplified equation of a minimal equation may have bad reduction at a
  prime that does not divide the minimal discriminant.

## References

* P. Lockhart, *On the discriminant of a hyperelliptic curve*, Trans. Amer. Math. Soc. 342 (1994).
-/

open Polynomial TauCeti HyperellipticCurve

namespace HyperellipticEquation

variable {g : ℕ} {E : HyperellipticEquation g ℤ}

/-- **The discriminants of two equations of the same curve differ by a `(4g + 2)`-th power**: two
Weierstrass equations of genus `g ≥ 2` with nonzero discriminant and isomorphic function fields,
over a field of characteristic not two, are related by a change of variables
`x = (aX + b) / (cX + d)`, `y = (eY + t(X)) / (cX + d)^(g + 1)`, which multiplies the discriminant
by the `(4g + 2)`-th power of `e⁻² (ad - bc)^(g + 1)`. -/
lemma exists_discriminant_eq_pow_mul {K : Type*} [Field K] [Invertible (2 : K)]
    {F F' : HyperellipticEquation g K} (hg : 2 ≤ g) (hF : F.discriminant ≠ 0)
    (hF' : F'.discriminant ≠ 0) (τ : F.FunctionField ≃ₐ[K] F'.FunctionField) :
    ∃ μ : K, F'.discriminant = μ ^ (4 * g + 2) * F.discriminant := by
  rcases exists_changeOfVariables_of_algEquiv hg hF hF' τ with ⟨a, b, c, d, e, t, ht, -, he, rfl⟩
  refine ⟨e⁻¹ ^ 2 * (a * d - b * c) ^ (g + 1), ?_⟩
  rw [discriminant_changeOfVariables _ _ _ _ _ _ _ he, mul_pow, ← pow_mul, ← pow_mul]
  ring1

/-- **An integral equation whose discriminant is divisible by no `(4g + 2)`-th power of a prime is
minimal** (LMFDB `g2c.minimal_equation`), for `g ≥ 2`: the discriminant of another integral equation
of the same curve is `Δ' = μ^(4g + 2) Δ` with `μ ∈ ℚ`, so the `(4g + 2)`-th power of the denominator
of `μ` divides `Δ`. Hence `μ` is an integer, and `|Δ| ≤ |Δ'|`. -/
lemma isMinimal_of_not_pow_dvd (hg : 2 ≤ g)
    (hE : ∀ p : ℕ, p.Prime → ¬(p : ℤ) ^ (4 * g + 2) ∣ E.toModel.Δ) : E.IsMinimal := by
  have h₀ : E.toRat.discriminant ≠ 0 := by
    rw [discriminant_toRat]
    exact Int.cast_ne_zero.mpr fun h ↦ hE 2 Nat.prime_two (h ▸ dvd_zero _)
  refine ⟨h₀, fun E' h₀' ⟨e⟩ ↦ ?_⟩
  rcases exists_discriminant_eq_pow_mul hg h₀ h₀'
    (by convert e.symm <;> exact congrArg (fun A : Algebra ℚ (RatFunc ℚ) ↦
      A.toModule.toDistribMulAction.toDistribSMul) (Subsingleton.elim _ DivisionRing.toRatAlgebra))
    with ⟨μ, hμ⟩
  have h : μ.num ^ (4 * g + 2) * E.toModel.Δ = μ.den ^ (4 * g + 2) * E'.toModel.Δ := by
    refine Rat.intCast_injective ?_
    rw [discriminant_toRat, discriminant_toRat] at hμ
    push_cast
    rw [hμ, ← μ.den_mul_eq_num]
    ring1
  have hd : μ.den = 1 := by
    by_contra hd
    rcases Nat.exists_prime_and_dvd hd with ⟨p, hp, hpd⟩
    exact hE p hp <| (pow_dvd_pow_of_dvd (Int.natCast_dvd_natCast.mpr hpd) _).trans <|
      μ.isCoprime_num_den.symm.pow.dvd_of_dvd_mul_left ⟨_, h⟩
  rw [hd, Nat.cast_one, one_pow, one_mul] at h
  rw [discriminant_toRat, Int.cast_ne_zero] at h₀'
  rw [discriminant_toRat, discriminant_toRat]
  exact_mod_cast Int.le_of_dvd (abs_pos.mpr h₀') <| (abs_dvd_abs _ _).mpr <| Dvd.intro_left _ h

variable (g) in
/-- The Weierstrass equation `y² + y = x^(2g + 1)` of genus `g` over `ℤ`. For `g = 2` it is the
equation `y² + y = x⁵` of the genus 2 curve `3125.a.3125.1` of the LMFDB. -/
@[simps]
noncomputable def ySqAddYEqXPow : HyperellipticEquation g ℤ where
  h := 1
  f := X ^ (2 * g + 1)
  natDegree_h_le := natDegree_one.trans_le (Nat.zero_le _)
  natDegree_f_le := (natDegree_X_pow_le _).trans (Nat.le_succ _)

/-- **The discriminant of `y² + y = x^(2g + 1)`** is `(-1)^g (2g + 1)^(2g + 1)`. For `g = 2` it is
`5⁵ = 3125`. -/
lemma Δ_toModel_ySqAddYEqXPow :
    (ySqAddYEqXPow g).toModel.Δ = (-1) ^ g * (2 * g + 1) ^ (2 * g + 1) := by
  have h : (ySqAddYEqXPow g).toRat.rhs = X ^ (2 * g + 1) - C (-⅟2 ^ 2) := by
    simp [rhs]
  have hd : (ySqAddYEqXPow g).toRat.rhs.natDegree = 2 * g + 1 := by
    rw [h, natDegree_X_pow_sub_C]
  refine Rat.intCast_injective ?_
  rw [← discriminant_toRat, discriminant_of_natDegree_eq_add_one _ hd, h,
    (monic_X_pow_sub_C _ (Nat.succ_ne_zero _)).leadingCoeff, discr_X_pow_sub_C,
    Nat.add_sub_cancel, mul_left_comm (2 * g + 1) 2, Nat.mul_div_cancel_left _ two_pos,
    pow_mul (-1 : ℚ), (odd_two_mul_add_one g).neg_one_pow, neg_neg]
  have h2 : (2 : ℚ) ^ (4 * g) * (⅟2 ^ 2) ^ (2 * g) = 1 := by
    rw [← pow_mul, (by ring1 : 2 * (2 * g) = 4 * g), ← mul_pow, mul_invOf_self, one_pow]
  push_cast
  linear_combination (-1) ^ g * (2 * g + 1 : ℚ) ^ (2 * g + 1) * h2

/-- **The equation `y² + y = x^(2g + 1)` is minimal** (LMFDB `g2c.minimal_equation`) when `g ≥ 2`
and `2g + 1` is squarefree: a prime `p` whose `(4g + 2)`-th power divides `(2g + 1)^(2g + 1)` has
`p² ∣ 2g + 1`. For `g = 2` this is the equation `y² + y = x⁵`, of discriminant `5⁵`. -/
lemma isMinimal_ySqAddYEqXPow (hg : 2 ≤ g) (h : Squarefree (2 * g + 1)) :
    (ySqAddYEqXPow g).IsMinimal := by
  refine isMinimal_of_not_pow_dvd hg fun p hp hdvd ↦ hp.not_isUnit (h p ?_)
  rw [Δ_toModel_ySqAddYEqXPow, (isUnit_neg_one.pow g).dvd_mul_left,
    (by ring1 : 4 * g + 2 = 2 * (2 * g + 1)), pow_mul, Int.pow_dvd_pow_iff (Nat.succ_ne_zero _),
    sq] at hdvd
  exact_mod_cast hdvd

/-- The discriminant `(-1)^g (2g + 1)^(2g + 1)` of `y² + y = x^(2g + 1)` is odd. -/
lemma not_two_dvd_Δ_toModel_ySqAddYEqXPow : ¬2 ∣ (ySqAddYEqXPow g).toModel.Δ := by
  rw [Δ_toModel_ySqAddYEqXPow, ← even_iff_two_dvd, Int.not_even_iff_odd]
  exact odd_neg_one.pow.mul (odd_two_mul_add_one _).pow

/-- **The simplified equation of a minimal equation may have bad reduction at a prime that does not
divide the minimal discriminant** (LMFDB `g2c.minimal_equation`): the equation `y² + y = x⁵` is
minimal, its discriminant `5⁵` is odd, and its simplified equation `y² = 4x⁵ + 1` has bad reduction
at `2`. -/
lemma exists_isMinimal_hasBadReductionAt_two_simplified : ∃ E : HyperellipticEquation 2 ℤ,
    E.IsMinimal ∧ ¬2 ∣ E.toModel.Δ ∧ E.simplified.HasBadReductionAt 2 :=
  ⟨ySqAddYEqXPow 2, isMinimal_ySqAddYEqXPow le_rfl Nat.prime_five.squarefree,
    not_two_dvd_Δ_toModel_ySqAddYEqXPow, hasBadReductionAt_two_simplified _⟩

end HyperellipticEquation
