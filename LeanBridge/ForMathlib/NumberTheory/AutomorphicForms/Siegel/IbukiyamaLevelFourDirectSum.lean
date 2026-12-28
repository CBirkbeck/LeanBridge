import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Siegel.IbukiyamaDirectSum
import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Siegel.IbukiyamaLevelFourGenerators
import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Siegel.IbukiyamaPsiFour

/-!
# The direct sums in the structure theorems on `Γ₀(4)`

With `B = ℂ[X, X(2Ω), f₂(2Ω), K(2Ω)]`, the theorem of Aoki, Hayashida and Ibukiyama gives
`M_*(Γ₀(4)) = B ⊕ Y(2Ω) B ⊕ f₁₁(2Ω) B ⊕ f₁₁(2Ω) Y(2Ω) B` (LMFDB `mf.siegel.family.gamma0_4`), and
with the theorem of Hayashida and Ibukiyama on `Γ₀(4)` and `ψ₄` it gives
`⊕_k M_{2k}(Γ₀(4), ψ₄) = f₁₁(2Ω) f₁(2Ω) B ⊕ f₁₁(2Ω) f₃(2Ω) B` (`mf.siegel.family.gamma0_4_psi_4`):
these are the statements `SiegelUpperHalfSpace.Ibukiyama.Gamma0FourStructure` and
`SiegelUpperHalfSpace.Ibukiyama.Gamma0FourPsiFourStructure`. This file proves that both sums are
direct, the fields `iSupIndep` of their fields `isFreeOverAdjoin`.

The point is that `Y(2Ω)` is not in the fraction field of `B`. The duplication formula
`θ_{μ,ν}(Ω)² = Σ_a (-1)^{(a + μ)·ν} θ_{a,0}(2Ω) θ_{a+μ,0}(2Ω)`, at `Ω` and at `2Ω`, makes `X`,
`X(2Ω)`, `f₂(2Ω)`, `f₃(2Ω)`, `Y(2Ω)` and `K(2Ω)` polynomials in the four `θ_{a,0}(4Ω)`, and gives
`X = Σ_μ θ_{μ,0}(2Ω)⁴`, the form `G₂` of Ibukiyama and Hayashida and `g₂` of Aoki and Ibukiyama, and
a relation of weight 6 for `K(2Ω)`. With `Y(2Ω)² = f₂(2Ω) f₃(2Ω)²`, it makes `Y(2Ω)` a root of a
quadratic polynomial over `B` whose discriminant has degree 1 in `K(2Ω)`, so not a square in the
fraction field of `B`, as `X`, `X(2Ω)`, `f₂(2Ω)`, `K(2Ω)` are algebraically independent.

The first sum is then direct by parity in `z`, as on `Γ₀(2)` and `Γ₀(3)`: the forms in `B` and
`Y(2Ω)` are even in `z` and `f₁₁(2Ω)` is odd, and `c B ∩ c Y(2Ω) B = 0` for `c = 1` and
`c = f₁₁(2Ω)`. Since the holomorphic functions on `ℋ₂` have no zero divisors, `f₁₁(2Ω)` can be
cancelled unless it is `0`, so `f₁₁ ≠ 0` is not needed. In the second sum, as `f₁(2Ω)² = f₂(2Ω)` and
`f₁(2Ω) f₃(2Ω) = Y(2Ω)`, `f₁(2Ω) b₁ = f₃(2Ω) b₂` with `b₁, b₂ ∈ B` gives `Y(2Ω) b₂ = f₂(2Ω) b₁ ∈ B`,
so `b₂ = 0`.

## Main results

* `SiegelUpperHalfSpace.Ibukiyama.X_eq_sum_double`: `X = Σ_μ θ_{μ,0}(2Ω)⁴`.
* `SiegelUpperHalfSpace.Ibukiyama.K_double_eq`: `36864 K(2Ω) = f₂(2Ω)(X² + 4X X(2Ω) - 32X(2Ω)²) +
  6f₂(2Ω)²(4X(2Ω) - X) + 18Y(2Ω)(2X(2Ω) - f₂(2Ω)) - 9f₃(2Ω)²`.
* `SiegelUpperHalfSpace.Ibukiyama.Y_comp_double_mul_mem_adjoin_iff`: `Y(2Ω)` is not in the fraction
  field of `B`.
* `SiegelUpperHalfSpace.Ibukiyama.iSupIndep_gamma0Four` and
  `SiegelUpperHalfSpace.Ibukiyama.iSupIndep_gamma0FourPsiFour`: the two sums are direct.

## References

* H. Aoki and T. Ibukiyama, *Simple graded rings of Siegel modular forms, differential operators and
  Borcherds products*, Internat. J. Math. 16 (2005), 249–279.
* T. Ibukiyama and S. Hayashida, RIMS Kôkyûroku 1173 (2000), 98–112.
-/

open MvPolynomial in
private lemma eq_zero_of_sq_eq_sq_mul {P Q : MvPolynomial (Fin 4) ℂ}
    (h : Q ^ 2 = P ^ 2 * (X 2 * (X 2 * (X 0 + 2 * X 1 - 3 * X 2) ^ 2 - 36864 * X 3))) : P = 0 := by
  let φ : MvPolynomial (Fin 4) ℂ →ₐ[ℂ] Polynomial (MvPolynomial (Fin 4) ℂ) :=
    aeval ![Polynomial.C (X 0), Polynomial.C (X 1), Polynomial.C (X 2), Polynomial.X]
  have hφ : ((Polynomial.aeval (X 3)).restrictScalars ℂ).comp φ = AlgHom.id ℂ _ :=
    algHom_ext fun i ↦ by fin_cases i <;> simp [φ]
  have hδ : (φ (X 2 * (X 2 * (X 0 + 2 * X 1 - 3 * X 2) ^ 2 - 36864 * X 3))).natDegree = 1 := by
    simp only [φ, map_mul, map_sub, map_pow, map_add]
    compute_degree!
  by_contra hP
  have hP' : φ P ≠ 0 := fun h ↦ hP <| by simpa [h] using (AlgHom.congr_fun hφ P).symm
  have hΔ : φ (X 2 * (X 2 * (X 0 + 2 * X 1 - 3 * X 2) ^ 2 - 36864 * X 3)) ≠ 0 :=
    Polynomial.ne_zero_of_natDegree_gt (hδ ▸ one_pos)
  have h₂ : 2 * (φ Q).natDegree = 2 * (φ P).natDegree + 1 := by
    rw [← hδ, ← Polynomial.natDegree_pow, ← Polynomial.natDegree_pow,
      ← Polynomial.natDegree_mul (pow_ne_zero 2 hP') hΔ, ← map_pow, ← map_pow, ← map_mul, h]
  omega

open MvPolynomial in
private lemma AlgebraicIndependent.eq_zero_of_mul_mem_adjoin {A : Type*} [CommRing A]
    [Algebra ℂ A] {F : Fin 4 → A} (hF : AlgebraicIndependent ℂ F) {y b : A}
    (hy : 9 * (y - (2 * F 1 - F 2) * F 2) ^ 2 =
      F 2 * (F 2 * (F 0 + 2 * F 1 - 3 * F 2) ^ 2 - 36864 * F 3))
    (hb : b ∈ Algebra.adjoin ℂ (Set.range F)) (h : y * b ∈ Algebra.adjoin ℂ (Set.range F)) :
    b = 0 := by
  rw [Algebra.adjoin_range_eq_range_aeval, AlgHom.mem_range] at hb h
  rcases hb with ⟨P, rfl⟩
  rcases h with ⟨Q, hQ⟩
  have hP : P = 0 := eq_zero_of_sq_eq_sq_mul (Q := 3 * (Q - (2 * X 1 - X 2) * X 2 * P)) <| hF <| by
    simp only [map_pow, map_mul, map_sub, map_add, map_ofNat, aeval_X, hQ]
    linear_combination aeval F P ^ 2 * hy
  rw [hP, map_zero]

namespace SiegelUpperHalfSpace.Ibukiyama

variable (Ω : SiegelUpperHalfSpace (Fin 2)) {b c : SiegelUpperHalfSpace (Fin 2) → ℂ}

/-- **`g₂ = X`** (LMFDB `mf.siegel.family.gamma0_4_psi_4`): the generator `Σ_μ θ_{μ,0}(2Ω)⁴`, `G₂`
of Ibukiyama and Hayashida (RIMS Kôkyûroku 1173 (2000), Theorem 2.2) and `g₂` of Aoki and Ibukiyama
(Internat. J. Math. 16 (2005), Theorem 5.1), is `X`, by the duplication formula
`θ_{0,ν}(Ω)² = Σ_μ (-1)^{μ·ν} θ_{μ,0}(2Ω)²` at `Ω`
(`SiegelUpperHalfSpace.thetaConstant_sq_eq_sum_double`). -/
lemma X_eq_sum_double :
    X Ω = ∑ a : Fin 2 × Fin 2, thetaConstant ![(a.1 : ℤ), (a.2 : ℤ)] 0 Ω.double ^ 4 := by
  have h (z : ℂ) : z ^ 4 = (z ^ 2) ^ 2 := by ring1
  simp [X, h (thetaConstant _ _ Ω), thetaConstant_sq_eq_sum_double, Fintype.sum_prod_type]
  ring1

/-- **A relation of weight 6 for `K(2Ω)`** (LMFDB `mf.siegel.family.gamma0_4`,
`mf.siegel.family.gamma0_4_psi_4`): `36864 K(2Ω) = f₂(2Ω)(X² + 4X X(2Ω) - 32X(2Ω)²) +
6f₂(2Ω)²(4X(2Ω) - X) + 18Y(2Ω)(2X(2Ω) - f₂(2Ω)) - 9f₃(2Ω)²`. By the duplication formula
(`SiegelUpperHalfSpace.thetaConstant_sq_eq_sum_double`) at `Ω` and at `2Ω`, both sides are
polynomials in the four `θ_{a,0}(4Ω)`. -/
lemma K_double_eq : 36864 * K Ω.double =
    f2 Ω.double * (X Ω ^ 2 + 4 * X Ω * X Ω.double - 32 * X Ω.double ^ 2) +
      6 * f2 Ω.double ^ 2 * (4 * X Ω.double - X Ω) +
        18 * Y Ω.double * (2 * X Ω.double - f2 Ω.double) - 9 * f3 Ω.double ^ 2 := by
  have h (z : ℂ) : z ^ 4 = (z ^ 2) ^ 2 := by ring1
  rw [X_eq_sum_double Ω]
  simp [K, f2, X, Y, f3, mul_pow, h (thetaConstant _ _ Ω.double), thetaConstant_sq_eq_sum_double,
    Fintype.sum_prod_type, thetaConstant_cons_two, thetaConstant_two_cons]
  ring1

private lemma quadratic_Y_comp_double :
    9 * (Y ∘ double - (2 * X ∘ double - f2 ∘ double) * f2 ∘ double) ^ 2 =
      f2 ∘ double *
        (f2 ∘ double * (X + 2 * X ∘ double - 3 * f2 ∘ double) ^ 2 - 36864 * K ∘ double) := by
  funext Ω
  have h : Y Ω.double ^ 2 = f2 Ω.double * f3 Ω.double ^ 2 := by
    simp only [Y, f2, f3, Pi.pow_apply, Pi.mul_apply]
    ring1
  simp only [Pi.mul_apply, Pi.sub_apply, Pi.pow_apply, Pi.add_apply, Function.comp_apply,
    Pi.ofNat_apply]
  linear_combination f2 Ω.double * K_double_eq Ω + 9 * h

/-- **`Y(2Ω)` is not in the fraction field of `B = ℂ[X, X(2Ω), f₂(2Ω), K(2Ω)]`** (LMFDB
`mf.siegel.family.gamma0_4`, `mf.siegel.family.gamma0_4_psi_4`): for `b ∈ B`, `Y(2Ω) b ∈ B` only if
`b = 0`. By `SiegelUpperHalfSpace.Ibukiyama.K_double_eq` and `Y(2Ω)² = f₂(2Ω) f₃(2Ω)²`, `Y(2Ω)` is a
root of `9(T - (2X(2Ω) - f₂(2Ω)) f₂(2Ω))² - f₂(2Ω)(f₂(2Ω)(X + 2X(2Ω) - 3f₂(2Ω))² - 36864 K(2Ω))`,
whose discriminant has degree 1 in `K(2Ω)`, and `X`, `X(2Ω)`, `f₂(2Ω)`, `K(2Ω)` are algebraically
independent. -/
lemma Y_comp_double_mul_mem_adjoin_iff
    (hb : b ∈ Algebra.adjoin ℂ (Set.range ![X, X ∘ double, f2 ∘ double, K ∘ double])) :
    Y ∘ double * b ∈ Algebra.adjoin ℂ (Set.range ![X, X ∘ double, f2 ∘ double, K ∘ double]) ↔
      b = 0 :=
  ⟨algebraicIndependent_X_X_comp_double_f2_comp_double_K_comp_double.eq_zero_of_mul_mem_adjoin
    quadratic_Y_comp_double hb, fun h ↦ by simp [h]⟩

private lemma isHolomorphic_of_mem_adjoin
    (hb : b ∈ Algebra.adjoin ℂ (Set.range ![X, X ∘ double, f2 ∘ double, K ∘ double])) :
    IsHolomorphic b := by
  rw [Algebra.adjoin_range_eq_range_aeval, AlgHom.mem_range] at hb
  rcases hb with ⟨_, rfl⟩
  refine IsHolomorphic.aeval _ fun i ↦ ?_
  fin_cases i
  exacts [isHolomorphic_X, isHolomorphic_X.comp_double, isHolomorphic_f2.comp_double,
    isHolomorphic_K.comp_double]

private lemma disjoint_map_mulLeft (hc : IsHolomorphic c) : Disjoint
    ((Algebra.adjoin ℂ (Set.range ![X, X ∘ double, f2 ∘ double, K ∘ double])).toSubmodule.map
      (LinearMap.mulLeft ℂ c))
    ((Algebra.adjoin ℂ (Set.range ![X, X ∘ double, f2 ∘ double, K ∘ double])).toSubmodule.map
      (LinearMap.mulLeft ℂ (c * Y ∘ double))) := by
  refine Submodule.disjoint_def.mpr ?_
  rintro _ ⟨b₁, hb₁, rfl⟩ ⟨b₂, hb₂, h⟩
  simp only [LinearMap.mulLeft_apply] at h ⊢
  have h₀ : c * (b₁ - Y ∘ double * b₂) = 0 := by linear_combination -h
  rcases hc.eq_zero_or_eq_zero_of_mul_eq_zero ((isHolomorphic_of_mem_adjoin hb₁).sub
    (isHolomorphic_Y.comp_double.mul (isHolomorphic_of_mem_adjoin hb₂))) h₀ with h₀ | h₀
  · rw [h₀, zero_mul]
  · rw [sub_eq_zero.mp h₀, (Y_comp_double_mul_mem_adjoin_iff hb₂).mp (sub_eq_zero.mp h₀ ▸ hb₁),
      mul_zero, mul_zero]

/-- **The sum `B + Y(2Ω) B + f₁₁(2Ω) B + f₁₁(2Ω) Y(2Ω) B`, `B = ℂ[X, X(2Ω), f₂(2Ω), K(2Ω)]`, in the
theorem of Aoki, Hayashida and Ibukiyama on `Γ₀(4)` is direct** (LMFDB `mf.siegel.family.gamma0_4`),
the field `iSupIndep` of the field `isFreeOverAdjoin` of
`SiegelUpperHalfSpace.Ibukiyama.Gamma0FourStructure`: the forms in `B` and `Y(2Ω)` are even in `z`,
as their weights are, `f₁₁(2Ω)` is odd, as its weight `11` is, and `c B ∩ c Y(2Ω) B = 0` for `c = 1`
and `c = f₁₁(2Ω)`, since `Y(2Ω)` is not in the fraction field of `B`. -/
lemma iSupIndep_gamma0Four : iSupIndep fun i ↦
    (Algebra.adjoin ℂ (Set.range ![X, X ∘ double, f2 ∘ double, K ∘ double])).toSubmodule.map
      (LinearMap.mulLeft ℂ (![1, Y ∘ double, f11 ∘ double, (f11 * Y) ∘ double] i)) := by
  have hB : Algebra.adjoin ℂ (Set.range ![X, X ∘ double, f2 ∘ double, K ∘ double]) ≤
      AlgHom.equalizer reflect (AlgHom.id ℂ _) :=
    Algebra.adjoin_le <| Set.range_subset_iff.mpr fun i ↦ by
      fin_cases i
      exacts [reflect_of_even X_mem_gamma0_four (by decide),
        reflect_of_even X_comp_double_mem_gamma0_four (by decide),
        reflect_of_even f2_comp_double_mem_gamma0_four (by decide),
        reflect_of_even K_comp_double_mem_gamma0_four (by decide)]
  have hY : reflect (Y ∘ double) = Y ∘ double :=
    reflect_of_even Y_comp_double_mem_gamma0_four (by decide)
  have hf : reflect (f11 ∘ double) = -(f11 ∘ double) :=
    reflect_of_odd f11_comp_double_mem_gamma0_four (by decide)
  rw [iSupIndep_iff_supIndep_univ, show (Finset.univ : Finset (Fin 4)) = {0, 1} ∪ {2, 3} by decide]
  refine ((Finset.supIndep_pair (by decide)).mpr ?_).union ((Finset.supIndep_pair (by decide)).mpr
    (disjoint_map_mulLeft isHolomorphic_f11.comp_double)) ?_
  · simpa using disjoint_map_mulLeft (isHolomorphic_of_mem_adjoin (one_mem _))
  simp only [Finset.sup_insert, Finset.sup_singleton]
  refine disjoint_eqLocus.mono (sup_le ?_ ?_) (sup_le ?_ ?_) <;> rintro _ ⟨_, hb, rfl⟩
  · simpa using hB hb
  · simp [hY, (AlgHom.mem_equalizer _ _ _).mp (hB hb)]
  · simp [hf, (AlgHom.mem_equalizer _ _ _).mp (hB hb)]
  · simp [hf, hY, Pi.mul_comp, (AlgHom.mem_equalizer _ _ _).mp (hB hb)]

lemma f1_comp_double_mul_self : f1 ∘ double * f1 ∘ double = f2 ∘ double := by
  rw [← Pi.mul_comp, ← sq, f1, f2, ← pow_mul]

lemma f1_comp_double_mul_f3_comp_double : f1 ∘ double * f3 ∘ double = Y ∘ double := by
  rw [← Pi.mul_comp, f1, f3, Y, ← mul_pow, ← mul_assoc, ← mul_assoc]

/-- **The sum `f₁₁(2Ω) f₁(2Ω) B + f₁₁(2Ω) f₃(2Ω) B`, `B = ℂ[X, X(2Ω), f₂(2Ω), K(2Ω)]`, is direct**
(LMFDB `mf.siegel.family.gamma0_4_psi_4`), the field `iSupIndep` of the field `isFreeOverAdjoin` of
`SiegelUpperHalfSpace.Ibukiyama.Gamma0FourPsiFourStructure`: cancelling `f₁₁(2Ω)` unless it is `0`,
`f₁(2Ω) b₁ = f₃(2Ω) b₂` with `b₁, b₂ ∈ B` gives `Y(2Ω) b₂ = f₂(2Ω) b₁ ∈ B`, as `f₁² = f₂` and
`f₁ f₃ = Y`, so `b₂ = 0` since `Y(2Ω)` is not in the fraction field of `B`. -/
lemma iSupIndep_gamma0FourPsiFour : iSupIndep fun i ↦
    (Algebra.adjoin ℂ (Set.range ![X, X ∘ double, f2 ∘ double, K ∘ double])).toSubmodule.map
      (LinearMap.mulLeft ℂ (![(f11 * f1) ∘ double, (f11 * f3) ∘ double] i)) := by
  rw [iSupIndep_pair zero_ne_one fun i ↦ by fin_cases i <;> simp]
  refine Submodule.disjoint_def.mpr ?_
  rintro _ ⟨b₁, hb₁, rfl⟩ ⟨b₂, hb₂, h⟩
  simp only [LinearMap.mulLeft_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.mul_comp] at h ⊢
  have h₀ : f11 ∘ double * (f1 ∘ double * b₁ - f3 ∘ double * b₂) = 0 := by linear_combination -h
  rcases isHolomorphic_f11.comp_double.eq_zero_or_eq_zero_of_mul_eq_zero
    ((isHolomorphic_f1.comp_double.mul (isHolomorphic_of_mem_adjoin hb₁)).sub
      (isHolomorphic_f3.comp_double.mul (isHolomorphic_of_mem_adjoin hb₂))) h₀ with h₀ | h₀
  · rw [h₀, zero_mul, zero_mul]
  have h₂ : Y ∘ double * b₂ = f2 ∘ double * b₁ := by
    linear_combination -(f1 ∘ double) * h₀ + b₁ * f1_comp_double_mul_self -
      b₂ * f1_comp_double_mul_f3_comp_double
  rw [← h, (Y_comp_double_mul_mem_adjoin_iff hb₂).mp
    (h₂ ▸ mul_mem (Algebra.subset_adjoin ⟨2, rfl⟩) hb₁), mul_zero]

end SiegelUpperHalfSpace.Ibukiyama
