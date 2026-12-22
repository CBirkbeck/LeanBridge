import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Siegel.DegreeTwoLeadingFormOrder
import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Siegel.IgusaChi35
import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Siegel.IgusaCuspForms

/-!
# The order of vanishing of Siegel modular forms of degree 2 along the diagonal

Let `F` be a Siegel modular form of weight `k` on `Sp(4, ℤ)`, with Taylor coefficients `f_i(τ, ω)`
of `z ↦ F(τ, z; z, ω)` at `z = 0`, and suppose that `f_i = 0` for `i < ν`. Then `f_ν` is a modular
form of weight `k + ν` in each variable, symmetric for even `k` and antisymmetric for odd `k`, and
its `q`-expansions are divisible by `q ^ j` for `2j ≤ ν`, or for `2j ≤ ν + 3` when `k` is odd. So
`f_ν` is `(Δ(τ)Δ(ω)) ^ j` times a weighted homogeneous polynomial in `E₄(τ)E₄(ω)`, `E₆(τ)E₆(ω)`,
`Δ(τ)Δ(ω)`, multiplied by `E₄(τ)³E₆(ω)² - E₆(τ)²E₄(ω)³` when `k` is odd. These are the steps of
Igusa's proof of his structure theorem that only look at one Taylor coefficient at a time; in
particular `F = 0` as soon as `k < 5ν`, and the leading coefficients of `χ₁₀` and `χ₁₂` are nonzero
multiples of `Δ(τ)Δ(ω)`.

The sum over the weights `k ≥ 0` of the spaces `M_k(Sp(4, ℤ))` is direct, as
`F(γZ) = (mτ + 1) ^ k F(Z)` for a form `F` of weight `k` and the image `γ` of `!![1, 0; m, 1]` in
`Sp(4, ℤ)`.

## Main definitions

* An instance: the spaces `M_k(Γ)` of scalar-valued Siegel modular forms form a graded monoid in
  the functions on `ℋ_n`.

## Main results

* `SiegelUpperHalfSpace.iSupIndep_scalarModularForms`: the sum over the weights of the spaces
  `M_k(Sp(4, ℤ))` is direct.
* `SiegelUpperHalfSpace.eq_zero_of_lt_five_mul`: a Siegel modular form of weight `k` on `Sp(4, ℤ)`
  whose Taylor coefficients `f_i` along the diagonal vanish for `i < ν` is zero if `k < 5ν`.
* `SiegelUpperHalfSpace.exists_taylorCoeff_eq_aeval_of_even`,
  `SiegelUpperHalfSpace.exists_taylorCoeff_eq_aeval_of_odd`: the leading Taylor coefficient as a
  polynomial in `E₄(τ)E₄(ω)`, `E₆(τ)E₆(ω)`, `Δ(τ)Δ(ω)`.
* `SiegelUpperHalfSpace.Igusa.exists_taylorCoeff_two_chi10`: `f₂(χ₁₀) = c Δ(τ)Δ(ω)` with `c ≠ 0`.
* `SiegelUpperHalfSpace.Igusa.exists_taylorCoeff_zero_chi12`: `f₀(χ₁₂) = c Δ(τ)Δ(ω)` with `c ≠ 0`.

## References

* J. Igusa, *On Siegel modular forms of genus two*, Amer. J. Math. 84 (1962), 175–200.
* J. Igusa, *On Siegel modular forms of genus two (II)*, Amer. J. Math. 86 (1964), 392–412.
* H. Aoki and T. Ibukiyama, *Simple graded rings of Siegel modular forms, differential operators
  and Borcherds products*, Internat. J. Math. 16 (2005), 249–279.
-/

open Matrix ModularForm MvPolynomial SpecialLinearGroup SymplecticGroup UpperHalfPlane

variable {n : ℕ} {Γ : Subgroup (symplecticGroup (Fin n) ℚ)} {k m : ℤ}
  {F : SiegelUpperHalfSpace (Fin 2) → ℂ} {i j ν : ℕ} {τ ω : ℍ} {P : MvPolynomial (Fin 3) ℂ}

namespace SiegelUpperHalfSpace

/-- The constant function `1` is a Siegel modular form of weight `0`. -/
lemma one_mem_scalarModularForms : 1 ∈ scalarModularForms 0 Γ := by
  simpa using pow_mem_scalarModularForms (zero_mem (scalarModularForms 0 Γ)) 0

instance : SetLike.GradedMonoid fun k : ℤ ↦ scalarModularForms k Γ where
  one_mem := one_mem_scalarModularForms
  mul_mem _ _ _ _ := mul_mem_scalarModularForms

/-- **The sum over the weights `k` of the spaces `M_k(Sp(4, ℤ))` of Siegel modular forms of degree
`2` is direct**: if `γ` is the image of `!![1, 0; m, 1]` in `Sp(4, ℤ)`, then
`F(γZ) = (mτ + 1) ^ k F(Z)` for a form `F` of weight `k`, so that the terms of a vanishing sum are
the coefficients of a polynomial with the infinitely many roots `mτ + 1`. -/
lemma iSupIndep_scalarModularForms :
    iSupIndep fun k : ℕ ↦ scalarModularForms k (integral (Fin 2)) := by
  classical
  refine iSupIndep_of_dfinsupp_lsum_injective _ ((injective_iff_map_eq_zero _).mpr fun v hv ↦ ?_)
  ext k Z
  have hv' (W : SiegelUpperHalfSpace (Fin 2)) : ∑ i ∈ v.support, (v i : _ → ℂ) W = 0 := by
    simpa [DFinsupp.sumAddHom_apply, DFinsupp.sum] using congrFun hv W
  have h (m : ℕ) : (∑ i ∈ v.support, Polynomial.C ((v i : _ → ℂ) Z) * Polynomial.X ^ i).eval
      (m * Z.val 0 0 + 1) = 0 := by
    rw [← hv' (SymplecticGroup.map (Int.castRingHom ℝ) (embedFirst (lowerUnipotent m)) • Z),
      Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [apply_smul_embedFirst _ _ (v i).2, denom_toJacobiPoint, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, mul_comm, zpow_natCast]
    simp [coe_lowerUnipotent]
  have hP : ∑ i ∈ v.support, Polynomial.C ((v i : _ → ℂ) Z) * Polynomial.X ^ i = 0 :=
    Polynomial.eq_zero_of_infinite_isRoot _ <| Set.infinite_of_injective_forall_mem
      (f := fun m : ℕ ↦ (m : ℂ) * Z.val 0 0 + 1) (fun _ _ hmn ↦ by
        exact_mod_cast mul_right_cancel₀ (toJacobiPoint Z).1.ne_zero (add_right_cancel hmn)) h
  by_cases hk : k ∈ v.support
  · simpa [hk] using congrArg (fun p : Polynomial ℂ ↦ p.coeff k) hP
  · simp [DFinsupp.notMem_support_iff.mp hk]

/-- **A Siegel modular form of weight `k` on `Sp(4, ℤ)` vanishing to order `ν` along the diagonal
is zero if `k < 5ν`**: each Taylor coefficient `f_i` with `i ≥ ν` is in turn a modular form of
weight `k + i` in `τ` divisible by `q ^ ⌈i / 2⌉`, and `k + i < 12 ⌈i / 2⌉`. -/
lemma eq_zero_of_lt_five_mul (hF : F ∈ scalarModularForms k (integral (Fin 2)))
    (hν : ∀ i < ν, ∀ τ ω, taylorCoeff F i τ ω = 0) (hk : k < 5 * ν) : F = 0 := by
  refine eq_zero_of_taylorCoeff hF.1 fun i ↦ Nat.strong_induction_on i fun i ih τ ω ↦ ?_
  rcases lt_or_ge i ν with hi | hi
  · exact hν i hi τ ω
  · have h : leadingForm hF ih τ = 0 := eq_zero_of_X_pow_dvd_qExpansion (j := (i + 1) / 2)
      (PowerSeries.X_pow_dvd_iff.mpr fun _ _ ↦ coeff_leadingForm_eq_zero hF ih (by omega))
      (by omega)
    rw [← leadingForm_apply hF ih, h, zero_apply]

/-- **The leading Taylor coefficient of a Siegel modular form of even weight**: if `f_i = 0` for
`i < ν` and the `q`-expansions of `f_ν` are divisible by `q ^ j`, then `f_ν` is `(Δ(τ)Δ(ω)) ^ j`
times a weighted homogeneous polynomial of weight `k + ν - 12j` in `E₄(τ)E₄(ω)`, `E₆(τ)E₆(ω)`,
`Δ(τ)Δ(ω)`. -/
lemma exists_taylorCoeff_eq_aeval_of_even (hF : F ∈ scalarModularForms k (integral (Fin 2)))
    (hν : ∀ i < ν, ∀ τ ω, taylorCoeff F i τ ω = 0)
    (hX : ∀ τ, PowerSeries.X ^ j ∣ qExpansion 1 (leadingForm hF hν τ)) (hk : Even k) :
    ∃ P : MvPolynomial (Fin 3) ℂ, P.IsWeightedHomogeneous ![4, 6, 12] (k + ν - 12 * j) ∧
      ∀ τ ω, taylorCoeff F ν τ ω = (discriminant τ * discriminant ω) ^ j *
        aeval ![E₄ τ * E₄ ω, E₆ τ * E₆ ω, discriminant τ * discriminant ω] P := by
  rcases exists_forall_apply_eq_aeval_of_symm hX fun _ _ ↦ by
    rw [leadingForm_apply, leadingForm_apply, taylorCoeff_comm hF, hk.neg_one_zpow, one_mul]
      with ⟨P, hP, h⟩
  exact ⟨P, hP, fun _ _ ↦ by rw [← leadingForm_apply hF hν, h]⟩

/-- **The leading Taylor coefficient of a Siegel modular form of odd weight**: if `f_i = 0` for
`i < ν` and the `q`-expansions of `f_ν` are divisible by `q ^ j`, then `f_ν` is `(Δ(τ)Δ(ω)) ^ j`
times `E₄(τ)³E₆(ω)² - E₆(τ)²E₄(ω)³` times a weighted homogeneous polynomial of weight
`k + ν - 12j - 12` in `E₄(τ)E₄(ω)`, `E₆(τ)E₆(ω)`, `Δ(τ)Δ(ω)`. -/
lemma exists_taylorCoeff_eq_aeval_of_odd (hF : F ∈ scalarModularForms k (integral (Fin 2)))
    (hν : ∀ i < ν, ∀ τ ω, taylorCoeff F i τ ω = 0)
    (hX : ∀ τ, PowerSeries.X ^ j ∣ qExpansion 1 (leadingForm hF hν τ)) (hk : Odd k) :
    ∃ P : MvPolynomial (Fin 3) ℂ, P.IsWeightedHomogeneous ![4, 6, 12] (k + ν - 12 * j - 12) ∧
      ∀ τ ω, taylorCoeff F ν τ ω = (discriminant τ * discriminant ω) ^ j *
        (E₄ τ ^ 3 * E₆ ω ^ 2 - E₆ τ ^ 2 * E₄ ω ^ 3) *
          aeval ![E₄ τ * E₄ ω, E₆ τ * E₆ ω, discriminant τ * discriminant ω] P := by
  rcases exists_forall_apply_eq_aeval_of_antisymm hX fun _ _ ↦ by
    rw [leadingForm_apply, leadingForm_apply, taylorCoeff_comm hF, hk.neg_one_zpow, neg_one_mul]
      with ⟨P, hP, h⟩
  exact ⟨P, hP, fun _ _ ↦ by rw [← leadingForm_apply hF hν, h]⟩

/-- The `0`-th Fourier–Jacobi coefficient of a Siegel cusp form of degree `2` is zero. -/
lemma fourierJacobiCoeff_zero_of_mem_cuspForms
    (hF : F ∈ cuspForms (TauCeti.detPowerRep ℂ 2 k) (integral (Fin 2)) 1) :
    fourierJacobiCoeff F 0 = 0 :=
  funext fun _ ↦ by simp [fourierJacobiCoeff, degreeTwoCoeff_eq_zero_of_mem_cuspForms hF]

/-- The `q`-expansions of the restriction `f₀(τ, ω) = F(τ, 0; 0, ω)` of a Siegel cusp form of
degree `2` to the diagonal are divisible by `q`. -/
lemma X_dvd_qExpansion_leadingForm_of_mem_cuspForms
    (hF : F ∈ cuspForms (TauCeti.detPowerRep ℂ 2 k) (integral (Fin 2)) 1)
    (hν : ∀ i < 0, ∀ τ ω, taylorCoeff F i τ ω = 0) :
    PowerSeries.X ^ 1 ∣ qExpansion 1 (leadingForm hF.1 hν τ) :=
  PowerSeries.X_pow_dvd_iff.mpr fun _ hm ↦ by
    rw [Nat.lt_one_iff.mp hm, coeff_leadingForm]
    simp [fourierJacobiCoeff_zero_of_mem_cuspForms hF]

end SiegelUpperHalfSpace

namespace MvPolynomial.IsWeightedHomogeneous

/-- A polynomial in three variables of weights `4`, `6`, `12` that is weighted homogeneous of
weight less than `4` is a constant. -/
lemma eq_C_coeff_zero_of_lt_four (hP : P.IsWeightedHomogeneous ![4, 6, 12] m) (hm : m < 4) :
    P = C (P.coeff 0) := by
  ext d
  rw [coeff_C]
  split_ifs with hd
  · rw [hd]
  · refine hP.coeff_eq_zero d fun h ↦ hd (Finsupp.ext fun i ↦ ?_)
    simp [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_three] at h
    fin_cases i <;> simp <;> omega

/-- A polynomial in three variables of weights `4`, `6`, `12` that is weighted homogeneous of a
nonzero weight less than `4` is zero. -/
lemma eq_zero_of_lt_four (hP : P.IsWeightedHomogeneous ![4, 6, 12] m) (hm : m < 4) (hm₀ : m ≠ 0) :
    P = 0 := by
  rw [hP.eq_C_coeff_zero_of_lt_four hm, hP.coeff_eq_zero 0 (by simpa using hm₀.symm), C_0]

end MvPolynomial.IsWeightedHomogeneous

namespace SiegelUpperHalfSpace.Igusa

/-- `χ₁₀` vanishes to order `2` along the diagonal: `f₀(χ₁₀) = 0`, and `f₁(χ₁₀) = 0` by parity. -/
lemma taylorCoeff_chi10_of_lt_two (hi : i < 2) : taylorCoeff chi10 i τ ω = 0 := by
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
  · exact taylorCoeff_zero_chi10
  · exact taylorCoeff_eq_zero_of_odd chi10_mem.1 ⟨5, by norm_num⟩

/-- **The second Taylor coefficient of `χ₁₀`** along the diagonal is a nonzero multiple of
`Δ(τ)Δ(ω)`: it is a symmetric family of weight `12` whose `q`-expansions are divisible by `q`, and
`χ₁₀` would vanish to order `3` along the diagonal if it were zero. -/
lemma exists_taylorCoeff_two_chi10 :
    ∃ c ≠ 0, ∀ τ ω, taylorCoeff chi10 2 τ ω = c * (discriminant τ * discriminant ω) := by
  have hν : ∀ i < 2, ∀ τ ω, taylorCoeff chi10 i τ ω = 0 := fun _ hi _ _ ↦
    taylorCoeff_chi10_of_lt_two hi
  rcases exists_taylorCoeff_eq_aeval_of_even chi10_mem.1 hν (j := 1)
    (fun _ ↦ PowerSeries.X_pow_dvd_iff.mpr fun _ _ ↦ coeff_leadingForm_eq_zero _ hν (by omega))
    ⟨5, rfl⟩ with ⟨P, hP, h⟩
  rw [hP.eq_C_coeff_zero_of_lt_four (by norm_num)] at h
  refine ⟨P.coeff 0, fun hc ↦ chi10_ne_zero <| eq_zero_of_lt_five_mul chi10_mem.1 (ν := 3)
    (fun i _ τ ω ↦ ?_) (by norm_num), fun _ _ ↦ by simp [h, mul_comm]⟩
  rcases (by omega : i < 2 ∨ i = 2) with hi | rfl
  · exact hν i hi τ ω
  · simp [h, hc]

/-- **The restriction of `χ₁₂` to the diagonal** is a nonzero multiple of `Δ(τ)Δ(ω)`: it is a
symmetric family of weight `12` whose `q`-expansions are divisible by `q`, and `χ₁₂` would vanish to
order `4` along the diagonal if it were zero, its second Taylor coefficient being of weight `14`. -/
lemma exists_taylorCoeff_zero_chi12 :
    ∃ c ≠ 0, ∀ τ ω, taylorCoeff chi12 0 τ ω = c * (discriminant τ * discriminant ω) := by
  have hν : ∀ i < 0, ∀ τ ω, taylorCoeff chi12 i τ ω = 0 := by simp
  rcases exists_taylorCoeff_eq_aeval_of_even chi12_mem.1 hν
    (fun _ ↦ X_dvd_qExpansion_leadingForm_of_mem_cuspForms chi12_mem hν) ⟨6, rfl⟩ with ⟨P, hP, h⟩
  rw [hP.eq_C_coeff_zero_of_lt_four (by norm_num)] at h
  refine ⟨P.coeff 0, fun hc ↦ chi12_ne_zero ?_, fun _ _ ↦ by simp [h, mul_comm]⟩
  have hν' (i : ℕ) (hi : i < 2) (τ ω : ℍ) : taylorCoeff chi12 i τ ω = 0 := by
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · simp [h, hc]
    · exact taylorCoeff_eq_zero_of_odd chi12_mem.1 ⟨6, by norm_num⟩
  rcases exists_taylorCoeff_eq_aeval_of_even chi12_mem.1 hν' (j := 1)
    (fun _ ↦ PowerSeries.X_pow_dvd_iff.mpr fun _ _ ↦ coeff_leadingForm_eq_zero _ hν' (by omega))
    ⟨6, rfl⟩ with ⟨_, hQ, h'⟩
  rw [hQ.eq_zero_of_lt_four (by norm_num) (by norm_num)] at h'
  refine eq_zero_of_lt_five_mul chi12_mem.1 (ν := 4) (fun i _ τ ω ↦ ?_) (by norm_num)
  rcases (by omega : i < 2 ∨ i = 2 ∨ i = 3) with hi | rfl | rfl
  · exact hν' i hi τ ω
  · simp [h']
  · exact taylorCoeff_eq_zero_of_odd chi12_mem.1 ⟨7, by norm_num⟩

end SiegelUpperHalfSpace.Igusa
