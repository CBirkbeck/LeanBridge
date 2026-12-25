import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Siegel.IbukiyamaChi19Cusp
import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Siegel.IbukiyamaLevelThreeGenerators
import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Siegel.IbukiyamaLevelTwoGenerators

/-!
# The direct sums in Ibukiyama's structure theorems on `Γ₀(2)` and `Γ₀(3)`

Ibukiyama's structure theorems describe the graded ring `M_*(Γ₀(2))` (LMFDB
`mf.siegel.family.gamma0_2`), the graded ring `M_*(Γ₀(3))` (`mf.siegel.family.gamma0_3`) and the
module `⊕_k M_k(Γ₀(3), ψ₃)` (`mf.siegel.family.gamma0_3_psi_3`) as free modules, with explicit
bases, over polynomial rings in algebraically independent forms: these are the statements
`SiegelUpperHalfSpace.Ibukiyama.Gamma0TwoStructure`,
`SiegelUpperHalfSpace.IbukiyamaThree.Gamma0ThreeStructure` and
`SiegelUpperHalfSpace.IbukiyamaThree.Gamma0ThreePsi3Structure`. This file proves all of them but one
inclusion, which needs Ibukiyama's dimension formulas: the forms are algebraically independent, the
sum of the products of the basis with the polynomial ring is direct, and it lies in the module of
forms. So each statement is equivalent to the inclusion of the module of forms in that sum.

The sums are direct by parity in `z`. The element `r = (U, 0; 0, U)` of `P(ℤ) ⊆ Γ₀(N)`, with
`U = diag(1, -1)`, maps `(τ, z; z, ω)` to `(τ, -z; -z, ω)`, with `det (CΩ + D) = det U = -1`, so
`F(τ, -z, ω) = ψ(r) (-1)^k F(τ, z, ω)` for `F ∈ M_k(Γ₀(N), ψ)`, and `ψ₃(r) = -1`: the forms `X`,
`Y`, `Z`, `K` on `Γ₀(2)` and `α₁`, `β₃`, `γ₄`, `δ₃` on `Γ₀(3)` are even in `z`, and `χ₁₉` and `χ₁₄`
are odd. This separates `ℂ[X, Y, Z, K]` from `χ₁₉ ℂ[X, Y, Z, K]`, and on `Γ₀(3)` the four summands
without `χ₁₄` from the four with it. Within each half, the four summands are the images, under the
injective map `p ↦ p(α₁, β₃, γ₄, δ₃)` or its product with `χ₁₄`, of the parts of `ℂ[X₀, X₁, X₂, X₃]`
of four distinct degrees for the grading by the parities of the exponents of `X₀`, `X₁` and `X₃`.

## Main results

* `SiegelUpperHalfSpace.Ibukiyama.iSupIndep_one_chi19`: the sum
  `ℂ[X, Y, Z, K] + χ₁₉ ℂ[X, Y, Z, K]` is direct.
* `SiegelUpperHalfSpace.Ibukiyama.iSup_le_gradedModularForms_gamma0_two`:
  `ℂ[X, Y, Z, K] + χ₁₉ ℂ[X, Y, Z, K] ⊆ M_*(Γ₀(2))`.
* `SiegelUpperHalfSpace.Ibukiyama.gamma0TwoStructure_iff_iSup_eq` and
  `SiegelUpperHalfSpace.Ibukiyama.gamma0TwoStructure_iff_le_iSup`: Ibukiyama's theorem on `Γ₀(2)`
  is the equality `M_*(Γ₀(2)) = ℂ[X, Y, Z, K] ⊕ χ₁₉ ℂ[X, Y, Z, K]`, or the inclusion of
  `M_*(Γ₀(2))` in the sum.
* `SiegelUpperHalfSpace.IbukiyamaThree.algebraicIndependent_alpha1_sq_beta3_sq_gamma4_delta3_sq`:
  `α₁²`, `β₃²`, `γ₄`, `δ₃²` are algebraically independent.
* `SiegelUpperHalfSpace.IbukiyamaThree.iSupIndep_gamma0Three` and
  `SiegelUpperHalfSpace.IbukiyamaThree.iSupIndep_gamma0ThreePsi3`: the two sums on `Γ₀(3)` are
  direct.
* `SiegelUpperHalfSpace.IbukiyamaThree.iSup_le_gradedModularForms` and
  `SiegelUpperHalfSpace.IbukiyamaThree.iSup_le_gradedModularFormsChar`: the two sums lie in
  `M_*(Γ₀(3))` and in `⊕_k M_k(Γ₀(3), ψ₃)`.
* `SiegelUpperHalfSpace.IbukiyamaThree.gamma0ThreeStructure_iff_iSup_eq`,
  `SiegelUpperHalfSpace.IbukiyamaThree.gamma0ThreeStructure_iff_le_iSup`,
  `SiegelUpperHalfSpace.IbukiyamaThree.gamma0ThreePsi3Structure_iff_iSup_eq` and
  `SiegelUpperHalfSpace.IbukiyamaThree.gamma0ThreePsi3Structure_iff_le_iSup`: Ibukiyama's theorems
  on `Γ₀(3)` are the equalities of the modules with the sums, or their inclusions in the sums.

## References

* T. Ibukiyama, *On Siegel modular varieties of level 3*, Internat. J. Math. 2 (1991), 17–35.
* H. Aoki and T. Ibukiyama, *Simple graded rings of Siegel modular forms, differential operators and
  Borcherds products*, Internat. J. Math. 16 (2005), 249–279.
-/

open Function Matrix MvPolynomial SymplecticGroup

namespace SiegelUpperHalfSpace

variable {Γ : Subgroup (symplecticGroup (Fin 2) ℚ)} {ψ ψ' ψ'' : Γ →* ℂˣ}
  {f g : SiegelUpperHalfSpace (Fin 2) → ℂ} {k l : ℤ} {N : ℕ} {ι : Type*}
  {b : ι → SiegelUpperHalfSpace (Fin 2) → ℂ} (e : ZMod 2 × ZMod 2 × ZMod 2)

/-! ### Products of forms with characters -/

private lemma mul_mem_modularForms (hf : f ∈ modularForms (TauCeti.detPowerRep ℂ 2 k) Γ ψ)
    (hg : g ∈ modularForms (TauCeti.detPowerRep ℂ 2 l) Γ ψ') :
    f * g ∈ modularForms (TauCeti.detPowerRep ℂ 2 (k + l)) Γ (ψ * ψ') := by
  refine ⟨hf.1.mul hg.1, fun γ τ ↦ ?_⟩
  rw [Pi.mul_apply, Pi.mul_apply, hf.2 γ τ, hg.2 γ τ, detPowerRep_denomGL, detPowerRep_denomGL,
    detPowerRep_denomGL, MonoidHom.mul_apply, Units.val_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    zpow_add₀ (isUnit_det_denom _ _).ne_zero]
  ring1

private lemma mul_mem_gradedModularFormsChar (h : ψ * ψ' = ψ'')
    (hf : f ∈ gradedModularFormsChar Γ ψ) (hg : g ∈ gradedModularFormsChar Γ ψ') :
    f * g ∈ gradedModularFormsChar Γ ψ'' := by
  subst h
  refine Submodule.mul_le.mp ?_ f hf g hg
  simp only [gradedModularFormsChar, Submodule.iSup_mul, Submodule.mul_iSup]
  exact iSup₂_le fun j i ↦ Submodule.mul_le.mpr fun _ hf _ hg ↦
    Submodule.mem_iSup_of_mem (i + j) (by simpa using mul_mem_modularForms hf hg)

private lemma one_mem_gradedModularFormsChar : 1 ∈ gradedModularFormsChar Γ 1 :=
  Submodule.mem_iSup_of_mem 0 <| by
    simpa [pow_zero (1 : Γ →* ℂˣ)] using pow_mem_modularForms
      (zero_mem (modularForms (TauCeti.detPowerRep ℂ 2 0) Γ 1)) 0

private lemma iSup_le_of_mem {s : Set (SiegelUpperHalfSpace (Fin 2) → ℂ)}
    (hs : s ⊆ gradedModularFormsChar Γ 1) (hb : ∀ i, b i ∈ gradedModularFormsChar Γ ψ) : ⨆ i,
      (Algebra.adjoin ℂ s).toSubmodule.map (LinearMap.mulLeft ℂ (b i)) ≤
        gradedModularFormsChar Γ ψ :=
  iSup_le fun i ↦ Submodule.map_le_iff_le_comap.mpr fun _ hx ↦
    mul_mem_gradedModularFormsChar (mul_one ψ) (hb i) <| Algebra.adjoin_le
      (S := (gradedModularFormsChar Γ 1).toSubalgebra one_mem_gradedModularFormsChar
        fun _ _ ↦ mul_mem_gradedModularFormsChar (mul_one (1 : Γ →* ℂˣ))) hs hx

namespace Ibukiyama

/-! ### Parity in `z` -/

/-- The composition `f ↦ f ∘ σ` with the action `σ` of `(U, 0; 0, U)`, `U = diag(1, -1)`, on `ℋ₂`,
which maps `(τ, z; z, ω)` to `(τ, -z; -z, ω)`. -/
noncomputable def reflect :
    (SiegelUpperHalfSpace (Fin 2) → ℂ) →ₐ[ℂ] SiegelUpperHalfSpace (Fin 2) → ℂ :=
  AlgHom.pi fun Ω ↦ Pi.evalAlgHom ℂ (fun _ ↦ ℂ) (map (Int.castRingHom ℝ) reflection • Ω)

lemma reflect_apply (Ω : SiegelUpperHalfSpace (Fin 2)) :
    reflect f Ω = f (map (Int.castRingHom ℝ) reflection • Ω) :=
  rfl

variable (N) in
lemma map_reflection_mem_gamma0 : map (Int.castRingHom ℚ) reflection ∈ gamma0 N :=
  ⟨reflection, siegelParabolic_le_Gamma0 reflection_mem_siegelParabolic, rfl⟩

lemma reflect_of_mem_modularForms (hf : f ∈ modularForms (TauCeti.detPowerRep ℂ 2 k) Γ ψ)
    (h : map (Int.castRingHom ℚ) reflection ∈ Γ) : reflect f = (ψ ⟨_, h⟩ * (-1) ^ k : ℂ) • f := by
  funext Ω
  have hd : (denom (map (Int.castRingHom ℝ) reflection) Ω.val).det = -1 := by
    rw [denom_of_mem_siegelParabolic _ reflection_mem_siegelParabolic]
    simp [reflection, det_fin_two]
  simpa [reflect_apply, map_algebraMap_map_intCast, hd, mul_assoc] using hf.2 ⟨_, h⟩ Ω

lemma reflect_of_even (hf : f ∈ scalarModularForms k (gamma0 N)) (hk : Even k) : reflect f = f := by
  simpa [hk.neg_one_zpow] using reflect_of_mem_modularForms hf (map_reflection_mem_gamma0 N)

lemma reflect_of_odd (hf : f ∈ scalarModularForms k (gamma0 N)) (hk : Odd k) : reflect f = -f := by
  simpa [hk.neg_one_zpow] using reflect_of_mem_modularForms hf (map_reflection_mem_gamma0 N)

private lemma disjoint_eqLocus : Disjoint (LinearMap.eqLocus reflect.toLinearMap LinearMap.id)
    (LinearMap.eqLocus reflect.toLinearMap (-LinearMap.id)) :=
  Submodule.disjoint_def.mpr fun _ h₁ h₂ ↦ funext fun Ω ↦ CharZero.eq_neg_self_iff.mp <|
    congrFun ((LinearMap.mem_eqLocus.mp h₁).symm.trans (LinearMap.mem_eqLocus.mp h₂)) Ω

/-! ### Ibukiyama's theorem on `Γ₀(2)` -/

/-- **The sum `ℂ[X, Y, Z, K] + χ₁₉ ℂ[X, Y, Z, K]` in Ibukiyama's theorem on `Γ₀(2)` is direct**
(LMFDB `mf.siegel.family.gamma0_2`), the field `iSupIndep` of the field `isFreeOverAdjoin` of
`SiegelUpperHalfSpace.Ibukiyama.Gamma0TwoStructure`: `X`, `Y`, `Z`, `K` are even in `z`, as their
weights are, and `χ₁₉` is odd, as its weight `19` is. -/
lemma iSupIndep_one_chi19 : iSupIndep fun i ↦
    (Algebra.adjoin ℂ (Set.range ![X, Y, Z, K])).toSubmodule.map
      (LinearMap.mulLeft ℂ (![1, chi19] i)) := by
  have h : Algebra.adjoin ℂ (Set.range ![X, Y, Z, K]) ≤ AlgHom.equalizer reflect (AlgHom.id ℂ _) :=
    Algebra.adjoin_le <| Set.range_subset_iff.mpr fun i ↦ by
      fin_cases i
      exacts [reflect_of_even X_mem_gamma0_two (by decide),
        reflect_of_even Y_mem_gamma0_two (by decide), reflect_of_even Z_mem_gamma0_two (by decide),
        reflect_of_even K_mem_gamma0_two (by decide)]
  have hχ : reflect chi19 = -chi19 := reflect_of_odd chi19_mem_cuspForms.1 (by decide)
  rw [iSupIndep_pair zero_ne_one fun i ↦ by fin_cases i <;> simp]
  refine disjoint_eqLocus.mono ?_ ?_ <;> rintro _ ⟨_, hx, rfl⟩
  · simpa using h hx
  · simp [hχ, (AlgHom.mem_equalizer _ _ _).mp (h hx)]

/-- **Ibukiyama's theorem on `Γ₀(2)` is the equality
`M_*(Γ₀(2)) = ℂ[X, Y, Z, K] ⊕ χ₁₉ ℂ[X, Y, Z, K]`** (LMFDB `mf.siegel.family.gamma0_2`), the field
`iSup_eq` of the field `isFreeOverAdjoin` of `SiegelUpperHalfSpace.Ibukiyama.Gamma0TwoStructure`:
its other fields are proved. -/
lemma gamma0TwoStructure_iff_iSup_eq : Gamma0TwoStructure ↔ ⨆ i,
    (Algebra.adjoin ℂ (Set.range ![X, Y, Z, K])).toSubmodule.map
      (LinearMap.mulLeft ℂ (![1, chi19] i)) = gradedModularForms (gamma0 2) :=
  gamma0TwoStructure_iff.trans
    ⟨IsFreeOverAdjoin.iSup_eq, fun h ↦ ⟨algebraicIndependent_X_Y_Z_K, iSupIndep_one_chi19, h⟩⟩

/-- **`ℂ[X, Y, Z, K] + χ₁₉ ℂ[X, Y, Z, K] ⊆ M_*(Γ₀(2))`** (LMFDB `mf.siegel.family.gamma0_2`):
products of Siegel modular forms on `Γ₀(2)` are Siegel modular forms on `Γ₀(2)`. -/
lemma iSup_le_gradedModularForms_gamma0_two : ⨆ i,
    (Algebra.adjoin ℂ (Set.range ![X, Y, Z, K])).toSubmodule.map
      (LinearMap.mulLeft ℂ (![1, chi19] i)) ≤ gradedModularForms (gamma0 2) := by
  refine iSup_le_of_mem (Set.range_subset_iff.mpr fun i ↦ ?_) fun i ↦ ?_ <;> fin_cases i
  exacts [Submodule.mem_iSup_of_mem 2 X_mem_gamma0_two,
    Submodule.mem_iSup_of_mem 4 Y_mem_gamma0_two, Submodule.mem_iSup_of_mem 4 Z_mem_gamma0_two,
    Submodule.mem_iSup_of_mem 6 K_mem_gamma0_two, one_mem_gradedModularFormsChar,
    Submodule.mem_iSup_of_mem 19 chi19_mem_cuspForms.1]

/-- **Ibukiyama's theorem on `Γ₀(2)` is the inclusion
`M_*(Γ₀(2)) ⊆ ℂ[X, Y, Z, K] + χ₁₉ ℂ[X, Y, Z, K]`** (LMFDB `mf.siegel.family.gamma0_2`). -/
lemma gamma0TwoStructure_iff_le_iSup : Gamma0TwoStructure ↔ gradedModularForms (gamma0 2) ≤ ⨆ i,
    (Algebra.adjoin ℂ (Set.range ![X, Y, Z, K])).toSubmodule.map
      (LinearMap.mulLeft ℂ (![1, chi19] i)) :=
  gamma0TwoStructure_iff_iSup_eq.trans iSup_le_gradedModularForms_gamma0_two.ge_iff_eq.symm

end Ibukiyama

namespace IbukiyamaThree

/-! ### Parity in `z` on `Γ₀(3)` -/

lemma psi3Rat_reflection (h : map (Int.castRingHom ℚ) Ibukiyama.reflection ∈ Ibukiyama.gamma0 3) :
    (psi3Rat (Fin 2) ⟨_, h⟩ : ℂ) = -1 := by
  have he : ((Gamma0 (Fin 2) 3).equivMapOfInjective _ map_intCast_injective).symm ⟨_, h⟩ =
      ⟨_, siegelParabolic_le_Gamma0 Ibukiyama.reflection_mem_siegelParabolic⟩ := by
    rw [MulEquiv.symm_apply_eq]
    exact Subtype.ext rfl
  rw [psi3Rat, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, he,
    psi3_of_mem_siegelParabolic Ibukiyama.reflection_mem_siegelParabolic odd_one]
  simp [Ibukiyama.reflection]

lemma reflect_of_odd_psi3
    (hf : f ∈ modularForms (TauCeti.detPowerRep ℂ 2 k) (Ibukiyama.gamma0 3) (psi3Rat (Fin 2)))
    (hk : Odd k) : Ibukiyama.reflect f = f := by
  simpa [psi3Rat_reflection, hk.neg_one_zpow] using
    Ibukiyama.reflect_of_mem_modularForms hf (Ibukiyama.map_reflection_mem_gamma0 3)

lemma reflect_of_even_psi3
    (hf : f ∈ modularForms (TauCeti.detPowerRep ℂ 2 k) (Ibukiyama.gamma0 3) (psi3Rat (Fin 2)))
    (hk : Even k) : Ibukiyama.reflect f = -f := by
  simpa [psi3Rat_reflection, hk.neg_one_zpow] using
    Ibukiyama.reflect_of_mem_modularForms hf (Ibukiyama.map_reflection_mem_gamma0 3)

/-! ### Grading by the parities of the exponents -/

/-- The degrees in `(ℤ/2)³` of the variables of `ℂ[X₀, X₁, X₂, X₃]`, the parities of the exponents
of `X₀`, `X₁` and `X₃`. -/
private def parityWeight : Fin 4 → ZMod 2 × ZMod 2 × ZMod 2 :=
  ![(1, 0, 0), (0, 1, 0), 0, (0, 0, 1)]

/-- The monomial `X₀^a X₁^b X₃^d`, of degree `(a, b, d)` for `parityWeight`. -/
private noncomputable def parityMonomial : MvPolynomial (Fin 4) ℂ :=
  X 0 ^ e.1.val * X 1 ^ e.2.1.val * X 3 ^ e.2.2.val

private lemma isWeightedHomogeneous_parityMonomial :
    (parityMonomial e).IsWeightedHomogeneous parityWeight e := by
  rw [parityMonomial]
  convert (((isWeightedHomogeneous_X ℂ parityWeight 0).pow e.1.val).mul
    ((isWeightedHomogeneous_X ℂ parityWeight 1).pow e.2.1.val)).mul
      ((isWeightedHomogeneous_X ℂ parityWeight 3).pow e.2.2.val)
  simp [parityWeight]

private lemma isWeightedHomogeneous_of_mem_adjoin {p : MvPolynomial (Fin 4) ℂ}
    (hp : p ∈ Algebra.adjoin ℂ (Set.range ![X 0 ^ 2, X 1 ^ 2, X 2, X 3 ^ 2])) :
    p.IsWeightedHomogeneous parityWeight 0 := by
  induction hp using Algebra.adjoin_induction with
  | mem _ h =>
    rcases h with ⟨j, rfl⟩
    fin_cases j
    exacts [(isWeightedHomogeneous_X ℂ parityWeight 0).pow 2,
      (isWeightedHomogeneous_X ℂ parityWeight 1).pow 2, isWeightedHomogeneous_X ℂ parityWeight 2,
      (isWeightedHomogeneous_X ℂ parityWeight 3).pow 2]
  | algebraMap r => exact isWeightedHomogeneous_C parityWeight r
  | add _ _ _ _ h₁ h₂ => exact h₁.add h₂
  | mul _ _ _ _ h₁ h₂ => simpa using h₁.mul h₂

private lemma adjoin_eq_map :
    Algebra.adjoin ℂ (Set.range ![alpha1 ^ 2, beta3 ^ 2, gamma4, delta3 ^ 2]) =
      (Algebra.adjoin ℂ (Set.range ![X 0 ^ 2, X 1 ^ 2, X 2, X 3 ^ 2])).map
        (aeval ![alpha1, beta3, gamma4, delta3]) := by
  rw [AlgHom.map_adjoin, ← Set.range_comp]
  congr 2
  funext j
  fin_cases j <;> simp

open DirectSum in
private lemma iSupIndep_of_parity [Fintype ι] [DecidableEq ι] (p : ι → Prop) [DecidablePred p]
    (c : ι → ZMod 2 × ZMod 2 × ZMod 2) (hc : Injective c)
    (hb : ∀ i, b i = aeval ![alpha1, beta3, gamma4, delta3] (parityMonomial (c i)) *
      if p i then 1 else chi14) : iSupIndep fun i ↦
    (Algebra.adjoin ℂ (Set.range ![alpha1 ^ 2, beta3 ^ 2, gamma4, delta3 ^ 2])).toSubmodule.map
      (LinearMap.mulLeft ℂ (b i)) := by
  have hG : Ibukiyama.reflect.comp (aeval ![alpha1, beta3, gamma4, delta3]) =
      aeval ![alpha1, beta3, gamma4, delta3] := algHom_ext fun j ↦ by
    fin_cases j
    · simpa using reflect_of_odd_psi3 alpha1_mem_modularForms (by decide)
    · simpa using reflect_of_odd_psi3 beta3_mem_modularForms (by decide)
    · simpa using Ibukiyama.reflect_of_even gamma4_mem_cuspForms.1 (by decide)
    · simpa using reflect_of_odd_psi3 delta3_mem_modularForms (by decide)
  have hχ : Ibukiyama.reflect chi14 = -chi14 :=
    reflect_of_even_psi3 chi14_mem_cuspForms.1 (by decide)
  have hq : iSupIndep fun i ↦ weightedHomogeneousSubmodule ℂ parityWeight (c i) := by
    let _ : Decomposition (weightedHomogeneousSubmodule ℂ parityWeight) :=
      weightedDecomposition ℂ parityWeight
    exact (Decomposition.isInternal
      (weightedHomogeneousSubmodule ℂ parityWeight)).submodule_iSupIndep.comp hc
  have hinj : Injective ((LinearMap.mulRight ℂ chi14).comp
      (aeval ![alpha1, beta3, gamma4, delta3]).toLinearMap) := by
    refine (injective_iff_map_eq_zero _).mpr fun q hq ↦
      algebraicIndependent_generators.eq_zero_of_aeval_eq_zero q ?_
    refine ((IsHolomorphic.aeval _ fun j ↦ ?_).eq_zero_or_eq_zero_of_mul_eq_zero
      chi14_mem_cuspForms.1.1 hq).resolve_right chi14_ne_zero
    fin_cases j
    exacts [alpha1_mem_modularForms.1, beta3_mem_modularForms.1, gamma4_mem_cuspForms.1.1,
      delta3_mem_modularForms.1]
  simp_rw [adjoin_eq_map, Subalgebra.map_toSubmodule, ← Submodule.map_comp]
  rw [iSupIndep_iff_supIndep_univ, ← Finset.filter_union_filter_not_eq p Finset.univ]
  refine (((LinearMap.iSupIndep_map (aeval ![alpha1, beta3, gamma4, delta3]).toLinearMap
    algebraicIndependent_generators hq).supIndep' _).mono fun i hi ↦ ?_).union
      (((LinearMap.iSupIndep_map _ hinj hq).supIndep' _).mono fun i hi ↦ ?_)
      (Ibukiyama.disjoint_eqLocus.mono (Finset.sup_le fun i hi ↦ ?_) (Finset.sup_le fun i hi ↦ ?_))
  all_goals rintro _ ⟨x, hx, rfl⟩
  · exact ⟨parityMonomial (c i) * x, by
      simpa using (isWeightedHomogeneous_parityMonomial (c i)).mul
        (isWeightedHomogeneous_of_mem_adjoin hx), by simp [hb i, (Finset.mem_filter.mp hi).2]⟩
  · exact ⟨parityMonomial (c i) * x, by
      simpa using (isWeightedHomogeneous_parityMonomial (c i)).mul
        (isWeightedHomogeneous_of_mem_adjoin hx),
      by simp [hb i, (Finset.mem_filter.mp hi).2, mul_assoc, mul_comm chi14]⟩
  · simp [hb i, (Finset.mem_filter.mp hi).2, ← AlgHom.comp_apply, hG]
  · simp [hb i, (Finset.mem_filter.mp hi).2, ← AlgHom.comp_apply, hG, hχ]

/-! ### Ibukiyama's theorems on `Γ₀(3)` -/

/-- **`α₁²`, `β₃²`, `γ₄`, `δ₃²` are algebraically independent** (LMFDB `mf.siegel.family.gamma0_3`,
`mf.siegel.family.gamma0_3_psi_3`), as `α₁`, `β₃`, `γ₄`, `δ₃` are: the field `algebraicIndependent`
of the fields `isFreeOverAdjoin` of `SiegelUpperHalfSpace.IbukiyamaThree.Gamma0ThreeStructure` and
`SiegelUpperHalfSpace.IbukiyamaThree.Gamma0ThreePsi3Structure`. -/
lemma algebraicIndependent_alpha1_sq_beta3_sq_gamma4_delta3_sq :
    AlgebraicIndependent ℂ ![alpha1 ^ 2, beta3 ^ 2, gamma4, delta3 ^ 2] := by
  convert algebraicIndependent_generators.polynomial_aeval_of_transcendental
    (f := fun i ↦ Polynomial.X ^ ![2, 2, 1, 2] i)
    fun i ↦ (Polynomial.transcendental_X ℂ).pow (by fin_cases i <;> decide) using 1
  funext i
  fin_cases i <;> simp

/-- **The sum `C + Cα₁β₃ + Cα₁δ₃ + Cβ₃δ₃ + Cα₁χ₁₄ + Cβ₃χ₁₄ + Cδ₃χ₁₄ + Cα₁β₃δ₃χ₁₄`,
`C = ℂ[α₁², β₃², γ₄, δ₃²]`, in Ibukiyama's theorem on `Γ₀(3)` is direct** (LMFDB
`mf.siegel.family.gamma0_3`), the field `iSupIndep` of the field `isFreeOverAdjoin` of
`SiegelUpperHalfSpace.IbukiyamaThree.Gamma0ThreeStructure`: `α₁`, `β₃`, `γ₄`, `δ₃` are even in `z`
and `χ₁₄` is odd, and the products of `1, α₁β₃, α₁δ₃, β₃δ₃` or of `α₁, β₃, δ₃, α₁β₃δ₃` with `C` are
the images of distinct graded parts of `ℂ[X₀, X₁, X₂, X₃]`, graded by the parities of the exponents
of `X₀, X₁, X₃`. -/
lemma iSupIndep_gamma0Three : iSupIndep fun i ↦
    (Algebra.adjoin ℂ (Set.range ![alpha1 ^ 2, beta3 ^ 2, gamma4, delta3 ^ 2])).toSubmodule.map
      (LinearMap.mulLeft ℂ (![1, alpha1 * beta3, alpha1 * delta3, beta3 * delta3, alpha1 * chi14,
        beta3 * chi14, delta3 * chi14, alpha1 * beta3 * delta3 * chi14] i)) :=
  iSupIndep_of_parity (fun i : Fin 8 ↦ (i : ℕ) < 4)
    ![0, (1, 1, 0), (1, 0, 1), (0, 1, 1), (1, 0, 0), (0, 1, 0), (0, 0, 1), (1, 1, 1)] (by decide)
    fun i ↦ by fin_cases i <;> simp [parityMonomial, ZMod.val_one]

/-- **The sum `Cα₁ + Cβ₃ + Cδ₃ + Cα₁β₃δ₃ + Cχ₁₄ + Cα₁β₃χ₁₄ + Cα₁δ₃χ₁₄ + Cβ₃δ₃χ₁₄`,
`C = ℂ[α₁², β₃², γ₄, δ₃²]`, in Ibukiyama's theorem on `Γ₀(3)` with character `ψ₃` is direct**
(LMFDB `mf.siegel.family.gamma0_3_psi_3`), the field `iSupIndep` of the field `isFreeOverAdjoin` of
`SiegelUpperHalfSpace.IbukiyamaThree.Gamma0ThreePsi3Structure`, by parity as for
`SiegelUpperHalfSpace.IbukiyamaThree.iSupIndep_gamma0Three`. -/
lemma iSupIndep_gamma0ThreePsi3 : iSupIndep fun i ↦
    (Algebra.adjoin ℂ (Set.range ![alpha1 ^ 2, beta3 ^ 2, gamma4, delta3 ^ 2])).toSubmodule.map
      (LinearMap.mulLeft ℂ (![alpha1, beta3, delta3, alpha1 * beta3 * delta3, chi14,
        alpha1 * beta3 * chi14, alpha1 * delta3 * chi14, beta3 * delta3 * chi14] i)) :=
  iSupIndep_of_parity (fun i : Fin 8 ↦ (i : ℕ) < 4)
    ![(1, 0, 0), (0, 1, 0), (0, 0, 1), (1, 1, 1), 0, (1, 1, 0), (1, 0, 1), (0, 1, 1)] (by decide)
    fun i ↦ by fin_cases i <;> simp [parityMonomial, ZMod.val_one]

/-- **Ibukiyama's theorem on `Γ₀(3)` is the equality of `M_*(Γ₀(3))` with the sum
`C ⊕ Cα₁β₃ ⊕ Cα₁δ₃ ⊕ Cβ₃δ₃ ⊕ Cα₁χ₁₄ ⊕ Cβ₃χ₁₄ ⊕ Cδ₃χ₁₄ ⊕ Cα₁β₃δ₃χ₁₄`, `C = ℂ[α₁², β₃², γ₄, δ₃²]`**
(LMFDB `mf.siegel.family.gamma0_3`), the field `iSup_eq` of the field `isFreeOverAdjoin` of
`SiegelUpperHalfSpace.IbukiyamaThree.Gamma0ThreeStructure`: its other fields are proved. -/
lemma gamma0ThreeStructure_iff_iSup_eq : Gamma0ThreeStructure ↔ ⨆ i,
    (Algebra.adjoin ℂ (Set.range ![alpha1 ^ 2, beta3 ^ 2, gamma4, delta3 ^ 2])).toSubmodule.map
      (LinearMap.mulLeft ℂ (![1, alpha1 * beta3, alpha1 * delta3, beta3 * delta3, alpha1 * chi14,
        beta3 * chi14, delta3 * chi14, alpha1 * beta3 * delta3 * chi14] i)) =
          gradedModularForms (Ibukiyama.gamma0 3) :=
  ⟨fun h ↦ h.isFreeOverAdjoin.iSup_eq, fun h ↦ ⟨gamma0ThreeGenerators,
    algebraicIndependent_alpha1_sq_beta3_sq_gamma4_delta3_sq, iSupIndep_gamma0Three, h⟩⟩

/-- **Ibukiyama's theorem on `Γ₀(3)` with character `ψ₃` is the equality of `⊕_k M_k(Γ₀(3), ψ₃)`
with the sum `Cα₁ ⊕ Cβ₃ ⊕ Cδ₃ ⊕ Cα₁β₃δ₃ ⊕ Cχ₁₄ ⊕ Cα₁β₃χ₁₄ ⊕ Cα₁δ₃χ₁₄ ⊕ Cβ₃δ₃χ₁₄`,
`C = ℂ[α₁², β₃², γ₄, δ₃²]`** (LMFDB `mf.siegel.family.gamma0_3_psi_3`), the field `iSup_eq` of the
field `isFreeOverAdjoin` of `SiegelUpperHalfSpace.IbukiyamaThree.Gamma0ThreePsi3Structure`: its
other fields are proved. -/
lemma gamma0ThreePsi3Structure_iff_iSup_eq : Gamma0ThreePsi3Structure ↔ ⨆ i,
    (Algebra.adjoin ℂ (Set.range ![alpha1 ^ 2, beta3 ^ 2, gamma4, delta3 ^ 2])).toSubmodule.map
      (LinearMap.mulLeft ℂ (![alpha1, beta3, delta3, alpha1 * beta3 * delta3, chi14,
        alpha1 * beta3 * chi14, alpha1 * delta3 * chi14, beta3 * delta3 * chi14] i)) =
          gradedModularFormsChar (Ibukiyama.gamma0 3) (psi3Rat (Fin 2)) :=
  ⟨fun h ↦ h.isFreeOverAdjoin.iSup_eq, fun h ↦ ⟨gamma0ThreeGenerators,
    algebraicIndependent_alpha1_sq_beta3_sq_gamma4_delta3_sq, iSupIndep_gamma0ThreePsi3, h⟩⟩

private lemma psi3Rat_mul_self : psi3Rat (Fin 2) * psi3Rat (Fin 2) = 1 :=
  mul_eq_right.mp ((pow_three' _).symm.trans (psi3Rat_pow_three _))

private lemma alpha1_mem_gradedModularFormsChar :
    alpha1 ∈ gradedModularFormsChar (Ibukiyama.gamma0 3) (psi3Rat (Fin 2)) :=
  Submodule.mem_iSup_of_mem 1 alpha1_mem_modularForms

private lemma beta3_mem_gradedModularFormsChar :
    beta3 ∈ gradedModularFormsChar (Ibukiyama.gamma0 3) (psi3Rat (Fin 2)) :=
  Submodule.mem_iSup_of_mem 3 beta3_mem_modularForms

private lemma delta3_mem_gradedModularFormsChar :
    delta3 ∈ gradedModularFormsChar (Ibukiyama.gamma0 3) (psi3Rat (Fin 2)) :=
  Submodule.mem_iSup_of_mem 3 delta3_mem_modularForms

private lemma chi14_mem_gradedModularFormsChar :
    chi14 ∈ gradedModularFormsChar (Ibukiyama.gamma0 3) (psi3Rat (Fin 2)) :=
  Submodule.mem_iSup_of_mem 14 chi14_mem_cuspForms.1

private lemma mul_mem_one_of_psi3
    (hf : f ∈ gradedModularFormsChar (Ibukiyama.gamma0 3) (psi3Rat (Fin 2)))
    (hg : g ∈ gradedModularFormsChar (Ibukiyama.gamma0 3) (psi3Rat (Fin 2))) :
    f * g ∈ gradedModularFormsChar (Ibukiyama.gamma0 3) 1 :=
  mul_mem_gradedModularFormsChar psi3Rat_mul_self hf hg

private lemma mul_mem_psi3_of_one (hf : f ∈ gradedModularFormsChar (Ibukiyama.gamma0 3) 1)
    (hg : g ∈ gradedModularFormsChar (Ibukiyama.gamma0 3) (psi3Rat (Fin 2))) :
    f * g ∈ gradedModularFormsChar (Ibukiyama.gamma0 3) (psi3Rat (Fin 2)) :=
  mul_mem_gradedModularFormsChar (one_mul (psi3Rat (Fin 2))) hf hg

private lemma range_subset_gradedModularFormsChar :
    Set.range ![alpha1 ^ 2, beta3 ^ 2, gamma4, delta3 ^ 2] ⊆
      gradedModularFormsChar (Ibukiyama.gamma0 3) 1 :=
  Set.range_subset_iff.mpr fun j ↦ by
    fin_cases j
    · exact sq alpha1 ▸ mul_mem_one_of_psi3 alpha1_mem_gradedModularFormsChar
        alpha1_mem_gradedModularFormsChar
    · exact sq beta3 ▸ mul_mem_one_of_psi3 beta3_mem_gradedModularFormsChar
        beta3_mem_gradedModularFormsChar
    · exact Submodule.mem_iSup_of_mem 4 gamma4_mem_cuspForms.1
    · exact sq delta3 ▸ mul_mem_one_of_psi3 delta3_mem_gradedModularFormsChar
        delta3_mem_gradedModularFormsChar

/-- **`C + Cα₁β₃ + Cα₁δ₃ + Cβ₃δ₃ + Cα₁χ₁₄ + Cβ₃χ₁₄ + Cδ₃χ₁₄ + Cα₁β₃δ₃χ₁₄ ⊆ M_*(Γ₀(3))`**,
`C = ℂ[α₁², β₃², γ₄, δ₃²]` (LMFDB `mf.siegel.family.gamma0_3`): the products have the trivial
character, as `ψ₃² = 1`. -/
lemma iSup_le_gradedModularForms : ⨆ i,
    (Algebra.adjoin ℂ (Set.range ![alpha1 ^ 2, beta3 ^ 2, gamma4, delta3 ^ 2])).toSubmodule.map
      (LinearMap.mulLeft ℂ (![1, alpha1 * beta3, alpha1 * delta3, beta3 * delta3, alpha1 * chi14,
        beta3 * chi14, delta3 * chi14, alpha1 * beta3 * delta3 * chi14] i)) ≤
          gradedModularForms (Ibukiyama.gamma0 3) :=
  iSup_le_of_mem range_subset_gradedModularFormsChar fun i ↦ by
    fin_cases i
    · exact one_mem_gradedModularFormsChar
    · exact mul_mem_one_of_psi3 alpha1_mem_gradedModularFormsChar beta3_mem_gradedModularFormsChar
    · exact mul_mem_one_of_psi3 alpha1_mem_gradedModularFormsChar delta3_mem_gradedModularFormsChar
    · exact mul_mem_one_of_psi3 beta3_mem_gradedModularFormsChar delta3_mem_gradedModularFormsChar
    · exact mul_mem_one_of_psi3 alpha1_mem_gradedModularFormsChar chi14_mem_gradedModularFormsChar
    · exact mul_mem_one_of_psi3 beta3_mem_gradedModularFormsChar chi14_mem_gradedModularFormsChar
    · exact mul_mem_one_of_psi3 delta3_mem_gradedModularFormsChar chi14_mem_gradedModularFormsChar
    · exact mul_mem_one_of_psi3 (mul_mem_psi3_of_one (mul_mem_one_of_psi3
        alpha1_mem_gradedModularFormsChar beta3_mem_gradedModularFormsChar)
          delta3_mem_gradedModularFormsChar) chi14_mem_gradedModularFormsChar

/-- **`Cα₁ + Cβ₃ + Cδ₃ + Cα₁β₃δ₃ + Cχ₁₄ + Cα₁β₃χ₁₄ + Cα₁δ₃χ₁₄ + Cβ₃δ₃χ₁₄ ⊆ ⊕_k M_k(Γ₀(3), ψ₃)`**,
`C = ℂ[α₁², β₃², γ₄, δ₃²]` (LMFDB `mf.siegel.family.gamma0_3_psi_3`): the products have the
character `ψ₃`, as `ψ₃² = 1`. -/
lemma iSup_le_gradedModularFormsChar : ⨆ i,
    (Algebra.adjoin ℂ (Set.range ![alpha1 ^ 2, beta3 ^ 2, gamma4, delta3 ^ 2])).toSubmodule.map
      (LinearMap.mulLeft ℂ (![alpha1, beta3, delta3, alpha1 * beta3 * delta3, chi14,
        alpha1 * beta3 * chi14, alpha1 * delta3 * chi14, beta3 * delta3 * chi14] i)) ≤
          gradedModularFormsChar (Ibukiyama.gamma0 3) (psi3Rat (Fin 2)) :=
  iSup_le_of_mem range_subset_gradedModularFormsChar fun i ↦ by
    fin_cases i
    · exact alpha1_mem_gradedModularFormsChar
    · exact beta3_mem_gradedModularFormsChar
    · exact delta3_mem_gradedModularFormsChar
    · exact mul_mem_psi3_of_one (mul_mem_one_of_psi3 alpha1_mem_gradedModularFormsChar
        beta3_mem_gradedModularFormsChar) delta3_mem_gradedModularFormsChar
    · exact chi14_mem_gradedModularFormsChar
    · exact mul_mem_psi3_of_one (mul_mem_one_of_psi3 alpha1_mem_gradedModularFormsChar
        beta3_mem_gradedModularFormsChar) chi14_mem_gradedModularFormsChar
    · exact mul_mem_psi3_of_one (mul_mem_one_of_psi3 alpha1_mem_gradedModularFormsChar
        delta3_mem_gradedModularFormsChar) chi14_mem_gradedModularFormsChar
    · exact mul_mem_psi3_of_one (mul_mem_one_of_psi3 beta3_mem_gradedModularFormsChar
        delta3_mem_gradedModularFormsChar) chi14_mem_gradedModularFormsChar

/-- **Ibukiyama's theorem on `Γ₀(3)` is the inclusion of `M_*(Γ₀(3))` in the sum
`C + Cα₁β₃ + Cα₁δ₃ + Cβ₃δ₃ + Cα₁χ₁₄ + Cβ₃χ₁₄ + Cδ₃χ₁₄ + Cα₁β₃δ₃χ₁₄`, `C = ℂ[α₁², β₃², γ₄, δ₃²]`**
(LMFDB `mf.siegel.family.gamma0_3`). -/
lemma gamma0ThreeStructure_iff_le_iSup : Gamma0ThreeStructure ↔
    gradedModularForms (Ibukiyama.gamma0 3) ≤ ⨆ i,
      (Algebra.adjoin ℂ (Set.range ![alpha1 ^ 2, beta3 ^ 2, gamma4, delta3 ^ 2])).toSubmodule.map
        (LinearMap.mulLeft ℂ (![1, alpha1 * beta3, alpha1 * delta3, beta3 * delta3, alpha1 * chi14,
          beta3 * chi14, delta3 * chi14, alpha1 * beta3 * delta3 * chi14] i)) :=
  gamma0ThreeStructure_iff_iSup_eq.trans iSup_le_gradedModularForms.ge_iff_eq.symm

/-- **Ibukiyama's theorem on `Γ₀(3)` with character `ψ₃` is the inclusion of `⊕_k M_k(Γ₀(3), ψ₃)`
in the sum `Cα₁ + Cβ₃ + Cδ₃ + Cα₁β₃δ₃ + Cχ₁₄ + Cα₁β₃χ₁₄ + Cα₁δ₃χ₁₄ + Cβ₃δ₃χ₁₄`,
`C = ℂ[α₁², β₃², γ₄, δ₃²]`** (LMFDB `mf.siegel.family.gamma0_3_psi_3`). -/
lemma gamma0ThreePsi3Structure_iff_le_iSup : Gamma0ThreePsi3Structure ↔
    gradedModularFormsChar (Ibukiyama.gamma0 3) (psi3Rat (Fin 2)) ≤ ⨆ i,
      (Algebra.adjoin ℂ (Set.range ![alpha1 ^ 2, beta3 ^ 2, gamma4, delta3 ^ 2])).toSubmodule.map
        (LinearMap.mulLeft ℂ (![alpha1, beta3, delta3, alpha1 * beta3 * delta3, chi14,
          alpha1 * beta3 * chi14, alpha1 * delta3 * chi14, beta3 * delta3 * chi14] i)) :=
  gamma0ThreePsi3Structure_iff_iSup_eq.trans iSup_le_gradedModularFormsChar.ge_iff_eq.symm

end IbukiyamaThree

end SiegelUpperHalfSpace
