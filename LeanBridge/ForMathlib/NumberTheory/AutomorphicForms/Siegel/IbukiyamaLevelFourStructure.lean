import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Siegel.DiagonalInduction
import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Siegel.IbukiyamaLevelFourGraded
import LeanBridge.ForMathlib.NumberTheory.ModularForms.EtaQuotientGamma1
import LeanBridge.ForMathlib.NumberTheory.ModularForms.Gamma1TwoGenerators
import LeanBridge.ForMathlib.NumberTheory.ModularForms.QExpansionOrder

/-!
# The structure theorems on `Γ₀(4)`

This file proves the theorem of Hayashida and Ibukiyama on `Γ₀(4)` with the character `ψ₄` (LMFDB
`mf.siegel.family.gamma0_4_psi_4`) and the theorem of Aoki, Hayashida and Ibukiyama on `Γ₀(4)`
(`mf.siegel.family.gamma0_4`), by the induction along the diagonal
(`SiegelUpperHalfSpace.Ibukiyama.DiagonalData.Generators`) at level 4. The first theorem amounts to
the inclusions `⊕_k M_k(Γ₀(4), ψ₄^k) ⊆ ℂ[f₁(2Ω), X, X(2Ω), f₃(2Ω)]` and
`M_*(Γ₀^{ψ₄}(4)) ⊆ ℂ[f₁(2Ω), X, X(2Ω), f₃(2Ω), f₁₁(2Ω)]`
(`SiegelUpperHalfSpace.Ibukiyama.gamma0FourPsiFourStructure_iff_le_and_le`), and it implies the
second.

The elliptic data are the functions `p(τ) = θ₃(2τ)²` and `c(τ) = θ₃(2τ)⁴λ(2τ)/16` on `ℍ`, of weights
1 and 2, and the eta quotient `D = η(τ)⁴ η(2τ)² η(4τ)⁴` of weight 5, which vanishes nowhere on `ℍ`.
As `p ⊗ p` and `c ⊗ c` are the restrictions of `f₁(2Ω)` and `V = (X + 2X(2Ω) - 3f₁(2Ω)²)/384` to the
diagonal, `p` and `c` are modular forms on `Γ₁(4)`; their `q`-expansions have orders 0 and 1, as
`p → 1` and `c(τ)/e^{2πiτ} → 1` at `i∞`, so the monomials in `p` and `c` of weight `w` span the
modular forms of weight `w` on `Γ₁(4)`. The generators are `f₁(2Ω)`, `V`,
`S = (X - 4X(2Ω) + 3f₁(2Ω)²)/48` and `G₃ = f₃(2Ω) + 2f₁(2Ω)³ - f₁(2Ω)X/3 - 8f₁(2Ω)X(2Ω)/3`, of even
type, in the spaces `M_k(Γ₀(4), ψ₄^k)`, and `f₁₁(2Ω)`, of odd type, in the spaces
`M_k(Γ₀(4), ψ₄^{k + 1})`. The coefficient `a` with `f₂(G₃) = a D ⊗ D` is nonzero: otherwise `G₃`,
whose odd Taylor coefficients vanish, would vanish to order 4 along the diagonal, and so be `0` as
its weight is `3 < 2 · 3`. The coefficient `b` with `f₁(f₁₁(2Ω)) = b (D ⊗ D)² t`, where
`t = p² ⊗ c - c ⊗ p²`, is nonzero, as `f₁(f₁₁(2Ω)) ≠ 0`. So every form of weight `k` and character
`ψ₄^k` is a polynomial in `f₁(2Ω)`, `V`, `S`, `G₃`, which generate `ℂ[f₁(2Ω), X, X(2Ω), f₃(2Ω)]`,
every form of weight `k` and character `ψ₄^{k + 1}` is `f₁₁(2Ω)` times one, and a form on
`Γ₀^{ψ₄}(4)` is the sum of one of each kind.

## Main definitions

* `SiegelUpperHalfSpace.Ibukiyama.diagonalDataFour`: the elliptic data of the induction at level 4.
* `SiegelUpperHalfSpace.Ibukiyama.generatorsFour`: Ibukiyama's generators on `Γ₀(4)` along the
  diagonal.

## Main results

* `SiegelUpperHalfSpace.Ibukiyama.iSup_modularForms_psi4_pow_le_adjoin_toSubmodule`:
  `⊕_k M_k(Γ₀(4), ψ₄^k) ⊆ ℂ[f₁(2Ω), X, X(2Ω), f₃(2Ω)]`.
* `SiegelUpperHalfSpace.Ibukiyama.gradedModularForms_gamma0Psi4_le_adjoin_toSubmodule`:
  `M_*(Γ₀^{ψ₄}(4)) ⊆ ℂ[f₁(2Ω), X, X(2Ω), f₃(2Ω), f₁₁(2Ω)]`.
* `SiegelUpperHalfSpace.Ibukiyama.gamma0FourPsiFourStructure`: the theorem of Hayashida and
  Ibukiyama on `Γ₀(4)` with the character `ψ₄`.
* `SiegelUpperHalfSpace.Ibukiyama.gamma0FourStructure`: the theorem of Aoki, Hayashida and Ibukiyama
  on `Γ₀(4)`.

## References

* H. Aoki and T. Ibukiyama, *Simple graded rings of Siegel modular forms, differential operators and
  Borcherds products*, Internat. J. Math. 16 (2005), 249–279.
* T. Ibukiyama and S. Hayashida, RIMS Kôkyûroku 1173 (2000), 98–112.
-/

open CongruenceSubgroup ModularForm SymplecticGroup

namespace SiegelUpperHalfSpace.Ibukiyama

/-- The elliptic data of the induction along the diagonal at level 4: the functions `p(τ) = θ₃(2τ)²`
and `c(τ) = θ₃(2τ)⁴λ(2τ)/16` of weights 1 and 2, the diagonal factors of `f₁(2Ω)` and
`V = (X + 2X(2Ω) - 3f₁(2Ω)²)/384`, whose monomials of weight `w` span the modular forms of weight
`w` on `Γ₁(4)` (their `q`-expansions have orders 0 and 1, and the Sturm bound of weight `w` on
`Γ₀(4)` is `⌊w/2⌋`), and the eta quotient `D = η(τ)⁴ η(2τ)² η(4τ)⁴` of weight 5, which vanishes
nowhere on `ℍ`. -/
noncomputable def diagonalDataFour : DiagonalData 4 where
  wp := 1
  wc := 2
  e := 2
  wG := 3
  p := pFour
  c := cFour
  D := etaQuotientLevelFour
  wp_pos := one_pos
  e_pos := two_pos
  wG_pos := three_pos
  wc_eq := rfl
  mem_span w f := by
    let P : ModularForm (Gamma1 4) 1 := pureFactor isDetModCharacter_psi4Rat
      f1_comp_double_mem_gamma0_four (ν := 0) nofun pFour UpperHalfPlane.I
    let C : ModularForm (Gamma1 4) 2 := pureFactor (isDetModCharacter_psi4Rat.zpow 2)
      X_add_X_comp_double_sub_f1_comp_double_sq_mem_zpow (ν := 0) nofun cFour UpperHalfPlane.I
    have hP : ⇑P = pFour :=
      coe_pureFactor _ _ _ (fun _ _ ↦ taylorCoeff_zero_f1_comp_double) (pFour_ne_zero _)
    have hC : ⇑C = cFour := coe_pureFactor _ _ _
      (fun _ _ ↦ taylorCoeff_zero_X_add_X_comp_double_sub_f1_comp_double_sq) (cFour_ne_zero _)
    rw [← hP, ← hC]
    exact mem_span_pow_mul_pow (by decide) (qExpansion_order_eq_zero_of_tendsto
      (TauCeti.one_mem_strictPeriods_Gamma1_map 4) (hP ▸ tendsto_pFour) one_ne_zero)
      (qExpansion_order_eq_one_of_tendsto (TauCeti.one_mem_strictPeriods_Gamma1_map 4)
        (hC ▸ tendsto_cFour_div_exp) one_ne_zero) (one_dvd 2) (one_dvd w)
      (sturmBoundGamma0_four w).le f
  D_ne_zero := etaQuotientLevelFour_apply_ne_zero
  isBigO_D := isBigO_etaQuotientLevelFour_slash

/-- Ibukiyama's generators on `Γ₀(4)` along the diagonal, with the spaces `M_k(Γ₀(4), ψ₄^k)` and
`M_k(Γ₀(4), ψ₄^{k + 1})` for the forms of even and odd type: `f₁(2Ω)`,
`V = (X + 2X(2Ω) - 3f₁(2Ω)²)/384` and `S = (X - 4X(2Ω) + 3f₁(2Ω)²)/48`, which restrict to `p ⊗ p`,
`c ⊗ c` and `p² ⊗ c + c ⊗ p²` on the diagonal, `G₃ = f₃(2Ω) + 2f₁(2Ω)³ - f₁(2Ω)X/3 - 8f₁(2Ω)X(2Ω)/3`
with `f₀(G₃) = f₁(G₃) = 0` and `f₂(G₃) = a D ⊗ D`, and `f₁₁(2Ω)` with `f₁(f₁₁(2Ω)) = b (D ⊗ D)² t`.
Here `a ≠ 0`, as otherwise `G₃`, whose odd Taylor coefficients vanish, would vanish to order 4, and
so be `0` as its weight is `3 < 2 · 3`; and `b ≠ 0`, as `f₁(f₁₁(2Ω)) ≠ 0`. -/
noncomputable def generatorsFour : diagonalDataFour.Generators
    (fun k : ℤ ↦ modularForms (TauCeti.detPowerRep ℂ 2 k) (gamma0 4) (psi4Rat (Fin 2) ^ k))
    fun k : ℤ ↦ modularForms (TauCeti.detPowerRep ℂ 2 k) (gamma0 4) (psi4Rat (Fin 2) ^ (k + 1)) :=
  haveI hG : ∃ a : ℂ, ∀ τ ω, taylorCoeff (f3 ∘ double + (2 : ℂ) • (f1 ∘ double) ^ 3 +
      (-1 / 3 : ℂ) • (f1 ∘ double * X) + (-8 / 3 : ℂ) • (f1 ∘ double * X ∘ double)) 2 τ ω =
        a * etaQuotientLevelFour τ * etaQuotientLevelFour ω :=
    diagonalDataFour.exists_taylorCoeff_two_eq (isDetModCharacter_psi4Rat.zpow 3)
      f3_comp_double_add_mem_zpow (zpow_reflectionGamma0_mul_neg_one_zpow psi4Rat_reflectionGamma0)
        fun _ _ ↦ taylorCoeff_zero_f3_comp_double_add_eq_zero
  haveI hχ : ∃ b : ℂ, ∀ τ ω, taylorCoeff (f11 ∘ double) 1 τ ω =
      b * (etaQuotientLevelFour τ * etaQuotientLevelFour ω) ^ 2 * diagonalDataFour.anti τ ω :=
    diagonalDataFour.exists_taylorCoeff_one_eq (isDetModCharacter_psi4Rat.zpow (11 + 1))
      f11_comp_double_mem_zpow_add_one
        (zpow_add_one_reflectionGamma0_mul_neg_one_zpow psi4Rat_reflectionGamma0)
  { ψ k := psi4Rat (Fin 2) ^ k
    ψ' k := psi4Rat (Fin 2) ^ (k + 1)
    le_modularForms _ := le_rfl
    le_modularForms' _ := le_rfl
    isDetModCharacter k := isDetModCharacter_psi4Rat.zpow k
    isDetModCharacter' k := isDetModCharacter_psi4Rat.zpow (k + 1)
    mul_mem := mul_mem_modularForms_zpow_add_one
    U := f1 ∘ double
    V := (384⁻¹ : ℂ) • (X + (2 : ℂ) • X ∘ double - (3 : ℂ) • (f1 ∘ double) ^ 2)
    S := (48⁻¹ : ℂ) • (X - (4 : ℂ) • X ∘ double + (3 : ℂ) • (f1 ∘ double) ^ 2)
    G := f3 ∘ double + (2 : ℂ) • (f1 ∘ double) ^ 3 + (-1 / 3 : ℂ) • (f1 ∘ double * X) +
      (-8 / 3 : ℂ) • (f1 ∘ double * X ∘ double)
    χ := f11 ∘ double
    a := hG.choose
    b := hχ.choose
    U_mem := f1_comp_double_mem_zpow
    V_mem := X_add_X_comp_double_sub_f1_comp_double_sq_mem_zpow
    S_mem := X_sub_X_comp_double_add_f1_comp_double_sq_mem_zpow
    G_mem := f3_comp_double_add_mem_zpow
    χ_mem := f11_comp_double_mem_zpow_add_one
    a_ne_zero h := f3_comp_double_add_ne_zero <| diagonalDataFour.eq_zero_of_lt_mul (j := 2)
      (isDetModCharacter_psi4Rat.zpow 3) f3_comp_double_add_mem_zpow (fun i hi τ ω ↦ by
        interval_cases i
        · exact taylorCoeff_zero_f3_comp_double_add_eq_zero
        · exact taylorCoeff_one_f3_comp_double_add_eq_zero
        · rw [hG.choose_spec, h, zero_mul, zero_mul]
        · refine taylorCoeff_eq_zero_of_mem_modularForms f3_comp_double_add_mem_zpow ?_
          rw [zpow_reflectionGamma0_mul_neg_one_zpow psi4Rat_reflectionGamma0]
          norm_num) (by decide)
    b_ne_zero h := by
      rcases exists_taylorCoeff_one_f11_comp_double_ne_zero with ⟨τ, ω, h'⟩
      exact h' (by rw [hχ.choose_spec, h, zero_mul, zero_mul])
    taylorCoeff_zero_U _ _ := taylorCoeff_zero_f1_comp_double
    taylorCoeff_zero_V _ _ := taylorCoeff_zero_X_add_X_comp_double_sub_f1_comp_double_sq
    taylorCoeff_zero_S _ _ := taylorCoeff_zero_X_sub_X_comp_double_add_f1_comp_double_sq
    taylorCoeff_G_of_lt_two i hi τ ω := by
      interval_cases i
      · exact taylorCoeff_zero_f3_comp_double_add_eq_zero
      · exact taylorCoeff_one_f3_comp_double_add_eq_zero
    taylorCoeff_two_G := hG.choose_spec
    taylorCoeff_zero_χ _ _ := taylorCoeff_eq_zero_of_mem_modularForms
      f11_comp_double_mem_zpow_add_one <| by
        rw [zpow_add_one_reflectionGamma0_mul_neg_one_zpow psi4Rat_reflectionGamma0]
        norm_num
    taylorCoeff_one_χ := hχ.choose_spec }

/-- **`⊕_k M_k(Γ₀(4), ψ₄^k) ⊆ ℂ[f₁(2Ω), X, X(2Ω), f₃(2Ω)]`** (LMFDB
`mf.siegel.family.gamma0_4_psi_4`): the forms of weight `k` and character `ψ₄^k` are of even type,
so by the induction along the diagonal they are polynomials in `f₁(2Ω)`, `V`, `S`, `G₃`, which
generate the same ring. -/
lemma iSup_modularForms_psi4_pow_le_adjoin_toSubmodule :
    ⨆ k : ℕ, modularForms (TauCeti.detPowerRep ℂ 2 k) (gamma0 4) (psi4Rat (Fin 2) ^ k) ≤
      (Algebra.adjoin ℂ {f1 ∘ double, X, X ∘ double, f3 ∘ double}).toSubmodule := by
  refine iSup_le fun k _ hF ↦ ?_
  rw [← zpow_natCast (psi4Rat (Fin 2)) k] at hF
  exact adjoin_eq_adjoin_f1_comp_double_X_f3_comp_double ▸ generatorsFour.mem_adjoin_of_even hF
    (zpow_reflectionGamma0_mul_neg_one_zpow psi4Rat_reflectionGamma0)

/-- **`M_*(Γ₀^{ψ₄}(4)) ⊆ ℂ[f₁(2Ω), X, X(2Ω), f₃(2Ω), f₁₁(2Ω)]`** (LMFDB
`mf.siegel.family.gamma0_4_psi_4`): a form of weight `k` on `Γ₀^{ψ₄}(4)` is the sum of forms of
characters `ψ₄^k` and `ψ₄^{k + 1}` on `Γ₀(4)`, the first in `ℂ[f₁(2Ω), X, X(2Ω), f₃(2Ω)]`, and the
second, of odd type, `f₁₁(2Ω)` times an element of that ring by the induction along the diagonal. -/
lemma gradedModularForms_gamma0Psi4_le_adjoin_toSubmodule : gradedModularForms gamma0Psi4 ≤
    (Algebra.adjoin ℂ {f1 ∘ double, X, X ∘ double, f3 ∘ double, f11 ∘ double}).toSubmodule := by
  have h : Algebra.adjoin ℂ {f1 ∘ double, X, X ∘ double, f3 ∘ double} ≤
      Algebra.adjoin ℂ {f1 ∘ double, X, X ∘ double, f3 ∘ double, f11 ∘ double} :=
    Algebra.adjoin_mono (by simp [Set.insert_subset_iff])
  refine iSup_le fun k _ hF ↦ ?_
  rcases Submodule.mem_sup.mp (mem_modularForms_gamma0Psi4_iff.mp hF) with ⟨_, hF₀, F₁, hF₁, rfl⟩
  rw [← zpow_natCast (psi4Rat (Fin 2)) (k + 1), Nat.cast_succ] at hF₁
  have h₁ :
      ∃ H ∈ Algebra.adjoin ℂ {f1 ∘ double, X, X ∘ double, f3 ∘ double}, F₁ = f11 ∘ double * H :=
    adjoin_eq_adjoin_f1_comp_double_X_f3_comp_double ▸ generatorsFour.exists_eq_mul_of_odd hF₁
      (zpow_add_one_reflectionGamma0_mul_neg_one_zpow psi4Rat_reflectionGamma0)
  rcases h₁ with ⟨_, hH, rfl⟩
  rw [Subalgebra.mem_toSubmodule]
  exact add_mem (h (iSup_modularForms_psi4_pow_le_adjoin_toSubmodule
    (Submodule.mem_iSup_of_mem k hF₀))) (mul_mem (Algebra.subset_adjoin (by simp)) (h hH))

/-- **The theorem of Hayashida and Ibukiyama on `Γ₀(4)` with the character `ψ₄`** (LMFDB
`mf.siegel.family.gamma0_4_psi_4`; Ibukiyama and Hayashida, Theorem 2.2; Aoki and Ibukiyama, Theorem
5.1): `f₁(2Ω)`, `X`, `X(2Ω)`, `f₃(2Ω)` are modular forms on `Γ₀(4)` of weights 1, 2, 2, 3 and
characters `ψ₄`, `1`, `1`, `ψ₄`, and `f₁₁(2Ω)` is a cusp form of weight 11; `f₁(2Ω)`, `X`, `X(2Ω)`,
`f₃(2Ω)` are algebraically independent and generate `⊕_k M_k(Γ₀(4), ψ₄^k)`, and with `f₁₁(2Ω)` the
graded ring of modular forms on `Γ₀^{ψ₄}(4) = ker ψ₄`; and with the polynomial ring
`B = ℂ[X, X(2Ω), f₂(2Ω), K(2Ω)]`, `⊕_k M_{2k}(Γ₀(4), ψ₄) = f₁₁(2Ω) f₁(2Ω) B ⊕ f₁₁(2Ω) f₃(2Ω) B`. It
comes down to the two inclusions of the modules of forms in the rings
(`SiegelUpperHalfSpace.Ibukiyama.gamma0FourPsiFourStructure_iff_le_and_le`). -/
lemma gamma0FourPsiFourStructure : Gamma0FourPsiFourStructure :=
  gamma0FourPsiFourStructure_iff_le_and_le.mpr ⟨iSup_modularForms_psi4_pow_le_adjoin_toSubmodule,
    gradedModularForms_gamma0Psi4_le_adjoin_toSubmodule⟩

/-- **The theorem of Aoki, Hayashida and Ibukiyama on `Γ₀(4)`** (LMFDB `mf.siegel.family.gamma0_4`):
`X`, `X(2Ω)`, `f₂(2Ω)`, `K(2Ω)`, `Y(2Ω)` are modular forms on `Γ₀(4)` of weights 2, 2, 2, 6, 4 and
`f₁₁(2Ω)` is a cusp form of weight 11, the forms `X`, `X(2Ω)`, `f₂(2Ω)`, `K(2Ω)` are algebraically
independent, and with `B = ℂ[X, X(2Ω), f₂(2Ω), K(2Ω)]`,
`M_*(Γ₀(4)) = B ⊕ Y(2Ω) B ⊕ f₁₁(2Ω) B ⊕ f₁₁(2Ω) Y(2Ω) B`. It follows from the theorem on `Γ₀(4)`
with the character `ψ₄`
(`SiegelUpperHalfSpace.Ibukiyama.Gamma0FourPsiFourStructure.gamma0FourStructure`). -/
lemma gamma0FourStructure : Gamma0FourStructure :=
  gamma0FourPsiFourStructure.gamma0FourStructure

/-- Multiplication by `f₁₁(2Ω)` is injective on the holomorphic functions on `ℋ₂`: `f₁₁(2Ω) ≠ 0`,
and these functions have no zero divisors. -/
lemma injOn_f11_comp_double_mul : Set.InjOn ((f11 ∘ double) * ·) {F | IsHolomorphic F} :=
  fun _ hF _ hG h ↦ sub_eq_zero.mp <|
    (isHolomorphic_f11.comp_double.eq_zero_or_eq_zero_of_mul_eq_zero (IsHolomorphic.sub hF hG)
      (by rwa [mul_sub, sub_eq_zero])).resolve_left f11_comp_double_ne_zero

end SiegelUpperHalfSpace.Ibukiyama
