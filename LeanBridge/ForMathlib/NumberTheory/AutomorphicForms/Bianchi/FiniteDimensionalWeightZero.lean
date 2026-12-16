import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Bianchi.CongruenceFiniteDimensional

/-!
# The finite dimension of Bianchi modular forms of every weight

Let `K` be an imaginary quadratic field of class number `1`, embedded in `ℂ` by `σ`. The space
`M_k(Γ)` is finite dimensional for every congruence subgroup `Γ` of `GL₂(𝒪_K)` and every weight `k`,
`0` included (`HyperbolicThreeSpace.finiteDimensional_bianchiModularForms_of_gammaSL_le`): the forms
whose constant terms vanish at finitely many cusps (in weight `0` these terms are
`c₁ y + c₂ y log y`, so this is a finite number of linear conditions) are cuspidal functions, which
form a finite dimensional space by the Sturm bound. So `M_k(Γ₀(𝔑))` is finite dimensional, and so is
`M(Γ, k)` for every congruence subgroup `Γ` of `PSL₂(𝒪_K)`, as LMFDB `mf.bianchi` states.

## Main results

* `HyperbolicThreeSpace.finiteDimensional_bianchiModularForms_gamma0GL`: `M_k(Γ₀(𝔑))` is finite
  dimensional for every weight `k`.
* `Subgroup.IsPSLCongruenceSubgroup.finiteDimensional_bianchiModularForms` (LMFDB `mf.bianchi`):
  `M(Γ, k)` is finite dimensional for every congruence subgroup `Γ` of `PSL₂(𝒪_K)` and every weight
  `k`.

## References

* E. Ghate, *Critical values of the twisted tensor L-function in the imaginary quadratic case*, Duke
  Math. J. 96 (1999), §2.
-/

open HyperbolicThreeSpace Matrix Module NumberField

open scoped MatrixGroups

variable {K : Type*} [Field K] [NumberField K] [IsTotallyComplex K] [IsPrincipalIdealRing (𝓞 K)]
  {σ : K →+* ℂ} {k : ℕ} {𝔑 : Ideal (𝓞 K)}

namespace HyperbolicThreeSpace

/-- **`M_k(Γ₀(𝔑))` is finite dimensional for every weight `k`** (LMFDB `mf.bianchi`,
`mf.bianchi.spaces`), for `K` imaginary quadratic of class number `1` and `𝔑 ≠ 0`, as `Γ₀(𝔑)`
contains the principal congruence subgroup `Γ(𝔑)`. -/
lemma finiteDimensional_bianchiModularForms_gamma0GL (hK : finrank ℚ K = 2) (h𝔑 : 𝔑 ≠ ⊥) :
    FiniteDimensional ℂ (bianchiModularForms σ 𝔑.gamma0GL k) :=
  finiteDimensional_bianchiModularForms_of_gammaSL_le hK h𝔑
    (Subgroup.map_le_iff_le_comap.mpr 𝔑.gammaSL_le_gamma0SL)

end HyperbolicThreeSpace

namespace Subgroup

/-- **`M(Γ, k)` is finite dimensional for every congruence subgroup `Γ` of `PSL₂(𝒪_K)` and every
weight `k`** (LMFDB `mf.bianchi`), for `K` imaginary quadratic of class number `1`, the forms for
`Γ` being those invariant under the matrices of `SL₂(𝒪_K)` whose classes lie in `Γ`. -/
lemma IsPSLCongruenceSubgroup.finiteDimensional_bianchiModularForms {Δ : Subgroup PSL(2, 𝓞 K)}
    (hΔ : Δ.IsPSLCongruenceSubgroup) (hK : finrank ℚ K = 2) : FiniteDimensional ℂ
      (bianchiModularForms σ ((Δ.comap (QuotientGroup.mk' _)).map SpecialLinearGroup.toGL) k) := by
  rcases hΔ with ⟨𝔞, h𝔞, hle⟩
  exact finiteDimensional_bianchiModularForms_of_gammaSL_le hK h𝔞
    (map_mono (map_le_iff_le_comap.mp hle))

end Subgroup
