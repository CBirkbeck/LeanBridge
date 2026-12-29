import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Bianchi.FourierInversion

/-!
# The Fourier–Bessel expansion of a Bianchi modular form with its constant term

Let `K` be a quadratic field embedded in `ℂ` by `σ` with `σ(K) ⊄ ℝ`, `Γ` a level containing the
unipotent matrices `(1, a; 0, 1)`, `a ∈ 𝒪_K`, and `F` a Bianchi modular form of weight `k` and level
`Γ`. By Fourier inversion (`IsBianchiModularForm.hasSum_bianchiFourierMode`), and as its Fourier
modes of nonzero frequency are Fourier–Bessel functions
(`IsBianchiModularForm.fourierMode_eq_smul_bianchiWhittakerFunction`), `F` is its constant term plus
a series of Fourier–Bessel functions `y W_k(u, 4π|ν|y) ψ(νx)` over the dual lattice of `σ(𝒪_K)`.

In weight `0` the constant term of `F` is `c₁ y + c₂ y log y`, and
`F(x, y) = c₁ y + c₂ y log y + ∑_{ν ≠ 0} c_ν y K₀(4π|ν|y) ψ(νx)`.

## Main results

* `HyperbolicThreeSpace.IsBianchiModularForm.bianchiFourierCoeff_zero_eq_mul_add_mul_log`: the
  constant term of a Bianchi modular form of weight `0` is `c₁ y + c₂ y log y`.
* `HyperbolicThreeSpace.IsBianchiModularForm.hasSum_ite_smul_bianchiWhittakerFunction`: a Bianchi
  modular form of any weight is its constant term plus a series of Fourier–Bessel functions.
* `HyperbolicThreeSpace.IsBianchiModularForm.hasSum_ite_besselK_zero`: the Fourier–Bessel expansion
  of a Bianchi modular form of weight `0`.
-/

open Bornology Complex MeasureTheory Module NumberField Set

open scoped ComplexConjugate Real

namespace HyperbolicThreeSpace

variable {K : Type*} [Field K] {σ : K →+* ℂ} {Γ : Subgroup (GL (Fin 2) (𝓞 K))} {k : ℕ}
  {F : HyperbolicThreeSpace → Fin (k + 1) → ℂ} {G : HyperbolicThreeSpace → Fin 1 → ℂ}
  {Λ : AddSubgroup ℂ} [Countable Λ] {P : Set ℂ} {x : K} {y : ℝ}

/-- **The constant term of a Bianchi modular form of weight `0` is `c₁ y + c₂ y log y`** (LMFDB
`mf.bianchi`): for a Bianchi modular form `G` of weight `0` and level `Γ` and a countable subgroup
`Λ` of the translations fixing `∞` with a bounded fundamental domain `P`, the constant term `φ₀(y)`
of `G` over `P` (`bianchiFourierCoeff P 0 G`) is `φ₀(1) y + (φ₀'(1) - φ₀(1)) y log y`, as it is a
harmonic Fourier mode of frequency `0` (`IsBianchiHarmonic.apply_zero_eq_mul_add_mul_log`). -/
lemma IsBianchiModularForm.bianchiFourierCoeff_zero_eq_mul_add_mul_log
    (hG : IsBianchiModularForm σ Γ 0 G) (hΛ : Λ ≤ cuspTranslations σ Γ 1)
    (hP : IsAddFundamentalDomain Λ P) (hPb : IsBounded P) (hy : 0 < y) :
    bianchiFourierCoeff P 0 G y 0 = bianchiFourierCoeff P 0 G 1 0 * y +
      (deriv (bianchiFourierCoeff P 0 G) 1 0 - bianchiFourierCoeff P 0 G 1 0) * (y * Real.log y) :=
  (isBianchiHarmonic_bianchiFourierMode_bianchiFourierCoeff Λ hG.analyticAt hG.harmonic hP hPb
    (fun _ hl ↦ hG.invariant.extend_add_eq (hΛ hl)) fun _ _ ↦ by simp).apply_zero_eq_mul_add_mul_log
    (by exact_mod_cast contDiffOn_bianchiFourierCoeff hG.analyticAt hPb 2) hy

variable [NumberField K] in
/-- **The Fourier–Bessel expansion of a Bianchi modular form of any weight, with its constant term**
(LMFDB `mf.bianchi`, `mf.bianchi.spaces`): let `K` be a quadratic field embedded in `ℂ` by `σ` with
`σ(K) ⊄ ℝ`, `Γ` a level containing the unipotent matrices `(1, a; 0, 1)`, `a ∈ 𝒪_K` (such as
`Γ₀(𝔑)`), and `F` a Bianchi modular form of weight `k` and level `Γ`. Then
`F(x, y) = φ₀(y) + ∑_{ν ≠ 0} (φ_ν(1)₀ / W_k(u, 4π|ν|)₀) y W_k(u, 4π|ν|y) ψ(νx)`, `u = ν / |ν|`, over
the frequencies `ν` dual to `σ(𝒪_K)`, the series converging absolutely. -/
lemma IsBianchiModularForm.hasSum_ite_smul_bianchiWhittakerFunction (hK : finrank ℚ K = 2)
    (hx : (σ x).im ≠ 0) (z : HyperbolicThreeSpace) (hF : IsBianchiModularForm σ Γ k F)
    (hΓ : ∀ a : 𝓞 K, ∃ γ ∈ Γ, (γ : Matrix (Fin 2) (Fin 2) (𝓞 K)) = !![1, a; 0, 1]) :
    HasSum (fun ν : {ν : ℂ // ∀ l ∈ Submodule.span ℤ (range (integralLatticeBasis σ hK hx)),
      cexp (2 * π * I * (ν * l + conj (ν * l))) = 1} ↦ if ν.1 = 0 then
      bianchiFourierCoeff (ZSpan.fundamentalDomain (integralLatticeBasis σ hK hx)) 0 F z.coords.2
    else (bianchiFourierCoeff (ZSpan.fundamentalDomain (integralLatticeBasis σ hK hx)) ν.1 F 1 0 /
      bianchiWhittakerVector k (ν.1 / ‖ν.1‖) (4 * π * ‖ν.1‖) 0) •
        bianchiWhittakerFunction ν.1 k z) (F z) := by
  have : Countable (Submodule.span ℤ (range (integralLatticeBasis σ hK hx))).toAddSubgroup :=
    inferInstanceAs (Countable (Submodule.span ℤ (range (integralLatticeBasis σ hK hx))))
  refine (hF.hasSum_bianchiFourierMode hK hx z hΓ).congr_fun fun ν ↦ ?_
  split_ifs with hν
  · simp [bianchiFourierMode, hν]
  · exact (congrFun (hF.fourierMode_eq_smul_bianchiWhittakerFunction _
      (span_integralLatticeBasis_le_cuspTranslations hK hx hΓ) hν
      (ZSpan.isAddFundamentalDomain' _ volume) (ZSpan.fundamentalDomain_isBounded _) ν.2) z).symm

variable [NumberField K] in
/-- **The Fourier–Bessel expansion of a Bianchi modular form of weight `0`** (LMFDB `mf.bianchi`):
let `K` be a quadratic field embedded in `ℂ` by `σ` with `σ(K) ⊄ ℝ`, `Γ` a level containing the
unipotent matrices `(1, a; 0, 1)`, `a ∈ 𝒪_K` (such as `Γ₀(𝔑)`), and `G` a Bianchi modular form of
weight `0` and level `Γ`. Then `G(x, y) = c₁ y + c₂ y log y + ∑_{ν ≠ 0} c_ν y K₀(4π|ν|y) ψ(νx)`,
over the frequencies `ν` dual to `σ(𝒪_K)`, the series converging absolutely, with `c₁ = φ₀(1)`,
`c₂ = φ₀'(1) - φ₀(1)` and `c_ν = φ_ν(1) / K₀(4π|ν|)` for the Fourier coefficients `φ_ν` of `G` over
the fundamental parallelogram `P` of `σ(𝒪_K)`. -/
lemma IsBianchiModularForm.hasSum_ite_besselK_zero (hK : finrank ℚ K = 2) (hx : (σ x).im ≠ 0)
    (z : HyperbolicThreeSpace) (hG : IsBianchiModularForm σ Γ 0 G)
    (hΓ : ∀ a : 𝓞 K, ∃ γ ∈ Γ, (γ : Matrix (Fin 2) (Fin 2) (𝓞 K)) = !![1, a; 0, 1]) :
    letI P : Set ℂ := ZSpan.fundamentalDomain (integralLatticeBasis σ hK hx)
    HasSum (fun ν : {ν : ℂ // ∀ l ∈ Submodule.span ℤ (range (integralLatticeBasis σ hK hx)),
      cexp (2 * π * I * (ν * l + conj (ν * l))) = 1} ↦ if ν.1 = 0 then
      bianchiFourierCoeff P 0 G 1 0 * z.coords.2 +
        (deriv (bianchiFourierCoeff P 0 G) 1 0 - bianchiFourierCoeff P 0 G 1 0) *
          (z.coords.2 * Real.log z.coords.2)
    else bianchiFourierCoeff P ν.1 G 1 0 / besselK 0 (4 * π * ‖ν.1‖) *
      (z.coords.2 * besselK 0 (4 * π * ‖ν.1‖ * z.coords.2)) *
        cexp (2 * π * I * (ν.1 * z.coords.1 + conj (ν.1 * z.coords.1)))) (G z 0) := by
  have : Countable (Submodule.span ℤ (range (integralLatticeBasis σ hK hx))).toAddSubgroup :=
    inferInstanceAs (Countable (Submodule.span ℤ (range (integralLatticeBasis σ hK hx))))
  refine (Pi.hasSum.mp (hG.hasSum_ite_smul_bianchiWhittakerFunction hK hx z hΓ) 0).congr_fun
    fun ν ↦ ?_
  split_ifs with hν
  · exact (hG.bianchiFourierCoeff_zero_eq_mul_add_mul_log
      (span_integralLatticeBasis_le_cuspTranslations hK hx hΓ)
      (ZSpan.isAddFundamentalDomain' _ volume) (ZSpan.fundamentalDomain_isBounded _)
      (coords_snd_pos z)).symm
  · simp [bianchiWhittakerFunction, bianchiWhittakerVector_zero]
    ring1

end HyperbolicThreeSpace
