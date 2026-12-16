import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Bianchi.WhittakerUniqueWeightZero

/-!
# The Fourier–Bessel expansion of Bianchi modular forms of every weight

Let `F` be a Bianchi modular form of weight `k` and level `Γ`. Its Fourier modes `ψ(μx) φ_μ(y)`
(`bianchiFourierCoeff`, `ψ(z) = e^{2πi(z + z̄)}`) over a lattice of translations fixing `∞` are
harmonic and of moderate growth, so for `μ ≠ 0` they are multiples of the Fourier–Bessel functions
`y W_k(u, 4π|μ|y) ψ(μx)` (`bianchiWhittakerFunction`), now in every weight, weight `0` included
(`IsBianchiHarmonic.bianchiFourierMode_eq_smul_bianchiWhittakerFunction`). So the expansions of
`LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Bianchi.FourierCoefficient` and
`LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Bianchi.FourierInversion` hold without the
hypothesis `k ≥ 1`: for `K` imaginary quadratic and `Γ` containing the unipotent matrices
`(1, a; 0, 1)`, `a ∈ 𝒪_K`, a form is its constant term plus a series of Fourier–Bessel functions
over the dual lattice of `σ(𝒪_K)`, and a cusp form has the Fourier–Bessel expansion
`F(x,y) = ∑_{0 ≠ α ∈ 𝒪_K} c(α) y W_k(u, 4π|μ|y) ψ(μx)`, `μ = σ(α) / δ`, for every square root `δ` of
the discriminant.

In weight `0` this reads: the constant term of `F` is `c₁ y + c₂ y log y`, and
`F(x,y) = c₁ y + c₂ y log y + ∑_{ν ≠ 0} c_ν y K₀(4π|ν|y) ψ(νx)`.

## Main results

* `HyperbolicThreeSpace.IsBianchiModularForm.bianchiFourierMode_bianchiFourierCoeff_eq_smul`: the
  Fourier modes of a Bianchi modular form of any weight are Fourier–Bessel functions.
* `HyperbolicThreeSpace.IsBianchiModularForm.bianchiFourierCoeff_zero_eq_mul_add_mul_log`: the
  constant term of a Bianchi modular form of weight `0` is `c₁ y + c₂ y log y`.
* `HyperbolicThreeSpace.IsBianchiModularForm.hasSum_ite_smul_bianchiWhittakerFunction`: a Bianchi
  modular form of any weight is its constant term plus a series of Fourier–Bessel functions.
* `HyperbolicThreeSpace.IsBianchiModularForm.hasSum_ite_besselK_zero`: the Fourier–Bessel expansion
  of a Bianchi modular form of weight `0`.
* `HyperbolicThreeSpace.IsBianchiModularForm.hasBianchiWhittakerExpansion_bianchiFourierCoeff`: the
  Fourier–Bessel expansion of a Bianchi modular form of any weight whose Fourier series converges to
  it without constant term.
* `HyperbolicThreeSpace.IsBianchiModularForm.hasBianchiWhittakerExpansion_integralLatticeBasis`: the
  same over the lattice `σ(𝒪_K)` of a quadratic field.
* `HyperbolicThreeSpace.IsBianchiCuspidal.hasBianchiWhittakerExpansion_bianchiFourierCoeff`: every
  Bianchi cusp form of any weight has the Fourier–Bessel expansion.
-/

open Bornology Complex MeasureTheory Module NumberField Set

open scoped ComplexConjugate Real

namespace HyperbolicThreeSpace

variable {K : Type*} [Field K] {σ : K →+* ℂ} {Γ : Subgroup (GL (Fin 2) (𝓞 K))} {k : ℕ}
  {F : HyperbolicThreeSpace → Fin (k + 1) → ℂ} {G : HyperbolicThreeSpace → Fin 1 → ℂ}
  {Λ : AddSubgroup ℂ} [Countable Λ] {P : Set ℂ} {μ δ : ℂ} {x : K} {y : ℝ}

/-- **The Fourier modes of a Bianchi modular form are Fourier–Bessel functions, in every weight**
(LMFDB `mf.bianchi`, `mf.bianchi.spaces`): for a Bianchi modular form `F` of weight `k` and level
`Γ`, a countable subgroup `Λ` of the translations fixing `∞` with a bounded fundamental domain `P`
and a frequency `μ ≠ 0` with `ψ(μλ) = 1` on `Λ`, the Fourier mode `ψ(μx) φ_μ(y)` of `F` is
`φ_μ(1)₀ / W_k(u, 4π|μ|)₀` times `y W_k(u, 4π|μ|y) ψ(μx)`. In weight `0` this is
`φ_μ(1) / K₀(4π|μ|) · y K₀(4π|μ|y) ψ(μx)`. -/
lemma IsBianchiModularForm.bianchiFourierMode_bianchiFourierCoeff_eq_smul
    (hF : IsBianchiModularForm σ Γ k F) (hΛ : Λ ≤ cuspTranslations σ Γ 1) (hμ₀ : μ ≠ 0)
    (hP : IsAddFundamentalDomain Λ P) (hPb : IsBounded P)
    (hμ : ∀ l ∈ Λ, cexp (2 * π * I * (μ * l + conj (μ * l))) = 1) :
    bianchiFourierMode μ (bianchiFourierCoeff P μ F) =
      (bianchiFourierCoeff P μ F 1 0 / bianchiWhittakerVector k (μ / ‖μ‖) (4 * π * ‖μ‖) 0) •
        bianchiWhittakerFunction μ k := by
  rcases hF.growth.exists_norm_le with ⟨C, n, hC⟩
  exact (isBianchiHarmonic_bianchiFourierMode_bianchiFourierCoeff Λ hF.analyticAt hF.harmonic hP hPb
    (fun _ hl ↦ hF.invariant.extend_add_eq (hΛ hl))
      hμ).bianchiFourierMode_eq_smul_bianchiWhittakerFunction hμ₀
    (by exact_mod_cast contDiffOn_bianchiFourierCoeff hF.analyticAt hPb 2)
    ⟨C, n, fun y hy ↦ norm_bianchiFourierCoeff_le hPb hC hy⟩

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
`F(x,y) = φ₀(y) + ∑_{ν ≠ 0} (φ_ν(1)₀ / W_k(u, 4π|ν|)₀) y W_k(u, 4π|ν|y) ψ(νx)`, `u = ν / |ν|`, over
the frequencies `ν` dual to `σ(𝒪_K)`, the series converging absolutely:
`IsBianchiModularForm.hasSum_ite_bianchiWhittakerFunction` without `k ≥ 1`. -/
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
  · exact (congrFun (hF.bianchiFourierMode_bianchiFourierCoeff_eq_smul
      (span_integralLatticeBasis_le_cuspTranslations hK hx hΓ) hν
      (ZSpan.isAddFundamentalDomain' _ volume) (ZSpan.fundamentalDomain_isBounded _) ν.2) z).symm

variable [NumberField K] in
/-- **The Fourier–Bessel expansion of a Bianchi modular form of weight `0`** (LMFDB `mf.bianchi`):
let `K` be a quadratic field embedded in `ℂ` by `σ` with `σ(K) ⊄ ℝ`, `Γ` a level containing the
unipotent matrices `(1, a; 0, 1)`, `a ∈ 𝒪_K` (such as `Γ₀(𝔑)`), and `G` a Bianchi modular form of
weight `0` and level `Γ`. Then `G(x,y) = c₁ y + c₂ y log y + ∑_{ν ≠ 0} c_ν y K₀(4π|ν|y) ψ(νx)`, over
the frequencies `ν` dual to `σ(𝒪_K)`, the series converging absolutely, with `c₁ = φ₀(1)`,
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

variable [NumberField K] in
/-- **The Fourier–Bessel expansion of a Bianchi modular form, in every weight** (LMFDB `mf.bianchi`,
`mf.bianchi.spaces`): let `F` be a Bianchi modular form of weight `k` and level `Γ` over a number
field `K` embedded in `ℂ` by `σ`, `Λ` a countable subgroup of the translations fixing `∞` with a
bounded fundamental domain `P`, and `δ` with `|δ| = √|Δ|` such that the frequencies `σ(α) / δ`,
`α ∈ 𝒪_K`, are dual to `Λ`. If the Fourier series `∑_{α ≠ 0} ψ(μx) φ_μ(y)`, `μ = σ(α) / δ`,
converges to `F`, then `F` has the Fourier–Bessel expansion of weight `k`
(`HasBianchiWhittakerExpansion`) with `c(α) = φ_μ(1)₀ / W_k(u, 4π|μ|)₀`:
`IsBianchiModularForm.hasBianchiWhittakerExpansion` without `k ≥ 1`. -/
lemma IsBianchiModularForm.hasBianchiWhittakerExpansion_bianchiFourierCoeff
    (hF : IsBianchiModularForm σ Γ k F) (hΛ : Λ ≤ cuspTranslations σ Γ 1)
    (hδ : ‖δ‖ = √|(discr K : ℝ)|) (hP : IsAddFundamentalDomain Λ P) (hPb : IsBounded P)
    (hdual : ∀ α : 𝓞 K, ∀ l ∈ Λ, cexp (2 * π * I * (σ α / δ * l + conj (σ α / δ * l))) = 1)
    (hsum : ∀ z : HyperbolicThreeSpace, HasSum (fun α : {α : 𝓞 K // α ≠ 0} ↦
      bianchiFourierMode (σ α.1 / δ) (bianchiFourierCoeff P (σ α.1 / δ) F) z) (F z)) :
    HasBianchiWhittakerExpansion σ δ k (extend F) fun α ↦ bianchiFourierCoeff P (σ α / δ) F 1 0 /
      bianchiWhittakerVector k (σ α / δ / ‖σ α / δ‖) (4 * π * ‖σ α / δ‖) 0 := by
  intro p hp
  have he (α : {α : 𝓞 K // α ≠ 0}) : bianchiFourierMode (σ α.1 / δ)
      (bianchiFourierCoeff P (σ α.1 / δ) F) (.mk (WithLp.toLp 2 p) hp) =
        bianchiWhittakerTerm σ δ k (fun α ↦ bianchiFourierCoeff P (σ α / δ) F 1 0 /
          bianchiWhittakerVector k (σ α / δ / ‖σ α / δ‖) (4 * π * ‖σ α / δ‖) 0) p α := by
    refine ((isBianchiHarmonic_bianchiFourierMode_bianchiFourierCoeff Λ hF.analyticAt hF.harmonic hP
      hPb (fun _ hl ↦ hF.invariant.extend_add_eq (hΛ hl))
        (hdual α)).bianchiFourierMode_eq_bianchiWhittakerTerm hδ α.2
      (by exact_mod_cast contDiffOn_bianchiFourierCoeff hF.analyticAt hPb 2)
      (hF.growth.exists_norm_le.imp fun _ ↦ Exists.imp fun _ hC _ hy ↦
        norm_bianchiFourierCoeff_le hPb hC hy) _).trans ?_
    unfold bianchiWhittakerTerm
    rfl
  rw [extend, dite_eq_left hp]
  simpa [he] using hsum (.mk (WithLp.toLp 2 p) hp)

variable [NumberField K] in
lemma cexp_eq_one_of_mem_span_integralLatticeBasis (hK : finrank ℚ K = 2) (hx : (σ x).im ≠ 0)
    (hδ : δ ^ 2 = discr K) (α : 𝓞 K) {l : ℂ}
    (hl : l ∈ Submodule.span ℤ (range (integralLatticeBasis σ hK hx))) :
    cexp (2 * π * I * (σ α / δ * l + conj (σ α / δ * l))) = 1 := by
  have hl' : l ∈ bianchiScaledLattice σ 1 := toAddSubgroup_span_integralLatticeBasis hK hx ▸ hl
  rcases mem_bianchiScaledLattice.mp hl' with ⟨a, rfl⟩
  have e : σ (α : K) / δ * σ (1 * (a : K)) = σ ((α * a : 𝓞 K) : K) / δ := by
    simp
    ring1
  rw [e]
  exact cexp_two_pi_mul_eq_one hK hx hδ _

variable [NumberField K] in
/-- The bijection `α ↦ σ(α) / δ` from the nonzero integers of a quadratic field `K` onto the nonzero
frequencies dual to `σ(𝒪_K)`, for `δ² = Δ`. -/
private noncomputable def nonzeroDualEquiv (hK : finrank ℚ K = 2) (hx : (σ x).im ≠ 0)
    (hδ : δ ^ 2 = discr K) : {α : 𝓞 K // α ≠ 0} ≃ {ν : ℂ // ν ≠ 0 ∧
      ∀ l ∈ Submodule.span ℤ (range (integralLatticeBasis σ hK hx)),
        cexp (2 * π * I * (ν * l + conj (ν * l))) = 1} :=
  haveI hδ₀ : δ ≠ 0 := ne_zero_of_sq_eq_discr K hδ
  Equiv.ofBijective (fun α ↦ ⟨σ α.1 / δ, div_ne_zero ((map_ne_zero σ).mpr
    (RingOfIntegers.coe_ne_zero_iff.mpr α.2)) hδ₀,
      fun _ ↦ cexp_eq_one_of_mem_span_integralLatticeBasis hK hx hδ α.1⟩)
    ⟨fun α β h ↦ Subtype.ext <| RingOfIntegers.coe_injective <| σ.injective <|
      (div_left_inj₀ hδ₀).mp (congrArg Subtype.val h), fun ν ↦ by
      have hν (z : 𝓞 K) : ∃ n : ℤ, ν.1 * σ z + conj (ν.1 * σ z) = n := by
        rcases exp_eq_one_iff.mp (ν.2.2 _ (map_mem_span_integralLatticeBasis hK hx z)) with ⟨n, hn⟩
        refine ⟨n, mul_left_cancel₀ two_pi_I_ne_zero ?_⟩
        rw [hn]
        ring1
      rcases exists_div_eq_of_dual σ hK hx hδ hν with ⟨α, hα⟩
      refine ⟨⟨α, fun h ↦ ν.2.1 ?_⟩, Subtype.ext hα⟩
      rw [← hα, h]
      simp⟩

variable [NumberField K] in
/-- **The Fourier–Bessel expansion of a Bianchi modular form over a quadratic field, in every
weight** (LMFDB `mf.bianchi`, `mf.bianchi.spaces`): let `K` be a quadratic field embedded in `ℂ` by
`σ` with `σ(K) ⊄ ℝ`, `Γ` a level containing the unipotent matrices `(1, a; 0, 1)`, `a ∈ 𝒪_K`, `F` a
Bianchi modular form of weight `k` and level `Γ`, and `δ` a square root of the discriminant. If the
Fourier series `∑_{ν ≠ 0} ψ(νx) φ_ν(y)` of `F` over the nonzero points `ν` of the dual lattice of
`σ(𝒪_K)` converges to `F`, then `F` has the Fourier–Bessel expansion of weight `k` with
`c(α) = φ_μ(1)₀ / W_k(u, 4π|μ|)₀`, `μ = σ(α) / δ`:
`IsBianchiModularForm.hasBianchiWhittakerExpansion_of_finrank_eq_two` without `k ≥ 1`. -/
lemma IsBianchiModularForm.hasBianchiWhittakerExpansion_integralLatticeBasis
    (hF : IsBianchiModularForm σ Γ k F) (hK : finrank ℚ K = 2) (hx : (σ x).im ≠ 0)
    (hΓ : ∀ a : 𝓞 K, ∃ γ ∈ Γ, (γ : Matrix (Fin 2) (Fin 2) (𝓞 K)) = !![1, a; 0, 1])
    (hδ : δ ^ 2 = discr K)
    (hsum : ∀ z : HyperbolicThreeSpace, HasSum (fun ν : {ν : ℂ // ν ≠ 0 ∧
      ∀ l ∈ Submodule.span ℤ (range (integralLatticeBasis σ hK hx)),
        cexp (2 * π * I * (ν * l + conj (ν * l))) = 1} ↦ bianchiFourierMode ν.1
      (bianchiFourierCoeff (ZSpan.fundamentalDomain (integralLatticeBasis σ hK hx)) ν.1 F) z)
        (F z)) : HasBianchiWhittakerExpansion σ δ k (extend F) fun α ↦
    bianchiFourierCoeff (ZSpan.fundamentalDomain (integralLatticeBasis σ hK hx)) (σ α / δ) F 1 0 /
      bianchiWhittakerVector k (σ α / δ / ‖σ α / δ‖) (4 * π * ‖σ α / δ‖) 0 := by
  have : Countable (Submodule.span ℤ (range (integralLatticeBasis σ hK hx))).toAddSubgroup :=
    inferInstanceAs (Countable (Submodule.span ℤ (range (integralLatticeBasis σ hK hx))))
  exact hF.hasBianchiWhittakerExpansion_bianchiFourierCoeff
    (span_integralLatticeBasis_le_cuspTranslations hK hx hΓ) (norm_eq_sqrt_of_sq_eq_discr hδ)
    (ZSpan.isAddFundamentalDomain' _ _) (ZSpan.fundamentalDomain_isBounded _)
    (fun α _ ↦ cexp_eq_one_of_mem_span_integralLatticeBasis hK hx hδ α) fun z ↦
      (nonzeroDualEquiv hK hx hδ).hasSum_iff.mpr (hsum z)

variable [NumberField K] in
private lemma cuspTranslations_le_span_integralLatticeBasis (hK : finrank ℚ K = 2)
    (hx : (σ x).im ≠ 0) : cuspTranslations σ Γ 1 ≤
      (Submodule.span ℤ (range (integralLatticeBasis σ hK hx))).toAddSubgroup := by
  rw [cuspTranslations, AddSubgroup.closure_le]
  rintro _ ⟨a, ⟨γ, -, he⟩, rfl⟩
  have ha : a = algebraMap (𝓞 K) K ((γ : Matrix (Fin 2) (Fin 2) (𝓞 K)) 0 1) := by
    simpa using (congrFun (congrFun he 0) 1).symm
  rw [ha]
  exact map_mem_span_integralLatticeBasis hK hx _

variable [NumberField K] in
/-- **The Fourier–Bessel expansion of a Bianchi cusp form, in every weight** (LMFDB `mf.bianchi`,
`mf.bianchi.spaces`): let `K` be a quadratic field embedded in `ℂ` by `σ` with `σ(K) ⊄ ℝ`, `Γ` a
level containing the unipotent matrices `(1, a; 0, 1)`, `a ∈ 𝒪_K` (such as `Γ₀(𝔑)`), `δ` a square
root of the discriminant `Δ` of `K` and `F` a Bianchi cusp form of weight `k` and level `Γ`. Then
`F` has the Fourier–Bessel expansion of weight `k` (`HasBianchiWhittakerExpansion`)
`F(x,y) = ∑_{0 ≠ α ∈ 𝒪_K} c(α) y W_k(u, 4π|μ|y) ψ(μx)`, `μ = σ(α) / δ`, with
`c(α) = φ_μ(1)₀ / W_k(u, 4π|μ|)₀`, the Fourier coefficients `φ_μ` being taken over the fundamental
parallelogram of `σ(𝒪_K)`: `IsBianchiCuspidal.hasBianchiWhittakerExpansion` without `k ≥ 1`. In
weight `0`, `F(x,y) = ∑_{α ≠ 0} c(α) y K₀(4π|μ|y) ψ(μx)`. -/
lemma IsBianchiCuspidal.hasBianchiWhittakerExpansion_bianchiFourierCoeff (hK : finrank ℚ K = 2)
    (hx : (σ x).im ≠ 0) (hc : IsBianchiCuspidal σ Γ k F) (hF : IsBianchiModularForm σ Γ k F)
    (hΓ : ∀ a : 𝓞 K, ∃ γ ∈ Γ, (γ : Matrix (Fin 2) (Fin 2) (𝓞 K)) = !![1, a; 0, 1])
    (hδ : δ ^ 2 = discr K) : HasBianchiWhittakerExpansion σ δ k (extend F) fun α ↦
      bianchiFourierCoeff (ZSpan.fundamentalDomain (integralLatticeBasis σ hK hx)) (σ α / δ) F 1 0 /
        bianchiWhittakerVector k (σ α / δ / ‖σ α / δ‖) (4 * π * ‖σ α / δ‖) 0 := by
  have hT : cuspTranslations σ Γ 1 =
      (Submodule.span ℤ (range (integralLatticeBasis σ hK hx))).toAddSubgroup :=
    le_antisymm (cuspTranslations_le_span_integralLatticeBasis hK hx)
      (span_integralLatticeBasis_le_cuspTranslations hK hx hΓ)
  have hP : IsAddFundamentalDomain (cuspTranslations σ Γ 1)
      (ZSpan.fundamentalDomain (integralLatticeBasis σ hK hx)) :=
    hT ▸ ZSpan.isAddFundamentalDomain' _ _
  refine hF.hasBianchiWhittakerExpansion_integralLatticeBasis hK hx hΓ hδ fun z ↦ ?_
  let m : ℂ → Fin (k + 1) → ℂ := fun ν ↦ bianchiFourierMode ν
    (bianchiFourierCoeff (ZSpan.fundamentalDomain (integralLatticeBasis σ hK hx)) ν F) z
  have h₀ : m 0 = 0 := by
    simp [m, bianchiFourierMode, hc.bianchiFourierCoeff_zero hP (coords_snd_pos z)]
  exact hasSum_subtype_ne_zero h₀ (hF.hasSum_bianchiFourierMode hK hx z hΓ)

end HyperbolicThreeSpace
