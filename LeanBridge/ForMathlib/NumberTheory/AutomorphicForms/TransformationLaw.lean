import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Bianchi.ModularForm
import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Bianchi.SlashAction
import LeanBridge.ForMathlib.NumberTheory.ModularForms.Multiplier.DerivativeLaw

/-!
# The transformation property of modular forms

The LMFDB uses "modular form" (LMFDB `mf`) for functions of five kinds. Each has a group `Γ` acting
on its domain, and a transformation property (LMFDB `mf.transformation_property`) that relates the
value at a point `z` with the value at `γz` for `γ ∈ Γ`. For `γ = (a, b; c, d)`:

* a classical modular form of weight `k ∈ ℤ` and multiplier system `v` satisfies
  `f(γz) = v(γ) (cz + d)^k f(z)` (`ModularForm.apply_smul_of_mem_multiplierSpace`);
* a Maass form of weight `k ∈ ℝ` and multiplier system `v` satisfies
  `f(γz) = v(γ) exp(ik Arg(cz + d)) f(z)` (`UpperHalfPlane.apply_smul_of_mem_maassSpaceOfWeight`);
* a Hilbert modular form of weight `(kᵢ)` satisfies `f(γz) = ∏ᵢ (cᵢzᵢ + dᵢ)^kᵢ det(γᵢ)^(-kᵢ/2) f(z)`
  (`HilbertModularForm.smul_eq`);
* a Bianchi modular form of weight `k` satisfies `F(γz) = Sym^k(J(γ, z)) F(z)`, where `J(γ, z)` is
  the `2 × 2` matrix of the quaternion `cz + d`;
* a Siegel modular form of weight `ρ` and character `ψ` satisfies
  `f((aτ + b)(cτ + d)⁻¹) = ψ(γ) ρ(cτ + d) f(τ)` (`SiegelUpperHalfSpace.modularForms`).

This file proves the law of Bianchi modular forms, whose definition states it through the slash
operator, and the classical law for `Γ = SL(2, ℤ)` in the form in which the LMFDB gives it.

## Main results

* `ModularForm.apply_ofComplex_of_mem_multiplierSpace` (LMFDB `mf.transformation_property`): the law
  of classical modular forms on `SL(2, ℤ)`.
* `HyperbolicThreeSpace.IsBianchiSlashInvariant.apply_smul` (LMFDB `mf.transformation_property`):
  the law of Bianchi modular forms.
-/

open Matrix NumberField SpecialLinearGroup UpperHalfPlane

open scoped MatrixGroups

/-- **The transformation property of classical modular forms** (LMFDB `mf.transformation_property`):
a modular form `f` of weight `k ∈ ℤ` and multiplier system `v` on `SL(2, ℤ)` satisfies
`f((az + b) / (cz + d)) = v(γ) (cz + d)^k f(z)` for all `z ∈ ℍ` and `γ = (a, b; c, d) ∈ SL(2, ℤ)`.
The law for other groups is `ModularForm.apply_smul_of_mem_multiplierSpace`. -/
lemma ModularForm.apply_ofComplex_of_mem_multiplierSpace {k : ℤ} {v : 𝒮ℒ →* Circle} {f : ℍ → ℂ}
    (hf : f ∈ multiplierSpace k v) (γ : SL(2, ℤ)) (z : ℍ) :
    f (ofComplex ((γ 0 0 * z + γ 0 1) / (γ 1 0 * z + γ 1 1))) =
      v ((mapGL ℝ).rangeRestrict γ) * (γ 1 0 * z + γ 1 1) ^ k * f z := by
  have h : ((γ 0 0 * z + γ 0 1) / (γ 1 0 * z + γ 1 1) : ℂ) = ↑(γ • z) := by
    simp [coe_specialLinearGroup_apply]
  rw [h, ofComplex_apply]
  exact apply_smul_of_mem_multiplierSpace ((mapGL ℝ).rangeRestrict γ) z hf

namespace HyperbolicThreeSpace

variable {K : Type*} [Field K] {σ : K →+* ℂ} {Γ : Subgroup (GL (Fin 2) (𝓞 K))} {k : ℕ}
  {F : HyperbolicThreeSpace → Fin (k + 1) → ℂ} {γ : GL (Fin 2) (𝓞 K)} {g : SL(2, ℂ)} {s : ℂ}
  {x : Fin (k + 1) → ℂ} (z : HyperbolicThreeSpace)

lemma bianchiSlash_apply_eq_iff :
    bianchiSlash k g F z = x ↔ F (g • z) = symPowMatrix k (automorphyFactor g z.coords) *ᵥ x := by
  have h : IsUnit (automorphyFactor g z.coords).det := by
    rw [det_automorphyFactor]
    exact (Complex.ofReal_ne_zero.mpr (moebiusDenom_pos g (coords_snd_pos z)).ne').isUnit
  refine ⟨?_, fun hx ↦ ?_⟩
  · rintro rfl
    rw [bianchiSlash, mulVec_mulVec, ← symPowMatrix_mul, mul_nonsing_inv _ h, symPowMatrix_one,
      one_mulVec]
  · rw [bianchiSlash, hx, mulVec_mulVec, ← symPowMatrix_mul, nonsing_inv_mul _ h, symPowMatrix_one,
      one_mulVec]

/-- **The transformation property of Bianchi modular forms** (LMFDB `mf.transformation_property`): a
Bianchi modular form `F : ℋ₃ → ℂ^{k+1}` of weight `k` on a subgroup `Γ` of `GL₂(𝓞_K)` satisfies
`F(γz) = Sym^k(J(γ, z)) F(z)` for all `z = (x, y) ∈ ℋ₃` and `γ ∈ Γ`, where `J(γ, z)` is the matrix
`(cx + d, -cy; c̄y, conj(cx + d))` (`automorphyFactor`). As in `IsBianchiSlashInvariant`, `γ` acts
through a matrix `g = s⁻¹ σ(γ)` of `SL(2, ℂ)`, where `s² = det σ(γ)`. -/
lemma IsBianchiSlashInvariant.apply_smul (hF : IsBianchiSlashInvariant σ Γ k F) (hγ : γ ∈ Γ)
    (hg : (g : Matrix (Fin 2) (Fin 2) ℂ) = s⁻¹ • (γ : Matrix (Fin 2) (Fin 2) (𝓞 K)).map
      (σ.comp (algebraMap (𝓞 K) K))) :
    F (g • z) = symPowMatrix k (automorphyFactor g z.coords) *ᵥ F z :=
  (bianchiSlash_apply_eq_iff z).mp <| congrFun (hF γ hγ g s hg) z

end HyperbolicThreeSpace
