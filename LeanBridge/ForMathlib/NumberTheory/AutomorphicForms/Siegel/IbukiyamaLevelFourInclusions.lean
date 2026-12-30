import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Siegel.IbukiyamaLevelFourDirectSum
import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Siegel.IbukiyamaPsiFourGenerators

/-!
# The inclusions in the structure theorems on `Γ₀(4)`

With `B = ℂ[X, X(2Ω), f₂(2Ω), K(2Ω)]`, the theorem of Aoki, Hayashida and Ibukiyama gives
`M_*(Γ₀(4)) = B ⊕ Y(2Ω) B ⊕ f₁₁(2Ω) B ⊕ f₁₁(2Ω) Y(2Ω) B` (LMFDB `mf.siegel.family.gamma0_4`), and
the theorem of Hayashida and Ibukiyama on `Γ₀(4)` with the character `ψ₄` gives
`⊕_k M_k(Γ₀(4), ψ₄^k) = ℂ[f₁(2Ω), X, X(2Ω), f₃(2Ω)]`,
`M_*(Γ₀^{ψ₄}(4)) = ℂ[f₁(2Ω), X, X(2Ω), f₃(2Ω), f₁₁(2Ω)]` and
`⊕_k M_{2k}(Γ₀(4), ψ₄) = f₁₁(2Ω) f₁(2Ω) B ⊕ f₁₁(2Ω) f₃(2Ω) B` (`mf.siegel.family.gamma0_4_psi_4`):
these are the statements `SiegelUpperHalfSpace.Ibukiyama.Gamma0FourStructure` and
`SiegelUpperHalfSpace.Ibukiyama.Gamma0FourPsiFourStructure`. This file proves that each sum or ring
on the right lies in the module on the left, as a product of modular forms is a modular form of the
sum of their weights with the product of their characters, and `ψ₄² = 1`. The other parts of the two
statements are proved, the cusp condition for `f₁₁(2Ω)` in `IbukiyamaLevelFourCuspForm.lean`, so
each statement is equivalent to the inclusions of the modules on the left in the right-hand sides;
the equivalences here keep the cusp condition, which `IbukiyamaLevelFourCuspForm.lean` drops. Both
statements are proved in `IbukiyamaLevelFourStructure.lean`.

## Main results

* `SiegelUpperHalfSpace.Ibukiyama.iSup_le_gradedModularForms_gamma0_four`:
  `B + Y(2Ω) B + f₁₁(2Ω) B + f₁₁(2Ω) Y(2Ω) B ⊆ M_*(Γ₀(4))`.
* `SiegelUpperHalfSpace.Ibukiyama.gamma0FourStructure_iff`: the theorem on `Γ₀(4)` is the cusp
  condition for `f₁₁(2Ω)` and the inclusion of `M_*(Γ₀(4))` in the sum.
* `SiegelUpperHalfSpace.Ibukiyama.adjoin_toSubmodule_le_iSup_modularForms_psi4_pow`:
  `ℂ[f₁(2Ω), X, X(2Ω), f₃(2Ω)] ⊆ ⊕_k M_k(Γ₀(4), ψ₄^k)`.
* `SiegelUpperHalfSpace.Ibukiyama.adjoin_toSubmodule_le_gradedModularForms_gamma0Psi4`:
  `ℂ[f₁(2Ω), X, X(2Ω), f₃(2Ω), f₁₁(2Ω)] ⊆ M_*(Γ₀^{ψ₄}(4))`.
* `SiegelUpperHalfSpace.Ibukiyama.iSup_le_evenWeightModularForms_gamma0_four`:
  `f₁₁(2Ω) f₁(2Ω) B + f₁₁(2Ω) f₃(2Ω) B ⊆ ⊕_k M_{2k}(Γ₀(4), ψ₄)`.
* `SiegelUpperHalfSpace.Ibukiyama.gamma0FourPsiFourStructure_iff`: the theorem on `Γ₀(4)` with the
  character `ψ₄` is the cusp condition for `f₁₁(2Ω)` and the inclusions of the three modules in the
  two rings and the sum.

## References

* H. Aoki and T. Ibukiyama, *Simple graded rings of Siegel modular forms, differential operators and
  Borcherds products*, Internat. J. Math. 16 (2005), 249–279.
* T. Ibukiyama and S. Hayashida, RIMS Kôkyûroku 1173 (2000), 98–112.
-/

open SymplecticGroup

namespace SiegelUpperHalfSpace.Ibukiyama

/-- **`B + Y(2Ω) B + f₁₁(2Ω) B + f₁₁(2Ω) Y(2Ω) B ⊆ M_*(Γ₀(4))`, `B = ℂ[X, X(2Ω), f₂(2Ω), K(2Ω)]`**
(LMFDB `mf.siegel.family.gamma0_4`): products of Siegel modular forms on `Γ₀(4)` are Siegel modular
forms on `Γ₀(4)`. -/
lemma iSup_le_gradedModularForms_gamma0_four : ⨆ i,
    (Algebra.adjoin ℂ (Set.range ![X, X ∘ double, f2 ∘ double, K ∘ double])).toSubmodule.map
      (LinearMap.mulLeft ℂ (![1, Y ∘ double, f11 ∘ double, (f11 * Y) ∘ double] i)) ≤
        gradedModularForms (gamma0 4) := by
  refine iSup_map_mulLeft_le_gradedModularFormsChar (Set.range_subset_iff.mpr fun i ↦ ?_)
    fun i ↦ ?_ <;> fin_cases i
  exacts [Submodule.mem_iSup_of_mem 2 X_mem_gamma0_four,
    Submodule.mem_iSup_of_mem 2 X_comp_double_mem_gamma0_four,
    Submodule.mem_iSup_of_mem 2 f2_comp_double_mem_gamma0_four,
    Submodule.mem_iSup_of_mem 6 K_comp_double_mem_gamma0_four, one_mem_gradedModularFormsChar,
    Submodule.mem_iSup_of_mem 4 Y_comp_double_mem_gamma0_four,
    Submodule.mem_iSup_of_mem 11 f11_comp_double_mem_gamma0_four, mul_mem_gradedModularFormsChar
      (mul_one (1 : gamma0 4 →* ℂˣ)) (Submodule.mem_iSup_of_mem 11 f11_comp_double_mem_gamma0_four)
      (Submodule.mem_iSup_of_mem 4 Y_comp_double_mem_gamma0_four)]

/-- **The theorem of Aoki, Hayashida and Ibukiyama on `Γ₀(4)` is the cusp condition for `f₁₁(2Ω)`
and the inclusion `M_*(Γ₀(4)) ⊆ B + Y(2Ω) B + f₁₁(2Ω) B + f₁₁(2Ω) Y(2Ω) B`,
`B = ℂ[X, X(2Ω), f₂(2Ω), K(2Ω)]`** (LMFDB `mf.siegel.family.gamma0_4`): the other parts of
`SiegelUpperHalfSpace.Ibukiyama.Gamma0FourStructure` are proved. So is the cusp condition
(`SiegelUpperHalfSpace.Ibukiyama.isCuspForm_f11_comp_double`, in `IbukiyamaLevelFourCuspForm.lean`),
which reduces the statement to the inclusion
(`SiegelUpperHalfSpace.Ibukiyama.gamma0FourStructure_iff_le_iSup`). -/
lemma gamma0FourStructure_iff : Gamma0FourStructure ↔
    IsCuspForm (TauCeti.detPowerRep ℂ 2 11) (f11 ∘ double) ∧ gradedModularForms (gamma0 4) ≤ ⨆ i,
      (Algebra.adjoin ℂ (Set.range ![X, X ∘ double, f2 ∘ double, K ∘ double])).toSubmodule.map
        (LinearMap.mulLeft ℂ (![1, Y ∘ double, f11 ∘ double, (f11 * Y) ∘ double] i)) :=
  ⟨fun h ↦ ⟨h.f11_comp_double_mem.2, h.isFreeOverAdjoin.iSup_eq.ge⟩, fun h ↦ ⟨X_mem_gamma0_four,
    X_comp_double_mem_gamma0_four, f2_comp_double_mem_gamma0_four, K_comp_double_mem_gamma0_four,
    Y_comp_double_mem_gamma0_four, ⟨f11_comp_double_mem_gamma0_four, h.1⟩,
    algebraicIndependent_X_X_comp_double_f2_comp_double_K_comp_double, iSupIndep_gamma0Four,
    iSup_le_gradedModularForms_gamma0_four.antisymm h.2⟩⟩

/-- **`ℂ[f₁(2Ω), X, X(2Ω), f₃(2Ω)] ⊆ ⊕_k M_k(Γ₀(4), ψ₄^k)`** (LMFDB
`mf.siegel.family.gamma0_4_psi_4`): the generators have weights 1, 2, 2, 3 and characters `ψ₄`, `1`,
`1`, `ψ₄`, and `ψ₄² = 1`. -/
lemma adjoin_toSubmodule_le_iSup_modularForms_psi4_pow :
    (Algebra.adjoin ℂ {f1 ∘ double, X, X ∘ double, f3 ∘ double}).toSubmodule ≤ ⨆ k : ℕ,
      modularForms (TauCeti.detPowerRep ℂ 2 k) (gamma0 4) (psi4Rat (Fin 2) ^ k) := by
  have h : psi4Rat (Fin 2) ^ 2 = 1 := MonoidHom.ext psi4Rat_sq
  have h3 : psi4Rat (Fin 2) ^ 3 = psi4Rat (Fin 2) := by
    rw [pow_succ, h, one_mul (psi4Rat (Fin 2))]
  refine adjoin_toSubmodule_le_iSup_modularForms_pow fun _ hx ↦ ?_
  rcases hx with rfl | rfl | rfl | rfl
  exacts [Submodule.mem_iSup_of_mem 1
      ((pow_one (psi4Rat (Fin 2))).symm ▸ f1_comp_double_mem_gamma0_four),
    Submodule.mem_iSup_of_mem 2 (h ▸ X_mem_gamma0_four),
    Submodule.mem_iSup_of_mem 2 (h ▸ X_comp_double_mem_gamma0_four),
    Submodule.mem_iSup_of_mem 3 (h3.symm ▸ f3_comp_double_mem_gamma0_four)]

/-- **`ℂ[f₁(2Ω), X, X(2Ω), f₃(2Ω), f₁₁(2Ω)] ⊆ M_*(Γ₀^{ψ₄}(4))`** (LMFDB
`mf.siegel.family.gamma0_4_psi_4`): on `Γ₀^{ψ₄}(4) = ker ψ₄`, the characters of the generators are
trivial. -/
lemma adjoin_toSubmodule_le_gradedModularForms_gamma0Psi4 :
    (Algebra.adjoin ℂ {f1 ∘ double, X, X ∘ double, f3 ∘ double, f11 ∘ double}).toSubmodule ≤
      gradedModularForms gamma0Psi4 := by
  refine adjoin_toSubmodule_le_gradedModularFormsChar fun _ hx ↦ ?_
  rcases hx with rfl | rfl | rfl | rfl | rfl
  exacts [Submodule.mem_iSup_of_mem 1
      (modularForms_le_modularForms_ker f1_comp_double_mem_gamma0_four),
    Submodule.mem_iSup_of_mem 2 (modularForms_anti (Subgroup.map_subtype_le _) X_mem_gamma0_four),
    Submodule.mem_iSup_of_mem 2
      (modularForms_anti (Subgroup.map_subtype_le _) X_comp_double_mem_gamma0_four),
    Submodule.mem_iSup_of_mem 3 (modularForms_le_modularForms_ker f3_comp_double_mem_gamma0_four),
    Submodule.mem_iSup_of_mem 11
      (modularForms_anti (Subgroup.map_subtype_le _) f11_comp_double_mem_gamma0_four)]

/-- **`f₁₁(2Ω) f₁(2Ω) B + f₁₁(2Ω) f₃(2Ω) B ⊆ ⊕_k M_{2k}(Γ₀(4), ψ₄)`,
`B = ℂ[X, X(2Ω), f₂(2Ω), K(2Ω)]`** (LMFDB `mf.siegel.family.gamma0_4_psi_4`): the weights of the
generators of `B` are even and their characters trivial, and `f₁₁(2Ω) f₁(2Ω)` and `f₁₁(2Ω) f₃(2Ω)`
are of weights 12 and 14 and character `ψ₄`. -/
lemma iSup_le_evenWeightModularForms_gamma0_four : ⨆ i,
    (Algebra.adjoin ℂ (Set.range ![X, X ∘ double, f2 ∘ double, K ∘ double])).toSubmodule.map
      (LinearMap.mulLeft ℂ (![(f11 * f1) ∘ double, (f11 * f3) ∘ double] i)) ≤
        evenWeightModularForms (gamma0 4) (psi4Rat (Fin 2)) := by
  refine iSup_map_mulLeft_le_evenWeightModularForms (Set.range_subset_iff.mpr fun i ↦ ?_)
    fun i ↦ ?_ <;> fin_cases i
  exacts [Submodule.mem_iSup_of_mem 1 X_mem_gamma0_four,
    Submodule.mem_iSup_of_mem 1 X_comp_double_mem_gamma0_four,
    Submodule.mem_iSup_of_mem 1 f2_comp_double_mem_gamma0_four,
    Submodule.mem_iSup_of_mem 3 K_comp_double_mem_gamma0_four, Submodule.mem_iSup_of_mem 6 <| by
      simpa [Pi.mul_comp, one_mul (psi4Rat (Fin 2))] using mul_mem_modularForms
        f11_comp_double_mem_gamma0_four f1_comp_double_mem_gamma0_four,
    Submodule.mem_iSup_of_mem 7 <| by
      simpa [Pi.mul_comp, one_mul (psi4Rat (Fin 2))] using mul_mem_modularForms
        f11_comp_double_mem_gamma0_four f3_comp_double_mem_gamma0_four]

/-- **The theorem of Hayashida and Ibukiyama on `Γ₀(4)` with the character `ψ₄` is the cusp
condition for `f₁₁(2Ω)` and the inclusions `⊕_k M_k(Γ₀(4), ψ₄^k) ⊆ ℂ[f₁(2Ω), X, X(2Ω), f₃(2Ω)]`,
`M_*(Γ₀^{ψ₄}(4)) ⊆ ℂ[f₁(2Ω), X, X(2Ω), f₃(2Ω), f₁₁(2Ω)]` and
`⊕_k M_{2k}(Γ₀(4), ψ₄) ⊆ f₁₁(2Ω) f₁(2Ω) B + f₁₁(2Ω) f₃(2Ω) B`, `B = ℂ[X, X(2Ω), f₂(2Ω), K(2Ω)]`**
(LMFDB `mf.siegel.family.gamma0_4_psi_4`): the other parts of
`SiegelUpperHalfSpace.Ibukiyama.Gamma0FourPsiFourStructure` are proved. So is the cusp condition
(`SiegelUpperHalfSpace.Ibukiyama.isCuspForm_f11_comp_double`, in `IbukiyamaLevelFourCuspForm.lean`),
which reduces the statement to the three inclusions
(`SiegelUpperHalfSpace.Ibukiyama.gamma0FourPsiFourStructure_iff_le`). -/
lemma gamma0FourPsiFourStructure_iff : Gamma0FourPsiFourStructure ↔
    IsCuspForm (TauCeti.detPowerRep ℂ 2 11) (f11 ∘ double) ∧
      ⨆ k : ℕ, modularForms (TauCeti.detPowerRep ℂ 2 k) (gamma0 4) (psi4Rat (Fin 2) ^ k) ≤
        (Algebra.adjoin ℂ {f1 ∘ double, X, X ∘ double, f3 ∘ double}).toSubmodule ∧
      gradedModularForms gamma0Psi4 ≤
        (Algebra.adjoin ℂ {f1 ∘ double, X, X ∘ double, f3 ∘ double, f11 ∘ double}).toSubmodule ∧
      evenWeightModularForms (gamma0 4) (psi4Rat (Fin 2)) ≤ ⨆ i,
        (Algebra.adjoin ℂ (Set.range ![X, X ∘ double, f2 ∘ double, K ∘ double])).toSubmodule.map
          (LinearMap.mulLeft ℂ (![(f11 * f1) ∘ double, (f11 * f3) ∘ double] i)) :=
  ⟨fun h ↦ ⟨h.f11_comp_double_mem.2, h.iSup_modularForms_psi4_pow_eq.le, h.gradedModularForms_eq.le,
    h.isFreeOverAdjoin.iSup_eq.ge⟩, fun ⟨hc, h₁, h₂, h₃⟩ ↦ ⟨f1_comp_double_mem_gamma0_four,
      X_mem_gamma0_four, X_comp_double_mem_gamma0_four, f3_comp_double_mem_gamma0_four,
      ⟨f11_comp_double_mem_gamma0_four, hc⟩,
      algebraicIndependent_f1_comp_double_X_X_comp_double_f3_comp_double,
      h₁.antisymm adjoin_toSubmodule_le_iSup_modularForms_psi4_pow,
      h₂.antisymm adjoin_toSubmodule_le_gradedModularForms_gamma0Psi4,
      algebraicIndependent_X_X_comp_double_f2_comp_double_K_comp_double,
      iSupIndep_gamma0FourPsiFour, iSup_le_evenWeightModularForms_gamma0_four.antisymm h₃⟩⟩

end SiegelUpperHalfSpace.Ibukiyama
