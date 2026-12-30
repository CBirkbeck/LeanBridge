import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Siegel.IbukiyamaLevelFourDiagonal
import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Siegel.ModularFormsGraded

/-!
# Ibukiyama's generators on `Γ₀(4)` along the diagonal, in the graded families

Let `M_k = M_k(Γ₀(4), ψ₄^k)` and `M′_k = M_k(Γ₀(4), ψ₄^{k + 1})` for `k ∈ ℤ`. As `ψ₄(R) = -1` for
the element `R = (U, 0; 0, U)` of `Γ₀(4)`, `U = diag(1, -1)`, these are the families of forms of
even and odd type in the induction along the diagonal. The forms `f₁(2Ω)`,
`V = (X + 2X(2Ω) - 3f₁(2Ω)²)/384`, `S = (X - 4X(2Ω) + 3f₁(2Ω)²)/48` and
`G₃ = f₃(2Ω) + 2f₁(2Ω)³ - f₁(2Ω)X/3 - 8f₁(2Ω)X(2Ω)/3` lie in `M_1`, `M_2`, `M_2` and `M_3`, so that
the Taylor coefficient `f₁(G₃)` along the diagonal vanishes by parity, and `f₁₁(2Ω)` lies in
`M′_11`. The forms `f₁(2Ω)`, `V`, `S`, `G₃` generate the same algebra as `f₁(2Ω)`, `X`, `X(2Ω)`,
`f₃(2Ω)`, since `X = f₁(2Ω)² + 256V + 16S`, `X(2Ω) = f₁(2Ω)² + 64V - 8S` and
`f₃(2Ω) = G₃ - 2f₁(2Ω)³ + f₁(2Ω)X/3 + 8f₁(2Ω)X(2Ω)/3`.
-/

open Submodule SymplecticGroup UpperHalfPlane

namespace SiegelUpperHalfSpace.Ibukiyama

/-- `ψ₄(R) = -1` for the element `R = (U, 0; 0, U)` of `Γ₀(4)`, `U = diag(1, -1)`. -/
lemma psi4Rat_reflectionGamma0 : (psi4Rat (Fin 2) (reflectionGamma0 4) : ℂ) = -1 :=
  (psi4Rat_map_of_mem_siegelParabolic reflection_mem_siegelParabolic (reflectionGamma0 4).2).trans
    (by norm_num [reflection])

/-- The character `ψ₄` of `Γ₀(4)` is through `det D (mod 4)`. -/
lemma isDetModCharacter_psi4Rat : IsDetModCharacter (psi4Rat (Fin 2)) :=
  pow_one (psi4Rat (Fin 2)) ▸ isDetModCharacter_psi4Rat_pow 1

private lemma psi4Rat_zpow_two : psi4Rat (Fin 2) ^ (2 : ℤ) = 1 :=
  (zpow_ofNat _ 2).trans (MonoidHom.ext psi4Rat_sq)

private lemma psi4Rat_zpow_three : psi4Rat (Fin 2) ^ (3 : ℤ) = psi4Rat (Fin 2) :=
  (zpow_add_one (psi4Rat (Fin 2)) 2).trans <| psi4Rat_zpow_two.symm ▸ one_mul (psi4Rat (Fin 2))

private lemma psi4Rat_zpow_twelve : psi4Rat (Fin 2) ^ (11 + 1 : ℤ) = 1 :=
  (zpow_mul (psi4Rat (Fin 2)) 2 6).trans <| psi4Rat_zpow_two.symm ▸ one_zpow (α := gamma0 4 →* ℂˣ) 6

/-- `f₁(2Ω)` lies in `M_1(Γ₀(4), ψ₄)`. -/
lemma f1_comp_double_mem_zpow :
    f1 ∘ double ∈ modularForms (TauCeti.detPowerRep ℂ 2 1) (gamma0 4) (psi4Rat (Fin 2) ^ (1 : ℤ)) :=
  (zpow_one (psi4Rat (Fin 2))).symm ▸ f1_comp_double_mem_gamma0_four

private lemma f1_comp_double_sq_mem_zpow : (f1 ∘ double) ^ 2 ∈
    modularForms (TauCeti.detPowerRep ℂ 2 2) (gamma0 4) (psi4Rat (Fin 2) ^ (2 : ℤ)) :=
  sq (f1 ∘ double) ▸ (mul_mem_modularForms_zpow f1_comp_double_mem_zpow f1_comp_double_mem_zpow :)

private lemma X_mem_zpow :
    X ∈ modularForms (TauCeti.detPowerRep ℂ 2 2) (gamma0 4) (psi4Rat (Fin 2) ^ (2 : ℤ)) :=
  psi4Rat_zpow_two ▸ X_mem_gamma0_four

private lemma X_comp_double_mem_zpow :
    X ∘ double ∈ modularForms (TauCeti.detPowerRep ℂ 2 2) (gamma0 4) (psi4Rat (Fin 2) ^ (2 : ℤ)) :=
  psi4Rat_zpow_two ▸ X_comp_double_mem_gamma0_four

/-- `V = (X + 2X(2Ω) - 3f₁(2Ω)²)/384` lies in `M_2(Γ₀(4), ψ₄²)`. -/
lemma X_add_X_comp_double_sub_f1_comp_double_sq_mem_zpow :
    (384⁻¹ : ℂ) • (X + (2 : ℂ) • X ∘ double - (3 : ℂ) • (f1 ∘ double) ^ 2) ∈
      modularForms (TauCeti.detPowerRep ℂ 2 2) (gamma0 4) (psi4Rat (Fin 2) ^ (2 : ℤ)) :=
  smul_mem _ _ <| sub_mem (add_mem X_mem_zpow (smul_mem _ _ X_comp_double_mem_zpow))
    (smul_mem _ _ f1_comp_double_sq_mem_zpow)

/-- `S = (X - 4X(2Ω) + 3f₁(2Ω)²)/48` lies in `M_2(Γ₀(4), ψ₄²)`. -/
lemma X_sub_X_comp_double_add_f1_comp_double_sq_mem_zpow :
    (48⁻¹ : ℂ) • (X - (4 : ℂ) • X ∘ double + (3 : ℂ) • (f1 ∘ double) ^ 2) ∈
      modularForms (TauCeti.detPowerRep ℂ 2 2) (gamma0 4) (psi4Rat (Fin 2) ^ (2 : ℤ)) :=
  smul_mem _ _ <| add_mem (sub_mem X_mem_zpow (smul_mem _ _ X_comp_double_mem_zpow))
    (smul_mem _ _ f1_comp_double_sq_mem_zpow)

/-- `G₃ = f₃(2Ω) + 2f₁(2Ω)³ - f₁(2Ω)X/3 - 8f₁(2Ω)X(2Ω)/3` lies in `M_3(Γ₀(4), ψ₄³)`. -/
lemma f3_comp_double_add_mem_zpow : f3 ∘ double + (2 : ℂ) • (f1 ∘ double) ^ 3 +
    (-1 / 3 : ℂ) • (f1 ∘ double * X) + (-8 / 3 : ℂ) • (f1 ∘ double * X ∘ double) ∈
      modularForms (TauCeti.detPowerRep ℂ 2 3) (gamma0 4) (psi4Rat (Fin 2) ^ (3 : ℤ)) :=
  add_mem (add_mem (add_mem (psi4Rat_zpow_three.symm ▸ f3_comp_double_mem_gamma0_four)
    (smul_mem _ _ (pow_three (f1 ∘ double) ▸ (mul_mem_modularForms_zpow f1_comp_double_mem_zpow
      (mul_mem_modularForms_zpow f1_comp_double_mem_zpow f1_comp_double_mem_zpow) :))))
    (smul_mem _ _ (mul_mem_modularForms_zpow f1_comp_double_mem_zpow X_mem_zpow :)))
    (smul_mem _ _ (mul_mem_modularForms_zpow f1_comp_double_mem_zpow X_comp_double_mem_zpow :))

/-- The Taylor coefficient `f₁(G₃)` along the diagonal vanishes, as the forms in `M_3(Γ₀(4), ψ₄³)`
are of even type. -/
lemma taylorCoeff_one_f3_comp_double_add_eq_zero {τ ω : ℍ} : taylorCoeff (f3 ∘ double +
    (2 : ℂ) • (f1 ∘ double) ^ 3 + (-1 / 3 : ℂ) • (f1 ∘ double * X) +
      (-8 / 3 : ℂ) • (f1 ∘ double * X ∘ double)) 1 τ ω = 0 :=
  taylorCoeff_eq_zero_of_mem_modularForms f3_comp_double_add_mem_zpow <| by
    rw [zpow_reflectionGamma0_mul_neg_one_zpow psi4Rat_reflectionGamma0]
    norm_num

/-- `f₁₁(2Ω)` lies in `M_11(Γ₀(4), ψ₄¹²)`, the space of weight 11 of the family
`M_k(Γ₀(4), ψ₄^{k + 1})`. -/
lemma f11_comp_double_mem_zpow_add_one : f11 ∘ double ∈
    modularForms (TauCeti.detPowerRep ℂ 2 11) (gamma0 4) (psi4Rat (Fin 2) ^ (11 + 1 : ℤ)) :=
  psi4Rat_zpow_twelve ▸ f11_comp_double_mem_gamma0_four

private lemma adjoin_eq_adjoin_of_eq {A : Type*} [CommRing A] [Algebra ℂ A] {u v s g x y f : A}
    (hv : v = (384⁻¹ : ℂ) • (x + (2 : ℂ) • y - (3 : ℂ) • u ^ 2))
    (hs : s = (48⁻¹ : ℂ) • (x - (4 : ℂ) • y + (3 : ℂ) • u ^ 2))
    (hg : g = f + (2 : ℂ) • u ^ 3 + (-1 / 3 : ℂ) • (u * x) + (-8 / 3 : ℂ) • (u * y)) :
    Algebra.adjoin ℂ {u, v, s, g} = Algebra.adjoin ℂ {u, x, y, f} := by
  have hx : x = u ^ 2 + (256 : ℂ) • v + (16 : ℂ) • s := by
    rw [hv, hs]
    module
  have hy : y = u ^ 2 + (64 : ℂ) • v - (8 : ℂ) • s := by
    rw [hv, hs]
    module
  have hf : f = g - (2 : ℂ) • u ^ 3 - (-1 / 3 : ℂ) • (u * x) - (-8 / 3 : ℂ) • (u * y) := by
    rw [hg]
    module
  refine eq_of_forall_ge_iff fun _ ↦ ?_
  simp only [Algebra.adjoin_le_iff, Set.insert_subset_iff, Set.singleton_subset_iff]
  refine and_congr_right fun _ ↦ ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩
  · rw [hf, hx, hy]
    aesop (config := { enableSimp := false })
  · rw [hv, hs, hg]
    aesop (config := { enableSimp := false })

/-- The forms `f₁(2Ω)`, `V`, `S`, `G₃` generate the same algebra as `f₁(2Ω)`, `X`, `X(2Ω)`,
`f₃(2Ω)`. -/
lemma adjoin_eq_adjoin_f1_comp_double_X_f3_comp_double : Algebra.adjoin ℂ {f1 ∘ double,
    (384⁻¹ : ℂ) • (X + (2 : ℂ) • X ∘ double - (3 : ℂ) • (f1 ∘ double) ^ 2),
    (48⁻¹ : ℂ) • (X - (4 : ℂ) • X ∘ double + (3 : ℂ) • (f1 ∘ double) ^ 2),
    f3 ∘ double + (2 : ℂ) • (f1 ∘ double) ^ 3 + (-1 / 3 : ℂ) • (f1 ∘ double * X) +
      (-8 / 3 : ℂ) • (f1 ∘ double * X ∘ double)} =
    Algebra.adjoin ℂ {f1 ∘ double, X, X ∘ double, f3 ∘ double} :=
  adjoin_eq_adjoin_of_eq rfl rfl rfl

end SiegelUpperHalfSpace.Ibukiyama
