import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Siegel.DegreeTwoCuspExpansion
import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Siegel.IbukiyamaChi19NeZero
import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Siegel.ModularFormsMul

/-!
# Graded families of Siegel modular forms with powers of a character

For a character `ψ` of a group `Γ ≤ Sp(2n, ℚ)`, the spaces `M_k(Γ, ψ^k)` of Siegel modular forms of
degree `n` and weight `k ∈ ℤ` form a graded monoid (the instance
`SetLike.GradedMonoid fun k : ℤ ↦ modularForms (TauCeti.detPowerRep ℂ n k) Γ (ψ ^ k)`), and the
shifted spaces `M_k(Γ, ψ^{k + 1})` are a graded module over it:
`M_k(Γ, ψ^k) M_l(Γ, ψ^{l + 1}) ⊆ M_{k + l}(Γ, ψ^{k + l + 1})`. In degree 2, the integer powers of a
character `φ` of `Γ₀(N)` through `det D (mod N)` are through `det D (mod N)`, and if `φ(R) = -1` for
the element `R = (U, 0; 0, U)` of `Γ₀(N)`, `U = diag(1, -1)`, the forms in `M_k(Γ₀(N), φ^k)` are of
even type, `φ^k(R) (-1)^k = 1`, and those in `M_k(Γ₀(N), φ^{k + 1})` are of odd type. For the
characters `ψ₃` of `Γ₀(3)` and `ψ₄` of `Γ₀(4)`, these are the families of forms of even and odd type
in the induction along the diagonal.
-/

namespace SiegelUpperHalfSpace

variable {n N : ℕ} {Γ : Subgroup (Matrix.symplecticGroup (Fin n) ℚ)} {ψ : Γ →* ℂˣ}
  {φ : Ibukiyama.gamma0 N →* ℂˣ} {f g : SiegelUpperHalfSpace (Fin n) → ℂ} {k l : ℤ}

/-- The product of `f ∈ M_k(Γ, ψ^k)` and `g ∈ M_l(Γ, ψ^l)` lies in `M_{k + l}(Γ, ψ^{k + l})`. -/
lemma mul_mem_modularForms_zpow (hf : f ∈ modularForms (TauCeti.detPowerRep ℂ n k) Γ (ψ ^ k))
    (hg : g ∈ modularForms (TauCeti.detPowerRep ℂ n l) Γ (ψ ^ l)) :
    f * g ∈ modularForms (TauCeti.detPowerRep ℂ n (k + l)) Γ (ψ ^ (k + l)) :=
  zpow_add ψ k l ▸ mul_mem_modularForms hf hg

instance : SetLike.GradedMonoid fun k : ℤ ↦ modularForms (TauCeti.detPowerRep ℂ n k) Γ (ψ ^ k) where
  one_mem := zpow_zero ψ ▸ one_mem_modularForms
  mul_mem _ _ _ _ := mul_mem_modularForms_zpow

/-- The product of `f ∈ M_k(Γ, ψ^k)` and `g ∈ M_l(Γ, ψ^{l + 1})` lies in
`M_{k + l}(Γ, ψ^{k + l + 1})`. -/
lemma mul_mem_modularForms_zpow_add_one
    (hf : f ∈ modularForms (TauCeti.detPowerRep ℂ n k) Γ (ψ ^ k))
    (hg : g ∈ modularForms (TauCeti.detPowerRep ℂ n l) Γ (ψ ^ (l + 1))) :
    f * g ∈ modularForms (TauCeti.detPowerRep ℂ n (k + l)) Γ (ψ ^ (k + l + 1)) :=
  add_assoc k l 1 ▸ zpow_add ψ k (l + 1) ▸ mul_mem_modularForms hf hg

namespace Ibukiyama

variable (k) in
/-- The integer powers of a character of `Γ₀(N)` through `det D (mod N)` are through
`det D (mod N)`. -/
lemma IsDetModCharacter.zpow (hφ : IsDetModCharacter φ) : IsDetModCharacter (φ ^ k) :=
  fun _ hγ ↦ by simp [MonoidHom.mem_ker.mp (hφ hγ)]

/-- If `φ(R) = -1` for the element `R = (U, 0; 0, U)` of `Γ₀(N)`, `U = diag(1, -1)`, the forms in
`M_k(Γ₀(N), φ^k)` are of even type: `φ^k(R) (-1)^k = 1`. -/
lemma zpow_reflectionGamma0_mul_neg_one_zpow (hφ : (φ (reflectionGamma0 N) : ℂ) = -1) :
    ((φ ^ k) (reflectionGamma0 N) : ℂ) * (-1) ^ k = 1 := by
  simp [hφ, ← mul_zpow]

/-- If `φ(R) = -1` for the element `R = (U, 0; 0, U)` of `Γ₀(N)`, `U = diag(1, -1)`, the forms in
`M_k(Γ₀(N), φ^{k + 1})` are of odd type: `φ^{k + 1}(R) (-1)^k = -1`. -/
lemma zpow_add_one_reflectionGamma0_mul_neg_one_zpow (hφ : (φ (reflectionGamma0 N) : ℂ) = -1) :
    ((φ ^ (k + 1)) (reflectionGamma0 N) : ℂ) * (-1) ^ k = -1 := by
  simp [hφ, zpow_add_one₀, ← mul_zpow]

end Ibukiyama

end SiegelUpperHalfSpace
