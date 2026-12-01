import LeanBridge.ForMathlib.NumberTheory.LocalField.ArtinConductorIntegrality
import TauCeti.NumberTheory.LocalField.LowerIndex

/-!
# Inflation invariance of the local Artin conductor

Let `M/L/K` be a tower of finite Galois extensions of nonarchimedean local fields, and `ρ` a
representation of `Gal(L/K)` on a finite-dimensional complex vector space. Its inflation
`ρ ∘ (σ ↦ σ|_L)` to `Gal(M/K)` has the same Artin conductor exponent (LMFDB `artin.conductor`):
the conductor of a Galois representation does not depend on the Galois extension through which it
is read. This is what makes the conductor of an Artin representation well defined.

In the lower-index form `f(θ) = (1 / g_0) ∑_σ (θ(1) - θ(σ)) i(σ)` of the Artin conductor (Serre's
pairing with the Artin character, `IsNonarchimedeanLocalField.artinConductorFunctional`), this is
Serre's formula for the lower index of a quotient (Tau Ceti's
`TauCeti.LocalFieldsRamification.ramificationIndex_mul_lowerIndex_eq_sum`),

`e(M/L) · i_{L/K}(σ') = ∑_{σ|_L = σ'} i_{M/K}(σ)`,

together with `g_0(M/K) = e(M/L) g_0(L/K)`: the inflated function pairs to the same value, as in
Serre's *Local Fields* (VI §2).

## Main results

* `Representation.localArtinConductorExponent_comp_restrictNormalHom` (LMFDB `artin.conductor`):
  the exponent of the Artin conductor is invariant under inflation.

## References

* J.-P. Serre, *Local Fields*, Graduate Texts in Mathematics 67, Springer (1979), Chapter IV, §1,
  and Chapter VI, §2.
-/

open TauCeti LocalFieldsRamification ValuativeRel

variable {K L M : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Field M] [ValuativeRel M] [TopologicalSpace M]
  [IsNonarchimedeanLocalField M] [Algebra K L] [ValuativeExtension K L] [Module.Finite K L]
  [IsGalois K L] [Algebra L M] [ValuativeExtension L M] [Module.Finite L M] [Algebra K M]
  [ValuativeExtension K M] [Module.Finite K M] [IsGalois K M] [IsScalarTower K L M]

namespace IsNonarchimedeanLocalField

open scoped Classical in
lemma sum_toNat_lowerIndex_restrictNormalHom {σ' : L ≃ₐ[K] L} (hσ' : σ' ≠ 1) :
    ∑ σ : M ≃ₐ[K] M with AlgEquiv.restrictNormalHom L σ = σ',
      (IsLocalRing.lowerIndex 𝒪[M] σ).toNat =
        ramificationIndex L M * (IsLocalRing.lowerIndex 𝒪[L] σ').toNat := by
  have hne (σ : M ≃ₐ[K] M) (hσ : AlgEquiv.restrictNormalHom L σ = σ') :
      IsLocalRing.lowerIndex 𝒪[M] σ ≠ ⊤ := by
    rw [Ne, IsLocalRing.lowerIndex_eq_top_iff]
    rintro rfl
    exact hσ' (hσ ▸ map_one (AlgEquiv.restrictNormalHom (F := K) (K₁ := M) L))
  apply Nat.cast_injective (R := ℕ∞)
  rw [Nat.cast_sum, Nat.cast_mul,
    ENat.natCast_toNat (IsLocalRing.lowerIndex_eq_top_iff.not.mpr hσ'),
    ramificationIndex_mul_lowerIndex_eq_sum]
  exact Finset.sum_congr rfl fun σ hσ ↦ ENat.natCast_toNat (hne σ (Finset.mem_filter.mp hσ).2)

lemma artinConductorFunctional_comp_restrictNormalHom (θ : (L ≃ₐ[K] L) → ℂ) :
    artinConductorFunctional K M (θ ∘ AlgEquiv.restrictNormalHom L) =
      artinConductorFunctional K L θ := by
  classical
  have hfib (σ' : L ≃ₐ[K] L) : ∑ σ : M ≃ₐ[K] M with AlgEquiv.restrictNormalHom L σ = σ',
      (θ 1 - θ (AlgEquiv.restrictNormalHom L σ)) * ((IsLocalRing.lowerIndex 𝒪[M] σ).toNat : ℂ) =
        ramificationIndex L M * ((θ 1 - θ σ') * (IsLocalRing.lowerIndex 𝒪[L] σ').toNat) := by
    rw [Finset.sum_congr rfl fun σ hσ ↦ by rw [(Finset.mem_filter.mp hσ).2], ← Finset.mul_sum]
    rcases eq_or_ne σ' 1 with rfl | hσ'
    · simp
    rw [← Nat.cast_sum, sum_toNat_lowerIndex_restrictNormalHom hσ']
    push_cast
    ring1
  have he : (Nat.card (lowerRamificationGroup K M 0) : ℂ) =
      Nat.card (lowerRamificationGroup K L 0) * ramificationIndex L M := by
    rw [natCard_lowerRamificationGroup_zero, natCard_lowerRamificationGroup_zero,
      ramificationIndex_tower (K := K) (L := L) M, Nat.cast_mul]
  have he0 : (ramificationIndex L M : ℂ) ≠ 0 :=
    right_ne_zero_of_mul (he ▸ Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  simp only [artinConductorFunctional, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Function.comp_apply,
    map_one]
  rw [← Finset.sum_fiberwise Finset.univ (AlgEquiv.restrictNormalHom L), Finset.sum_congr rfl
    fun σ' _ ↦ hfib σ', ← Finset.mul_sum, he, mul_inv, mul_assoc, inv_mul_cancel_left₀ he0]

end IsNonarchimedeanLocalField

namespace Representation

/-- **The exponent of the local Artin conductor is invariant under inflation** (LMFDB
`artin.conductor`): for a tower `M/L/K` of finite Galois extensions of nonarchimedean local fields
and a representation `ρ` of `Gal(L/K)` on a finite-dimensional complex vector space, the inflation
`ρ ∘ (σ ↦ σ|_L)` to `Gal(M/K)` has the same Artin conductor exponent. -/
lemma localArtinConductorExponent_comp_restrictNormalHom {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ (L ≃ₐ[K] L) V) :
    localArtinConductorExponent (ρ.comp (AlgEquiv.restrictNormalHom (F := K) (K₁ := M) L)) =
      ρ.localArtinConductorExponent := by
  have h : (localArtinConductorExponent
      (ρ.comp (AlgEquiv.restrictNormalHom (F := K) (K₁ := M) L)) : ℂ) =
        ρ.localArtinConductorExponent := by
    rw [← IsNonarchimedeanLocalField.artinConductorFunctional_character,
      ← IsNonarchimedeanLocalField.artinConductorFunctional_character]
    exact IsNonarchimedeanLocalField.artinConductorFunctional_comp_restrictNormalHom ρ.character
  exact_mod_cast h

end Representation
