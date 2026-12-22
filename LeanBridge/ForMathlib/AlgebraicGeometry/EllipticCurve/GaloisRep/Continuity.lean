import LeanBridge.ForMathlib.AlgebraicGeometry.EllipticCurve.GaloisRep.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.TateModule.Image

/-!
# The Galois representations of an elliptic curve are continuous

Let `W` be an elliptic curve over a field `F`, let `K` be any extension of `F`, and give `K ≃ₐ[F] K`
its Krull topology. For `m ≠ 0` the mod-`m` Galois representation is locally constant: the
`m`-torsion `E[m]` is finite, and each of its points moves locally constantly under `K ≃ₐ[F] K`, its
coordinates being integral over `F` (Tau Ceti's
`WeierstrassCurve.isLocallyConstant_map_of_zsmul_eq_zero`). So it is continuous for the discrete
topology on the finite group `Aut(E[m])`, and in a basis it is continuous into `GL₂(ℤ/mℤ)`. The
`ℓ`-adic representation in a basis is continuous into `GL₂(ℤ_ℓ)`: its matrix depends continuously on
the automorphism (Tau Ceti's `WeierstrassCurve.continuous_toMatrix_tateModuleGaloisRepresentation`),
and so does the matrix of its inverse, its value at the inverse automorphism. The adelic
representation is then continuous into `∏_ℓ GL₂(ℤ_ℓ) = GL₂(ℤ̂)`. No hypothesis on `K / F` or on the
characteristic is needed; for `K` a separable closure of `F` these are the LMFDB's continuous
representations of the absolute Galois group of `F`.

The topologies on the targets are Mathlib's. `GL₂(R)` is the group of units of the matrices over
`R`, with the topology induced by `A ↦ (A, A⁻¹)` from the product topology of the matrices; it is
discrete over `ℤ/mℤ`, which is discrete, and over `ℤ_ℓ` it is the topology of `GL₂(ℤ_ℓ)` as a
subspace of `ℤ_ℓ⁴`, inversion being continuous there. `∏_ℓ GL₂(ℤ_ℓ)` has the product topology, which
is the profinite topology of `GL₂(ℤ̂)`.

## Main results

* `WeierstrassCurve.isLocallyConstant_modGaloisRepresentation`: the mod-`m` representation into
  `Aut(E[m])` is locally constant, that is continuous for the discrete topology on `Aut(E[m])`.
* `WeierstrassCurve.continuous_modGaloisRepresentationGL`: the mod-`m` representation in a basis is
  continuous.
* `WeierstrassCurve.continuous_tateModuleGaloisRepresentationGL`: the `ℓ`-adic representation in a
  basis is continuous.
* `WeierstrassCurve.continuous_adelicGaloisRepresentationGL`: the adelic representation is
  continuous.

## References

* [J. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], III.7.
-/

open Matrix TauCeti

open scoped AddSubgroup

namespace WeierstrassCurve

variable {F K : Type*} [Field F] [Field K] [DecidableEq K] [Algebra F K] (W : WeierstrassCurve F)
  [W.IsElliptic] {m : ℕ}

/-- **The mod-`m` Galois representation is continuous** (LMFDB `ec.galois_rep`) for the Krull
topology on `K ≃ₐ[F] K` and the discrete topology on `Aut(E[m])`, for every `m ≠ 0`: it is locally
constant. No hypothesis on `K / F` or on the characteristic is needed. -/
lemma isLocallyConstant_modGaloisRepresentation (hm : m ≠ 0) :
    IsLocallyConstant (W.modGaloisRepresentation (K := K) m) := by
  have hm' : (m : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hm
  have : Finite (W⁄K).toAffine.Point[m] := (W⁄K).finite_torsionBy hm'
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun σ₀ ↦ ?_
  filter_upwards [Filter.eventually_all.2 fun P : (W⁄K).toAffine.Point[m] ↦
    (W.isLocallyConstant_map_of_zsmul_eq_zero hm' P.2).eventually_eq σ₀] with σ hσ
  exact Units.ext <| LinearMap.ext fun P ↦ Subtype.ext <| by
    rw [modGaloisRepresentation_apply_coe, modGaloisRepresentation_apply_coe, hσ P]

/-- **The mod-`m` Galois representation in a basis is continuous** (LMFDB `ec.galois_rep`) for the
Krull topology on `K ≃ₐ[F] K` and the discrete topology on `GL₂(ℤ/mℤ)`, for every `m ≠ 0`. -/
lemma continuous_modGaloisRepresentationGL (hm : m ≠ 0)
    (b : Module.Basis (Fin 2) (ZMod m) (W⁄K).toAffine.Point[m]) :
    Continuous (W.modGaloisRepresentationGL m b) :=
  W.isLocallyConstant_modGaloisRepresentation hm |>.comp (GeneralLinearGroup.toLin' b).symm
    |>.continuous

/-- **The `ℓ`-adic Galois representation in a basis is continuous** (LMFDB `ec.galois_rep`) for the
Krull topology on `K ≃ₐ[F] K` and the `ℓ`-adic topology on `GL₂(ℤ_ℓ)`. -/
lemma continuous_tateModuleGaloisRepresentationGL (ℓ : ℕ) [Fact ℓ.Prime]
    (b : Module.Basis (Fin 2) ℤ_[ℓ] (TateModule ℓ (W⁄K).toAffine.Point)) :
    Continuous (W.tateModuleGaloisRepresentationGL ℓ b) := by
  have h : Continuous fun σ ↦ (W.tateModuleGaloisRepresentationGL ℓ b σ).val := by
    simpa [tateModuleGaloisRepresentationGL, GeneralLinearGroup.coe_toLin'_symm,
      Representation.asGroupHom_apply] using W.continuous_toMatrix_tateModuleGaloisRepresentation b
  exact Units.continuous_iff.mpr
    ⟨h, (h.comp continuous_inv).congr fun σ ↦ congr_arg Units.val (map_inv _ σ)⟩

/-- **The adelic Galois representation is continuous** (LMFDB `ec.galois_rep`) for the Krull
topology on `K ≃ₐ[F] K` and the product topology on `∏_ℓ GL₂(ℤ_ℓ) = GL₂(ℤ̂)`. -/
lemma continuous_adelicGaloisRepresentationGL
    (b : ∀ ℓ : Nat.Primes, Module.Basis (Fin 2) ℤ_[ℓ] (TateModule ℓ (W⁄K).toAffine.Point)) :
    Continuous (W.adelicGaloisRepresentationGL b) :=
  continuous_pi fun ℓ ↦ W.continuous_tateModuleGaloisRepresentationGL ℓ (b ℓ)

end WeierstrassCurve
