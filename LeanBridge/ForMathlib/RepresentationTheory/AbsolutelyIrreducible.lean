import TauCeti.RepresentationTheory.Irreducible.Absolute.Rigidity
import TauCeti.RepresentationTheory.OfGL

/-!
# Absolute irreducibility as irreducibility over an algebraically closed field

Tau Ceti defines an absolutely irreducible representation over a field `k`,
`Representation.IsAbsolutelyIrreducible`, by Burnside's criterion: the space is nonzero and
finite-dimensional, and the operators of the representation span all its endomorphisms. This file
proves that a finite-dimensional representation is absolutely irreducible exactly when it is
irreducible after extending scalars to an algebraically closed field `K ⊇ k`, such as an algebraic
closure of `k`. For a homomorphism `ρ : G → GL_n(k)` this says that `ρ`, followed by the inclusion
`GL_n(k) → GL_n(K)`, is irreducible, which for `k = 𝔽_ℓ` and `K = 𝔽̄_ℓ` is the definition of an
absolutely irreducible mod-`ℓ` Galois representation (LMFDB `modlgal.absolutely_irreducible`). A
mod-`ℓ` Galois representation into the `𝔽_ℓ`-points of an algebraic group `G ⊆ GL_n` is one into
`GL_n(𝔽_ℓ)` (`MonoidHom.mapGL`).

## Main results

* `Representation.isAbsolutelyIrreducible_iff_isIrreducible_baseChange`: a finite-dimensional
  representation is absolutely irreducible exactly when its extension of scalars to an algebraically
  closed field is irreducible.
* `Representation.isAbsolutelyIrreducible_ofGL_iff` (LMFDB `modlgal.absolutely_irreducible`): the
  same for a homomorphism into `GL_n(k)`, extending the codomain to `GL_n(K)`.
-/

open Matrix

open TensorProduct (lid piScalarRight)

namespace Representation

variable {k G V n : Type*} [Field k] [Monoid G] [AddCommGroup V] [Module k V] [Fintype n]
  [DecidableEq n] (K : Type*) [Field K] [Algebra k K] [IsAlgClosed K]

/-- **A finite-dimensional representation over a field `k` is absolutely irreducible exactly when it
is irreducible after extending scalars to an algebraically closed field `K ⊇ k`.** -/
lemma isAbsolutelyIrreducible_iff_isIrreducible_baseChange [FiniteDimensional k V]
    (ρ : Representation k G V) : ρ.IsAbsolutelyIrreducible ↔ (ρ.baseChange K).IsIrreducible := by
  let e : (ρ.baseChange k).Equiv ρ := .mk (lid k V) fun g ↦ by
    ext
    simp
  rw [← e.isAbsolutelyIrreducible_iff]
  exact ⟨fun h ↦ (isAbsolutelyIrreducible_baseChange_of_baseChange h).isIrreducible, fun h ↦
    isAbsolutelyIrreducible_baseChange_of_baseChange h.isAbsolutelyIrreducible⟩

/-- **A representation `ρ : G → GL_n(k)` is absolutely irreducible exactly when it is irreducible
after extending the codomain to `GL_n(K)`** (LMFDB `modlgal.absolutely_irreducible`, with `k = 𝔽_ℓ`
and `K` its algebraic closure). -/
lemma isAbsolutelyIrreducible_ofGL_iff (ρ : G →* GL n k) : (ofGL ρ).IsAbsolutelyIrreducible ↔
    (ofGL ((GeneralLinearGroup.map (algebraMap k K)).comp ρ)).IsIrreducible := by
  let e : ((ofGL ρ).baseChange K).Equiv (ofGL ((GeneralLinearGroup.map (algebraMap k K)).comp ρ)) :=
    .mk (piScalarRight k K K n) fun g ↦ by
      ext i j
      simp [Algebra.smul_def, mulVec, dotProduct, Pi.single_apply]
  exact ((ofGL ρ).isAbsolutelyIrreducible_iff_isIrreducible_baseChange K).trans
    ⟨e.isIrreducible, e.symm.isIrreducible⟩

end Representation
