import LeanBridge.ForMathlib.NumberTheory.ModularForms.Twist.Minimal
import LeanBridge.ForMathlib.NumberTheory.ModularForms.Twist.Uniqueness

/-!
# Minimal newforms, with the twists of all levels and weights

A newform is *minimal* (LMFDB `cmf.minimal`) if it is not a twist of a newform of lower level.
LeanBridge's `HeckeRing.GL2.Newform.IsMinimal` reads "twist" as twist equivalence
(`HeckeRing.GL2.Newform.IsTwistEquivalent`, a condition on `a_p` at almost all primes) and takes the
newforms of lower level of the weight of `f`. This file proves that it is the knowl's notion with
the LMFDB's twist (`HeckeRing.GL2.Newform.IsTwistBy`, LMFDB `cmf.twist`): `f` is minimal exactly
when there are no newform `g` of lower level, of any weight, and no character `ψ` with `f = g ⊗ ψ`.

A twist `g ⊗ ψ` has the weight of `g` (`HeckeRing.GL2.Newform.IsTwistBy.weight_eq`), and between
newforms of the same weight twist equivalence is the relation `f = g ⊗ ψ` for some `ψ`
(`HeckeRing.GL2.Newform.isTwistEquivalent_iff_exists_isTwistBy`), by strong multiplicity one across
levels. So the characterisation of minimal newforms as the twist minimal ones
(`HeckeRing.GL2.Newform.isMinimal_iff_isTwistMinimal`) holds for the knowl's notion too.

## Main results

* `HeckeRing.GL2.Newform.isMinimal_iff_not_exists_isTwistBy` (LMFDB `cmf.minimal`): a newform is
  minimal exactly when it is not a twist `g ⊗ ψ` of a newform `g` of lower level and of any weight.
-/

namespace HeckeRing.GL2.Newform

variable {N : ℕ} [NeZero N] {k : ℤ} {f : Newform N k}

/-- **Minimal newforms are the LMFDB's** (LMFDB `cmf.minimal`): a newform `f` of level `N` is
minimal exactly when it is not the twist `g ⊗ ψ` of a newform `g` of a level `L < N` and of any
weight `k'` by a character `ψ`, primitive and of positive modulus as `IsTwistBy` requires. -/
lemma isMinimal_iff_not_exists_isTwistBy : f.IsMinimal ↔ ¬∃ (L : ℕ+) (k' : ℤ) (g : Newform L k')
    (M : ℕ) (ψ : DirichletCharacter ℂ M), (L : ℕ) < N ∧ g.IsTwistBy ψ f := by
  refine ⟨fun hf ⟨L, k', g, M, ψ, hL, hgf⟩ ↦ ?_, fun h ⟨L, g, hL, hgf⟩ ↦ ?_⟩
  · rcases hgf.weight_eq with rfl
    exact hf ⟨L, g, hL, hgf.isTwistEquivalent⟩
  · rcases isTwistEquivalent_iff_exists_isTwistBy.mp hgf with ⟨M, ψ, hgf'⟩
    exact h ⟨L, k, g, M, ψ, hL, hgf'⟩

end HeckeRing.GL2.Newform
