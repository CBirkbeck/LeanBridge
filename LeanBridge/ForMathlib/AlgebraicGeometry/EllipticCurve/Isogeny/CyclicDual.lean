import LeanBridge.ForMathlib.AlgebraicGeometry.EllipticCurve.Isogeny.CyclicFactor
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Dual.Add

/-!
# The dual of a cyclic isogeny

The dual `φ̂` of a cyclic isogeny `φ : W₁ → W₂` of elliptic curves over a field `K` is cyclic.
Otherwise `φ̂ = p • χ` for an isogeny `χ` and a prime `p` that is not zero in `K`
(`TauCeti.Isogeny.exists_ofIsogeny_eq_zsmul_of_not_isCyclic`). Taking duals is additive, so
`φ = p • χ̂`, and a cyclic isogeny is no such multiple (`TauCeti.Isogeny.IsCyclic.natAbs_eq_one`).

## Main results

* `TauCeti.Isogeny.IsCyclic.dual`: the dual of a cyclic isogeny is cyclic.

## References

* [J. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], III.6.2.
-/

namespace TauCeti.Isogeny

variable {K : Type*} [Field K] {W₁ W₂ : WeierstrassCurve.Affine K} [W₁.IsElliptic] [W₂.IsElliptic]
  {φ : Isogeny W₁ W₂}

/-- **The dual of a cyclic isogeny is cyclic**: if the dual `φ̂` is not cyclic, then `φ̂ = p • χ`
for a prime `p` that is not zero in `K`, so `φ = p • χ̂` is not cyclic. -/
lemma IsCyclic.dual (hφ : φ.IsCyclic) : φ.dual.IsCyclic := by
  by_contra h
  rcases exists_ofIsogeny_eq_zsmul_of_not_isCyclic h with ⟨p, hp, hpK, χ, hχ⟩
  refine hp.ne_one <| hφ.natAbs_eq_one (n := p) (f := (Hom.ofIsogeny χ).dual) (by simpa) ?_
  rw [← Hom.dual_zsmul, ← hχ, Hom.dual_ofIsogeny, dual_dual]

end TauCeti.Isogeny
