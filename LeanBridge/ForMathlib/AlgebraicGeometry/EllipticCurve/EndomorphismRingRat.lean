import LeanBridge.ForMathlib.AlgebraicGeometry.EllipticCurve.ComplexMultiplication.Basic
import LeanBridge.ForMathlib.AlgebraicGeometry.EllipticCurve.Isogeny.InvariantDifferentialScalar

/-!
# The endomorphism ring of an elliptic curve over `ℚ`

The endomorphism ring (LMFDB `ec.q.endomorphism_ring`) of an elliptic curve `E` over a field `K` is
the ring of its endomorphisms defined over `K`, Tau Ceti's `TauCeti.Isogeny.Hom E E`, with addition
the group law on morphisms and multiplication composition. For an elliptic curve over `ℚ` it is
`ℤ`: every endomorphism is the multiplication-by-`m` map `[m]` for a unique integer `m`.

The proof reads an endomorphism `f` through the constant `c(f) ∈ ℚ` by which it scales the
invariant differential, `f^*ω = c(f) ω` (`WeierstrassCurve.Affine.invariantDifferentialScalar`).
The map `f ↦ c(f)` is an injective ring homomorphism `End(E) → ℚ`, and `c(f)` is a root of the
monic integer polynomial `X² - t X + deg f`, so it is an integer `m`, since `ℤ` is integrally
closed. Then `f` and `[m]` have the same constant, so `f = [m]`.

## Main definitions

* `WeierstrassCurve.intRingEquivOfRat` (LMFDB `ec.q.endomorphism_ring`): the ring isomorphism
  `ℤ ≃+* End(E)`, `m ↦ [m]`, for an elliptic curve `E` over `ℚ`.

## Main results

* `WeierstrassCurve.bijective_intCast_of_rat` (LMFDB `ec.q.endomorphism_ring`): every endomorphism
  of an elliptic curve over `ℚ` is multiplication by a unique integer.
* `WeierstrassCurve.pointMap_intRingEquivOfRat`: the integer `m` acts on points as `P ↦ m • P`.
* `WeierstrassCurve.not_hasCM_of_rat`: an elliptic curve over `ℚ` has no complex multiplication over
  `ℚ`.

## References

* [J. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], III.4, III.5 and III.9.
-/

open TauCeti Isogeny

namespace WeierstrassCurve

variable (W : WeierstrassCurve ℚ) [W.IsElliptic] (m : ℤ)

lemma intCast_num_invariantDifferentialScalar (f : Hom W.toAffine W.toAffine) :
    ((Affine.invariantDifferentialScalar f).num : Hom W.toAffine W.toAffine) = f := by
  rcases IsIntegrallyClosed.isIntegral_iff.mp <| (mem_integralClosure_iff ℤ ℚ).mp <|
    Affine.invariantDifferentialScalar_mem_integralClosure f with ⟨n, hn⟩
  refine Affine.invariantDifferentialScalarHom_injective W.toAffine ?_
  rw [map_intCast, Affine.invariantDifferentialScalarHom_apply, ← hn, algebraMap_int_eq,
    Int.coe_castRingHom, Rat.num_intCast]

/-- **The endomorphism ring of an elliptic curve over `ℚ` is `ℤ`** (LMFDB
`ec.q.endomorphism_ring`): every endomorphism of `W` defined over `ℚ` is the multiplication-by-`m`
map `[m]` for a unique integer `m`. -/
lemma bijective_intCast_of_rat : Function.Bijective ((↑) : ℤ → Hom W.toAffine W.toAffine) :=
  ⟨Int.cast_injective, fun f ↦ ⟨_, W.intCast_num_invariantDifferentialScalar f⟩⟩

/-- The **ring isomorphism `ℤ ≃+* End(E)`** (LMFDB `ec.q.endomorphism_ring`) of an elliptic curve
`E` over `ℚ`, sending `m` to the multiplication-by-`m` map `[m]`
(`WeierstrassCurve.pointMap_intRingEquivOfRat`). -/
noncomputable def intRingEquivOfRat : ℤ ≃+* Hom W.toAffine W.toAffine :=
  RingEquiv.ofBijective (Int.castRingHom _) W.bijective_intCast_of_rat

@[simp]
lemma intRingEquivOfRat_apply : W.intRingEquivOfRat m = m :=
  rfl

/-- **The integer `m` acts on points as the multiplication-by-`m` map** `P ↦ m • P`. -/
lemma pointMap_intRingEquivOfRat (P : W.toAffine.Point) :
    (W.intRingEquivOfRat m).pointMap P = m • P := by
  rw [intRingEquivOfRat_apply, ← zsmul_one, Hom.zsmul_pointMap, Hom.one_def, Hom.id_pointMap]

/-- **An elliptic curve over `ℚ` has no complex multiplication over `ℚ`**
(`WeierstrassCurve.HasCM`): all its endomorphisms over `ℚ` are integers. -/
lemma not_hasCM_of_rat : ¬W.HasCM :=
  fun ⟨f, hf⟩ ↦ hf (W.bijective_intCast_of_rat.2 f)

end WeierstrassCurve
