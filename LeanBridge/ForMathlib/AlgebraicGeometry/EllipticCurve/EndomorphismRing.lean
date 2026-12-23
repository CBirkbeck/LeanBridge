import LeanBridge.ForMathlib.AlgebraicGeometry.EllipticCurve.ComplexMultiplication.Basic
import LeanBridge.ForMathlib.AlgebraicGeometry.EllipticCurve.Isogeny.EndomorphismCharZero
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import TauCeti.NumberTheory.NumberField.Global.Orders.Basic

/-!
# The endomorphism ring of an elliptic curve

The endomorphism ring (LMFDB `ec.endomorphism_ring`) of an elliptic curve `E` over a field `F` is
the ring `TauCeti.Isogeny.Hom E E` of its endomorphisms defined over `F`. Unless `E` has complex
multiplication over `F` (`WeierstrassCurve.HasCM`), every endomorphism is a multiplication-by-`m`
map `[m]`, and `m ↦ [m]` is a ring isomorphism `ℤ ≃+* End(E)`, over every field.

In characteristic zero, `End(E)` is a commutative domain, free of finite rank over `ℤ`, and of rank
`2` with complex multiplication (Silverman III.9.4, `EndomorphismCharZero.lean`). So it is an order
of its fraction field, a number field, which is `ℚ` without complex multiplication and quadratic
with it. The quadratic field is imaginary: for an endomorphism `w` that is not an integer, with
trace `t`, the endomorphism `u = 2 w - t` is nonzero and anti-self-dual, so that `u² = -deg u` is a
negative integer, and no ring homomorphism from `End(E)` to `ℝ` exists. So in characteristic zero
`End(E)` is `ℤ`, unless `E` has complex multiplication over `F`, in which case it is an order in an
imaginary quadratic field. Applied to the base change of `E` to a separable closure of `F`, this
also describes the geometric endomorphism ring `WeierstrassCurve.GeometricEnd`.

The fraction field is formed with the commutative ring structure that Mathlib's scoped instances of
`IsMulCommutative` give `End(E)`, so its algebra structure over `End(E)` needs
`open scoped IsMulCommutative`.

The geometric endomorphism ring of an elliptic curve over `ℚ` with potential complex multiplication
(`WeierstrassCurve.HasGeometricCM`) has class number one, by the theory of complex multiplication
(`GeometricDescent.lean`). That it is one of the thirteen orders of class number one is not proved:
it needs the hard half of the class number one theorem.

## Main definitions

* `WeierstrassCurve.intRingEquivOfNotHasCM` (LMFDB `ec.endomorphism_ring`): the ring isomorphism
  `ℤ ≃+* End(E)`, `m ↦ [m]`, without complex multiplication over `F`.
* `WeierstrassCurve.EndFractionField` (LMFDB `ec.endomorphism_ring`): the fraction field of the
  endomorphism ring in characteristic zero, a number field.
* `WeierstrassCurve.endOrder` (LMFDB `ec.endomorphism_ring`): the endomorphism ring as an order of
  its fraction field.
* `WeierstrassCurve.endOrderEquiv` (LMFDB `ec.endomorphism_ring`): the ring isomorphism of `End(E)`
  with this order.

## Main results

* `WeierstrassCurve.pointMap_intRingEquivOfNotHasCM`: the integer `m` acts on points as
  `P ↦ m • P`.
* `WeierstrassCurve.HasCM.isEmpty_ringHom_real`: with complex multiplication, there is no ring
  homomorphism from `End(E)` to `ℝ`.
* `WeierstrassCurve.finrank_endFractionField_eq_two` (LMFDB `ec.endomorphism_ring`): with complex
  multiplication, the fraction field is quadratic.
* `WeierstrassCurve.isTotallyComplex_endFractionField` (LMFDB `ec.endomorphism_ring`): with complex
  multiplication, the fraction field is totally complex, so imaginary quadratic.
* `WeierstrassCurve.finrank_endFractionField_eq_one`: without complex multiplication, the fraction
  field is `ℚ`.
* The instance `NumberField W.EndFractionField`.

## References

* [J. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], III.4, III.6 and III.9.
-/

open Module NumberField InfinitePlace TauCeti Isogeny GlobalNumberFields

open scoped IsMulCommutative

namespace WeierstrassCurve

/-- The **ring isomorphism `ℤ ≃+* End(E)`** (LMFDB `ec.endomorphism_ring`) of an elliptic curve `E`
without complex multiplication over its field of definition (`WeierstrassCurve.HasCM`), over every
field: every endomorphism is the multiplication-by-`m` map `[m]` for a unique integer `m`, the
endomorphism ring having characteristic zero. -/
noncomputable def intRingEquivOfNotHasCM {F : Type*} [Field F] (W : WeierstrassCurve F)
    [W.IsElliptic] (hW : ¬W.HasCM) : ℤ ≃+* Hom W.toAffine W.toAffine :=
  RingEquiv.ofBijective (Int.castRingHom _) ⟨Int.cast_injective, not_exists_not.mp hW⟩

@[simp]
lemma intRingEquivOfNotHasCM_apply {F : Type*} [Field F] (W : WeierstrassCurve F) [W.IsElliptic]
    (hW : ¬W.HasCM) (m : ℤ) : W.intRingEquivOfNotHasCM hW m = m :=
  rfl

/-- **The integer `m` acts on points as the multiplication-by-`m` map** `P ↦ m • P`. -/
lemma pointMap_intRingEquivOfNotHasCM {F : Type*} [Field F] [DecidableEq F]
    (W : WeierstrassCurve F) [W.IsElliptic] (hW : ¬W.HasCM) (m : ℤ) (P : W.toAffine.Point) :
    (W.intRingEquivOfNotHasCM hW m).pointMap P = m • P := by
  rw [intRingEquivOfNotHasCM_apply, ← zsmul_one, Hom.zsmul_pointMap, Hom.one_def, Hom.id_pointMap]

variable {F : Type*} [Field F] (W : WeierstrassCurve F) [W.IsElliptic] [CharZero F]

/-- The **fraction field of the endomorphism ring** (LMFDB `ec.endomorphism_ring`) of an elliptic
curve `W` over a field of characteristic zero, where the endomorphism ring is a commutative domain
(`WeierstrassCurve.Affine.invariantDifferentialScalarHom_injective`). It is a number field, `ℚ`
without complex multiplication (`WeierstrassCurve.finrank_endFractionField_eq_one`) and imaginary
quadratic with it (`WeierstrassCurve.finrank_endFractionField_eq_two`,
`WeierstrassCurve.isTotallyComplex_endFractionField`), and the endomorphism ring is an order of it
(`WeierstrassCurve.endOrderEquiv`). -/
def EndFractionField : Type _ :=
  FractionRing (Hom W.toAffine W.toAffine)

noncomputable instance : Field W.EndFractionField :=
  inferInstanceAs (Field (FractionRing (Hom W.toAffine W.toAffine)))

instance : CharZero W.EndFractionField :=
  inferInstanceAs (CharZero (FractionRing (Hom W.toAffine W.toAffine)))

noncomputable instance : Algebra (Hom W.toAffine W.toAffine) W.EndFractionField :=
  inferInstanceAs (Algebra _ (FractionRing (Hom W.toAffine W.toAffine)))

instance : IsFractionRing (Hom W.toAffine W.toAffine) W.EndFractionField :=
  inferInstanceAs (IsFractionRing _ (FractionRing (Hom W.toAffine W.toAffine)))

lemma finrank_endFractionField :
    finrank ℚ W.EndFractionField = finrank ℤ (Hom W.toAffine W.toAffine) :=
  IsFractionRing.finrank_eq ℤ ℚ _ _

instance : NumberField W.EndFractionField where
  to_finiteDimensional := finite_of_finrank_pos <| W.finrank_endFractionField ▸ finrank_pos

/-- The **endomorphism ring as an order** (LMFDB `ec.endomorphism_ring`) of its fraction field
`WeierstrassCurve.EndFractionField`: its image in the fraction field, which is finitely generated
over `ℤ` and spans the field over `ℚ` (Tau Ceti's
`TauCeti.GlobalNumberFields.NumberFieldOrder.ofIsFractionRing`). -/
noncomputable def endOrder : NumberFieldOrder W.EndFractionField :=
  NumberFieldOrder.ofIsFractionRing (Hom W.toAffine W.toAffine) W.EndFractionField

/-- **The endomorphism ring is an order of its fraction field** (LMFDB `ec.endomorphism_ring`): in
characteristic zero, the endomorphism ring of an elliptic curve `W` is isomorphic to the order
`WeierstrassCurve.endOrder` of the number field `WeierstrassCurve.EndFractionField`, which is
imaginary quadratic when `W` has complex multiplication over its field of definition
(`WeierstrassCurve.finrank_endFractionField_eq_two`,
`WeierstrassCurve.isTotallyComplex_endFractionField`) and `ℚ` otherwise. An endomorphism goes to its
image in the fraction field (`WeierstrassCurve.coe_endOrderEquiv`). -/
noncomputable def endOrderEquiv : Hom W.toAffine W.toAffine ≃+* W.endOrder.toSubalgebra :=
  NumberFieldOrder.ofIsFractionRingEquiv _ _

@[simp]
lemma coe_endOrderEquiv (f : Hom W.toAffine W.toAffine) :
    (W.endOrderEquiv f : W.EndFractionField) = algebraMap _ _ f :=
  rfl

variable {W} in
/-- **With complex multiplication, the endomorphism ring has no ring homomorphism to `ℝ`**, in
characteristic zero: if `w` is an endomorphism that is not an integer, with trace `t`, then
`u = 2 w - t` is nonzero (`WeierstrassCurve.Affine.two_nsmul_sub_polar_smul_one_ne_zero`) and
anti-self-dual (Tau Ceti's `TauCeti.Isogeny.Hom.dual_two_nsmul_sub_polar_smul_one`), so that
`u² = -deg u` with `deg u > 0`, which has no real solution. -/
lemma HasCM.isEmpty_ringHom_real (hW : W.HasCM) : IsEmpty (Hom W.toAffine W.toAffine →+* ℝ) := by
  rcases hW with ⟨w, hw⟩
  refine ⟨fun φ ↦ ?_⟩
  let u : Hom W.toAffine W.toAffine := 2 • w -
    QuadraticMap.polar (fun h : Hom W.toAffine W.toAffine ↦ (h.degree : ℤ)) w 1 • 1
  have hu : φ u * φ u = -(u.degree : ℝ) := by
    rw [← map_mul, Hom.mul_self_eq_neg_degree_of_dual_eq_neg w.dual_two_nsmul_sub_polar_smul_one,
      map_neg, map_zsmul, map_one, zsmul_eq_mul, mul_one, Int.cast_natCast]
  have hd : (0 : ℝ) < u.degree := Nat.cast_pos.mpr <| Nat.pos_of_ne_zero <|
    u.degree_eq_zero_iff.not.mpr (Affine.two_nsmul_sub_polar_smul_one_ne_zero hw)
  linarith [mul_self_nonneg (φ u)]

variable {W} in
/-- **With complex multiplication, the fraction field of the endomorphism ring is quadratic** (LMFDB
`ec.endomorphism_ring`), in characteristic zero: the endomorphism ring has rank `2` over `ℤ`
(Silverman III.9.4, `WeierstrassCurve.Affine.finrank_hom_eq_two`). -/
lemma finrank_endFractionField_eq_two (hW : W.HasCM) : finrank ℚ W.EndFractionField = 2 :=
  hW.elim fun _ hw ↦ W.finrank_endFractionField.trans (Affine.finrank_hom_eq_two hw)

variable {W} in
/-- **With complex multiplication, the fraction field of the endomorphism ring is totally complex**
(LMFDB `ec.endomorphism_ring`), in characteristic zero: a real place would give a ring homomorphism
from the endomorphism ring to `ℝ`. With `WeierstrassCurve.finrank_endFractionField_eq_two`, the
field is imaginary quadratic. -/
lemma isTotallyComplex_endFractionField (hW : W.HasCM) : IsTotallyComplex W.EndFractionField :=
  ⟨fun _ ↦ not_isReal_iff_isComplex.mp fun hv ↦ hW.isEmpty_ringHom_real.false
    ((embedding_of_isReal hv).comp (algebraMap _ _))⟩

variable {W} in
/-- **Without complex multiplication, the fraction field of the endomorphism ring is `ℚ`**, in
characteristic zero: the endomorphism ring is `ℤ` (`WeierstrassCurve.intRingEquivOfNotHasCM`). -/
lemma finrank_endFractionField_eq_one (hW : ¬W.HasCM) : finrank ℚ W.EndFractionField = 1 :=
  W.finrank_endFractionField.trans <|
    (W.intRingEquivOfNotHasCM hW).toAddEquiv.toIntLinearEquiv.finrank_eq.symm.trans (finrank_self ℤ)

end WeierstrassCurve
