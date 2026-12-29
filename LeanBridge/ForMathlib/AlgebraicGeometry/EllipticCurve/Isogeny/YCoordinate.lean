import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.GenericPoint.Reduction
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.LeadingTerm
import TauCeti.RingTheory.Polynomial.Wronskian
import TauCeti.RingTheory.Valuation.EqMod

/-!
# The `y`-coordinate of an isogeny on points

Let `φ : W₁ → W₂` be an isogeny of elliptic curves over a field `F` that scales the invariant
differential `ω = dx / (2y + a₁x + a₃)` by `c ∈ F`, so that `φ^*ω₂ = c ω₁`. The `x`-coordinate of
`φ` is a rational function `N(x) / D(x)` of `x`, in lowest terms (Tau Ceti's
`TauCeti.Isogeny.xRatFunc`), also on points: `φ(x₁, y₁) = (x₂, y₂)` has `x₂ = N(x₁) / D(x₁)` (Tau
Ceti's `TauCeti.Isogeny.xCoord_pointMap_ofIsogeny_some`). This file gives the `y`-coordinate on
points: with the Wronskian `w = D N' - D' N`,

  `w(x₁) (2y₁ + a₁x₁ + a₃) = c D(x₁)² (2y₂ + a₁'x₂ + a₃')`.

This is Tau Ceti's Wronskian identity in the function field of `W₁`
(`TauCeti.Isogeny.aeval_wronskian_xRatFunc_mul_invariantDifferentialDenom`), reduced at the place of
the point `(x₁, y₁)`: the pairs `(f, a)` of a function `f` and a constant `a` such that `f - a`
vanishes at that place form a ring, which contains the pairs of the coordinates of `W₁` and of the
pulled back coordinates of `W₂` with their values. Unlike the identity of the squares of both sides
(`TauCeti.Isogeny.eval_wronskian_xRatFunc_sq_mul_eval_Ψ₂Sq`), it determines `y₂`, not only up to the
sign of `φ`.

For `c ≠ 0` in characteristic different from `2`, the Wronskian has degree `2 deg D` and the same
leading coefficient as `N`, since `deg N = deg D + 1` and `D` is monic.

## Main results

* `WeierstrassCurve.Affine.eval_wronskian_xRatFunc_mul`: the `y`-coordinate of `φ(x₁, y₁)`.
* `WeierstrassCurve.Affine.natDegree_wronskian_xRatFunc` and
  `WeierstrassCurve.Affine.leadingCoeff_wronskian_xRatFunc`: the degree and the leading coefficient
  of the Wronskian.

## References

* [J. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], III.4 and III.5.
-/

open Polynomial TauCeti Isogeny Valuation

namespace WeierstrassCurve.Affine

variable {F : Type*} [Field F] {W₁ W₂ : Affine F} [W₁.IsElliptic] [W₂.IsElliptic]
  {φ : Isogeny W₁ W₂} {c x₁ y₁ x₂ y₂ : F}

/-- **The `y`-coordinate of an isogeny on points**: if `φ^*ω₂ = c ω₁` and `φ(x₁, y₁) = (x₂, y₂)`,
then `w(x₁) (2y₁ + a₁x₁ + a₃) = c D(x₁)² (2y₂ + a₁'x₂ + a₃')`, where `N / D` is the `x`-coordinate
of `φ` in lowest terms and `w = D N' - D' N` is its Wronskian. -/
lemma eval_wronskian_xRatFunc_mul [DecidableEq F]
    (hc : φ.pullbackDifferential W₂.invariantDifferential = c • W₁.invariantDifferential)
    {h₁ : W₁.Nonsingular x₁ y₁} {h₂ : W₂.Nonsingular x₂ y₂}
    (h : (Hom.ofIsogeny φ).pointMap (.some x₁ y₁ h₁) = .some x₂ y₂ h₂) :
    (wronskian φ.xRatFunc.denom φ.xRatFunc.num).eval x₁ * (2 * y₁ + W₁.a₁ * x₁ + W₁.a₃) =
      c * φ.xRatFunc.denom.eval x₁ ^ 2 * (2 * y₂ + W₂.a₁ * x₂ + W₂.a₃) := by
  let P : Place F W₁.FunctionField := .ofPrime F _ <| CoordinateRing.pointPlace h₁.left
  rw [Hom.pointMap_eq_iff, Point.equivBaseChangeSelf_some, Hom.tautologicalPoint_ofIsogeny,
    ← Point.some_coords <| CoordinatePullback.tautologicalPoint_ne_zero _,
    coe_pointEquivDegreeOnePlace_some, some_sub_baseChange_mem_polePoints_iff,
    CoordinatePullback.xCoord_tautologicalPoint, CoordinatePullback.yCoord_tautologicalPoint,
    ← AdjoinRoot.mk_C, ← AdjoinRoot.mk_X, ← CoordinateRing.mk, ← fieldPullback_algebraMap,
    ← fieldPullback_algebraMap, ← genericX_def, ← genericY_def] at h
  let S : Subring (W₁.FunctionField × F) := P.valuation.eqModSubring (.fst ..)
    ((algebraMap F _).comp <| .snd ..) fun p ↦
      IsTrivialOn.valuation_algebraMap_le_one P.valuation p.2
  have hC (a : F) : (algebraMap F W₁.FunctionField a, a) ∈ S := mem_eqModSubring.mpr <| by simp
  have hX : (W₁.genericX, x₁) ∈ S := valuation_pointPlace_genericX_sub_lt_one W₁ h₁.left
  have hY : (W₁.genericY, y₁) ∈ S := valuation_pointPlace_genericY_sub_lt_one W₁ h₁.left
  have hX' : (φ.fieldPullback W₂.genericX, x₂) ∈ S := h.left
  have hY' : (φ.fieldPullback W₂.genericY, y₂) ∈ S := h.right
  have hp (p : F[X]) : (aeval W₁.genericX p, p.eval x₁) ∈ S := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simpa using S.add_mem hp hq
    | monomial n a => simpa using S.mul_mem (hC a) <| S.pow_mem hX n
  have hd₁ : (W₁.invariantDifferentialDenom, 2 * y₁ + W₁.a₁ * x₁ + W₁.a₃) ∈ S := by
    simpa [invariantDifferentialDenom_def, two_mul] using
      S.add_mem (S.add_mem (S.add_mem hY hY) <| S.mul_mem (hC W₁.a₁) hX) <| hC W₁.a₃
  have hd₂ : (φ.fieldPullback W₂.invariantDifferentialDenom, 2 * y₂ + W₂.a₁ * x₂ + W₂.a₃) ∈ S := by
    simpa [invariantDifferentialDenom_def, two_mul] using
      S.add_mem (S.add_mem (S.add_mem hY' hY') <| S.mul_mem (hC W₂.a₁) hX') <| hC W₂.a₃
  have hS {f a} (hf : (f, a) ∈ S) : P.valuation (f - algebraMap F _ a) < 1 := hf
  clear_value S
  refine P.eq_of_valuation_sub_lt_one (hS <| S.mul_mem (hp _) hd₁) ?_
  rw [aeval_wronskian_xRatFunc_mul_invariantDifferentialDenom hc]
  exact hS <| S.mul_mem (S.mul_mem (hC c) <| S.pow_mem (hp _) 2) hd₂

lemma coeff_wronskian_xRatFunc
    (hc : φ.pullbackDifferential W₂.invariantDifferential = c • W₁.invariantDifferential)
    (hc0 : c ≠ 0) (h2 : (2 : F) ≠ 0) : (wronskian φ.xRatFunc.denom φ.xRatFunc.num).coeff
      (2 * φ.xRatFunc.denom.natDegree) = φ.xRatFunc.num.leadingCoeff := by
  rw [two_mul, ← Nat.add_sub_cancel_right (_ + _) 1, add_assoc,
    ← natDegree_num_xRatFunc_eq_succ_of_eq_smul hc hc0 h2,
    coeff_wronskian_natDegree_add_natDegree_sub_one,
    natDegree_num_xRatFunc_eq_succ_of_eq_smul hc hc0 h2, φ.xRatFunc.monic_denom.leadingCoeff,
    Nat.cast_succ, add_sub_cancel_left, one_mul, one_mul]

/-- **The degree of the Wronskian of the `x`-coordinate of an isogeny**: if `φ^*ω₂ = c ω₁` with
`c ≠ 0`, and `2 ≠ 0` in `F`, then `D N' - D' N` has degree `2 deg D`. -/
lemma natDegree_wronskian_xRatFunc
    (hc : φ.pullbackDifferential W₂.invariantDifferential = c • W₁.invariantDifferential)
    (hc0 : c ≠ 0) (h2 : (2 : F) ≠ 0) :
    (wronskian φ.xRatFunc.denom φ.xRatFunc.num).natDegree = 2 * φ.xRatFunc.denom.natDegree := by
  refine natDegree_eq_of_le_of_coeff_ne_zero ?_ ?_
  · have h : (wronskian φ.xRatFunc.denom φ.xRatFunc.num).natDegree < φ.xRatFunc.denom.natDegree +
        φ.xRatFunc.num.natDegree :=
      natDegree_wronskian_lt_add <| wronskian_xRatFunc_ne_zero hc hc0
    rw [natDegree_num_xRatFunc_eq_succ_of_eq_smul hc hc0 h2] at h
    omega
  · rw [coeff_wronskian_xRatFunc hc hc0 h2]
    exact leadingCoeff_ne_zero.mpr <|
      ne_zero_of_natDegree_gt φ.natDegree_denom_lt_natDegree_num_xRatFunc

/-- **The leading coefficient of the Wronskian of the `x`-coordinate of an isogeny**: if
`φ^*ω₂ = c ω₁` with `c ≠ 0`, and `2 ≠ 0` in `F`, then `D N' - D' N` has the same leading coefficient
as `N`. -/
lemma leadingCoeff_wronskian_xRatFunc
    (hc : φ.pullbackDifferential W₂.invariantDifferential = c • W₁.invariantDifferential)
    (hc0 : c ≠ 0) (h2 : (2 : F) ≠ 0) :
    (wronskian φ.xRatFunc.denom φ.xRatFunc.num).leadingCoeff = φ.xRatFunc.num.leadingCoeff := by
  rw [leadingCoeff, natDegree_wronskian_xRatFunc hc hc0 h2, coeff_wronskian_xRatFunc hc hc0 h2]

end WeierstrassCurve.Affine
