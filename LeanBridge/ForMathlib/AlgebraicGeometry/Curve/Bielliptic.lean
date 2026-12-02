import LeanBridge.ForMathlib.AlgebraicGeometry.Curve.AutomorphismFixedPoints
import LeanBridge.ForMathlib.AlgebraicGeometry.Curve.GonalityBaseChange
import LeanBridge.ForMathlib.FieldTheory.FunctionField.Bielliptic

/-!
# Bielliptic curves

A smooth projective algebraic curve `X` over a field `K`, of genus `g ≥ 2`, is bielliptic (LMFDB
`ag.bielliptic_curve`) if its base change `X_K̄` to the algebraic closure `K̄` of `K` admits a
2-to-1 map onto an elliptic curve. As in the literature (Harris–Silverman; Bars, Definition 2.9;
Badr–Bars, Definition 1.5, where the notion with the map defined over `K` is called bielliptic over
`K`; Jeon–Kim–Schweizer), the notion is geometric, and so are the LMFDB's three equivalent
conditions, read over `K̄`:

1. `X_K̄` admits a 2-to-1 map onto an elliptic curve;
2. some involution `w` of `X_K̄`, a bielliptic involution, has a quotient curve `X_K̄ / ⟨w⟩` of
   genus one;
3. some involution `w` of `X_K̄` has exactly `2g - 2` fixed points.

The involutions are automorphisms of `X_K̄` over `K̄`, not necessarily defined over `K`, and no
rational point is asked of the quotient `X_K̄ / ⟨w⟩`. The first two conditions are equivalent, and
the third is equivalent to them in characteristic other than two. The fixed points of an involution
`w` are the ramification points of `X_K̄ → X_K̄ / ⟨w⟩`, finitely many, each ramified of index two.
In characteristic other than two they are tamely ramified, and by the Riemann–Hurwitz formula `w`
has `r` fixed points with `r + 4g' = 2g + 2`, where `g'` is the genus of `X_K̄ / ⟨w⟩`. In
characteristic two they are wildly ramified, each contributes at least two to the different, and a
bielliptic involution has at most `g - 1 < 2g - 2` fixed points.

As for hyperelliptic curves (`AlgebraicGeometry.Scheme.IsHyperellipticCurveOver`), projectivity is
stated as properness, the genus of `X` is the genus of the function field `K̄(X_K̄)` over `K̄`, and
the 2-to-1 map is read off `K̄(X_K̄)`: it contains a subfield `K̄(E)` of index two that is an
elliptic function field, Tau Ceti's `TauCeti.IsEllipticFunctionField`. The involutions are
automorphisms of `X_K̄` as a scheme over `K̄` (LMFDB `g2c.aut_grp`), the quotient curves are
LeanBridge's `AlgebraicGeometry.Scheme.IsQuotientCurve` (LMFDB `ag.quotient_curve`), whose genus is
again that of the function field, and the fixed points of `w` are the closed points of `X_K̄` that
it fixes. The instances `IsProper` and `Smooth` of `X_K̄ ↘ Spec K̄` carry properness and smoothness
over to the base change, so that `X_K̄` is a smooth proper curve over `K̄`. Its automorphisms are
then the `K̄`-automorphisms of `K̄(X_K̄)`, each quotient curve by a group `H` has the genus of the
fixed field of `H`, and an automorphism fixes as many closed points of `X_K̄` as places of
`K̄(X_K̄)` (`LeanBridge.genus_functionField_eq_of_isQuotientCurve` and
`LeanBridge.encard_setOf_isClosed_and_left_apply_eq`), so that the three conditions become those of
`LeanBridge.isBiellipticFunctionField_iff_exists_isBiellipticInvolution` and
`LeanBridge.isBiellipticFunctionField_iff_exists_ncard_fixedBy`.

## Main definitions

* `AlgebraicGeometry.Scheme.IsBiellipticCurveOver` (LMFDB `ag.bielliptic_curve`).
* `AlgebraicGeometry.Scheme.IsBiellipticInvolution` (LMFDB `ag.bielliptic_curve`).

## Main results

* `AlgebraicGeometry.Scheme.isBiellipticInvolution_iff_autMulEquivAlgEquiv`: an automorphism of
  `X_K̄` is a bielliptic involution if and only if its action on `K̄(X_K̄)` is one.
* `AlgebraicGeometry.Scheme.isBiellipticCurveOver_iff_exists_isBiellipticInvolution` (LMFDB
  `ag.bielliptic_curve`, the first and second conditions): a smooth proper algebraic curve is
  bielliptic if and only if its genus is at least two and `X_K̄` has a bielliptic involution.
* `AlgebraicGeometry.Scheme.isBiellipticInvolution_iff_ncard` (LMFDB `ag.bielliptic_curve`, the
  second and third conditions): in characteristic other than two, an involution of `X_K̄` is
  bielliptic if and only if it has exactly `2g - 2` fixed points.
* `AlgebraicGeometry.Scheme.isBiellipticCurveOver_iff_exists_ncard` (LMFDB `ag.bielliptic_curve`,
  the first and third conditions): in characteristic other than two, a smooth proper algebraic curve
  is bielliptic if and only if its genus is at least two and some involution of `X_K̄` has exactly
  `2g - 2` fixed points.
* `AlgebraicGeometry.Scheme.IsBiellipticInvolution.encard_add_one_le`: in characteristic two, a
  bielliptic involution has at most `g - 1` fixed points, fewer than the `2g - 2` of the third
  condition.

## References

* J. Harris and J. H. Silverman, *Bielliptic curves and symmetric products*, Proc. Amer. Math. Soc.
  112 (1991), 347–356.
* Bars, arXiv:1308.3267, Definition 2.9.
* Badr and Bars, arXiv:1805.02978, Definition 1.5.
* Jeon, Kim and Schweizer, arXiv:1709.00510.
* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., GTM 254, Springer, 2009,
  Theorem 3.4.13.
-/

namespace AlgebraicGeometry.Scheme

open CategoryTheory TauCeti AlgebraicGeometry LeanBridge

universe u

variable {K : Type u} [Field K] {X : Scheme.{u}} [X.Over (Spec (.of K))]

variable (K X) in
/-- A **bielliptic curve** over a field `K` (LMFDB `ag.bielliptic_curve`): a smooth projective
algebraic curve over `K` of genus `g ≥ 2` that admits a 2-to-1 map onto an elliptic curve over the
algebraic closure `K̄` of `K`.

Projectivity is stated as properness, which is equivalent for curves. The genus and the 2-to-1 map
are read off the function field `K̄(X_K̄)` of the base change of `X` to `K̄`: it is bielliptic over
`K̄`, of genus at least two with an elliptic subfield of index two. -/
class IsBiellipticCurveOver : Prop extends X.IsAlgebraicCurveOver K, Smooth (X ↘ Spec (.of K)),
    IsProper (X ↘ Spec (.of K)) where
  /-- The function field of the base change to the algebraic closure is bielliptic. -/
  isBiellipticFunctionField :
    IsBiellipticFunctionField (AlgebraicClosure K) (X.geometricBaseChange K).left.functionField

variable (K) in
/-- A **bielliptic involution** (LMFDB `ag.bielliptic_curve`) of a scheme `X` over `K`, such as a
smooth projective curve: an involution `w` of the base change `X_K̄` of `X` to the algebraic closure
`K̄` of `K`, an automorphism of order two of `X_K̄` over `K̄` that need not be defined over `K`,
with a quotient curve `X_K̄ / ⟨w⟩` (LMFDB `ag.quotient_curve`) of genus one. Quotient curves are
unique up to isomorphism, so that every quotient curve of `X_K̄` by `⟨w⟩` then has genus one. -/
def IsBiellipticInvolution (w : Aut (X.geometricBaseChange K)) : Prop :=
  orderOf w = 2 ∧ ∃ (Y : Over (Spec (.of (AlgebraicClosure K)))) (_ : IsIntegral Y.left)
    (π : X.geometricBaseChange K ⟶ Y), IsQuotientCurve (Subgroup.zpowers w) π ∧
      genus (AlgebraicClosure K) Y.left.functionField = 1

variable [IsProper (X ↘ Spec (.of K))] in
instance : IsProper ((X.geometricBaseChange K).left ↘ Spec (.of (AlgebraicClosure K))) :=
  MorphismProperty.of_isPullback (isPullback_geometricBaseChange K X) inferInstance

variable [Smooth (X ↘ Spec (.of K))] in
instance : Smooth ((X.geometricBaseChange K).left ↘ Spec (.of (AlgebraicClosure K))) :=
  MorphismProperty.of_isPullback (isPullback_geometricBaseChange K X) inferInstance

variable [X.IsVarietyOver K] [Smooth (X ↘ Spec (.of K))] in
instance (y : CodimensionOnePoint (X.geometricBaseChange K).left) :
    IsDiscreteValuationRing ((X.geometricBaseChange K).left.presheaf.stalk y.1) :=
  isDiscreteValuationRing_stalk_of_smooth (AlgebraicClosure K) y

variable [X.IsAlgebraicCurveOver K] [Smooth (X ↘ Spec (.of K))] [IsProper (X ↘ Spec (.of K))] in
/-- **A bielliptic involution of `X_K̄` is a bielliptic involution of `K̄(X_K̄)`**: for a smooth
proper algebraic curve `X` over `K`, an automorphism `w` of `X_K̄` is a bielliptic involution if and
only if its action on the function field `K̄(X_K̄)` is a bielliptic involution of `K̄(X_K̄)` over
`K̄`, an automorphism of order two whose fixed field is an elliptic function field. -/
lemma isBiellipticInvolution_iff_autMulEquivAlgEquiv (w : Aut (X.geometricBaseChange K)) :
    IsBiellipticInvolution K w ↔
      LeanBridge.IsBiellipticInvolution (AlgebraicClosure K) (autMulEquivAlgEquiv w) := by
  rw [isBiellipticInvolution_iff IsAlgebraicCurveOver.isFunctionField, MulEquiv.orderOf_eq]
  refine and_congr_right fun hw ↦ ⟨fun ⟨Y, _, π, hπ, hY⟩ ↦ ?_, fun h ↦ ?_⟩
  · rwa [genus_functionField_eq_of_isQuotientCurve hπ, MonoidHom.map_zpowers] at hY
  · have : Finite (Subgroup.zpowers w) := finite_zpowers.mpr (orderOf_pos_iff.mp (hw ▸ two_pos))
    rcases exists_isQuotientCurve (Subgroup.zpowers w) with ⟨Y, π, hπ⟩
    have : Y.left.IsAlgebraicCurveOver (AlgebraicClosure K) := hπ.isAlgebraicCurveOver_right
    have hY : IsIntegral Y.left := IsVarietyOver.isIntegral (AlgebraicClosure K)
    refine ⟨Y, hY, π, hπ, ?_⟩
    rwa [genus_functionField_eq_of_isQuotientCurve hπ, MonoidHom.map_zpowers]

variable [X.IsAlgebraicCurveOver K] [Smooth (X ↘ Spec (.of K))] [IsProper (X ↘ Spec (.of K))] in
/-- **A curve is bielliptic if and only if it has a bielliptic involution** (LMFDB
`ag.bielliptic_curve`, the first and second conditions): a smooth proper algebraic curve `X` over
`K` is bielliptic, its base change `X_K̄` admitting a 2-to-1 map onto an elliptic curve, if and only
if its genus is at least two and `X_K̄` has an involution over `K̄` with a quotient curve of genus
one. -/
lemma isBiellipticCurveOver_iff_exists_isBiellipticInvolution : X.IsBiellipticCurveOver K ↔
    2 ≤ genus (AlgebraicClosure K) (X.geometricBaseChange K).left.functionField ∧
      ∃ w : Aut (X.geometricBaseChange K), IsBiellipticInvolution K w :=
  (Iff.intro (·.isBiellipticFunctionField) fun h ↦ ⟨h⟩).trans <|
    (isBiellipticFunctionField_iff_exists_isBiellipticInvolution
      IsAlgebraicCurveOver.isFunctionField).trans <| and_congr_right fun _ ↦
        autMulEquivAlgEquiv.surjective.exists.trans <| exists_congr fun w ↦
          (isBiellipticInvolution_iff_autMulEquivAlgEquiv w).symm

variable [X.IsAlgebraicCurveOver K] [Smooth (X ↘ Spec (.of K))] [IsProper (X ↘ Spec (.of K))] in
/-- **An involution is bielliptic if and only if it has exactly `2g - 2` fixed points** (LMFDB
`ag.bielliptic_curve`, the second and third conditions): over a field `K` of characteristic other
than two, an involution `w` of the base change `X_K̄` of a smooth proper algebraic curve `X` of
genus `g` is bielliptic if and only if it fixes exactly `2g - 2` closed points of `X_K̄`. -/
lemma isBiellipticInvolution_iff_ncard (hK : ringChar K ≠ 2) {w : Aut (X.geometricBaseChange K)}
    (hw : orderOf w = 2) : IsBiellipticInvolution K w ↔
      {x : (X.geometricBaseChange K).left | IsClosed {x} ∧ w.asIso.hom.left x = x}.ncard =
        2 * genus (AlgebraicClosure K) (X.geometricBaseChange K).left.functionField - 2 := by
  rw [isBiellipticInvolution_iff_autMulEquivAlgEquiv, ncard_setOf_isClosed_and_left_apply_eq]
  exact isBiellipticInvolution_iff_ncard_fixedBy (Algebra.ringChar_eq K (AlgebraicClosure K) ▸ hK)
    IsAlgebraicCurveOver.isFunctionField ((MulEquiv.orderOf_eq _ w).trans hw)

variable [X.IsAlgebraicCurveOver K] [Smooth (X ↘ Spec (.of K))] [IsProper (X ↘ Spec (.of K))] in
/-- **A curve is bielliptic if and only if an involution has exactly `2g - 2` fixed points** (LMFDB
`ag.bielliptic_curve`, the first and third conditions): over a field `K` of characteristic other
than two, a smooth proper algebraic curve `X` of genus `g` is bielliptic if and only if `g ≥ 2` and
some involution of its base change `X_K̄` fixes exactly `2g - 2` closed points of `X_K̄`. -/
lemma isBiellipticCurveOver_iff_exists_ncard (hK : ringChar K ≠ 2) : X.IsBiellipticCurveOver K ↔
    2 ≤ genus (AlgebraicClosure K) (X.geometricBaseChange K).left.functionField ∧
      ∃ w : Aut (X.geometricBaseChange K), orderOf w = 2 ∧
        {x : (X.geometricBaseChange K).left | IsClosed {x} ∧ w.asIso.hom.left x = x}.ncard =
          2 * genus (AlgebraicClosure K) (X.geometricBaseChange K).left.functionField - 2 :=
  isBiellipticCurveOver_iff_exists_isBiellipticInvolution.trans <| and_congr_right fun _ ↦
    exists_congr fun _ ↦ ⟨fun h ↦ ⟨h.1, (isBiellipticInvolution_iff_ncard hK h.1).mp h⟩,
      fun h ↦ (isBiellipticInvolution_iff_ncard hK h.1).mpr h.2⟩

variable [X.IsAlgebraicCurveOver K] [Smooth (X ↘ Spec (.of K))] [IsProper (X ↘ Spec (.of K))] in
/-- **In characteristic two a bielliptic involution has at most `g - 1` fixed points** (LMFDB
`ag.bielliptic_curve`): over a field `K` of characteristic two, a bielliptic involution of the base
change `X_K̄` of a smooth proper algebraic curve `X` of genus `g` fixes finitely many closed points
of `X_K̄`, at most `g - 1`, so that for `g ≥ 2` it has fewer than the `2g - 2` fixed points of the
third condition for a bielliptic curve. -/
lemma IsBiellipticInvolution.encard_add_one_le (hK : ringChar K = 2)
    {w : Aut (X.geometricBaseChange K)} (hw : IsBiellipticInvolution K w) :
    {x : (X.geometricBaseChange K).left | IsClosed {x} ∧ w.asIso.hom.left x = x}.encard + 1 ≤
      genus (AlgebraicClosure K) (X.geometricBaseChange K).left.functionField := by
  rw [encard_setOf_isClosed_and_left_apply_eq]
  exact ((isBiellipticInvolution_iff_autMulEquivAlgEquiv w).mp hw).encard_fixedBy_add_one_le
    (Algebra.ringChar_eq K (AlgebraicClosure K) ▸ hK) IsAlgebraicCurveOver.isFunctionField

end AlgebraicGeometry.Scheme
