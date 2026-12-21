import LeanBridge.ForMathlib.AlgebraicGeometry.Curve.DoubleCoverWeierstrass
import LeanBridge.ForMathlib.AlgebraicGeometry.GenusTwo.CurveDiscriminant
import Mathlib.Algebra.Algebra.Hom.Rat

/-!
# Integral Weierstrass equations: the discriminant, minimal equations and bad reduction

The discriminant of an integral Weierstrass equation `y² + h(x)y = f(x)` of genus `g`, computed over
`ℚ`, is an integer (LMFDB `g2c.minimal_equation`): it is Tau Ceti's discriminant
`TauCeti.HyperellipticCurve.Model.Δ` of the equation, an integer polynomial in the coefficients.

The equation has **bad reduction** at a prime `p` when its reduction modulo `p`, the curve
`y² + h(x, z)y = f(x, z)` over `𝔽_p` in the weighted projective plane, is singular: it has a
singular point over an algebraic closure of `𝔽_p`, on the affine chart `z = 1` or at infinity. By
Lockhart's criterion this happens exactly when `p ∣ Δ`
(`HyperellipticEquation.hasBadReductionAt_iff`, in
`LeanBridge.ForMathlib.AlgebraicGeometry.GenusTwo.SingularPoint`). Every prime of bad reduction of
the curve divides the discriminant of each of its integral equations
(`AlgebraicGeometry.Scheme.badReductionPrimes_subset_of_iso_projModel`, in
`LeanBridge.ForMathlib.AlgebraicGeometry.GenusTwo.GoodReduction`); that every prime dividing the
minimal discriminant is a prime of bad reduction of the curve (LMFDB `g2c.minimal_equation`) is not
proved.

The simplified equation `y² = 4f(x) + h(x)²` always has bad reduction at `2` (LMFDB
`g2c.minimal_equation`, `g2c.g2curve`): modulo `2` it is `(y + h(x))² = 0`, singular at its point
`(0, h(0))`. More generally, every integral equation `y² = f(x)` of genus `g ≥ 1` has bad reduction
at `2`: modulo `2` its partial derivative in `y` vanishes. The discriminant of the simplified
equation is `2^(8g + 4)` times that of the equation, which defines the same curve, so the simplified
equation of an integral equation with nonzero discriminant is never minimal.

A smooth proper geometrically integral curve of genus `g` over `ℚ` with a 2-to-1 map to `ℙ¹_ℚ`
defined over `ℚ` has a minimal equation (LMFDB `g2c.minimal_equation`): its Weierstrass coordinates
satisfy an equation over `ℚ` with nonzero discriminant, which the change of variables `y = Y / μ`
makes integral. This covers the hyperelliptic curves over `ℚ` of every genus whose 2-to-1 map is
defined over `ℚ`.

## Main definitions

* `HyperellipticEquation.HasBadReductionAt` (LMFDB `g2c.minimal_equation`, `g2c.g2curve`): bad
  reduction of an integral Weierstrass equation at a prime.

## Main results

* `HyperellipticEquation.discriminant_toRat` (LMFDB `g2c.minimal_equation`): the discriminant of an
  integral equation is the integer `Δ`.
* `HyperellipticEquation.hasBadReductionAt_two_simplified` (LMFDB `g2c.minimal_equation`,
  `g2c.g2curve`): the simplified equation has bad reduction at `2`.
* `HyperellipticEquation.hasBadReductionAt_two_of_h_eq_zero` (LMFDB `g2c.g2curve`): every integral
  equation `y² = f(x)` of genus at least one has bad reduction at `2`.
* `HyperellipticEquation.not_isMinimal_simplified` (LMFDB `g2c.minimal_equation`, `g2c.g2curve`):
  the simplified equation is not minimal.
* `HyperellipticEquation.exists_isMinimal_algEquiv_of_discriminant_ne_zero` (LMFDB
  `g2c.minimal_equation`): an equation over `ℚ` with nonzero discriminant has a minimal equation
  with an isomorphic function field.
* `AlgebraicGeometry.Scheme.Hom.exists_isMinimal_algEquiv_functionField` (LMFDB
  `g2c.minimal_equation`): a curve over `ℚ` with a 2-to-1 map to `ℙ¹_ℚ` has a minimal equation.

## References

* P. Lockhart, *On the discriminant of a hyperelliptic curve*, Trans. Amer. Math. Soc. 342 (1994).
* Q. Liu, *Conducteur et discriminant minimal de courbes de genre 2*, Compositio Math. 94 (1994),
  51–79, §1.2.
-/

open Polynomial TauCeti HyperellipticCurve AlgebraicGeometry Scheme

variable {g : ℕ} (E : HyperellipticEquation g ℤ)

namespace HyperellipticEquation

/-- **The discriminant of an integral equation is an integer** (LMFDB `g2c.minimal_equation`:
"Each such equation has a discriminant `Δ`"): the discriminant over `ℚ` of an integral Weierstrass
equation is Tau Ceti's discriminant `Δ ∈ ℤ` of the equation. -/
lemma discriminant_toRat : E.toRat.discriminant = E.toModel.Δ := by
  rw [← Δ_toModel, toModel_map, Model.map_Δ, eq_intCast]

/-- A Weierstrass equation `y² + h(x)y = f(x)` with integer coefficients has **bad reduction** at a
prime `p` (LMFDB `g2c.minimal_equation`, `g2c.g2curve`, after `g2c.good_reduction`): its reduction
modulo `p`, the curve `y² + h(x, z)y = f(x, z)` over `𝔽_p` in the weighted projective plane, is
singular, that is, it has a singular point over an algebraic closure of `𝔽_p`, either on the affine
chart `z = 1`, the equation itself, or at infinity, a point with first coordinate `0` of the chart
`x = 1`, the equation `HyperellipticEquation.reflect`. The two charts cover the curve, which misses
the point `[0:1:0]`. The equation need not be minimal. -/
def HasBadReductionAt (p : ℕ) [Fact p.Prime] : Prop :=
  (∃ x y : AlgebraicClosure (ZMod p), (E.map (Int.castRingHom _)).IsSingularPoint x y) ∨
    ∃ y : AlgebraicClosure (ZMod p), (E.map (Int.castRingHom _)).reflect.IsSingularPoint 0 y

/-- **The simplified equation `y² = 4f(x) + h(x)²` has bad reduction at `2`** (LMFDB
`g2c.minimal_equation`: "it will always have bad reduction at the prime 2", and `g2c.g2curve`:
completing the square "will yield a model with bad reduction at 2"): modulo `2` it is
`(y + h(x))² = 0`, singular at its point `(0, h(0))`. -/
lemma hasBadReductionAt_two_simplified : E.simplified.HasBadReductionAt 2 := by
  refine .inl ⟨0, (E.map (Int.castRingHom _)).h.eval 0, ?_⟩
  rw [← simplified_map]
  exact (E.map _).isSingularPoint_simplified 0

/-- **An integral equation `y² = f(x)` of genus `g ≥ 1` has bad reduction at `2`** (LMFDB
`g2c.g2curve`: completing the square "will yield a model with bad reduction at 2"): modulo `2` its
partial derivative `2y` in `y` vanishes, so a point `(x, y)` over `𝔽̄₂` with `f'(x) = 0` and
`y² = f(x)` is singular. If `f'` has no root over `𝔽̄₂`, it is a nonzero constant, so that the
coefficient of `x^(2g + 1)` in `f` is even and a point at infinity is singular. -/
lemma hasBadReductionAt_two_of_h_eq_zero (hg : 1 ≤ g) (hE : E.h = 0) : E.HasBadReductionAt 2 := by
  have h2 : (2 : AlgebraicClosure (ZMod 2)) = 0 := CharTwo.two_eq_zero
  by_cases hd : (derivative (E.f.map (Int.castRingHom (AlgebraicClosure (ZMod 2))))).degree = 0
  · have hc : (E.f.map (Int.castRingHom (AlgebraicClosure (ZMod 2)))).coeff (2 * g + 1) = 0 := by
      simpa [coeff_derivative, h2] using
        coeff_eq_zero_of_degree_lt (hd.trans_lt (Nat.cast_pos.mpr (by omega : 0 < 2 * g)))
    rcases IsAlgClosed.exists_pow_nat_eq
      ((E.f.map (Int.castRingHom (AlgebraicClosure (ZMod 2)))).coeff (2 * g + 2)) two_pos with
      ⟨v, hv⟩
    refine .inr ⟨v, ?_, ?_, ?_⟩
    · simp [reflect, hE, ← coeff_zero_eq_eval_zero, hv]
    · simp [reflect, hE, h2]
    · simp [reflect, hE, ← coeff_zero_eq_eval_zero, coeff_derivative, hc]
  · rcases IsAlgClosed.exists_root _ hd with ⟨x, hx⟩
    rcases IsAlgClosed.exists_pow_nat_eq
      ((E.f.map (Int.castRingHom (AlgebraicClosure (ZMod 2)))).eval x) two_pos with ⟨y, hy⟩
    refine .inl ⟨x, y, ?_, ?_, ?_⟩
    · simp [hE, hy]
    · simp [hE, h2]
    · simpa [hE] using hx.symm

/-- **The simplified equation of an integral equation is never minimal** (LMFDB
`g2c.minimal_equation`: "this equation need not have minimal discriminant", and `g2c.g2curve`:
"typically not a minimal equation"): it defines the same curve, through `w = 2y + h(x)`, and its
discriminant is `2^(8g + 4)` times that of the equation, nonzero. -/
lemma not_isMinimal_simplified (hE : E.toRat.discriminant ≠ 0) : ¬E.simplified.IsMinimal := by
  have hd : E.simplified.toRat.discriminant = 2 ^ (8 * g + 4) * E.toRat.discriminant := by
    rw [discriminant_toRat, discriminant_toRat]
    exact_mod_cast E.Δ_toModel_simplified
  have he : Nonempty (E.toRat.FunctionField ≃ₐ[ℚ] E.simplified.toRat.FunctionField) := by
    have : Fact (Irreducible E.toRat.equationPolynomial) := ⟨irreducible_equationPolynomial hE⟩
    rw [show E.simplified.toRat = E.toRat.simplified from (E.simplified_map _).symm]
    exact ⟨(RingEquiv.ofClass E.toRat.simplifiedAlgEquiv).toRatAlgEquiv⟩
  intro hm
  have hle : |E.simplified.toRat.discriminant| ≤ |E.toRat.discriminant| :=
    hm.abs_discriminant_le E hE he
  rw [hd, abs_mul, abs_pow, abs_two] at hle
  exact (lt_mul_left (abs_pos.mpr hE) (one_lt_pow₀ one_lt_two (by omega))).not_ge hle

/-- **A Weierstrass equation over `ℚ` with nonzero discriminant has a minimal equation** (LMFDB
`g2c.minimal_equation`): an integral equation that is minimal, with function field isomorphic over
`ℚ` to its own. The change of variables `y = Y / μ` makes the equation integral. -/
lemma exists_isMinimal_algEquiv_of_discriminant_ne_zero (F : HyperellipticEquation g ℚ)
    (hF : F.discriminant ≠ 0) : ∃ E : HyperellipticEquation g ℤ, E.IsMinimal ∧
      Nonempty (E.toRat.FunctionField ≃ₐ[ℚ] F.FunctionField) := by
  rcases F.exists_toRat_eq_changeOfVariables with ⟨E₀, μ, hμ, hc⟩
  have hd : E₀.toRat.discriminant ≠ 0 := by
    rw [hc, F.discriminant_changeOfVariables _ _ _ _ _ _ (inv_ne_zero hμ)]
    simpa [hμ] using hF
  rcases F.nonempty_algEquiv_changeOfVariables (natDegree_zero.trans_le (Nat.zero_le _)) hF
    (by norm_num : (1 : ℚ) * 1 - 0 * 0 ≠ 0) (inv_ne_zero hμ) with ⟨φ⟩
  rw [← hc] at φ
  rcases E₀.exists_isMinimal_algEquiv hd with ⟨E', hE', ⟨e⟩⟩
  exact ⟨E', hE', ⟨(e.toRingEquiv.trans (RingEquiv.ofClass φ).symm).toRatAlgEquiv⟩⟩

end HyperellipticEquation

namespace AlgebraicGeometry.Scheme.Hom

/-- **A curve over `ℚ` with a 2-to-1 map to the projective line has a minimal equation** (LMFDB
`g2c.minimal_equation`: "can be defined by an integral Weierstrass equation", and "Over `ℚ`, every
hyperelliptic curve has a minimal equation"): if a smooth proper geometrically integral curve `X`
of genus `g` over `ℚ` has a dominant `ℚ`-morphism `π : X ⟶ ℙ¹_ℚ` of degree two, then its function
field is isomorphic over `ℚ` to that of a minimal integral Weierstrass equation
`y² + h(x)y = f(x)` with `deg h ≤ g + 1` and `deg f ≤ 2g + 2`. -/
lemma exists_isMinimal_algEquiv_functionField {X : Scheme.{0}} [X.Over (Spec (.of ℚ))]
    [IsIntegral X] [IsProper (X ↘ Spec (.of ℚ))] [SmoothOfRelativeDimension 1 (X ↘ Spec (.of ℚ))]
    [GeometricallyIntegral (X ↘ Spec (.of ℚ))] (π : X ⟶ projectiveLine ℚ) [π.IsOver (Spec (.of ℚ))]
    [IsDominant π] (hπ : π.functionFieldDegree = 2)
    (hg : Module.finrank ℚ (Modules.Cohomology (InvertibleSheaf.trivial X).obj 1) = g) :
    ∃ E : HyperellipticEquation g ℤ, E.IsMinimal ∧
      Nonempty (E.toRat.FunctionField ≃ₐ[ℚ] X.functionField) := by
  have : X.IsCurveOver ℚ := IsCurveOver.of_smooth ℚ X
  have hgF : TauCeti.genus ℚ X.functionField = g := by
    rw [← X.genus_eq_genus_functionField_of_smooth, genus_def, hg]
  rcases π.exists_isWeierstrassCoordinates hπ hg with ⟨E, y, hW⟩
  rcases E.exists_isMinimal_algEquiv_of_discriminant_ne_zero <| hW.discriminant_ne_zero
    IsCurveOver.isFunctionField isIntegrallyClosedIn_functionField_of_geometricallyIntegral hgF with
    ⟨E', hE', ⟨e⟩⟩
  exact ⟨E', hE', ⟨(e.toRingEquiv.trans (RingEquiv.ofClass hW.algEquiv)).toRatAlgEquiv⟩⟩

end AlgebraicGeometry.Scheme.Hom
