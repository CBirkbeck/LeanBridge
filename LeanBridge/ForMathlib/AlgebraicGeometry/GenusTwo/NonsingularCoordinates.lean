import LeanBridge.ForMathlib.AlgebraicGeometry.GenusTwo.SimplifiedEquation
import LeanBridge.ForMathlib.AlgebraicGeometry.GenusTwo.WeierstrassCoordinates
import TauCeti.Algebra.Polynomial.Reverse
import TauCeti.Algebra.Polynomial.Taylor
import TauCeti.FieldTheory.IntermediateField.Adjoin.Inv

/-!
# Weierstrass coordinates satisfy an equation without rational singular points

Let `F / K` be a function field of genus `g` with exact constant field `K`, and let `x`, `y` be
Weierstrass coordinates of `F` for an equation `y² + h(x)y = f(x)` of genus `g`
(`HyperellipticEquation.IsWeierstrassCoordinates`): `[F : K(x)] = 2` and `y ∉ K(x)`. Then the
equation has no singular point with coordinates in `K`, neither on the affine curve nor at infinity,
in every characteristic.

Suppose that `(a, b)` is a singular point. The partial derivative in `y` vanishes, so `a` is a root
of `h + 2b`, say `h + 2b = (X - a)q`, and the equation and the partial derivative in `x` vanish, so
`a` is a double root of `f - bh - b²`, say `f - bh - b² = (X - a)²r`. Expanding the equation at
`(a, b)`, the function `z = (y - b) / (x - a)` satisfies `z² + q(x)z = r(x)`. As `deg q ≤ g` and
`deg r ≤ 2g`, the poles of `z` are bounded by `g (x)_∞`, and Riemann–Roch puts `z` in `K(x)`
(`LeanBridge.mem_adjoin_of_sq_add_mul_eq`). Then `y = (x - a)z + b` lies in `K(x)`, a contradiction.
The same argument shows that a singular point with coordinates in `K` makes the genus of `F` smaller
than `g`. For the cubic equations of genus one this is Tau Ceti's
`TauCeti.Place.IsWeierstrassCoordinates.genus_eq_zero_of_isSingular`.

The points at infinity are those of the equation at infinity `HyperellipticEquation.reflect` with
first coordinate `0`, and `1 / x`, `y / x^(g + 1)` are Weierstrass coordinates for this equation, so
the same argument applies to them.

Over an imperfect field the singular points of an equation need not have coordinates in `K`: the
equation `y² = x⁵ - t` over `𝔽₅(t)`, whose function field has genus two, has the singular point
`(t^(1/5), 0)`. The equations of smooth curves have no singular points over an algebraic closure
either, as their genus does not change under extension of the base field; this is proved in
`LeanBridge.ForMathlib.AlgebraicGeometry.GenusTwo.SmoothModel`.

## Main results

* `HyperellipticEquation.IsWeierstrassCoordinates.not_isSingularPoint` (LMFDB `g2c.g2curve`): the
  equation of Weierstrass coordinates has no singular point with coordinates in `K`.
* `HyperellipticEquation.IsWeierstrassCoordinates.reflect`: `1 / x` and `y / x^(g + 1)` are
  Weierstrass coordinates for the equation at infinity.

## References

* Q. Liu, *Algebraic Geometry and Arithmetic Curves*, Oxford Graduate Texts in Mathematics 6,
  Oxford University Press, 2002, Proposition 7.4.24.
-/

open Polynomial TauCeti LeanBridge

open scoped IntermediateField

variable {g : ℕ} {K F : Type*} [Field K] [Field F] [Algebra K F] {E : HyperellipticEquation g K}
  {x y : F} {a b : K}

namespace HyperellipticEquation.IsWeierstrassCoordinates

/-- The functions `x` and `y` generate the function field: `K(x)` has prime index two in `F`. -/
lemma adjoin_eq_top (hW : E.IsWeierstrassCoordinates x y) : K⟮x, y⟯ = ⊤ := by
  have : IsSimpleOrder (IntermediateField K⟮x⟯ F) :=
    IntermediateField.isSimpleOrder_of_finrank_prime _ _ (hW.finrank_adjoin ▸ Nat.prime_two)
  have h : K⟮x⟯⟮y⟯ = ⊤ := (eq_bot_or_eq_top _).resolve_left fun h ↦ by
    rcases IntermediateField.mem_bot.mp (IntermediateField.adjoin_simple_eq_bot_iff.mp h) with
      ⟨z, rfl⟩
    exact hW.notMem_adjoin z.2
  rw [← IntermediateField.adjoin_simple_adjoin_simple, h, IntermediateField.restrictScalars_top]

/-- **The equation of Weierstrass coordinates has no rational singular point** (LMFDB
`g2c.g2curve`), in every characteristic: at a singular point `(a, b)` with coordinates in the exact
constant field `K`, the function `z = (y - b) / (x - a)` would be a root of `Z² + q(x)Z - r(x)` with
`deg q ≤ g` and `deg r ≤ 2g`, where `g` is the genus of `F`, putting `z` and `y` in `K(x)`. -/
lemma not_isSingularPoint (hF : IsFunctionField K F) (hex : IsIntegrallyClosedIn K F)
    (hg : genus K F = g) (hW : E.IsWeierstrassCoordinates x y) : ¬E.IsSingularPoint a b := by
  intro hs
  have hdeg {p q : K[X]} (hp : p.Monic) : q.natDegree = (p * q).natDegree - p.natDegree := by
    rw [← natDegree_divByMonic _ hp, mul_divByMonic_cancel_left _ hp]
  -- `X - a` divides `h + 2b`, and `(X - a)²` divides `f - bh - b²`
  have hq : X - C a ∣ E.h + C (2 * b) := dvd_iff_isRoot.mpr <| by
    rw [IsRoot, eval_add, eval_C]
    linear_combination hs.partial_y
  have hr : (X - C a) ^ 2 ∣ E.f - C b * E.h - C (b ^ 2) := by
    refine X_sub_C_pow_dvd_iff_forall_eval_hasseDeriv_eq_zero.mpr fun i hi ↦ ?_
    interval_cases i
    · rw [hasseDeriv_zero', eval_sub, eval_sub, eval_C_mul, eval_C]
      linear_combination -hs.equation
    · rw [hasseDeriv_one', derivative_sub, derivative_sub, derivative_C_mul, derivative_C, sub_zero,
        eval_sub, eval_C_mul]
      linear_combination -hs.partial_x
  rcases hq with ⟨q, hq⟩
  rcases hr with ⟨r, hr⟩
  have hq' : q.natDegree ≤ g := by
    rw [hdeg (monic_X_sub_C a), ← hq, natDegree_add_C, natDegree_X_sub_C]
    exact Nat.sub_le_of_le_add E.natDegree_h_le
  have hr' : r.natDegree ≤ 2 * g := by
    rw [hdeg ((monic_X_sub_C a).pow 2), ← hr, natDegree_sub_C, natDegree_pow, natDegree_X_sub_C]
    exact Nat.sub_le_of_le_add <| (natDegree_sub_le ..).trans <| max_le E.natDegree_f_le <|
      (natDegree_C_mul_le ..).trans <| E.natDegree_h_le.trans (by omega)
  -- so `z = (y - b) / (x - a)` satisfies `z² + q(x)z = r(x)`, and lies in `K(x)`
  have hxa : x - algebraMap K F a ≠ 0 :=
    sub_ne_zero.mpr fun h ↦ hW.transcendental (h ▸ isAlgebraic_algebraMap a)
  have h₁ : (x - algebraMap K F a) * aeval x q = aeval x E.h + algebraMap K F (2 * b) := by
    simpa using congrArg (aeval x) hq.symm
  have h₂ : (x - algebraMap K F a) ^ 2 * aeval x r = aeval x E.f - algebraMap K F b * aeval x E.h -
      algebraMap K F b ^ 2 := by
    simpa using congrArg (aeval x) hr.symm
  have hz : (y - algebraMap K F b) / (x - algebraMap K F a) ∈ K⟮x⟯ := by
    refine mem_adjoin_of_sq_add_mul_eq hF hex hg hW.transcendental hW.finrank_adjoin hq' hr' ?_
    rw [map_mul, map_ofNat] at h₁
    field_simp
    linear_combination hW.equation + (y - algebraMap K F b) * h₁ - h₂
  refine hW.notMem_adjoin ?_
  rw [← sub_add_cancel y (algebraMap K F b), ← div_mul_cancel₀ (y - algebraMap K F b) hxa]
  exact add_mem (mul_mem hz <| sub_mem (IntermediateField.mem_adjoin_simple_self K x) <|
    IntermediateField.algebraMap_mem _ _) (IntermediateField.algebraMap_mem _ _)

/-- **Weierstrass coordinates at infinity**: if `x`, `y` are Weierstrass coordinates for
`y² + h(x)y = f(x)`, then `1 / x`, `y / x^(g + 1)` are Weierstrass coordinates for the equation at
infinity, with polynomials `x^(g + 1) h(1/x)` and `x^(2g + 2) f(1/x)`. -/
lemma reflect (hW : E.IsWeierstrassCoordinates x y) :
    E.reflect.IsWeierstrassCoordinates x⁻¹ (y / x ^ (g + 1)) := by
  have hx : x ≠ 0 := hW.transcendental.ne_zero
  have hy : y / x ^ (g + 1) * x ^ (g + 1) = y := div_mul_cancel₀ y (pow_ne_zero _ hx)
  have hh : aeval x⁻¹ E.reflect.h * x ^ (g + 1) = aeval x E.h :=
    E.h.eval₂_inv_reflect_mul_pow _ hx E.natDegree_h_le
  have hf : aeval x⁻¹ E.reflect.f * x ^ (2 * g + 2) = aeval x E.f :=
    E.f.eval₂_inv_reflect_mul_pow _ hx E.natDegree_f_le
  refine ⟨fun h ↦ hW.transcendental (IsAlgebraic.inv_iff.mp h), ?_, ?_, ?_⟩
  · rw [IntermediateField.adjoin_simple_inv, hW.finrank_adjoin]
  · rw [IntermediateField.adjoin_simple_inv]
    exact fun h ↦ hW.notMem_adjoin <|
      hy ▸ mul_mem h (pow_mem (IntermediateField.mem_adjoin_simple_self K x) _)
  · refine mul_right_cancel₀ (pow_ne_zero (2 * g + 2) hx) ?_
    rw [hf, ← hW.equation, ← hh]
    linear_combination
      (y / x ^ (g + 1) * x ^ (g + 1) + y + aeval x⁻¹ E.reflect.h * x ^ (g + 1)) * hy

end HyperellipticEquation.IsWeierstrassCoordinates
