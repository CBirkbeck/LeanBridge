import LeanBridge.ForMathlib.AlgebraicGeometry.EllipticCurve.BaseChangeCurve
import LeanBridge.ForMathlib.AlgebraicGeometry.EllipticCurve.Isogeny.ComplexScalar
import LeanBridge.ForMathlib.AlgebraicGeometry.EllipticCurve.Isogeny.QCurve
import Mathlib.AlgebraicGeometry.EllipticCurve.NormalForms
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MapsInfinity
import TauCeti.FieldTheory.RatFunc.NumDenom

/-!
# Examples of `ℚ`-curves

Base changes of elliptic curves over `ℚ` are `ℚ`-curves (`WeierstrassCurve.isQCurve_baseChange`),
and so are the curves that are isomorphic to them, the base-change curves from `ℚ`. This file gives
two elliptic curves over `ℚ(√2)` that show that the converse fails, and a third one that is
isogenous to its conjugate over an algebraic closure, but not over `ℚ(√2)`.

* The curve `y² = x³ + 1 + √2` is a `ℚ`-curve because its `j`-invariant is `0 ∈ ℚ`, and it is not a
  base-change curve (`WeierstrassCurve.not_isBaseChangeCurve_x_cube_add_one_add_sqrt_two`). Over an
  algebraic closure it is isomorphic to the base change of a curve over `ℚ`.
* The curve `y² = x³ + 2√2 x² + (1 + √2) x` has the `j`-invariant `60992 - 43136√2`, which is not in
  `ℚ`, so no curve that is isomorphic to it over an algebraic closure is a base-change curve from
  `ℚ`. It is a `ℚ`-curve because it is isogenous to its conjugate `y² = x³ - 2√2 x² + (1 - √2) x`:
  the quotient of a curve `y² = x³ + a x² + b x` by the point `(0, 0)` of order two is
  `y² = x³ - 2a x² + (a² - 4b) x` (Silverman III.4.5), which for `a = 2√2` and `b = 1 + √2` is
  `y² = x³ - 4√2 x² + (4 - 4√2) x`, and scaling by `u = √2` takes it to the conjugate.
* The curve `E : y² = x³ + (1 + √2) x` is a `ℚ`-curve because its `j`-invariant is `1728 ∈ ℚ`, but
  over `ℚ(√2)` it is not isogenous to its conjugate `E' : y² = x³ + (1 - √2) x`. Suppose that an
  isogeny `E → E'` over `ℚ(√2)` scales the invariant differential by `k`. Over an algebraic closure
  `E'` is isomorphic to `E`, and the composition is an endomorphism of `E` that scales the invariant
  differential by some `z` with `z⁴ = -m²`, where `m = k² (1 - √2)`. Now `z` is a root of
  `X² - t X + d`, where the integers `t` and `d ≠ 0` are the trace and the degree of the
  endomorphism, and this gives `(t³ - 2td) z = t² d - d² - m²`. If `t³ ≠ 2td`, then `z ∈ ℚ(√2)`, and
  `(z²)² + m² = 0` is impossible in this real field. If `t = 0`, then `d² + m² = 0`, which is
  impossible too. If `t² = 2d`, then `m = ±d` has the norm `d² > 0`, but the norm of `m` is minus
  the square of the norm of `k`.

Here `ℚ(√2)` is Mathlib's `QuadraticAlgebra ℚ 2 0`, in which `ω` is `√2`, and its conjugation
`√2 ↦ -√2` is Mathlib's `starRingEnd`.

## Main definitions

* `WeierstrassCurve.twoIsogenyCurve`: the curve `y² = x³ - 2 a₂ x² + (a₂² - 4 a₄) x`.
* `WeierstrassCurve.twoIsogeny`: the isogeny of degree two to it from `y² = x³ + a₂ x² + a₄ x`.

## Main results

* `WeierstrassCurve.IsBaseChangeCurve.isQCurve`: a base-change curve from `ℚ` is a `ℚ`-curve.
* `WeierstrassCurve.degree_twoIsogeny`: the degree of `WeierstrassCurve.twoIsogeny` is `2`.
* `WeierstrassCurve.isIsogenous_of_sq_mul_eq`: two curves `y² = x³ + a x² + b x` that are related by
  this isogeny and a scaling are isogenous.
* `WeierstrassCurve.isQCurve_x_cube_add_one_add_sqrt_two`: the first curve is a `ℚ`-curve.
* `WeierstrassCurve.j_x_cube_add_two_sqrt_two_x_sq_add_one_add_sqrt_two_x`,
  `WeierstrassCurve.isQCurve_x_cube_add_two_sqrt_two_x_sq_add_one_add_sqrt_two_x` and
  `WeierstrassCurve.not_isBaseChangeCurve_x_cube_add_two_sqrt_two_x_sq_add_one_add_sqrt_two_x`: the
  second curve has `j ∉ ℚ`, is a `ℚ`-curve and is not a base-change curve from `ℚ`.
* `WeierstrassCurve.isQCurve_x_cube_add_one_add_sqrt_two_x` and
  `WeierstrassCurve.not_isIsogenous_map_star_x_cube_add_one_add_sqrt_two_x`: the third curve is a
  `ℚ`-curve and is not isogenous to its conjugate over `ℚ(√2)`.

## References

* [J. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], III.4.5 and III.6.2.
-/

open Polynomial QuadraticAlgebra TauCeti Isogeny WeierstrassCurve Affine

open scoped RatFunc

namespace WeierstrassCurve

variable {F : Type*} [Field F] {W : WeierstrassCurve F} {a b a' b' : F}

/-- **Base-change curves from `ℚ` are `ℚ`-curves** (LMFDB `ec.q_curve`): an elliptic curve that is
isomorphic over `F` to the base change of a curve over `ℚ` has its `j`-invariant in `ℚ`. -/
lemma IsBaseChangeCurve.isQCurve [CharZero F] [W.IsElliptic] (hW : W.IsBaseChangeCurve ℚ) :
    W.IsQCurve := by
  rcases hW.j_mem_range with ⟨q, hq⟩
  exact W.isQCurve_of_j_eq_ratCast <| hq.symm.trans <| eq_ratCast _ q

variable (W) in
/-- The curve `y² = x³ - 2 a₂ x² + (a₂² - 4 a₄) x`, the quotient of `y² = x³ + a₂ x² + a₄ x` by the
point `(0, 0)` of order two (Silverman III.4.5). -/
def twoIsogenyCurve : WeierstrassCurve F :=
  ⟨0, -2 * W.a₂, 0, W.a₂ ^ 2 - 4 * W.a₄, 0⟩

variable [W.IsCharNeTwoNF] in
lemma genericY_sq_eq (h : W.a₆ = 0) : W.toAffine.genericY ^ 2 = W.toAffine.genericX ^ 3 +
    algebraMap F _ W.a₂ * W.toAffine.genericX ^ 2 + algebraMap F _ W.a₄ * W.toAffine.genericX := by
  simpa [equation_iff, h] using W.toAffine.equation_genericX_genericY

variable [W.IsCharNeTwoNF] in
lemma equation_twoIsogeny (h : W.a₆ = 0) :
    (W.twoIsogenyCurve⁄W.toAffine.FunctionField).toAffine.Equation
      (W.toAffine.genericY ^ 2 / W.toAffine.genericX ^ 2) (W.toAffine.genericY *
        (algebraMap F _ W.a₄ - W.toAffine.genericX ^ 2) / W.toAffine.genericX ^ 2) := by
  have hX : W.toAffine.genericX ≠ 0 := by simpa using W.toAffine.genericX_ne_algebraMap 0
  simp only [equation_iff, baseChange, twoIsogenyCurve, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆,
    map_zero, map_neg, map_mul, map_sub, map_pow, map_ofNat]
  field_simp
  linear_combination W.toAffine.genericY ^ 2 * (algebraMap F _ W.a₂ * W.toAffine.genericX ^ 2 -
    W.toAffine.genericY ^ 2 - W.toAffine.genericX ^ 3 - algebraMap F _ W.a₄ * W.toAffine.genericX) *
      genericY_sq_eq h

variable [W.IsCharNeTwoNF] in
/-- The isogeny `(x, y) ↦ (y² / x², y (a₄ - x²) / x²)` from a curve `y² = x³ + a₂ x² + a₄ x` to
`y² = x³ - 2 a₂ x² + (a₂² - 4 a₄) x` (Silverman III.4.5). Its degree is `2` if `a₄ ≠ 0`
(`WeierstrassCurve.degree_twoIsogeny`). -/
noncomputable def twoIsogeny (h : W.a₆ = 0) : Isogeny W.toAffine W.twoIsogenyCurve.toAffine where
  pullback := CoordinateRing.evalAlgHom <| equation_twoIsogeny h
  mapsInfinity := by
    have hX : W.toAffine.genericX ≠ 0 := by simpa using W.toAffine.genericX_ne_algebraMap 0
    refine (CoordinatePullback.mapsInfinity_iff_isIntegralElem_genericX _).mpr
      ⟨X ^ 2 + C (algebraMap F _ W.a₂ - AdjoinRoot.of _ X) * X + C (algebraMap F _ W.a₄),
        by monicity!, ?_⟩
    simp only [AlgHom.toRingHom_eq_coe, map_sub, eval₂_add, eval₂_X_pow, eval₂_mul, eval₂_sub,
      eval₂_C, RingHom.coe_coe, AlgHom.commutes, CoordinateRing.evalAlgHom_of_X, eval₂_X]
    field_simp
    linear_combination -genericY_sq_eq h

variable [W.IsCharNeTwoNF] in
/-- **The isogeny from `y² = x³ + a₂ x² + a₄ x` to `y² = x³ - 2 a₂ x² + (a₂² - 4 a₄) x` has degree
two** if `a₄ ≠ 0`, as it is when the first curve is elliptic: its `x`-coordinate is the rational
function `(x² + a₂ x + a₄) / x` of `x`, in lowest terms. -/
lemma degree_twoIsogeny (h : W.a₆ = 0) (h4 : W.a₄ ≠ 0) : (twoIsogeny h).degree = 2 := by
  let p : F[X] := X ^ 2 + C W.a₂ * X + C W.a₄
  let r : RatFunc F := algebraMap F[X] _ p / algebraMap F[X] _ X
  have hp : IsCoprime p X := .symm <| irreducible_X.coprime_iff_not_dvd.mpr fun hp ↦ h4 <| by
    simpa [p] using X_dvd_iff.mp hp
  have hr : r.num = p ∧ r.denom = X := (RatFunc.num_eq_and_denom_eq_iff_eq_div hp monic_X).mpr rfl
  have hX : W.toAffine.genericX ≠ 0 := by simpa using W.toAffine.genericX_ne_algebraMap 0
  have hφ : (twoIsogeny h).fieldPullback (algebraMap F[X] _ X) = algebraMap (RatFunc F) _ r := by
    rw [← genericX_eq_algebraMap, genericX_def, fieldPullback_algebraMap, map_div₀,
      ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply,
      algebraMap_eq_aeval_genericX, algebraMap_eq_aeval_genericX]
    refine (CoordinateRing.evalAlgHom_of_X <| equation_twoIsogeny h).trans ?_
    simp only [p, map_add, map_mul, map_pow, aeval_X, aeval_C]
    field_simp
    linear_combination genericY_sq_eq h
  have hd : p.natDegree = 2 := by
    simp only [p]
    compute_degree!
  rw [degree_def, finrank_fieldRange_of_apply_X_eq _ _ hφ, RatFunc.finrank_eq_max_natDegree,
    hr.left, hr.right, hd, natDegree_X, max_eq_left one_le_two]

instance : (⟨0, a, 0, b, 0⟩ : WeierstrassCurve F).IsCharNeTwoNF :=
  ⟨rfl, rfl⟩

/-- **Two curves related by an isogeny of degree two**: if `u² a' = -2 a` and `u⁴ b' = a² - 4 b` for
some `u ≠ 0`, then `y² = x³ + a x² + b x` and `y² = x³ + a' x² + b' x` are isogenous. -/
lemma isIsogenous_of_sq_mul_eq (u : Fˣ) (ha : u ^ 2 * a' = -2 * a)
    (hb : u ^ 4 * b' = a ^ 2 - 4 * b) :
    (⟨0, a, 0, b, 0⟩ : WeierstrassCurve F).IsIsogenous ⟨0, a', 0, b', 0⟩ := by
  have h :
      (⟨u, 0, 0, 0⟩ : VariableChange F) • twoIsogenyCurve ⟨0, a, 0, b, 0⟩ = ⟨0, a', 0, b', 0⟩ := by
    ext <;> simp [variableChange_a₁, variableChange_a₂, variableChange_a₃, variableChange_a₄,
      variableChange_a₆, twoIsogenyCurve, ← ha, ← hb]
  rw [← h, isIsogenous_smul_iff]
  exact ⟨twoIsogeny rfl⟩

local instance : Fact (¬IsSquare (2 : ℚ)) :=
  ⟨Rat.isSquare_ofNat_iff.not.mpr Nat.prime_two.prime.not_isSquare⟩

/-- **The curve `y² = x³ + 1 + √2` over `ℚ(√2)` is a `ℚ`-curve** (LMFDB `ec.q_curve`): it has
`j = 0 ∈ ℚ`. -/
lemma isQCurve_x_cube_add_one_add_sqrt_two :
    (⟨0, 0, 0, 0, 1 + ω⟩ : WeierstrassCurve (QuadraticAlgebra ℚ 2 0)).IsQCurve :=
  isQCurve_of_j_eq_ratCast _ <| j_x_cube_add_one_add_sqrt_two.trans Rat.cast_zero.symm

instance : (⟨0, 2 * ω, 0, 1 + ω, 0⟩ : WeierstrassCurve (QuadraticAlgebra ℚ 2 0)).IsElliptic := by
  refine ⟨isUnit_iff_ne_zero.mpr fun h ↦ ?_⟩
  have hre : (Δ ⟨0, 2 * ω, 0, 1 + ω, 0⟩ : QuadraticAlgebra ℚ 2 0).re = 0 := congrArg _ h
  norm_num [pow_succ] at hre

/-- **The curve `y² = x³ + 2√2 x² + (1 + √2) x` over `ℚ(√2)` has `j = 60992 - 43136√2`**, which does
not lie in `ℚ`. -/
lemma j_x_cube_add_two_sqrt_two_x_sq_add_one_add_sqrt_two_x :
    (⟨0, 2 * ω, 0, 1 + ω, 0⟩ : WeierstrassCurve (QuadraticAlgebra ℚ 2 0)).j = ⟨60992, -43136⟩ := by
  rw [j, Units.inv_mul_eq_iff_eq_mul, coe_Δ']
  ext <;> norm_num [pow_succ]

/-- **The curve `y² = x³ + 2√2 x² + (1 + √2) x` over `ℚ(√2)` is a `ℚ`-curve** (LMFDB `ec.q_curve`):
it has an isogeny of degree two to its conjugate `y² = x³ - 2√2 x² + (1 - √2) x`. -/
lemma isQCurve_x_cube_add_two_sqrt_two_x_sq_add_one_add_sqrt_two_x :
    (⟨0, 2 * ω, 0, 1 + ω, 0⟩ : WeierstrassCurve (QuadraticAlgebra ℚ 2 0)).IsQCurve := by
  intro σ
  let ι : QuadraticAlgebra ℚ 2 0 →+* AlgebraicClosure (QuadraticAlgebra ℚ 2 0) := algebraMap _ _
  have hω (τ : QuadraticAlgebra ℚ 2 0 →+* AlgebraicClosure (QuadraticAlgebra ℚ 2 0)) :
      τ ω ^ 2 = 2 := by
    have h : (ω : QuadraticAlgebra ℚ 2 0) ^ 2 = 2 := by ext <;> simp [pow_two]
    rw [← map_pow, h, map_ofNat]
  have hmap (τ : QuadraticAlgebra ℚ 2 0 →+* AlgebraicClosure (QuadraticAlgebra ℚ 2 0)) :
      (⟨0, 2 * ω, 0, 1 + ω, 0⟩ : WeierstrassCurve (QuadraticAlgebra ℚ 2 0)).map τ =
        ⟨0, 2 * τ ω, 0, 1 + τ ω, 0⟩ := by
    ext <;> simp [map_ofNat]
  rw [hmap, hmap]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp <| (hω σ).trans (hω ι).symm with h | h
  · rw [h]
  have h0 : ι ω ≠ 0 := fun h0 ↦ by simpa [h0] using hω ι
  rw [h]
  refine isIsogenous_of_sq_mul_eq (.mk0 (ι ω) h0) ?_ ?_
  · rw [Units.val_mk0]
    linear_combination -2 * ι ω * hω ι
  · rw [Units.val_mk0]
    linear_combination (-ι ω ^ 3 + ι ω ^ 2 - 2 * ι ω - 2) * hω ι

/-- **The curve `y² = x³ + 2√2 x² + (1 + √2) x` over `ℚ(√2)` is not a base-change curve from `ℚ`**
(LMFDB `ec.q_curve`): its `j`-invariant does not lie in `ℚ`. -/
lemma not_isBaseChangeCurve_x_cube_add_two_sqrt_two_x_sq_add_one_add_sqrt_two_x :
    ¬IsBaseChangeCurve ℚ (⟨0, 2 * ω, 0, 1 + ω, 0⟩ : WeierstrassCurve (QuadraticAlgebra ℚ 2 0)) := by
  intro h
  rcases h.j_mem_range with ⟨q, hq⟩
  rw [j_x_cube_add_two_sqrt_two_x_sq_add_one_add_sqrt_two_x] at hq
  simpa using congrArg QuadraticAlgebra.im hq

instance : (⟨0, 0, 0, 1 + ω, 0⟩ : WeierstrassCurve (QuadraticAlgebra ℚ 2 0)).IsElliptic := by
  refine ⟨isUnit_iff_ne_zero.mpr fun h ↦ ?_⟩
  have him : (Δ ⟨0, 0, 0, 1 + ω, 0⟩ : QuadraticAlgebra ℚ 2 0).im = 0 := congrArg _ h
  norm_num [pow_succ] at him

/-- **The curve `y² = x³ + (1 + √2) x` over `ℚ(√2)` is a `ℚ`-curve** (LMFDB `ec.q_curve`): it has
`j = 1728 ∈ ℚ`. -/
lemma isQCurve_x_cube_add_one_add_sqrt_two_x :
    (⟨0, 0, 0, 1 + ω, 0⟩ : WeierstrassCurve (QuadraticAlgebra ℚ 2 0)).IsQCurve := by
  refine isQCurve_of_j_eq_ratCast (q := 1728) _ ?_
  rw [j, Units.inv_mul_eq_iff_eq_mul, coe_Δ', Rat.cast_ofNat]
  ext <;> norm_num [pow_succ]

/-- **The curve `y² = x³ + (1 + √2) x` is not isogenous over `ℚ(√2)` to its conjugate**
`y² = x³ + (1 - √2) x` (LMFDB `ec.q_curve`): the isogenies between a `ℚ`-curve and its Galois
conjugates need not be defined over the base field. -/
lemma not_isIsogenous_map_star_x_cube_add_one_add_sqrt_two_x :
    ¬(⟨0, 0, 0, 1 + ω, 0⟩ : WeierstrassCurve (QuadraticAlgebra ℚ 2 0)).IsIsogenous
      (map ⟨0, 0, 0, 1 + ω, 0⟩ <| starRingEnd _) := by
  rintro ⟨φ⟩
  let ι : QuadraticAlgebra ℚ 2 0 →+* AlgebraicClosure (QuadraticAlgebra ℚ 2 0) := algebraMap _ _
  let k : QuadraticAlgebra ℚ 2 0 := invariantDifferentialScalar (Hom.ofIsogeny φ)
  let m : QuadraticAlgebra ℚ 2 0 := k ^ 2 * (1 - ω)
  have hk : k ≠ 0 := invariantDifferentialScalar_ne_zero <| Hom.ofIsogeny_ne_zero φ
  have h0 : (1 - ω : QuadraticAlgebra ℚ 2 0) ≠ 0 := fun h ↦ by
    simpa using congrArg QuadraticAlgebra.im h
  have hsq {x y : QuadraticAlgebra ℚ 2 0} (h : x ^ 2 + y ^ 2 = 0) : y = 0 := by
    have hre : x.re * x.re + 2 * x.im * x.im + (y.re * y.re + 2 * y.im * y.im) = 0 := by
      simpa [pow_two] using congrArg QuadraticAlgebra.re h
    ext <;> refine (pow_eq_zero_iff two_ne_zero).mp ?_ <;>
      linarith [sq_nonneg x.re, sq_nonneg x.im, sq_nonneg y.re, sq_nonneg y.im]
  rcases IsAlgClosed.exists_pow_nat_eq (ι (-(1 - ω) ^ 2)) four_pos with ⟨u, hu⟩
  lift u to (AlgebraicClosure (QuadraticAlgebra ℚ 2 0))ˣ using isUnit_iff_ne_zero.mpr <| by
    rintro rfl
    refine h0 <| ι.injective ?_
    simpa using hu.symm
  have hb : ι (starRingEnd _ (1 + ω)) = u ^ 4 * ι (1 + ω) := by
    rw [hu, ← map_mul]
    refine congrArg ι ?_
    ext <;> norm_num [starRingEnd_apply, pow_two]
  have hC : (⟨u, 0, 0, 0⟩ : VariableChange (AlgebraicClosure (QuadraticAlgebra ℚ 2 0))) •
      (map ⟨0, 0, 0, 1 + ω, 0⟩ <| starRingEnd _).map ι = map ⟨0, 0, 0, 1 + ω, 0⟩ ι := by
    ext <;> simp [variableChange_a₁, variableChange_a₂, variableChange_a₃, variableChange_a₄,
      variableChange_a₆, -map_add, hb]
  let g : Hom (map ⟨0, 0, 0, 1 + ω, 0⟩ ι).toAffine (map ⟨0, 0, 0, 1 + ω, 0⟩ ι).toAffine :=
    (Hom.ofIsogeny <| variableChangeIsogeny _ hC).comp <| (Hom.ofIsogeny φ).map ι
  have hg : invariantDifferentialScalar g = u * ι k := by
    rw [invariantDifferentialScalar_comp, invariantDifferentialScalar_variableChangeIsogeny,
      invariantDifferentialScalar_map]
  have hd : g.degree ≠ 0 := fun hd ↦ mul_ne_zero u.ne_zero ((map_ne_zero ι).mpr hk) <| by
    rw [← hg, g.degree_eq_zero_iff.mp hd, invariantDifferentialScalar_zero]
  have hchar : ∃ t : ℤ, u * ι k * (u * ι k) = t * (u * ι k) - g.degree := by
    rw [← hg]
    exact ⟨_, map_mul_self_eq_polar_mul_sub_degree g <| invariantDifferentialScalarHom _⟩
  rcases hchar with ⟨t, h⟩
  generalize g.degree = d at h hd
  have hz : (u * ι k) ^ 4 = -ι m ^ 2 := by
    rw [mul_pow, hu]
    simp [m]
    ring1
  have ht : (t ^ 3 - 2 * t * d : ℤ) * (u.val * ι k) = ι (-m ^ 2 + t ^ 2 * d - d ^ 2) := by
    simp
    linear_combination hz - ((u * ι k) ^ 2 + t * (u * ι k) + t ^ 2 - d) * h
  by_cases ht0 : t ^ 3 - 2 * t * d = 0
  · have hm : -m ^ 2 + t ^ 2 * d - d ^ 2 = 0 := ι.injective <| by
      rw [← ht, ht0, Int.cast_zero, zero_mul, map_zero]
    rcases mul_eq_zero.mp (by linear_combination ht0 : t * (t ^ 2 - 2 * d) = 0) with rfl | ht2
    · exact hd <| Nat.cast_eq_zero.mp <| hsq (x := m) <| by linear_combination -hm
    have ht2' : (t : QuadraticAlgebra ℚ 2 0) ^ 2 = 2 * d := by exact_mod_cast sub_eq_zero.mp ht2
    have hm2 : m ^ 2 = (d : QuadraticAlgebra ℚ 2 0) ^ 2 := by linear_combination d * ht2' - hm
    have hn : m.norm = (d : ℚ) ^ 2 := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hm2 with h | h <;> simp [h]
    have hn' : m.norm = -k.norm ^ 2 := by
      rw [map_mul, map_pow]
      norm_num [norm_def]
    exact hd <| Nat.cast_eq_zero.mp (sq_add_sq_eq_zero (b := k.norm).mp <| by
      linear_combination hn' - hn).left
  · refine mul_ne_zero (pow_ne_zero 2 hk) h0 <|
      hsq (x := ((-m ^ 2 + t ^ 2 * d - d ^ 2) / (t ^ 3 - 2 * t * d : ℤ)) ^ 2) <| ι.injective ?_
    have hr : ι ((-m ^ 2 + t ^ 2 * d - d ^ 2) / (t ^ 3 - 2 * t * d : ℤ)) = u * ι k := by
      rw [map_div₀, ← ht, map_intCast, mul_div_cancel_left₀ _ <| Int.cast_ne_zero.mpr ht0]
    rw [map_add, map_pow, map_pow, hr, map_pow, map_zero]
    linear_combination hz

end WeierstrassCurve
