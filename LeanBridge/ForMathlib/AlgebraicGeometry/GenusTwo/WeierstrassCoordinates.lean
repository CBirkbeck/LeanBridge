import LeanBridge.ForMathlib.AlgebraicGeometry.GenusTwo.FunctionField
import TauCeti.RingTheory.Polynomial.DegreeLT

/-!
# Weierstrass equations of hyperelliptic function fields

Let `F / K` be a function field of genus `g` with exact constant field `K`, and `x ∈ F` a function
with `[F : K(x)] = 2`. The pole divisor `A = (x)_∞` has degree two, so that `ℓ(nA) = 2n + 1 - g`
for `n ≥ g` by Riemann–Roch. Hence `L(gA)` consists of the polynomials of degree at most `g` in
`x`, while `L((g + 1)A)` contains a function `y ∉ K(x)`, and the functions `xⁱ` (`i ≤ 2g + 2`) and
`xʲy` (`j ≤ g + 1`) form a basis of `L((2g + 2)A)`. Writing `y²` in this basis gives a
**Weierstrass equation** `y² + h(x)y = f(x)` with `deg h ≤ g + 1` and `deg f ≤ 2g + 2`, in every
characteristic, and `F` is isomorphic over `K` to the function field
`K(x)[Y] / (Y² + h(x)Y - f(x))` of the equation. A function field of genus two has such a function
`x`, so that it is the function field of an equation with `deg h ≤ 3` and `deg f ≤ 6` (LMFDB
`g2c.g2curve`).

Conversely, the equation of such Weierstrass coordinates has `deg h = g + 1` or `deg f ≥ 2g + 1`:
otherwise `y` would lie in `L(gA) ⊆ K(x)`. Away from characteristic two, the same argument applied
to `w = 2y + h(x)`, with `w² = 4f + h²`, shows that `4f + h²` is squarefree of degree `2g + 1` or
`2g + 2`. Over a perfect field it is then separable, so that the discriminant of the equation is
nonzero.

## Main definitions

* `HyperellipticEquation.IsWeierstrassCoordinates` (LMFDB `g2c.g2curve`): a function `x` with
  `[F : K(x)] = 2` and a function `y ∉ K(x)` satisfying `y² + h(x)y = f(x)`.
* `HyperellipticEquation.IsWeierstrassCoordinates.algEquiv`: the isomorphism from the function
  field of the equation to `F`.

## Main results

* `LeanBridge.exists_aeval_eq_of_mem_adjoin_of_mem_riemannRochSpace`: a rational function of `x`
  with poles bounded by `n (x)_∞` is a polynomial of degree at most `n` in `x`.
* `LeanBridge.mem_riemannRochSpace_zsmul_poles_of_sq_add_mul_eq`: a root of `Z² + a(x)Z - b(x)`
  with `deg a ≤ n` and `deg b ≤ 2n` lies in `L(n (x)_∞)`.
* `HyperellipticEquation.exists_isWeierstrassCoordinates`: a function `x` with `[F : K(x)] = 2` is
  the first of some Weierstrass coordinates for an equation of the genus of `F`, in every
  characteristic.
* `HyperellipticEquation.exists_isWeierstrassCoordinates_of_genus_eq_two` (LMFDB `g2c.g2curve`):
  every genus two function field with exact constants has Weierstrass coordinates.
* `HyperellipticEquation.IsWeierstrassCoordinates.natDegree_h_eq_or_le_natDegree_f`: the equation
  has `deg h = g + 1` or `deg f ≥ 2g + 1`, in every characteristic.
* `HyperellipticEquation.IsWeierstrassCoordinates.squarefree_simplifiedPolynomial`: away from
  characteristic two, `4f + h²` is squarefree.
* `HyperellipticEquation.IsWeierstrassCoordinates.discriminant_ne_zero` (LMFDB `g2c.g2curve`): over
  a perfect field in which `2` is invertible, the equation has nonzero discriminant.
* `HyperellipticEquation.exists_algEquiv_functionField_of_genus_eq_two` (LMFDB `g2c.g2curve`):
  every genus two function field with exact constants is the function field of an equation with
  `deg h = 3` or `deg f ∈ {5, 6}`.

## References

* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., GTM 254, Springer, 2009,
  Section 6.2.
* Q. Liu, *Algebraic Geometry and Arithmetic Curves*, Oxford Graduate Texts in Mathematics 6,
  Oxford University Press, 2002, Proposition 7.4.24.
-/

open Polynomial TauCeti AlgebraicGeometry

open scoped IntermediateField

variable {g n : ℕ} {K F : Type*} [Field K] [Field F] [Algebra K F] {E : HyperellipticEquation g K}
  {x y z : F} {P : Place K F} {a b p : K[X]}

namespace LeanBridge

/-- A polynomial in `x` lies in `K(x)`. -/
lemma aeval_mem_adjoin_simple : aeval x p ∈ K⟮x⟯ :=
  IntermediateField.algebra_adjoin_le_adjoin K {x} (aeval_mem_adjoin_singleton K x)

/-- A polynomial in a function `x` is regular wherever `x` is. -/
lemma aeval_mem_integers (hx : x ∈ P.integers) : aeval x p ∈ P.integers :=
  P.adjoin_le_integers_iff.mpr hx _ (aeval_mem_adjoin_singleton K x)

/-- **At a pole of `x`, a nonzero polynomial `p` in `x` has `deg p` times the order of `x`**: its
leading term dominates. -/
lemma ord_aeval_of_ord_neg (hx : P.ord x < 0) (hp : p ≠ 0) :
    P.ord (aeval x p) = p.natDegree * P.ord x := by
  have hx₀ : x ≠ 0 := by
    rintro rfl
    simp at hx
  have hc : p.coeff p.natDegree ≠ 0 := leadingCoeff_ne_zero.mpr hp
  have hord {c : K} (hc : c ≠ 0) (i : ℕ) : P.ord (c • x ^ i) = i * P.ord x := by
    rw [Algebra.smul_def, P.ord_mul (by simpa using hc) (pow_ne_zero i hx₀), P.ord_algebraMap,
      P.ord_pow, zero_add]
  rw [aeval_eq_sum_range]
  refine (P.ord_sum_eq_of_forall_lt (Finset.self_mem_range_succ _)
    (smul_ne_zero hc (pow_ne_zero _ hx₀)) fun i hi hne ↦ ?_).trans (hord hc _)
  have hi' : i < p.natDegree := by grind
  rw [hord hc]
  rcases eq_or_ne (p.coeff i) 0 with h | h
  · rw [h, zero_smul, P.ord_zero]
    exact mul_neg_of_pos_of_neg (by omega) hx
  · rw [hord h]
    exact mul_lt_mul_of_neg_right (by exact_mod_cast hi') hx

/-- **A root of a monic quadratic over the valuation ring of a place lies in that ring.** -/
lemma mem_integers_of_sq_add_mul_eq {c d : F} (hc : c ∈ P.integers) (hd : d ∈ P.integers)
    (h : z ^ 2 + c * z = d) : z ∈ P.integers :=
  P.mem_integers_of_isIntegral (R := P.integers) (fun r ↦ r.2)
    ⟨X ^ 2 + C ⟨c, hc⟩ * X - C ⟨d, hd⟩, by monicity!, by simp [h]⟩

/-- **A root of `Z² + a(x)Z - b(x)` with `deg a ≤ n` and `deg b ≤ 2n` lies in `L(n (x)_∞)`**: it
is regular wherever `x` is, and at a pole of `x` its quotient by `xⁿ` is a root of
`Z² + (a(x) / xⁿ)Z - b(x) / x²ⁿ`, whose coefficients are regular there. -/
lemma mem_riemannRochSpace_zsmul_poles_of_sq_add_mul_eq (hF : IsFunctionField K F)
    (hx : Transcendental K x) (ha : a.natDegree ≤ n) (hb : b.natDegree ≤ 2 * n)
    (h : z ^ 2 + aeval x a * z = aeval x b) :
    z ∈ riemannRochSpace ((n : ℤ) • Divisor.poles hF (Units.mk0 x hx.ne_zero)) := by
  rcases eq_or_ne z 0 with rfl | hz₀
  · exact zero_mem _
  rw [mem_riemannRochSpace_iff_neg_le_ord hz₀]
  intro Q
  rw [WeilDivisor.coeff_zsmul, Divisor.coeff_poles, Units.val_mk0]
  by_cases hQ : 0 ≤ Q.ord x
  · have hxQ : x ∈ Q.integers := Q.mem_integers_iff_ord_nonneg.mpr hQ
    rw [sup_eq_right.mpr (by omega), mul_zero, neg_zero]
    exact Q.mem_integers_iff_ord_nonneg.mp <|
      mem_integers_of_sq_add_mul_eq (aeval_mem_integers hxQ) (aeval_mem_integers hxQ) h
  have hQ' : Q.ord x < 0 := not_le.mp hQ
  have hx₀ : x ≠ 0 := hx.ne_zero
  have hint {q : K[X]} {m : ℕ} (hq : q.natDegree ≤ m) : aeval x q / x ^ m ∈ Q.integers := by
    rcases eq_or_ne q 0 with rfl | hq₀
    · simp
    rw [Q.mem_integers_iff_ord_nonneg, Q.ord_div (fun h ↦ hx ⟨q, hq₀, h⟩) (pow_ne_zero _ hx₀),
      ord_aeval_of_ord_neg hQ' hq₀, Q.ord_pow]
    have hq' : (q.natDegree : ℤ) ≤ m := by exact_mod_cast hq
    nlinarith
  have ht : 0 ≤ Q.ord (z / x ^ n) := Q.mem_integers_iff_ord_nonneg.mp <|
    mem_integers_of_sq_add_mul_eq (hint ha) (hint hb) <| by
      field_simp
      linear_combination x ^ (2 * n) * h
  rw [Q.ord_div hz₀ (pow_ne_zero _ hx₀), Q.ord_pow] at ht
  rw [sup_eq_left.mpr (by omega)]
  linarith

/-- A polynomial of degree at most `n` in `x` lies in `L(n (x)_∞)`. -/
lemma aeval_mem_riemannRochSpace_zsmul_poles (hF : IsFunctionField K F) (hx : Transcendental K x)
    (hp : p.natDegree ≤ n) :
    aeval x p ∈ riemannRochSpace ((n : ℤ) • Divisor.poles hF (Units.mk0 x hx.ne_zero)) := by
  rw [aeval_eq_sum_range]
  refine Submodule.sum_mem _ fun i hi ↦ Submodule.smul_mem _ _ <|
    pow_mem_riemannRochSpace_zsmul_poles_of_le hF (Units.mk0 x hx.ne_zero) ?_
  rw [Finset.mem_range] at hi
  omega

/-- **A rational function of `x` with poles bounded by `n (x)_∞` is a polynomial of degree at most
`n` in `x`.** Write it as `u(x) / v(x)` with `u` and `v` coprime and `v` monic. By Bézout,
`1 / v(x)` lies in `K[x] + K[x] · u(x) / v(x)`, so it is regular wherever `x` is, and also at the
poles of `x`: it is a constant, and `v = 1`. -/
lemma exists_aeval_eq_of_mem_adjoin_of_mem_riemannRochSpace (hF : IsFunctionField K F)
    (hx : Transcendental K x) (hz : z ∈ K⟮x⟯)
    (hzL : z ∈ riemannRochSpace ((n : ℤ) • Divisor.poles hF (Units.mk0 x hx.ne_zero))) :
    ∃ p : K[X], p.natDegree ≤ n ∧ aeval x p = z := by
  have hne {q : K[X]} (hq : q ≠ 0) : aeval x q ≠ 0 := fun h ↦ hx ⟨q, hq, h⟩
  set r : RatFunc K := (RatFunc.algEquivOfTranscendental x hx).symm ⟨z, hz⟩
  have hr : z = aeval x r.num / aeval x r.denom := by
    rw [← RatFunc.algEquivOfTranscendental_apply x hx r, AlgEquiv.apply_symm_apply]
  have hden : aeval x r.denom ≠ 0 := hne r.denom_ne_zero
  have hreg (Q : Place K F) (hQ : x ∈ Q.integers) : z ∈ Q.integers := by
    rcases eq_or_ne z 0 with h₀ | h₀
    · rw [h₀]
      exact zero_mem _
    refine Q.mem_integers_iff_ord_nonneg.mpr <|
      ((mem_riemannRochSpace_iff_neg_le_ord h₀).mp hzL Q).trans' ?_
    rw [WeilDivisor.coeff_zsmul, Divisor.coeff_poles, Units.val_mk0,
      sup_eq_right.mpr (by rw [Q.mem_integers_iff_ord_nonneg] at hQ; omega), mul_zero, neg_zero]
  rcases r.isCoprime_num_denom with ⟨s, t, hst⟩
  have hinv : (aeval x r.denom)⁻¹ = aeval x s * z + aeval x t := by
    have h : aeval x s * aeval x r.num + aeval x t * aeval x r.denom = 1 := by
      rw [← map_mul, ← map_mul, ← map_add, hst, map_one]
    rw [hr]
    field_simp
    linear_combination -h
  have hconst : (aeval x r.denom)⁻¹ ∈ algebraicClosure K F := by
    rw [← mem_riemannRochSpace_zero_iff hF, mem_riemannRochSpace_iff]
    intro Q
    rw [WeilDivisor.coeff_zero, WithZero.exp_zero, ← Q.mem_integers_iff]
    by_cases hQ : x ∈ Q.integers
    · rw [hinv]
      exact add_mem (mul_mem (aeval_mem_integers hQ) (hreg Q hQ)) (aeval_mem_integers hQ)
    have hQ' : Q.ord x < 0 := not_le.mp (mt Q.mem_integers_iff_ord_nonneg.mpr hQ)
    rw [Q.mem_integers_iff_ord_nonneg, Q.ord_inv, ord_aeval_of_ord_neg hQ' r.denom_ne_zero]
    nlinarith
  rcases Place.exists_ord_neg hF hx with ⟨P₀, hP₀⟩
  have hdeg : r.denom.natDegree = 0 := by
    have h : P₀.ord (aeval x r.denom)⁻¹ = 0 :=
      P₀.ord_eq_zero_of_isAlgebraic (mem_algebraicClosure_iff.mp hconst)
    rw [P₀.ord_inv, ord_aeval_of_ord_neg hP₀ r.denom_ne_zero, neg_eq_zero] at h
    rcases mul_eq_zero.mp h with h | h
    · exact_mod_cast h
    · omega
  rw [eq_one_of_monic_natDegree_zero r.monic_denom hdeg, map_one, div_one] at hr
  refine ⟨r.num, ?_, hr.symm⟩
  rcases eq_or_ne r.num 0 with h₀ | h₀
  · simp [h₀]
  have h : -((n : ℤ) • Divisor.poles hF (Units.mk0 x hx.ne_zero)).coeff P₀ ≤ P₀.ord z :=
    (mem_riemannRochSpace_iff_neg_le_ord (hr ▸ hne h₀)).mp hzL P₀
  rw [WeilDivisor.coeff_zsmul, Divisor.coeff_poles, Units.val_mk0, sup_eq_left.mpr (by omega), hr,
    ord_aeval_of_ord_neg hP₀ h₀] at h
  by_contra hlt
  have hlt' : (n : ℤ) < r.num.natDegree := by exact_mod_cast not_le.mp hlt
  nlinarith

/-- **`ℓ(n (x)_∞) = 2n + 1 - g` for `n ≥ g`** when `[F : K(x)] = 2`, by Riemann–Roch, as
`deg (n (x)_∞) = 2n ≥ 2g - 1`. -/
lemma dim_zsmul_poles (hF : IsFunctionField K F) (hex : IsIntegrallyClosedIn K F)
    (hg : genus K F = g) (hx : Transcendental K x) (hdeg : Module.finrank K⟮x⟯ F = 2) (hn : g ≤ n) :
    Divisor.dim ((n : ℤ) • Divisor.poles hF (Units.mk0 x hx.ne_zero)) = 2 * n + 1 - g := by
  have hD : Divisor.degree ((n : ℤ) • Divisor.poles hF (Units.mk0 x hx.ne_zero)) = n * 2 := by
    rw [Divisor.degree_zsmul, Divisor.degree_poles hF (Units.mk0 x hx.ne_zero) hx, Units.val_mk0,
      hdeg, Nat.cast_ofNat]
  have h :
      (Divisor.dim ((n : ℤ) • Divisor.poles hF (Units.mk0 x hx.ne_zero)) : ℤ) = n * 2 + 1 - g := by
    rw [← hD, ← hg]
    exact Divisor.dim_eq_degree_add_one_sub_genus_of_two_mul_genus_sub_one_le_degree hF hex
      (by rw [hD, hg]; omega)
  omega

/-- **`L(g (x)_∞) ⊆ K(x)`** when `[F : K(x)] = 2`, where `g` is the genus of `F`: it has dimension
`g + 1` and contains the powers `1, x, …, x^g`. -/
lemma mem_adjoin_of_mem_riemannRochSpace (hF : IsFunctionField K F) (hex : IsIntegrallyClosedIn K F)
    (hg : genus K F = g) (hx : Transcendental K x) (hdeg : Module.finrank K⟮x⟯ F = 2)
    (hz : z ∈ riemannRochSpace ((g : ℤ) • Divisor.poles hF (Units.mk0 x hx.ne_zero))) :
    z ∈ K⟮x⟯ := by
  have : FiniteDimensional K
      (riemannRochSpace ((g : ℤ) • Divisor.poles hF (Units.mk0 x hx.ne_zero))) :=
    finiteDimensional_riemannRochSpace hF _
  refine (Submodule.span_le (p := Subalgebra.toSubmodule K⟮x⟯.toSubalgebra)).mpr ?_ <|
    (Submodule.eq_of_le_of_finrank_eq (span_range_pow_le_riemannRochSpace_zsmul_poles hF _
      (n := g + 1) (by omega)) ?_).ge hz
  · rintro _ ⟨i, rfl⟩
    exact pow_mem (IntermediateField.mem_adjoin_simple_self K x) _
  · rw [Units.val_mk0, hx.finrank_span_range_pow, ← Divisor.dim_def,
      dim_zsmul_poles hF hex hg hx hdeg le_rfl]
    omega

/-- **A root of `Z² + a(x)Z - b(x)` with `deg a ≤ g` and `deg b ≤ 2g` lies in `K(x)`** when
`[F : K(x)] = 2`, where `g` is the genus of `F`: it lies in `L(g (x)_∞)`. -/
lemma mem_adjoin_of_sq_add_mul_eq (hF : IsFunctionField K F) (hex : IsIntegrallyClosedIn K F)
    (hg : genus K F = g) (hx : Transcendental K x) (hdeg : Module.finrank K⟮x⟯ F = 2)
    (ha : a.natDegree ≤ g) (hb : b.natDegree ≤ 2 * g) (h : z ^ 2 + aeval x a * z = aeval x b) :
    z ∈ K⟮x⟯ :=
  mem_adjoin_of_mem_riemannRochSpace hF hex hg hx hdeg <|
    mem_riemannRochSpace_zsmul_poles_of_sq_add_mul_eq hF hx ha hb h

/-- The embedding `K(X) ≃ K(x) ⊆ F` attached to a function `x` transcendental over `K`, sending `X`
to `x`. -/
noncomputable def ratFuncAlgHom (hx : Transcendental K x) : RatFunc K →ₐ[K] F :=
  K⟮x⟯.val.comp (RatFunc.algEquivOfTranscendental x hx).toAlgHom

/-- The embedding `K(X) → F` sends `q(X)` to `q(x)`. -/
@[simp]
lemma ratFuncAlgHom_algebraMap (hx : Transcendental K x) (q : K[X]) :
    ratFuncAlgHom hx (algebraMap K[X] (RatFunc K) q) = aeval x q := by
  simp [ratFuncAlgHom]

/-- The embedding `K(X) → F` takes values in `K(x)`. -/
lemma ratFuncAlgHom_mem (hx : Transcendental K x) (r : RatFunc K) : ratFuncAlgHom hx r ∈ K⟮x⟯ :=
  (RatFunc.algEquivOfTranscendental x hx r).2

end LeanBridge

namespace HyperellipticEquation

open LeanBridge

variable (E x y) in
/-- **Weierstrass coordinates** of a function field `F / K` for a Weierstrass equation
`y² + h(x)y = f(x)` (LMFDB `g2c.g2curve`): a function `x` transcendental over `K` with
`[F : K(x)] = 2`, and a function `y ∉ K(x)` satisfying the equation. Then `F = K(x, y)`, and `F` is
isomorphic over `K` to the function field of the equation
(`HyperellipticEquation.IsWeierstrassCoordinates.algEquiv`). -/
structure IsWeierstrassCoordinates : Prop where
  /-- `x` is transcendental over `K`. -/
  transcendental : Transcendental K x
  /-- `K(x)` has index two in `F`. -/
  finrank_adjoin : Module.finrank K⟮x⟯ F = 2
  /-- `y` does not lie in `K(x)`. -/
  notMem_adjoin : y ∉ K⟮x⟯
  /-- `(x, y)` satisfies the equation `y² + h(x)y = f(x)`. -/
  equation : y ^ 2 + aeval x E.h * y = aeval x E.f

/-- **A function `x` with `[F : K(x)] = 2` is the first of some Weierstrass coordinates**, for an
equation of the genus `g` of `F`, over an exact constant field `K`, in every characteristic. Here
`y ∈ L((g + 1) (x)_∞)` is not a polynomial in `x`, and the equation writes `y²` in the basis `xⁱ`
(`i ≤ 2g + 2`), `xʲy` (`j ≤ g + 1`) of `L((2g + 2) (x)_∞)`. -/
lemma exists_isWeierstrassCoordinates (hF : IsFunctionField K F) (hex : IsIntegrallyClosedIn K F)
    (hg : genus K F = g) (hx : Transcendental K x) (hdeg : Module.finrank K⟮x⟯ F = 2) :
    ∃ (E : HyperellipticEquation g K) (y : F), E.IsWeierstrassCoordinates x y := by
  -- `ℓ((g + 1)A) = g + 3` and `ℓ((2g + 2)A) = 3g + 5` for `A = (x)_∞`.
  have h₁ :
      Divisor.dim (((g + 1 : ℕ) : ℤ) • Divisor.poles hF (Units.mk0 x hx.ne_zero)) = g + 3 := by
    rw [dim_zsmul_poles hF hex hg hx hdeg (by omega)]
    omega
  have h₂ : Divisor.dim (((2 * g + 2 : ℕ) : ℤ) • Divisor.poles hF (Units.mk0 x hx.ne_zero)) =
      3 * g + 5 := by
    rw [dim_zsmul_poles hF hex hg hx hdeg (by omega)]
    omega
  rw [Divisor.dim_def] at h₁ h₂
  set A : Divisor K F := Divisor.poles hF (Units.mk0 x hx.ne_zero)
  let ι : K[X] →ₗ[K] F := (aeval x).toLinearMap
  have hinj : Function.Injective ι := transcendental_iff_injective.mp hx
  -- The polynomials of degree at most `g + 1` in `x` form a subspace of `L((g + 1)A)` of
  -- dimension `g + 2`.
  have hV : Module.finrank K ((degreeLT K (g + 2)).map ι) = g + 2 := by
    rw [← (Submodule.equivMapOfInjective ι hinj _).finrank_eq, finrank_degreeLT]
  have hle : (degreeLT K (g + 2)).map ι ≤ riemannRochSpace (((g + 1 : ℕ) : ℤ) • A) := by
    rintro _ ⟨q, hq, rfl⟩
    exact aeval_mem_riemannRochSpace_zsmul_poles hF hx (mem_degreeLT_succ_iff_natDegree_le.mp hq)
  rcases exists_mem_notMem_of_lt (hle.lt_of_ne fun h ↦ by rw [h] at hV; omega) with ⟨y, hy₁, hyV⟩
  have hy : y ∉ K⟮x⟯ := fun hyx ↦ hyV <| by
    rcases exists_aeval_eq_of_mem_adjoin_of_mem_riemannRochSpace hF hx hyx hy₁ with ⟨q, hq, rfl⟩
    exact ⟨q, mem_degreeLT_succ_iff_natDegree_le.mpr hq, rfl⟩
  -- The functions `xⁱ` (`i ≤ 2g + 2`) and `xʲy` (`j ≤ g + 1`) form a basis of `L((2g + 2)A)`.
  let Φ : degreeLT K (2 * g + 3) × degreeLT K (g + 2) →ₗ[K] F :=
    (ι ∘ₗ (degreeLT K (2 * g + 3)).subtype).coprod
      (LinearMap.mulRight K y ∘ₗ ι ∘ₗ (degreeLT K (g + 2)).subtype)
  have hΦ (u : degreeLT K (2 * g + 3)) (v : degreeLT K (g + 2)) :
      Φ (u, v) = aeval x u.1 + aeval x v.1 * y :=
    rfl
  have hΦinj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨u, v⟩ h
    rw [hΦ] at h
    have hv : v = 0 := by
      by_contra hv
      have hvx : aeval x v.1 ≠ 0 := fun h₀ ↦
        hv (Subtype.ext (hinj (h₀.trans (map_zero ι).symm) : v.1 = 0))
      refine hy ?_
      rw [show y = -aeval x u.1 / aeval x v.1 by field_simp; linear_combination h]
      exact div_mem (neg_mem aeval_mem_adjoin_simple) aeval_mem_adjoin_simple
    rw [hv, Submodule.coe_zero, map_zero, zero_mul, add_zero] at h
    exact Prod.ext (Subtype.ext (hinj (h.trans (map_zero ι).symm))) hv
  have hadd : ((g + 1 : ℕ) : ℤ) • A + ((g + 1 : ℕ) : ℤ) • A = ((2 * g + 2 : ℕ) : ℤ) • A := by
    rw [← add_smul]
    congr 1
    omega
  have hrange : LinearMap.range Φ = riemannRochSpace (((2 * g + 2 : ℕ) : ℤ) • A) := by
    have : FiniteDimensional K (riemannRochSpace (((2 * g + 2 : ℕ) : ℤ) • A)) :=
      finiteDimensional_riemannRochSpace hF _
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · rintro _ ⟨⟨u, v⟩, rfl⟩
      rw [hΦ, ← hadd]
      refine add_mem ?_ (mul_mem_riemannRochSpace_add (aeval_mem_riemannRochSpace_zsmul_poles hF hx
        (mem_degreeLT_succ_iff_natDegree_le.mp v.2)) hy₁)
      rw [hadd]
      exact aeval_mem_riemannRochSpace_zsmul_poles hF hx (mem_degreeLT_succ_iff_natDegree_le.mp u.2)
    · rw [LinearMap.finrank_range_of_inj hΦinj, Module.finrank_prod, finrank_degreeLT,
        finrank_degreeLT, h₂]
      omega
  have hy₂ : y ^ 2 ∈ LinearMap.range Φ := by
    rw [hrange, sq, ← hadd]
    exact mul_mem_riemannRochSpace_add hy₁ hy₁
  rcases hy₂ with ⟨⟨u, v⟩, huv⟩
  rw [hΦ] at huv
  refine ⟨⟨-v.1, u.1, (natDegree_neg _).trans_le (mem_degreeLT_succ_iff_natDegree_le.mp v.2),
    mem_degreeLT_succ_iff_natDegree_le.mp u.2⟩, y, hx, hdeg, hy, ?_⟩
  rw [map_neg]
  linear_combination -huv

/-- **Every genus two function field has Weierstrass coordinates** (LMFDB `g2c.g2curve`): over an
exact constant field `K`, in every characteristic, `F` is generated by functions `x` and `y` with
`[F : K(x)] = 2` and `y² + h(x)y = f(x)`, where `deg h ≤ 3` and `deg f ≤ 6`. -/
lemma exists_isWeierstrassCoordinates_of_genus_eq_two (hF : IsFunctionField K F)
    (hex : IsIntegrallyClosedIn K F) (hg : genus K F = 2) :
    ∃ (E : HyperellipticEquation 2 K) (x y : F), E.IsWeierstrassCoordinates x y := by
  rcases exists_transcendental_finrank_adjoin_eq_two_of_genus_eq_two hF hex hg with ⟨x, hx, hdeg⟩
  exact (exists_isWeierstrassCoordinates hF hex hg hx hdeg).imp fun E ⟨y, hW⟩ ↦ ⟨x, y, hW⟩

namespace IsWeierstrassCoordinates

/-- **The equation polynomial `Y² + h(x)Y - f(x)` of Weierstrass coordinates is irreducible** over
`K(x)`: a root `r` in `K(x)` would give `(y - r)(y + r + h(x)) = 0`, putting `y` in `K(x)`. -/
lemma irreducible_equationPolynomial (hW : E.IsWeierstrassCoordinates x y) :
    Irreducible E.equationPolynomial := by
  refine irreducible_of_degree_le_three_of_not_isRoot (by simp [natDegree_equationPolynomial])
    fun r hr ↦ hW.notMem_adjoin ?_
  rw [IsRoot, ← coe_aeval_eq_eval, aeval_equationPolynomial] at hr
  set φ : RatFunc K →ₐ[K] F := ratFuncAlgHom hW.transcendental
  have h : φ r ^ 2 + aeval x E.h * φ r - aeval x E.f = 0 := by
    simpa only [Algebra.algebraMap_self, RingHom.id_apply, map_sub, map_add, map_mul, map_pow,
      map_zero, φ, ratFuncAlgHom_algebraMap] using congrArg φ hr
  have hfac : (y - φ r) * (y + φ r + aeval x E.h) = 0 := by
    linear_combination hW.equation - h
  rcases mul_eq_zero.mp hfac with h₁ | h₁
  · rw [sub_eq_zero.mp h₁]
    exact ratFuncAlgHom_mem _ r
  · rw [show y = -(φ r + aeval x E.h) by linear_combination h₁]
    exact neg_mem (add_mem (ratFuncAlgHom_mem _ r) aeval_mem_adjoin_simple)

/-- The `K`-algebra map from the function field `K(x)[Y] / (Y² + h(x)Y - f(x))` of a Weierstrass
equation to a function field with Weierstrass coordinates `x`, `y` for it, sending `x` to `x` and
the class of `Y` to `y`. -/
noncomputable def algHom (hW : E.IsWeierstrassCoordinates x y) : E.FunctionField →ₐ[K] F :=
  AdjoinRoot.liftAlgHom E.equationPolynomial (ratFuncAlgHom hW.transcendental) y <| by
    simp only [equationPolynomial, eval₂_sub, eval₂_add, eval₂_mul, eval₂_X_pow, eval₂_C, eval₂_X,
      RingHom.coe_coe, ratFuncAlgHom_algebraMap]
    exact sub_eq_zero.mpr hW.equation

/-- The map from the function field of the equation sends the class of `Y` to `y`. -/
@[simp]
lemma algHom_y (hW : E.IsWeierstrassCoordinates x y) : hW.algHom E.y = y :=
  AdjoinRoot.liftAlgHom_root ..

/-- The map from the function field of the equation sends `q(x)` to `q(x)`. -/
lemma algHom_algebraMap (hW : E.IsWeierstrassCoordinates x y) (q : K[X]) : hW.algHom
    (algebraMap (RatFunc K) E.FunctionField (algebraMap K[X] (RatFunc K) q)) = aeval x q := by
  rw [algHom, AdjoinRoot.algebraMap_eq, AdjoinRoot.liftAlgHom_of, ratFuncAlgHom_algebraMap]

/-- The map from the function field of the equation is injective, its source being a field. -/
lemma injective_algHom (hW : E.IsWeierstrassCoordinates x y) : Function.Injective hW.algHom := by
  have : Fact (Irreducible E.equationPolynomial) := ⟨hW.irreducible_equationPolynomial⟩
  exact hW.algHom.toRingHom.injective

/-- **The map from the function field of the equation is surjective**: `1` and `y` form a basis
of `F` over `K(x)`. -/
lemma surjective_algHom (hW : E.IsWeierstrassCoordinates x y) : Function.Surjective hW.algHom := by
  have : FiniteDimensional K⟮x⟯ F := Module.finite_of_finrank_eq_succ hW.finrank_adjoin
  have hli : LinearIndependent K⟮x⟯ ![(1 : F), y] := by
    refine LinearIndependent.pair_iff.mpr fun s t hst ↦ ?_
    rw [Algebra.smul_def, Algebra.smul_def, mul_one, IntermediateField.algebraMap_apply,
      IntermediateField.algebraMap_apply] at hst
    have ht : t = 0 := by
      by_contra ht
      have ht' : (t : F) ≠ 0 := fun h ↦ ht (Subtype.ext h)
      refine hW.notMem_adjoin ?_
      rw [show y = -(s : F) / t by field_simp; linear_combination hst]
      exact div_mem (neg_mem s.2) t.2
    rw [ht, IntermediateField.coe_zero, zero_mul, add_zero] at hst
    exact ⟨Subtype.ext hst, ht⟩
  have hspan : Submodule.span K⟮x⟯ (Set.range ![(1 : F), y]) = ⊤ :=
    hli.span_eq_top_of_card_eq_finrank' (by simp [hW.finrank_adjoin])
  intro z
  rcases (Submodule.mem_span_range_iff_exists_fun K⟮x⟯).mp (hspan ▸ Submodule.mem_top (x := z))
    with ⟨c, hc⟩
  refine ⟨AdjoinRoot.of _ ((RatFunc.algEquivOfTranscendental x hW.transcendental).symm (c 0)) +
    AdjoinRoot.of _ ((RatFunc.algEquivOfTranscendental x hW.transcendental).symm (c 1)) * E.y, ?_⟩
  rw [← hc, Fin.sum_univ_two, map_add, map_mul, algHom_y, algHom, AdjoinRoot.liftAlgHom_of,
    AdjoinRoot.liftAlgHom_of]
  simp [ratFuncAlgHom, Algebra.smul_def]

/-- **The function field of the equation is isomorphic to `F`** (LMFDB `g2c.g2curve`), through the
map sending `x` to `x` and the class of `Y` to `y`. -/
noncomputable def algEquiv (hW : E.IsWeierstrassCoordinates x y) : E.FunctionField ≃ₐ[K] F :=
  .ofBijective hW.algHom ⟨hW.injective_algHom, hW.surjective_algHom⟩

/-- The isomorphism sends the class of `Y` to `y`. -/
@[simp]
lemma algEquiv_y (hW : E.IsWeierstrassCoordinates x y) : hW.algEquiv E.y = y :=
  hW.algHom_y

/-- The isomorphism sends `q(x)` to `q(x)`. -/
lemma algEquiv_algebraMap (hW : E.IsWeierstrassCoordinates x y) (q : K[X]) : hW.algEquiv
    (algebraMap (RatFunc K) E.FunctionField (algebraMap K[X] (RatFunc K) q)) = aeval x q :=
  hW.algHom_algebraMap q

/-- **The equation of Weierstrass coordinates has `deg h = g + 1` or `deg f ≥ 2g + 1`**, where `g`
is the genus of `F`, in every characteristic (LMFDB `g2c.g2curve`, for `g = 2`): otherwise
`y ∈ L(g (x)_∞) ⊆ K(x)`. -/
lemma natDegree_h_eq_or_le_natDegree_f (hF : IsFunctionField K F) (hex : IsIntegrallyClosedIn K F)
    (hg : genus K F = g) (hW : E.IsWeierstrassCoordinates x y) :
    E.h.natDegree = g + 1 ∨ 2 * g + 1 ≤ E.f.natDegree := by
  by_contra! h
  exact hW.notMem_adjoin <| mem_adjoin_of_sq_add_mul_eq hF hex hg hW.transcendental
    hW.finrank_adjoin (Nat.lt_succ_iff.mp (E.natDegree_h_le.lt_of_ne h.1)) (Nat.lt_succ_iff.mp h.2)
    hW.equation

/-- The function `w = 2y + h(x)` satisfies `w² = 4f(x) + h(x)²`. -/
lemma two_mul_add_sq (hW : E.IsWeierstrassCoordinates x y) :
    (2 * y + aeval x E.h) ^ 2 = aeval x E.simplifiedPolynomial := by
  rw [simplifiedPolynomial, map_add, map_mul, map_pow, map_ofNat]
  linear_combination 4 * hW.equation

variable [Invertible (2 : K)] in
/-- Away from characteristic two, the function `w = 2y + h(x)` does not lie in `K(x)`. -/
lemma two_mul_add_notMem_adjoin (hW : E.IsWeierstrassCoordinates x y) :
    2 * y + aeval x E.h ∉ K⟮x⟯ := by
  refine fun hmem ↦ hW.notMem_adjoin ?_
  have hy : y = algebraMap K F ⅟2 * (2 * y + aeval x E.h - aeval x E.h) := by
    rw [add_sub_cancel_right, ← mul_assoc, ← map_ofNat (algebraMap K F) 2, ← map_mul,
      invOf_mul_self, map_one, one_mul]
  rw [hy]
  exact mul_mem (IntermediateField.algebraMap_mem _ _) (sub_mem hmem aeval_mem_adjoin_simple)

variable [Invertible (2 : K)] in
/-- **The equation of Weierstrass coordinates has `deg(4f + h²) ≥ 2g + 1`** away from characteristic
two, where `g` is the genus of `F`: otherwise `w = 2y + h(x)` would lie in `L(g (x)_∞) ⊆ K(x)`. -/
lemma le_natDegree_simplifiedPolynomial (hF : IsFunctionField K F) (hex : IsIntegrallyClosedIn K F)
    (hg : genus K F = g) (hW : E.IsWeierstrassCoordinates x y) :
    2 * g + 1 ≤ E.simplifiedPolynomial.natDegree :=
  not_lt.mp fun h ↦ hW.two_mul_add_notMem_adjoin <| mem_adjoin_of_sq_add_mul_eq hF hex hg
    hW.transcendental hW.finrank_adjoin (a := 0) (by simp) (Nat.lt_succ_iff.mp h)
    (by simpa using hW.two_mul_add_sq)

variable [Invertible (2 : K)] in
/-- **The equation of Weierstrass coordinates has `4f + h²` squarefree** away from characteristic
two: if `q² ∣ 4f + h²` with `q` nonconstant, then `w / q(x)`, with `w = 2y + h(x)`, is a root of
`Z² - b(x)` with `deg b ≤ 2g`, where `g` is the genus of `F`, putting `w` in `K(x)`. -/
lemma squarefree_simplifiedPolynomial (hF : IsFunctionField K F) (hex : IsIntegrallyClosedIn K F)
    (hg : genus K F = g) (hW : E.IsWeierstrassCoordinates x y) :
    Squarefree E.simplifiedPolynomial := by
  have hs : E.simplifiedPolynomial ≠ 0 :=
    ne_zero_of_natDegree_gt (hW.le_natDegree_simplifiedPolynomial hF hex hg)
  rintro q ⟨s₀, hs₀⟩
  by_contra hu
  have hq₀ : q ≠ 0 := by
    rintro rfl
    exact hs (by rw [hs₀, zero_mul, zero_mul])
  have hs₀' : s₀ ≠ 0 := by
    rintro rfl
    exact hs (by rw [hs₀, mul_zero])
  have hq : 1 ≤ q.natDegree := Nat.one_le_iff_ne_zero.mpr fun h ↦ hu <|
    isUnit_iff_degree_eq_zero.mpr (by rw [degree_eq_natDegree hq₀, h, Nat.cast_zero])
  have hdeg : q.natDegree + q.natDegree + s₀.natDegree = E.simplifiedPolynomial.natDegree := by
    rw [hs₀, natDegree_mul (mul_ne_zero hq₀ hq₀) hs₀', natDegree_mul hq₀ hq₀]
  have hs₆ : E.simplifiedPolynomial.natDegree ≤ 2 * g + 2 :=
    E.natDegree_simplifiedPolynomial.trans_le E.natDegree_rhs_le
  have hqx : aeval x q ≠ 0 := fun h ↦ hW.transcendental ⟨q, hq₀, h⟩
  refine hW.two_mul_add_notMem_adjoin ?_
  rw [show 2 * y + aeval x E.h = (2 * y + aeval x E.h) / aeval x q * aeval x q by field_simp]
  refine mul_mem (mem_adjoin_of_sq_add_mul_eq hF hex hg hW.transcendental hW.finrank_adjoin
    (a := 0) (by simp) (b := s₀) (by omega) ?_) aeval_mem_adjoin_simple
  rw [map_zero, zero_mul, add_zero, div_pow, hW.two_mul_add_sq, hs₀, map_mul, map_mul]
  field_simp

variable [PerfectField K] [Invertible (2 : K)] in
/-- **The equation of Weierstrass coordinates has nonzero discriminant over a perfect field in which
`2` is invertible** (LMFDB `g2c.g2curve`): `4f + h²` is squarefree, hence separable, of degree
`2g + 1` or `2g + 2`, where `g` is the genus of `F`. -/
lemma discriminant_ne_zero (hF : IsFunctionField K F) (hex : IsIntegrallyClosedIn K F)
    (hg : genus K F = g) (hW : E.IsWeierstrassCoordinates x y) : E.discriminant ≠ 0 := by
  have hsep : E.rhs.Separable := by
    have h : (4 * E.rhs).Separable := by
      rw [four_mul_rhs]
      exact PerfectField.separable_iff_squarefree.mpr (hW.squarefree_simplifiedPolynomial hF hex hg)
    exact h.of_mul_right
  have hd : E.rhs.discr ≠ 0 := (discr_ne_zero_iff hsep.ne_zero).mpr hsep
  have h₂ : (2 : K) ≠ 0 := Invertible.ne_zero 2
  have hle : E.rhs.natDegree ≤ 2 * g + 2 := E.natDegree_rhs_le
  have hge : 2 * g + 1 ≤ E.rhs.natDegree :=
    (hW.le_natDegree_simplifiedPolynomial hF hex hg).trans_eq E.natDegree_simplifiedPolynomial
  rcases (by omega : E.rhs.natDegree = 2 * g + 1 ∨ E.rhs.natDegree = 2 * g + 2) with h | h
  · rw [E.discriminant_of_natDegree_eq_add_one h]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ h₂)
      (pow_ne_zero _ (leadingCoeff_ne_zero.mpr hsep.ne_zero))) hd
  · rw [E.discriminant_of_natDegree_eq h]
    exact mul_ne_zero (pow_ne_zero _ h₂) hd

end IsWeierstrassCoordinates

/-- **Every genus two function field is the function field of a Weierstrass equation**
`y² + h(x)y = f(x)` with `deg h = 3` or `deg f ∈ {5, 6}` (LMFDB `g2c.g2curve`), over its exact
constant field, in every characteristic. -/
lemma exists_algEquiv_functionField_of_genus_eq_two (hF : IsFunctionField K F)
    (hex : IsIntegrallyClosedIn K F) (hg : genus K F = 2) : ∃ E : HyperellipticEquation 2 K,
      (E.h.natDegree = 3 ∨ 5 ≤ E.f.natDegree) ∧ Nonempty (E.FunctionField ≃ₐ[K] F) := by
  rcases exists_isWeierstrassCoordinates_of_genus_eq_two hF hex hg with ⟨E, x, y, hW⟩
  exact ⟨E, hW.natDegree_h_eq_or_le_natDegree_f hF hex hg, ⟨hW.algEquiv⟩⟩

end HyperellipticEquation
