import LeanBridge.ForMathlib.FieldTheory.FunctionField.Hyperelliptic.WeierstrassPoint
import TauCeti.FieldTheory.FunctionField.ConstantExtension.Basis
import TauCeti.FieldTheory.FunctionField.ConstantExtension.Fibre
import TauCeti.FieldTheory.FunctionField.ConstantExtension.Genus.Basic
import TauCeti.FieldTheory.FunctionField.ConstantExtension.RiemannRoch

/-!
# Rational Weierstrass points over an algebraic closure

The LMFDB counts the rational Weierstrass points of a hyperelliptic curve `X` over a field `k`
(LMFDB `g2c.num_rat_wpts`): the Weierstrass points of `X` over an algebraic closure `k̄`, the
ramification points of its 2-to-1 map to the projective line over `k̄`, that are defined over `k`.
Let `F / k` be the function field of `X`, with exact constant field `k` and genus `g ≥ 2`, and
`F' = F · k'` its function field over an algebraic extension `k'` of `k` (`k̄` in the knowl). The
points of `X` over `k'` are the places of `F' / k'`; such a point is defined over `k` when it lies
over a `k`-rational point of `X`, that is when its restriction to `F` has degree one. So the knowl's
count is the number of places in `LeanBridge.weierstrassPlaces k' F'` whose restriction to `F` has
degree one (`LeanBridge.numRationalGeometricWeierstrassPoints`). LeanBridge's
`LeanBridge.numRationalWeierstrassPoints k F` counts instead the places of `F / k` of degree one
that ramify in a double cover of the projective line defined over `k`.

The two counts agree as soon as a place of `F'` over a place of `F` of degree one is a Weierstrass
place exactly when the place below is, since exactly one place of `F'` lies over each place of `F`
of degree one (`LeanBridge.numRationalGeometricWeierstrassPoints_eq_of_forall_restrict_mem_iff`).
This holds when `k' / k` is separable, for instance for `k̄` over a perfect field such as `ℚ`
(`LeanBridge.restrict_mem_weierstrassPlaces_iff` and
`LeanBridge.numRationalGeometricWeierstrassPoints_eq`): the place `P'` over a place `P` of degree
one is unramified and of degree one, so the conorm of `nP` is `nP'`; separable constant field
extensions preserve the dimensions of Riemann–Roch spaces, so `ℓ(nP') = ℓ(nP)` for every `n`, and
`2` is a pole number at `P'` exactly when it is one at `P`; and for genus at least two, a place of
degree one is a Weierstrass place exactly when `2` is a pole number at it
(`LeanBridge.mem_weierstrassPlaces_iff_isPoleNumber_two`), on both sides. For `k̄` over an imperfect
field, such as `𝔽₃(t)`, it holds when `F` is geometrically reduced and its genus does not drop, as
for the function field of a smooth curve (`InseparableWeierstrassPoint.lean`).

The results on `LeanBridge.numRationalWeierstrassPoints` therefore hold for the knowl's count when
`k' / k` is separable: there are none when no double cover of the projective line is defined over
`k`, and away from characteristic two there are at most `2g + 2`, never exactly `2g + 1`, and there
is one exactly when `X` has a model `y² = f(x)` over `k` with `deg f = 2g + 1`, in which it is the
point at infinity. For smooth curves they hold over every field
(`AlgebraicGeometry/Curve/GeometricWeierstrassPoint.lean`).

## Main definitions

* `LeanBridge.numRationalGeometricWeierstrassPoints` (LMFDB `g2c.num_rat_wpts`): the number of
  Weierstrass points of `F' / k'` defined over `k`.

## Main results

* `LeanBridge.isHyperellipticFunctionField_of_finrank_adjoin_eq_two`: away from characteristic two,
  a function field of genus at least two with a rational subfield of index two is hyperelliptic.
* `LeanBridge.restrict_mem_weierstrassPlaces_iff`: a place of `F'` over a place of degree one of `F`
  is a Weierstrass place exactly when the place below is.
* `LeanBridge.numRationalGeometricWeierstrassPoints_eq_of_forall_restrict_mem_iff` (LMFDB
  `g2c.num_rat_wpts`): the two counts agree when the Weierstrass places match under restriction.
* `LeanBridge.numRationalGeometricWeierstrassPoints_eq` (LMFDB `g2c.num_rat_wpts`): the Weierstrass
  points of `F' / k'` defined over `k` are as many as the Weierstrass places of `F / k` of degree
  one.
* `LeanBridge.numRationalGeometricWeierstrassPoints_eq_zero` (LMFDB `g2c.num_rat_wpts`): there are
  none when no double cover of the projective line is defined over `k`.
* `LeanBridge.numRationalGeometricWeierstrassPoints_le` and
  `LeanBridge.numRationalGeometricWeierstrassPoints_ne_two_mul_genus_add_one` (LMFDB
  `g2c.num_rat_wpts`): there are at most `2g + 2`, and never `2g + 1`.
* `LeanBridge.exists_sq_eq_aeval_natDegree_eq_two_mul_genus_add_one_of_constantCompositum_eq_top`
  (LMFDB `g2c.num_rat_wpts`): moving a Weierstrass point defined over `k` to infinity gives a model
  with `deg f = 2g + 1`.
* `LeanBridge.exists_mem_weierstrassPlaces_degree_restrict_eq_one_ord_restrict_neg_of_odd` (LMFDB
  `g2c.num_rat_wpts`): a model with `deg f` odd has a Weierstrass point defined over `k` at
  infinity.

## References

* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., GTM 254, Springer, 2009,
  Sections 3.6 and 6.2.
-/

open Polynomial TauCeti AlgebraicGeometry

open scoped IntermediateField

namespace LeanBridge

variable {k F k' F' : Type*} [Field k] [Field F] [Field k'] [Field F'] [Algebra k F] [Algebra k k']
  [Algebra k F'] [Algebra F F'] [Algebra k' F'] [IsScalarTower k F F'] [IsScalarTower k k' F']
  [Algebra.IsIntegral F F'] {P' : Place k' F'} {x y : F} {f : k[X]}

/-- **A function field of genus at least two with a rational subfield of index two is
hyperelliptic** away from characteristic two, where an extension of degree two is separable. -/
lemma isHyperellipticFunctionField_of_finrank_adjoin_eq_two (h2 : (2 : k) ≠ 0) (hg : 2 ≤ genus k F)
    (hx : Transcendental k x) (hx2 : Module.finrank k⟮x⟯ F = 2) :
    IsHyperellipticFunctionField k F :=
  ⟨hg, x, hx, hx2, Algebra.isSeparable_of_finrank_eq_two
    (fun h ↦ h2 ((algebraMap k k⟮x⟯).injective (by rwa [map_ofNat, map_zero]))) hx2⟩

variable [Algebra.IsSeparable k k'] in
/-- **A place over a rational place is a Weierstrass place exactly when the place below is**: let
`k` be the exact constant field of `F`, of genus at least two, and `F' = F · k'` for a separable
algebraic extension `k' / k`. If a place `P'` of `F' / k'` lies over a place `P` of `F / k` of
degree one, then `P'` is a Weierstrass place of `F' / k'` exactly when `P` is one of `F / k`: both
mean that `2` is a pole number, and `ℓ(nP') = ℓ(nP)` since the conorm of `nP` is `nP'`. -/
lemma restrict_mem_weierstrassPlaces_iff (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    (hg : 2 ≤ genus k F) (h : constantCompositum F k' F' = ⊤) (hP' : (P'.restrict k F).degree = 1) :
    P'.restrict k F ∈ weierstrassPlaces k F ↔ P' ∈ weierstrassPlaces k' F' := by
  have hF' : IsFunctionField k' F' := hF.of_constantCompositum_eq_top h
  have hg' : 2 ≤ genus k' F' := by rwa [genus_eq_genus_of_constantCompositum_eq_top hF hex h]
  have huniq : ∃! Q' : Place k' F', Q'.restrict k F = P'.restrict k F :=
    Place.existsUnique_restrict_eq_of_degree_eq_one_of_constantCompositum_eq_top hF h hP'
  have hfib : {Q' : Place k' F' | Q'.restrict k F = P'.restrict k F} = {P'} :=
    Set.eq_singleton_iff_unique_mem.mpr ⟨rfl, fun Q' hQ' ↦ huniq.unique hQ' rfl⟩
  have hdeg : P'.degree = 1 := by
    rw [← hP', ← Place.finsum_degree_restrict_eq_degree_of_constantCompositum_eq_top hF hex h, hfib,
      finsum_mem_singleton]
  have (P : Place k F) : Finite {Q' : Place k' F' // Q'.restrict k F = P} :=
    (P.finite_setOf_restrict_eq_of_constantCompositum_eq_top hF h).to_subtype
  have hcon (n : ℤ) : Divisor.conorm k' F' (n • WeilDivisor.ofPoint (P'.restrict k F)) =
      n • WeilDivisor.ofPoint P' := by
    refine WeilDivisor.ext fun Q' ↦ ?_
    rw [Divisor.coeff_conorm, Q'.ramificationIdx_eq_one_of_constantCompositum_eq_top (k := k) h,
      Nat.cast_one, one_mul, WeilDivisor.coeff_zsmul, WeilDivisor.coeff_zsmul]
    rcases eq_or_ne Q' P' with rfl | hQ'
    · rw [WeilDivisor.coeff_ofPoint_self, WeilDivisor.coeff_ofPoint_self]
    · rw [WeilDivisor.coeff_ofPoint_of_ne hQ',
        WeilDivisor.coeff_ofPoint_of_ne fun hQ ↦ hQ' (huniq.unique hQ rfl)]
  rw [mem_weierstrassPlaces_iff_isPoleNumber_two hF hex hg hP',
    mem_weierstrassPlaces_iff_isPoleNumber_two hF' (hex.of_constantCompositum_eq_top h) hg' hdeg,
    (P'.restrict k F).isPoleNumber_iff_dim_lt hF two_pos, P'.isPoleNumber_iff_dim_lt hF' two_pos,
    ← hcon, ← hcon, Divisor.dim_conorm hex h hF, Divisor.dim_conorm hex h hF]

variable (k F k' F') in
/-- **The number of rational Weierstrass points** of a curve as the LMFDB defines it (LMFDB
`g2c.num_rat_wpts`): for the function field `F' = F · k'` of the curve over an algebraic extension
`k'` of `k`, an algebraic closure in the knowl, the number of Weierstrass points of `F' / k'` that
are defined over `k`, that is the places of `F' / k'` that ramify in a double cover of the
projective line over `k'` and lie over a place of `F / k` of degree one. -/
noncomputable def numRationalGeometricWeierstrassPoints : ℕ :=
  {P' ∈ weierstrassPlaces k' F' | (P'.restrict k F).degree = 1}.ncard

variable [Algebra.IsAlgebraic k k'] in
/-- **Counting the rational Weierstrass points by restriction** (LMFDB `g2c.num_rat_wpts`): let
`F' = F · k'` for an algebraic extension `k' / k`, separable or not. If a place of `F' / k'` over a
place of `F / k` of degree one is a Weierstrass place exactly when the place below is, then the
Weierstrass points of `F' / k'` defined over `k` are as many as the Weierstrass places of `F / k` of
degree one, since exactly one place of `F'` lies over each place of `F` of degree one. -/
lemma numRationalGeometricWeierstrassPoints_eq_of_forall_restrict_mem_iff (hF : IsFunctionField k F)
    (h : constantCompositum F k' F' = ⊤)
    (H : ∀ Q' : Place k' F', (Q'.restrict k F).degree = 1 →
      (Q'.restrict k F ∈ weierstrassPlaces k F ↔ Q' ∈ weierstrassPlaces k' F')) :
    numRationalGeometricWeierstrassPoints k F k' F' = numRationalWeierstrassPoints k F := by
  rw [numRationalGeometricWeierstrassPoints, numRationalWeierstrassPoints]
  refine Set.ncard_congr (fun P' _ ↦ P'.restrict k F) (fun P' hP' ↦ ⟨(H P' hP'.2).2 hP'.1, hP'.2⟩)
    (fun P₁ P₂ hP₁ _ he ↦
      (Place.existsUnique_restrict_eq_of_degree_eq_one_of_constantCompositum_eq_top hF h
        hP₁.2).unique rfl he.symm) fun P hP ↦ ?_
  rcases (Place.existsUnique_restrict_eq_of_degree_eq_one_of_constantCompositum_eq_top hF h
    hP.2).exists with ⟨P', rfl⟩
  exact ⟨P', ⟨(H P' hP.2).1 hP.1, hP.2⟩, rfl⟩

variable [Algebra.IsSeparable k k'] in
/-- **The rational Weierstrass points are the rational places that ramify in a double cover defined
over `k`** (LMFDB `g2c.num_rat_wpts`): let `k` be the exact constant field of `F`, of genus at least
two, and `F' = F · k'` for a separable algebraic extension `k' / k`, for instance an algebraic
closure of a perfect field `k`. The Weierstrass points of `F' / k'` defined over `k` are as many as
the places of `F / k` of degree one ramified in a double cover of the projective line defined over
`k`, by restriction. -/
lemma numRationalGeometricWeierstrassPoints_eq (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) (hg : 2 ≤ genus k F) (h : constantCompositum F k' F' = ⊤) :
    numRationalGeometricWeierstrassPoints k F k' F' = numRationalWeierstrassPoints k F :=
  numRationalGeometricWeierstrassPoints_eq_of_forall_restrict_mem_iff hF h fun _ ↦
    restrict_mem_weierstrassPlaces_iff hF hex hg h

variable [Algebra.IsSeparable k k'] in
/-- **No rational Weierstrass points without a double cover defined over `k`** (LMFDB
`g2c.num_rat_wpts`): if `F` has no rational subfield `k(x)` of index two, then no Weierstrass point
of `F' = F · k'` is defined over `k`. This is the case of a curve of odd genus whose canonical image
is a conic without rational points. -/
lemma numRationalGeometricWeierstrassPoints_eq_zero (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) (hg : 2 ≤ genus k F) (h : constantCompositum F k' F' = ⊤)
    (hx : ∀ z : F, Transcendental k z → Module.finrank k⟮z⟯ F ≠ 2) :
    numRationalGeometricWeierstrassPoints k F k' F' = 0 := by
  have he : {P ∈ weierstrassPlaces k F | P.degree = 1} = ∅ :=
    Set.eq_empty_of_forall_notMem fun P ⟨⟨z, hz, hz2, _⟩, _⟩ ↦ hx z hz hz2
  rw [numRationalGeometricWeierstrassPoints_eq hF hex hg h, numRationalWeierstrassPoints, he,
    Set.ncard_empty]

variable [Algebra.IsSeparable k k'] in
/-- **At most `2g + 2` rational Weierstrass points** (LMFDB `g2c.num_rat_wpts`): away from
characteristic two, at most `2g + 2` Weierstrass points of `F' = F · k'` are defined over `k`. -/
lemma numRationalGeometricWeierstrassPoints_le (h2 : (2 : k) ≠ 0) (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) (hg : 2 ≤ genus k F) (h : constantCompositum F k' F' = ⊤) :
    numRationalGeometricWeierstrassPoints k F k' F' ≤ 2 * genus k F + 2 := by
  rcases em (∃ z : F, Transcendental k z ∧ Module.finrank k⟮z⟯ F = 2) with ⟨z, hz, hz2⟩ | hx
  · rw [numRationalGeometricWeierstrassPoints_eq hF hex hg h]
    exact numRationalWeierstrassPoints_le h2 hex
      (isHyperellipticFunctionField_of_finrank_adjoin_eq_two h2 hg hz hz2)
  · rw [numRationalGeometricWeierstrassPoints_eq_zero hF hex hg h fun z hz hz2 ↦ hx ⟨z, hz, hz2⟩]
    omega

variable [Algebra.IsSeparable k k'] in
/-- **Never exactly `2g + 1` rational Weierstrass points** (LMFDB `g2c.num_rat_wpts`): away from
characteristic two, the number of Weierstrass points of `F' = F · k'` defined over `k` is never
`2g + 1`. -/
lemma numRationalGeometricWeierstrassPoints_ne_two_mul_genus_add_one (h2 : (2 : k) ≠ 0)
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) (hg : 2 ≤ genus k F)
    (h : constantCompositum F k' F' = ⊤) :
    numRationalGeometricWeierstrassPoints k F k' F' ≠ 2 * genus k F + 1 := by
  rcases em (∃ z : F, Transcendental k z ∧ Module.finrank k⟮z⟯ F = 2) with ⟨z, hz, hz2⟩ | hx
  · rw [numRationalGeometricWeierstrassPoints_eq hF hex hg h]
    exact numRationalWeierstrassPoints_ne_two_mul_genus_add_one h2 hex
      (isHyperellipticFunctionField_of_finrank_adjoin_eq_two h2 hg hz hz2)
  · rw [numRationalGeometricWeierstrassPoints_eq_zero hF hex hg h fun z hz hz2 ↦ hx ⟨z, hz, hz2⟩]
    omega

variable [Algebra.IsSeparable k k'] in
/-- **Moving a rational Weierstrass point to infinity** (LMFDB `g2c.num_rat_wpts`): away from
characteristic two, if a Weierstrass point `P'` of `F' = F · k'` is defined over `k`, then `F` has a
model `y² = f(x)` over `k` with `f` squarefree of degree `2g + 1`, in which `P'` lies over the pole
of `x`, the point at infinity. -/
lemma exists_sq_eq_aeval_natDegree_eq_two_mul_genus_add_one_of_constantCompositum_eq_top
    (h2 : (2 : k) ≠ 0) (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    (hg : 2 ≤ genus k F) (h : constantCompositum F k' F' = ⊤) (hP : P' ∈ weierstrassPlaces k' F')
    (hP₁ : (P'.restrict k F).degree = 1) : ∃ (x : F) (f : k[X]) (y : F), Transcendental k x ∧
      Squarefree f ∧ f.natDegree = 2 * genus k F + 1 ∧ y ^ 2 = aeval x f ∧ k⟮x⟯⟮y⟯ = ⊤ ∧
      (P'.restrict k F).ord x < 0 :=
  exists_sq_eq_aeval_natDegree_eq_two_mul_genus_add_one h2 hex hg
    ((restrict_mem_weierstrassPlaces_iff hF hex hg h hP₁).2 hP) hP₁

variable [Algebra.IsSeparable k k'] in
/-- **A model of odd degree has a rational Weierstrass point at infinity** (LMFDB
`g2c.num_rat_wpts`): if `F = k(x, y)` with `y² = f(x)` and `deg f` odd, then a Weierstrass point of
`F' = F · k'` over the pole of `x`, the point at infinity, is defined over `k`. So a curve without a
rational Weierstrass point has no such model. -/
lemma exists_mem_weierstrassPlaces_degree_restrict_eq_one_ord_restrict_neg_of_odd
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) (hg : 2 ≤ genus k F)
    (h : constantCompositum F k' F' = ⊤) (hx : Transcendental k x) (hodd : Odd f.natDegree)
    (hy : y ^ 2 = aeval x f) (hgen : k⟮x⟯⟮y⟯ = ⊤) :
    ∃ P' ∈ weierstrassPlaces k' F', (P'.restrict k F).degree = 1 ∧ (P'.restrict k F).ord x < 0 := by
  rcases exists_mem_weierstrassPlaces_degree_eq_one_ord_neg_of_odd hx hodd hy hgen with
    ⟨P, hP, hP₁, hPx⟩
  rcases (Place.existsUnique_restrict_eq_of_degree_eq_one_of_constantCompositum_eq_top hF h
    hP₁).exists with ⟨P', rfl⟩
  exact ⟨P', (restrict_mem_weierstrassPlaces_iff hF hex hg h hP₁).1 hP, hP₁, hPx⟩

end LeanBridge
