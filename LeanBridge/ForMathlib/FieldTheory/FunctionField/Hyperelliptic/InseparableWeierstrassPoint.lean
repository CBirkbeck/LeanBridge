import LeanBridge.ForMathlib.FieldTheory.FunctionField.Hyperelliptic.GeometricWeierstrassPoint
import TauCeti.FieldTheory.FunctionField.ConstantExtension.Genus.Change
import TauCeti.FieldTheory.FunctionField.ConstantExtension.Place

/-!
# Rational Weierstrass points over an algebraic closure of an imperfect field

The LMFDB counts the rational Weierstrass points of a curve over a field `k` among its Weierstrass
points over an algebraic closure `k̄` (LMFDB `g2c.num_rat_wpts`): for the function field `F / k` of
the curve and `F' = F · k̄`, this is `LeanBridge.numRationalGeometricWeierstrassPoints k F k̄ F'`.
When `k̄ / k` is separable it is the number of Weierstrass places of `F / k` of degree one
(`LeanBridge.numRationalGeometricWeierstrassPoints_eq`). Over an imperfect field `k`, such as
`𝔽₃(t)`, the extension `k̄ / k` is not separable, and the genus of a function field can drop under
it (Tau Ceti's `TauCeti.GenusDrop.genus_lt_genus`). It does not for the function field of a smooth
curve, which is moreover geometrically reduced with exact constants. This file proves the
comparison under these conditions, for every algebraic extension `k' / k`; it is applied to smooth
curves in `AlgebraicGeometry/Curve/GeometricWeierstrassPoint.lean`.

Let `F / k` be geometrically reduced with exact constants, and `F' = F · k'` with
`g(F' / k') = g(F / k)`. Then `F ⊗[k] k'` is a field, so `F` and `k'` are linearly disjoint in `F'`,
and a place `P` of `F` of degree one has exactly one place `P'` above it, unramified and of degree
one; so the conorm of `nP` is `nP'`. The genus never increases under a constant field extension, so
it does not drop over any intermediate field `L` of `k' / k` either, and for finite `L` Tau Ceti
gives `L(Con D) = L(D) · L` (`TauCeti.riemannRochSpace_conorm_eq_span_of_genus_eq`). Every element
of `F'` lies in `F · L` for some finite `L`, so `L(Con D) = L(D) · k'` and `ℓ(Con D) = ℓ(D)` for
every divisor `D` of `F`, along the purely inseparable part of `k' / k` too. So `ℓ(nP') = ℓ(nP)` for
every `n`. For genus at least two, `P'` is then a Weierstrass place exactly when `P` is, as both
mean that `2` is a pole number (`LeanBridge.mem_weierstrassPlaces_iff_isPoleNumber_two`), and the
two counts agree (`LeanBridge.numRationalGeometricWeierstrassPoints_eq_of_forall_restrict_mem_iff`).

## Main results

* `LeanBridge.riemannRochSpace_conorm_eq_span_of_genus_eq_of_isGeometricallyReduced` and
  `LeanBridge.dim_conorm_of_genus_eq_of_isGeometricallyReduced`: `L(Con D) = L(D) · k'` and
  `ℓ(Con D) = ℓ(D)` along every algebraic `k' / k` under which the genus does not drop.
* `LeanBridge.restrict_mem_weierstrassPlaces_iff_of_genus_eq`: a place of `F'` over a place of
  degree one of `F` is a Weierstrass place exactly when the place below is.
* `LeanBridge.numRationalGeometricWeierstrassPoints_eq_of_genus_eq` (LMFDB `g2c.num_rat_wpts`): the
  Weierstrass points of `F' / k'` defined over `k` are as many as the Weierstrass places of `F / k`
  of degree one.

## References

* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., GTM 254, Springer, 2009,
  Theorem 3.6.3.
* J. Tate, *Genus change in inseparable extensions of function fields*, Proc. Amer. Math. Soc. 3
  (1952), 400–406.
-/

open TauCeti AlgebraicGeometry

open scoped TensorProduct

namespace LeanBridge

variable {k F k' F' : Type*} [Field k] [Field F] [Field k'] [Field F'] [Algebra k F] [Algebra k k']
  [Algebra k F'] [Algebra F F'] [Algebra k' F'] [IsScalarTower k F F'] [IsScalarTower k k' F']
  [Algebra.IsIntegral F F'] [Algebra.IsAlgebraic k k'] [Algebra.IsGeometricallyReduced k F]
  {P' : Place k' F'}

variable [∀ P : Place k F, Finite {Q' : Place k' F' // Q'.restrict k F = P}] in
/-- **Riemann–Roch spaces along an algebraic constant field extension without genus drop**: if
`F / k` is geometrically reduced with exact constants and `F' = F · k'` for an algebraic extension
`k' / k`, separable or not, with `g(F' / k') = g(F / k)`, then for every divisor `D` of `F / k` the
Riemann–Roch space `L(Con D)` is the `k'`-span of the image of `L(D)`. -/
lemma riemannRochSpace_conorm_eq_span_of_genus_eq_of_isGeometricallyReduced
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) (h : constantCompositum F k' F' = ⊤)
    (hg : genus k' F' = genus k F) (D : Divisor k F) : riemannRochSpace (Divisor.conorm k' F' D) =
      Submodule.span k' (algebraMap F F' '' riemannRochSpace D) := by
  have hF' : IsFunctionField k' F' := hF.of_constantCompositum_eq_top h
  refine le_antisymm (fun z hz ↦ ?_) (Submodule.span_le.2 ?_)
  · rcases exists_finiteDimensional_constantSubfield_of_mem_constantCompositum (k := k)
      (h ▸ IntermediateField.mem_top) with ⟨L, _, hzL⟩
    let E : IntermediateField F F' := constantCompositum F L F'
    let _ : Algebra L E := constantCompositumAlgebra F L F'
    have : IsScalarTower L E F' := isScalarTower_constantCompositum F L F'
    have : IsScalarTower k L E := isScalarTower_base_constantCompositum k F L F'
    have hE : constantCompositum F L E = ⊤ := (constantCompositum_eq_top_iff F L F' E).2 rfl
    have : FiniteDimensional F E := finiteDimensional_of_constantCompositum_eq_top (k := k) hE
    have : IsDomain (F ⊗[k] L) := isDomain_tensorProduct_of_isGeometricallyReduced hex L
    have hFE : IsFunctionField L E := hF.of_constantCompositum_eq_top hE
    have hgE : genus L E = genus k F :=
      (genus_le_genus_of_constantCompositum_eq_top hF hE).antisymm <| hg.ge.trans <|
        genus_le_genus_of_constantCompositum_eq_top hFE <|
          constantCompositum_eq_top_of_eq_top F k' F' E h
    have hzE : (⟨z, hzL⟩ : E) ∈ riemannRochSpace (Divisor.conorm L E D) := by
      refine (mem_riemannRochSpace_algebraMap_iff_of_coeff_eq hF' (fun Q' ↦ ?_) _).mp hz
      rw [Divisor.coeff_conorm, Divisor.coeff_conorm, Place.restrict_restrict,
        Place.ramificationIdx_restrict_mul (k₁ := L) (F₁ := E) Q', Nat.cast_mul, mul_assoc]
    rw [riemannRochSpace_conorm_eq_span_of_genus_eq hE
      (finrank_eq_finrank_of_constantCompositum_eq_top hE) hF hex
      (isIntegrallyClosedIn_of_constantCompositum_eq_top_of_isGeometricallyReduced hex hE) hgE]
      at hzE
    have himg :
        ⇑(IsScalarTower.toAlgHom L E F').toLinearMap ∘ ⇑(algebraMap F E) = ⇑(algebraMap F F') :=
      funext fun x ↦ (IsScalarTower.algebraMap_apply F E F' x).symm
    have hzL' : z ∈ Submodule.span L (algebraMap F F' '' riemannRochSpace D) := by
      rw [← himg, Set.image_comp, ← Submodule.map_span]
      exact Submodule.mem_map_of_mem hzE
    exact Submodule.span_le_restrictScalars L k' _ hzL'
  · rintro _ ⟨f, hf, rfl⟩
    exact (mem_riemannRochSpace_conorm_iff hF' D f).2 hf

variable [∀ P : Place k F, Finite {Q' : Place k' F' // Q'.restrict k F = P}] in
/-- **`ℓ(Con D) = ℓ(D)` along an algebraic constant field extension without genus drop**: if
`F / k` is geometrically reduced with exact constants and `F' = F · k'` for an algebraic extension
`k' / k`, separable or not, with `g(F' / k') = g(F / k)`, then the conorm of every divisor `D` of
`F / k` has the dimension of `D`. -/
lemma dim_conorm_of_genus_eq_of_isGeometricallyReduced (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) (h : constantCompositum F k' F' = ⊤)
    (hg : genus k' F' = genus k F) (D : Divisor k F) : (Divisor.conorm k' F' D).dim = D.dim := by
  rw [Divisor.dim_def,
    riemannRochSpace_conorm_eq_span_of_genus_eq_of_isGeometricallyReduced hF hex h hg D]
  exact finrank_span_image_riemannRochSpace_of_linearDisjoint hF
    (productMap_injective_iff_linearDisjoint.mp
      (productMap_bijective_of_isGeometricallyReduced hex h).1) D

/-- **A place over a rational place is a Weierstrass place exactly when the place below is**, along
every algebraic constant field extension without genus drop: let `F / k` be geometrically reduced
with exact constants and genus at least two, and `F' = F · k'` for an algebraic extension `k' / k`,
separable or not, with `g(F' / k') = g(F / k)`. If a place `P'` of `F' / k'` lies over a place `P`
of `F / k` of degree one, then `P'` is a Weierstrass place of `F' / k'` exactly when `P` is one of
`F / k`: both mean that `2` is a pole number, and `ℓ(nP') = ℓ(nP)` since the conorm of `nP` is
`nP'`. -/
lemma restrict_mem_weierstrassPlaces_iff_of_genus_eq (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) (hg : 2 ≤ genus k F) (h : constantCompositum F k' F' = ⊤)
    (hg' : genus k' F' = genus k F) (hP' : (P'.restrict k F).degree = 1) :
    P'.restrict k F ∈ weierstrassPlaces k F ↔ P' ∈ weierstrassPlaces k' F' := by
  have hF' : IsFunctionField k' F' := hF.of_constantCompositum_eq_top h
  have H : (IsScalarTower.toAlgHom k k' F').fieldRange.LinearDisjoint F :=
    productMap_injective_iff_linearDisjoint.mp
      (productMap_bijective_of_isGeometricallyReduced hex h).1
  have hex' : IsIntegrallyClosedIn k' F' :=
    isIntegrallyClosedIn_of_constantCompositum_eq_top_of_isGeometricallyReduced hex h
  have huniq : ∃! Q' : Place k' F', Q'.restrict k F = P'.restrict k F :=
    Place.existsUnique_restrict_eq_of_degree_eq_one_of_constantCompositum_eq_top hF h hP'
  have hdeg : P'.degree = 1 :=
    Place.degree_eq_one_of_degree_eq_one_of_integers_comap_eq H h hP'
      (P'.integers_comap_restrict k F)
  have (P : Place k F) : Finite {Q' : Place k' F' // Q'.restrict k F = P} :=
    (P.finite_setOf_restrict_eq_of_constantCompositum_eq_top hF h).to_subtype
  have hcon (n : ℤ) : Divisor.conorm k' F' (n • WeilDivisor.ofPoint (P'.restrict k F)) =
      n • WeilDivisor.ofPoint P' := by
    refine WeilDivisor.ext fun Q' ↦ ?_
    rw [Divisor.coeff_conorm, WeilDivisor.coeff_zsmul, WeilDivisor.coeff_zsmul]
    rcases eq_or_ne Q' P' with rfl | hQ'
    · rw [Place.ramificationIdx_eq_one_of_degree_eq_one_of_integers_comap_eq H h hP'
        (Q'.integers_comap_restrict k F), Nat.cast_one, one_mul, WeilDivisor.coeff_ofPoint_self,
        WeilDivisor.coeff_ofPoint_self]
    · rw [WeilDivisor.coeff_ofPoint_of_ne hQ',
        WeilDivisor.coeff_ofPoint_of_ne fun hQ ↦ hQ' (huniq.unique hQ rfl), mul_zero, mul_zero]
  rw [mem_weierstrassPlaces_iff_isPoleNumber_two hF hex hg hP',
    mem_weierstrassPlaces_iff_isPoleNumber_two hF' hex' (hg.trans hg'.ge) hdeg,
    (P'.restrict k F).isPoleNumber_iff_dim_lt hF two_pos, P'.isPoleNumber_iff_dim_lt hF' two_pos,
    ← hcon, ← hcon, dim_conorm_of_genus_eq_of_isGeometricallyReduced hF hex h hg',
    dim_conorm_of_genus_eq_of_isGeometricallyReduced hF hex h hg']

/-- **The rational Weierstrass points are the rational places that ramify in a double cover defined
over `k`**, along every algebraic constant field extension without genus drop (LMFDB
`g2c.num_rat_wpts`): let `F / k` be geometrically reduced with exact constants and genus at least
two, and `F' = F · k'` for an algebraic extension `k' / k`, separable or not, with
`g(F' / k') = g(F / k)`, for instance an algebraic closure of any field `k` when `F` is the function
field of a smooth curve. The Weierstrass points of `F' / k'` defined over `k` are as many as the
places of `F / k` of degree one ramified in a double cover of the projective line defined over `k`,
by restriction. -/
lemma numRationalGeometricWeierstrassPoints_eq_of_genus_eq (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) (hg : 2 ≤ genus k F) (h : constantCompositum F k' F' = ⊤)
    (hg' : genus k' F' = genus k F) :
    numRationalGeometricWeierstrassPoints k F k' F' = numRationalWeierstrassPoints k F :=
  numRationalGeometricWeierstrassPoints_eq_of_forall_restrict_mem_iff hF h fun _ ↦
    restrict_mem_weierstrassPlaces_iff_of_genus_eq hF hex hg h hg'

end LeanBridge
