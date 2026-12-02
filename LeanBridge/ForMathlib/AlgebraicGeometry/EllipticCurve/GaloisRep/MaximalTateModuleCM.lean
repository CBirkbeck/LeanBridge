import Mathlib.Basic.Complex.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import LeanBridge.ForMathlib.AlgebraicGeometry.EllipticCurve.GaloisRep.Maximal
import LeanBridge.ForMathlib.AlgebraicGeometry.EllipticCurve.Isogeny.InvariantDifferentialScalar
import TauCeti.AlgebraicGeometry.EllipticCurve.CurveX3SubX

/-!
# The image of the `ℓ`-adic representation commutes with the geometric endomorphisms

Let `W` be an elliptic curve over a field `F` of characteristic zero, such as a number field, with
separable closure `F^s`, and let `O = End(W_{F^s})` be its geometric endomorphism ring. The LMFDB
(`ec.maximal_elladic_galois_rep`) views `Aut_O(T_ℓ E)`, the automorphisms of the Tate module that
commute with `O`, as a subgroup of `Aut(T_ℓ E) ≃ GL₂(ℤ_ℓ)` that contains the image of the `ℓ`-adic
Galois representation `ρ_{E,ℓ}` whenever `F` contains `O`. This file proves that containment.

Every geometric endomorphism `f` scales the invariant differential by a constant `c(f) ∈ F^s`
(`WeierstrassCurve.Affine.invariantDifferentialScalar`), and in characteristic zero `f ↦ c(f)` is an
injective ring homomorphism `O → F^s`. That `F` contains `O` means that `O` embeds in `F`, by a ring
homomorphism `O → F`. Two ring homomorphisms out of `O` agree up to the conjugation `x ↦ t - x` of
the characteristic polynomial `X² - t X + deg f`, so then every `c(f)` lies in `F`. For
`σ ∈ Gal(F^s/F)` the conjugate of `f`, its base change along `σ`, scales the invariant differential
by `σ(c(f)) = c(f)`, so it is `f` again: `f(σ P) = σ(f P)` for every point `P` (Silverman,
*Advanced Topics*, II.2.2). On the torsion points this makes `ρ_{E,ℓ}(σ)` commute with the action of
`f` on `T_ℓ E`.

The hypothesis is met with complex multiplication: the curve `y² = x³ - x` over a field of
characteristic zero containing a square root `i` of `-1`, such as `ℚ(i)`, has geometric complex
multiplication, and every `c(f)` lies in the base field. Indeed `c(f)` and `c(f) + i = c(f + [i])`
are both roots of integer quadratic polynomials, which forces `c(f) ∈ ℚ(i)`.

## Main definitions

* `WeierstrassCurve.tateModuleGeometricEndAction` (LMFDB `ec.maximal_elladic_galois_rep`): the
  action `O →+* End(T_ℓ E)` of the geometric endomorphisms on the Tate module, which makes `T_ℓ E`
  an `O`-module.
* `WeierstrassCurve.geometricEndRingHomOfForall`: the ring homomorphism `O → F`, `f ↦ c(f)`, when
  every `c(f)` lies in `F`.

## Main results

* `WeierstrassCurve.range_tateModuleGaloisRepresentation_le_tateModuleGeometricEndCentralizer`
  (LMFDB `ec.maximal_elladic_galois_rep`): if `F` contains `O`, the image of `ρ_{E,ℓ}` lies in
  `Aut_O(T_ℓ E)`.
* `WeierstrassCurve.range_tateModuleGaloisRepresentation_le_of_forall_mem_range`: the same when
  every `c(f)` lies in `F`.
* `WeierstrassCurve.pointMap_map_of_map_invariantDifferentialScalar_eq`: if `σ(c(φ)) = c(ψ)`, then
  `ψ (σ P) = σ (φ P)` for every point `P`.
* `WeierstrassCurve.pointMap_map_of_invariantDifferentialScalar_mem_range`: a geometric
  endomorphism whose constant lies in `F` commutes with the Galois action on points.
* `WeierstrassCurve.invariantDifferentialScalar_mem_range_of_ringHom`: if `O` embeds in `F`, every
  `c(f)` lies in `F`.
* `WeierstrassCurve.hasGeometricCM_curveX3SubX`: the curve `y² = x³ - x` has geometric complex
  multiplication in characteristic zero.
* `WeierstrassCurve.invariantDifferentialScalar_mem_range_curveX3SubX` and
  `WeierstrassCurve.range_tateModuleGaloisRepresentation_curveX3SubX_le`: for `y² = x³ - x` over a
  field of characteristic zero containing `i`, every `c(f)` lies in `F`, so the image of `ρ_{E,ℓ}`
  lies in `Aut_O(T_ℓ E)`.
* `WeierstrassCurve.range_tateModuleGaloisRepresentation_curveX3SubX_adjoin_I_le`: the same over
  the number field `ℚ(i) = ℚ⟮i⟯ ⊆ ℂ`.

## References

* J. H. Silverman, *Advanced Topics in the Arithmetic of Elliptic Curves*, GTM 151, II.1.1 and
  II.2.2.
-/

open TauCeti Isogeny CurveX3SubX WeierstrassCurve Affine

namespace WeierstrassCurve

variable {F L : Type*} [Field F] [Field L] (W : WeierstrassCurve F) [W.IsElliptic]
  (f : W.GeometricEnd) (ℓ : ℕ) [Fact ℓ.Prime] {i : F} {a b : ℤ}

variable [CharZero L] in
lemma heq_of_invariantDifferentialScalar_eq {V V' : WeierstrassCurve L} [V.IsElliptic]
    [V'.IsElliptic] (e : V = V') {g : Hom V.toAffine V.toAffine} {g' : Hom V'.toAffine V'.toAffine}
    (h : invariantDifferentialScalar g = invariantDifferentialScalar g') : g ≍ g' := by
  subst e
  exact heq_of_eq <| invariantDifferentialScalarHom_injective V.toAffine h

variable [Algebra F L] [DecidableEq L] [CharZero L] in
/-- **Galois conjugation of endomorphisms on points** (Silverman, *Advanced Topics*, II.2.2): if
`σ : L → L` over `F` sends the constant `c(φ)` of an endomorphism `φ` of `W` over `L` to the
constant `c(ψ)` of `ψ`, then `ψ (σ P) = σ (φ P)` for every point `P` over `L`. The base change of
`φ` along `σ` scales the invariant differential by `σ(c(φ)) = c(ψ)`, so it is `ψ`. -/
lemma pointMap_map_of_map_invariantDifferentialScalar_eq {φ ψ : Hom (W⁄L).toAffine (W⁄L).toAffine}
    (σ : L →ₐ[F] L) (h : σ (invariantDifferentialScalar φ) = invariantDifferentialScalar ψ)
    (P : (W⁄L).toAffine.Point) : ψ.pointMap (Point.map σ P) = Point.map σ (φ.pointMap P) := by
  have hc : invariantDifferentialScalar (φ.map (σ : L →+* L)) = invariantDifferentialScalar ψ := by
    rw [invariantDifferentialScalar_map, AlgHom.coe_toRingHom, h]
  rw [Point.map_eq_cast_mapAlong σ P, Point.map_eq_cast_mapAlong σ (φ.pointMap P),
    Hom.pointMap_cast (W.map_baseChange σ) (W.map_baseChange σ)
      (heq_of_invariantDifferentialScalar_eq (W.map_baseChange σ) hc), Hom.pointMap_map]

variable [Algebra F L] [DecidableEq L] [CharZero L] in
/-- **A geometric endomorphism whose constant lies in the base field commutes with the Galois
action on points** (Silverman, *Advanced Topics*, II.2.2): if `g` is an endomorphism of `W` over an
extension `L` of `F` with `g^*ω = c ω` for some `c ∈ F`, then `g(σ P) = σ(g P)` for every
`σ : L →ₐ[F] L` and every point `P` over `L`. The base change of `g` along `σ` scales `ω` by
`σ(c) = c`, so it is `g` again. -/
lemma pointMap_map_of_invariantDifferentialScalar_mem_range {g : Hom (W⁄L).toAffine (W⁄L).toAffine}
    (hg : invariantDifferentialScalar g ∈ (algebraMap F L).range) (σ : L →ₐ[F] L)
    (P : (W⁄L).toAffine.Point) : g.pointMap (Point.map σ P) = Point.map σ (g.pointMap P) := by
  rcases hg with ⟨a, ha⟩
  exact W.pointMap_map_of_map_invariantDifferentialScalar_eq σ (by rw [← ha, σ.commutes]) P

/-- The ring homomorphism `O → F`, `f ↦ c(f)`, from the geometric endomorphism ring `O` of `W` to
the base field, when every geometric endomorphism `f` scales the invariant differential by a
constant `c(f)` of `F`: that is when `F` contains `O`. -/
noncomputable def geometricEndRingHomOfForall (h : ∀ g : W.GeometricEnd,
    invariantDifferentialScalar g ∈ (algebraMap F (SeparableClosure F)).range) :
    W.GeometricEnd →+* F :=
  (RingEquiv.ofLeftInverse <| Function.leftInverse_invFun <|
    (algebraMap F (SeparableClosure F)).injective).symm.toRingHom.comp <|
      (invariantDifferentialScalarHom _).codRestrict _ h

/-- **If `O` embeds in `F`, every geometric endomorphism scales the invariant differential by a
constant of `F`**: for a ring homomorphism `ι : O → F` from the geometric endomorphism ring, `c(f)`
is `ι(f)` or its conjugate `t - ι(f)`, both in `F`. -/
lemma invariantDifferentialScalar_mem_range_of_ringHom (ι : W.GeometricEnd →+* F) :
    invariantDifferentialScalar f ∈ (algebraMap F (SeparableClosure F)).range := by
  rw [← invariantDifferentialScalarHom_apply]
  rcases eq_or_eq_polar_sub_of_ringHom f (invariantDifferentialScalarHom _)
    ((algebraMap F (SeparableClosure F)).comp ι) with h | h
  · rw [h]
    exact ⟨ι f, rfl⟩
  · rw [h]
    exact sub_mem (intCast_mem _ _) ⟨ι f, rfl⟩

section TateModule

variable [DecidableEq (SeparableClosure F)]

/-- The **action of the geometric endomorphism ring `O` on the Tate module** `T_ℓ E`, as a ring
homomorphism `O →+* End_{ℤ_ℓ}(T_ℓ E)`, `f ↦ T_ℓ(f)`: this makes `T_ℓ E` an `O`-module (LMFDB
`ec.maximal_elladic_galois_rep`), and `Aut_O(T_ℓ E)`
(`WeierstrassCurve.tateModuleGeometricEndCentralizer`) consists of the automorphisms commuting
with it. -/
noncomputable def tateModuleGeometricEndAction :
    W.GeometricEnd →+* Module.End ℤ_[ℓ] (TateModule ℓ (W⁄(SeparableClosure F)).toAffine.Point) where
  toFun f := TateModule.mapLinearMap f.pointMapHom
  map_one' := LinearMap.ext fun _ ↦ TateModule.ext fun _ ↦ Subtype.ext <| by simp
  map_mul' f g := LinearMap.ext fun _ ↦ TateModule.ext fun _ ↦ Subtype.ext <|
    Hom.comp_pointMap f g _
  map_zero' := LinearMap.ext fun _ ↦ TateModule.ext fun _ ↦ Subtype.ext <| by simp
  map_add' f g := LinearMap.ext fun _ ↦ TateModule.ext fun _ ↦ Subtype.ext <| Hom.add_pointMap f g _

lemma tateModuleGeometricEndCentralizer_eq : W.tateModuleGeometricEndCentralizer ℓ =
    (Submonoid.centralizer (Set.range (W.tateModuleGeometricEndAction ℓ))).units :=
  rfl

variable [CharZero F]

variable {f} in
lemma mapLinearMap_pointMapHom_mul_tateModuleGaloisRepresentation
    (hf : invariantDifferentialScalar f ∈ (algebraMap F (SeparableClosure F)).range)
    (σ : SeparableClosure F ≃ₐ[F] SeparableClosure F) :
    TateModule.mapLinearMap f.pointMapHom * W.tateModuleGaloisRepresentation ℓ σ =
      W.tateModuleGaloisRepresentation ℓ σ * TateModule.mapLinearMap f.pointMapHom :=
  LinearMap.ext fun _ ↦ TateModule.ext fun _ ↦ Subtype.ext <|
    W.pointMap_map_of_invariantDifferentialScalar_mem_range hf σ.toAlgHom _

/-- **The image of `ρ_{E,ℓ}` lies in `Aut_O(T_ℓ E)` when every geometric endomorphism scales the
invariant differential by a constant of `F`**: every geometric endomorphism then commutes with the
Galois action on the Tate module. -/
lemma range_tateModuleGaloisRepresentation_le_of_forall_mem_range (h : ∀ g : W.GeometricEnd,
    invariantDifferentialScalar g ∈ (algebraMap F (SeparableClosure F)).range) :
    (W.tateModuleGaloisRepresentation ℓ).asGroupHom.range ≤
      W.tateModuleGeometricEndCentralizer ℓ := by
  rintro - ⟨σ, rfl⟩
  refine Submonoid.mem_units_of_val_mem_inv_val_mem _ (Submonoid.mem_centralizer_iff.mpr ?_)
    (Submonoid.mem_centralizer_iff.mpr ?_)
  · rintro - ⟨g, rfl⟩
    rw [Representation.asGroupHom_apply]
    exact W.mapLinearMap_pointMapHom_mul_tateModuleGaloisRepresentation ℓ (h g) σ
  · rintro - ⟨g, rfl⟩
    rw [← map_inv, Representation.asGroupHom_apply]
    exact W.mapLinearMap_pointMapHom_mul_tateModuleGaloisRepresentation ℓ (h g) σ⁻¹

/-- **The image of the `ℓ`-adic representation lies in `Aut_O(T_ℓ E)` whenever `F` contains `O`**
(LMFDB `ec.maximal_elladic_galois_rep`): for an elliptic curve `W` over a field `F` of
characteristic zero, such as a number field, if its geometric endomorphism ring `O` embeds in `F`,
then every `ρ_{E,ℓ}(σ)` commutes with the action of `O` on the Tate module `T_ℓ E`. -/
lemma range_tateModuleGaloisRepresentation_le_tateModuleGeometricEndCentralizer
    (ι : W.GeometricEnd →+* F) :
    (W.tateModuleGaloisRepresentation ℓ).asGroupHom.range ≤ W.tateModuleGeometricEndCentralizer ℓ :=
  W.range_tateModuleGaloisRepresentation_le_of_forall_mem_range ℓ fun g ↦
    W.invariantDifferentialScalar_mem_range_of_ringHom g ι

end TateModule

instance {R : Type*} [CommRing R] : (curve R).IsShortNF :=
  ⟨rfl, rfl, rfl⟩

variable [CharZero F]

variable (a b) in
private lemma intCast_sub_intCast_add_two_mul_ne_zero (hi : i ^ 2 = -1) :
    (a : F) - b + 2 * i ≠ 0 := by
  intro h
  have h4 : (((a - b) ^ 2 + 4 : ℤ) : F) = 0 := by
    push_cast
    linear_combination ((a : F) - b - 2 * i) * h + 4 * hi
  exact absurd (Int.cast_eq_zero.mp h4) (by positivity)

variable [Algebra F L] in
private lemma mem_range_of_mul_self_eq {R : Type*} [Ring R] (φ : R →+* L) (hi : i ^ 2 = -1)
    {g J : R} (hJ : φ J = algebraMap F L i) {m n : ℕ} (h₁ : φ g * φ g = a * φ g - m)
    (h₂ : φ (g + J) * φ (g + J) = b * φ (g + J) - n) : φ g ∈ (algebraMap F L).range := by
  rw [map_add, hJ] at h₂
  have hj : algebraMap F L i ^ 2 = -1 := by
    rw [← map_pow, hi, map_neg, map_one]
  refine ⟨((m : F) + 1 - n + b * i) / (a - b + 2 * i), ?_⟩
  rw [map_div₀, div_eq_iff ((map_ne_zero _).mpr (intCast_sub_intCast_add_two_mul_ne_zero a b hi))]
  simp only [map_add, map_sub, map_mul, map_intCast, map_natCast, map_one, map_ofNat]
  linear_combination h₁ - h₂ + hj

/-- **The curve `y² = x³ - x` has geometric complex multiplication** over every field of
characteristic zero: over a separable closure it has the automorphism `(x, y) ↦ (-x, iy)` (Tau
Ceti's `WeierstrassCurve.hasGeometricCM_of_a₆_eq_zero`). -/
lemma hasGeometricCM_curveX3SubX : (curve F).HasGeometricCM :=
  hasGeometricCM_of_a₆_eq_zero (curve F).toAffine (curve_a₆ F)

/-- **For `y² = x³ - x` over a field containing `i`, the field contains `O`**: over a field `F` of
characteristic zero with `i² = -1` in `F`, such as `ℚ(i)`, every geometric endomorphism `g` scales
the invariant differential by a constant of `F`. Both `c(g)` and `c(g) + i = c(g + [i])`, where
`[i] : (x, y) ↦ (-x, iy)`, are roots of integer quadratic polynomials, which forces `c(g) ∈ F`. -/
lemma invariantDifferentialScalar_mem_range_curveX3SubX (hi : i ^ 2 = -1)
    (g : (curve F).GeometricEnd) :
    invariantDifferentialScalar g ∈ (algebraMap F (SeparableClosure F)).range := by
  have hc : invariantDifferentialScalar
      ((curve F).toAffine.gaussianIntCMAction (curve_a₆ F) i hi Zsqrtd.sqrtd) = i := by
    rw [invariantDifferentialScalar_eq_iff,
      pullbackDifferential_gaussianIntCMAction_invariantDifferential]
    simp
  let J : (curve F).GeometricEnd :=
    ((curve F).toAffine.gaussianIntCMAction (curve_a₆ F) i hi Zsqrtd.sqrtd).map
      (algebraMap F (SeparableClosure F))
  have hJ : invariantDifferentialScalar J = algebraMap F (SeparableClosure F) i :=
    (invariantDifferentialScalar_map _ _).trans (congrArg _ hc)
  exact mem_range_of_mul_self_eq (invariantDifferentialScalarHom _) hi hJ
    (map_mul_self_eq_polar_mul_sub_degree g _) (map_mul_self_eq_polar_mul_sub_degree (g + J) _)

variable [DecidableEq (SeparableClosure F)] in
/-- **For `y² = x³ - x` over a field containing `i`, the image of `ρ_{E,ℓ}` lies in
`Aut_O(T_ℓ E)`**: over a field `F` of characteristic zero with `i² = -1` in `F`, such as `ℚ(i)`, the
geometric endomorphism ring `O` embeds in `F` (`WeierstrassCurve.geometricEndRingHomOfForall`), so
this curve with geometric complex multiplication meets the hypothesis of
`WeierstrassCurve.range_tateModuleGaloisRepresentation_le_tateModuleGeometricEndCentralizer`. -/
lemma range_tateModuleGaloisRepresentation_curveX3SubX_le (hi : i ^ 2 = -1) :
    ((curve F).tateModuleGaloisRepresentation ℓ).asGroupHom.range ≤
      (curve F).tateModuleGeometricEndCentralizer ℓ :=
  (curve F).range_tateModuleGaloisRepresentation_le_tateModuleGeometricEndCentralizer ℓ <|
    (curve F).geometricEndRingHomOfForall (invariantDifferentialScalar_mem_range_curveX3SubX hi)

open IntermediateField in
/-- **Example over the number field `ℚ(i)`**: for the curve `y² = x³ - x` over `ℚ(i) = ℚ⟮i⟯ ⊆ ℂ`,
which has geometric complex multiplication (`WeierstrassCurve.hasGeometricCM_curveX3SubX`), the
field contains `O` and the image of `ρ_{E,ℓ}` lies in `Aut_O(T_ℓ E)`. -/
lemma range_tateModuleGaloisRepresentation_curveX3SubX_adjoin_I_le
    [DecidableEq (SeparableClosure ℚ⟮Complex.I⟯)] :
    ((curve ℚ⟮Complex.I⟯).tateModuleGaloisRepresentation ℓ).asGroupHom.range ≤
      (curve ℚ⟮Complex.I⟯).tateModuleGeometricEndCentralizer ℓ :=
  range_tateModuleGaloisRepresentation_curveX3SubX_le ℓ (i := AdjoinSimple.gen ℚ Complex.I) <|
    Subtype.ext <| by simp

end WeierstrassCurve
