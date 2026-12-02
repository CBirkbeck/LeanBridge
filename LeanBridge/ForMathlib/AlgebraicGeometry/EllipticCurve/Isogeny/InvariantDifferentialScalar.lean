import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.Tactic.ComputeDegree
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.BaseChange.Separability
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Dual.Degree
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.FormalSeries.Differential
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.InvariantDifferential

/-!
# The constant by which a morphism of elliptic curves scales the invariant differential

Let `W₁` and `W₂` be elliptic curves over a field `F`, with invariant differentials `ω₁` and `ω₂`.
Every morphism `f : W₁ → W₂` pulls `ω₂` back to a constant multiple `f^*ω₂ = c(f) ω₁` of `ω₁`, for
a unique `c(f) ∈ F` (Tau Ceti's
`TauCeti.Isogeny.Hom.existsUnique_pullbackDifferential_invariantDifferential_eq_smul`, Silverman
III.5). On the endomorphisms of an elliptic curve `W` the map `f ↦ c(f)` is a ring homomorphism
`End(W) → F`: it is additive because the pullback of `ω` is (Silverman III.5.2), and multiplicative
because pulling back is functorial. In characteristic zero it is injective, since every isogeny is
then separable and pulls `ω` back to a nonzero differential. Every ring homomorphism out of
`End(W)` sends `f` to a root of the characteristic polynomial `X² - t X + deg f` of `f`, so `c(f)`
is integral over `ℤ`, and two ring homomorphisms out of `End(W)` agree at `f` up to `x ↦ t - x`.
Finally `c` commutes with base change: the base change of `f` along `σ : F →+* K` scales the
invariant differential by `σ(c(f))`. The constant `c(f)` is also the linear coefficient
`PowerSeries.coeff 1 f.formalSeries` of the formal series of `f` at the origin (Tau Ceti's
`TauCeti.Isogeny.Hom.pullbackDifferential_invariantDifferential_eq_smul`, Silverman IV.4), which
this file records but does not otherwise use.

## Main definitions

* `WeierstrassCurve.Affine.invariantDifferentialScalar`: the constant `c(f)` with `f^*ω₂ = c(f) ω₁`.
* `WeierstrassCurve.Affine.invariantDifferentialScalarHom`: `f ↦ c(f)`, as a ring homomorphism
  `End(W) →+* F`.

## Main results

* `WeierstrassCurve.Affine.invariantDifferentialScalar_map`: base change along `σ` turns `c(f)`
  into `σ(c(f))`.
* `WeierstrassCurve.Affine.invariantDifferentialScalarHom_injective`: in characteristic zero
  `f ↦ c(f)` is injective.
* `WeierstrassCurve.Affine.eq_or_eq_polar_sub_of_ringHom`: two ring homomorphisms out of `End(W)`
  into a domain send `f` to the same root of `X² - t X + deg f` or to the two roots.
* `WeierstrassCurve.Affine.invariantDifferentialScalar_mem_integralClosure`: `c(f)` is integral
  over `ℤ`.

## References

* [J. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], III.5, III.6 and IV.4.
* J. H. Silverman, *Advanced Topics in the Arithmetic of Elliptic Curves*, GTM 151, II.1.1.
-/

open Polynomial TauCeti Isogeny

namespace WeierstrassCurve.Affine

variable {F K : Type*} [Field F] [Field K]

section Hom

variable {W₁ W₂ : Affine F} [W₁.IsElliptic] [W₂.IsElliptic] (f : Hom W₁ W₂)

/-- The **constant by which a morphism `f : W₁ → W₂` of elliptic curves scales the invariant
differential**: the unique `c(f) ∈ F` with `f^*ω₂ = c(f) ω₁`, where `ω₁` and `ω₂` are the invariant
differentials (Tau Ceti's
`TauCeti.Isogeny.Hom.existsUnique_pullbackDifferential_invariantDifferential_eq_smul`). It is `0`
for the zero morphism. -/
noncomputable def invariantDifferentialScalar : F :=
  (Hom.existsUnique_pullbackDifferential_invariantDifferential_eq_smul f).exists.choose

lemma pullbackDifferential_eq_invariantDifferentialScalar_smul :
    f.pullbackDifferential (invariantDifferential W₂) =
      invariantDifferentialScalar f • invariantDifferential W₁ :=
  (Hom.existsUnique_pullbackDifferential_invariantDifferential_eq_smul f).exists.choose_spec

variable {f} in
lemma invariantDifferentialScalar_eq_iff {c : F} : invariantDifferentialScalar f = c ↔
    f.pullbackDifferential (invariantDifferential W₂) = c • invariantDifferential W₁ := by
  rw [pullbackDifferential_eq_invariantDifferentialScalar_smul]
  exact (smul_left_injective F (invariantDifferential_ne_zero W₁)).eq_iff.symm

lemma invariantDifferentialScalar_eq_coeff_formalSeries :
    invariantDifferentialScalar f = PowerSeries.coeff 1 f.formalSeries :=
  invariantDifferentialScalar_eq_iff.mpr f.pullbackDifferential_invariantDifferential_eq_smul

@[simp]
lemma invariantDifferentialScalar_zero : invariantDifferentialScalar (0 : Hom W₁ W₂) = 0 :=
  invariantDifferentialScalar_eq_iff.mpr <| by
    rw [Hom.pullbackDifferential_zero, LinearMap.zero_apply, zero_smul]

lemma invariantDifferentialScalar_add (g : Hom W₁ W₂) : invariantDifferentialScalar (f + g) =
    invariantDifferentialScalar f + invariantDifferentialScalar g :=
  invariantDifferentialScalar_eq_iff.mpr <| by
    rw [Hom.pullbackDifferential_add_invariantDifferential,
      pullbackDifferential_eq_invariantDifferentialScalar_smul,
      pullbackDifferential_eq_invariantDifferentialScalar_smul, add_smul]

variable {f} [CharZero F] in
lemma invariantDifferentialScalar_ne_zero (hf : f ≠ 0) : invariantDifferentialScalar f ≠ 0 := by
  rcases (Hom.eq_zero_or_exists_ofIsogeny f).resolve_left hf with ⟨φ, rfl⟩
  refine Isogeny.ne_zero_of_pullbackDifferential_eq_smul φ ?_
  rw [← Hom.pullbackDifferential_ofIsogeny]
  exact pullbackDifferential_eq_invariantDifferentialScalar_smul _

/-- **Base change scales the invariant differential by the image of the constant**: the base change
of `f : W₁ → W₂` along a homomorphism of fields `σ : F →+* K` pulls the invariant differential of
`W₂.map σ` back to `σ(c(f))` times that of `W₁.map σ` (Tau Ceti's
`TauCeti.Isogeny.map_pullbackDifferential_invariantDifferential_eq_smul`). -/
lemma invariantDifferentialScalar_map (σ : F →+* K) :
    invariantDifferentialScalar (f.map σ) = σ (invariantDifferentialScalar f) := by
  rcases Hom.eq_zero_or_exists_ofIsogeny f with rfl | ⟨φ, rfl⟩
  · rw [Hom.zero_map, invariantDifferentialScalar_zero, invariantDifferentialScalar_zero, map_zero]
  refine invariantDifferentialScalar_eq_iff.mpr ?_
  rw [Hom.ofIsogeny_map, Hom.pullbackDifferential_ofIsogeny]
  refine φ.map_pullbackDifferential_invariantDifferential_eq_smul σ ?_
  rw [← Hom.pullbackDifferential_ofIsogeny]
  exact pullbackDifferential_eq_invariantDifferentialScalar_smul _

end Hom

variable {W : Affine F} [W.IsElliptic] (f : Hom W W) {R : Type*} [CommRing R] (φ : Hom W W →+* R)

variable (W) in
/-- The **constant of the invariant differential, as a ring homomorphism** `End(W) →+* F`: an
endomorphism `f` of an elliptic curve `W` goes to the constant `c(f)` with `f^*ω = c(f) ω`
(`WeierstrassCurve.Affine.invariantDifferentialScalar`). Its inverse on its image is the normalised
embedding of Silverman, *Advanced Topics*, II.1.1. In characteristic zero it is injective
(`WeierstrassCurve.Affine.invariantDifferentialScalarHom_injective`). -/
noncomputable def invariantDifferentialScalarHom : Hom W W →+* F where
  toFun := invariantDifferentialScalar
  map_one' := invariantDifferentialScalar_eq_iff.mpr <| by
    rw [Hom.one_def, Hom.pullbackDifferential_id, LinearMap.id_apply, one_smul]
  map_mul' g₁ g₂ := invariantDifferentialScalar_eq_iff.mpr <| by
    rw [Hom.mul_def, Hom.pullbackDifferential_comp, LinearMap.comp_apply,
      pullbackDifferential_eq_invariantDifferentialScalar_smul, map_smul,
      pullbackDifferential_eq_invariantDifferentialScalar_smul, smul_smul]
  map_zero' := invariantDifferentialScalar_zero
  map_add' := invariantDifferentialScalar_add

@[simp]
lemma invariantDifferentialScalarHom_apply :
    invariantDifferentialScalarHom W f = invariantDifferentialScalar f :=
  rfl

variable (W) [CharZero F] in
/-- **In characteristic zero an endomorphism is determined by its action on the invariant
differential**: `f ↦ c(f)` is an injective ring homomorphism `End(W) →+* F`, since every nonzero
endomorphism is a separable isogeny and so pulls `ω` back to a nonzero differential. -/
lemma invariantDifferentialScalarHom_injective :
    Function.Injective (invariantDifferentialScalarHom W) :=
  (injective_iff_map_eq_zero _).mpr fun _ hf ↦
    not_ne_iff.mp (invariantDifferentialScalar_ne_zero · hf)

lemma map_mul_self_eq_polar_mul_sub_degree :
    φ f * φ f = QuadraticMap.polar (fun h : Hom W W ↦ (h.degree : ℤ)) f 1 * φ f - f.degree := by
  rw [← map_mul, Hom.mul_self_eq_polar_smul_sub_degree, map_sub, map_zsmul, map_zsmul, map_one,
    zsmul_eq_mul, zsmul_eq_mul, mul_one, Int.cast_natCast]

variable [IsDomain R] in
/-- **Two ring homomorphisms out of `End(W)` agree up to conjugation**: into a domain, they send an
endomorphism `f` either to the same element or to the two roots of its characteristic polynomial
`X² - t X + deg f`, whose sum is the trace `t`. -/
lemma eq_or_eq_polar_sub_of_ringHom (ψ : Hom W W →+* R) :
    φ f = ψ f ∨ φ f = QuadraticMap.polar (fun h : Hom W W ↦ (h.degree : ℤ)) f 1 - ψ f := by
  have h : (φ f - ψ f) * (φ f + ψ f - QuadraticMap.polar (fun h : Hom W W ↦ (h.degree : ℤ)) f 1) =
      0 := by
    linear_combination map_mul_self_eq_polar_mul_sub_degree f φ -
      map_mul_self_eq_polar_mul_sub_degree f ψ
  rcases mul_eq_zero.mp h with h | h
  · exact .inl (sub_eq_zero.mp h)
  · exact .inr (by linear_combination h)

/-- **The constant of an endomorphism is an algebraic integer**: it is a root of the characteristic
polynomial `X² - t X + deg f` of the endomorphism `f`, where `t` is its trace (Tau Ceti's
`TauCeti.Isogeny.Hom.mul_self_eq_polar_smul_sub_degree`), so it lies in the integral closure of
`ℤ` in `F`. -/
lemma invariantDifferentialScalar_mem_integralClosure :
    invariantDifferentialScalar f ∈ integralClosure ℤ F := by
  refine (mem_integralClosure_iff ℤ F).mpr ⟨X ^ 2 -
    C (QuadraticMap.polar (fun h : Hom W W ↦ (h.degree : ℤ)) f 1) * X + C (f.degree : ℤ),
    by monicity!, ?_⟩
  rw [← invariantDifferentialScalarHom_apply]
  simp only [eval₂_add, eval₂_sub, eval₂_mul, eval₂_X_pow, eval₂_C, eval₂_X, algebraMap_int_eq,
    Int.coe_castRingHom, Int.cast_natCast]
  linear_combination map_mul_self_eq_polar_mul_sub_degree f (invariantDifferentialScalarHom W)

end WeierstrassCurve.Affine
