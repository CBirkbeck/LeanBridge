import LeanBridge.ForMathlib.AlgebraicGeometry.Curve.Analytification.Connected
import TauCeti.Analysis.Complex.RiemannSurface.FunctionField.Place
import TauCeti.FieldTheory.FunctionField.Place.Extension.Fundamental

/-!
# The meromorphic functions on the Riemann surface of a curve

Let `C` be a smooth projective curve over `ℂ`: an integral scheme, proper and smooth of relative
dimension one over `ℂ`. Sending a rational function `r` to the meromorphic function `x ↦ r(x)` on
the compact connected Riemann surface `C(ℂ)` is a homomorphism of `ℂ`-algebras from the function
field `ℂ(C)` to the field `M(C(ℂ))` of meromorphic functions. This file proves that it is an
isomorphism.

The homomorphism makes `M(C(ℂ))` a finite extension of `ℂ(C)`, both being algebraic function fields
of one variable over `ℂ`. Under it, the place of `M(C(ℂ))` given by a point `x` restricts to the
place of `ℂ(C)` given by `x`, with ramification index one, since algebraic and analytic orders
agree; its relative degree is one, both residue fields being `ℂ`; and it is the only place above,
since a complex point is determined by its place in `ℂ(C)`. The fundamental identity
`∑ e f = [M(C(ℂ)) : ℂ(C)]` then gives degree one.

## Main definitions

* `AlgebraicGeometry.Scheme.meromorphicFunctionHom`: the homomorphism `ℂ(C) → M(C(ℂ))`.
* `AlgebraicGeometry.Scheme.meromorphicFunctionEquiv`: the isomorphism `ℂ(C) ≃ M(C(ℂ))` (LMFDB
  `ag.riemann_surface`).

## Main results

* `AlgebraicGeometry.Scheme.finitePart_meromorphicFunctionHom_eventuallyEq`: near every point, the
  meromorphic function given by `r` is `x ↦ r(x)`.
* `AlgebraicGeometry.Scheme.ord_place_meromorphicFunctionHom`: the order of `x ↦ r(x)` at the place
  of `M(C(ℂ))` given by a point is the order of `r` at the place of `ℂ(C)` given by the point.
* `AlgebraicGeometry.Scheme.bijective_meromorphicFunctionHom`: every meromorphic function on `C(ℂ)`
  is given by a unique rational function on `C`.

## References

* O. Forster, *Lectures on Riemann Surfaces*, GTM 81, Springer, 1981, §14.
* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., GTM 254, Springer, 2009, Theorem
  3.1.11.
-/

open Filter IsLocalRing TauCeti RiemannSurface Topology

open scoped Manifold SchemePointTopology

namespace AlgebraicGeometry.Scheme

variable {C : Scheme.{0}} [C.Over (Spec (.of ℂ))] [IsIntegral C] [IsProper (C ↘ Spec (.of ℂ))]
  [SmoothOfRelativeDimension 1 (C ↘ Spec (.of ℂ))]

variable (C) in
/-- **A rational function on a curve as a meromorphic function on its Riemann surface** (LMFDB
`ag.riemann_surface`): the homomorphism of `ℂ`-algebras from the function field of a smooth proper
curve `C` to the field of meromorphic functions on `C(ℂ)` that sends `r` to `x ↦ r(x)`. -/
noncomputable def meromorphicFunctionHom :
    C.functionField →ₐ[ℂ] MeromorphicFunction C.Analytification where
  toFun r := .ofMeromorphic (meromorphicAt_rationalValue r)
  map_one' := (MeromorphicFunction.ofMeromorphic_congr _ (fun _ ↦ meromorphicAt_const 1 _)
    fun _ ↦ .of_forall fun y ↦ by
      simpa using rationalValue_algebraMap_base y 1).trans <| map_one (algebraMap ℂ _)
  map_mul' r r' := (MeromorphicFunction.ofMeromorphic_congr _ _ fun x ↦
    (eventually_rationalValue_mul r r').filter_mono (nhdsNE_le_cofinite x)).trans <|
      MeromorphicFunction.ofMeromorphic_mul (meromorphicAt_rationalValue r) _
  map_zero' := (MeromorphicFunction.ofMeromorphic_congr _ (fun _ ↦ meromorphicAt_const 0 _)
    fun _ ↦ .of_forall fun y ↦ by
      simpa using rationalValue_algebraMap_base y 0).trans <| map_zero (algebraMap ℂ _)
  map_add' r r' := (MeromorphicFunction.ofMeromorphic_congr _ _ fun x ↦
    (eventually_rationalValue_add r r').filter_mono (nhdsNE_le_cofinite x)).trans <|
      MeromorphicFunction.ofMeromorphic_add (meromorphicAt_rationalValue r) _
  commutes' c := MeromorphicFunction.ofMeromorphic_congr _ (fun _ ↦ meromorphicAt_const c _)
    fun _ ↦ .of_forall fun y ↦ rationalValue_algebraMap_base y c

/-- **The meromorphic function of a rational function**: the finite part of the meromorphic function
given by a rational function `r` agrees with `x ↦ r(x)` near every point, apart possibly from the
point itself. -/
lemma finitePart_meromorphicFunctionHom_eventuallyEq (r : C.functionField) (x : C.Analytification) :
    (C.meromorphicFunctionHom r).finitePart =ᶠ[𝓝[≠] x] fun y ↦ y.val.rationalValue r :=
  MeromorphicFunction.finitePart_ofMeromorphic_eventuallyEq (meromorphicAt_rationalValue r) x

/-- **Orders at places agree** (LMFDB `ag.riemann_surface`): the order of a rational function `r` at
the place of `ℂ(C)` given by a complex point `x` is the order at the place given by `x` of the
meromorphic function that `r` defines. -/
lemma ord_place_meromorphicFunctionHom (r : C.functionField) (x : C.Analytification) :
    (MeromorphicFunction.place x).ord (C.meromorphicFunctionHom r) =
      (C.toPlace (k := ℂ) (x.val (closedPoint ℂ))).ord r := by
  rcases eq_or_ne r 0 with rfl | hr
  · simp
  · rw [← WithTop.coe_inj, MeromorphicFunction.coe_ord_place x <| (map_ne_zero _).mpr hr,
      MeromorphicFunction.order_apply,
      RiemannSurface.meromorphicOrderAt_congr (finitePart_meromorphicFunctionHom_eventuallyEq r x),
      meromorphicOrderAt_rationalValue hr]

/-- **The field of meromorphic functions on the Riemann surface of a curve is the function field of
the curve** (LMFDB `ag.riemann_surface`): every meromorphic function on `C(ℂ)` is given by a unique
rational function on `C`. -/
lemma bijective_meromorphicFunctionHom : Function.Bijective C.meromorphicFunctionHom := by
  have hC : IsFunctionField ℂ C.functionField := (IsCurveOver.of_smooth ℂ C).isFunctionField
  have : C.IsSeparated := IsSeparated.of_isSeparated (C ↘ Spec (.of ℂ))
  have hM : IsFunctionField ℂ (MeromorphicFunction C.Analytification) :=
    MeromorphicFunction.isFunctionField
  let : Algebra C.functionField (MeromorphicFunction C.Analytification) :=
    C.meromorphicFunctionHom.toRingHom.toAlgebra
  have : IsScalarTower ℂ C.functionField (MeromorphicFunction C.Analytification) :=
    .of_algebraMap_eq fun c ↦ (C.meromorphicFunctionHom.commutes c).symm
  have : Algebra.IsAlgebraic C.functionField (MeromorphicFunction C.Analytification) :=
    hC.isAlgebraic_of_isFunctionField hM
  have : Algebra.EssFiniteType ℂ (MeromorphicFunction C.Analytification) := hM.essFiniteType
  have : Algebra.EssFiniteType C.functionField (MeromorphicFunction C.Analytification) :=
    .of_comp ℂ C.functionField (MeromorphicFunction C.Analytification)
  have : FiniteDimensional C.functionField (MeromorphicFunction C.Analytification) :=
    Algebra.finite_of_essFiniteType_of_isAlgebraic
  have hr (x : C.Analytification) : (MeromorphicFunction.place x).restrict ℂ C.functionField =
      C.toPlace (k := ℂ) (x.val (closedPoint ℂ)) :=
    (Place.restrict_eq_iff_exists_ord_eq ℂ C.functionField _ _).mpr
      ⟨1, one_pos, fun r ↦ (ord_place_meromorphicFunctionHom r x).trans (one_mul _).symm⟩
  rcases (inferInstance : Nonempty C.Analytification) with ⟨x⟩
  have he : Place.ramificationIdx C.functionField (MeromorphicFunction.place x) = 1 :=
    Place.ramificationIdx_eq_of_forall_ord_eq ℂ C.functionField _ fun r ↦ by
      rw [hr, Nat.cast_one, one_mul]
      exact ord_place_meromorphicFunctionHom r x
  have hf : Place.relativeDegree ℂ C.functionField (MeromorphicFunction.place x) = 1 := by
    simpa [Place.degree_eq_one_of_isAlgClosed_of_isFunctionField _ hC, eq_comm] using
      Place.degree_eq_degree_restrict_mul_relativeDegree ℂ C.functionField
        (MeromorphicFunction.place x)
  have h : ∑ P ∈ {MeromorphicFunction.place x}, Place.ramificationIdx C.functionField P *
      Place.relativeDegree ℂ C.functionField P =
        Module.finrank C.functionField (MeromorphicFunction C.Analytification) :=
    Place.sum_ramificationIdx_mul_relativeDegree_eq_finrank_of_isFunctionField ℂ C.functionField hC
      (C.toPlace (k := ℂ) (x.val (closedPoint ℂ))) fun P ↦ by
        rw [Finset.mem_singleton]
        refine ⟨fun hP ↦ hP ▸ hr x, fun hP ↦ ?_⟩
        rcases MeromorphicFunction.place_surjective P with ⟨y, rfl⟩
        rw [hr, AlgebraicGeometry.toPlace_eq_iff] at hP
        rw [apply_closedPoint_injective hP]
  rwa [Finset.sum_singleton, he, hf, eq_comm, Algebra.finrank_eq_one_iff_bijective_algebraMap] at h

variable (C) in
/-- **The field of meromorphic functions on the Riemann surface of a curve** (LMFDB
`ag.riemann_surface`): the isomorphism of `ℂ`-algebras from the function field of a smooth proper
curve `C` to the field of meromorphic functions on `C(ℂ)`. -/
noncomputable def meromorphicFunctionEquiv :
    C.functionField ≃ₐ[ℂ] MeromorphicFunction C.Analytification :=
  .ofBijective C.meromorphicFunctionHom bijective_meromorphicFunctionHom

@[simp]
lemma meromorphicFunctionEquiv_apply (r : C.functionField) :
    C.meromorphicFunctionEquiv r = C.meromorphicFunctionHom r :=
  rfl

end AlgebraicGeometry.Scheme
