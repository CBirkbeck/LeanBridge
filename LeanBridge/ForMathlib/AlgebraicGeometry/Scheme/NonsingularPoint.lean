import LeanBridge.ForMathlib.AlgebraicGeometry.Curve.Hyperelliptic
import LeanBridge.ForMathlib.RingTheory.Kaehler.JacobianCriterion
import TauCeti.AlgebraicGeometry.Modules.Differentials.Stalk
import TauCeti.AlgebraicGeometry.Scheme.KrullDimension

/-!
# Non-singular points and smooth curves

A point `P` of a variety `V` over a perfect field `F` is non-singular (LMFDB `ag.singular_point`)
when the module of differentials of `V` is locally free at `P`. For a scheme `X` over a field `F`
this is `AlgebraicGeometry.Scheme.IsNonsingularAt`: the stalk at `x` of the sheaf of differentials
`Ω_{X/F}`, which is the module of Kähler differentials `Ω[𝒪_{X,x}⁄F]` of the local ring of `X` at
`x`, is a free `𝒪_{X,x}`-module. For `X` locally of finite type over `F` the module of differentials
is of finite presentation, so a free stalk at `x` makes it free on a neighbourhood of `x` (Mathlib's
`Module.FinitePresentation.exists_free_localizedModule_powers`). On an affine open `U` containing
`x`, `X` is non-singular at `x` exactly when the prime of `x` in `Γ(X, U)` lies in the free locus of
`Ω[Γ(X, U)⁄F]`, Mathlib's `Module.freeLocus`, the reading of LMFDB `ec.discriminant` in
`WeierstrassCurve.Δ_ne_zero_iff_freeLocus_baseChange_eq_univ`.

The knowl's Jacobian criterion: if `V` is defined on an affine neighbourhood `U` of `P` by
polynomials `f₁, …, f_r` in `n` variables, that is, `Γ(V, U)` is presented by a surjection
`π : F[X₁, …, Xₙ] → Γ(V, U)` of `F`-algebras whose kernel contains the `fᵢ`, and the Jacobian
matrix `(∂fᵢ/∂Xⱼ)(P)` has rank the codimension `n - dim V` of `V` in `𝔸ⁿ`, then `V` is non-singular
at `P`. When the `fᵢ` generate the kernel of `π`, the converse holds too. The algebra is in
`LeanBridge.ForMathlib.RingTheory.Kaehler.JacobianCriterion`; the affine open `U` has the dimension
of the variety `V` (Tau Ceti's
`TauCeti.AlgebraicGeometry.topologicalKrullDim_eq_of_isOpenEmbedding_of_locallyOfFiniteType`). The
`F`-algebra structure of `Γ(V, U)` is the one given by the structure morphism, as in Tau Ceti's
`AlgebraicGeometry.Scheme.isScalarTower_base_section_stalk`.

An algebraic curve `C` over a perfect field `k` is smooth (LMFDB `ag.curve.smooth`) when its
extension to the algebraic closure of `k` is non-singular at all of its points:
`AlgebraicGeometry.Scheme.IsGeometricallyNonsingular`, for the base change
`AlgebraicGeometry.Scheme.geometricBaseChange`. For a variety this is Mathlib's smoothness of the
structure morphism (`LeanBridge.ForMathlib.AlgebraicGeometry.Scheme.NonsingularSmooth`).

## Main definitions

* `AlgebraicGeometry.Scheme.IsNonsingularAt` (LMFDB `ag.singular_point`): a non-singular point.
* `AlgebraicGeometry.Scheme.IsGeometricallyNonsingular` (LMFDB `ag.curve.smooth`): the extension to
  the algebraic closure is non-singular at all of its points.

## Main results

* `AlgebraicGeometry.Scheme.isNonsingularAt_iff_free_stalk`: `X` is non-singular at `x` exactly
  when the stalk at `x` of Tau Ceti's sheaf of differentials `Ω_{X/F}` is free.
* `AlgebraicGeometry.Scheme.isNonsingularAt_iff_mem_freeLocus`: on an affine open `U`, `X` is
  non-singular at `x` exactly when the prime of `x` lies in the free locus of `Ω[Γ(X, U)⁄F]`.
* `AlgebraicGeometry.Scheme.isNonsingularAt_of_rank_jacobianAt_eq` (LMFDB `ag.singular_point`):
  the Jacobian criterion.
* `AlgebraicGeometry.Scheme.isNonsingularAt_iff_rank_jacobianAt_eq` (LMFDB `ag.singular_point`):
  the Jacobian criterion and its converse, for equations generating the ideal of `U`.

## References

* R. Hartshorne, *Algebraic Geometry*, Theorem I.5.1 and Section II.8.
-/

open Module CategoryTheory Opposite TauCeti AlgebraicGeometry

namespace AlgebraicGeometry.Scheme

universe u

variable {F : Type u} [Field F] {X : Scheme.{u}} [X.Over (Spec (.of F))]

variable (F) in
/-- A point `x` of a scheme `X` over a field `F` is **non-singular** (LMFDB `ag.singular_point`)
when the module of differentials of `X` over `F` is locally free at `x`: the stalk of the sheaf of
differentials `Ω_{X/F}` at `x`, which is the module of Kähler differentials `Ω[𝒪_{X,x}⁄F]` of the
local ring of `X` at `x` (Tau Ceti's `AlgebraicGeometry.Scheme.relativeDifferentialsStalkEquiv`), is
a free `𝒪_{X,x}`-module. -/
def IsNonsingularAt (x : X) : Prop :=
  Module.Free (X.presheaf.stalk x) Ω[X.presheaf.stalk x⁄F]

/-- **A point is non-singular exactly when the stalk of the sheaf of differentials there is free**:
the stalk at `x` of Tau Ceti's sheaf of relative differentials `Ω_{X/F}` is a free
`𝒪_{X,x}`-module. -/
lemma isNonsingularAt_iff_free_stalk (x : X) : X.IsNonsingularAt F x ↔
    Module.Free (X.presheaf.stalk x) ((X.relativeDifferentials F).presheaf.stalk x) :=
  (Free.iff_of_equiv (X.relativeDifferentialsStalkEquiv F x)).symm

variable (F X) in
/-- A scheme `X` over a field `F` is **geometrically non-singular** when its extension
`X_F̄ = X ×_F F̄` to the algebraic closure `F̄` of `F`
(`AlgebraicGeometry.Scheme.geometricBaseChange`) is non-singular at all of its points. For an
algebraic curve over a perfect field `F` this is **smoothness** in the sense of LMFDB
`ag.curve.smooth`. -/
def IsGeometricallyNonsingular : Prop :=
  ∀ x, (X.geometricBaseChange F).left.IsNonsingularAt (AlgebraicClosure F) x

variable {U : X.Opens}

lemma ringKrullDim_sections_eq_topologicalKrullDim {K : Type u} [Field K] (g : X ⟶ Spec (.of K))
    [LocallyOfFiniteType g] [IrreducibleSpace X] (hU : IsAffineOpen U) [Nonempty U] :
    ringKrullDim Γ(X, U) = topologicalKrullDim X :=
  (hU.isoSpec.hom.homeomorph.isHomeomorph.topologicalKrullDim_eq.trans
    (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim _)).symm.trans
      (topologicalKrullDim_eq_of_isOpenEmbedding_of_locallyOfFiniteType g
        U.isOpen.isOpenEmbedding_subtypeVal)

variable (hU : IsAffineOpen U) [Algebra F Γ(X, U)] (x : U)

/-- **Non-singularity on an affine open**: for an affine open `U` of `X`, with `Γ(X, U)` an
`F`-algebra through the structure morphism, `X` is non-singular at a point `x` of `U` exactly when
the prime of `x` in `Γ(X, U)` lies in the free locus of `Ω[Γ(X, U)⁄F]`. -/
lemma isNonsingularAt_iff_mem_freeLocus
    (hF : algebraMap F Γ(X, U) = ((X.baseRingToStructurePresheaf F).app (op U)).hom) :
    X.IsNonsingularAt F x ↔ hU.primeIdealOf x ∈ Module.freeLocus Γ(X, U) Ω[Γ(X, U)⁄F] := by
  have : IsLocalization.AtPrime (X.presheaf.stalk x) (hU.primeIdealOf x).asIdeal :=
    hU.isLocalization_stalk x
  have : IsScalarTower F Γ(X, U) (X.presheaf.stalk x) := by
    rcases Algebra.algebra_ext _ ((X.baseRingToStructurePresheaf F).app (op U)).hom.toAlgebra
      (DFunLike.congr_fun hF) with rfl
    exact X.isScalarTower_base_section_stalk F x
  exact KaehlerDifferential.free_iff_mem_freeLocus (hU.primeIdealOf x)

lemma mk_ker_algebraMap_residueField : (⟨RingHom.ker (algebraMap Γ(X, U)
    (hU.primeIdealOf x).asIdeal.ResidueField), RingHom.ker_isPrime _⟩ : PrimeSpectrum Γ(X, U)) =
      hU.primeIdealOf x :=
  PrimeSpectrum.ext (hU.primeIdealOf x).asIdeal.ker_algebraMap_residueField

variable [X.IsVarietyOver F] [PerfectField F] {ι σ : Type*} [Fintype ι] [Fintype σ]
  {π : MvPolynomial ι F →ₐ[F] Γ(X, U)} (f : σ → MvPolynomial ι F) {d : ℕ}

/-- **The Jacobian criterion** (LMFDB `ag.singular_point`). Let `X` be a variety of dimension `d`
over a perfect field `F`, and `x` a point of an affine open `U` of `X` defined in `𝔸ⁿ` by the
kernel of a surjection `π : F[X₁, …, Xₙ] → Γ(X, U)` of `F`-algebras. If polynomials `fᵢ` vanishing
on `U` (`π fᵢ = 0`) have a Jacobian matrix `(∂fᵢ/∂Xⱼ)(x)` of rank the codimension `n - d` of `X`
in `𝔸ⁿ`, then `X` is non-singular at `x`. The `fᵢ` need not generate the kernel of `π`: they may
cut `U` out only set-theoretically. -/
lemma isNonsingularAt_of_rank_jacobianAt_eq
    (hF : algebraMap F Γ(X, U) = ((X.baseRingToStructurePresheaf F).app (op U)).hom)
    (hπ : Function.Surjective π) (hf : ∀ i, π (f i) = 0) (hd : topologicalKrullDim X = d)
    (h : (π.jacobianAt f (hU.primeIdealOf x).asIdeal.ResidueField).rank = Fintype.card ι - d) :
    X.IsNonsingularAt F x := by
  have : IsIntegral X := IsVarietyOver.isIntegral F
  have : Nonempty U := ⟨x⟩
  rw [isNonsingularAt_iff_mem_freeLocus hU x hF, ← mk_ker_algebraMap_residueField hU x]
  exact π.mem_freeLocus_of_rank_jacobianAt_eq f _ hπ hf
    ((ringKrullDim_sections_eq_topologicalKrullDim (X ↘ Spec (.of F)) hU).trans hd) h

/-- **The Jacobian criterion and its converse** (LMFDB `ag.singular_point`): when the polynomials
`fᵢ` generate the ideal of the affine open `U` in `F[X₁, …, Xₙ]`, a variety `X` of dimension `d`
over a perfect field is non-singular at a point `x` of `U` exactly when the Jacobian matrix
`(∂fᵢ/∂Xⱼ)(x)` has rank the codimension `n - d`. -/
lemma isNonsingularAt_iff_rank_jacobianAt_eq
    (hF : algebraMap F Γ(X, U) = ((X.baseRingToStructurePresheaf F).app (op U)).hom)
    (hπ : Function.Surjective π)
    (hf : Ideal.span (Set.range f) = RingHom.ker (π : MvPolynomial ι F →+* Γ(X, U)))
    (hd : topologicalKrullDim X = d) : X.IsNonsingularAt F x ↔
      (π.jacobianAt f (hU.primeIdealOf x).asIdeal.ResidueField).rank = Fintype.card ι - d := by
  have : IsIntegral X := IsVarietyOver.isIntegral F
  have : Nonempty U := ⟨x⟩
  rw [isNonsingularAt_iff_mem_freeLocus hU x hF]
  refine (Iff.of_eq ?_).trans (π.mem_freeLocus_iff_rank_jacobianAt_eq f _ hπ hf
    ((ringKrullDim_sections_eq_topologicalKrullDim (X ↘ Spec (.of F)) hU).trans hd))
  rw [mk_ker_algebraMap_residueField hU x]

end AlgebraicGeometry.Scheme
