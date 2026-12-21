import TauCeti.Analysis.Complex.RiemannSurface.FunctionField.AlgHom
import TauCeti.FieldTheory.FunctionField.Category

/-!
# Compact Riemann surfaces and their function fields

A continuous map `φ : X → Y` of Riemann surfaces, with `Y` compact, is holomorphic as soon as
`g ∘ φ` is a finite holomorphic map for some finite holomorphic map `g` on `Y`: away from the branch
values of `g`, `φ` is `g ∘ φ` followed by a local inverse of `g`, and the remaining points are
removable singularities. For compact connected Riemann surfaces `X` and `Y`, a homomorphism of
`ℂ`-algebras `σ : M(Y) → M(X)` of the fields of meromorphic functions induces a continuous map
`X → Y` (Tau Ceti's `pointMap σ`); composing it with a nonconstant meromorphic function on `Y` shows
that it is holomorphic. So the nonconstant holomorphic maps `X → Y` are the `ℂ`-embeddings
`M(Y) → M(X)`.

This file bundles compact connected Hausdorff Riemann surfaces into the category
`CompactRiemannSurface`, whose morphisms are the nonconstant holomorphic maps, and shows that
`X ↦ M(X)` is a fully faithful functor to the opposite of the category of algebraic function fields
over `ℂ`.

## Main definitions

* `CompactRiemannSurface`: the category of compact Riemann surfaces (LMFDB `ag.riemann_surface`).
* `CompactRiemannSurface.functionFieldFunctor`: the functor `X ↦ M(X)`.
* `RiemannSurface.finiteHolomorphicMapEquivAlgHom`: the bijection between nonconstant holomorphic
  maps `X → Y` and `ℂ`-embeddings `M(Y) → M(X)`.
* `CompactRiemannSurface.isoEquivDiffeomorph`: isomorphisms of compact Riemann surfaces are
  biholomorphisms.

## Main results

* `RiemannSurface.mdifferentiable_of_comp_eq`: a continuous map over a finite holomorphic map is
  holomorphic.
* `RiemannSurface.mdifferentiable_pointMap`: the map of points induced by an embedding of function
  fields is holomorphic.
* `CompactRiemannSurface.fullyFaithfulFunctionFieldFunctor`: the functor `X ↦ M(X)` is fully
  faithful.

## References

* O. Forster, *Lectures on Riemann Surfaces*, GTM 81, Springer, 1981, §2 and §8.
* E. Girondo and G. González-Diez, *Introduction to Compact Riemann Surfaces and Dessins d'Enfants*,
  LMS Student Texts 79, Cambridge University Press, 2012, Theorem 1.98.
-/

open CategoryTheory Filter Opposite Set TauCeti RiemannSurface MeromorphicFunction Topology

open scoped ContDiff Manifold

universe u

namespace RiemannSurface

/-- **A continuous map over a finite holomorphic map is holomorphic**: if `g : Y → Z` and
`h : X → Z` are finite holomorphic maps of Riemann surfaces, `Y` compact, and `φ : X → Y` is
continuous with `g ∘ φ = h`, then `φ` is holomorphic. Away from the branch values of `g` it is `h`
followed by a local inverse of `g`, and the other points of `X` are removable singularities. -/
lemma mdifferentiable_of_comp_eq {X Y Z : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) 1 X] [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) 1 Y]
    [CompactSpace Y] [TopologicalSpace Z] [ChartedSpace ℂ Z] [IsManifold 𝓘(ℂ) 1 Z]
    (g : FiniteHolomorphicMap Y Z) (h : FiniteHolomorphicMap X Z) {φ : X → Y} (hφ : Continuous φ)
    (hgφ : g ∘ φ = h) : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) φ := by
  have hg (y : Y) : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) g y := g.holomorphic y
  have hunb (x : X) (hx : h x ∉ g.branchValues) : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) φ x := by
    refine mdifferentiableAt_of_comp_of_injOn hφ.continuousAt (.of_forall hg)
      ((localMultiplicity_eq_one_iff (.of_forall hg)).mp <|
        (g.notMem_branchValues_iff _).mp hx _ (congrFun hgφ x)) (.of_forall fun y ↦ ?_)
    rw [hgφ]
    exact h.holomorphic y
  intro x
  have : T1Space X := 𝓘(ℂ).t1Space X
  refine mdifferentiableAt_of_continuousAt_of_eventually_nhdsNE hφ.continuousAt ?_
  filter_upwards [nhdsWithin_le_nhds <| ((g.finite_branchValues.preimage'
    fun z _ ↦ h.finite_fiber z).sdiff (t := {x})).isClosed.isOpen_compl.mem_nhds (by simp),
    self_mem_nhdsWithin] with y hy hyx
  exact hunb y fun hy' ↦ hy ⟨hy', hyx⟩

variable {X Y : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X] [TopologicalSpace Y] [ChartedSpace ℂ Y]
  [IsManifold 𝓘(ℂ) 1 Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y]

/-- **The map of points induced by an embedding of function fields is holomorphic.** For compact
connected Riemann surfaces `X` and `Y` and a homomorphism of `ℂ`-algebras `σ : M(Y) → M(X)`, the map
`X → Y` that sends `x` to the point at which every `g` takes the value of `σ g` at `x` is
holomorphic. -/
lemma mdifferentiable_pointMap (σ : MeromorphicFunction Y →ₐ[ℂ] MeromorphicFunction X) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (pointMap σ) := by
  rcases exists_pointMap_ne σ with ⟨x₁, x₂, hx⟩
  rcases exists_apply_ne_apply_of_ne hx with ⟨g, hg⟩
  refine mdifferentiable_of_comp_eq (.ofMDifferentiable g.mdifferentiable ⟨_, _, hg⟩)
    (.ofMDifferentiable (σ g).mdifferentiable ⟨x₁, x₂, by rwa [← apply_pointMap, ← apply_pointMap]⟩)
    (continuous_pointMap σ) <| funext fun x ↦ ?_
  simp

/-- **Holomorphic maps and embeddings of function fields** (LMFDB `ag.riemann_surface`): for compact
connected Riemann surfaces `X` and `Y`, pulling back meromorphic functions is a bijection from the
nonconstant holomorphic maps `X → Y` to the homomorphisms of `ℂ`-algebras `M(Y) → M(X)`. -/
noncomputable def finiteHolomorphicMapEquivAlgHom :
    FiniteHolomorphicMap X Y ≃ (MeromorphicFunction Y →ₐ[ℂ] MeromorphicFunction X) where
  toFun φ := comap φ φ.holomorphic φ.nonconstant
  invFun σ := .ofMDifferentiable (mdifferentiable_pointMap σ) (exists_pointMap_ne σ)
  left_inv φ := FiniteHolomorphicMap.ext <| congrFun (pointMap_comap φ φ.holomorphic φ.nonconstant)
  right_inv σ := comap_pointMap σ (mdifferentiable_pointMap σ) (exists_pointMap_ne σ)

end RiemannSurface

/-- **A compact Riemann surface** (LMFDB `ag.riemann_surface`): a compact connected Hausdorff
complex manifold of dimension one. With the nonconstant holomorphic maps as morphisms, the compact
Riemann surfaces form a category. -/
structure CompactRiemannSurface : Type (u + 1) where
  /-- The underlying type. -/
  carrier : Type u
  [topologicalSpace : TopologicalSpace carrier]
  [chartedSpace : ChartedSpace ℂ carrier]
  [isManifold : IsManifold 𝓘(ℂ) ω carrier]
  [t2Space : T2Space carrier]
  [compactSpace : CompactSpace carrier]
  [connectedSpace : ConnectedSpace carrier]

attribute [instance] CompactRiemannSurface.topologicalSpace CompactRiemannSurface.chartedSpace
  CompactRiemannSurface.isManifold CompactRiemannSurface.t2Space
  CompactRiemannSurface.compactSpace CompactRiemannSurface.connectedSpace

namespace CompactRiemannSurface

instance : CoeSort CompactRiemannSurface.{u} (Type u) :=
  ⟨carrier⟩

attribute [coe] carrier

/-- The compact Riemann surface given by a compact connected Hausdorff Riemann surface. -/
abbrev of (X : Type u) [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X] [T2Space X]
    [CompactSpace X] [ConnectedSpace X] : CompactRiemannSurface.{u} :=
  ⟨X⟩

instance (X : CompactRiemannSurface.{u}) : Nontrivial X :=
  have : PerfectSpace X := ChartedSpace.perfectSpace (H := ℂ)
  PerfectSpace.nontrivial X

/-- The identity of a compact Riemann surface, as a finite holomorphic map. -/
private def idMap (X : CompactRiemannSurface.{u}) : FiniteHolomorphicMap X X where
  toFun := id
  holomorphic := mdifferentiable_id
  nonconstant := exists_pair_ne X
  finite_fiber y := finite_singleton y

/-- The type of morphisms of compact Riemann surfaces: the nonconstant holomorphic maps. -/
@[ext]
structure Hom (X Y : CompactRiemannSurface.{u}) where
  /-- The underlying finite holomorphic map. -/
  hom : FiniteHolomorphicMap X Y

instance : Category CompactRiemannSurface.{u} where
  Hom := Hom
  id X := ⟨idMap X⟩
  comp f g := ⟨g.hom.comp f.hom⟩

@[simp]
lemma coe_id_hom (X : CompactRiemannSurface.{u}) : ⇑(Hom.hom (𝟙 X)) = id :=
  rfl

@[simp]
lemma coe_comp_hom {X Y Z : CompactRiemannSurface.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    ⇑(f ≫ g).hom = g.hom ∘ f.hom :=
  rfl

@[ext]
lemma hom_ext {X Y : CompactRiemannSurface.{u}} {f g : X ⟶ Y} (h : f.hom = g.hom) : f = g :=
  Hom.ext h

/-- **The isomorphisms of compact Riemann surfaces are the biholomorphisms.** -/
noncomputable def isoEquivDiffeomorph {X Y : CompactRiemannSurface.{u}} :
    (X ≅ Y) ≃ (X ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ Y) where
  toFun e :=
    { toFun := e.hom.hom
      invFun := e.inv.hom
      left_inv x := congrArg (fun f : X ⟶ X ↦ f.hom x) e.hom_inv_id
      right_inv y := congrArg (fun f : Y ⟶ Y ↦ f.hom y) e.inv_hom_id
      contMDiff_toFun := e.hom.hom.holomorphic.contMDiff
      contMDiff_invFun := e.inv.hom.holomorphic.contMDiff }
  invFun ψ :=
    { hom := ⟨ψ.toFiniteHolomorphicMap (by simp)⟩
      inv := ⟨ψ.symm.toFiniteHolomorphicMap (by simp)⟩
      hom_inv_id := hom_ext <| FiniteHolomorphicMap.ext ψ.symm_apply_apply
      inv_hom_id := hom_ext <| FiniteHolomorphicMap.ext ψ.apply_symm_apply }
  left_inv _ := Iso.ext rfl
  right_inv _ := Diffeomorph.ext fun _ ↦ rfl

/-- **The function field of a compact Riemann surface**: the contravariant functor from compact
Riemann surfaces to algebraic function fields over `ℂ` that sends `X` to its field `M(X)` of
meromorphic functions and a nonconstant holomorphic map to the pullback of meromorphic functions. -/
@[simps obj]
noncomputable def functionFieldFunctor : CompactRiemannSurface.{0} ⥤ (FunctionFieldCat ℂ)ᵒᵖ where
  obj X := op (.of (MeromorphicFunction X) isFunctionField)
  map f := (FunctionFieldCat.ofHom (comap f.hom f.hom.holomorphic f.hom.nonconstant)).op

@[simp]
lemma functionFieldFunctor_map_unop_hom {X Y : CompactRiemannSurface.{0}} (f : X ⟶ Y) :
    (functionFieldFunctor.map f).unop.hom = comap f.hom f.hom.holomorphic f.hom.nonconstant :=
  rfl

/-- **The function-field functor is fully faithful** (LMFDB `ag.riemann_surface`): the nonconstant
holomorphic maps `X → Y` of compact Riemann surfaces are the `ℂ`-embeddings `M(Y) → M(X)`. -/
noncomputable def fullyFaithfulFunctionFieldFunctor : functionFieldFunctor.FullyFaithful where
  preimage f := ⟨RiemannSurface.finiteHolomorphicMapEquivAlgHom.symm f.unop.hom⟩
  map_preimage f := unop_injective <| FunctionFieldCat.hom_ext <|
    RiemannSurface.finiteHolomorphicMapEquivAlgHom.apply_symm_apply f.unop.hom
  preimage_map f := Hom.ext <| RiemannSurface.finiteHolomorphicMapEquivAlgHom.symm_apply_apply f.hom

instance : functionFieldFunctor.Full :=
  fullyFaithfulFunctionFieldFunctor.full

instance : functionFieldFunctor.Faithful :=
  fullyFaithfulFunctionFieldFunctor.faithful

end CompactRiemannSurface
