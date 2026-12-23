import LeanBridge.ForMathlib.AlgebraicGeometry.Curve.SemistableReduction
import TauCeti.AlgebraicGeometry.Curves.Node.Normalization

/-!
# Irreducible nodal curves with a node are semistable

LMFDB `g2c.semistable_reduction` asks each component of geometric genus zero of a semistable curve
to have at least two singular points, counted with multiplicity: points of the normalisation of the
component above a singular point of the curve. This file proves the condition for an integral curve
`X` with at most nodal singularities over a separably closed field, as soon as `X` has a singular
point, whatever the genus of its unique component.

The proof compares the normalisation of the component with the blowup `X^ν ⟶ X` of `X` along its
singular subscheme. Tau Ceti proves that this blowup is finite and an isomorphism over a dense open
with dense preimage, and that exactly two points of `X^ν` lie over each node. The generic point of
`X` lies in that open, so the morphism from the spectrum of the function field to `X` lifts to
`X^ν`, and the universal property of the relative normalisation gives a morphism from the
normalisation of the component to `X^ν` over `X`. It is integral, hence closed, and its range
contains a dense point, so it is surjective: the two points over a node have preimages in the
normalisation.

## Main results

* `AlgebraicGeometry.Scheme.two_le_componentSingularPointCount_of_isIntegral`: an integral nodal
  curve with a singular point has at least two singular points on its component, counted with
  multiplicity.
* `AlgebraicGeometry.Scheme.isSemistableOver_of_isIntegral` (LMFDB `g2c.semistable_reduction`): an
  integral nodal curve over a separably closed field with a singular point is semistable.

## References

* The Stacks Project, Section 53.19, Nodal curves, Tag 0C46.
-/

open CategoryTheory TauCeti AlgebraicGeometry Limits

universe u

namespace AlgebraicGeometry.Scheme

variable {X : Scheme.{u}} {F : Type u} [Field F] [X.Over (Spec (.of F))]

/-- **An integral nodal curve with a singular point has at least two singular points on its
component, counted with multiplicity** (LMFDB `g2c.semistable_reduction`): over a separably closed
field `F`, the normalisation of the component has at least two points above the singular points,
the two branches at a node. -/
lemma two_le_componentSingularPointCount_of_isIntegral [IsSepClosed F] [IsIntegral X]
    (hn : AffineAtWorstNodalOfRelativeDimensionOne (X ↘ Spec (.of F))) {x : X}
    (hx : haveI := hn.syntomic; x ∈ X.singularPoints F) (Z : irreducibleComponents X) :
    haveI := hn.syntomic
    2 ≤ componentSingularPointCount Z F := by
  have : SyntomicOfRelativeDimension 1 (X ↘ Spec (.of F)) := hn.syntomic
  have hn' : AtWorstNodalOfRelativeDimensionOne (X ↘ Spec (.of F)) :=
    (atWorstNodalOfRelativeDimensionOne_iff_of_iso_spec _ (Iso.refl _)).mpr (by simpa using hn)
  let ν : (X.singularLocus F).blowup ⟶ X := (X.singularLocus F).blowupToBase
  have : IsFinite ν := X.isFinite_blowupToBase_singularLocus hn'
  have : IsModification ν := X.isModification_blowupToBase_singularLocus hn'
  rcases IsModification.exists_isIso_morphismRestrict (f := ν) with ⟨U, hU, hνU, _⟩
  let f : Spec (X.residueField (componentGenericPoint Z)) ⟶ X :=
    X.fromSpecResidueField (componentGenericPoint Z)
  have hZ : Z.1 = Set.univ :=
    ((Z.2.2 (IrreducibleSpace.isIrreducible_univ X) (Set.subset_univ _)).antisymm
      (Set.subset_univ _)).symm
  have hη : IsGenericPoint (componentGenericPoint Z) Set.univ :=
    (closure_componentGenericPoint Z).trans hZ
  have hfU : Set.range f ⊆ Set.range U.ι := by
    rw [Opens.range_ι, range_fromSpecResidueField, Set.singleton_subset_iff]
    exact (hη.mem_open_set_iff U.2).mpr (by simpa using hU.nonempty)
  let g : Spec (X.residueField (componentGenericPoint Z)) ⟶ U := IsOpenImmersion.lift U.ι f hfU
  let ψ : U.toScheme ⟶ (X.singularLocus F).blowup := inv (ν ∣_ U) ≫ (ν ⁻¹ᵁ U).ι
  have hψ : ψ ≫ ν = U.ι := by
    simp [ψ]
  have H : f = (g ≫ ψ) ≫ ν := by
    rw [Category.assoc, hψ, IsOpenImmersion.lift_fac]
  let φ : f.normalization ⟶ (X.singularLocus F).blowup := f.normalizationDesc _ ν H
  have hφν : φ ≫ ν = componentNormalizationι Z := f.normalizationDesc_comp _ ν H
  have hgf : U.ι '' Set.range g = Set.range f := by
    rw [← Set.range_comp]
    ext y
    simp [← Hom.comp_apply, g]
  have hg : DenseRange g := by
    have h : Dense (U.ι ⁻¹' Set.range f) :=
      (dense_iff_closure_eq.mpr (by rw [range_fromSpecResidueField]; exact hη)).preimage
        U.ι.isOpenEmbedding.isOpenMap
    rwa [← hgf, Set.preimage_image_eq _ U.ι.isOpenEmbedding.injective] at h
  have hι : DenseRange (ν ⁻¹ᵁ U).ι := by
    rw [DenseRange, Opens.range_ι]
    exact hνU
  have hd : DenseRange (g ≫ ψ) :=
    hι.comp ((inv (ν ∣_ U)).surjective.denseRange.comp hg (inv (ν ∣_ U)).continuous)
      (ν ⁻¹ᵁ U).ι.continuous
  have hφs : Function.Surjective φ := by
    have hr : Set.range (g ≫ ψ) ⊆ Set.range φ := by
      rintro _ ⟨p, rfl⟩
      exact ⟨f.toNormalization p, by
        rw [← Hom.comp_apply, f.toNormalization_normalizationDesc]⟩
    rw [← Set.range_eq_univ, ← φ.isClosedMap.isClosed_range.closure_eq]
    exact Set.eq_univ_of_univ_subset (hd.closure_range ▸ closure_mono hr)
  have h2 : Nat.card (ν ⁻¹' {x}) = 2 :=
    X.natCard_preimage_blowupToBase_singularLocus_eq_two_of_mem_support hn' hx
  have : Finite (ν ⁻¹' {x}) := Nat.finite_of_card_ne_zero (by rw [h2]; exact two_ne_zero)
  have he : (ν ⁻¹' {x}).encard = 2 := by
    rw [← (Set.toFinite _).cast_ncard_eq, ← Nat.card_coe_set_eq, h2]
    rfl
  have hi : (φ '' (φ ⁻¹' (ν ⁻¹' {x}))).encard ≤ (φ ⁻¹' (ν ⁻¹' {x})).encard :=
    Set.encard_image_le φ _
  rw [Set.image_preimage_eq _ hφs, he] at hi
  rw [componentSingularPointCount, ← hφν]
  refine hi.trans (Set.encard_le_encard fun p hp ↦ ?_)
  rw [Set.mem_preimage, Set.mem_preimage, Set.mem_singleton_iff] at hp
  have hq : (φ ≫ ν) p = x := (Hom.comp_apply φ ν p).trans hp
  exact Set.mem_preimage.mpr (hq.symm ▸ hx)

/-- **An integral nodal curve with a singular point is semistable** (LMFDB
`g2c.semistable_reduction`): over a separably closed field, its unique component has at least two
singular points, counted with multiplicity, whatever its geometric genus. -/
lemma isSemistableOver_of_isIntegral [IsSepClosed F] [IsIntegral X]
    (hn : AffineAtWorstNodalOfRelativeDimensionOne (X ↘ Spec (.of F))) {x : X}
    (hx : haveI := hn.syntomic; x ∈ X.singularPoints F) : X.IsSemistableOver F :=
  ⟨hn, fun Z _ ↦ two_le_componentSingularPointCount_of_isIntegral hn hx Z⟩

end AlgebraicGeometry.Scheme
