import Mathlib.Analysis.InnerProductSpace.ProdL2
import LeanBridge.ForMathlib.LinearAlgebra.RootSystem.Euclidean
import TauCeti.LinearAlgebra.RootSystem.Component.Basic

/-!
# Products and irreducible root systems in Euclidean spaces

LMFDB `lattice.root_lattice` says that the product of two root systems is again a root system, and
classifies the root systems that are irreducible for this product. The product of root systems
`Φ₁` in `E₁` and `Φ₂` in `E₂` is `Φ₁ × {0} ∪ {0} × Φ₂` in the orthogonal sum `E₁ ⊕ E₂`, the `L²`
product `WithLp 2 (E₁ × E₂)`; a root system is irreducible for the product when it is nonempty and
not isomorphic to the product of two nonempty root systems.

Mathlib calls a root pairing irreducible (`RootPairing.IsIrreducible`) when its weight and coweight
spaces have no nonzero proper subspaces invariant under all reflections, and Tau Ceti proves that a
root system is irreducible in this sense exactly when its non-orthogonality graph is connected
(`RootPairing.isIrreducible_iff_connected_nonorthogonalGraph`). This file proves that the two
notions agree. A product of nonempty root systems has a disconnected graph, since its two factors
are orthogonal, and the graph is an isomorphism invariant. Conversely, when the graph is
disconnected, the roots of one connected component and the other roots are orthogonal, each is a
root system in its span, and the two spans are complementary, so that the root system is the
product of the two.

## Main definitions

* `EuclideanRootSystem.prod` (LMFDB `lattice.root_lattice`): the product of root systems.
* `EuclideanRootSystem.IsProdIrreducible` (LMFDB `lattice.root_lattice`): irreducibility for the
  product.

## Main results

* `IsEuclideanRootSystem.prod` (LMFDB `lattice.root_lattice`): the product of two root systems is
  a root system.
* `IsEuclideanRootSystem.restrict`: roots closed under their own reflections form a root system in
  their span.
* `IsEuclideanRootSystem.not_connected_prod`: a product of two nonempty root systems has a
  disconnected non-orthogonality graph.
* `IsEuclideanRootSystem.not_isProdIrreducible_of_not_connected`: a root system with a
  disconnected non-orthogonality graph is a product of two nonempty root systems.
* `IsEuclideanRootSystem.isProdIrreducible_iff` (LMFDB `lattice.root_lattice`): a root system is
  irreducible for the product exactly when its root pairing is irreducible.

## References

* N. Bourbaki, *Lie Groups and Lie Algebras, Chapters 4-6*, Ch. VI, §1, no. 2.
* J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*, §10.4.
-/

open Module Set WithLp EuclideanRootSystem

open SimpleGraph (ConnectedComponent)

open Submodule (span subset_span)

open scoped RealInnerProductSpace

universe u

variable {E E₁ E₂ : Type u} [NormedAddCommGroup E] [NormedAddCommGroup E₁] [NormedAddCommGroup E₂]
  {Φ : Set E} {Φ₁ : Set E₁} {Φ₂ : Set E₂}

namespace EuclideanRootSystem

variable (Φ₁ Φ₂) in
/-- The **product** (LMFDB `lattice.root_lattice`) of root systems `Φ₁` in `E₁` and `Φ₂` in `E₂`:
the set `Φ₁ × {0} ∪ {0} × Φ₂` in the orthogonal sum `E₁ ⊕ E₂`, the `L²` product
`WithLp 2 (E₁ × E₂)`. -/
def prod : Set (WithLp 2 (E₁ × E₂)) :=
  (fun x ↦ toLp 2 (x, 0)) '' Φ₁ ∪ (fun y ↦ toLp 2 (0, y)) '' Φ₂

lemma mem_prod {z : WithLp 2 (E₁ × E₂)} :
    z ∈ prod Φ₁ Φ₂ ↔ (ofLp z).1 ∈ Φ₁ ∧ (ofLp z).2 = 0 ∨ (ofLp z).1 = 0 ∧ (ofLp z).2 ∈ Φ₂ := by
  refine ⟨?_, ?_⟩
  · rintro (⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩)
    · exact .inl ⟨hx, rfl⟩
    · exact .inr ⟨rfl, hy⟩
  · rintro (⟨hx, hy⟩ | ⟨hx, hy⟩)
    · exact .inl ⟨_, hx, by rw [← hy]⟩
    · exact .inr ⟨_, hy, by rw [← hx]⟩

end EuclideanRootSystem

variable [InnerProductSpace ℝ E] [InnerProductSpace ℝ E₁] [InnerProductSpace ℝ E₂]

namespace EuclideanRootSystem

variable (Φ) in
/-- A root system is **irreducible** (for the product, LMFDB `lattice.root_lattice`) when it is
nonempty and not isomorphic to the product of two nonempty root systems. -/
def IsProdIrreducible : Prop :=
  Φ.Nonempty ∧ ∀ (F₁ F₂ : Type u) [NormedAddCommGroup F₁] [InnerProductSpace ℝ F₁]
    [NormedAddCommGroup F₂] [InnerProductSpace ℝ F₂] (Φ₁ : Set F₁) (Φ₂ : Set F₂),
    IsEuclideanRootSystem Φ₁ → IsEuclideanRootSystem Φ₂ → Φ₁.Nonempty → Φ₂.Nonempty →
      ¬Isomorphic Φ (prod Φ₁ Φ₂)

lemma prod_eq_image : prod Φ₁ Φ₂ = (WithLp.linearEquiv 2 ℝ (E₁ × E₂)).symm ''
    (LinearMap.inl ℝ E₁ E₂ '' Φ₁ ∪ LinearMap.inr ℝ E₁ E₂ '' Φ₂) := by
  rw [image_union, image_image, image_image]
  rfl

end EuclideanRootSystem

namespace IsEuclideanRootSystem

/-- **The product of two root systems is a root system** (LMFDB `lattice.root_lattice`). -/
lemma prod (h₁ : IsEuclideanRootSystem Φ₁) (h₂ : IsEuclideanRootSystem Φ₂) :
    IsEuclideanRootSystem (EuclideanRootSystem.prod Φ₁ Φ₂) where
  finite := (h₁.finite.image _).union (h₂.finite.image _)
  zero_notMem h0 := by
    rcases mem_prod.mp h0 with ⟨hx, -⟩ | ⟨-, hy⟩
    · exact h₁.zero_notMem hx
    · exact h₂.zero_notMem hy
  span_eq_top := by
    rw [prod_eq_image, ← LinearEquiv.coe_toLinearMap, Submodule.span_image, Submodule.span_union,
      Submodule.span_image, Submodule.span_image, h₁.span_eq_top, h₂.span_eq_top,
      Submodule.map_top, Submodule.map_top, LinearMap.sup_range_inl_inr, Submodule.map_top,
      LinearEquiv.range]
  eq_or_eq_neg_of_smul_mem := by
    rintro _ (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩) c hc <;>
      rcases mem_prod.mp hc with ⟨hc₁, hc₂⟩ | ⟨hc₁, hc₂⟩
    · rcases h₁.eq_or_eq_neg_of_smul_mem a ha c (by simpa using hc₁) with hca | hca
      · exact .inl (by rw [← toLp_smul, Prod.smul_mk, hca, smul_zero])
      · exact .inr (by rw [← toLp_smul, Prod.smul_mk, hca, smul_zero, ← toLp_neg, Prod.neg_mk,
          neg_zero])
    · exact (h₂.zero_notMem (by simpa using hc₂)).elim
    · exact (h₁.zero_notMem (by simpa using hc₁)).elim
    · rcases h₂.eq_or_eq_neg_of_smul_mem a ha c (by simpa using hc₂) with hca | hca
      · exact .inl (by rw [← toLp_smul, Prod.smul_mk, hca, smul_zero])
      · exact .inr (by rw [← toLp_smul, Prod.smul_mk, hca, smul_zero, ← toLp_neg, Prod.neg_mk,
          neg_zero])
  exists_int_eq := by
    rintro _ (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩) _ (⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩)
    · simpa using h₁.exists_int_eq a ha b hb
    · exact ⟨0, by simp⟩
    · exact ⟨0, by simp⟩
    · simpa using h₂.exists_int_eq a ha b hb
  sub_smul_mem := by
    rintro _ (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩) _ (⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩)
    · refine .inl ⟨_, h₁.sub_smul_mem a ha b hb, ?_⟩
      simp only [prod_inner_apply, inner_zero_left, add_zero, ← toLp_smul, ← toLp_sub,
        Prod.smul_mk, Prod.mk_sub_mk, smul_zero, sub_zero]
    · exact .inr ⟨b, hb, by simp⟩
    · exact .inl ⟨b, hb, by simp⟩
    · refine .inr ⟨_, h₂.sub_smul_mem a ha b hb, ?_⟩
      simp only [prod_inner_apply, inner_zero_left, zero_add, ← toLp_smul, ← toLp_sub,
        Prod.smul_mk, Prod.mk_sub_mk, smul_zero, sub_zero]

/-- **Roots closed under their own reflections form a root system in their span.** -/
lemma restrict (h : IsEuclideanRootSystem Φ) {S : Set E} (hS : S ⊆ Φ)
    (hrefl : ∀ α ∈ S, ∀ β ∈ S, β - (2 * ⟪α, β⟫ / ⟪α, α⟫) • α ∈ S) :
    IsEuclideanRootSystem ((↑) ⁻¹' S : Set (span ℝ S)) where
  finite := (h.finite.subset hS).preimage Subtype.val_injective.injOn
  zero_notMem h0 := h.zero_notMem (hS h0)
  span_eq_top := Submodule.span_span_coe_preimage
  eq_or_eq_neg_of_smul_mem α hα c hcα := by
    rcases h.eq_or_eq_neg_of_smul_mem α (hS hα) c (hS hcα) with hc | hc
    · exact .inl (Subtype.ext hc)
    · exact .inr (Subtype.ext hc)
  exists_int_eq α hα β hβ := h.exists_int_eq α (hS hα) β (hS hβ)
  sub_smul_mem α hα β hβ := hrefl α hα β hβ

/-- **A product of two nonempty root systems has a disconnected non-orthogonality graph**: its two
factors are orthogonal. -/
lemma not_connected_prod (h₁ : IsEuclideanRootSystem Φ₁) (h₂ : IsEuclideanRootSystem Φ₂)
    (hΦ₁ : Φ₁.Nonempty) (hΦ₂ : Φ₂.Nonempty) :
    ¬(h₁.prod h₂).toRootPairing.nonorthogonalGraph.Connected := by
  intro hc
  rcases hΦ₁ with ⟨a, ha⟩
  rcases hΦ₂ with ⟨b, hb⟩
  rcases hc.preconnected ⟨toLp 2 (a, 0), .inl ⟨a, ha, rfl⟩⟩ ⟨toLp 2 (0, b), .inr ⟨b, hb, rfl⟩⟩
    with ⟨p⟩
  rcases p.exists_boundary_dart {z | (ofLp (z : WithLp 2 (E₁ × E₂))).2 = 0} rfl (h₂.ne_zero hb)
    with ⟨d, -, hd₁, hd₂⟩
  simp only [mem_ofPred_eq] at hd₁ hd₂
  have hs₁ : (ofLp (d.snd : WithLp 2 (E₁ × E₂))).1 = 0 := by
    rcases mem_prod.mp d.snd.2 with ⟨-, h0⟩ | ⟨h0, -⟩
    · exact absurd h0 hd₂
    · exact h0
  have hin : ⟪(d.fst : WithLp 2 (E₁ × E₂)), d.snd⟫ = 0 := by
    rw [prod_inner_apply, hs₁, hd₁, inner_zero_right, inner_zero_left, add_zero]
  have hin' : ⟪(d.snd : WithLp 2 (E₁ × E₂)), d.fst⟫ = 0 := (real_inner_comm _ _).trans hin
  refine ((h₁.prod h₂).toRootPairing.nonorthogonalGraph_adj.mp d.adj).2 ⟨?_, ?_⟩ <;>
    rw [toRootPairing_pairing] <;> simp only [hin, hin', mul_zero, zero_div]

variable (h : IsEuclideanRootSystem Φ)

lemma connected_iff_of_isomorphic {Φ' : Set E₁} (h' : IsEuclideanRootSystem Φ')
    (hiso : Isomorphic Φ Φ') : h.toRootPairing.nonorthogonalGraph.Connected ↔
      h'.toRootPairing.nonorthogonalGraph.Connected := by
  rcases (h.isomorphic_iff h').mp hiso with ⟨e⟩
  exact e.nonorthogonalGraphIso.connected_iff

/-- **A root system with a disconnected non-orthogonality graph is a product**: the roots of one
connected component and the other roots are orthogonal root systems in complementary spans. -/
lemma not_isProdIrreducible_of_not_connected (hΦ : ¬h.toRootPairing.nonorthogonalGraph.Connected) :
    ¬IsProdIrreducible Φ := by
  rintro ⟨⟨α₀, hα₀⟩, hirr⟩
  have : Nonempty Φ := ⟨⟨α₀, hα₀⟩⟩
  rcases not_forall.mp fun hpre ↦ hΦ ⟨hpre⟩ with ⟨u, hu⟩
  rcases not_forall.mp hu with ⟨v, huv⟩
  let C : h.toRootPairing.Component := h.toRootPairing.componentOf u
  let S : Set E := (↑) '' {i : Φ | h.toRootPairing.componentOf i = C}
  let T : Set E := (↑) '' {i : Φ | h.toRootPairing.componentOf i ≠ C}
  have hSΦ : S ⊆ Φ := Subtype.coe_image_subset Φ _
  have hTΦ : T ⊆ Φ := Subtype.coe_image_subset Φ _
  have hperm (i j : Φ) : (j : E) - (2 * ⟪(i : E), j⟫ / ⟪(i : E), i⟫) • (i : E) =
      h.toRootPairing.reflectionPerm i j := by
    rw [← toRootPairing_root h (h.toRootPairing.reflectionPerm i j),
      RootPairing.root_reflectionPerm, toRootPairing_reflection_apply, toRootPairing_root]
  have hreflS : ∀ α ∈ S, ∀ β ∈ S, β - (2 * ⟪α, β⟫ / ⟪α, α⟫) • α ∈ S := by
    rintro _ ⟨i, -, rfl⟩ _ ⟨j, hj, rfl⟩
    rw [hperm i j]
    exact ⟨_, (RootPairing.componentOf_reflectionPerm i j).trans hj, rfl⟩
  have hreflT : ∀ α ∈ T, ∀ β ∈ T, β - (2 * ⟪α, β⟫ / ⟪α, α⟫) • α ∈ T := by
    rintro _ ⟨i, -, rfl⟩ _ ⟨j, hj, rfl⟩
    rw [hperm i j]
    exact ⟨_, (RootPairing.componentOf_reflectionPerm i j).trans_ne hj, rfl⟩
  have hST : ∀ α ∈ S, ∀ β ∈ T, ⟪α, β⟫ = 0 := by
    rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩
    have hpair : h.toRootPairing.pairing j i = 0 :=
      (RootPairing.isOrthogonal_of_componentOf_ne (hi.trans_ne (Ne.symm hj))).2
    rw [toRootPairing_pairing, div_eq_zero_iff, mul_eq_zero] at hpair
    rcases hpair with (h2 | hin) | hii
    · exact absurd h2 two_ne_zero
    · exact hin
    · exact absurd hii (inner_self_ne_zero.mpr (h.ne_zero i.2))
  have hunion : S ∪ T = Φ := by
    refine Subset.antisymm (union_subset hSΦ hTΦ) fun x hx ↦ ?_
    by_cases hxC : h.toRootPairing.componentOf ⟨x, hx⟩ = C
    · exact .inl ⟨⟨x, hx⟩, hxC, rfl⟩
    · exact .inr ⟨⟨x, hx⟩, hxC, rfl⟩
  have hcompl : IsCompl (span ℝ S) (span ℝ T) :=
    ⟨(Submodule.isOrtho_span.mpr fun α hα β hβ ↦ hST α hα β hβ).disjoint,
      codisjoint_iff.mpr <| by rw [← Submodule.span_union, hunion, h.span_eq_top]⟩
  have hvC : h.toRootPairing.componentOf v ≠ C :=
    fun hvC ↦ huv (ConnectedComponent.exact hvC.symm)
  let g : WithLp 2 (span ℝ S × span ℝ T) ≃ₗ[ℝ] E :=
    (WithLp.linearEquiv 2 ℝ _).trans (Submodule.prodEquivOfIsCompl _ _ hcompl)
  have hg₁ (x : span ℝ S) : g (toLp 2 (x, 0)) = x := by
    simp [g]
  have hg₂ (y : span ℝ T) : g (toLp 2 (0, y)) = y := by
    simp [g]
  refine hirr (span ℝ S) (span ℝ T) ((↑) ⁻¹' S) ((↑) ⁻¹' T) (h.restrict hSΦ hreflS)
    (h.restrict hTΦ hreflT) ⟨⟨u, subset_span ⟨u, rfl, rfl⟩⟩, u, rfl, rfl⟩
    ⟨⟨v, subset_span ⟨v, hvC, rfl⟩⟩, v, hvC, rfl⟩ (Isomorphic.symm ⟨g, ?_⟩)
  refine Subset.antisymm ?_ fun x hx ↦ ?_
  · rintro _ ⟨_, ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩, rfl⟩
    · rw [hg₁]
      exact hSΦ hx
    · rw [hg₂]
      exact hTΦ hy
  · rw [← hunion] at hx
    rcases hx with hxS | hxT
    · exact ⟨toLp 2 (⟨x, subset_span hxS⟩, 0), .inl ⟨_, hxS, rfl⟩, hg₁ _⟩
    · exact ⟨toLp 2 (0, ⟨x, subset_span hxT⟩), .inr ⟨_, hxT, rfl⟩, hg₂ _⟩

/-- **A root system is irreducible for the product exactly when its root pairing is irreducible**
(Mathlib's `RootPairing.IsIrreducible`). -/
lemma isProdIrreducible_iff : IsProdIrreducible Φ ↔ h.toRootPairing.IsIrreducible := by
  rw [RootPairing.isIrreducible_iff_connected_nonorthogonalGraph]
  refine ⟨fun hΦ ↦ by_contra fun hnc ↦ h.not_isProdIrreducible_of_not_connected hnc hΦ,
    fun hc ↦ ⟨?_, fun F₁ F₂ _ _ _ _ Φ₁ Φ₂ h₁ h₂ hΦ₁ hΦ₂ hiso ↦ ?_⟩⟩
  · rcases hc.nonempty with ⟨α⟩
    exact ⟨α, α.2⟩
  · exact h₁.not_connected_prod h₂ hΦ₁ hΦ₂ ((h.connected_iff_of_isomorphic (h₁.prod h₂) hiso).mp hc)

end IsEuclideanRootSystem
