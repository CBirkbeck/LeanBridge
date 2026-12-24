import LeanBridge.ForMathlib.NumberTheory.NumberField.WeilHeightLineBundle
import TauCeti.AlgebraicGeometry.Cohomology.Proper.Basic
import TauCeti.AlgebraicGeometry.LineBundle.GlobalGeneration.Pullback
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.GeneratingSections
import TauCeti.AlgebraicGeometry.ProjectiveBundle.VeryAmple

/-!
# Weil heights attached to globally generated line bundles

Let `V` be a scheme proper over a number field `K`, and `L` an invertible sheaf on `V`. The global
sections of `L` are its zeroth cohomology `H⁰(V, L)`, a finite-dimensional vector space over `K`.
When `L` is globally generated, a basis `s` of `H⁰(V, L)` has no common zero, and gives the morphism
of the complete linear system of `L` to projective space, which is the embedding `ι` of the LMFDB
knowl `nf.weil_height` when `L` is very ample. The Weil height of a `K`-rational point is then
`h_L(P) = h([s₀(P):…:sₙ(P)])`; any other family of sections spanning `H⁰(V, L)` gives it up to a
bounded function.

The products of bases of `H⁰(V, L)` and `H⁰(V, L')` are sections of `L ⊗ L'` without common zero,
whose heights are `h_L + h_{L'}`, so `h_L + h_{L'} ≤ h_{L ⊗ L'} + O(1)`. The products need not span
`H⁰(V, L ⊗ L')`, and the reverse inequality, hence the linearity `h_{L ⊗ L'} = h_L + h_{L'} + O(1)`
of the knowl, needs a form of the Nullstellensatz for the ring of sections of `L ⊗ L'`, which is not
available here.

## Main definitions

* `AlgebraicGeometry.Scheme.Hom.lineBundleHeight` (LMFDB `nf.weil_height`): the Weil height `h_L(P)`
  attached to a globally generated invertible sheaf `L`.
* `AlgebraicGeometry.Scheme.Modules.globalSectionsBaseLinearEquivOfIso`: the `K`-linear isomorphism
  of global sections given by an isomorphism of sheaves of modules.

## Main results

* `AlgebraicGeometry.Scheme.finrank_globalSections_eq`: the global sections of a sheaf of modules
  and its zeroth cohomology have the same dimension.
* `AlgebraicGeometry.Scheme.iSup_nonvanishingLocus_eq_top_of_span_eq_top`: a family spanning the
  global sections of a globally generated invertible sheaf has no common zero.
* `AlgebraicGeometry.Scheme.isGloballyGenerated_of_isRelativelyVeryAmple`: a very ample invertible
  sheaf over an affine scheme, such as the spectrum of `K`, is globally generated, so that `h_L` is
  defined for it.
* `AlgebraicGeometry.Scheme.exists_abs_sectionsHeight_sub_lineBundleHeight_le`: any family spanning
  `H⁰(V, L)` gives the height `h_L` up to a bounded function.
* `AlgebraicGeometry.Scheme.exists_abs_lineBundleHeight_sub_le_of_iso`: isomorphic invertible
  sheaves have the same height `h_L` up to a bounded function.
* `AlgebraicGeometry.Scheme.exists_lineBundleHeight_add_le`: `h_L + h_{L'} ≤ h_{L ⊗ L'} + O(1)`.

## References

* M. Hindry and J. H. Silverman, *Diophantine Geometry: An Introduction*, Graduate Texts in
  Mathematics 201, Springer (2000), §B.3.
-/

open CategoryTheory Limits MonoidalCategory TauCeti AlgebraicGeometry Scheme ProjectiveBundles

universe u

namespace AlgebraicGeometry.Scheme

variable {K : Type u} [Field K] {V : Scheme.{u}} [V.Over (Spec (.of K))] {ι : Type*}
  (P : Spec (.of K) ⟶ V) (L L' : InvertibleSheaf V) (hL : L.IsGloballyGenerated)
  (hL' : L'.IsGloballyGenerated)

variable [IsProper (V ↘ Spec (.of K))] in
instance (M : V.Modules) [M.IsFinitePresentation] : Module.Finite K Γ(M, ⊤) := by
  have : Module.Finite K (Modules.Cohomology M 0) := Modules.finite_cohomology_of_isProper K M 0
  exact .equiv (Modules.cohomologyZeroBaseLinearEquiv K V M)

/-- The global sections of a sheaf of modules `M` on a scheme over `K` and its zeroth cohomology
`H⁰(V, M)` have the same dimension over `K`. -/
lemma finrank_globalSections_eq (M : V.Modules) :
    Module.finrank K Γ(M, ⊤) = Module.finrank K (Modules.Cohomology M 0) :=
  (Modules.cohomologyZeroBaseLinearEquiv K V M).finrank_eq.symm

/-- A family of global sections spanning them over `K` spans them over the global functions. -/
lemma span_globalSections_eq_top {M : V.Modules} {s : ι → Γ(M, ⊤)}
    (hs : Submodule.span K (Set.range s) = ⊤) : Submodule.span Γ(V, ⊤) (Set.range s) = ⊤ := by
  refine Submodule.eq_top_iff'.mpr fun t ↦ ?_
  have ht : t ∈ Submodule.span K (Set.range s) := hs ▸ Submodule.mem_top
  induction ht using Submodule.span_induction with
  | mem t ht => exact Submodule.subset_span ht
  | zero => exact zero_mem _
  | add a b _ _ ha hb => exact add_mem ha hb
  | smul c a _ ha => exact Submodule.smul_mem _ (Modules.baseRingToGlobalSections K V c) ha

/-- An isomorphism of sheaves of modules on a scheme over `K` gives a `K`-linear isomorphism of
their global sections. -/
@[simps]
noncomputable def Modules.globalSectionsBaseLinearEquivOfIso {M N : V.Modules} (e : M ≅ N) :
    Γ(M, ⊤) ≃ₗ[K] Γ(N, ⊤) where
  toFun := e.hom.app ⊤
  invFun := e.inv.app ⊤
  map_add' := map_add _
  map_smul' c := e.hom.app_smul (Modules.baseRingToGlobalSections K V c)
  left_inv := e.modules_hom_inv_id_app_apply ⊤
  right_inv := e.modules_inv_hom_id_app_apply ⊤

/-- A family spanning the global sections of a globally generated invertible sheaf over `K` has no
common zero. -/
lemma iSup_nonvanishingLocus_eq_top_of_span_eq_top {s : ι → Γ(L.obj, ⊤)} (h : L.IsGloballyGenerated)
    (hs : Submodule.span K (Set.range s) = ⊤) : ⨆ i, L.obj.nonvanishingLocus (s i) = ⊤ :=
  (Modules.iSup_nonvanishingLocus_eq_of_span_eq_top s (span_globalSections_eq_top hs)).trans
    (InvertibleSheaf.isGloballyGenerated_iff_iSup_nonvanishingLocus_eq_top.mp h)

/-- The tensor product of two globally generated invertible sheaves is globally generated. -/
lemma isGloballyGenerated_tensorObj (h : L.IsGloballyGenerated) (h' : L'.IsGloballyGenerated) :
    (L ⊗ L').IsGloballyGenerated := by
  intro x
  rcases h x with ⟨s, hs⟩
  rcases h' x with ⟨t, ht⟩
  exact ⟨Modules.tmulRight L.obj t s, (Modules.nonvanishingLocus_tmulRight s t).ge ⟨hs, ht⟩⟩

/-- An invertible sheaf that is relatively very ample over an affine scheme `S` is globally
generated: it is the pullback of `𝒪(1)` along an immersion into a projective bundle `P(E)`, and
`𝒪(1)` is generated by the global sections of `E`. -/
lemma isGloballyGenerated_of_isRelativelyVeryAmple {S : Scheme.{u}} [IsAffine S] {f : V ⟶ S}
    (h : IsRelativelyVeryAmple f L) : L.IsGloballyGenerated := by
  rcases h with ⟨E, _, i, -, -, ⟨e⟩⟩
  have hσ : Epi (E.freeHomEquiv.symm fun t : Γ(E, ⊤) ↦ E.sectionsEquivTop.symm t) :=
    Modules.epi_freeHomEquiv_symm_of_span_eq_top E id (V := fun _ : Unit ↦ ⊤)
      (fun _ ↦ isAffineOpen_top S) iSup_const fun _ ↦
        Submodule.eq_top_iff'.mpr fun t ↦ Submodule.subset_span ⟨t, by simp⟩
  let F : SheafOfModules S.ringCatSheaf ⥤ SheafOfModules (projectiveBundle S E).ringCatSheaf :=
    Modules.pullback (projectiveBundle.projection S E)
  have : PreservesColimitsOfSize.{u, u} F :=
    (Modules.pullbackPushforwardAdjunction _).leftAdjoint_preservesColimits
  have : Epi (C := SheafOfModules (projectiveBundle S E).ringCatSheaf)
      (projectiveBundle.universalQuotient S E) :=
    projectiveBundle.epi_universalQuotient S E
  have hO : (projectiveBundle.twistingSheaf S E 1).IsGloballyGenerated :=
    InvertibleSheaf.isGloballyGenerated_iff_nonempty_generatingSections.mpr
      ⟨((⟨_, _, hσ⟩ : E.GeneratingSections).map F (Modules.pullbackObjUnitIso _).symm).ofEpi
        (projectiveBundle.universalQuotient S E)⟩
  exact (InvertibleSheaf.isGloballyGenerated_iff_of_iso e).mp (hO.pullback i)

variable [NumberField K] [IsProper (V ↘ Spec (.of K))] in
/-- The Weil height `h_L(P) = h([s₀(P):…:sₙ(P)])` of a `K`-point `P` of a scheme `V` proper over a
number field `K`, attached to a globally generated invertible sheaf `L` on `V`, where `s` is a basis
of `H⁰(V, L)` (LMFDB `nf.weil_height`). The basis gives the morphism of the complete linear system
of `L`, which is the knowl's embedding `ι` when `L` is very ample. -/
noncomputable def Hom.lineBundleHeight : ℝ :=
  P.sectionsHeight L (Module.finBasis K Γ(L.obj, ⊤))
    (iSup_nonvanishingLocus_eq_top_of_span_eq_top L hL (Module.finBasis K Γ(L.obj, ⊤)).span_eq)

variable [NumberField K] [IsProper (V ↘ Spec (.of K))] [Finite ι] in
/-- **The Weil height of a line bundle does not depend on the basis**: any family of sections
spanning `H⁰(V, L)` gives the height `h_L` up to a bounded function on the `K`-rational points
(LMFDB `nf.weil_height`). -/
lemma exists_abs_sectionsHeight_sub_lineBundleHeight_le {s : ι → Γ(L.obj, ⊤)}
    (hs : Submodule.span K (Set.range s) = ⊤) : ∃ C, ∀ P : Spec (.of K) ⟶ V,
      P ≫ V ↘ Spec (.of K) = 𝟙 _ →
        |P.sectionsHeight L s (iSup_nonvanishingLocus_eq_top_of_span_eq_top L hL hs) -
          P.lineBundleHeight L hL| ≤ C :=
  exists_abs_sectionsHeight_sub_le L _ _ _ (hs.trans (Module.finBasis K Γ(L.obj, ⊤)).span_eq.symm)

variable [NumberField K] [IsProper (V ↘ Spec (.of K))] in
/-- **Isomorphic invertible sheaves have the same Weil height**, up to a bounded function on the
`K`-rational points: `h_L` depends only on the class of `L` (LMFDB `nf.weil_height`). -/
lemma exists_abs_lineBundleHeight_sub_le_of_iso (e : L.obj ≅ L'.obj) : ∃ C, ∀ P : Spec (.of K) ⟶ V,
    P ≫ V ↘ Spec (.of K) = 𝟙 _ → |P.lineBundleHeight L' hL' - P.lineBundleHeight L hL| ≤ C := by
  let b : Module.Basis (Fin (Module.finrank K Γ(L.obj, ⊤))) K Γ(L.obj, ⊤) := Module.finBasis K _
  rcases exists_abs_sectionsHeight_sub_lineBundleHeight_le L' hL'
    (b.map (Modules.globalSectionsBaseLinearEquivOfIso e)).span_eq with ⟨C, hC⟩
  refine ⟨C, fun P hP ↦ ?_⟩
  rw [abs_sub_comm, Hom.lineBundleHeight, ← P.sectionsHeight_eq_of_iso L L' b _ e _
    (b.map_apply (Modules.globalSectionsBaseLinearEquivOfIso e))]
  exact hC P hP

variable [NumberField K] [IsProper (V ↘ Spec (.of K))] in
/-- **Half of the linearity of the Weil height**: `h_L + h_{L'} ≤ h_{L ⊗ L'} + O(1)` on the
`K`-rational points, for globally generated `L` and `L'` (LMFDB `nf.weil_height`). -/
lemma exists_lineBundleHeight_add_le : ∃ C, ∀ P : Spec (.of K) ⟶ V, P ≫ V ↘ Spec (.of K) = 𝟙 _ →
    P.lineBundleHeight L hL + P.lineBundleHeight L' hL' ≤
      P.lineBundleHeight (L ⊗ L') (isGloballyGenerated_tensorObj L L' hL hL') + C := by
  have hb : ⨆ i, L.obj.nonvanishingLocus (Module.finBasis K Γ(L.obj, ⊤) i) = ⊤ :=
    iSup_nonvanishingLocus_eq_top_of_span_eq_top L hL (Module.finBasis K Γ(L.obj, ⊤)).span_eq
  have hb' : ⨆ j, L'.obj.nonvanishingLocus (Module.finBasis K Γ(L'.obj, ⊤) j) = ⊤ :=
    iSup_nonvanishingLocus_eq_top_of_span_eq_top L' hL' (Module.finBasis K Γ(L'.obj, ⊤)).span_eq
  rcases exists_sectionsHeight_le_add (L ⊗ L') (Module.finBasis K Γ((L ⊗ L').obj, ⊤)) _
    (iSup_nonvanishingLocus_tensorSections_eq_top L L' _ hb hb')
    (le_top.trans_eq (Module.finBasis K Γ((L ⊗ L').obj, ⊤)).span_eq.symm) with ⟨C, hC⟩
  exact ⟨C, fun P hP ↦ (P.sectionsHeight_tensorSections L L' _ hb _ hb' _).symm.trans_le (hC P hP)⟩

end AlgebraicGeometry.Scheme
