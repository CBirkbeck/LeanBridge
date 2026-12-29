import LeanBridge.ForMathlib.NumberTheory.NumberField.WeilHeightMachine
import TauCeti.AlgebraicGeometry.LineBundle.Monoidal
import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveMap.HomogeneousCoordinates

/-!
# Heights given by sections of line bundles

Let `L` be an invertible sheaf on a scheme `V`, and `s = (s₀, …, sₙ)` a finite family of global
sections of `L` without common zero. A `K`-point `P` of `V`, for a field `K`, has homogeneous
coordinates `[s₀(P):…:sₙ(P)]`: in a trivialisation of the pullback of `L` to `P`, each section takes
a value in `K`, and another trivialisation multiplies all values by the same nonzero factor. This
point is the image `ι(P)` of `P` under the morphism `ι` to projective space given by `s` (Tau Ceti's
`InvertibleSheaf.projectiveMap`): the homogeneous coordinates of `ι(P)` for the coordinate sections
of `𝒪(1)` are those of `P` for `s`, and two `K`-points over the same point of the base have the same
image exactly when they have the same point `[s₀(P):…:sₙ(P)]`, which hence determines `P` when `ι`
is an embedding. Over a number field `K` this gives the height `h_s(P) = h([s₀(P):…:sₙ(P)])`, which
is the height `h_L(P) = h(ι(P))` of the LMFDB knowl `nf.weil_height` when `L` is very ample and `s`
is a basis of its global sections, giving the embedding `ι` of `V` into projective space.

At a `K`-rational point, the values of sections are `K`-linear in the section, so the family `s'` of
linear combinations `s'_j = ∑ A_{ji} s_i` gives the height `h_{s'} ≤ h_s + O(1)`, and two families
spanning the same space of sections give heights differing by a bounded function. The products
`s_i ⊗ t_j` of the sections of two invertible sheaves give the Segre map, so their heights add
exactly: `h_{s ⊗ t} = h_s + h_t`.

## Main definitions

* `AlgebraicGeometry.Scheme.Hom.homogeneousCoord`: the value `t(P) ∈ K` of a global section `t` at a
  `K`-point `P`, in a trivialisation chosen once for all sections.
* `AlgebraicGeometry.Scheme.Hom.sectionsPoint`: the point `[s₀(P):…:sₙ(P)]`.
* `AlgebraicGeometry.Scheme.Hom.sectionsHeight` (LMFDB `nf.weil_height`): the height
  `h_s(P) = h([s₀(P):…:sₙ(P)])`.
* `AlgebraicGeometry.Scheme.tensorSections`: the products `s_i ⊗ t_j` of two families of sections.

## Main results

* `AlgebraicGeometry.Scheme.Hom.sectionsPoint_eq_mk`: any homogeneous coordinates of `P` with
  respect to `s` give the point `[s₀(P):…:sₙ(P)]`, which hence does not depend on the
  trivialisation.
* `AlgebraicGeometry.Scheme.Hom.isHomogeneousCoordinates_comp_projectiveMap_iff`: the homogeneous
  coordinates of the image `ι(P)` of `P` under the morphism to projective space given by the
  sections are those of `P`, so that `ι(P) = [s₀(P):…:sₙ(P)]`.
* `AlgebraicGeometry.Scheme.Hom.comp_projectiveMap_eq_iff`: two `K`-points have the same image
  `ι(P) = ι(Q)` under the morphism to projective space given by the sections exactly when
  `[s₀(P):…:sₙ(P)] = [s₀(Q):…:sₙ(Q)]`.
* `AlgebraicGeometry.Scheme.Hom.eq_of_sectionsPoint_eq`: when this morphism is a monomorphism, the
  point `[s₀(P):…:sₙ(P)]` determines `P`.
* `AlgebraicGeometry.Scheme.Hom.sectionsHeight_le_add`: `h_{s'} ≤ h_s + log |ι| + h(A) [K : ℚ]⁻¹`
  when `s'_j = ∑ A_{ji} s_i`.
* `AlgebraicGeometry.Scheme.exists_sectionsHeight_le_add`: `h_{s'} ≤ h_s + O(1)` when the sections
  `s'` lie in the span of the sections `s`.
* `AlgebraicGeometry.Scheme.exists_abs_sectionsHeight_sub_le`: two families with the same span give
  heights differing by a bounded function.
* `AlgebraicGeometry.Scheme.Hom.sectionsPoint_tensorSections`: the products of two families of
  sections give the Segre map.
* `AlgebraicGeometry.Scheme.Hom.sectionsHeight_tensorSections`: `h_{s ⊗ t} = h_s + h_t`.
* `AlgebraicGeometry.Scheme.Hom.sectionsHeight_eq_of_iso`: an isomorphism of invertible sheaves
  carries families of sections to families with the same height.

## References

* M. Hindry and J. H. Silverman, *Diophantine Geometry: An Introduction*, Graduate Texts in
  Mathematics 201, Springer (2000), §B.2–§B.3.
-/

open CategoryTheory MonoidalCategory Projectivization TauCeti AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme

variable {K : Type u} [Field K] {V : Scheme.{u}} {ι ι' κ : Type*} (P : Spec (.of K) ⟶ V)
  (L L' : InvertibleSheaf V) (s : ι → Γ(L.obj, ⊤)) (hs : ⨆ i, L.obj.nonvanishingLocus (s i) = ⊤)

/-- The products `s_i ⊗ t_j` of a family `s` of global sections of `L` and a family `t` of global
sections of `L'`, global sections of `L ⊗ L'` indexed by the pairs `(i, j)`. -/
noncomputable def tensorSections (t : κ → Γ(L'.obj, ⊤)) : ι × κ → Γ((L ⊗ L').obj, ⊤) :=
  fun p ↦ Modules.tmulRight L.obj (t p.2) (s p.1)

/-- The products of two families of sections vanish together exactly where one of the two families
vanishes. -/
lemma iSup_nonvanishingLocus_tensorSections (t : κ → Γ(L'.obj, ⊤)) :
    ⨆ p, (L ⊗ L').obj.nonvanishingLocus (tensorSections L L' s t p) =
      (⨆ i, L.obj.nonvanishingLocus (s i)) ⊓ ⨆ j, L'.obj.nonvanishingLocus (t j) := by
  rw [iSup_inf_iSup]
  exact iSup_congr fun p ↦ Modules.nonvanishingLocus_tmulRight (s p.1) (t p.2)

/-- The products of two families of sections without common zero have no common zero. -/
lemma iSup_nonvanishingLocus_tensorSections_eq_top (h : ⨆ i, L.obj.nonvanishingLocus (s i) = ⊤)
    {t : κ → Γ(L'.obj, ⊤)} (ht : ⨆ j, L'.obj.nonvanishingLocus (t j) = ⊤) :
    ⨆ p, (L ⊗ L').obj.nonvanishingLocus (tensorSections L L' s t p) = ⊤ := by
  rw [iSup_nonvanishingLocus_tensorSections, h, ht, top_inf_eq]

namespace Hom

/-- The homogeneous coordinate `t(P) ∈ K` of a `K`-point `P` of `V` given by a global section `t` of
`L`: the value of `t` at `P` in a trivialisation of the pullback of `L` to `P` chosen once for all
sections, so that only the values of several sections together are meaningful, up to a common
nonzero factor. -/
noncomputable def homogeneousCoord (t : Γ(L.obj, ⊤)) : K :=
  (ΓSpecIso (.of K)).hom ((P.exists_isHomogeneousCoordinates_of_isLocalRing L id).choose t)

/-- The values at `P` of a family `s` of global sections of `L` are homogeneous coordinates of `P`
with respect to `s`. -/
lemma isHomogeneousCoordinates_homogeneousCoord : P.IsHomogeneousCoordinates L.obj s fun i ↦
    (ΓSpecIso (.of K)).inv (P.homogeneousCoord L (s i)) := by
  simp only [homogeneousCoord, Iso.hom_inv_id_apply]
  exact (P.exists_isHomogeneousCoordinates_of_isLocalRing L id).choose_spec.comp_sections s

/-- Taking values at `P` lifts the pullback of global sections of `L` along `P`. -/
lemma isSectionLift_homogeneousCoord : P.IsSectionLift L.obj (𝟙_ (Spec (.of K)).Modules) fun t ↦
    (ΓSpecIso (.of K)).inv (P.homogeneousCoord L t) := by
  rcases P.isHomogeneousCoordinates_homogeneousCoord L fun t ↦ t with ⟨Φ, hΦ, hv⟩
  exact (funext hv : Φ = _) ▸ hΦ

/-- Taking values at a point is additive. -/
lemma homogeneousCoord_add (t t' : Γ(L.obj, ⊤)) :
    P.homogeneousCoord L (t + t') = P.homogeneousCoord L t + P.homogeneousCoord L t' := by
  have h : (ΓSpecIso (.of K)).inv (P.homogeneousCoord L (t + t')) =
      (ΓSpecIso (.of K)).inv (P.homogeneousCoord L t) +
        (ΓSpecIso (.of K)).inv (P.homogeneousCoord L t') :=
    (P.isSectionLift_homogeneousCoord L).map_add t t'
  simpa using congrArg (ΓSpecIso (.of K)).hom h

variable [V.Over (Spec (.of K))] in
/-- At a `K`-rational point `P`, the global function of `V` given by an element `c` of `K` pulls
back to the function `c` on the spectrum of `K`. -/
lemma appTop_baseRingToGlobalSections_of_comp_eq_id (hP : P ≫ V ↘ Spec (.of K) = 𝟙 _) (c : K) :
    P.appTop (Modules.baseRingToGlobalSections K V c) = (ΓSpecIso (.of K)).inv c := by
  rw [Modules.baseRingToGlobalSections_apply, ← CommRingCat.comp_apply, ← comp_appTop, hP,
    id_appTop, CommRingCat.id_apply]

variable [V.Over (Spec (.of K))] in
/-- Taking values at a `K`-rational point is `K`-linear. -/
lemma homogeneousCoord_smul (hP : P ≫ V ↘ Spec (.of K) = 𝟙 _) (c : K) (t : Γ(L.obj, ⊤)) :
    P.homogeneousCoord L (c • t) = c * P.homogeneousCoord L t := by
  have h : (ΓSpecIso (.of K)).inv (P.homogeneousCoord L (c • t)) =
      (ΓSpecIso (.of K)).inv c * (ΓSpecIso (.of K)).inv (P.homogeneousCoord L t) :=
    P.appTop_baseRingToGlobalSections_of_comp_eq_id hP c ▸
      (P.isSectionLift_homogeneousCoord L).map_smul_eq_mul
        (Modules.baseRingToGlobalSections K V c) t
  simpa using congrArg (ΓSpecIso (.of K)).hom h

/-- Any homogeneous coordinates of `P` with respect to `s` are the values of `s` at `P` times a
common factor. -/
lemma exists_smul_homogeneousCoord_eq {v : ι → K}
    (hv : P.IsHomogeneousCoordinates L.obj s fun i ↦ (ΓSpecIso (.of K)).inv (v i)) :
    ∃ c : K, c • (P.homogeneousCoord L ∘ s) = v := by
  rcases (P.isHomogeneousCoordinates_homogeneousCoord L s).exists_units_eq_mul hv with ⟨c, hc⟩
  refine ⟨(ΓSpecIso (.of K)).hom c, funext fun i ↦ ?_⟩
  simpa using (congrArg (ΓSpecIso (.of K)).hom (hc i)).symm

/-- Nonzero multiples of the values at `P` of a family `s` of global sections are homogeneous
coordinates of `P` with respect to `s`. -/
lemma isHomogeneousCoordinates_of_smul_eq {a : K} {v : ι → K} (hv₀ : v ≠ 0)
    (hv : a • (P.homogeneousCoord L ∘ s) = v) :
    P.IsHomogeneousCoordinates L.obj s fun i ↦ (ΓSpecIso (.of K)).inv (v i) := by
  subst hv
  simpa using (P.isHomogeneousCoordinates_homogeneousCoord L s).units_mul
    ((Units.mk0 a (left_ne_zero_of_smul hv₀)).map (ΓSpecIso (.of K)).inv.hom.toMonoidHom)

/-- Sections without common zero do not all vanish at a point. -/
lemma homogeneousCoord_comp_ne_zero (h : ⨆ i, L.obj.nonvanishingLocus (s i) = ⊤) :
    P.homogeneousCoord L ∘ s ≠ 0 := by
  rcases (P.isHomogeneousCoordinates_homogeneousCoord L s).exists_isUnit_of_isLocalRing h with
    ⟨i, hi⟩
  have hu : IsUnit (P.homogeneousCoord L (s i)) := by
    simpa using hi.map (ΓSpecIso (.of K)).hom.hom
  exact Function.ne_iff.mpr ⟨i, hu.ne_zero⟩

/-- The point `[s₀(P):…:sₙ(P)]` of projective space given by the values at a `K`-point `P` of a
family `s` of global sections of `L` without common zero (LMFDB `nf.weil_height`). -/
noncomputable def sectionsPoint : Projectivization K (ι → K) :=
  Projectivization.mk K (P.homogeneousCoord L ∘ s) (P.homogeneousCoord_comp_ne_zero L s hs)

/-- Any nonzero homogeneous coordinates of `P` with respect to `s` give the point `[s₀(P):…:sₙ(P)]`,
which hence does not depend on the trivialisation used to define it. -/
lemma sectionsPoint_eq_mk {v : ι → K}
    (hv : P.IsHomogeneousCoordinates L.obj s fun i ↦ (ΓSpecIso (.of K)).inv (v i)) (hv₀ : v ≠ 0) :
    P.sectionsPoint L s hs = Projectivization.mk K v hv₀ := by
  rcases P.exists_smul_homogeneousCoord_eq L s hv with ⟨c, rfl⟩
  exact (mk_eq_mk_iff' K _ _ _ hv₀).mpr ⟨c⁻¹, inv_smul_smul₀ (left_ne_zero_of_smul hv₀) _⟩

/-- The sections `t_i = e(s_i)` carried by an isomorphism `e` of invertible sheaves give the same
point `[t₀(P):…:tₙ(P)] = [s₀(P):…:sₙ(P)]`. -/
lemma sectionsPoint_eq_of_iso (e : L.obj ≅ L'.obj) {t : ι → Γ(L'.obj, ⊤)}
    (ht : ⨆ i, L'.obj.nonvanishingLocus (t i) = ⊤) (h : ∀ i, t i = e.hom.app ⊤ (s i)) :
    P.sectionsPoint L' t ht = P.sectionsPoint L s hs := by
  refine P.sectionsPoint_eq_mk L' t ht ?_ (P.homogeneousCoord_comp_ne_zero L s hs)
  rcases (funext h : t = fun i ↦ e.hom.app ⊤ (s i)) with rfl
  exact (isHomogeneousCoordinates_iso_hom_app_iff e).mpr
    (P.isHomogeneousCoordinates_homogeneousCoord L s)

/-- **The homogeneous coordinates of `ι(x)` are those of `x`**: for the morphism `ι` to projective
space given by a family `t` of global sections of `L` without common zero (Tau Ceti's
`InvertibleSheaf.projectiveMap`), a vector of functions on `T` is a vector of homogeneous
coordinates of the image `ι(x)` of a `T`-point `x` for the coordinate sections of `𝒪(1)` exactly
when it is one of `x` for `t`. So the image `ι(P)` of a `K`-point `P` is the point `[t₀(P):…:tₙ(P)]`
(LMFDB `nf.weil_height`). -/
lemma isHomogeneousCoordinates_comp_projectiveMap_iff {T : Scheme.{u}} {R I : Type u} [CommRing R]
    (c : R →+* Γ(V, ⊤)) {t : I → Γ(L.obj, ⊤)} (ht : ⨆ i, L.obj.nonvanishingLocus (t i) = ⊤)
    (x : T ⟶ V) (v : I → Γ(T, ⊤)) : (x ≫ L.projectiveMap t c ht).IsHomogeneousCoordinates _
      (Proj.polynomialCoordinateSection ⊤) v ↔ x.IsHomogeneousCoordinates L.obj t v := by
  have hX : (fun y ↦ (L.projectiveMapPullbackTwistingSheafIso t c ht).hom.app ⊤
      ((L.projectiveMap t c ht).pullbackSectionsLE _ ⊤ ⊤ (L.projectiveMap t c ht).preimage_top.ge
        y)) ∘ Proj.polynomialCoordinateSection ⊤ = t :=
    funext fun j ↦ (L.projectiveMapPullbackTwistingSheafIso_hom_coordinate t c ht ⊤ _ j).trans
      (by simp)
  rw [← ((L.projectiveMap t c ht).isSectionLift_of_iso
    (L.projectiveMapPullbackTwistingSheafIso t c ht)).isHomogeneousCoordinates_comp_iff, hX]

/-- Two `K`-points with the same image under the morphism `ι` to projective space given by a family
`t` of global sections of `L` without common zero (Tau Ceti's `InvertibleSheaf.projectiveMap`) have
the same point `[t₀(P):…:tₙ(P)]` (LMFDB `nf.weil_height`). -/
lemma sectionsPoint_eq_of_comp_projectiveMap_eq {R I : Type u} [CommRing R] (c : R →+* Γ(V, ⊤))
    {t : I → Γ(L.obj, ⊤)} (ht : ⨆ i, L.obj.nonvanishingLocus (t i) = ⊤) {Q : Spec (.of K) ⟶ V}
    (h : P ≫ L.projectiveMap t c ht = Q ≫ L.projectiveMap t c ht) :
    P.sectionsPoint L t ht = Q.sectionsPoint L t ht := by
  have hQ : Q.IsHomogeneousCoordinates L.obj t fun i ↦
      (ΓSpecIso (.of K)).inv (P.homogeneousCoord L (t i)) := by
    rw [← isHomogeneousCoordinates_comp_projectiveMap_iff L c ht, ← h,
      isHomogeneousCoordinates_comp_projectiveMap_iff]
    exact P.isHomogeneousCoordinates_homogeneousCoord L t
  exact (Q.sectionsPoint_eq_mk L t ht hQ (P.homogeneousCoord_comp_ne_zero L t ht)).symm

/-- **The point `[t₀(P):…:tₙ(P)]` is the image `ι(P)`**: two `K`-points `P` and `Q` over the same
point of the base have the same image under the morphism `ι` to projective space given by a family
`t` of global sections of `L` without common zero exactly when they have the same point
`[t₀(P):…:tₙ(P)] = [t₀(Q):…:tₙ(Q)]` (LMFDB `nf.weil_height`). For `K`-rational points of a scheme
over `K`, the condition on the base holds with `c = Modules.baseRingToGlobalSections K V` by
`appTop_baseRingToGlobalSections_of_comp_eq_id`. -/
lemma comp_projectiveMap_eq_iff {R I : Type u} [CommRing R] (c : R →+* Γ(V, ⊤))
    {t : I → Γ(L.obj, ⊤)} (ht : ⨆ i, L.obj.nonvanishingLocus (t i) = ⊤) {Q : Spec (.of K) ⟶ V}
    (hc : P.appTop.hom.comp c = Q.appTop.hom.comp c) :
    P ≫ L.projectiveMap t c ht = Q ≫ L.projectiveMap t c ht ↔
      P.sectionsPoint L t ht = Q.sectionsPoint L t ht := by
  refine ⟨P.sectionsPoint_eq_of_comp_projectiveMap_eq L c ht, fun h ↦ ?_⟩
  rcases (mk_eq_mk_iff' K _ _ _ (Q.homogeneousCoord_comp_ne_zero L t ht)).mp h with ⟨_, ha⟩
  exact L.comp_projectiveMap_eq_of_isHomogeneousCoordinates c ht hc
    (P.isHomogeneousCoordinates_homogeneousCoord L t)
    (Q.isHomogeneousCoordinates_of_smul_eq L t (P.homogeneousCoord_comp_ne_zero L t ht) ha)

/-- **The values of sections separate the `K`-points of a projective embedding**: if the morphism
`ι` to projective space given by `t` is a monomorphism, two `K`-points over the same point of the
base with the same point `[t₀(P):…:tₙ(P)] = [t₀(Q):…:tₙ(Q)]` are equal (LMFDB `nf.weil_height`). -/
lemma eq_of_sectionsPoint_eq {R I : Type u} [CommRing R] (c : R →+* Γ(V, ⊤)) {t : I → Γ(L.obj, ⊤)}
    (ht : ⨆ i, L.obj.nonvanishingLocus (t i) = ⊤) [Mono (L.projectiveMap t c ht)]
    {Q : Spec (.of K) ⟶ V} (hc : P.appTop.hom.comp c = Q.appTop.hom.comp c)
    (h : P.sectionsPoint L t ht = Q.sectionsPoint L t ht) : P = Q :=
  (cancel_mono _).1 ((P.comp_projectiveMap_eq_iff L c ht hc).2 h)

variable [V.Over (Spec (.of K))] in
/-- Taking values at a `K`-rational point, as a `K`-linear map. -/
@[simps]
noncomputable def homogeneousCoordLinearMap (hP : P ≫ V ↘ Spec (.of K) = 𝟙 _) :
    Γ(L.obj, ⊤) →ₗ[K] K where
  toFun := P.homogeneousCoord L
  map_add' := P.homogeneousCoord_add L
  map_smul' := P.homogeneousCoord_smul L hP

variable [V.Over (Spec (.of K))] [Fintype ι] in
/-- The value of a linear combination of sections at a `K`-rational point. -/
lemma homogeneousCoord_sum_smul (hP : P ≫ V ↘ Spec (.of K) = 𝟙 _) (a : ι → K) :
    P.homogeneousCoord L (∑ i, a i • s i) = ∑ i, a i * P.homogeneousCoord L (s i) := by
  have h : P.homogeneousCoordLinearMap L hP (∑ i, a i • s i) =
      ∑ i, P.homogeneousCoordLinearMap L hP (a i • s i) :=
    map_sum _ _ _
  simpa only [map_smul, smul_eq_mul, homogeneousCoordLinearMap_apply] using h

/-- The point given by the products `s_i ⊗ t_j` of two families of sections is the image under the
Segre map of the points given by `s` and by `t` (LMFDB `nf.weil_height`). -/
lemma sectionsPoint_tensorSections (t : κ → Γ(L'.obj, ⊤))
    (ht : ⨆ j, L'.obj.nonvanishingLocus (t j) = ⊤)
    (hst : ⨆ p, (L ⊗ L').obj.nonvanishingLocus (tensorSections L L' s t p) = ⊤) :
    P.sectionsPoint (L ⊗ L') (tensorSections L L' s t) hst =
      segre (P.sectionsPoint L s hs) (P.sectionsPoint L' t ht) := by
  have h : P.IsHomogeneousCoordinates (L ⊗ L').obj (tensorSections L L' s t) fun p ↦
      (ΓSpecIso (.of K)).inv (P.homogeneousCoord L (s p.1) * P.homogeneousCoord L' (t p.2)) := by
    simp only [map_mul]
    exact (P.isHomogeneousCoordinates_homogeneousCoord L s).tensorObj
      (P.isHomogeneousCoordinates_homogeneousCoord L' t)
  rw [sectionsPoint_eq_mk P _ _ hst h, sectionsPoint, sectionsPoint, segre_mk]
  rfl

variable [NumberField K] [Finite ι] in
/-- The height `h_s(P) = h([s₀(P):…:sₙ(P)])` of a `K`-point `P` of `V` given by a finite family `s`
of global sections of `L` without common zero, `h` being the absolute logarithmic Weil height (LMFDB
`nf.weil_height`). When `L` is very ample and `s` is a basis of its global sections, this is the
knowl's `h_L(P) = h(ι(P))`. -/
noncomputable def sectionsHeight : ℝ :=
  (P.sectionsPoint L s hs).absLogHeight

variable [NumberField K] [V.Over (Spec (.of K))] [Fintype ι] [DecidableEq ι] [Finite ι'] in
/-- If the sections `s'_j = ∑ A_{ji} s_i` are linear combinations of the sections `s`, then
`h_{s'}(P) ≤ h_s(P) + log |ι| + h(A) [K : ℚ]⁻¹` at every `K`-rational point `P` (LMFDB
`nf.weil_height`). -/
lemma sectionsHeight_le_add {s' : ι' → Γ(L.obj, ⊤)} (hs' : ⨆ j, L.obj.nonvanishingLocus (s' j) = ⊤)
    (A : Matrix ι' ι K) (hA : ∀ j, s' j = ∑ i, A j i • s i) (hP : P ≫ V ↘ Spec (.of K) = 𝟙 _) :
    P.sectionsHeight L s' hs' ≤ P.sectionsHeight L s hs + linearMapHeightBound A.toLin' := by
  have h : P.homogeneousCoord L ∘ s' = A.toLin' (P.homogeneousCoord L ∘ s) := by
    funext j
    rw [Function.comp_apply, hA j, P.homogeneousCoord_sum_smul L s hP]
    rfl
  simpa [sectionsHeight, sectionsPoint, h] using absLogHeight_mk_apply_le A.toLin'
    (P.homogeneousCoord_comp_ne_zero L s hs) (h ▸ P.homogeneousCoord_comp_ne_zero L s' hs')

variable [NumberField K] [Finite ι] [Finite κ] in
/-- **The heights given by products of sections add**: `h_{s ⊗ t}(P) = h_s(P) + h_t(P)`, through the
Segre map (LMFDB `nf.weil_height`). -/
lemma sectionsHeight_tensorSections (t : κ → Γ(L'.obj, ⊤))
    (ht : ⨆ j, L'.obj.nonvanishingLocus (t j) = ⊤)
    (hst : ⨆ p, (L ⊗ L').obj.nonvanishingLocus (tensorSections L L' s t p) = ⊤) :
    P.sectionsHeight (L ⊗ L') (tensorSections L L' s t) hst = P.sectionsHeight L s hs +
      P.sectionsHeight L' t ht :=
  (congrArg absLogHeight (P.sectionsPoint_tensorSections L L' s hs t ht hst)).trans
    (absLogHeight_segre _ _)

variable [NumberField K] [Finite ι] in
/-- The sections `t_i = e(s_i)` carried by an isomorphism `e` of invertible sheaves give the same
height: `h_t(P) = h_s(P)` (LMFDB `nf.weil_height`). -/
lemma sectionsHeight_eq_of_iso (e : L.obj ≅ L'.obj) {t : ι → Γ(L'.obj, ⊤)}
    (ht : ⨆ i, L'.obj.nonvanishingLocus (t i) = ⊤) (h : ∀ i, t i = e.hom.app ⊤ (s i)) :
    P.sectionsHeight L' t ht = P.sectionsHeight L s hs :=
  congrArg absLogHeight (P.sectionsPoint_eq_of_iso L L' s hs e ht h)

end Hom

variable [NumberField K] [V.Over (Spec (.of K))] [Finite ι] [Finite ι'] in
/-- If the sections `s'` lie in the span of the sections `s`, then `h_{s'} ≤ h_s + O(1)` on the
`K`-rational points of `V` (LMFDB `nf.weil_height`). -/
lemma exists_sectionsHeight_le_add {s' : ι' → Γ(L.obj, ⊤)}
    (hs' : ⨆ j, L.obj.nonvanishingLocus (s' j) = ⊤)
    (h : Submodule.span K (Set.range s') ≤ Submodule.span K (Set.range s)) : ∃ C,
      ∀ P : Spec (.of K) ⟶ V, P ≫ V ↘ Spec (.of K) = 𝟙 _ → P.sectionsHeight L s' hs' ≤
        P.sectionsHeight L s hs + C := by
  cases nonempty_fintype ι
  classical
  have hA (j : ι') : ∃ a : ι → K, ∑ i, a i • s i = s' j :=
    (Submodule.mem_span_range_iff_exists_fun K).mp (h (Submodule.subset_span ⟨j, rfl⟩))
  choose A hA using hA
  exact ⟨_, fun P hP ↦ P.sectionsHeight_le_add L s hs hs' (.of A) (fun j ↦ (hA j).symm) hP⟩

variable [NumberField K] [V.Over (Spec (.of K))] [Finite ι] [Finite ι'] in
/-- **Two families of sections with the same span give heights differing by a bounded function** on
the `K`-rational points of `V`; in particular, the height given by a basis of the global sections
does not depend on the basis (LMFDB `nf.weil_height`). -/
lemma exists_abs_sectionsHeight_sub_le {s' : ι' → Γ(L.obj, ⊤)}
    (hs' : ⨆ j, L.obj.nonvanishingLocus (s' j) = ⊤)
    (h : Submodule.span K (Set.range s') = Submodule.span K (Set.range s)) : ∃ C,
      ∀ P : Spec (.of K) ⟶ V, P ≫ V ↘ Spec (.of K) = 𝟙 _ →
        |P.sectionsHeight L s' hs' - P.sectionsHeight L s hs| ≤ C := by
  rcases exists_sectionsHeight_le_add L s hs hs' h.le with ⟨C₁, hC₁⟩
  rcases exists_sectionsHeight_le_add L s' hs' hs h.ge with ⟨C₂, hC₂⟩
  refine ⟨max C₁ C₂, fun P hP ↦ abs_sub_le_iff.mpr ⟨?_, ?_⟩⟩
  · linarith [hC₁ P hP, le_max_left C₁ C₂]
  · linarith [hC₂ P hP, le_max_right C₁ C₂]

end AlgebraicGeometry.Scheme
