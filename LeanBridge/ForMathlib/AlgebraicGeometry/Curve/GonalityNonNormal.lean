import LeanBridge.ForMathlib.AlgebraicGeometry.Curve.FiniteSetAffineOpen
import LeanBridge.ForMathlib.AlgebraicGeometry.Curve.GonalityBaseChange

/-!
# Every integral curve has a dominant morphism to the projective line

Every integral curve `X` over a field `k`, an integral separated scheme of finite type and dimension
one over `k`, normal or not, has a dominant `k`-morphism `X ⟶ ℙ¹_k`. So the gonality of `X`
(LMFDB `ag.gonality`), the minimal degree of a dominant `k`-morphism `X ⟶ ℙ¹_k`, exists and is
positive, and so does the geometric gonality of an algebraic curve (LMFDB `ag.gonality_geom`), that
of its base change `X_k̄` to an algebraic closure, which is at most the gonality.

The local rings of `X` are valuation rings outside finitely many closed points. On an affine open
set with coordinate ring `A`, a finitely generated domain over `k`, some `c ≠ 0` in `A` multiplies
the integral closure of `A` into `A`, so the local rings at the points where `c` does not vanish are
integrally closed noetherian local domains of dimension at most one, hence valuation rings; the
other points form a closed set without the generic point, hence a finite one. These finitely many
points lie in one affine open set `U` (`AlgebraicGeometry.Scheme.exists_isAffineOpen_forall_mem`),
and a function `t ∈ Γ(X, U)` transcendental over `k` gives a morphism `U ⟶ 𝔸¹_k ⊆ ℙ¹_k`. The
valuative criterion of properness extends it at the points outside `U`, by Tau Ceti's
`AlgebraicGeometry.Scheme.exists_partialMap_of_valuationRing`, the step that
`AlgebraicGeometry.Scheme.RationalMap.domain_ofFunctionField_eq_top` takes at every point when all
the local rings are valuation rings. The result is a dominant `k`-morphism `X ⟶ ℙ¹_k` that pulls
back the rational function `X₁ / X₀` to `t`.

## Main definitions

* `AlgebraicGeometry.Scheme.projectiveLineAlgHom`: the `k`-algebra map `k(ℙ¹_k) → F` sending the
  rational function `X₁ / X₀` to a transcendental element of a field `F` over `k`.
* `AlgebraicGeometry.Scheme.toProjectiveLineOfSection`: the dominant `k`-morphism `X ⟶ ℙ¹_k` of a
  transcendental function on an open set outside which the local rings are valuation rings.

## Main results

* `AlgebraicGeometry.Scheme.RationalMap.mem_domain_ofFunctionField_of_valuationRing`: a rational
  map to a universally closed scheme is defined at every point whose local ring is a valuation
  ring.
* `AlgebraicGeometry.Scheme.exists_isAffineOpen_forall_notMem_valuationRing`: the local rings of an
  integral curve are valuation rings outside a nonempty affine open set.
* `AlgebraicGeometry.Scheme.exists_isDominant_toProjectiveLine`: every integral curve has a
  dominant morphism to the projective line.
* `AlgebraicGeometry.Scheme.isLeast_morphismGonality` and
  `AlgebraicGeometry.Scheme.morphismGonality_pos_of_topologicalKrullDim_eq_one` (LMFDB
  `ag.gonality`): the gonality of every integral curve is the minimal degree of a dominant morphism
  to the projective line, and it is positive.
* `AlgebraicGeometry.Scheme.geometricMorphismGonality_le_morphismGonality_of_isAlgebraicCurveOver`
  (LMFDB `ag.gonality`): the geometric gonality of every algebraic curve is at most its gonality.
* `AlgebraicGeometry.Scheme.isLeast_geometricMorphismGonality` and
  `AlgebraicGeometry.Scheme.geometricMorphismGonality_pos` (LMFDB `ag.gonality_geom`): the
  geometric gonality of every algebraic curve is the minimal degree of a dominant morphism from its
  base change to the projective line, and it is positive.

## References

* R. Hartshorne, *Algebraic Geometry*, GTM 52, Springer, 1977, Theorems I.3.9A and I.6.2A,
  Proposition I.6.8, Theorem II.4.7 and Section II.6.
-/

open CategoryTheory TauCeti AlgebraicGeometry projectiveLine

open scoped IntermediateField

universe u

namespace AlgebraicGeometry.Scheme

variable {K : Type u} [Field K] {X : Scheme.{u}} [X.Over (Spec (.of K))] {F : Type*} [Field F]
  [Algebra K F] {τ : F} (hτ : Transcendental K τ)

variable (K) in
lemma fromSpec_isAffineOpen_image_awayι_top : (isAffineOpen_image_awayι_top K 0).fromSpec =
    Spec.map (CommRingCat.ofHom (chartSectionsEquiv K 0).symm.toRingHom) ≫
      polynomialChartι K 0 := by
  have h : Spec.map ((awayι K 0).appIso ⊤).hom ≫ (isAffineOpen_image_awayι_top K 0).fromSpec =
      Spec.map (ΓSpecIso _).inv ≫ awayι K 0 := by
    rw [(awayι K 0).appIso_hom' ⊤, IsAffineOpen.SpecMap_appLE_fromSpec _ _ (isAffineOpen_top _),
      IsAffineOpen.fromSpec_top, isoSpec_Spec_inv]
  rw [← cancel_epi (Spec.map ((awayι K 0).appIso ⊤).hom), h, polynomialChartι_def,
    ← Spec.map_comp_assoc, ← Spec.map_comp_assoc]
  congr 2
  ext a
  simp [chartSectionsEquiv, Iso.commRingCatIsoToRingEquiv]

variable (K) in
lemma SpecMap_aeval_projectiveLineCoordinate_polynomialChartι :
    Spec.map (CommRingCat.ofHom (Polynomial.aeval (projectiveLineCoordinate K)).toRingHom) ≫
      polynomialChartι K 0 = (projectiveLine K).fromSpecStalk
        (genericPoint (projectiveLine K)) := by
  have hη : genericPoint (projectiveLine K) ∈ awayι K 0 ''ᵁ ⊤ :=
    ((genericPoint_spec _).mem_open_set_iff (awayι K 0 ''ᵁ ⊤).isOpen).mpr
      (by simp [Set.range_nonempty])
  rw [← (isAffineOpen_image_awayι_top K 0).fromSpecStalk_eq_fromSpecStalk hη,
    IsAffineOpen.fromSpecStalk, fromSpec_isAffineOpen_image_awayι_top, ← Spec.map_comp_assoc]
  congr 2
  refine CommRingCat.hom_ext (RingHom.ext fun p ↦ (functionFieldEquiv K).injective ?_)
  simp [projectiveLineCoordinate, Polynomial.aeval_algEquiv]

variable (K) in
/-- The `K`-algebra map `K(ℙ¹_K) → F` that sends the rational function `X₁ / X₀` of the projective
line to an element `τ` of a field `F` over `K`, transcendental over `K`. -/
noncomputable def projectiveLineAlgHom : (projectiveLine K).functionField →ₐ[K] F :=
  (K⟮τ⟯.val.comp (RatFunc.algEquivOfTranscendental τ hτ).toAlgHom).comp
    (functionFieldEquiv K).toAlgHom

@[simp]
lemma projectiveLineAlgHom_projectiveLineCoordinate :
    projectiveLineAlgHom K hτ (projectiveLineCoordinate K) = τ := by
  simp [projectiveLineAlgHom, projectiveLineCoordinate]

section IsIntegral

variable [IsIntegral X] {U : X.Opens} [Nonempty U]
  (hV : ∀ x ∉ U, ValuationRing (X.presheaf.stalk x)) {t : Γ(X, U)}
  (ht : Transcendental K (X.germToFunctionField U t))

/-- **A rational map is defined where the local ring is a valuation ring**: the rational map from
an integral scheme `X` to a scheme `Y` universally closed and locally of finite type over `S` given
by a morphism from the spectrum of the function field of `X` is defined at every point of `X` whose
local ring is a valuation ring. It is the step that Tau Ceti's
`AlgebraicGeometry.Scheme.RationalMap.domain_ofFunctionField_eq_top` takes at every point, through
`AlgebraicGeometry.Scheme.exists_partialMap_of_valuationRing`. -/
lemma RationalMap.mem_domain_ofFunctionField_of_valuationRing {Y S : Scheme.{u}} [X.Over S]
    [Y.Over S] [UniversallyClosed (Y ↘ S)] [LocallyOfFiniteType (Y ↘ S)]
    (φ : Spec X.functionField ⟶ Y) (hφ : φ ≫ Y ↘ S = X.fromSpecStalk _ ≫ X ↘ S) {x : X}
    (hx : ValuationRing (X.presheaf.stalk x)) :
    x ∈ (ofFunctionField (X ↘ S) (Y ↘ S) φ hφ).domain := by
  rcases exists_partialMap_of_valuationRing (X ↘ S) (Y ↘ S) φ hφ x with ⟨g, hg, -, hφg⟩
  refine RationalMap.mem_domain.mpr ⟨g, hg, RationalMap.eq_of_fromFunctionField_eq _ _ ?_⟩
  rw [fromFunctionField_ofFunctionField, fromFunctionField_toRationalMap, hφg]

variable (K) in
lemma exists_genericPoint_mem_forall_valuationRing [LocallyOfFiniteType (X ↘ Spec (.of K))]
    (hX : topologicalKrullDim X ≤ 1) :
    ∃ W : X.Opens, genericPoint X ∈ W ∧ ∀ x ∈ W, ValuationRing (X.presheaf.stalk x) := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of K))
  rcases X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (genericPoint X))
    isOpen_univ with ⟨_, ⟨U, hU, rfl⟩, hηU, -⟩
  have : Nonempty U := ⟨⟨genericPoint X, hηU⟩⟩
  let _ : Algebra K Γ(X, U) :=
    ((ΓSpecIso (.of K)).inv ≫ (X ↘ Spec (.of K)).appLE ⊤ U le_top).hom.toAlgebra
  have : Algebra.FiniteType K Γ(X, U) :=
    (X ↘ Spec (.of K)).finiteType_ΓSpecIso_inv_comp_appLE hU
  have : IsFractionRing Γ(X, U) X.functionField :=
    functionField_isFractionRing_of_isAffineOpen X U hU
  rcases IsFractionRing.exists_mul_mem_of_isIntegral K (A := Γ(X, U)) (F := X.functionField) with
    ⟨c, hc, hcz⟩
  refine ⟨X.basicOpen c, (X.mem_basicOpen c _ hηU).mpr ?_, fun x hx ↦ ?_⟩
  · exact ((map_ne_zero_iff _ (X.germToFunctionField_injective U)).mpr hc).isUnit
  have hxU : x ∈ U := X.basicOpen_le c hx
  let x' : U := ⟨x, hxU⟩
  let _ : Algebra Γ(X, U) (X.presheaf.stalk x') := X.presheaf.algebra_section_stalk x'
  have : IsLocalization.AtPrime (X.presheaf.stalk x') (hU.primeIdealOf x').asIdeal :=
    hU.isLocalization_stalk x'
  have : IsScalarTower Γ(X, U) (X.presheaf.stalk x') X.functionField :=
    functionField_isScalarTower X U x'
  have hinj : Function.Injective (algebraMap Γ(X, U) X.functionField) :=
    IsFractionRing.injective _ _
  have : IsIntegrallyClosed (X.presheaf.stalk x) := by
    refine (isIntegrallyClosed_iff X.functionField).mpr fun {z} hz ↦ ?_
    rcases hz.exists_multiple_integral_of_isLocalization (hU.primeIdealOf x').asIdeal.primeCompl z
      with ⟨s, hs⟩
    rcases hcz _ hs with ⟨a, ha⟩
    have hcs : IsUnit (algebraMap Γ(X, U) (X.presheaf.stalk x') (c * s)) := by
      rw [map_mul]
      exact ((X.mem_basicOpen c x hxU).mp hx).mul (IsLocalization.map_units _ s)
    have hcs0 : algebraMap Γ(X, U) X.functionField (c * s) ≠ 0 :=
      (map_ne_zero_iff _ hinj).mpr (mul_ne_zero hc fun h₀ ↦ s.2 (h₀ ▸ zero_mem _))
    refine ⟨algebraMap Γ(X, U) _ a * ↑hcs.unit⁻¹, ?_⟩
    rw [map_mul, ← IsScalarTower.algebraMap_apply, ha, map_units_inv, IsUnit.unit_spec,
      ← IsScalarTower.algebraMap_apply, Submonoid.smul_def, Algebra.smul_def]
    field_simp
    rw [map_mul]
    ring1
  have hdim : ringKrullDim (X.presheaf.stalk x) ≤ 1 := by
    rw [ringKrullDim_stalk_eq_coheight]
    exact (coheight_le_topologicalKrullDim x).trans hX
  have : Ring.KrullDimLE 1 (X.presheaf.stalk x) := Ring.krullDimLE_iff.mpr (by exact_mod_cast hdim)
  have : IsPrincipalIdealRing (X.presheaf.stalk x) := .of_krullDimLE_one
  infer_instance

variable (K) in
/-- **The local rings of a curve are valuation rings outside an affine open set**: for an integral
separated scheme `X` of finite type and dimension one over `K`, there is a nonempty affine open set
of `X` outside which the local rings of `X` are valuation rings. -/
lemma exists_isAffineOpen_forall_notMem_valuationRing [LocallyOfFiniteType (X ↘ Spec (.of K))]
    [QuasiCompact (X ↘ Spec (.of K))] [IsSeparated (X ↘ Spec (.of K))]
    (hX : topologicalKrullDim X = 1) :
    ∃ U : X.Opens, IsAffineOpen U ∧ Nonempty U ∧ ∀ x ∉ U, ValuationRing (X.presheaf.stalk x) := by
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace (X ↘ Spec (.of K))
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of K))
  have : IsNoetherian X := {}
  rcases exists_genericPoint_mem_forall_valuationRing K hX.le with ⟨W, hηW, hW⟩
  have hfin : ((W : Set X)ᶜ).Finite :=
    finite_of_isClosed_of_genericPoint_notMem hX W.isOpen.isClosed_compl (not_not_intro hηW)
  rcases ((W : Set X)ᶜ).eq_empty_or_nonempty with hZ | ⟨x₀, hx₀⟩
  · rcases X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (genericPoint X))
      isOpen_univ with ⟨_, ⟨U, hU, rfl⟩, hηU, -⟩
    exact ⟨U, hU, ⟨⟨_, hηU⟩⟩,
      fun x _ ↦ hW x (Set.eq_univ_iff_forall.mp (Set.compl_empty_iff.mp hZ) x)⟩
  rcases exists_isAffineOpen_forall_mem K hX hfin (not_not_intro hηW) with ⟨U, hU, hWU⟩
  exact ⟨U, hU, ⟨⟨x₀, hWU hx₀⟩⟩, fun x hx ↦ hW x (not_not.mp fun h ↦ hx (hWU h))⟩

lemma finiteDimensional_fieldRange_of_topologicalKrullDim_eq_one
    [LocallyOfFiniteType (X ↘ Spec (.of K))] (hX : topologicalKrullDim X = 1)
    (f : X ⟶ projectiveLine K) [f.IsOver (Spec (.of K))] [IsDominant f] :
    FiniteDimensional f.functionFieldMap.hom.fieldRange X.functionField :=
  (finiteDimensional_fieldRange_iff f).mpr <| ((isFunctionField_functionField_iff K).mpr hX)
    |>.finiteDimensional_adjoin (transcendental_functionFieldMap_projectiveLineCoordinate f)

lemma morphismGonality_eq_sInf [LocallyOfFiniteType (X ↘ Spec (.of K))]
    (hX : topologicalKrullDim X = 1) : X.morphismGonality K = sInf {n | ∃ (f : X ⟶ projectiveLine K)
      (_ : f.IsOver (Spec (.of K))) (_ : IsDominant f), f.functionFieldDegree = n} :=
  congrArg sInf <| Set.ext fun _ ↦ ⟨fun ⟨f, hf, hfd, _, hn⟩ ↦ ⟨f, hf, hfd, hn⟩,
    fun ⟨f, hf, hfd, hn⟩ ↦ ⟨f, hf, hfd,
      finiteDimensional_fieldRange_of_topologicalKrullDim_eq_one hX f, hn⟩⟩

lemma exists_transcendental_germToFunctionField (hU : IsAffineOpen U)
    (hF : IsFunctionField K X.functionField) :
    ∃ t : Γ(X, U), Transcendental K (X.germToFunctionField U t) := by
  have : IsFractionRing Γ(X, U) X.functionField :=
    functionField_isFractionRing_of_isAffineOpen X U hU
  rcases hF.exists_transcendental with ⟨τ, hτ⟩
  rcases IsFractionRing.div_surjective (A := Γ(X, U)) τ with ⟨a, b, -, rfl⟩
  by_contra! h
  refine hτ ?_
  rw [div_eq_mul_inv]
  exact (not_not.mp (h a)).mul (IsAlgebraic.inv_iff.mpr (not_not.mp (h b)))

lemma SpecMap_germToFunctionField_eval₂RingHom_polynomialChartι :
    Spec.map (X.germToFunctionField U) ≫ Spec.map (CommRingCat.ofHom (Polynomial.eval₂RingHom
      ((ΓSpecIso (.of K)).inv ≫ (X ↘ Spec (.of K)).appLE ⊤ U le_top).hom t)) ≫
        polynomialChartι K 0 = Spec.map (CommRingCat.ofHom (projectiveLineAlgHom K ht).toRingHom) ≫
          (projectiveLine K).fromSpecStalk (genericPoint (projectiveLine K)) := by
  rw [← SpecMap_aeval_projectiveLineCoordinate_polynomialChartι, ← Spec.map_comp_assoc,
    ← Spec.map_comp_assoc]
  congr 2
  refine CommRingCat.hom_ext (Polynomial.ringHom_ext (fun a ↦ ?_) ?_)
  · simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply,
      Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, AlgHom.toRingHom_eq_coe,
      AlgHom.coe_toRingHom, Polynomial.aeval_C, AlgHom.commutes]
    rw [algebraMap_functionField_eq_baseRingToFunctionField,
      baseRingToFunctionField_eq_comp_appLE K X U]
    rfl
  · simp

/-- The `K`-morphism `X ⟶ ℙ¹_K` given by a function `t` on a nonempty open set `U` of an integral
`K`-scheme `X`, transcendental over `K`, when the local rings of `X` at the points outside `U` are
valuation rings: the morphism `U ⟶ 𝔸¹_K ⊆ ℙ¹_K` given by `t`, extended to `X` by the valuative
criterion of properness. It is dominant and pulls back the rational function `X₁ / X₀` to `t`. -/
noncomputable def toProjectiveLineOfSection : X ⟶ projectiveLine K :=
  haveI : (projectiveLine K).IsSeparated := .of_isSeparated (projectiveLine K ↘ Spec (.of K))
  RationalMap.toHom (RationalMap.ofFunctionField (X ↘ Spec (.of K))
    (projectiveLine K ↘ Spec (.of K)) (Spec.map (CommRingCat.ofHom
      (projectiveLineAlgHom K ht).toRingHom) ≫ (projectiveLine K).fromSpecStalk _)
    (specMap_comp_fromSpecStalk_genericPoint_comp_over K _ (projectiveLineAlgHom K ht).commutes))
    (by
      refine eq_top_iff.mpr fun x _ ↦ ?_
      by_cases hx : x ∈ U
      · let g : X.PartialMap (projectiveLine K) :=
          ⟨U, U.isOpen.dense ⟨_, Scheme.genericPoint_mem U⟩, U.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
            (Polynomial.eval₂RingHom ((ΓSpecIso (.of K)).inv ≫
              (X ↘ Spec (.of K)).appLE ⊤ U le_top).hom t)) ≫ polynomialChartι K 0⟩
        refine RationalMap.mem_domain.mpr ⟨g, hx, RationalMap.eq_of_fromFunctionField_eq _ _ ?_⟩
        rw [RationalMap.fromFunctionField_toRationalMap,
          RationalMap.fromFunctionField_ofFunctionField]
        refine Eq.trans ?_ (SpecMap_germToFunctionField_eval₂RingHom_polynomialChartι ht)
        simp [g, PartialMap.fromSpecStalkOfMem]
      · exact RationalMap.mem_domain_ofFunctionField_of_valuationRing _ _ (hV x hx))

@[reassoc]
lemma fromSpecStalk_toProjectiveLineOfSection : X.fromSpecStalk (genericPoint X) ≫
    toProjectiveLineOfSection hV ht =
      Spec.map (CommRingCat.ofHom (projectiveLineAlgHom K ht).toRingHom) ≫
        (projectiveLine K).fromSpecStalk (genericPoint (projectiveLine K)) := by
  have : (projectiveLine K).IsSeparated := .of_isSeparated (projectiveLine K ↘ Spec (.of K))
  exact (RationalMap.fromSpecStalk_genericPoint_toHom _ _).trans
    (RationalMap.fromFunctionField_ofFunctionField _ _ _ _)

instance : (toProjectiveLineOfSection hV ht).IsOver (Spec (.of K)) := by
  rw [Hom.isOver_iff]
  refine ext_of_isDominant (ι := X.fromSpecStalk (genericPoint X)) ?_
  rw [fromSpecStalk_toProjectiveLineOfSection_assoc, ← Category.assoc]
  exact specMap_comp_fromSpecStalk_genericPoint_comp_over K _ (projectiveLineAlgHom K ht).commutes

instance : IsDominant (toProjectiveLineOfSection hV ht) :=
  Hom.isDominant_of_SpecMap_fromSpecStalk _ _ (fromSpecStalk_toProjectiveLineOfSection hV ht).symm

lemma functionFieldMap_toProjectiveLineOfSection :
    (toProjectiveLineOfSection hV ht).functionFieldMap (projectiveLineCoordinate K) =
      X.germToFunctionField U t := by
  rw [← (Hom.eq_functionFieldMap_iff _ _).mpr (fromSpecStalk_toProjectiveLineOfSection hV ht).symm]
  exact projectiveLineAlgHom_projectiveLineCoordinate ht

lemma functionFieldDegree_toProjectiveLineOfSection :
    (toProjectiveLineOfSection hV ht).functionFieldDegree =
      Module.finrank K⟮X.germToFunctionField U t⟯ X.functionField := by
  rw [functionFieldDegree_eq_finrank_adjoin, functionFieldMap_toProjectiveLineOfSection]

variable [LocallyOfFiniteType (X ↘ Spec (.of K))] [QuasiCompact (X ↘ Spec (.of K))]
  [IsSeparated (X ↘ Spec (.of K))]

variable (K) in
/-- **Every integral curve has a dominant morphism to the projective line**: an integral separated
scheme `X` of finite type and dimension one over `K`, normal or not, has a dominant `K`-morphism
`X ⟶ ℙ¹_K`. -/
lemma exists_isDominant_toProjectiveLine (hX : topologicalKrullDim X = 1) :
    ∃ (f : X ⟶ projectiveLine K) (_ : f.IsOver (Spec (.of K))), IsDominant f := by
  rcases exists_isAffineOpen_forall_notMem_valuationRing K hX with ⟨U, hU, _, hXU⟩
  rcases exists_transcendental_germToFunctionField hU ((isFunctionField_functionField_iff K).mpr hX)
    with ⟨t, ht⟩
  exact ⟨toProjectiveLineOfSection hXU ht, inferInstance, inferInstance⟩

variable (K) in
/-- **The gonality of an integral curve is the minimal degree of a dominant morphism to the
projective line** (LMFDB `ag.gonality`): for an integral separated scheme `X` of finite type and
dimension one over `K`, normal or not, some dominant `K`-morphism `X ⟶ ℙ¹_K` has degree the
gonality `X.morphismGonality K`, and every other has at least this degree. -/
lemma isLeast_morphismGonality (hX : topologicalKrullDim X = 1) : IsLeast
    {n | ∃ (f : X ⟶ projectiveLine K) (_ : f.IsOver (Spec (.of K))) (_ : IsDominant f),
      f.functionFieldDegree = n} (X.morphismGonality K) := by
  rw [morphismGonality_eq_sInf hX]
  rcases exists_isDominant_toProjectiveLine K hX with ⟨f, hf, hfd⟩
  exact ⟨Nat.sInf_mem ⟨_, f, hf, hfd, rfl⟩, fun _ hn ↦ Nat.sInf_le hn⟩

/-- **The gonality of an integral curve is positive** (LMFDB `ag.gonality`): for an integral
separated scheme `X` of finite type and dimension one over `K`, normal or not, the gonality is the
degree of a dominant `K`-morphism `X ⟶ ℙ¹_K`, a finite extension of function fields. -/
lemma morphismGonality_pos_of_topologicalKrullDim_eq_one (hX : topologicalKrullDim X = 1) :
    0 < X.morphismGonality K := by
  rcases (isLeast_morphismGonality K hX).1 with ⟨f, _, _, hn⟩
  have : FiniteDimensional f.functionFieldMap.hom.fieldRange X.functionField :=
    finiteDimensional_fieldRange_of_topologicalKrullDim_eq_one hX f
  exact hn ▸ Module.finrank_pos

end IsIntegral

variable [X.IsAlgebraicCurveOver K]

variable (K X) in
/-- **The geometric gonality is the minimal degree of a dominant morphism `X_K̄ ⟶ ℙ¹_K̄`** (LMFDB
`ag.gonality_geom`): for an algebraic curve `X` over `K`, normal or not, some dominant
`K̄`-morphism from the base change `X_K̄` of `X` to an algebraic closure `K̄` to `ℙ¹_K̄` has degree
the geometric gonality `X.geometricMorphismGonality K`, and every other has at least this degree. -/
lemma isLeast_geometricMorphismGonality : IsLeast
    {n | ∃ (f : (X.geometricBaseChange K).left ⟶ projectiveLine (AlgebraicClosure K))
      (_ : f.IsOver (Spec (.of (AlgebraicClosure K)))) (_ : IsDominant f),
        f.functionFieldDegree = n} (X.geometricMorphismGonality K) :=
  isLeast_morphismGonality (AlgebraicClosure K)
    (IsAlgebraicCurveOver.topologicalKrullDim_eq_one (AlgebraicClosure K))

/-- **The geometric gonality of an algebraic curve is positive** (LMFDB `ag.gonality_geom`). -/
lemma geometricMorphismGonality_pos : 0 < X.geometricMorphismGonality K :=
  morphismGonality_pos_of_topologicalKrullDim_eq_one
    (IsAlgebraicCurveOver.topologicalKrullDim_eq_one (AlgebraicClosure K))

variable [IsIntegral X] in
/-- **The geometric gonality is at most the gonality** (LMFDB `ag.gonality`): for every algebraic
curve `X` over `K`, normal or not, the minimal degree of a dominant morphism `X_K̄ ⟶ ℙ¹_K̄` is at
most the minimal degree of a dominant `K`-morphism `X ⟶ ℙ¹_K`. -/
lemma geometricMorphismGonality_le_morphismGonality_of_isAlgebraicCurveOver :
    X.geometricMorphismGonality K ≤ X.morphismGonality K :=
  geometricMorphismGonality_le_morphismGonality (morphismGonality_pos_of_topologicalKrullDim_eq_one
    (IsAlgebraicCurveOver.topologicalKrullDim_eq_one K))

end AlgebraicGeometry.Scheme
