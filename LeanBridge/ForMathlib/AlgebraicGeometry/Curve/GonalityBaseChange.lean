import LeanBridge.ForMathlib.AlgebraicGeometry.Curve.GonalityMorphism
import TauCeti.AlgebraicGeometry.Geometrically.FunctionField
import TauCeti.AlgebraicGeometry.Pullback.SpecMap
import TauCeti.AlgebraicGeometry.Scheme.KrullDimension
import TauCeti.FieldTheory.FunctionField.ConstantExtension.FractionField

/-!
# Gonality under extension of the base field

Let `X` be a geometrically integral scheme over a field `K`, `L / K` an algebraic extension and
`X_L = X ×_K Spec L` the base change, with projection `g : X_L ⟶ X`. The function field of `X_L` is
the compositum `K(X) · L`: it is generated over `K(X)` by `L`
(`AlgebraicGeometry.Scheme.constantCompositum_eq_top_of_isPullback`, through the affine chart
`Spec (Γ(X, U) ⊗[K] L)` of `X_L` over an affine open `U` of `X`), and `K(X)` and `L` are linearly
disjoint in it, `K(X) ⊗[K] L` being a field. Tau Ceti's degrees of constant field extensions then
give `[L(X_L) : L(g^* t)] = [K(X) : K(t)]` for every `t ∈ K(X)` with `K(X) / K(t)` finite
(`AlgebraicGeometry.Scheme.finrank_adjoin_functionFieldMap_of_isPullback`). For the algebraic
closure `K̄` of `K` and an algebraic curve `X`, this compares LeanBridge's function-field
gonalities: the geometric gonality is at most the `K`-gonality
(`AlgebraicGeometry.Scheme.geometricGonality_le_gonality`).

The base extension `f_L : X_L ⟶ ℙ¹_L` of a `K`-morphism `f : X ⟶ ℙ¹_K`
(`AlgebraicGeometry.Scheme.Hom.baseChangeProjectiveLine`) is the base change of `f` along the
projection `ℙ¹_L ⟶ ℙ¹_K`, since `ℙ¹_L = ℙ¹_K ×_K Spec L` (Tau Ceti's
`TauCeti.AlgebraicGeometry.projectiveLine.isPullback_baseChangeProjection`). That projection is a
base change of `Spec L ⟶ Spec K`, so it is open, and `f_L` is dominant when `f` is
(`AlgebraicGeometry.Scheme.Hom.isDominant_baseChangeProjectiveLine`); for `X` geometrically integral
it also has the degree of `f`
(`AlgebraicGeometry.Scheme.Hom.functionFieldDegree_baseChangeProjectiveLine`). The geometric
gonality (LMFDB `ag.gonality_geom`) is the gonality of `X_K̄`, the minimal degree of a dominant
morphism `X_K̄ ⟶ ℙ¹_K̄` (`AlgebraicGeometry.Scheme.geometricMorphismGonality`). It is therefore at
most the degree of every dominant `K`-morphism `X ⟶ ℙ¹_K`, hence at most the `K`-gonality of `X`
(LMFDB `ag.gonality`) whenever the latter is attained, which is the case for normal curves, smooth
ones in particular. Where `X_K̄` is normal, for instance when `X` is smooth, it is LeanBridge's
function-field geometric gonality `AlgebraicGeometry.Scheme.geometricGonality`, and it is attained.
For every algebraic curve `X`, normal or not, `X` and `X_K̄` have a dominant morphism to the
projective line, so that both minima exist and the inequality always holds: this is proved in
`GonalityNonNormal.lean`.

## Main definitions

* `AlgebraicGeometry.Scheme.Hom.baseChangeProjectiveLine`: the base extension `X_L ⟶ ℙ¹_L` of a
  morphism `X ⟶ ℙ¹_K` over `K`.
* `AlgebraicGeometry.Scheme.geometricMorphismGonality` (LMFDB `ag.gonality_geom`): the geometric
  gonality, the minimal degree of a dominant morphism `X_K̄ ⟶ ℙ¹_K̄`.

## Main results

* `AlgebraicGeometry.Scheme.constantCompositum_eq_top_of_isPullback`: the function field of the
  base change `X_L` is the compositum `K(X) · L`.
* `AlgebraicGeometry.Scheme.finrank_adjoin_functionFieldMap_of_isPullback`: the degree
  `[L(X_L) : L(t)]` over a rational function `t` on `X` is `[K(X) : K(t)]`.
* `AlgebraicGeometry.Scheme.Hom.isDominant_baseChangeProjectiveLine` (LMFDB `ag.gonality`): the
  base extension of a dominant morphism to the projective line is dominant.
* `AlgebraicGeometry.Scheme.Hom.functionFieldDegree_baseChangeProjectiveLine`: it has the same
  degree.
* `AlgebraicGeometry.Scheme.geometricGonality_le_gonality`: the function-field geometric gonality
  of an algebraic curve is at most its function-field gonality.
* `AlgebraicGeometry.Scheme.geometricMorphismGonality_le_functionFieldDegree`: the geometric
  gonality is at most the degree of every dominant morphism to the projective line.
* `AlgebraicGeometry.Scheme.geometricMorphismGonality_le_morphismGonality`,
  `AlgebraicGeometry.Scheme.geometricMorphismGonality_le_morphismGonality_of_isNormalScheme` and
  `AlgebraicGeometry.Scheme.geometricMorphismGonality_le_morphismGonality_of_smooth`
  (LMFDB `ag.gonality`): the geometric gonality is at most the `K`-gonality.
* The instances `IsProper` and `Smooth` of `X_K̄ ↘ Spec K̄`: properness and smoothness over `K`
  carry over to the base change `X_K̄`.
* The instance `IsDiscreteValuationRing` of the stalks of `X_K̄` at its codimension-one points, for
  a smooth variety `X` over `K`.
* The instance `(X.geometricBaseChange K).left.IsAlgebraicCurveOver (AlgebraicClosure K)`: the base
  change `X_K̄` of an algebraic curve is an algebraic curve over `K̄`.
* `AlgebraicGeometry.Scheme.exists_functionFieldDegree_eq_geometricMorphismGonality`
  (LMFDB `ag.gonality_geom`): where `X_K̄` is normal, the geometric gonality is attained.
* `AlgebraicGeometry.Scheme.geometricMorphismGonality_eq_geometricGonality` and
  `AlgebraicGeometry.Scheme.geometricMorphismGonality_eq_geometricGonality_of_smooth`
  (LMFDB `ag.gonality_geom`): where `X_K̄` is normal, for instance for smooth `X`, the geometric
  gonality is the function-field gonality of `X_K̄`.

## References

* H. Stichtenoth, *Algebraic Function Fields and Codes*, second edition, GTM 254, Springer, 2009,
  Section III.6.
* R. Hartshorne, *Algebraic Geometry*, GTM 52, Springer, 1977, Section II.6.
-/

open CategoryTheory Limits TauCeti AlgebraicGeometry Algebra TensorProduct

open scoped IntermediateField

universe u

namespace AlgebraicGeometry.Scheme

lemma appLE_comp_appIso_hom_comp_ΓSpecIso_hom {R B : CommRingCat.{u}} {Y Z : Scheme.{u}}
    (ι : Spec R ⟶ Y) [IsOpenImmersion ι] (φ : Y ⟶ Z) (ψ : Spec B ⟶ Z) (ρ : B ⟶ R)
    (h : ι ≫ φ = Spec.map ρ ≫ ψ) (W : Z.Opens) (e : ι ''ᵁ ⊤ ≤ φ ⁻¹ᵁ W) (hW : ⊤ ≤ ψ ⁻¹ᵁ W) :
    φ.appLE W (ι ''ᵁ ⊤) e ≫ (ι.appIso ⊤).hom ≫ (ΓSpecIso R).hom =
      ψ.appLE W ⊤ hW ≫ (ΓSpecIso B).hom ≫ ρ := by
  rw [Hom.appIso_hom', Hom.appLE_comp_appLE_assoc, Hom.appLE_ΓSpecIso_hom_naturality ψ ρ h hW,
    Category.assoc]

section FunctionField

variable {K L : Type u} [Field K] [Field L] [Algebra K L] {X P : Scheme.{u}}
  [X.Over (Spec (.of K))] [P.Over (Spec (.of L))] {g : P ⟶ X}

lemma isDominant_of_isPullback (H : IsPullback g (P ↘ Spec (.of L)) (X ↘ Spec (.of K))
    (Spec.map (CommRingCat.ofHom (algebraMap K L)))) : IsDominant g := by
  have : Surjective (Spec.map (CommRingCat.ofHom (algebraMap K L))) :=
    ⟨fun _ ↦ ⟨IsLocalRing.closedPoint L, Subsingleton.elim _ _⟩⟩
  have : IsDominant (pullback.fst (X ↘ Spec (.of K))
      (Spec.map (CommRingCat.ofHom (algebraMap K L)))) :=
    IsDominant.pullback_fst_of_isOpenMap _ _ (X ↘ Spec (.of K)).isOpenMap
  rw [← H.isoPullback_hom_fst, MorphismProperty.cancel_left_of_respectsIso @IsDominant]
  infer_instance

variable [IsIntegral X] [IsIntegral P] [IsDominant g]

lemma functionFieldMap_algebraMap_of_isPullback (H : IsPullback g (P ↘ Spec (.of L))
    (X ↘ Spec (.of K)) (Spec.map (CommRingCat.ofHom (algebraMap K L)))) (c : K) :
    g.functionFieldMap (algebraMap K X.functionField c) =
      algebraMap L P.functionField (algebraMap K L c) := by
  have h : Spec.map (CommRingCat.ofHom (algebraMap K X.functionField) ≫ g.functionFieldMap) =
      Spec.map (CommRingCat.ofHom (algebraMap K L) ≫
        CommRingCat.ofHom (algebraMap L P.functionField)) := by
    rw [Spec.map_comp, Spec.map_comp, ← fromSpecStalk_genericPoint_comp_over K X,
      ← fromSpecStalk_genericPoint_comp_over L P, Hom.SpecMap_functionFieldMap_fromSpecStalk_assoc,
      H.w, Category.assoc]
  exact congr($(Spec.map_injective h) c)

/-- **The function field of a base change is the compositum**: for a base change
`P = X ×_K Spec L` of an integral scheme `X` over `K` along a field extension `L / K`, with
projection `g : P ⟶ X`, the function field of `P` is generated over `K(X)`, embedded by the pullback
of rational functions `g^*`, by `L`. -/
lemma constantCompositum_eq_top_of_isPullback (H : IsPullback g (P ↘ Spec (.of L))
    (X ↘ Spec (.of K)) (Spec.map (CommRingCat.ofHom (algebraMap K L)))) :
    letI : Algebra X.functionField P.functionField := g.functionFieldMap.hom.toAlgebra
    constantCompositum X.functionField L P.functionField = ⊤ := by
  let _ : Algebra X.functionField P.functionField := g.functionFieldMap.hom.toAlgebra
  rcases exists_affineOpen_isFractionRing (k := K) (X := X) with ⟨U, hU, _, _, -, -, hw⟩
  -- the base change `Spec (Γ(X, U) ⊗[K] L)` of the chart `U` is a chart of `P`
  let ι : Spec (.of (Γ(X, U) ⊗[K] L)) ⟶ P := tensorProductChart H (iA := hU.fromSpec)
    (iB := 𝟙 _) (iC := 𝟙 _) (by rw [Category.comp_id, hw])
    (by rw [Category.comp_id, Category.id_comp])
  have hfst : ι ≫ g = Spec.map (CommRingCat.ofHom includeLeftRingHom) ≫ hU.fromSpec :=
    tensorProductChart_fst H _ _
  have hsnd : ι ≫ (P ↘ Spec (.of L)) =
      Spec.map (CommRingCat.ofHom (includeRight : L →ₐ[K] Γ(X, U) ⊗[K] L).toRingHom) ≫ 𝟙 _ :=
    tensorProductChart_snd H _ _
  have : Nontrivial (Γ(X, U) ⊗[K] L) := nontrivial_of_algebraMap_injective_of_isDomain K _ _
    (algebraMap K Γ(X, U)).injective (algebraMap K L).injective
  have : Nonempty (ι ''ᵁ ⊤) := ⟨⟨ι (Classical.arbitrary _), ⟨_, trivial, rfl⟩⟩⟩
  have : IsFractionRing Γ(P, ι ''ᵁ ⊤) P.functionField :=
    functionField_isFractionRing_of_isAffineOpen P _
      ((isAffineOpen_top _).image_of_isOpenImmersion ι)
  let θ : Γ(P, ι ''ᵁ ⊤) ≃+* Γ(X, U) ⊗[K] L :=
    ((ι.appIso ⊤) ≪≫ ΓSpecIso (.of (Γ(X, U) ⊗[K] L))).commRingCatIsoToRingEquiv
  have hU' : ι ''ᵁ ⊤ ≤ g ⁻¹ᵁ U := by
    rintro _ ⟨y, -, rfl⟩
    have h : g (ι y) ∈ U := by
      rw [← Hom.comp_apply, hfst, Hom.comp_apply]
      exact hU.range_fromSpec.subset ⟨_, rfl⟩
    exact h
  -- the sections `a ⊗ 1` and `1 ⊗ c` of the chart, and their rational functions
  have h₁ (a : Γ(X, U)) : θ.symm (a ⊗ₜ 1) = g.appLE U (ι ''ᵁ ⊤) hU' a := by
    have h : g.appLE U (ι ''ᵁ ⊤) hU' ≫ (ι.appIso ⊤).hom ≫ (ΓSpecIso _).hom =
        CommRingCat.ofHom includeLeftRingHom := by
      rw [appLE_comp_appIso_hom_comp_ΓSpecIso_hom ι g hU.fromSpec _ hfst U hU'
        hU.fromSpec_preimage_self.ge, hU.fromSpec_appLE_self, Iso.inv_hom_id_assoc]
    rw [RingEquiv.symm_apply_eq]
    exact congr($h a).symm
  have h₂ (c : L) : θ.symm (1 ⊗ₜ c) =
      (P ↘ Spec (.of L)).appLE ⊤ (ι ''ᵁ ⊤) le_top ((ΓSpecIso (.of L)).inv c) := by
    have h : (P ↘ Spec (.of L)).appLE ⊤ (ι ''ᵁ ⊤) le_top ≫ (ι.appIso ⊤).hom ≫ (ΓSpecIso _).hom =
        Hom.appLE (𝟙 (Spec (.of L))) ⊤ ⊤ le_top ≫ (ΓSpecIso (.of L)).hom ≫
          CommRingCat.ofHom (includeRight : L →ₐ[K] Γ(X, U) ⊗[K] L).toRingHom :=
      appLE_comp_appIso_hom_comp_ΓSpecIso_hom ι _ (𝟙 _) _ hsnd ⊤ le_top le_top
    rw [RingEquiv.symm_apply_eq]
    exact (congr($h ((ΓSpecIso (.of L)).inv c)).trans (by simp [Hom.appLE])).symm
  have hg₁ (a : Γ(X, U)) : P.germToFunctionField _ (g.appLE U (ι ''ᵁ ⊤) hU' a) =
      algebraMap X.functionField P.functionField (X.germToFunctionField U a) := by
    rw [Hom.appLE, CategoryTheory.comp_apply, P.presheaf.germ_res_apply]
    exact congr($(g.germToFunctionField_functionFieldMap U) a).symm
  have hg₂ (c : L) : P.germToFunctionField _ ((P ↘ Spec (.of L)).appLE ⊤ (ι ''ᵁ ⊤) le_top
      ((ΓSpecIso (.of L)).inv c)) = algebraMap L P.functionField c := by
    rw [algebraMap_functionField_eq_baseRingToFunctionField,
      baseRingToFunctionField_eq_comp_appLE L P (ι ''ᵁ ⊤)]
    rfl
  -- every section of the chart has its rational function in the compositum
  have hmem (r : Γ(X, U) ⊗[K] L) : P.germToFunctionField _ (θ.symm r) ∈
      constantCompositum X.functionField L P.functionField := by
    induction r using TensorProduct.inductionOn with
    | tmul a c =>
      rw [← mul_one a, ← one_mul c, ← tmul_mul_tmul, map_mul, map_mul, h₁, h₂, hg₁, hg₂]
      exact mul_mem (IntermediateField.algebraMap_mem _ _)
        (algebraMap_mem_constantCompositum _ _ _ c)
    | add r s hr hs =>
      rw [map_add, map_add]
      exact add_mem hr hs
  refine eq_top_iff.mpr fun z _ ↦ ?_
  rcases IsFractionRing.div_surjective (A := Γ(P, ι ''ᵁ ⊤)) z with ⟨x, y, -, rfl⟩
  rw [← θ.symm_apply_apply x, ← θ.symm_apply_apply y]
  exact div_mem (hmem _) (hmem _)

lemma finiteDimensional_adjoin_functionFieldMap_of_isPullback (H : IsPullback g
    (P ↘ Spec (.of L)) (X ↘ Spec (.of K)) (Spec.map (CommRingCat.ofHom (algebraMap K L))))
    (x : X.functionField) [FiniteDimensional K⟮x⟯ X.functionField] :
    FiniteDimensional L⟮g.functionFieldMap x⟯ P.functionField := by
  let _ : Algebra X.functionField P.functionField := g.functionFieldMap.hom.toAlgebra
  let _ : Algebra K P.functionField :=
    ((algebraMap L P.functionField).comp (algebraMap K L)).toAlgebra
  have : IsScalarTower K L P.functionField := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower K X.functionField P.functionField :=
    .of_algebraMap_eq fun c ↦ (functionFieldMap_algebraMap_of_isPullback H c).symm
  exact finiteDimensional_adjoin_simple_of_constantCompositum_eq_top (k := K)
    (constantCompositum_eq_top_of_isPullback H) x

variable [Algebra.IsAlgebraic K L] [GeometricallyIntegral (X ↘ Spec (.of K))]

/-- **Degrees over a rational function under base change**: for a geometrically integral scheme `X`
over `K`, an algebraic extension `L / K` and the projection `g : X_L ⟶ X`, the degree of
`L(X_L)` over `L(g^* x)` is the degree of `K(X)` over `K(x)`, for every rational function `x` on `X`
with `K(X) / K(x)` finite. -/
lemma finrank_adjoin_functionFieldMap_of_isPullback (H : IsPullback g (P ↘ Spec (.of L))
    (X ↘ Spec (.of K)) (Spec.map (CommRingCat.ofHom (algebraMap K L)))) (x : X.functionField)
    [FiniteDimensional K⟮x⟯ X.functionField] :
    Module.finrank L⟮g.functionFieldMap x⟯ P.functionField =
      Module.finrank K⟮x⟯ X.functionField := by
  let _ : Algebra X.functionField P.functionField := g.functionFieldMap.hom.toAlgebra
  let _ : Algebra K P.functionField :=
    ((algebraMap L P.functionField).comp (algebraMap K L)).toAlgebra
  have : IsScalarTower K L P.functionField := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower K X.functionField P.functionField :=
    .of_algebraMap_eq fun c ↦ (functionFieldMap_algebraMap_of_isPullback H c).symm
  have h : constantCompositum X.functionField L P.functionField = ⊤ :=
    constantCompositum_eq_top_of_isPullback H
  exact finrank_over_adjoin_simple_eq_of_linearDisjoint
    (productMap_injective_iff_linearDisjoint.mp
      (productMap_bijective_of_constantCompositum_eq_top h).injective) h x

lemma transcendental_functionFieldMap_of_isPullback (H : IsPullback g (P ↘ Spec (.of L))
    (X ↘ Spec (.of K)) (Spec.map (CommRingCat.ofHom (algebraMap K L)))) {x : X.functionField}
    (hx : Transcendental K x) : Transcendental L (g.functionFieldMap x) := by
  let _ : Algebra X.functionField P.functionField := g.functionFieldMap.hom.toAlgebra
  let _ : Algebra K P.functionField :=
    ((algebraMap L P.functionField).comp (algebraMap K L)).toAlgebra
  have : IsScalarTower K L P.functionField := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower K X.functionField P.functionField :=
    .of_algebraMap_eq fun c ↦ (functionFieldMap_algebraMap_of_isPullback H c).symm
  exact (productMap_injective_iff_linearDisjoint.mp
    (productMap_bijective_of_constantCompositum_eq_top
      (constantCompositum_eq_top_of_isPullback H)).injective).transcendental_algebraMap hx

lemma gonality_le_gonality_of_isPullback (H : IsPullback g (P ↘ Spec (.of L)) (X ↘ Spec (.of K))
    (Spec.map (CommRingCat.ofHom (algebraMap K L)))) (hF : IsFunctionField K X.functionField) :
    P.gonality L ≤ X.gonality K := by
  rcases hF.exists_finrank_eq_gonality with ⟨t, ht, _, heq⟩
  exact (LeanBridge.gonality_le (transcendental_functionFieldMap_of_isPullback H ht)
    (finiteDimensional_adjoin_functionFieldMap_of_isPullback H t)).trans_eq
      ((finrank_adjoin_functionFieldMap_of_isPullback H t).trans heq)

end FunctionField

section ProjectiveLine

variable {K L : Type u} [Field K] [Field L] [Algebra K L] {X P : Scheme.{u}}
  [X.Over (Spec (.of K))] [P.Over (Spec (.of L))] {g : P ⟶ X}
  (H : IsPullback g (P ↘ Spec (.of L)) (X ↘ Spec (.of K))
    (Spec.map (CommRingCat.ofHom (algebraMap K L))))
  (f : X ⟶ projectiveLine K) [f.IsOver (Spec (.of K))]

namespace Hom

/-- The **base extension** `f_L : X_L ⟶ ℙ¹_L` of a morphism `f : X ⟶ ℙ¹_K` over `K`, for a base
change `X_L = X ×_K Spec L` along a field extension `L / K`: the morphism into
`ℙ¹_L = ℙ¹_K ×_K Spec L` with components `X_L ⟶ X ⟶ ℙ¹_K` and `X_L ⟶ Spec L`. -/
noncomputable def baseChangeProjectiveLine : P ⟶ projectiveLine L :=
  (projectiveLine.isPullback_baseChangeProjection K L).lift (g ≫ f) (P ↘ Spec (.of L))
    (by rw [Category.assoc, comp_over, H.w])

@[reassoc (attr := simp)]
lemma baseChangeProjectiveLine_baseChangeProjection :
    baseChangeProjectiveLine H f ≫ projectiveLine.baseChangeProjection K L = g ≫ f :=
  IsPullback.lift_fst _ _ _ _

lemma baseChangeProjectiveLine_comp_over :
    baseChangeProjectiveLine H f ≫ projectiveLine L ↘ Spec (.of L) = P ↘ Spec (.of L) :=
  IsPullback.lift_snd _ _ _ _

instance : (baseChangeProjectiveLine H f).IsOver (Spec (.of L)) :=
  ⟨baseChangeProjectiveLine_comp_over H f⟩

lemma isPullback_baseChangeProjectiveLine :
    IsPullback g (baseChangeProjectiveLine H f) f (projectiveLine.baseChangeProjection K L) :=
  .of_bot (by rwa [comp_over, comp_over]) (baseChangeProjectiveLine_baseChangeProjection H f).symm
    (projectiveLine.isPullback_baseChangeProjection K L)

/-- **The base extension of a dominant morphism is dominant** (LMFDB `ag.gonality`): if
`f : X ⟶ ℙ¹_K` is dominant, so is its base extension `X_L ⟶ ℙ¹_L`, the base change of `f` along
the open projection `ℙ¹_L ⟶ ℙ¹_K`. -/
lemma isDominant_baseChangeProjectiveLine [IsDominant f] :
    IsDominant (baseChangeProjectiveLine H f) := by
  have : UniversallyOpen (projectiveLine.baseChangeProjection K L) :=
    MorphismProperty.of_isPullback (projectiveLine.isPullback_baseChangeProjection K L).flip
      inferInstance
  have : IsDominant (pullback.fst (projectiveLine.baseChangeProjection K L) f) :=
    IsDominant.pullback_fst_of_isOpenMap _ f (projectiveLine.baseChangeProjection K L).isOpenMap
  rw [← (isPullback_baseChangeProjectiveLine H f).flip.isoPullback_hom_fst,
    MorphismProperty.cancel_left_of_respectsIso @IsDominant]
  infer_instance

instance [IsDominant f] : IsDominant (baseChangeProjectiveLine H f) :=
  isDominant_baseChangeProjectiveLine H f

variable [IsIntegral X] [IsIntegral P] [IsDominant f] [Algebra.IsAlgebraic K L]
  [GeometricallyIntegral (X ↘ Spec (.of K))]

/-- **The base extension has the same degree**: for `X` geometrically integral over `K` and `L / K`
algebraic, the base extension `X_L ⟶ ℙ¹_L` of a dominant `K`-morphism `f : X ⟶ ℙ¹_K` of finite
degree has the degree of `f`. -/
lemma functionFieldDegree_baseChangeProjectiveLine
    (hf : FiniteDimensional f.functionFieldMap.hom.fieldRange X.functionField) :
    (baseChangeProjectiveLine H f).functionFieldDegree = f.functionFieldDegree := by
  have : IsDominant g := isDominant_of_isPullback H
  have : IsDominant (projectiveLine.baseChangeProjection K L) :=
    isDominant_of_isPullback (projectiveLine.isPullback_baseChangeProjection K L)
  have : FiniteDimensional K⟮f.functionFieldMap (projectiveLineCoordinate K)⟯ X.functionField :=
    (finiteDimensional_fieldRange_iff f).mp hf
  have hcongr {A B : Scheme.{u}} [IrreducibleSpace A] [IrreducibleSpace B] {a b : A ⟶ B}
      [IsDominant a] [IsDominant b] (hab : a = b) : a.functionFieldMap = b.functionFieldMap := by
    subst hab
    rfl
  -- pulling back along `X_L ⟶ ℙ¹_L ⟶ ℙ¹_K` is pulling back along `X_L ⟶ X ⟶ ℙ¹_K`
  have hcomp (y : (projectiveLine K).functionField) :
      (baseChangeProjectiveLine H f).functionFieldMap
        ((projectiveLine.baseChangeProjection K L).functionFieldMap y) =
          g.functionFieldMap (f.functionFieldMap y) := by
    have h :
        (baseChangeProjectiveLine H f ≫ projectiveLine.baseChangeProjection K L).functionFieldMap =
          (g ≫ f).functionFieldMap :=
      hcongr (baseChangeProjectiveLine_baseChangeProjection H f)
    rw [functionFieldMap_comp, functionFieldMap_comp] at h
    exact congr($h y)
  -- `g^*` maps `K(t)` into `L(g^* t)`
  have hK (y : X.functionField) (hy : y ∈ K⟮f.functionFieldMap (projectiveLineCoordinate K)⟯) :
      g.functionFieldMap y ∈
        L⟮g.functionFieldMap (f.functionFieldMap (projectiveLineCoordinate K))⟯ := by
    let _ : Algebra X.functionField P.functionField := g.functionFieldMap.hom.toAlgebra
    let _ : Algebra K P.functionField :=
      ((algebraMap L P.functionField).comp (algebraMap K L)).toAlgebra
    have : IsScalarTower K L P.functionField := .of_algebraMap_eq fun _ ↦ rfl
    have : IsScalarTower K X.functionField P.functionField :=
      .of_algebraMap_eq fun c ↦ (functionFieldMap_algebraMap_of_isPullback H c).symm
    let ψ : X.functionField →ₐ[K] P.functionField :=
      IsScalarTower.toAlgHom K X.functionField P.functionField
    have e : K⟮f.functionFieldMap (projectiveLineCoordinate K)⟯.map ψ =
        K⟮ψ (f.functionFieldMap (projectiveLineCoordinate K))⟯ := by
      rw [IntermediateField.adjoin_map, Set.image_singleton]
    have h : ψ y ∈ K⟮ψ (f.functionFieldMap (projectiveLineCoordinate K))⟯ :=
      e ▸ (IntermediateField.mem_map _).mpr ⟨y, hy, rfl⟩
    exact (IntermediateField.mem_restrictScalars K).mp ((IntermediateField.adjoin_simple_le_iff.mpr
      ((IntermediateField.mem_restrictScalars K).mpr
        (IntermediateField.mem_adjoin_simple_self L _)) :
          K⟮ψ (f.functionFieldMap (projectiveLineCoordinate K))⟯ ≤
            L⟮ψ (f.functionFieldMap (projectiveLineCoordinate K))⟯.restrictScalars K) h)
  have hrange : ((baseChangeProjectiveLine H f).functionFieldAlgHom L).fieldRange =
      L⟮g.functionFieldMap (f.functionFieldMap (projectiveLineCoordinate K))⟯ := by
    refine le_antisymm ?_ (IntermediateField.adjoin_simple_le_iff.mpr
      (AlgHom.mem_fieldRange.mpr ⟨_, hcomp (projectiveLineCoordinate K)⟩))
    -- the function field of `ℙ¹_L` is `K(ℙ¹_K) · L`
    let _ : Algebra (projectiveLine K).functionField (projectiveLine L).functionField :=
      (projectiveLine.baseChangeProjection K L).functionFieldMap.hom.toAlgebra
    have htop : constantCompositum (projectiveLine K).functionField L
        (projectiveLine L).functionField = ⊤ :=
      constantCompositum_eq_top_of_isPullback (projectiveLine.isPullback_baseChangeProjection K L)
    rintro _ ⟨z, rfl⟩
    have hz : z ∈ constantCompositum (projectiveLine K).functionField L
        (projectiveLine L).functionField := htop ▸ IntermediateField.mem_top
    rw [constantCompositum_def, ← IntermediateField.mem_toSubfield,
      IntermediateField.adjoin_toSubfield] at hz
    refine (Subfield.closure_le (t := (L⟮g.functionFieldMap (f.functionFieldMap
      (projectiveLineCoordinate K))⟯.toSubfield).comap
        ((baseChangeProjectiveLine H f).functionFieldAlgHom L).toRingHom)).mpr
      (Set.union_subset ?_ ?_) hz
    · rintro _ ⟨y, rfl⟩
      have h : g.functionFieldMap (f.functionFieldAlgHom K y) ∈
          L⟮g.functionFieldMap (f.functionFieldMap (projectiveLineCoordinate K))⟯ :=
        hK _ (fieldRange_functionFieldAlgHom_projectiveLine f ▸
          AlgHom.mem_fieldRange.mpr ⟨y, rfl⟩)
      rw [functionFieldAlgHom_apply, ← hcomp y] at h
      exact h
    · rintro _ ⟨c, rfl⟩
      have h : algebraMap L P.functionField c ∈
          L⟮g.functionFieldMap (f.functionFieldMap (projectiveLineCoordinate K))⟯ :=
        IntermediateField.algebraMap_mem _ c
      rw [← ((baseChangeProjectiveLine H f).functionFieldAlgHom L).commutes c] at h
      exact h
  rw [functionFieldDegree_eq_finrank _ L, hrange,
    finrank_adjoin_functionFieldMap_of_isPullback H, functionFieldDegree_eq_finrank_adjoin]

end Hom

end ProjectiveLine

variable {K : Type u} [Field K] {X : Scheme.{u}} [X.Over (Spec (.of K))]

variable (K X) in
lemma isPullback_geometricBaseChange : IsPullback (pullback.fst (X ↘ Spec (.of K))
    (Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K)))))
    ((X.geometricBaseChange K).left ↘ Spec (.of (AlgebraicClosure K))) (X ↘ Spec (.of K))
    (Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K)))) :=
  IsPullback.of_hasPullback _ _

instance : @IsDominant (X.geometricBaseChange K).left X (pullback.fst (X ↘ Spec (.of K))
    (Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K))))) :=
  isDominant_of_isPullback (isPullback_geometricBaseChange K X)

variable [IsProper (X ↘ Spec (.of K))] in
instance : IsProper ((X.geometricBaseChange K).left ↘ Spec (.of (AlgebraicClosure K))) :=
  MorphismProperty.of_isPullback (isPullback_geometricBaseChange K X) inferInstance

variable [Smooth (X ↘ Spec (.of K))] in
instance : Smooth ((X.geometricBaseChange K).left ↘ Spec (.of (AlgebraicClosure K))) :=
  MorphismProperty.of_isPullback (isPullback_geometricBaseChange K X) inferInstance

variable [X.IsVarietyOver K] [Smooth (X ↘ Spec (.of K))] in
instance (y : CodimensionOnePoint (X.geometricBaseChange K).left) :
    IsDiscreteValuationRing ((X.geometricBaseChange K).left.presheaf.stalk y.1) :=
  isDiscreteValuationRing_stalk_of_smooth (AlgebraicClosure K) y

variable (K X) [X.IsVarietyOver K] in
/-- The **geometric gonality**, or **`K̄`-gonality** (LMFDB `ag.gonality_geom`), of a variety `X`
over `K`, such as a geometrically integral curve: the gonality of its base change `X_K̄` to the
algebraic closure `K̄` of `K`, the minimal degree of a dominant morphism `X_K̄ ⟶ ℙ¹_K̄` over
`K̄`. -/
noncomputable def geometricMorphismGonality : ℕ :=
  (X.geometricBaseChange K).left.morphismGonality (AlgebraicClosure K)

variable [IsIntegral X] [X.IsVarietyOver K] in
/-- **The geometric gonality is at most the degree of every dominant morphism**: for a variety `X`
over `K`, the base extension of a dominant `K`-morphism `X ⟶ ℙ¹_K` of finite degree is a dominant
morphism `X_K̄ ⟶ ℙ¹_K̄` of the same degree. -/
lemma geometricMorphismGonality_le_functionFieldDegree (f : X ⟶ projectiveLine K)
    [f.IsOver (Spec (.of K))] [IsDominant f]
    (hf : FiniteDimensional f.functionFieldMap.hom.fieldRange X.functionField) :
    X.geometricMorphismGonality K ≤ f.functionFieldDegree := by
  have hpos : 0 < f.functionFieldDegree := Module.finrank_pos
  rw [← Hom.functionFieldDegree_baseChangeProjectiveLine (isPullback_geometricBaseChange K X) f hf]
    at hpos ⊢
  -- the `Over` structure of `X_K̄` is not the one instance search finds on the bare pullback
  exact Nat.sInf_le ⟨Hom.baseChangeProjectiveLine _ f, ⟨Hom.baseChangeProjectiveLine_comp_over _ f⟩,
    Hom.isDominant_baseChangeProjectiveLine _ f, Module.finite_of_finrank_pos hpos, rfl⟩

variable [IsIntegral X] [X.IsVarietyOver K] in
/-- **The geometric gonality is at most the gonality** (LMFDB `ag.gonality`), for a variety `X`
over `K` whose `K`-gonality is attained, that is positive. -/
lemma geometricMorphismGonality_le_morphismGonality (h : 0 < X.morphismGonality K) :
    X.geometricMorphismGonality K ≤ X.morphismGonality K := by
  rcases Nat.sInf_mem (Nat.nonempty_of_pos_sInf h) with ⟨f, _, _, hf, heq⟩
  exact (geometricMorphismGonality_le_functionFieldDegree f hf).trans_eq heq

variable [X.IsAlgebraicCurveOver K]

instance : (X.geometricBaseChange K).left.IsAlgebraicCurveOver (AlgebraicClosure K) where
  topologicalKrullDim_eq_one := (topologicalKrullDim_pullback_Spec_map_of_field
    (X ↘ Spec (.of K))).trans (IsAlgebraicCurveOver.topologicalKrullDim_eq_one K)

/-- **The geometric gonality is attained** where `X_K̄` is normal: some dominant morphism
`X_K̄ ⟶ ℙ¹_K̄` over `K̄` has degree the geometric gonality. -/
lemma exists_functionFieldDegree_eq_geometricMorphismGonality
    [IsNormalScheme (X.geometricBaseChange K).left] :
    ∃ (f : (X.geometricBaseChange K).left ⟶ projectiveLine (AlgebraicClosure K))
      (_ : f.IsOver (Spec (.of (AlgebraicClosure K)))) (_ : IsDominant f),
      f.functionFieldDegree = X.geometricMorphismGonality K :=
  exists_functionFieldDegree_eq_morphismGonality
    (valuationRing_stalk_of_isNormalScheme (AlgebraicClosure K))
    IsAlgebraicCurveOver.isFunctionField

/-- **The geometric gonality of a curve with normal base change** (LMFDB `ag.gonality_geom`): when
`X_K̄` is normal, the minimal degree of a dominant morphism `X_K̄ ⟶ ℙ¹_K̄` is the function-field
geometric gonality, the gonality of `K̄(X_K̄)` over `K̄`. -/
lemma geometricMorphismGonality_eq_geometricGonality
    [IsNormalScheme (X.geometricBaseChange K).left] :
    X.geometricMorphismGonality K = X.geometricGonality K :=
  morphismGonality_eq_gonality (valuationRing_stalk_of_isNormalScheme (AlgebraicClosure K))

/-- **The geometric gonality of a smooth curve** (LMFDB `ag.gonality_geom`): for a smooth algebraic
curve `X` over `K`, the minimal degree of a dominant morphism `X_K̄ ⟶ ℙ¹_K̄` is the function-field
geometric gonality. -/
lemma geometricMorphismGonality_eq_geometricGonality_of_smooth [Smooth (X ↘ Spec (.of K))] :
    X.geometricMorphismGonality K = X.geometricGonality K := by
  have : IsRegular (X.geometricBaseChange K).left :=
    .of_smooth ((X.geometricBaseChange K).left ↘ Spec (.of (AlgebraicClosure K)))
  exact geometricMorphismGonality_eq_geometricGonality

variable [IsIntegral X]

/-- **Geometric gonality is at most gonality**, for LeanBridge's function-field gonalities: the
gonality of the function field of `X_K̄` over `K̄` is at most that of `K(X)` over `K`, for an
algebraic curve `X` over `K`. -/
lemma geometricGonality_le_gonality : X.geometricGonality K ≤ X.gonality K :=
  gonality_le_gonality_of_isPullback (isPullback_geometricBaseChange K X)
    IsAlgebraicCurveOver.isFunctionField

/-- **The geometric gonality of a normal curve is at most its gonality** (LMFDB `ag.gonality`). -/
lemma geometricMorphismGonality_le_morphismGonality_of_isNormalScheme [IsNormalScheme X] :
    X.geometricMorphismGonality K ≤ X.morphismGonality K :=
  geometricMorphismGonality_le_morphismGonality <| morphismGonality_pos
    (valuationRing_stalk_of_isNormalScheme K) IsAlgebraicCurveOver.isFunctionField

/-- **The geometric gonality of a smooth curve is at most its gonality** (LMFDB `ag.gonality`). -/
lemma geometricMorphismGonality_le_morphismGonality_of_smooth [Smooth (X ↘ Spec (.of K))] :
    X.geometricMorphismGonality K ≤ X.morphismGonality K := by
  have : IsRegular X := .of_smooth (X ↘ Spec (.of K))
  exact geometricMorphismGonality_le_morphismGonality_of_isNormalScheme

end AlgebraicGeometry.Scheme
