import LeanBridge.ForMathlib.AlgebraicGeometry.Curve.AbelJacobiMorphism
import Mathlib.RingTheory.DualNumber
import TauCeti.AlgebraicGeometry.Cohomology.BaseChange
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Pullback
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.ZeroLocus
import TauCeti.AlgebraicGeometry.LineBundle.BaseIdeal.Basic
import TauCeti.AlgebraicGeometry.LineBundle.LocalRing
import TauCeti.AlgebraicGeometry.RationalPoint.PointSeparation
import TauCeti.AlgebraicGeometry.TangentSpace.SplitSquareZero
import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.PointSeparation
import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.TensorProduct

/-!
# The Abel–Jacobi morphism on tangent vectors

Let `X` be a smooth proper geometrically connected curve of positive genus over a field `K`, with a
rational point `x₀` and a Jacobian `J` (LMFDB `ag.jacobian`), and let `k` be a field. This file
proves that the Abel–Jacobi morphism `X ⟶ J` of `AbelJacobiMorphism.lean` is injective on tangent
vectors: a point `x` of `X` with values in the dual numbers `k[ε]` whose image in `J` is constant,
that is, factors through `Spec k[ε] ⟶ Spec k`, is itself constant.

The proof is the classical one, by Riemann–Roch for the divisor `P` of a rational point. Let `P` be
the reduction of `x` and `z` the constant point at `P`. Equal images in `J` make the ideal sheaves
of the graphs of `x` and `z` isomorphic on `X_{k[ε]}`, since `Pic(Spec k[ε])` is trivial. On the
fibre `X_k`, the space `H⁰(X_k, 𝒪(P))` is one-dimensional in positive genus, spanned by a section
`s` that cuts out `P`. By flat base change along `k → k[ε]`, every section of the pullback of `𝒪(P)`
to `X_{k[ε]}` is a multiple `a • s` with `a ∈ k[ε]`, and the graph of `x` is cut out by one of them.
If `a` is a unit, the graphs of `x` and `z` agree, so `x = z`. Otherwise `a` is nilpotent, and the
section vanishes at every point. This cannot happen, since the support of the graph of a point is
not the whole curve: the closed point `P` of the curve `X_k` has a generisation.

No identification of the tangent space of `J` with `H¹(X, 𝒪_X)` is used.

## Main results

* `AlgebraicGeometry.Scheme.eq_tangentTest_hom_comp_of_comp_abelJacobiMorphism_eq` (LMFDB
  `ag.jacobian`): a `k[ε]`-point of `X` whose image under the Abel–Jacobi morphism is constant is
  constant.

## References

* J. S. Milne, *Jacobian varieties*, in *Arithmetic Geometry* (G. Cornell, J. H. Silverman, eds.),
  Springer, 1986, Section 2, Proposition 2.3.
* R. Hartshorne, *Algebraic Geometry*, Chapter IV, Section 1.
-/

open CategoryTheory Limits Opposite MonoidalCategory TauCeti AlgebraicGeometry Scheme Order

open Module (finrank)

open scoped FieldValuedPullback TensorProduct

universe u

namespace AlgebraicGeometry.Scheme

variable {K : Type u} [Field K] {X : Scheme.{u}} [X.Over (Spec (.of K))]
  [IsProper (X ↘ Spec (.of K))] [SmoothOfRelativeDimension 1 (X ↘ Spec (.of K))]
  [GeometricallyConnected (X ↘ Spec (.of K))] {J : AbelianVariety K}
  (φ : relativePicardDegreeZeroFunctor (X ↘ Spec (.of K)) ⋙ forget₂ CommGrpCat GrpCat ⟶
    yonedaGrpObj J.toOver ⋙ GrpCat.uliftFunctor.{u + 1})
  (x₀ : 𝟙_ (Over (Spec (.of K))) ⟶ X.asOver (Spec (.of K)))
  (hφ : ∀ T : Over (Spec (.of K)), Nonempty (T ⟶ X.asOver (Spec (.of K))) →
    Function.Bijective (φ.app (op T)))
  {k : Type u} [Field k]

lemma support_zeroIdealSheaf_eq_top_of_nonvanishingLocus_eq_bot {Z : Scheme.{u}}
    (L : InvertibleSheaf Z) {t : Γ(L.obj, ⊤)} (ht : L.obj.nonvanishingLocus t = ⊥) :
    (L.zeroIdealSheaf t).support = ⊤ :=
  eq_top_iff.mpr fun q _ ↦ not_not.mp fun hq ↦ by
    simpa [ht] using (L.notMem_support_zeroIdealSheaf_iff t q).mp hq

lemma exists_eq_smul_of_finrank_cohomology_zero_eq_one {R : Type u} [CommRing R] [Algebra k R]
    {Y Y' : Scheme.{u}} [Y.Over (Spec (.of k))] [Y'.Over (Spec (.of R))] [CompactSpace Y]
    [QuasiSeparatedSpace Y] {g : Y' ⟶ Y} (H : IsPullback g (Y' ↘ Spec (.of R)) (Y ↘ Spec (.of k))
      (Spec.map (CommRingCat.ofHom (algebraMap k R)))) {M : Y.Modules} [M.IsQuasicoherent]
    (hM : finrank k (Modules.Cohomology M 0) = 1) {x : Modules.Cohomology M 0} (hx : x ≠ 0)
    (t : Γ((Modules.pullback g).obj M, ⊤)) : ∃ r : R, t = Modules.baseRingToGlobalSections R Y' r •
      Modules.cohomologyZeroEquiv _ (linearEquivTensorCohomologyZeroPullback H M (1 ⊗ₜ x)) := by
  have hw (w : R ⊗[k] Modules.Cohomology M 0) : ∃ r : R, w = r ⊗ₜ[k] x := by
    induction w using TensorProduct.inductionOn with
    | tmul r v =>
      rcases (finrank_eq_one_iff_of_ne_zero' _ hx).mp hM v with ⟨a, rfl⟩
      exact ⟨a • r, (TensorProduct.smul_tmul a r _).symm⟩
    | add w w' hw hw' =>
      rcases hw with ⟨r, rfl⟩
      rcases hw' with ⟨r', rfl⟩
      exact ⟨r + r', (TensorProduct.add_tmul r r' _).symm⟩
  rcases hw ((linearEquivTensorCohomologyZeroPullback H M).symm
    ((Modules.cohomologyZeroEquiv _).symm t)) with ⟨r, hr⟩
  have hr' : r ⊗ₜ[k] x = r • (1 : R) ⊗ₜ[k] x := by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  refine ⟨r, ?_⟩
  rw [← (Modules.cohomologyZeroEquiv _).apply_symm_apply t,
    ← (linearEquivTensorCohomologyZeroPullback H M).apply_symm_apply
      ((Modules.cohomologyZeroEquiv _).symm t), hr, hr', map_smul,
    ← Modules.cohomologyZeroBaseLinearEquiv_apply R, map_smul,
    Modules.cohomologyZeroBaseLinearEquiv_apply, Modules.base_smul_globalSections]

lemma support_ker_graphSection_ne_top {S Z : Scheme.{u}} {f : Z ⟶ S} [SmoothOfRelativeDimension 1 f]
    {η : Spec (.of k) ⟶ S} (P : Over.mk η ⟶ Over.mk f) : (graphSection P).ker.support ≠ ⊤ := by
  have hP : graphSection P ≫ pullback.fst η f = 𝟙 (Spec (.of k)) := graphSection_fst P
  have : IsClosedImmersion (graphSection P) :=
    isClosedImmersion_of_comp_eq_id (pullback.fst η f) _ hP
  have hp : coheight (graphSection P (IsLocalRing.closedPoint k)) = 1 :=
    coheight_eq_of_isClosed_of_smoothOfRelativeDimension (pullback η f ↘ Spec (.of k))
      (isClosed_singleton_of_section hP)
  intro h
  have hq (q : ↥(pullback η f)) : q = graphSection P (IsLocalRing.closedPoint k) := by
    have hq : q ∈ (graphSection P).ker.support := by
      rw [h]
      trivial
    rw [← SetLike.mem_coe, Hom.support_ker,
      (graphSection P).isClosedEmbedding.isClosed_range.closure_eq] at hq
    rcases hq with ⟨a, rfl⟩
    rw [Subsingleton.elim (α := ↥(Spec (.of k))) a (IsLocalRing.closedPoint k)]
  rw [coheight_eq_zero.mpr fun b _ ↦ (hq b).le] at hp
  simp at hp

lemma support_ker_graphSection_tangentTest_ne_top {S Z : Scheme.{u}} {f : Z ⟶ S} [IsSeparated f]
    [SmoothOfRelativeDimension 1 f] {η : Spec (.of k) ⟶ S}
    (y : Over.mk ((tangentTest k k).hom ≫ η) ⟶ Over.mk f) : (graphSection y).ker.support ≠ ⊤ := by
  intro h
  refine support_ker_graphSection_ne_top ((Over.homMk (tangentTestReduction k k).left
    ((Over.w_assoc (tangentTestReduction k k) η).trans (Category.id_comp η)) :
      Over.mk η ⟶ Over.mk ((tangentTest k k).hom ≫ η)) ≫ y) ?_
  rw [ker_graphSection_comp, IdealSheafData.support_comap, h]
  rfl

lemma mk_toInvertibleSheaf_eq_of_comp_abelJacobiMorphism_eq {T : Over (Spec (.of K))}
    [Subsingleton (LineBundleClass T.left)] {x y : T ⟶ Over.mk (X ↘ Spec (.of K))}
    (h : x ≫ abelJacobiMorphism φ x₀ hφ = y ≫ abelJacobiMorphism φ x₀ hφ) :
    LineBundleClass.mk (Hom.isRelativeEffectiveCartier_ker_of_smoothOfRelativeDimension _
      (graphSection_fst x)).isEffectiveCartier.toInvertibleSheaf =
      LineBundleClass.mk (Hom.isRelativeEffectiveCartier_ker_of_smoothOfRelativeDimension _
        (graphSection_fst y)).isEffectiveCartier.toInvertibleSheaf := by
  let s : Spec (.of K) ⟶ X := x₀.left
  have hx₀ : s ≫ (X ↘ Spec (.of K)) = 𝟙 (Spec (.of K)) := x₀.w
  have hxy : (abelJacobiMapToPicZero (X ↘ Spec (.of K)) hx₀).app (op T) (ULift.up x) =
      (abelJacobiMapToPicZero (X ↘ Spec (.of K)) hx₀).app (op T) (ULift.up y) :=
    ((relativePicardDegreeZeroSubfunctorIsoFunctor (X ↘ Spec (.of K))).app _).toEquiv.injective <|
      (hφ T ⟨x⟩).1 <| ULift.down_injective <| (comp_abelJacobiMorphism φ x₀ hφ x).symm.trans <|
        h.trans (comp_abelJacobiMorphism φ x₀ hφ y)
  have h' : (abelJacobiMap (X ↘ Spec (.of K)) hx₀).app (op T) (ULift.up x) =
      (abelJacobiMap (X ↘ Spec (.of K)) hx₀).app (op T) (ULift.up y) :=
    (abelJacobiMapToPicZero_app_apply_val (X ↘ Spec (.of K)) hx₀ ⟨x⟩).symm.trans <|
      (congrArg Subtype.val hxy).trans
        (abelJacobiMapToPicZero_app_apply_val (X ↘ Spec (.of K)) hx₀ ⟨y⟩)
  -- Line bundles on `T` are trivial, so the quotient by `Pic(T)` is injective.
  rcases QuotientGroup.eq.mp <| (abelMap_app_graphDivisor _ x).symm.trans <| (div_left_inj.mp <|
      (abelJacobiMap_app_apply _ hx₀ x).symm.trans <| h'.trans <|
        abelJacobiMap_app_apply _ hx₀ y).trans <| abelMap_app_graphDivisor _ y with ⟨c, hc⟩
  rwa [Subsingleton.elim c 1, map_one, eq_comm, inv_mul_eq_one, inv_inj] at hc

lemma eq_comp_of_comp_abelJacobiMorphism_eq_comp {ξ : Spec (.of k) ⟶ Spec (.of K)}
    (hg : 0 < finrank K (Modules.Cohomology (InvertibleSheaf.trivial X).obj 1))
    (x : Over.mk ((tangentTest k k).hom ≫ ξ) ⟶ Over.mk (X ↘ Spec (.of K)))
    (P : Over.mk ξ ⟶ Over.mk (X ↘ Spec (.of K))) (h : x ≫ abelJacobiMorphism φ x₀ hφ =
      Over.homMk (tangentTest k k).hom ≫ P ≫ abelJacobiMorphism φ x₀ hφ) :
    x = Over.homMk (tangentTest k k).hom ≫ P := by
  let π : Over.mk ((tangentTest k k).hom ≫ ξ) ⟶ Over.mk ξ := Over.homMk (tangentTest k k).hom
  let g : pullback ((tangentTest k k).hom ≫ ξ) (X ↘ Spec (.of K)) ⟶ pullback ξ (X ↘ Spec (.of K)) :=
    ((Over.pullback (X ↘ Spec (.of K))).map π).left
  let σ : Spec (.of k) ⟶ pullback ξ (X ↘ Spec (.of K)) := graphSection P
  -- The fibre `X_k` is a smooth proper integral curve of positive genus over `k`.
  have : Smooth (X ↘ Spec (.of K)) := SmoothOfRelativeDimension.smooth 1 _
  have : GeometricallyIntegral (pullback ξ (X ↘ Spec (.of K)) ↘ Spec (.of k)) :=
    inferInstanceAs (GeometricallyIntegral (pullback.fst ξ (X ↘ Spec (.of K))))
  have : FiniteDimensional k
      (Modules.Cohomology (InvertibleSheaf.trivial (pullback ξ (X ↘ Spec (.of K)))).obj 1) :=
    finiteDimensional_cohomology_one_trivial_of_smooth k _
  have : Nontrivial
      (Modules.Cohomology (InvertibleSheaf.trivial (pullback ξ (X ↘ Spec (.of K)))).obj 1) :=
    nontrivial_cohomology_pullback_of_finrank_pos hg ξ
  have hpos : 0 < (pullback ξ (X ↘ Spec (.of K))).genus k := by
    rw [Scheme.genus_def]
    exact Module.finrank_pos
  have : Smooth (pullback ξ (X ↘ Spec (.of K)) ↘ Spec (.of k)) :=
    SmoothOfRelativeDimension.smooth 1 _
  have : IsLocallyNoetherian (pullback ξ (X ↘ Spec (.of K))) :=
    LocallyOfFiniteType.isLocallyNoetherian (pullback ξ (X ↘ Spec (.of K)) ↘ Spec (.of k))
  have : CompactSpace ↥(pullback ξ (X ↘ Spec (.of K))) :=
    (quasiCompact_iff_compactSpace (pullback ξ (X ↘ Spec (.of K)) ↘ Spec (.of k))).mp
      inferInstance
  have : IsNoetherian (pullback ξ (X ↘ Spec (.of K))) := {}
  have : ∀ y : ↥(pullback ξ (X ↘ Spec (.of K))),
      IsRegularLocalRing ((pullback ξ (X ↘ Spec (.of K))).presheaf.stalk y) :=
    isRegularLocalRing_stalk_of_smooth (pullback ξ (X ↘ Spec (.of K)) ↘ Spec (.of k))
  have : ∀ y : CodimensionOnePoint (pullback ξ (X ↘ Spec (.of K))),
      IsDiscreteValuationRing ((pullback ξ (X ↘ Spec (.of K))).presheaf.stalk y) :=
    fun y ↦ inferInstance
  have hdim : topologicalKrullDim ↥(pullback ξ (X ↘ Spec (.of K))) = 1 :=
    topologicalKrullDim_eq_of_smoothOfRelativeDimension
      (pullback ξ (X ↘ Spec (.of K)) ↘ Spec (.of k))
  have hX : ∀ y : ↥(pullback ξ (X ↘ Spec (.of K))), coheight y ≤ 1 := fun y ↦ by
    exact_mod_cast (coheight_le_topologicalKrullDim y).trans hdim.le
  have : Fact (∀ y : ↥(pullback ξ (X ↘ Spec (.of K))), coheight y ≤ 1) := ⟨hX⟩
  -- The graph of `P` is a rational point `p` of `X_k`, and its ideal sheaf is `𝒪(-p)`.
  have hP : σ ≫ pullback.fst ξ (X ↘ Spec (.of K)) = 𝟙 (Spec (.of k)) := graphSection_fst P
  let p : CodimensionOnePoint (pullback ξ (X ↘ Spec (.of K))) :=
    ⟨_, coheight_eq_of_isClosed_of_smoothOfRelativeDimension
      (pullback ξ (X ↘ Spec (.of K)) ↘ Spec (.of k)) (isClosed_singleton_of_section hP)⟩
  have hIP : σ.ker.IsEffectiveCartier :=
    (Hom.isRelativeEffectiveCartier_ker_of_smoothOfRelativeDimension σ hP).isEffectiveCartier
  let L : InvertibleSheaf (pullback ξ (X ↘ Spec (.of K))) :=
    SchemeWeilDivisor.toInvertibleSheaf hX (WeilDivisor.ofPoint p)
  have hL : LineBundleClass.mk hIP.toInvertibleSheaf = (LineBundleClass.mk L)⁻¹ :=
    ((SchemeWeilDivisor.toLineBundleClass_eq_mk_iff hX).mpr
      ⟨eqToIso (SchemeWeilDivisor.toInvertibleSheaf_obj hX _) ≪≫
        (σ.kerSheafIsoNegPoint rfl hX).symm ≪≫
          eqToIso hIP.toInvertibleSheaf_obj.symm⟩).symm.trans <|
      eq_inv_of_mul_eq_one_left <| (SchemeWeilDivisor.toLineBundleClass_add hX _ _).symm.trans <| by
        rw [neg_add_cancel, SchemeWeilDivisor.toLineBundleClass_zero]
  rcases L.exists_zeroIdealSheaf_eq hIP hL with ⟨s, hs⟩
  -- `H⁰(X_k, 𝒪(p))` is spanned by the nonzero section `s`.
  have hL1 : finrank k (Modules.Cohomology L.obj 0) = 1 := by
    rw [SchemeWeilDivisor.toInvertibleSheaf_obj]
    exact SchemeWeilDivisor.finrank_cohomology_zero_sheaf_ofPoint_eq_one_of_genus_pos k
      (residueDegree_eq_one_of_section hP _) hpos
  have hs0 : s ≠ 0 := by
    rintro rfl
    exact support_ker_graphSection_ne_top P <| (congrArg IdealSheafData.support hs).symm.trans <|
      support_zeroIdealSheaf_eq_top_of_nonvanishingLocus_eq_bot L (Modules.nonvanishingLocus_zero _)
  -- The base change of `s` to `X_{k[ε]}` cuts out the graph of the constant point `π ≫ P`.
  let N : InvertibleSheaf (pullback ((tangentTest k k).hom ≫ ξ) (X ↘ Spec (.of K))) :=
    (InvertibleSheaf.pullback g).obj L
  let _ : (pullback ((tangentTest k k).hom ≫ ξ) (X ↘ Spec (.of K))).Over
      (Spec (.of (TrivSqZeroExt k k))) :=
    ⟨pullback.fst _ _⟩
  have H : IsPullback g (pullback ((tangentTest k k).hom ≫ ξ) (X ↘ Spec (.of K)) ↘
      Spec (.of (TrivSqZeroExt k k))) (pullback ξ (X ↘ Spec (.of K)) ↘ Spec (.of k))
      (Spec.map (CommRingCat.ofHom (algebraMap k (TrivSqZeroExt k k)))) :=
    Over.isPullback_pullback_map_left (X ↘ Spec (.of K)) π
  have hu : N.zeroIdealSheaf (Modules.cohomologyZeroEquiv ((Modules.pullback g).obj L.obj)
      (linearEquivTensorCohomologyZeroPullback H L.obj
        (1 ⊗ₜ (Modules.cohomologyZeroEquiv L.obj).symm s))) = (graphSection (π ≫ P)).ker := by
    rw [linearEquivTensorCohomologyZeroPullback_one_tmul, AddEquiv.apply_symm_apply]
    exact (L.zeroIdealSheaf_pullbackSections g s).trans <|
      (congrArg (·.comap g) hs).trans (ker_graphSection_comp π P).symm
  -- The graph of `x` has the class of the graph of `π ≫ P`, the inverse of the class of `N`.
  have hIz : (σ.ker.comap g).IsEffectiveCartier :=
    ker_graphSection_comp π P ▸ (Hom.isRelativeEffectiveCartier_ker_of_smoothOfRelativeDimension _
      (graphSection_fst (π ≫ P))).isEffectiveCartier
  have hIx : (graphSection x).ker.IsEffectiveCartier :=
    (Hom.isRelativeEffectiveCartier_ker_of_smoothOfRelativeDimension _
      (graphSection_fst x)).isEffectiveCartier
  have : Subsingleton (LineBundleClass (Over.mk ((tangentTest k k).hom ≫ ξ)).left) :=
    LineBundleClass.subsingleton_spec_of_isLocalRing (TrivSqZeroExt k k)
  have hN : LineBundleClass.mk hIx.toInvertibleSheaf = (LineBundleClass.mk N)⁻¹ :=
    (mk_toInvertibleSheaf_eq_of_comp_abelJacobiMorphism_eq φ x₀ hφ
      (h.trans (Category.assoc _ _ _).symm)).trans <|
      (LineBundleClass.mk_toInvertibleSheaf_congr _ hIz (ker_graphSection_comp π P)).trans <|
        (hIP.pullback_mk_toInvertibleSheaf hIz).symm.trans <| by
          rw [hL, LineBundleClass.pullback_inv, LineBundleClass.pullback_mk]
  rcases N.exists_zeroIdealSheaf_eq hIx hN with ⟨t, ht⟩
  -- By flat base change along `k → k[ε]`, `t` is a multiple `r • s` of the base change of `s`.
  rcases exists_eq_smul_of_finrank_cohomology_zero_eq_one H hL1
    (x := (Modules.cohomologyZeroEquiv L.obj).symm s) (by simpa using hs0) t with ⟨r, rfl⟩
  rcases TrivSqZeroExt.isUnit_or_isNilpotent r with hr | hr
  · exact ker_graphSection_inj.mp <| ht.symm.trans <|
      (N.zeroIdealSheaf_units_smul (hr.map (Modules.baseRingToGlobalSections _ _)).unit _).trans hu
  -- Otherwise `r` is nilpotent, and `r • s` vanishes at every point.
  have hb : (pullback ((tangentTest k k).hom ≫ ξ) (X ↘ Spec (.of K))).basicOpen
      (Modules.baseRingToGlobalSections (TrivSqZeroExt k k) _ r) = ⊥ :=
    LocallyRingedSpace.basicOpen_eq_bot_of_isNilpotent _ ⊤ _ <| hr.map _
  refine absurd (support_zeroIdealSheaf_eq_top_of_nonvanishingLocus_eq_bot N ?_)
    (ht ▸ support_ker_graphSection_tangentTest_ne_top x)
  exact (Modules.nonvanishingLocus_smul _ _).trans <| by rw [hb, bot_inf_eq]

/-- **The Abel–Jacobi morphism is injective on tangent vectors** (LMFDB `ag.jacobian`). Let `X` be a
smooth proper geometrically connected curve over `K` with `dim_K H¹(X, 𝒪_X) ≥ 1`, and let `k` be a
field. If a point `x : Spec k[ε] ⟶ X` with values in the dual numbers has constant image under the
Abel–Jacobi morphism, that is, its image is the composite of `Spec k[ε] ⟶ Spec k` with the image of
the reduction of `x`, then `x` is constant itself. -/
lemma eq_tangentTest_hom_comp_of_comp_abelJacobiMorphism_eq
    (hg : 0 < finrank K (Modules.Cohomology (InvertibleSheaf.trivial X).obj 1))
    (x : (tangentTest k k).left ⟶ X) (h : x ≫ (abelJacobiMorphism φ x₀ hφ).left =
      (tangentTest k k).hom ≫ (tangentTestReduction k k).left ≫ x ≫
        (abelJacobiMorphism φ x₀ hφ).left) :
    x = (tangentTest k k).hom ≫ (tangentTestReduction k k).left ≫ x := by
  have hx : x ≫ (X.asOver (Spec (.of K))).hom = (tangentTest k k).hom ≫
      (tangentTestReduction k k).left ≫ x ≫ (X.asOver (Spec (.of K))).hom := by
    rw [← Over.w (abelJacobiMorphism φ x₀ hφ)]
    exact (reassoc_of% h) _
  exact congrArg (·.left) (eq_comp_of_comp_abelJacobiMorphism_eq_comp φ x₀ hφ hg (Over.homMk x hx)
    (Over.homMk ((tangentTestReduction k k).left ≫ x) (Category.assoc _ _ _))
    ((Over.forget _).map_injective (h.trans
      (congrArg ((tangentTest k k).hom ≫ ·) (Category.assoc _ _ _).symm))))

end AlgebraicGeometry.Scheme
