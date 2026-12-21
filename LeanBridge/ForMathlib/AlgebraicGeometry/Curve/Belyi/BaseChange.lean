import TauCeti.FieldTheory.FunctionField.Belyi.BaseChange
import TauCeti.FieldTheory.FunctionField.Belyi.Model.Basic
import TauCeti.FieldTheory.FunctionField.ConstantExtension.AlgHom
import TauCeti.FieldTheory.FunctionField.ConstantExtension.FractionField
import TauCeti.FieldTheory.RatFunc.Transcendental
import TauCeti.FieldTheory.Separable.Regular
import TauCeti.RingTheory.TensorProduct.Reduced

/-!
# Base change of algebraic Belyi pairs

Let `ι : K → k` be an embedding of fields of characteristic zero, such as an embedding of a number
field into `ℂ`. An algebraic Belyi pair `Y = (F₀, K(t) ↪ F₀)` over `K` has a base change to `k`:
the fraction field of `F₀ ⊗[K] k`, a domain because `K` is algebraically closed in `F₀`, with `t`
acting as the `t` of `F₀` (`TauCeti.AlgebraicBelyiPair.baseChange`). It is an algebraic Belyi
pair over `k` of the same degree, of which `Y` is a model over `K` in the sense of
`TauCeti.AlgebraicBelyiPair.Model` (`TauCeti.AlgebraicBelyiPair.baseChangeModel`). Pairs with
isomorphic models are isomorphic (`TauCeti.AlgebraicBelyiPair.Model.algEquiv`), so base change
descends to isomorphism classes (`TauCeti.AlgebraicBelyiPair.IsoClass.baseChange`). It preserves
the degree, it is transitive, and conjugating a base change along an isomorphism `σ : k ≃ k'` is
base changing along `σ ∘ ι`. In particular an automorphism of `ℂ` acts on the base changes to `ℂ`
of a Belyi map over a number field by changing the embedding.

When `K` is algebraically closed in `k` through `ι`, for instance when `K` is algebraically closed,
the maps and the automorphisms over `k(t)` of pairs with models over `K` are the base changes of
those of the models over `K(t)` (Tau Ceti `TauCeti.constantExtensionAlgHomEquiv`), so base change
is injective on isomorphism classes.

So the invariants which the LMFDB attaches to a Belyi map over a number field, read off its
permutation triples (LMFDB `belyi.group`, `belyi.primitive`, `belyi.abc`, `belyi.geometry_type`),
are those of its base change to `ℂ`.

## Main definitions

* `TauCeti.AlgebraicBelyiPair.baseChange`: the base change of an algebraic Belyi pair along an
  embedding of fields.
* `TauCeti.AlgebraicBelyiPair.baseChangeModel`: a pair is a model of its base change.
* `TauCeti.AlgebraicBelyiPair.Model.algEquiv`: the isomorphism of pairs induced by an isomorphism
  of their models.
* `TauCeti.AlgebraicBelyiPair.Model.conj` and `TauCeti.AlgebraicBelyiPair.Model.comp`: a model of
  a pair is a model of its conjugates, and a model of a model is a model.
* `TauCeti.AlgebraicBelyiPair.Model.algHomEquiv` and
  `TauCeti.AlgebraicBelyiPair.Model.autMulEquiv`: along a regular extension, the maps and the
  automorphisms of pairs are those of their models.
* `TauCeti.AlgebraicBelyiPair.IsoClass.baseChange`: the base change of isomorphism classes.

## Main results

* `TauCeti.AlgebraicBelyiPair.finrank_baseChange` and
  `TauCeti.AlgebraicBelyiPair.IsoClass.degree_baseChange`: base change preserves the degree.
* `TauCeti.AlgebraicBelyiPair.IsoClass.isDefinedOver_baseChange`: a base change from `K` is
  defined over `K`.
* `TauCeti.AlgebraicBelyiPair.IsoClass.conj_baseChange` and
  `TauCeti.AlgebraicBelyiPair.IsoClass.smul_baseChange`: conjugating a base change along `σ` is
  base changing along `σ ∘ ι`.
* `TauCeti.AlgebraicBelyiPair.IsoClass.baseChange_baseChange`: base change is transitive.
* `TauCeti.AlgebraicBelyiPair.IsoClass.baseChange_injective`: base change along a regular
  extension is injective on isomorphism classes.

## References

* B. Köck, *Belyi's theorem revisited*, Beiträge zur Algebra und Geometrie 45 (2004), 253–265,
  Section 1.
* H. Stichtenoth, *Algebraic Function Fields and Codes*, second edition, Section III.6.
-/

universe u

open Algebra TauCeti

open scoped TensorProduct

attribute [local instance] TensorProduct.rightAlgebra

variable {K k k' : Type u} [Field K] [CharZero K] [Field k] [CharZero k] [Field k'] [CharZero k']
  (ι : K →+* k) (σ : k ≃+* k') (Y : AlgebraicBelyiPair K) (c : AlgebraicBelyiPair.IsoClass K)
  {X₁ X₂ X₃ : AlgebraicBelyiPair k}

namespace TauCeti.AlgebraicBelyiPair

/-- The **base change** of an algebraic Belyi pair `Y = (F₀, K(t) ↪ F₀)` over `K` along a field
embedding `ι : K → k`: the fraction field of `F₀ ⊗[K] k`, a domain since `K` is algebraically closed
in `F₀`, with `t` acting as the `t` of `F₀`. -/
noncomputable def baseChange : AlgebraicBelyiPair k :=
  letI : Algebra K k := ι.toAlgebra
  haveI : IsDomain (Y ⊗[K] k) :=
    isDomain_tensorProduct_of_isGeometricallyReduced Y.isAlgebraicBelyiPair.isIntegrallyClosedIn k
  haveI hx : Transcendental k
      (algebraMap Y (FractionRing (Y ⊗[K] k)) (algebraMap (RatFunc K) Y RatFunc.X)) :=
    transcendental_algebraMap_of_isFractionRing_tensorProduct
      ((transcendental_algebraMap_iff (algebraMap (RatFunc K) Y).injective).mpr
        RatFunc.transcendental_X)
  letI : Algebra (RatFunc k) (FractionRing (Y ⊗[K] k)) := ratFuncAlgebraOfTranscendental hx
  haveI : IsScalarTower k (RatFunc k) (FractionRing (Y ⊗[K] k)) :=
    isScalarTower_ratFuncAlgebraOfTranscendental hx
  haveI hX : algebraMap Y (FractionRing (Y ⊗[K] k)) (algebraMap (RatFunc K) Y RatFunc.X) =
      algebraMap (RatFunc k) (FractionRing (Y ⊗[K] k)) RatFunc.X :=
    (algebraMap_ratFuncAlgebraOfTranscendental_X hx).symm
  haveI : FiniteDimensional (RatFunc k) (FractionRing (Y ⊗[K] k)) :=
    Module.finite_of_finrank_pos
      (Module.finrank_pos.trans_eq (finrank_ratFunc_eq_of_isFractionRing_tensorProduct hX).symm)
  { carrier := FractionRing (Y ⊗[K] k)
    isAlgebraicBelyiPair := (isAlgebraicBelyiPair_iff_of_constantCompositum_eq_top
      Y.isAlgebraicBelyiPair.isIntegrallyClosedIn
      (constantCompositum_eq_top_of_isFractionRing_tensorProduct (k := K)) hX).mpr
      Y.isAlgebraicBelyiPair }

/-- An algebraic Belyi pair `Y` over `K` is a model over `K` of its base change along `ι`. -/
noncomputable def baseChangeModel :
    letI : Algebra K k := ι.toAlgebra
    Model K (Y.baseChange ι) :=
  letI : Algebra K k := ι.toAlgebra
  haveI : IsDomain (Y ⊗[K] k) :=
    isDomain_tensorProduct_of_isGeometricallyReduced Y.isAlgebraicBelyiPair.isIntegrallyClosedIn k
  { pair := Y
    embedding := algebraMap Y (FractionRing (Y ⊗[K] k))
    embedding_algebraMap c :=
      (IsScalarTower.algebraMap_apply K Y (FractionRing (Y ⊗[K] k)) c).symm.trans
        (IsScalarTower.algebraMap_apply K k (FractionRing (Y ⊗[K] k)) c)
    embedding_algebraMap_X := (algebraMap_ratFuncAlgebraOfTranscendental_X _).symm
    adjoin_range_embedding := (constantCompositum_eq_top_iff_adjoin_range_eq_top Y k
      (FractionRing (Y ⊗[K] k))).mp (constantCompositum_eq_top_of_isFractionRing_tensorProduct
        (k := K)) }

/-- **Base change preserves the degree** of an algebraic Belyi pair. -/
@[simp]
lemma finrank_baseChange :
    Module.finrank (RatFunc k) (Y.baseChange ι) = Module.finrank (RatFunc K) Y := by
  let _ : Algebra K k := ι.toAlgebra
  exact (Y.baseChangeModel ι).finrank_pair.symm

namespace Model

variable [Algebra K k] in
/-- The ring isomorphism `X₁ ≃ X₂` induced by an isomorphism `e : F₀ ≃ F₀'` of models over `K` of
`X₁` and `X₂`: `e ⊗ id` on the base changes to `k`, on their fraction fields `X₁` and `X₂`. -/
noncomputable def ringEquiv (M₁ : Model K X₁) (M₂ : Model K X₂)
    (e : M₁.pair ≃ₐ[RatFunc K] M₂.pair) : X₁ ≃+* X₂ :=
  haveI : IsDomain (M₁.pair ⊗[K] k) := M₁.isDomain_tensorProduct
  haveI : IsDomain (M₂.pair ⊗[K] k) := M₂.isDomain_tensorProduct
  M₁.fractionRingEquiv.symm.trans <| (IsFractionRing.ringEquivOfRingEquiv
    (Algebra.TensorProduct.congr (e.restrictScalars K)
      (AlgEquiv.refl : k ≃ₐ[K] k)).toRingEquiv).trans M₂.fractionRingEquiv

variable [Algebra K k] in
/-- The isomorphism induced by an isomorphism `e` of models is `e` on the models. -/
@[simp]
lemma ringEquiv_embedding (M₁ : Model K X₁) (M₂ : Model K X₂) (e : M₁.pair ≃ₐ[RatFunc K] M₂.pair)
    (y : M₁.pair) : M₁.ringEquiv M₂ e (M₁.embedding y) = M₂.embedding (e y) := by
  simp [ringEquiv]

variable [Algebra K k] in
/-- The isomorphism induced by an isomorphism of models is the identity on the constants. -/
@[simp]
lemma ringEquiv_algebraMap (M₁ : Model K X₁) (M₂ : Model K X₂) (e : M₁.pair ≃ₐ[RatFunc K] M₂.pair)
    (a : k) : M₁.ringEquiv M₂ e (algebraMap k X₁ a) = algebraMap k X₂ a := by
  simp [ringEquiv]

variable [Algebra K k] in
/-- The isomorphism induced by an isomorphism of models is the identity on `k(t)`. -/
lemma ringEquiv_algebraMap_ratFunc (M₁ : Model K X₁) (M₂ : Model K X₂)
    (e : M₁.pair ≃ₐ[RatFunc K] M₂.pair) (r : RatFunc k) :
    M₁.ringEquiv M₂ e (algebraMap (RatFunc k) X₁ r) = algebraMap (RatFunc k) X₂ r := by
  -- Both sides are ring homomorphisms of `r`; compare them on polynomials, on `C` and on `X`.
  have h : ((M₁.ringEquiv M₂ e : X₁ →+* X₂).comp (algebraMap (RatFunc k) X₁)).comp
      (algebraMap (Polynomial k) (RatFunc k)) =
      (algebraMap (RatFunc k) X₂).comp (algebraMap (Polynomial k) (RatFunc k)) := by
    refine Polynomial.ringHom_ext (fun c ↦ ?_) ?_
    · simp only [RingHom.comp_apply, RingHom.coe_coe, RatFunc.algebraMap_C,
        ← RatFunc.algebraMap_eq_C, ← IsScalarTower.algebraMap_apply, ringEquiv_algebraMap]
    · simp only [RingHom.comp_apply, RingHom.coe_coe, RatFunc.algebraMap_X,
        ← M₁.embedding_algebraMap_X, ← M₂.embedding_algebraMap_X, ringEquiv_embedding,
        AlgEquiv.commutes]
  exact RingHom.congr_fun (IsFractionRing.injective_comp_algebraMap h) r

variable [Algebra K k] in
/-- **Isomorphic models give isomorphic pairs**: the isomorphism of pairs `X₁ ≃ X₂` over `k(t)`
induced by an isomorphism of models over `K`. -/
noncomputable def algEquiv (M₁ : Model K X₁) (M₂ : Model K X₂) (e : M₁.pair ≃ₐ[RatFunc K] M₂.pair) :
    X₁ ≃ₐ[RatFunc k] X₂ :=
  AlgEquiv.ofCommutes (M₁.ringEquiv M₂ e) (M₁.ringEquiv_algebraMap_ratFunc M₂ e)

variable [Algebra K k] [Algebra K k'] in
/-- A model over `K` of `X` is a model of its conjugate `X^σ` along `σ : k ≃ k'`, for the embedding
`σ ∘ (K → k)` of `K` into `k'`. -/
noncomputable def conj (M : Model K X₁) (hσ : ∀ c : K, σ (algebraMap K k c) = algebraMap K k' c) :
    Model K (X₁.conj σ) where
  pair := M.pair
  embedding := (X₁.conjRingEquiv σ : X₁ →+* X₁.conj σ).comp M.embedding
  embedding_algebraMap c := by
    rw [RingHom.comp_apply, M.embedding_algebraMap, RingHom.coe_coe, conjRingEquiv_algebraMap, hσ]
  embedding_algebraMap_X := by
    rw [RingHom.comp_apply, M.embedding_algebraMap_X, RingHom.coe_coe,
      conjRingEquiv_algebraMap_ratFunc, RatFunc.mapRingEquiv_X]
  adjoin_range_embedding := by
    rw [RingHom.coe_comp, Set.range_comp, RingHom.coe_coe]
    exact IntermediateField.adjoin_image_eq_top_of_ringEquiv (σ : k →+* k') (X₁.conjRingEquiv σ)
      (X₁.conjRingEquiv_algebraMap σ) M.adjoin_range_embedding

variable [Algebra K k] [Algebra k k'] [Algebra K k'] [IsScalarTower K k k'] in
/-- **Models compose**: a model over `K` of a model over `k` of `Z` is a model of `Z` over `K`. -/
noncomputable def comp {Z : AlgebraicBelyiPair k'} (N : Model k Z) (M : Model K N.pair) :
    Model K Z where
  pair := M.pair
  embedding := N.embedding.comp M.embedding
  embedding_algebraMap c := by
    rw [RingHom.comp_apply, M.embedding_algebraMap, N.embedding_algebraMap,
      ← IsScalarTower.algebraMap_apply K k k']
  embedding_algebraMap_X := by
    rw [RingHom.comp_apply, M.embedding_algebraMap_X, N.embedding_algebraMap_X]
  adjoin_range_embedding := by
    let _ : Algebra N.pair Z := N.embedding.toAlgebra
    let _ : Algebra k Z := ((algebraMap k' Z).comp (algebraMap k k')).toAlgebra
    have : IsScalarTower k k' Z := .of_algebraMap_eq fun _ ↦ rfl
    have : IsScalarTower k N.pair Z := .of_algebraMap_eq fun c ↦ (N.embedding_algebraMap c).symm
    rw [RingHom.coe_comp, Set.range_comp]
    exact adjoin_image_eq_top_of_constantCompositum_eq_top M.adjoin_range_embedding
      ((constantCompositum_eq_top_iff_adjoin_range_eq_top N.pair k' Z).mpr
        N.adjoin_range_embedding)

variable [Algebra K k] in
/-- Two `k(t)`-algebra maps out of a pair agreeing on a model of the pair are equal. -/
lemma algHom_ext {R : Type*} [Semiring R] [Algebra (RatFunc k) R] (M : Model K X₁)
    {f g : X₁ →ₐ[RatFunc k] R} (h : ∀ y : M.pair, f (M.embedding y) = g (M.embedding y)) : f = g :=
  AlgHom.toRingHom_injective <| M.ringHom_ext h fun c ↦ by
    rw [AlgHom.coe_toRingHom, AlgHom.coe_toRingHom, IsScalarTower.algebraMap_apply k (RatFunc k) X₁,
      AlgHom.commutes, AlgHom.commutes]

variable [Algebra K k] in
/-- **Maps of pairs descend to their models along a regular extension**: when `K` is algebraically
closed in `k`, the `K(t)`-algebra maps between models over `K` of `X₁` and `X₂` are the
`k(t)`-algebra maps `X₁ → X₂`, by extending constants (Tau Ceti
`TauCeti.constantExtensionAlgHomEquiv`). -/
noncomputable def algHomEquiv (hK : IsIntegrallyClosedIn K k) (M₁ : Model K X₁) (M₂ : Model K X₂) :
    (M₁.pair →ₐ[RatFunc K] M₂.pair) ≃ (X₁ →ₐ[RatFunc k] X₂) :=
  letI : Algebra M₁.pair X₁ := M₁.embedding.toAlgebra
  letI : Algebra M₂.pair X₂ := M₂.embedding.toAlgebra
  letI : Algebra K X₁ := ((algebraMap k X₁).comp (algebraMap K k)).toAlgebra
  letI : Algebra K X₂ := ((algebraMap k X₂).comp (algebraMap K k)).toAlgebra
  haveI : IsScalarTower K k X₁ := .of_algebraMap_eq fun _ ↦ rfl
  haveI : IsScalarTower K k X₂ := .of_algebraMap_eq fun _ ↦ rfl
  haveI : IsScalarTower K M₁.pair X₁ := .of_algebraMap_eq fun c ↦ (M₁.embedding_algebraMap c).symm
  haveI : IsScalarTower K M₂.pair X₂ := .of_algebraMap_eq fun c ↦ (M₂.embedding_algebraMap c).symm
  constantExtensionAlgHomEquiv hK
    ((constantCompositum_eq_top_iff_adjoin_range_eq_top M₁.pair k X₁).mpr M₁.adjoin_range_embedding)
    ((constantCompositum_eq_top_iff_adjoin_range_eq_top M₂.pair k X₂).mpr M₂.adjoin_range_embedding)
    M₁.embedding_algebraMap_X M₂.embedding_algebraMap_X

variable [Algebra K k] in
/-- The map of pairs extending a map of models is that map on the models. -/
@[simp]
lemma algHomEquiv_apply_embedding (hK : IsIntegrallyClosedIn K k) (M₁ : Model K X₁)
    (M₂ : Model K X₂) (f : M₁.pair →ₐ[RatFunc K] M₂.pair) (y : M₁.pair) :
    M₁.algHomEquiv hK M₂ f (M₁.embedding y) = M₂.embedding (f y) := by
  let _ : Algebra M₁.pair X₁ := M₁.embedding.toAlgebra
  let _ : Algebra M₂.pair X₂ := M₂.embedding.toAlgebra
  let _ : Algebra K X₁ := ((algebraMap k X₁).comp (algebraMap K k)).toAlgebra
  let _ : Algebra K X₂ := ((algebraMap k X₂).comp (algebraMap K k)).toAlgebra
  have : IsScalarTower K k X₁ := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower K k X₂ := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower K M₁.pair X₁ := .of_algebraMap_eq fun c ↦ (M₁.embedding_algebraMap c).symm
  have : IsScalarTower K M₂.pair X₂ := .of_algebraMap_eq fun c ↦ (M₂.embedding_algebraMap c).symm
  exact constantExtensionAlgHomEquiv_apply_algebraMap hK _ _ M₁.embedding_algebraMap_X
    M₂.embedding_algebraMap_X f y

variable [Algebra K k] in
/-- Extending constants carries the identity of a model to the identity. -/
@[simp]
lemma algHomEquiv_id (hK : IsIntegrallyClosedIn K k) (M : Model K X₁) :
    M.algHomEquiv hK M (AlgHom.id (RatFunc K) M.pair) = AlgHom.id (RatFunc k) X₁ :=
  M.algHom_ext fun y ↦ by simp

variable [Algebra K k] in
/-- Extending constants is functorial: it carries a composite of maps of models to the composite of
their extensions. -/
lemma algHomEquiv_comp (hK : IsIntegrallyClosedIn K k) (M₁ : Model K X₁) (M₂ : Model K X₂)
    (M₃ : Model K X₃) (f : M₁.pair →ₐ[RatFunc K] M₂.pair) (g : M₂.pair →ₐ[RatFunc K] M₃.pair) :
    M₁.algHomEquiv hK M₃ (g.comp f) = (M₂.algHomEquiv hK M₃ g).comp (M₁.algHomEquiv hK M₂ f) :=
  M₁.algHom_ext fun y ↦ by simp

variable [Algebra K k] in
/-- **Automorphisms of a pair descend to a model along a regular extension**: when `K` is
algebraically closed in `k`, the automorphism group of a model over `K` of `X` over `K(t)` is that
of `X` over `k(t)` (Tau Ceti `TauCeti.constantExtensionAutMulEquiv`). -/
noncomputable def autMulEquiv (hK : IsIntegrallyClosedIn K k) (M : Model K X₁) :
    (M.pair ≃ₐ[RatFunc K] M.pair) ≃* (X₁ ≃ₐ[RatFunc k] X₁) :=
  letI : Algebra M.pair X₁ := M.embedding.toAlgebra
  letI : Algebra K X₁ := ((algebraMap k X₁).comp (algebraMap K k)).toAlgebra
  haveI : IsScalarTower K k X₁ := .of_algebraMap_eq fun _ ↦ rfl
  haveI : IsScalarTower K M.pair X₁ := .of_algebraMap_eq fun c ↦ (M.embedding_algebraMap c).symm
  constantExtensionAutMulEquiv hK
    ((constantCompositum_eq_top_iff_adjoin_range_eq_top M.pair k X₁).mpr M.adjoin_range_embedding)
    M.embedding_algebraMap_X

variable [Algebra K k] in
/-- The automorphism of a pair extending an automorphism of a model is that automorphism on the
model. -/
@[simp]
lemma autMulEquiv_apply_embedding (hK : IsIntegrallyClosedIn K k) (M : Model K X₁)
    (g : M.pair ≃ₐ[RatFunc K] M.pair) (y : M.pair) :
    M.autMulEquiv hK g (M.embedding y) = M.embedding (g y) := by
  let _ : Algebra M.pair X₁ := M.embedding.toAlgebra
  let _ : Algebra K X₁ := ((algebraMap k X₁).comp (algebraMap K k)).toAlgebra
  have : IsScalarTower K k X₁ := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower K M.pair X₁ := .of_algebraMap_eq fun c ↦ (M.embedding_algebraMap c).symm
  exact constantExtensionAutMulEquiv_apply_algebraMap hK _ M.embedding_algebraMap_X g y

variable [Algebra K k] in
/-- Extending constants commutes with the Galois action on maps: the extension of `g ∘ f`, for an
automorphism `g` of a model of `X₂`, is the extension of `g` composed with that of `f`. -/
lemma algHomEquiv_smul (hK : IsIntegrallyClosedIn K k) (M₁ : Model K X₁) (M₂ : Model K X₂)
    (g : M₂.pair ≃ₐ[RatFunc K] M₂.pair) (f : M₁.pair →ₐ[RatFunc K] M₂.pair) :
    M₁.algHomEquiv hK M₂ (g • f) = M₂.autMulEquiv hK g • M₁.algHomEquiv hK M₂ f :=
  M₁.algHom_ext fun y ↦ by simp

end Model

namespace IsoClass

/-- The **base change** of isomorphism classes of algebraic Belyi pairs along a field embedding
`ι : K → k`: the class of the base change of any representative. -/
noncomputable def baseChange : IsoClass K → IsoClass k :=
  letI : Algebra K k := ι.toAlgebra
  lift (fun Y ↦ mk (Y.baseChange ι)) fun Y₁ Y₂ e ↦
    mk_eq_mk ((Y₁.baseChangeModel ι).algEquiv (Y₂.baseChangeModel ι) e)

/-- The base change of the class of a pair is the class of its base change. -/
@[simp]
lemma baseChange_mk : (mk Y).baseChange ι = mk (Y.baseChange ι) :=
  lift_mk _ _ Y

/-- **Base change preserves the degree** of an isomorphism class. -/
@[simp]
lemma degree_baseChange : (c.baseChange ι).degree = c.degree := by
  induction c using ind with
  | h Y => simp

/-- The base change of a class over `K` along `ι` is **defined over `K`**. -/
lemma isDefinedOver_baseChange :
    letI : Algebra K k := ι.toAlgebra
    (c.baseChange ι).IsDefinedOver K := by
  induction c using ind with
  | h Y => exact ⟨Y.baseChange ι, (baseChange_mk ι Y).symm, ⟨Y.baseChangeModel ι⟩⟩

/-- **Conjugating a base change** along `σ : k ≃ k'` is base changing along `σ ∘ ι`. -/
lemma conj_baseChange : (c.baseChange ι).conj σ = c.baseChange ((σ : k →+* k').comp ι) := by
  induction c using ind with
  | h Y =>
    let _ : Algebra K k := ι.toAlgebra
    let _ : Algebra K k' := ((σ : k →+* k').comp ι).toAlgebra
    rw [baseChange_mk, baseChange_mk, conj_mk]
    exact mk_eq_mk (((Y.baseChangeModel ι).conj σ fun _ ↦ rfl).algEquiv
      (Y.baseChangeModel ((σ : k →+* k').comp ι)) AlgEquiv.refl)

/-- **Base change is transitive**: base changing along `ι : K → k`, then along `j : k → k'`, is
base changing along `j ∘ ι`. -/
lemma baseChange_baseChange (j : k →+* k') :
    (c.baseChange ι).baseChange j = c.baseChange (j.comp ι) := by
  induction c using ind with
  | h Y =>
    let _ : Algebra K k := ι.toAlgebra
    let _ : Algebra k k' := j.toAlgebra
    let _ : Algebra K k' := (j.comp ι).toAlgebra
    have : IsScalarTower K k k' := .of_algebraMap_eq fun _ ↦ rfl
    rw [baseChange_mk, baseChange_mk, baseChange_mk]
    exact mk_eq_mk ((((Y.baseChange ι).baseChangeModel j).comp (Y.baseChangeModel ι)).algEquiv
      (Y.baseChangeModel (j.comp ι)) AlgEquiv.refl)

variable {G : Type*} [Group G] [MulSemiringAction G k] in
/-- **The Galois action on a base change** is base changing along the conjugate embedding. -/
lemma smul_baseChange (g : G) :
    g • c.baseChange ι = c.baseChange ((MulSemiringAction.toRingEquiv G k g : k →+* k).comp ι) :=
  c.conj_baseChange ι _

/-- **Base change along a regular extension is injective** on isomorphism classes: when `K` is
algebraically closed in `k` through `ι`, for instance when `K` is algebraically closed, two pairs
over `K` with isomorphic base changes are isomorphic. -/
lemma baseChange_injective (hι : letI : Algebra K k := ι.toAlgebra; IsIntegrallyClosedIn K k) :
    Function.Injective (baseChange ι : IsoClass K → IsoClass k) := by
  let _ : Algebra K k := ι.toAlgebra
  intro c₁ c₂ h
  induction c₁ using ind with
  | h Y₁ =>
    induction c₂ using ind with
    | h Y₂ =>
      rw [baseChange_mk, baseChange_mk, mk_eq_mk_iff] at h
      rcases h with ⟨e⟩
      let M₁ : Model K (Y₁.baseChange ι) := Y₁.baseChangeModel ι
      let M₂ : Model K (Y₂.baseChange ι) := Y₂.baseChangeModel ι
      refine mk_eq_mk (?_ : M₁.pair ≃ₐ[RatFunc K] M₂.pair)
      refine AlgEquiv.ofAlgHom ((M₁.algHomEquiv hι M₂).symm e) ((M₂.algHomEquiv hι M₁).symm e.symm)
        ?_ ?_
      · refine (M₂.algHomEquiv hι M₂).injective ?_
        rw [M₂.algHomEquiv_comp hι M₁ M₂, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
          Model.algHomEquiv_id]
        exact e.comp_symm
      · refine (M₁.algHomEquiv hι M₁).injective ?_
        rw [M₁.algHomEquiv_comp hι M₂ M₁, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
          Model.algHomEquiv_id]
        exact e.symm_comp

end IsoClass

end TauCeti.AlgebraicBelyiPair
