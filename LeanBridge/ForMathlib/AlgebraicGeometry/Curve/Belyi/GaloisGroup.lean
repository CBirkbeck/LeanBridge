import LeanBridge.ForMathlib.AlgebraicGeometry.Curve.Belyi.Analytification
import LeanBridge.ForMathlib.AlgebraicGeometry.Curve.Belyi.MonodromyGroup
import TauCeti.FieldTheory.FunctionField.Belyi.FundamentalGroup
import TauCeti.FieldTheory.Normal.Embeddings

/-!
# The monodromy group of a Belyi map is the Galois group of its Galois closure

Let `X` be an algebraic Belyi pair over `ℂ` of degree `n`, a finite extension of `ℂ(t)`, and let
`L` be a Galois closure of `X / ℂ(t)`. The Galois group `Gal(L / ℂ(t))` permutes the `n`
embeddings of `X` into `L`, faithfully. This file shows that, once these embeddings are numbered
suitably, its image in `Perm (Fin n)` is the monodromy group of any permutation triple of `X`
(LMFDB `belyi.group`): the geometric monodromy group of a Belyi map is the Galois group of the
corresponding extension of function fields.

The proof goes through the analytic Belyi pairs of `X` and of a Galois Belyi pair `Y` containing
`X` (`LeanBridge/ForMathlib/AlgebraicGeometry/Curve/Belyi/Analytification.lean`). Embeddings
`X → Y` are morphisms from the analytic pair of `Y` to that of `X`, and `Gal(Y / ℂ(t))` acts on
them by precomposition with automorphisms of the analytic pair of `Y`, which is regular. The
topological comparison of `LeanBridge/ForMathlib/AlgebraicGeometry/Curve/Belyi/MonodromyGroup.lean`
identifies the resulting permutations with the monodromy permutations of `X`. The Galois closure
itself is an algebraic Belyi pair (`TauCeti.IsAlgebraicBelyiPair.normalClosure`).

## Main definitions

* `TauCeti.AlgebraicBelyiPair.algHomEquivHom`: embeddings of function fields are morphisms of
  analytic Belyi pairs in the opposite direction.
* `TauCeti.AlgebraicBelyiPair.isoOfAlgEquiv`: the automorphism of the analytic pair attached to an
  automorphism of the function field.
* `TauCeti.AlgebraicBelyiPair.galoisClosure`: the Galois closure of an algebraic Belyi pair, an
  algebraic Belyi pair.

## Main results

* `TauCeti.AlgebraicBelyiPair.algHomEquivHom_smul`: the Galois action on embeddings is
  precomposition with automorphisms of the analytic pair.
* `TauCeti.AlgebraicBelyiPair.isRegular_toAnalyticBelyiPair`: the analytic pair of a Galois Belyi
  pair is regular.
* `TauCeti.AlgebraicBelyiPair.exists_equiv_range_permutationRepresentation_eq` and
  `TauCeti.AlgebraicBelyiPair.exists_equiv_range_permutationRepresentation_eq_monodromyGroup`: the
  Galois group of a Galois Belyi pair containing `X` permutes the embeddings of `X` as the
  monodromy group of a permutation triple of `X`.
* `TauCeti.AlgebraicBelyiPair.injective_permutationRepresentation_of_isNormalClosure` and
  `TauCeti.AlgebraicBelyiPair.exists_equiv_range_permutationRepresentation_eq_of_isNormalClosure`:
  the Galois group of a Galois closure of `X` acts faithfully on the embeddings of `X`, as the
  monodromy group of `X`, a permutation group of degree `n` (LMFDB `belyi.group`).

## References

* E. Girondo and G. González-Diez, *Introduction to Compact Riemann Surfaces and Dessins
  d'Enfants*, LMS Student Texts 79, Cambridge University Press, 2012, §2.8 and §4.3.
* H. Völklein, *Groups as Galois Groups*, Cambridge Studies in Advanced Mathematics 53, Cambridge
  University Press, 1996, Chapter 5.
-/

open Algebra Function TauCeti AnalyticBelyiPair RiemannSurface ThricePuncturedSphere

namespace TauCeti.AlgebraicBelyiPair

variable {X Y : AlgebraicBelyiPair ℂ} (g : Y ≃ₐ[RatFunc ℂ] Y) {n : ℕ} {t : PermutationTriple n}
  (L : Type*) [Field L] [Algebra (RatFunc ℂ) L] [IsNormalClosure (RatFunc ℂ) X L]

variable (X Y) in
/-- **Embeddings of function fields are morphisms of analytic Belyi pairs**, in the opposite
direction: a `ℂ(t)`-algebra map `X → Y` is the pullback of meromorphic functions along a unique
morphism from the analytic Belyi pair of `Y` to that of `X`. -/
noncomputable def algHomEquivHom :
    (X →ₐ[RatFunc ℂ] Y) ≃ Y.toAnalyticBelyiPair.Hom X.toAnalyticBelyiPair :=
  (AlgEquiv.arrowCongr X.toAnalyticBelyiPairAlgEquiv.symm Y.toAnalyticBelyiPairAlgEquiv.symm).trans
    AnalyticBelyiPair.homEquivAlgHom.symm

/-- The automorphism of the analytic Belyi pair of `Y` whose pullback of meromorphic functions is a
given `ℂ(t)`-automorphism of `Y`. -/
noncomputable def isoOfAlgEquiv : Y.toAnalyticBelyiPair.Iso Y.toAnalyticBelyiPair :=
  .ofAlgEquiv ((Y.toAnalyticBelyiPairAlgEquiv.trans g).trans Y.toAnalyticBelyiPairAlgEquiv.symm)

/-- Every automorphism of the analytic Belyi pair of `Y` comes from a `ℂ(t)`-automorphism of `Y`. -/
lemma isoOfAlgEquiv_surjective : Surjective (isoOfAlgEquiv (Y := Y)) := fun a ↦
  ⟨(Y.toAnalyticBelyiPairAlgEquiv.symm.trans a.toAlgEquiv).trans Y.toAnalyticBelyiPairAlgEquiv,
    (congrArg Iso.ofAlgEquiv (AlgEquiv.ext fun _ ↦ by simp)).trans a.ofAlgEquiv_toAlgEquiv⟩

/-- **The Galois action on embeddings is precomposition with automorphisms of the analytic Belyi
pair.** -/
lemma algHomEquivHom_smul (φ : X →ₐ[RatFunc ℂ] Y) :
    algHomEquivHom X Y (g • φ) = (algHomEquivHom X Y φ).comp (isoOfAlgEquiv g).toHom := by
  refine AnalyticBelyiPair.homEquivAlgHom.injective ?_
  rw [AnalyticBelyiPair.homEquivAlgHom_apply, AnalyticBelyiPair.homEquivAlgHom_apply,
    Hom.toAlgHom_comp, ← Iso.toAlgHom_toAlgEquiv, isoOfAlgEquiv, Iso.toAlgEquiv_ofAlgEquiv]
  ext x
  simp [algHomEquivHom]

variable [IsGalois (RatFunc ℂ) Y] in
/-- **The analytic Belyi pair of a Galois extension of `ℂ(t)` is regular**: it has as many
automorphisms as its degree. -/
lemma isRegular_toAnalyticBelyiPair : Y.toAnalyticBelyiPair.IsRegular := by
  rw [AnalyticBelyiPair.isRegular_iff, Y.degree_β_toAnalyticBelyiPair,
    ← IsGalois.card_aut_eq_finrank]
  exact Nat.card_congr (AnalyticBelyiPair.isoEquivAlgEquiv.trans
    (AlgEquiv.autCongr Y.toAnalyticBelyiPairAlgEquiv).toEquiv)

variable [Nonempty (X →ₐ[RatFunc ℂ] Y)] in
/-- If `Y` is normal over `ℂ(t)` and `X` embeds into `Y`, there are `deg X` morphisms from the
analytic Belyi pair of `Y` to that of `X`. -/
lemma natCard_hom [Normal (RatFunc ℂ) Y] :
    Nat.card (Y.toAnalyticBelyiPair.Hom X.toAnalyticBelyiPair) =
      degree X.toAnalyticBelyiPair.β := by
  rw [X.degree_β_toAnalyticBelyiPair, ← Nat.card_congr (algHomEquivHom X Y),
    Nat.card_eq_fintype_card, AlgHom.card_of_normal]

variable [IsGalois (RatFunc ℂ) Y] [Nonempty (X →ₐ[RatFunc ℂ] Y)] in
/-- **The Galois group of a Galois Belyi pair `Y` containing `X` permutes the embeddings of `X` as
the monodromy group of `X`**: for a numbering `ν` of the fibre over `1/2` of the analytic Belyi
pair of `X`, the embeddings `X → Y` can be numbered so that the image of `Gal(Y / ℂ(t))` in
`Perm (Fin n)` is the monodromy group of the monodromy triple. -/
lemma exists_equiv_range_permutationRepresentation_eq
    (ν : X.toAnalyticBelyiPair.restrict ⁻¹' {basePt} ≃ Fin n) : ∃ e : (X →ₐ[RatFunc ℂ] Y) ≃ Fin n,
      (Equiv.permutationRepresentation (G := Y ≃ₐ[RatFunc ℂ] Y) e).range =
        (X.toAnalyticBelyiPair.isCoveringMap_restrict.monodromyTriple ν).monodromyGroup := by
  have hcard : Nat.card (Y.toAnalyticBelyiPair.Hom X.toAnalyticBelyiPair) =
      degree X.toAnalyticBelyiPair.β :=
    natCard_hom
  rcases Y.toAnalyticBelyiPair.nonempty_restrict_preimage_singleton_equiv basePt with ⟨νY⟩
  have hY : 0 < degree Y.toAnalyticBelyiPair.β := by
    rw [Y.degree_β_toAnalyticBelyiPair]
    exact Module.finrank_pos
  let q : Y.toAnalyticBelyiPair.restrict ⁻¹' {basePt} := νY.symm ⟨0, hY⟩
  let Θ : (X →ₐ[RatFunc ℂ] Y) ≃ X.toAnalyticBelyiPair.restrict ⁻¹' {basePt} :=
    (algHomEquivHom X Y).trans (.ofBijective _ (Hom.bijective_fiberApply q hcard.ge))
  have hΘ (φ : X →ₐ[RatFunc ℂ] Y) : Θ φ = (algHomEquivHom X Y φ).fiberApply q := rfl
  have key : (Equiv.permutationRepresentation (G := Y ≃ₐ[RatFunc ℂ] Y) Θ).range =
      (X.toAnalyticBelyiPair.isCoveringMap_restrict.monodromyPerm basePt).range := by
    ext σ
    rw [AnalyticBelyiPair.mem_range_monodromyPerm_iff q isRegular_toAnalyticBelyiPair hcard,
      MonoidHom.mem_range]
    constructor
    · rintro ⟨g, rfl⟩
      refine ⟨isoOfAlgEquiv g, fun f ↦ ?_⟩
      rcases (algHomEquivHom X Y).surjective f with ⟨φ, rfl⟩
      rw [← algHomEquivHom_smul, ← hΘ, ← hΘ, Equiv.permutationRepresentation_apply,
        Θ.symm_apply_apply]
    · rintro ⟨a, ha⟩
      rcases isoOfAlgEquiv_surjective a with ⟨g, rfl⟩
      refine ⟨g, Equiv.ext fun i ↦ ?_⟩
      rcases Θ.surjective i with ⟨φ, rfl⟩
      rw [Equiv.permutationRepresentation_apply, Θ.symm_apply_apply, hΘ, hΘ, algHomEquivHom_smul,
        ha]
  refine ⟨Θ.trans ν, ?_⟩
  rw [IsCoveringMap.monodromyGroup_monodromyTriple, ← key, ← MonoidHom.range_comp]
  rfl

variable [IsGalois (RatFunc ℂ) Y] [Nonempty (X →ₐ[RatFunc ℂ] Y)] in
/-- **The Galois group of a Galois Belyi pair `Y` containing `X` permutes the embeddings of `X` as
the monodromy group of `X`**: for every permutation triple `t` of `X`, the embeddings `X → Y` can
be numbered so that the image of `Gal(Y / ℂ(t))` in `Perm (Fin n)` is the monodromy group of
`t`. -/
lemma exists_equiv_range_permutationRepresentation_eq_monodromyGroup
    (ht : (IsoClass.mk X).IsMonodromyTriple t) : ∃ e : (X →ₐ[RatFunc ℂ] Y) ≃ Fin n,
      (Equiv.permutationRepresentation (G := Y ≃ₐ[RatFunc ℂ] Y) e).range = t.monodromyGroup := by
  have hP : degree X.toAnalyticBelyiPair.β = n := by
    rw [X.degree_β_toAnalyticBelyiPair, ← IsoClass.degree_mk, ht.1]
  rcases X.toAnalyticBelyiPair.nonempty_restrict_preimage_singleton_equiv basePt with ⟨ν⟩
  rcases exists_equiv_range_permutationRepresentation_eq (Y := Y) (ν.trans (finCongr hP)) with
    ⟨e, he⟩
  have h : (IsoClass.mk X).IsMonodromyTriple
      (X.toAnalyticBelyiPair.isCoveringMap_restrict.monodromyTriple (ν.trans (finCongr hP))) :=
    IsoClass.mk_eq_mk X.toAnalyticBelyiPairAlgEquiv ▸
      IsoClass.isMonodromyTriple_mk_toAlgebraicBelyiPair X.toAnalyticBelyiPair
        (ν.trans (finCongr hP))
  rcases PermutationTriple.equivalent_iff_exists_smul_eq.mp (h.equivalent ht) with ⟨τ, rfl⟩
  refine ⟨e.trans τ, ?_⟩
  rw [PermutationTriple.monodromyGroup_smul, ← he,
    ← Equiv.map_permutationRepresentation_range_conj e (e.trans τ), ← Equiv.trans_assoc,
    Equiv.symm_trans_self, Equiv.refl_trans]
  rfl

variable (X) in
/-- **The Galois closure of an algebraic Belyi pair over `ℂ`**: the normal closure of its function
field in an algebraic closure of `ℂ(t)`, an algebraic Belyi pair by
`TauCeti.IsAlgebraicBelyiPair.normalClosure`. -/
noncomputable def galoisClosure : AlgebraicBelyiPair ℂ where
  carrier := IntermediateField.normalClosure (RatFunc ℂ) X (AlgebraicClosure (RatFunc ℂ))
  isAlgebraicBelyiPair := X.isAlgebraicBelyiPair.normalClosure

instance : IsNormalClosure (RatFunc ℂ) X X.galoisClosure := by
  have : Nonempty (X →ₐ[RatFunc ℂ] AlgebraicClosure (RatFunc ℂ)) := ⟨IsAlgClosed.lift⟩
  exact isNormalClosure_normalClosure _ _ _

instance : IsGalois (RatFunc ℂ) X.galoisClosure where
  to_normal := IsNormalClosure.normal (K := X)

instance : Nonempty (X →ₐ[RatFunc ℂ] X.galoisClosure) :=
  IntermediateField.nonempty_algHom_of_splits fun x ↦ ⟨.of_finite _ x, IsNormalClosure.splits x⟩

/-- **The Galois group of a Galois closure of a Belyi map over `ℂ` acts faithfully on the
embeddings of its function field** (LMFDB `belyi.group`): for a normal closure `L` of the function
field `X` of a Belyi map over `ℂ(t)`, only the identity of `Gal(L / ℂ(t))` fixes every embedding
`X → L`. -/
lemma injective_permutationRepresentation_of_isNormalClosure (e : (X →ₐ[RatFunc ℂ] L) ≃ Fin n) :
    Injective (Equiv.permutationRepresentation (G := L ≃ₐ[RatFunc ℂ] L) e) := by
  have : FaithfulSMul (L ≃ₐ[RatFunc ℂ] L) (X →ₐ[RatFunc ℂ] L) :=
    FieldTheory.faithfulSMul_of_normalClosure_eq_top (IsAlgebraic.isNormalClosure_iff.mp ‹_›).2
  exact Equiv.permutationRepresentation_injective e

/-- **The Galois group of a Galois closure of a Belyi map over `ℂ` is its monodromy group**
(LMFDB `belyi.group`). Let `L` be a normal closure of the function field `X` of a Belyi map of
degree `n` over `ℂ(t)` and `t` a permutation triple of the map. The Galois group `Gal(L / ℂ(t))`
acts faithfully on the `n` embeddings `X → L`
(`TauCeti.AlgebraicBelyiPair.injective_permutationRepresentation_of_isNormalClosure`), and these
can be numbered so that its image in `Perm (Fin n)` is the monodromy group of `t`. -/
lemma exists_equiv_range_permutationRepresentation_eq_of_isNormalClosure
    (ht : (IsoClass.mk X).IsMonodromyTriple t) : ∃ e : (X →ₐ[RatFunc ℂ] L) ≃ Fin n,
      (Equiv.permutationRepresentation (G := L ≃ₐ[RatFunc ℂ] L) e).range = t.monodromyGroup := by
  rcases exists_equiv_range_permutationRepresentation_eq_monodromyGroup (Y := X.galoisClosure) ht
    with ⟨e, he⟩
  let ε : L ≃ₐ[RatFunc ℂ] X.galoisClosure := IsNormalClosure.equiv (K := X)
  refine ⟨(AlgEquiv.arrowCongr AlgEquiv.refl ε).trans e, ?_⟩
  have hcomp : Equiv.permutationRepresentation (G := L ≃ₐ[RatFunc ℂ] L)
      ((AlgEquiv.arrowCongr AlgEquiv.refl ε).trans e) =
        (Equiv.permutationRepresentation (G := X.galoisClosure ≃ₐ[RatFunc ℂ] X.galoisClosure)
          e).comp (AlgEquiv.autCongr ε).toMonoidHom := by
    refine Equiv.permutationRepresentation_eq_of_map_smul _ fun g φ ↦ ?_
    have h : AlgEquiv.arrowCongr AlgEquiv.refl ε (g • φ) =
        AlgEquiv.autCongr ε g • AlgEquiv.arrowCongr AlgEquiv.refl ε φ :=
      AlgHom.ext fun x ↦ by simp [AlgEquiv.arrowCongr]
    simp [h]
  rw [hcomp, MonoidHom.range_comp, MonoidHom.range_eq_top.mpr (AlgEquiv.autCongr ε).surjective,
    ← MonoidHom.range_eq_map, he]

end TauCeti.AlgebraicBelyiPair
