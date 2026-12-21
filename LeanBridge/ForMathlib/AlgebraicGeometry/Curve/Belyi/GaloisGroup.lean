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
* `TauCeti.AlgebraicBelyiPair.galoisClosure`: the Galois closure of an algebraic Belyi pair over an
  algebraically closed field, an algebraic Belyi pair.

## Main results

* `IsNormalClosure.injective_permutationRepresentation`: the Galois group of a normal closure acts
  faithfully on the embeddings.
* `TauCeti.AlgebraicBelyiPair.algHomEquivHom_smul`: the Galois action on embeddings is
  precomposition with automorphisms of the analytic pair.
* `TauCeti.AlgebraicBelyiPair.isRegular_toAnalyticBelyiPair`: the analytic pair of a Galois Belyi
  pair is regular.
* `TauCeti.AlgebraicBelyiPair.exists_equiv_range_permutationRepresentation_eq` and
  `TauCeti.AlgebraicBelyiPair.exists_equiv_range_permutationRepresentation_eq_monodromyGroup`: the
  Galois group of a Galois Belyi pair containing `X` permutes the embeddings of `X` as the
  monodromy group of a permutation triple of `X`.
* `TauCeti.AlgebraicBelyiPair.exists_equiv_range_permutationRepresentation_eq_of_isNormalClosure`:
  the Galois group of a Galois closure of `X` permutes the embeddings of `X` as the monodromy group
  of `X`, a permutation group of degree `n` (LMFDB `belyi.group`).

## References

* E. Girondo and G. González-Diez, *Introduction to Compact Riemann Surfaces and Dessins
  d'Enfants*, LMS Student Texts 79, Cambridge University Press, 2012, §2.8 and §4.3.
* H. Völklein, *Groups as Galois Groups*, Cambridge Studies in Advanced Mathematics 53, Cambridge
  University Press, 1996, Chapter 5.
-/

open Algebra Function TauCeti AnalyticBelyiPair RiemannSurface ThricePuncturedSphere

/-- Numbering through an equivariant bijection does not change the image of a group in the
permutations: for `ψ : G ≃* H` and `φ : α ≃ β` with `φ (g • a) = ψ g • φ a`, the image of `G`
acting on `α`, numbered by `φ.trans e`, is the image of `H` acting on `β`, numbered by `e`. -/
lemma Equiv.range_permutationRepresentation_trans {G H α β γ : Type*} [Group G] [Group H]
    [MulAction G α] [MulAction H β] (φ : α ≃ β) (ψ : G ≃* H) (h : ∀ g a, φ (g • a) = ψ g • φ a)
    (e : β ≃ γ) : ((φ.trans e).permutationRepresentation (G := G)).range =
      (e.permutationRepresentation (G := H)).range := by
  have hφ : (φ.trans e).permutationRepresentation (G := G) =
      (e.permutationRepresentation (G := H)).comp ψ.toMonoidHom :=
    permutationRepresentation_eq_of_map_smul _ fun g a ↦ by simp [h]
  rw [hφ, MonoidHom.range_comp, MonoidHom.range_eq_top.mpr ψ.surjective, ← MonoidHom.range_eq_map]

/-- **The Galois group of a normal closure acts faithfully on the embeddings**: for a normal closure
`M` of an algebraic extension `E / F`, only the identity of `Gal(M / F)` fixes every embedding
`E → M`. For the function field `E` of a Belyi map over `F = k(t)`, the geometric Galois group is
thus a permutation group on the `d` embeddings (LMFDB `belyi.group`). -/
lemma IsNormalClosure.injective_permutationRepresentation {F E M α : Type*} [Field F] [Field E]
    [Field M] [Algebra F E] [Algebra F M] [Algebra.IsAlgebraic F E] [IsNormalClosure F E M]
    (e : (E →ₐ[F] M) ≃ α) : Injective (e.permutationRepresentation (G := M ≃ₐ[F] M)) := by
  have : FaithfulSMul (M ≃ₐ[F] M) (E →ₐ[F] M) :=
    FieldTheory.faithfulSMul_of_normalClosure_eq_top (IsAlgebraic.isNormalClosure_iff.mp ‹_›).2
  exact e.permutationRepresentation_injective

namespace TauCeti.AlgebraicBelyiPair

variable {k : Type*} [Field k] [CharZero k] [IsAlgClosed k] (Z : AlgebraicBelyiPair k)
  {X Y : AlgebraicBelyiPair ℂ} (g : Y ≃ₐ[RatFunc ℂ] Y) {n : ℕ} {t : PermutationTriple n}
  (L : Type*) [Field L] [Algebra (RatFunc ℂ) L] [IsNormalClosure (RatFunc ℂ) X L]

variable (X Y) in
/-- **Embeddings of function fields are morphisms of analytic Belyi pairs**, in the opposite
direction: a `ℂ(t)`-algebra map `X → Y` is the pullback of meromorphic functions along a unique
morphism from the analytic Belyi pair of `Y` to that of `X`. -/
noncomputable def algHomEquivHom :
    (X →ₐ[RatFunc ℂ] Y) ≃ Y.toAnalyticBelyiPair.Hom X.toAnalyticBelyiPair :=
  (X.toAnalyticBelyiPairAlgEquiv.symm.arrowCongr Y.toAnalyticBelyiPairAlgEquiv.symm).trans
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
  exact Nat.card_congr
    (AnalyticBelyiPair.isoEquivAlgEquiv.trans Y.toAnalyticBelyiPairAlgEquiv.autCongr.toEquiv)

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
      (e.permutationRepresentation (G := Y ≃ₐ[RatFunc ℂ] Y)).range =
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
  have key : (Θ.permutationRepresentation (G := Y ≃ₐ[RatFunc ℂ] Y)).range =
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
      (e.permutationRepresentation (G := Y ≃ₐ[RatFunc ℂ] Y)).range = t.monodromyGroup := by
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
    ← e.map_permutationRepresentation_range_conj (e.trans τ), ← Equiv.trans_assoc,
    Equiv.symm_trans_self, Equiv.refl_trans]
  rfl

/-- **The Galois closure of an algebraic Belyi pair** over an algebraically closed field `k`: the
normal closure of its function field in an algebraic closure of `k(t)`, an algebraic Belyi pair by
`TauCeti.IsAlgebraicBelyiPair.normalClosure`. -/
noncomputable def galoisClosure : AlgebraicBelyiPair k where
  carrier := IntermediateField.normalClosure (RatFunc k) Z (AlgebraicClosure (RatFunc k))
  isAlgebraicBelyiPair := Z.isAlgebraicBelyiPair.normalClosure

instance : IsNormalClosure (RatFunc k) Z Z.galoisClosure := by
  have : Nonempty (Z →ₐ[RatFunc k] AlgebraicClosure (RatFunc k)) := ⟨IsAlgClosed.lift⟩
  exact isNormalClosure_normalClosure _ _ _

instance : IsGalois (RatFunc k) Z.galoisClosure where
  to_normal := IsNormalClosure.normal (K := Z)

instance : Nonempty (Z →ₐ[RatFunc k] Z.galoisClosure) :=
  IntermediateField.nonempty_algHom_of_splits fun x ↦ ⟨.of_finite _ x, IsNormalClosure.splits x⟩

/-- **The Galois group of a Galois closure of a Belyi map over `ℂ` is its monodromy group**
(LMFDB `belyi.group`). Let `L` be a normal closure of the function field `X` of a Belyi map of
degree `n` over `ℂ(t)` and `t` a permutation triple of the map. The Galois group `Gal(L / ℂ(t))`
acts faithfully on the `n` embeddings `X → L`
(`IsNormalClosure.injective_permutationRepresentation`), and these can be numbered so that its image
in `Perm (Fin n)` is the monodromy group of `t`. -/
lemma exists_equiv_range_permutationRepresentation_eq_of_isNormalClosure
    (ht : (IsoClass.mk X).IsMonodromyTriple t) : ∃ e : (X →ₐ[RatFunc ℂ] L) ≃ Fin n,
      (e.permutationRepresentation (G := L ≃ₐ[RatFunc ℂ] L)).range = t.monodromyGroup := by
  rcases exists_equiv_range_permutationRepresentation_eq_monodromyGroup (Y := X.galoisClosure) ht
    with ⟨e, he⟩
  let ε : L ≃ₐ[RatFunc ℂ] X.galoisClosure := IsNormalClosure.equiv (K := X)
  exact ⟨_, ((AlgEquiv.arrowCongr AlgEquiv.refl ε).range_permutationRepresentation_trans ε.autCongr
    (fun _ _ ↦ AlgHom.ext fun _ ↦ by simp) e).trans he⟩

end TauCeti.AlgebraicBelyiPair
