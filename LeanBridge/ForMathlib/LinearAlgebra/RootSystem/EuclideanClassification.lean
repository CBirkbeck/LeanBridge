import LeanBridge.ForMathlib.LinearAlgebra.RootSystem.EuclideanIrreducible
import TauCeti.LinearAlgebra.RootSystem.Duality
import TauCeti.LinearAlgebra.RootSystem.FiniteType.Classification
import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.LieAlgebra.BaseChange
import TauCeti.LinearAlgebra.RootSystem.Weyl.CartanType

/-!
# The classification of irreducible root systems in Euclidean spaces

LMFDB `lattice.root_lattice` states that the root systems irreducible for the product are classified
by Dynkin diagrams with the standard names `Aₙ` (`n ≥ 1`), `Bₙ` (`n ≥ 2`), `Cₙ` (`n ≥ 3`), `Dₙ`
(`n ≥ 4`), `E₆`, `E₇`, `E₈`, `F₄`, `G₂`, the subscript being the dimension of the lattice, and that
the small indices are omitted because `B₁ = A₁`, `C₂ = B₂` and `D₃ = A₃`.

The classification is Tau Ceti's Cartan-Killing classification of irreducible reduced
crystallographic finite root pairings (`TauCeti.classifiedDynkinType`, the type of a base, and
`RootPairing.Base.nonempty_equiv_iff_classifiedDynkinType_eq`), carried to the knowl's root systems
through `IsEuclideanRootSystem.toRootPairing` and
`IsEuclideanRootSystem.isProdIrreducible_iff`:

* every irreducible root system has a valid Dynkin type, the Cartan type of each of its bases and
  the only valid one;
* two irreducible root systems are isomorphic exactly when their Dynkin types agree;
* every valid Dynkin type `t` is the type of an irreducible root system in `ℝⁿ`, `n` the rank of
  `t`: the roots of Tau Ceti's model `TauCeti.DynkinType.rootSystemBaseChange`, in the Euclidean
  space of its canonical invariant form (`RootPairing.euclideanRoots`);
* the rank of the type, its subscript, is the dimension of the root lattice.

A Dynkin type names its Cartan matrix up to relabelling (`TauCeti.HasCartanType`). The matrices of
`B₁` and `A₁`, of `C₂` and `B₂`, and of `D₃` and `A₃` agree up to relabelling (Mathlib's
`CartanMatrix.B_one` and `CartanMatrix.D_three'`, Tau Ceti's
`TauCeti.DynkinType.cartanMatrix_C_two_apply_eq_cartanMatrix_B_two`), so a base has type `B₁`
exactly when it has type `A₁`, and so on (for `C₂` and `B₂` this is Tau Ceti's
`TauCeti.hasCartanType_C_two_iff_B_two`); root systems with bases of the same Cartan type are
isomorphic (`TauCeti.nonempty_equiv_of_hasCartanType`).

## Main definitions

* `IsEuclideanRootSystem.dynkinType` (LMFDB `lattice.root_lattice`): the Dynkin type of an
  irreducible root system.
* `TauCeti.DynkinType.euclideanRootSystem` (LMFDB `lattice.root_lattice`): the root system of a
  valid Dynkin type, in `ℝⁿ`.

## Main results

* `IsEuclideanRootSystem.valid_dynkinType`, `IsEuclideanRootSystem.hasCartanType_dynkinType` and
  `IsEuclideanRootSystem.dynkinType_eq_of_hasCartanType`: the Dynkin type is valid, it is the type
  of every base, and it is the only valid one.
* `IsEuclideanRootSystem.isomorphic_iff_dynkinType_eq` (LMFDB `lattice.root_lattice`): irreducible
  root systems are isomorphic exactly when their Dynkin types agree.
* `TauCeti.DynkinType.dynkinType_euclideanRootSystem` (LMFDB `lattice.root_lattice`): every valid
  Dynkin type is the type of an irreducible root system in `ℝⁿ`, `n` its rank.
* `IsEuclideanRootSystem.rank_dynkinType` (LMFDB `lattice.root_lattice`): the subscript of the type
  is the dimension of the root lattice.
* `RootPairing.Base.hasCartanType_B_one_iff` and `RootPairing.Base.hasCartanType_D_three_iff`
  (LMFDB `lattice.root_lattice`): `B₁ = A₁` and `D₃ = A₃`; `C₂ = B₂` is Tau Ceti's
  `TauCeti.hasCartanType_C_two_iff_B_two`.
* `IsEuclideanRootSystem.isomorphic_of_hasCartanType`: root systems with bases of the same Cartan
  type are isomorphic.
* `IsEuclideanRootSystem.image` and `IsEuclideanRootSystem.isProdIrreducible_of_isomorphic`: the
  image of a root system under a linear isometry is a root system, and irreducibility is invariant
  under isomorphism.
* `RootPairing.isProdIrreducible_euclideanRoots_iff`: the roots of a root system over `ℝ` in a
  Euclidean space are irreducible for the product exactly when the root system is irreducible.

## References

* N. Bourbaki, *Lie Groups and Lie Algebras, Chapters 4-6*, Ch. VI, §4, and plates I-IX.
* J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*, §11.
-/

open Module Set TauCeti EuclideanRootSystem

open scoped RealInnerProductSpace

namespace RootPairing.Base

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  {P : RootPairing ι R M N} [P.IsCrystallographic] (b : P.Base)

lemma hasCartanType_iff_of_reindex_eq {t t' : DynkinType} (e : Fin t.rank ≃ Fin t'.rank)
    (he : t.cartanMatrix.reindex e e = t'.cartanMatrix) :
    HasCartanType P b t ↔ HasCartanType P b t' := by
  refine ⟨fun ⟨f, hf⟩ ↦ ⟨f.trans e, fun i j ↦ ?_⟩, fun ⟨f, hf⟩ ↦ ⟨f.trans e.symm, fun i j ↦ ?_⟩⟩
  · rw [hf, ← he, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.trans_apply,
      Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  · rw [hf, ← he, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.trans_apply,
      Equiv.trans_apply]

/-- **`B₁ = A₁`** (LMFDB `lattice.root_lattice`): a base has Cartan type `B₁` exactly when it has
Cartan type `A₁`, the two Cartan matrices being equal (Mathlib's `CartanMatrix.B_one`). -/
lemma hasCartanType_B_one_iff : HasCartanType P b (.B 1) ↔ HasCartanType P b (.A 1) :=
  b.hasCartanType_iff_of_reindex_eq (.refl _) CartanMatrix.B_one

/-- **`D₃ = A₃`** (LMFDB `lattice.root_lattice`): a base has Cartan type `D₃` exactly when it has
Cartan type `A₃`, the fork of `D₃` being the path of `A₃` with its middle node first (Mathlib's
`CartanMatrix.D_three'`). -/
lemma hasCartanType_D_three_iff : HasCartanType P b (.D 3) ↔ HasCartanType P b (.A 3) :=
  b.hasCartanType_iff_of_reindex_eq (c[0, 1] : Equiv.Perm (Fin 3)) CartanMatrix.D_three'

end RootPairing.Base

universe u v

variable {E : Type u} {E' : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup E'] [InnerProductSpace ℝ E']

namespace IsEuclideanRootSystem

variable {Φ : Set E} {Φ' : Set E'}

/-- **The image of a root system under a linear isometry is a root system.** -/
lemma image (h : IsEuclideanRootSystem Φ) (f : E ≃ₗᵢ[ℝ] E') : IsEuclideanRootSystem (f '' Φ) where
  finite := h.finite.image f
  zero_notMem := by
    rintro ⟨α, hα, hα0⟩
    exact h.ne_zero hα (f.map_eq_zero_iff.mp hα0)
  span_eq_top := by
    rw [← LinearIsometryEquiv.coe_toLinearEquiv, ← LinearEquiv.coe_toLinearMap,
      Submodule.span_image, h.span_eq_top, Submodule.map_top, LinearEquiv.range]
  eq_or_eq_neg_of_smul_mem := by
    rintro _ ⟨α, hα, rfl⟩ c ⟨β, hβ, hβα⟩
    have hβ' : β = c • α := f.injective (hβα.trans (map_smul f c α).symm)
    rcases h.eq_or_eq_neg_of_smul_mem α hα c (hβ' ▸ hβ) with hc | hc
    · exact .inl (by rw [← map_smul, hc])
    · exact .inr (by rw [← map_smul, hc, map_neg])
  exists_int_eq := by
    rintro _ ⟨α, hα, rfl⟩ _ ⟨β, hβ, rfl⟩
    simpa only [LinearIsometryEquiv.inner_map_map] using h.exists_int_eq α hα β hβ
  sub_smul_mem := by
    rintro _ ⟨α, hα, rfl⟩ _ ⟨β, hβ, rfl⟩
    refine ⟨_, h.sub_smul_mem α hα β hβ, ?_⟩
    rw [map_sub, map_smul, LinearIsometryEquiv.inner_map_map, LinearIsometryEquiv.inner_map_map]

/-- **Irreducibility for the product is invariant under isomorphism.** -/
lemma isProdIrreducible_of_isomorphic (h : IsEuclideanRootSystem Φ) (h' : IsEuclideanRootSystem Φ')
    (hiso : Isomorphic Φ Φ') (hΦ : IsProdIrreducible Φ) : IsProdIrreducible Φ' := by
  rcases (h.isomorphic_iff h').mp hiso with ⟨e⟩
  rwa [h'.isProdIrreducible_iff, RootPairing.isIrreducible_iff_connected_nonorthogonalGraph,
    ← e.nonorthogonalGraphIso.connected_iff,
    ← RootPairing.isIrreducible_iff_connected_nonorthogonalGraph, ← h.isProdIrreducible_iff]

variable (h : IsEuclideanRootSystem Φ) (hΦ : IsProdIrreducible Φ)

/-- **Root systems with bases of the same Cartan type are isomorphic**, whether or not the type is
valid (`TauCeti.nonempty_equiv_of_hasCartanType`). With `RootPairing.Base.hasCartanType_B_one_iff`,
Tau Ceti's `TauCeti.hasCartanType_C_two_iff_B_two` and `RootPairing.Base.hasCartanType_D_three_iff`,
the root systems of types `B₁`, `C₂` and `D₃` are those of types `A₁`, `B₂` and `A₃`. -/
lemma isomorphic_of_hasCartanType (h' : IsEuclideanRootSystem Φ') (b : h.toRootPairing.Base)
    (b' : h'.toRootPairing.Base) {t : DynkinType} (hb : HasCartanType h.toRootPairing b t)
    (hb' : HasCartanType h'.toRootPairing b' t) : Isomorphic Φ Φ' :=
  have : Finite Φ := h.finite.to_subtype
  have : Finite Φ' := h'.finite.to_subtype
  (h.isomorphic_iff h').mpr (nonempty_equiv_of_hasCartanType b b' t hb hb')

/-- The **Dynkin type** (LMFDB `lattice.root_lattice`) of an irreducible root system: Tau Ceti's
Cartan-Killing type `TauCeti.classifiedDynkinType` of a base of its root pairing, which does not
depend on the base. It is one of `Aₙ` (`n ≥ 1`), `Bₙ` (`n ≥ 2`), `Cₙ` (`n ≥ 3`), `Dₙ` (`n ≥ 4`),
`E₆`, `E₇`, `E₈`, `F₄`, `G₂` (`IsEuclideanRootSystem.valid_dynkinType`). -/
noncomputable def dynkinType : DynkinType :=
  haveI : Finite Φ := h.finite.to_subtype
  haveI : h.toRootPairing.IsIrreducible := h.isProdIrreducible_iff.mp hΦ
  classifiedDynkinType (RootPairing.nonempty_base h.toRootPairing).some

/-- **The Dynkin type of an irreducible root system is valid**: it is one of `Aₙ` (`n ≥ 1`), `Bₙ`
(`n ≥ 2`), `Cₙ` (`n ≥ 3`), `Dₙ` (`n ≥ 4`), `E₆`, `E₇`, `E₈`, `F₄`, `G₂`. -/
lemma valid_dynkinType : (h.dynkinType hΦ).Valid :=
  have : Finite Φ := h.finite.to_subtype
  have : h.toRootPairing.IsIrreducible := h.isProdIrreducible_iff.mp hΦ
  valid_classifiedDynkinType _

/-- **The Dynkin type is the Cartan type of every base** of the root pairing. -/
lemma hasCartanType_dynkinType (b : h.toRootPairing.Base) :
    HasCartanType h.toRootPairing b (h.dynkinType hΦ) :=
  have : Finite Φ := h.finite.to_subtype
  have : h.toRootPairing.IsIrreducible := h.isProdIrreducible_iff.mp hΦ
  (hasCartanType_classifiedDynkinType _).of_base b

/-- **The Dynkin type is the only valid Cartan type of a base.** -/
lemma dynkinType_eq_of_hasCartanType (b : h.toRootPairing.Base) {t : DynkinType} (ht : t.Valid)
    (hb : HasCartanType h.toRootPairing b t) : h.dynkinType hΦ = t :=
  have : Finite Φ := h.finite.to_subtype
  have : h.toRootPairing.IsIrreducible := h.isProdIrreducible_iff.mp hΦ
  (hb.of_base (RootPairing.nonempty_base h.toRootPairing).some).classifiedDynkinType_eq ht

/-- **Irreducible root systems are classified by their Dynkin types** (LMFDB
`lattice.root_lattice`): two irreducible root systems are isomorphic exactly when their Dynkin
types agree. -/
lemma isomorphic_iff_dynkinType_eq (h' : IsEuclideanRootSystem Φ') (hΦ' : IsProdIrreducible Φ') :
    Isomorphic Φ Φ' ↔ h.dynkinType hΦ = h'.dynkinType hΦ' :=
  have : Finite Φ := h.finite.to_subtype
  have : h.toRootPairing.IsIrreducible := h.isProdIrreducible_iff.mp hΦ
  have : Finite Φ' := h'.finite.to_subtype
  have : h'.toRootPairing.IsIrreducible := h'.isProdIrreducible_iff.mp hΦ'
  (h.isomorphic_iff h').trans <|
    (RootPairing.nonempty_base h.toRootPairing).some.nonempty_equiv_iff_classifiedDynkinType_eq _

/-- **The subscript of the Dynkin type is the dimension of the lattice** (LMFDB
`lattice.root_lattice`): the rank of the Dynkin type of an irreducible root system, the subscript
of `Aₙ`, `Bₙ`, `Cₙ`, `Dₙ`, `E₆`, `E₇`, `E₈`, `F₄`, `G₂`, is the rank of its root lattice. -/
lemma rank_dynkinType : (h.dynkinType hΦ).rank = finrank ℤ (rootLattice Φ) := by
  have : Finite Φ := h.finite.to_subtype
  have : h.toRootPairing.IsIrreducible := h.isProdIrreducible_iff.mp hΦ
  rw [h.finrank_rootLattice, finrank_eq_card_basis
    (RootPairing.nonempty_base h.toRootPairing).some.toWeightBasis, Fintype.card_coe]
  exact rank_classifiedDynkinType _

end IsEuclideanRootSystem

namespace RootPairing

variable {ι M N : Type*} [AddCommGroup M] [Module ℝ M] [AddCommGroup N] [Module ℝ N]
  (P : RootPairing ι ℝ M N) [Fintype ι] [P.IsRootSystem] [P.IsCrystallographic] [P.IsReduced]

/-- **The roots of a finite crystallographic reduced root system over `ℝ` are irreducible for the
product exactly when the root system is irreducible.** -/
lemma isProdIrreducible_euclideanRoots_iff :
    IsProdIrreducible P.euclideanRoots ↔ P.IsIrreducible := by
  rw [P.isEuclideanRootSystem_euclideanRoots.isProdIrreducible_iff,
    isIrreducible_iff_connected_nonorthogonalGraph,
    ← P.equivToRootPairingEuclideanRoots.nonorthogonalGraphIso.connected_iff,
    ← isIrreducible_iff_connected_nonorthogonalGraph]

variable [P.IsIrreducible]

lemma dynkinType_euclideanRoots (b : P.Base) {t : DynkinType} (ht : t.Valid)
    (hb : HasCartanType P b t) : P.isEuclideanRootSystem_euclideanRoots.dynkinType
      (P.isProdIrreducible_euclideanRoots_iff.mpr inferInstance) = t :=
  P.isEuclideanRootSystem_euclideanRoots.dynkinType_eq_of_hasCartanType _ _ ht
    (hb.map P.equivToRootPairingEuclideanRoots)

end RootPairing

namespace TauCeti.DynkinType

variable (t : DynkinType) (ht : t.Valid)

/-- The **root system of a valid Dynkin type** `t` (LMFDB `lattice.root_lattice`) in `ℝⁿ`, `n` the
rank of `t`: the roots of Tau Ceti's model `TauCeti.DynkinType.rootSystemBaseChange` over `ℝ`, in
the Euclidean space of its canonical invariant form (`RootPairing.euclideanRoots`). -/
noncomputable def euclideanRootSystem : Set (EuclideanSpace ℝ (Fin t.rank)) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finCongr (finrank_fin_fun ℝ)) ''
    (t.rootSystemBaseChange ht ℝ).euclideanRoots

lemma isomorphic_euclideanRoots_euclideanRootSystem :
    Isomorphic (t.rootSystemBaseChange ht ℝ).euclideanRoots (t.euclideanRootSystem ht) :=
  ⟨LinearIsometryEquiv.toLinearEquiv _, rfl⟩

lemma isEuclideanRootSystem_euclideanRootSystem :
    IsEuclideanRootSystem (t.euclideanRootSystem ht) :=
  (t.rootSystemBaseChange ht ℝ).isEuclideanRootSystem_euclideanRoots.image _

lemma isProdIrreducible_euclideanRootSystem : IsProdIrreducible (t.euclideanRootSystem ht) := by
  have h₀ : IsEuclideanRootSystem (t.rootSystemBaseChange ht ℝ).euclideanRoots :=
    RootPairing.isEuclideanRootSystem_euclideanRoots _
  exact h₀.isProdIrreducible_of_isomorphic (t.isEuclideanRootSystem_euclideanRootSystem ht)
    (t.isomorphic_euclideanRoots_euclideanRootSystem ht)
    ((RootPairing.isProdIrreducible_euclideanRoots_iff _).mpr inferInstance)

/-- **Every valid Dynkin type is the type of an irreducible root system** (LMFDB
`lattice.root_lattice`): `t` is the Dynkin type of the root system `t.euclideanRootSystem ht` in
`ℝⁿ`, `n` the rank of `t`. -/
lemma dynkinType_euclideanRootSystem : (t.isEuclideanRootSystem_euclideanRootSystem ht).dynkinType
    (t.isProdIrreducible_euclideanRootSystem ht) = t := by
  have h₀ : IsEuclideanRootSystem (t.rootSystemBaseChange ht ℝ).euclideanRoots :=
    RootPairing.isEuclideanRootSystem_euclideanRoots _
  have hΦ₀ : IsProdIrreducible (t.rootSystemBaseChange ht ℝ).euclideanRoots :=
    (RootPairing.isProdIrreducible_euclideanRoots_iff _).mpr inferInstance
  rw [← (h₀.isomorphic_iff_dynkinType_eq hΦ₀ (t.isEuclideanRootSystem_euclideanRootSystem ht)
    (t.isProdIrreducible_euclideanRootSystem ht)).mp
      (t.isomorphic_euclideanRoots_euclideanRootSystem ht)]
  exact RootPairing.dynkinType_euclideanRoots _ _ ht (t.hasCartanType_baseChange ht ℝ)

end TauCeti.DynkinType
