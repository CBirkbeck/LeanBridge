import LeanBridge.ForMathlib.AlgebraicGeometry.Curve.Belyi.Invariants
import LeanBridge.ForMathlib.AlgebraicGeometry.Curve.Belyi.Passport
import LeanBridge.ForMathlib.AlgebraicGeometry.Curve.Belyi.Ramification

/-!
# The Galois action on Belyi maps over `ℂ` preserves passports

A group `G` acting on `ℂ` by ring automorphisms, such as the group `Aut(ℂ)` of all field
automorphisms of `ℂ`, acts on the isomorphism classes of algebraic Belyi pairs over `ℂ` by
conjugating the coefficients (`TauCeti.AlgebraicBelyiPair.IsoClass.instMulAction`). This file shows
that the action preserves the passport of a class: its degree, its monodromy group up to
conjugacy and the cycle types of its permutation triples. The monodromy group is the Galois group
of a Galois closure acting on the embeddings of the function field (LMFDB `belyi.group`), and
conjugating the coefficients carries a Galois closure, its automorphisms and the embeddings into it
to those of the conjugate pair. The cycle types are the ramification indices, which Tau Ceti shows
to be preserved. So the classes with a given passport are a finite union of orbits, whose number is
the number of Galois orbits of the passport (LMFDB `belyi.num_orbits`).

## Main definitions

* `TauCeti.AlgebraicBelyiPair.conjAlgHomEquiv` and `TauCeti.AlgebraicBelyiPair.conjAutMulEquiv`:
  conjugating the coefficients is a bijection on embeddings and on automorphisms.
* `TauCeti.AlgebraicBelyiPair.IsoClass.numOrbits`: the number of orbits of a group acting on `ℂ`
  on the isomorphism classes with a given passport.

## Main results

* `TauCeti.AlgebraicBelyiPair.range_permutationRepresentation_conj`: conjugating the coefficients
  preserves the image of the Galois group in the permutations of the embeddings.
* `TauCeti.AlgebraicBelyiPair.IsoClass.IsMonodromyGroup.smul` and
  `TauCeti.AlgebraicBelyiPair.IsoClass.isMonodromyGroup_smul_iff`: the Galois action preserves the
  monodromy groups.
* `TauCeti.AlgebraicBelyiPair.IsoClass.hasPassport_iff_of_isMonodromyGroup`: two classes with a
  common monodromy group and the same local data have the same passports.
* `TauCeti.AlgebraicBelyiPair.IsoClass.hasPassport_smul_iff`: the Galois action preserves the
  passports.
* `TauCeti.AlgebraicBelyiPair.IsoClass.numOrbits_le_passportSize`: there are at most as many
  orbits as classes in a passport.

## References

* M. Musty, S. Schiavone, J. Sijsling and J. Voight, *A database of Belyi maps*, Proceedings of the
  Thirteenth Algorithmic Number Theory Symposium, Open Book Series 2 (2019), 375–392, §2.
* E. Girondo and G. González-Diez, *Introduction to Compact Riemann Surfaces and Dessins
  d'Enfants*, LMS Student Texts 79, Cambridge University Press, 2012, §3.1 and §4.3.
-/

universe u

open MulAction TauCeti

variable {k k' : Type u} [Field k] [CharZero k] [Field k'] [CharZero k'] (σ : k ≃+* k')
  {X Y : AlgebraicBelyiPair k} {G : Type*} [Group G] [MulSemiringAction G ℂ] {n : ℕ} (g : G)
  {c d : AlgebraicBelyiPair.IsoClass ℂ} {M : Subgroup (Equiv.Perm (Fin n))} {P : PassportSpec n}

namespace TauCeti.AlgebraicBelyiPair

/-- **Conjugating the coefficients is a bijection on embeddings**: the `k(t)`-algebra maps `X → Y`
are the `k'(t)`-algebra maps between the conjugates of `X` and `Y` along `σ : k ≃+* k'`. -/
noncomputable def conjAlgHomEquiv : (X →ₐ[RatFunc k] Y) ≃ (X.conj σ →ₐ[RatFunc k'] Y.conj σ) where
  toFun := conjAlgHom σ
  invFun φ :=
    { toRingHom := ((conjRingEquiv σ Y).symm : Y.conj σ →+* Y).comp
        ((φ : X.conj σ →+* Y.conj σ).comp (conjRingEquiv σ X : X →+* X.conj σ))
      commutes' r := (conjRingEquiv σ Y).symm_apply_eq.mpr <| by
        simp [conjRingEquiv_algebraMap_ratFunc] }
  left_inv f := AlgHom.ext fun x ↦
    (conjRingEquiv σ Y).symm_apply_eq.mpr (conjAlgHom_conjRingEquiv σ f x)
  right_inv φ := AlgHom.ext fun x ↦ by
    rcases (conjRingEquiv σ X).surjective x with ⟨x, rfl⟩
    exact (conjAlgHom_conjRingEquiv σ _ x).trans ((conjRingEquiv σ Y).apply_symm_apply _)

/-- **Conjugating the coefficients is an isomorphism of automorphism groups.** -/
noncomputable def conjAutMulEquiv : (Y ≃ₐ[RatFunc k] Y) ≃* (Y.conj σ ≃ₐ[RatFunc k'] Y.conj σ) where
  toFun := conjAlgEquiv σ
  invFun g := AlgEquiv.ofAlgHom ((conjAlgHomEquiv σ).symm g) ((conjAlgHomEquiv σ).symm g.symm)
    (AlgHom.ext fun y ↦ by simp [conjAlgHomEquiv]) (AlgHom.ext fun y ↦ by simp [conjAlgHomEquiv])
  left_inv e := AlgEquiv.ext fun y ↦ by simp [conjAlgHomEquiv]
  right_inv g := AlgEquiv.ext fun y ↦ by
    rcases (conjRingEquiv σ Y).surjective y with ⟨y, rfl⟩
    simp [conjAlgHomEquiv]
  map_mul' e e' := AlgEquiv.ext fun y ↦ by
    rcases (conjRingEquiv σ Y).surjective y with ⟨y, rfl⟩
    simp [AlgEquiv.mul_apply]

/-- Conjugating the coefficients is compatible with the Galois action on embeddings. -/
lemma conjAlgHom_smul (a : Y ≃ₐ[RatFunc k] Y) (φ : X →ₐ[RatFunc k] Y) :
    conjAlgHom σ (a • φ) = conjAutMulEquiv σ a • conjAlgHom σ φ := by
  refine AlgHom.ext fun x ↦ ?_
  rcases (conjRingEquiv σ X).surjective x with ⟨x, rfl⟩
  simp [conjAutMulEquiv]

instance [IsGalois (RatFunc k) Y] : IsGalois (RatFunc k') (Y.conj σ) :=
  IsGalois.of_equiv_equiv (f := RatFunc.mapRingEquiv σ) (g := conjRingEquiv σ Y)
    (RingHom.ext fun r ↦ (conjRingEquiv_algebraMap_ratFunc σ Y r).symm)

instance [Nonempty (X →ₐ[RatFunc k] Y)] : Nonempty (X.conj σ →ₐ[RatFunc k'] Y.conj σ) :=
  ⟨conjAlgHom σ (Classical.arbitrary _)⟩

/-- **Conjugating the coefficients preserves the image of the Galois group in the permutations of
the embeddings**, numbered compatibly. -/
lemma range_permutationRepresentation_conj (e : (X.conj σ →ₐ[RatFunc k'] Y.conj σ) ≃ Fin n) :
    (Equiv.permutationRepresentation (G := Y ≃ₐ[RatFunc k] Y) ((conjAlgHomEquiv σ).trans e)).range =
      (Equiv.permutationRepresentation (G := Y.conj σ ≃ₐ[RatFunc k'] Y.conj σ) e).range := by
  have h : Equiv.permutationRepresentation (G := Y ≃ₐ[RatFunc k] Y) ((conjAlgHomEquiv σ).trans e) =
      (Equiv.permutationRepresentation e).comp (conjAutMulEquiv σ).toMonoidHom :=
    Equiv.permutationRepresentation_eq_of_map_smul _ fun g φ ↦ by
      simp [conjAlgHomEquiv, conjAlgHom_smul]
  rw [h, MonoidHom.range_comp, MonoidHom.range_eq_top.mpr (conjAutMulEquiv σ).surjective,
    ← MonoidHom.range_eq_map]

end TauCeti.AlgebraicBelyiPair

namespace TauCeti.AlgebraicBelyiPair.IsoClass

/-- **The Galois action preserves the monodromy groups** of a Belyi map over `ℂ`: conjugating the
coefficients carries a Galois closure, its automorphisms and the embeddings into it to those of the
conjugate pair. -/
lemma IsMonodromyGroup.smul (h : c.IsMonodromyGroup M) : (g • c).IsMonodromyGroup M := by
  induction c using ind with
  | h X =>
    have hn : (mk X).degree = n := h.degree_eq
    subst hn
    rw [smul_mk]
    generalize MulSemiringAction.toRingEquiv G ℂ g = σ
    have hdeg : (mk (X.conj σ)).degree = (mk X).degree := by
      rw [degree_mk, degree_mk, finrank_conj]
    have ht : ∃ t : PermutationTriple (mk X).degree, (mk (X.conj σ)).IsMonodromyTriple t :=
      hdeg ▸ (mk (X.conj σ)).exists_isMonodromyTriple
    rcases ht with ⟨t, ht⟩
    rcases exists_equiv_range_permutationRepresentation_eq_monodromyGroup
      (Y := X.galoisClosure.conj σ) ht with ⟨e, he⟩
    have hX : (mk X).IsMonodromyGroup (Equiv.permutationRepresentation
        (G := X.galoisClosure ≃ₐ[RatFunc ℂ] X.galoisClosure) ((conjAlgHomEquiv σ).trans e)).range :=
      (isMonodromyGroup_mk_iff X X.galoisClosure).mpr ⟨_, rfl⟩
    rw [range_permutationRepresentation_conj, he] at hX
    have hXσ : (mk (X.conj σ)).IsMonodromyGroup t.monodromyGroup :=
      ⟨t, ht, t.closure_triple_eq_monodromyGroup⟩
    exact hXσ.isMonodromyGroup_iff.mpr (hX.isMonodromyGroup_iff.mp h)

/-- **The Galois action preserves the monodromy groups** of a Belyi map over `ℂ`. -/
lemma isMonodromyGroup_smul_iff : (g • c).IsMonodromyGroup M ↔ c.IsMonodromyGroup M :=
  ⟨fun h ↦ inv_smul_smul g c ▸ h.smul g⁻¹, fun h ↦ h.smul g⟩

/-- **Two classes with a common monodromy group and the same local data have the same
passports.** -/
lemma hasPassport_iff_of_isMonodromyGroup (hc : c.IsMonodromyGroup M) (hd : d.IsMonodromyGroup M)
    (h : ∀ i, c.localData i = d.localData i) : c.HasPassport P ↔ d.HasPassport P := by
  rcases isMonodromyGroup_iff.mp hc with ⟨t, ht, rfl⟩
  rcases isMonodromyGroup_iff.mp hd with ⟨s, hs, hts⟩
  rw [ht.hasPassport_iff, hs.hasPassport_iff]
  simp [PassportSpec.hasPassport_iff, hts, ht.cycleData_eq hs h]

variable (c P) in
/-- **The Galois action preserves passports** (LMFDB `belyi.num_orbits`): conjugating the
coefficients of a Belyi map over `ℂ` preserves its degree, its monodromy group up to conjugacy and
its ramification. -/
lemma hasPassport_smul_iff : (g • c).HasPassport P ↔ c.HasPassport P := by
  by_cases hc : c.degree = n
  · subst hc
    rcases c.exists_isMonodromyGroup with ⟨M, hM⟩
    exact hasPassport_iff_of_isMonodromyGroup (hM.smul g) hM fun i ↦ localData_smul g c i
  · exact iff_of_false (fun h ↦ hc ((degree_smul g c).symm.trans h.1)) fun h ↦ hc h.1

noncomputable instance : MulAction G {c : IsoClass ℂ // c.HasPassport P} where
  smul g c := ⟨g • c.1, (hasPassport_smul_iff g c.1 P).mpr c.2⟩
  one_smul c := Subtype.ext (one_smul G c.1)
  mul_smul g g' c := Subtype.ext (mul_smul g g' c.1)

variable (G P) in
/-- The **number of Galois orbits** of a passport `P` (LMFDB `belyi.num_orbits`) for a group `G`
acting on `ℂ` by ring automorphisms, such as `Aut(ℂ) = ℂ ≃ₐ[ℚ] ℂ`: the isomorphism classes of
algebraic Belyi pairs over `ℂ` with the passport form a finite set stable under `G`
(`TauCeti.AlgebraicBelyiPair.IsoClass.hasPassport_smul_iff`), hence a disjoint union of finitely
many orbits, whose number this is. -/
noncomputable def numOrbits : ℕ :=
  Nat.card (orbitRel.Quotient G {c : IsoClass ℂ // c.HasPassport P})

variable (P) in
/-- A passport has at most as many Galois orbits as isomorphism classes of Belyi maps. -/
lemma numOrbits_le_passportSize : numOrbits G P ≤ P.passportSize := by
  rw [← natCard_hasPassport]
  exact Nat.card_le_card_of_surjective _ Quotient.mk''_surjective

end TauCeti.AlgebraicBelyiPair.IsoClass
