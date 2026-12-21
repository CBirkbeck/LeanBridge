import LeanBridge.ForMathlib.AlgebraicGeometry.Curve.Belyi.BaseChange
import LeanBridge.ForMathlib.AlgebraicGeometry.Curve.Belyi.Invariants

/-!
# The geometric Galois group of a Belyi map

The monodromy group of a Belyi map `φ : X → ℙ¹` over a number field `K` is the geometric Galois
group of the extension of function fields `K(X) ⊇ K(φ)` (LMFDB `belyi.group`): the Galois group of
a normal closure `L` of `K̄(X)` over `K̄(t)`, for an algebraic closure `K̄` of `K`, acting on the
embeddings of `K̄(X)` into `L`. Over `ℂ` this is
`TauCeti.AlgebraicBelyiPair.IsoClass.isMonodromyGroup_mk_iff`. This file proves it over an
algebraically closed field `k` embedded in `ℂ` by `j`, for the monodromy group of the base change
to `ℂ`: the base change of a Galois closure of `X` over `k(t)` is a Galois extension of `ℂ(t)`
containing the base change of `X`, as its automorphisms over `ℂ(t)` are those of the Galois
closure over `k(t)` (Tau Ceti `TauCeti.constantExtensionAutMulEquiv`), and the embeddings and the
Galois action on them are the base changes of those over `k(t)` (Tau Ceti
`TauCeti.constantExtensionAlgHomEquiv`). For a Belyi map over a field `K` with embeddings
`i : K → k` and `j : k → ℂ`, this is the geometric Galois group of the base change to `k`; when `k`
is an algebraic closure of `K`, every embedding `ι : K → ℂ` is of the form `j ∘ i`, so the monodromy
groups of the base change along `ι` are the images of the geometric Galois group.

The Galois group acts faithfully on the embeddings
(`IsNormalClosure.injective_permutationRepresentation`), so it is a permutation group of degree `d`,
isomorphic to its image.

## Main results

* `TauCeti.AlgebraicBelyiPair.exists_equiv_range_permutationRepresentation_eq_baseChange`: the
  embeddings of `X` into a normal closure over `k(t)` can be numbered so that the image of the
  Galois group is the monodromy group of a given permutation triple of the base change to `ℂ`.
* `TauCeti.AlgebraicBelyiPair.IsoClass.isMonodromyGroup_baseChange_mk_iff`: the monodromy groups
  of the base change to `ℂ` of a Belyi map over an algebraically closed field are the images of its
  geometric Galois group (LMFDB `belyi.group`).
* `TauCeti.AlgebraicBelyiPair.IsoClass.isMonodromyGroup_baseChange_comp_mk_iff`: the same for a
  Belyi map over a number field, through its base change to an algebraically closed field.
* `TauCeti.AlgebraicBelyiPair.IsoClass.isMonodromyGroup_baseChange_mk_iff_of_isAlgebraic`: the
  same along any embedding into `ℂ`, through the base change to an algebraic closure.

## References

* M. Musty, S. Schiavone, J. Sijsling and J. Voight, *A database of Belyi maps*, Proceedings of the
  Thirteenth Algorithmic Number Theory Symposium, Open Book Series 2 (2019), 375–392, §2.
* H. Stichtenoth, *Algebraic Function Fields and Codes*, second edition, Section III.6.
-/

open TauCeti

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] (j : k →+* ℂ) (X : AlgebraicBelyiPair k)
  {K : Type} [Field K] [CharZero K] (Y : AlgebraicBelyiPair K) {n : ℕ} {t : PermutationTriple n}
  {G : Subgroup (Equiv.Perm (Fin n))} (L : Type*) [Field L] [Algebra (RatFunc k) L]
  [IsNormalClosure (RatFunc k) X L]

namespace TauCeti.AlgebraicBelyiPair

/-- **The geometric Galois group of a Belyi map permutes the embeddings as its monodromy group**:
for a Belyi map over an algebraically closed field `k ⊆ ℂ` with function field `X`, a normal closure
`L` of `X` over `k(t)` and a permutation triple `t` of the base change of `X` to `ℂ`, the embeddings
`X → L` can be numbered so that the image of `Gal(L / k(t))` in `Perm (Fin n)` is the monodromy
group of `t`. -/
lemma exists_equiv_range_permutationRepresentation_eq_baseChange
    (ht : ((IsoClass.mk X).baseChange j).IsMonodromyTriple t) : ∃ e : (X →ₐ[RatFunc k] L) ≃ Fin n,
      (e.permutationRepresentation (G := L ≃ₐ[RatFunc k] L)).range = t.monodromyGroup := by
  -- Base change the Galois closure `Y` of `X` to `ℂ`: a Galois extension of `ℂ(t)` containing the
  -- base change of `X`, whose automorphisms and embeddings are those of `Y`.
  let Y : AlgebraicBelyiPair k := X.galoisClosure
  let _ : Algebra k ℂ := j.toAlgebra
  have hk : IsIntegrallyClosedIn k ℂ := isIntegrallyClosedIn_of_isAlgClosed
  let φ : (X →ₐ[RatFunc k] Y) ≃ (X.baseChange j →ₐ[RatFunc ℂ] Y.baseChange j) :=
    (X.baseChangeModel j).algHomEquiv hk (Y.baseChangeModel j)
  let ψ : (Y ≃ₐ[RatFunc k] Y) ≃* (Y.baseChange j ≃ₐ[RatFunc ℂ] Y.baseChange j) :=
    (Y.baseChangeModel j).autMulEquiv hk
  have : IsGalois (RatFunc ℂ) (Y.baseChange j) := IsGalois.of_card_aut_eq_finrank _ _ <| by
    rw [← Nat.card_congr ψ.toEquiv, IsGalois.card_aut_eq_finrank, finrank_baseChange]
  have : Nonempty (X.baseChange j →ₐ[RatFunc ℂ] Y.baseChange j) := .map φ inferInstance
  rw [IsoClass.baseChange_mk] at ht
  rcases exists_equiv_range_permutationRepresentation_eq_monodromyGroup (Y := Y.baseChange j) ht
    with ⟨e, he⟩
  -- Transport the numbering to the embeddings into `Y`, then into `L`.
  let ε : L ≃ₐ[RatFunc k] Y := IsNormalClosure.equiv (K := X)
  exact ⟨_, ((AlgEquiv.arrowCongr AlgEquiv.refl ε).range_permutationRepresentation_trans ε.autCongr
    (fun _ _ ↦ AlgHom.ext fun _ ↦ by simp) _).trans <| (φ.range_permutationRepresentation_trans ψ
      ((X.baseChangeModel j).algHomEquiv_smul hk (Y.baseChangeModel j)) e).trans he⟩

namespace IsoClass

/-- **The monodromy group of a Belyi map is the geometric Galois group of its function field**
(LMFDB `belyi.group`): for a Belyi map over an algebraically closed field `k ⊆ ℂ` with function
field `X`, and a normal closure `L` of `X` over `k(t)`, the monodromy groups of the base change of
`X` to `ℂ` are the images of `Gal(L / k(t))` acting on the embeddings `X → L`, for the numberings of
the embeddings. The action is faithful (`IsNormalClosure.injective_permutationRepresentation`). -/
lemma isMonodromyGroup_baseChange_mk_iff : ((mk X).baseChange j).IsMonodromyGroup G ↔
    ∃ e : (X →ₐ[RatFunc k] L) ≃ Fin n,
      (e.permutationRepresentation (G := L ≃ₐ[RatFunc k] L)).range = G := by
  constructor
  · intro h
    rcases isMonodromyGroup_iff.mp h with ⟨t, ht, rfl⟩
    exact X.exists_equiv_range_permutationRepresentation_eq_baseChange j L ht
  · rintro ⟨e, rfl⟩
    have : Normal (RatFunc k) L := IsNormalClosure.normal (K := X)
    have : Nonempty (X →ₐ[RatFunc k] L) := IntermediateField.nonempty_algHom_of_splits fun x ↦
      ⟨.of_finite _ x, IsNormalClosure.splits x⟩
    have hn : ((mk X).baseChange j).degree = n := by
      rw [degree_baseChange, degree_mk, ← AlgHom.card_of_normal (M := L),
        ← Nat.card_eq_fintype_card, Nat.card_congr e, Nat.card_fin]
    subst hn
    rcases ((mk X).baseChange j).exists_isMonodromyTriple with ⟨t, ht⟩
    rcases X.exists_equiv_range_permutationRepresentation_eq_baseChange j L ht with ⟨e', he'⟩
    rw [← e'.map_permutationRepresentation_range_conj e, he']
    exact (isMonodromyGroup_iff.mpr ⟨t, ht, rfl⟩).map_conj _

/-- **The monodromy group of a Belyi map over a number field is its geometric Galois group** (LMFDB
`belyi.group`): for a Belyi map over a field `K` with function field `Y`, embeddings `i : K → k`
into an algebraically closed field and `j : k → ℂ`, and a normal closure `L` over `k(t)` of the base
change of `Y` to `k`, the monodromy groups of the base change of `Y` to `ℂ` along `j ∘ i` are the
images of `Gal(L / k(t))` acting on the embeddings of the base change of `Y` into `L`. -/
lemma isMonodromyGroup_baseChange_comp_mk_iff (i : K →+* k)
    [IsNormalClosure (RatFunc k) (Y.baseChange i) L] :
    ((mk Y).baseChange (j.comp i)).IsMonodromyGroup G ↔
      ∃ e : (Y.baseChange i →ₐ[RatFunc k] L) ≃ Fin n,
        (e.permutationRepresentation (G := L ≃ₐ[RatFunc k] L)).range = G := by
  rw [← baseChange_baseChange, baseChange_mk]
  exact isMonodromyGroup_baseChange_mk_iff j (Y.baseChange i) L

/-- **The monodromy group of a Belyi map over a number field is its geometric Galois group** (LMFDB
`belyi.group`), for every embedding into `ℂ`: for a Belyi map over a field `K` with function field
`Y`, an algebraic closure `k` of `K`, an embedding `ι : K → ℂ` and a normal closure `L` over `k(t)`
of the base change of `Y` to `k`, the monodromy groups of the base change of `Y` to `ℂ` along `ι`
are the images of `Gal(L / k(t))` acting on the embeddings of the base change of `Y` into `L`. -/
lemma isMonodromyGroup_baseChange_mk_iff_of_isAlgebraic [Algebra K k] [Algebra.IsAlgebraic K k]
    (ι : K →+* ℂ) [IsNormalClosure (RatFunc k) (Y.baseChange (algebraMap K k)) L] :
    ((mk Y).baseChange ι).IsMonodromyGroup G ↔
      ∃ e : (Y.baseChange (algebraMap K k) →ₐ[RatFunc k] L) ≃ Fin n,
        (e.permutationRepresentation (G := L ≃ₐ[RatFunc k] L)).range = G := by
  let _ : Algebra K ℂ := ι.toAlgebra
  let κ : k →ₐ[K] ℂ := IsAlgClosed.lift
  have hι : ι = (κ : k →+* ℂ).comp (algebraMap K k) := RingHom.ext fun x ↦ (κ.commutes x).symm
  rw [hι]
  exact isMonodromyGroup_baseChange_comp_mk_iff _ Y L _

end IsoClass

end TauCeti.AlgebraicBelyiPair
