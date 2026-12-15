import LeanBridge.ForMathlib.AlgebraicGeometry.AbelianVariety.EndomorphismField

/-!
# Twists of abelian varieties

A twist of an abelian variety `A` over a field `K` is an abelian variety over `K` that becomes
isomorphic to `A` over an algebraic closure `K̄` of `K`. Being twists is an equivalence relation on
the abelian varieties over `K`, implied by being isomorphic. The choice of the algebraic closure
does not matter, and it is enough that the two become isomorphic over an algebraic extension of `K`.

## Main definitions

* `TauCeti.AlgebraicGeometry.AbelianVariety.IsTwist` (LMFDB `av.twist`): the abelian varieties are
  isomorphic over `K̄`.

## Main results

* `TauCeti.AlgebraicGeometry.AbelianVariety.isTwist_equivalence` (LMFDB `av.twist`): being twists is
  an equivalence relation.
* `TauCeti.AlgebraicGeometry.AbelianVariety.isTwist_iff_nonempty_baseChange_iso` (LMFDB `av.twist`):
  two abelian varieties are twists exactly when they are isomorphic over any given algebraic closure
  of `K`.
-/

open CategoryTheory

namespace TauCeti.AlgebraicGeometry.AbelianVariety

universe u

variable {K : Type u} [Field K] {A B : AbelianVariety K} {L : Type u} [Field L] [Algebra K L]

variable (A B) in
/-- An abelian variety `B` over a field `K` is a **twist** (LMFDB `av.twist`) of an abelian variety
`A` over `K` if the two become isomorphic upon base change to an algebraic closure of `K`. The
closure is Mathlib's `AlgebraicClosure K`, and any other one gives the same notion
(`isTwist_iff_nonempty_baseChange_iso`). -/
def IsTwist : Prop :=
  Nonempty (A.baseChange (AlgebraicClosure K) ≅ B.baseChange (AlgebraicClosure K))

/-- **Being twists is an equivalence relation** (LMFDB `av.twist`) on the abelian varieties over
`K`. -/
lemma isTwist_equivalence : Equivalence (IsTwist (K := K)) :=
  ⟨fun _ ↦ ⟨.refl _⟩, fun ⟨e⟩ ↦ ⟨e.symm⟩, fun ⟨e⟩ ⟨e'⟩ ↦ ⟨e ≪≫ e'⟩⟩

lemma IsTwist.of_iso (e : A ≅ B) : A.IsTwist B :=
  ⟨(baseChangeFunctor (AlgebraicClosure K)).mapIso e⟩

lemma nonempty_baseChange_iso_of_algHom {M : Type u} [Field M] [Algebra K M] (φ : L →ₐ[K] M)
    (e : A.baseChange L ≅ B.baseChange L) : Nonempty (A.baseChange M ≅ B.baseChange M) := by
  let : Algebra L M := φ.toAlgebra
  have : IsScalarTower K L M := .of_algebraMap_eq' φ.comp_algebraMap.symm
  exact ⟨(A.baseChangeBaseChangeIso L M).symm ≪≫ (baseChangeFunctor M).mapIso e ≪≫
    B.baseChangeBaseChangeIso L M⟩

lemma IsTwist.of_baseChange_iso [Algebra.IsAlgebraic K L] (e : A.baseChange L ≅ B.baseChange L) :
    A.IsTwist B :=
  nonempty_baseChange_iso_of_algHom IsAlgClosed.lift e

variable (L) in
/-- **The choice of the algebraic closure does not matter** (LMFDB `av.twist`): two abelian
varieties over `K` are twists exactly when they are isomorphic over any given algebraic closure `L`
of `K`. -/
lemma isTwist_iff_nonempty_baseChange_iso [IsAlgClosure K L] :
    A.IsTwist B ↔ Nonempty (A.baseChange L ≅ B.baseChange L) :=
  have : IsAlgClosed L := IsAlgClosure.isAlgClosed K
  have : Algebra.IsAlgebraic K L := IsAlgClosure.isAlgebraic
  ⟨fun ⟨e⟩ ↦ nonempty_baseChange_iso_of_algHom IsAlgClosed.lift e, fun ⟨e⟩ ↦ .of_baseChange_iso e⟩

end TauCeti.AlgebraicGeometry.AbelianVariety
