import LeanBridge.ForMathlib.AlgebraicGeometry.Curve.Belyi.Analytification
import TauCeti.Combinatorics.PermutationTriple.Passport.Class

/-!
# The passport size of Belyi maps over `ℂ`

A passport of degree `n` (`TauCeti.PassportSpec`) is a transitive subgroup of `Perm (Fin n)` up to
conjugacy together with three partitions of `n`. An isomorphism class of algebraic Belyi pairs over
`ℂ` has the passport when one, equivalently every, of its permutation triples has it: its monodromy
group is conjugate to the subgroup, and the cycle types of its three permutations are the
partitions. This file shows that the number of isomorphism classes of algebraic Belyi pairs over
`ℂ` with a given passport is the number of isomorphism classes of connected permutation triples
with the passport (Tau Ceti's `TauCeti.PassportSpec.passportSize`), the passport size of the LMFDB
(`belyi.pass_size`).

## Main definitions

* `TauCeti.AlgebraicBelyiPair.IsoClass.HasPassport`: an isomorphism class has a passport.
* `TauCeti.AlgebraicBelyiPair.IsoClass.hasPassportEquiv`: the classes with a passport are the
  classes of connected permutation triples with the passport.

## Main results

* `TauCeti.AlgebraicBelyiPair.IsoClass.hasPassport_iff`: a class has a passport when one of its
  permutation triples has it.
* `TauCeti.AlgebraicBelyiPair.IsoClass.IsMonodromyTriple.hasPassport_iff`: a class has a passport
  when any of its permutation triples has it.
* `TauCeti.AlgebraicBelyiPair.IsoClass.natCard_hasPassport`: the number of isomorphism classes of
  algebraic Belyi pairs over `ℂ` with a passport is its passport size.

## References

* M. Musty, S. Schiavone, J. Sijsling and J. Voight, *A database of Belyi maps*, Proceedings of the
  Thirteenth Algorithmic Number Theory Symposium, Open Book Series 2 (2019), 375–392, §2.
-/

open TauCeti

namespace TauCeti.AlgebraicBelyiPair.IsoClass

variable {n : ℕ} {c : IsoClass ℂ} {P : PassportSpec n}

variable (c P) in
/-- An isomorphism class `c` of algebraic Belyi pairs over `ℂ` has the **passport** `P` of degree
`n` (LMFDB `belyi.passport`) when its degree is `n` and the class of its connected permutation
triples has the passport. -/
def HasPassport : Prop :=
  ∃ h : c.degree = n, (connectedIsoClassEquiv n ⟨c, h⟩).HasPassport P

/-- **A class has a passport when one of its permutation triples has it.** -/
lemma hasPassport_iff : c.HasPassport P ↔ ∃ (t : PermutationTriple n) (ht : t.IsConnected),
    c.IsMonodromyTriple t ∧ PassportSpec.HasPassport ⟨t, ht⟩ P := by
  constructor
  · rintro ⟨hc, hP⟩
    rcases ConnectedIsoClass.mk_surjective (connectedIsoClassEquiv n ⟨c, hc⟩) with ⟨⟨t, ht⟩, h⟩
    rw [← h] at hP
    exact ⟨t, ht, ⟨hc, ht, h.symm⟩, hP⟩
  · rintro ⟨t, _, ⟨hc, ht, h⟩, hP⟩
    exact ⟨hc, h ▸ hP⟩

/-- **A class has a passport when any of its permutation triples has it.** -/
lemma IsMonodromyTriple.hasPassport_iff {t : PermutationTriple n} (h : c.IsMonodromyTriple t) :
    c.HasPassport P ↔ PassportSpec.HasPassport ⟨t, h.2.1⟩ P := by
  rw [IsoClass.hasPassport_iff]
  constructor
  · rintro ⟨t', _, h', hP⟩
    exact (PassportSpec.hasPassport_iff_of_equivalent
      (ConnectedIsoClass.mk_eq_mk_iff.mp (h'.2.2.symm.trans h.2.2)) P).mp hP
  · exact fun hP ↦ ⟨t, h.2.1, h, hP⟩

variable (P) in
/-- **Belyi maps with a passport are the permutation triples with the passport**: the isomorphism
classes of algebraic Belyi pairs over `ℂ` with the passport `P` correspond to the isomorphism
classes of connected permutation triples with the passport. -/
noncomputable def hasPassportEquiv :
    {c : IsoClass ℂ // c.HasPassport P} ≃ {c : ConnectedIsoClass n // c.HasPassport P} :=
  (Equiv.subtypeSubtypeEquivSubtypeExists _ _).symm.trans
    ((connectedIsoClassEquiv n).subtypeEquiv fun _ ↦ Iff.rfl)

variable (P) in
/-- **The passport size counts Belyi maps** (LMFDB `belyi.pass_size`): the number of isomorphism
classes of algebraic Belyi pairs over `ℂ` with the passport `P` is the passport size of `P`, the
number of isomorphism classes of connected permutation triples with the passport. -/
lemma natCard_hasPassport : Nat.card {c : IsoClass ℂ // c.HasPassport P} = P.passportSize := by
  rw [PassportSpec.passportSize_eq_card_hasPassport]
  exact Nat.card_congr (hasPassportEquiv P)

instance : Finite {c : IsoClass ℂ // c.HasPassport P} :=
  .of_equiv _ (hasPassportEquiv P).symm

end TauCeti.AlgebraicBelyiPair.IsoClass
