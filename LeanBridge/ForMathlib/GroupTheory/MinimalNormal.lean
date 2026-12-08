import Mathlib.GroupTheory.QuotientGroup.Defs
import TauCeti.GroupTheory.NormalSubgroup.Lattice

/-!
# Minimal normal subgroups and maximal quotients

This file builds on Tau Ceti's minimal normal subgroups `Subgroup.IsMinimalNormal` (LMFDB
`group.minimal_normal`): the nontrivial normal subgroups `K` of `G` such that every normal subgroup
`H ≤ K` of `G` is trivial or `K`, which is the characterisation of the knowl
(`Subgroup.isMinimalNormal_iff`). The LMFDB's wording does not exclude `K = 1`, but minimal normal
subgroups are nontrivial by the standard convention, which Tau Ceti follows.

## Main definitions

* `MonoidHom.IsMaximalQuotient` (LMFDB `group.maximal_quotient`).

## Main results

* `QuotientGroup.isMaximalQuotient_mk'`: the quotient map `G → G ⧸ K` is a maximal quotient if and
  only if `K` is a minimal normal subgroup.
-/

variable {G M : Type*} [Group G] [Group M]

/-- A surjective homomorphism `f : G →* M` is a **maximal quotient** (LMFDB
`group.maximal_quotient`) of `G` if its kernel is a minimal normal subgroup of `G`, i.e. `M ≅ G ⧸ K`
with `K` minimal normal. -/
def MonoidHom.IsMaximalQuotient (f : G →* M) : Prop :=
  Function.Surjective f ∧ f.ker.IsMinimalNormal

/-- The quotient `G ⧸ K` is a maximal quotient if and only if `K` is minimal normal. -/
lemma QuotientGroup.isMaximalQuotient_mk' (K : Subgroup G) [K.Normal] :
    (mk' K).IsMaximalQuotient ↔ K.IsMinimalNormal := by
  rw [MonoidHom.IsMaximalQuotient, ker_mk']
  exact and_iff_right <| mk'_surjective K
