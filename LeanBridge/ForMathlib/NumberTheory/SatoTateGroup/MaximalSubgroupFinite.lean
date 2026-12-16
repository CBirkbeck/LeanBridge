import LeanBridge.ForMathlib.NumberTheory.SatoTateGroup.MaximalSubgroup

/-!
# The maximal subgroups of a Sato–Tate group are finitely many

Every subgroup `H` of finite index of a Sato–Tate group `G` (LMFDB `st_group.definition`), closed or
not, contains the identity component `G⁰`
(`SatoTateGroup.connectedComponentOfOne_le_of_finiteIndex`), a normal subgroup of finite index
(`SatoTateGroup.finiteIndex_connectedComponentOfOne`) whose quotient `G / G⁰` is the component group
(LMFDB `st_group.component_group`). By the correspondence theorem, `H` is then the preimage of a
subgroup of the finite group `G / G⁰`, so `G` has finitely many subgroups of finite index. The
maximal subgroups of `G` (LMFDB `st_group.subgroups`, `SatoTateGroup.IsMaximalSubgroup`) have finite
index by definition, so they are finitely many: this is the claim of LMFDB `st_group.subsupgroups`
that the set of maximal subgroups of a Sato–Tate group is always finite, since component groups are
finite. The set is finite as a set of subgroups of `U(d)`, so also up to conjugacy, and its members
have the identity component `G⁰` (`SatoTateGroup.IsMaximalSubgroup.map_connectedComponentOfOne_eq`).

## Main results

* `SatoTateGroup.finite_setOfPred_finiteIndex`: a Sato–Tate group has finitely many subgroups of
  finite index.
* `SatoTateGroup.finite_setOfPred_isMaximalSubgroup` (LMFDB `st_group.subsupgroups`): a Sato–Tate
  group has finitely many maximal subgroups.
-/

namespace SatoTateGroup

variable (G : SatoTateGroup)

/-- **A Sato–Tate group `G` has finitely many subgroups of finite index**, closed or not: each
contains the identity component `G⁰` (`SatoTateGroup.connectedComponentOfOne_le_of_finiteIndex`), so
it is the preimage of a subgroup of the finite component group `G / G⁰`, by the correspondence
theorem (`QuotientGroup.comapMk'OrderIso`). -/
lemma finite_setOfPred_finiteIndex : {H : Subgroup G.toSubgroup | H.FiniteIndex}.Finite :=
  (Set.finite_coe_iff.mp <| .of_equiv _ (QuotientGroup.comapMk'OrderIso _).toEquiv).subset
    fun H (_ : H.FiniteIndex) ↦ G.connectedComponentOfOne_le_of_finiteIndex H

/-- **A Sato–Tate group has finitely many maximal subgroups** (LMFDB `st_group.subsupgroups`), since
its component group is finite: a maximal subgroup of `G` has finite index, so as a subgroup of `G`
it is one of the finitely many subgroups of finite index
(`SatoTateGroup.finite_setOfPred_finiteIndex`). -/
lemma finite_setOfPred_isMaximalSubgroup : {H | G.IsMaximalSubgroup H}.Finite :=
  (G.finite_setOfPred_finiteIndex.image fun H ↦ H.map G.toSubgroup.subtype).subset fun H hH ↦
    ⟨H.subgroupOf G.toSubgroup, ⟨hH.2.1⟩, Subgroup.map_subgroupOf_eq_of_le hH.1.le⟩

end SatoTateGroup
