import LeanBridge.ForMathlib.NumberTheory.SatoTateGroup.Embedding
import LeanBridge.ForMathlib.NumberTheory.SatoTateGroup.IdentityComponent
import LeanBridge.ForMathlib.Topology.Algebra.Group.ClosedSubgroupConj

/-!
# Sato–Tate groups up to conjugacy are partially ordered by inclusion

The Sato–Tate groups of weight `w` and degree `d` (LMFDB `st_group.definition`, `SatoTateGroup`,
with `d` even when `w` is odd) are the closed subgroups of `U(d)` contained in the ambient group
`ambientGroup w d`. Their conjugacy classes under the ambient group, which conjugates as
`SatoTateGroup.conj` does, form the type `(ambientGroup w d).ClosedConjClasses` of
`Subgroup.ClosedConjClasses`: every class is the class `SatoTateGroup.conjClass` of a Sato–Tate
group of weight `w` and degree `d`, and two of them have the same class exactly when they are
conjugate.

Inclusion up to conjugacy is a partial order on these classes (LMFDB `st_group.subsupgroups`, the
instance `PartialOrder K.ClosedConjClasses` for the compact group `U(d)`): it is a preorder, and it
is antisymmetric because a closed subgroup `H` of the compact group `U(d)` with `H ≤ g H g⁻¹` is
equal to `g H g⁻¹` (`Subgroup.smul_eq_self_of_le_smul`). The antisymmetry holds for conjugation by
all of `U(d)` (`SatoTateGroup.smul_eq_toSubgroup_of_le_smul_of_le_smul`). Conjugate Sato–Tate groups
have conjugate identity components, so the identity component `G⁰` (LMFDB
`st_group.identity_component`, `SatoTateGroup.identityComponent`) is defined on the classes
(`Subgroup.ClosedConjClasses.identityComponent`). The classes with the same identity component as
`G` (`SatoTateGroup.conjClassesWithIdentityComponent`) are partially ordered by the restriction of
the order (Mathlib's `Subtype.partialOrder`).

## Main definitions

* `SatoTateGroup.conjClass` (LMFDB `st_group.subsupgroups`): the conjugacy class of a Sato–Tate
  group of weight `w` and degree `d`, in `(ambientGroup w d).ClosedConjClasses`.
* `SatoTateGroup.conjClassesWithIdentityComponent` (LMFDB `st_group.subsupgroups`): the conjugacy
  classes of the Sato–Tate groups with the same identity component as `G`, partially ordered by
  inclusion up to conjugacy.

## Main results

* `SatoTateGroup.conjClass_mk`: the class of a closed subgroup `H` of `U(d)` in the ambient group,
  up to conjugacy by it, is the conjugacy class of the Sato–Tate group `H`.
* `SatoTateGroup.conjClass_conj`: conjugate Sato–Tate groups have the same conjugacy class.
* `SatoTateGroup.conjClass_identityComponent`: the class of the identity component `G⁰` is the
  identity component of the class of `G`.
* `SatoTateGroup.conjClassesWithIdentityComponent_eq_image`: the conjugacy classes with the same
  identity component as `G` are those of the Sato–Tate groups whose identity component is `G⁰`.
* `SatoTateGroup.smul_eq_toSubgroup_of_le_smul_of_le_smul` (LMFDB `st_group.subsupgroups`): two
  Sato–Tate groups, each contained in a conjugate of the other by an element of `U(d)`, are
  conjugate.
-/

open ConjAct Matrix Subgroup

open scoped Pointwise

namespace SatoTateGroup

variable (G : SatoTateGroup) (g : unitaryGroup (Fin G.degree) ℂ) (hg : g ∈ G.ambient)

/-- The **conjugacy class** (LMFDB `st_group.subsupgroups`) of a Sato–Tate group `G` of weight `w`
and degree `d`: its class in `(ambientGroup w d).ClosedConjClasses`, the closed subgroups of `U(d)`
contained in the ambient group up to conjugacy by the ambient group. These classes are partially
ordered by inclusion up to conjugacy (the instance `PartialOrder K.ClosedConjClasses`). -/
noncomputable def conjClass : G.ambient.ClosedConjClasses :=
  ClosedConjClasses.mk ⟨G.toSubgroup, G.isClosed, G.le_ambientGroup⟩

/-- **The class of a closed subgroup `H` of `U(d)` in the ambient group, up to conjugacy by it, is
the conjugacy class of the Sato–Tate group `H`** of weight `w` and degree `d`, when `d` is even if
`w` is odd. As every class is that of such an `H` (`Subgroup.ClosedConjClasses.mk_surjective`),
`(ambientGroup w d).ClosedConjClasses` is the set of conjugacy classes of these Sato–Tate groups. -/
lemma conjClass_mk {w d : ℕ} (h : Odd w → Even d) {H : Subgroup (unitaryGroup (Fin d) ℂ)}
    (hH : IsClosed (H : Set (unitaryGroup (Fin d) ℂ))) (hle : H ≤ ambientGroup w d) :
    (⟨w, d, h, H, hH, hle⟩ : SatoTateGroup).conjClass = ClosedConjClasses.mk ⟨H, hH, hle⟩ :=
  rfl

lemma toSubgroup_conj : (G.conj g hg).toSubgroup = toConjAct g • G.toSubgroup :=
  rfl

/-- **Conjugate Sato–Tate groups have the same conjugacy class**: `g G g⁻¹` (`SatoTateGroup.conj`),
for `g` in the ambient group, has the class of `G`. -/
lemma conjClass_conj : (G.conj g hg).conjClass = G.conjClass :=
  (ClosedConjClasses.mk_eq_mk_iff.mpr ⟨g, hg, (G.toSubgroup_conj g hg).symm⟩).symm

/-- **The class of the identity component `G⁰` (LMFDB `st_group.identity_component`) is the identity
component of the class of `G`**: conjugate Sato–Tate groups have conjugate identity components. -/
lemma conjClass_identityComponent : G.identityComponent.conjClass = G.conjClass.identityComponent :=
  rfl

/-- The **conjugacy classes of the Sato–Tate groups with the same identity component as `G`** (LMFDB
`st_group.subsupgroups`), of the weight `w` and the degree `d` of `G`: the classes in
`G.ambient.ClosedConjClasses` whose identity component is the class of `G⁰`. They form a partially
ordered set under inclusion up to conjugacy: the order of the instance
`PartialOrder K.ClosedConjClasses`, restricted by Mathlib's `Subtype.partialOrder`. The identity
components are compared up to conjugacy; equivalently, these are the classes of the Sato–Tate groups
of weight `w` and degree `d` whose identity component is `G⁰`
(`SatoTateGroup.conjClassesWithIdentityComponent_eq_image`). -/
def conjClassesWithIdentityComponent : Set G.ambient.ClosedConjClasses :=
  {c | c.identityComponent = G.conjClass.identityComponent}

/-- **The conjugacy classes with the same identity component as `G` are those of the Sato–Tate
groups whose identity component is `G⁰`**: a class has the identity component of `G` up to conjugacy
exactly when one of its members, a Sato–Tate group of the weight and degree of `G`, has identity
component equal to `G⁰`. So the two readings of "the same identity component", up to conjugacy on
the classes and as equality on their members, give the same set. -/
lemma conjClassesWithIdentityComponent_eq_image : G.conjClassesWithIdentityComponent =
    ClosedConjClasses.mk ''
      {H | (connectedComponentOfOne H.1).map H.1.subtype = G.identityComponent.toSubgroup} :=
  Set.ext fun _ ↦ ClosedConjClasses.identityComponent_eq_mk_iff

/-- **Two Sato–Tate groups, each contained in a conjugate of the other, are conjugate** (LMFDB
`st_group.subsupgroups`): if `G ≤ a H a⁻¹` and `H ≤ b G b⁻¹` for a subgroup `H` of `U(d)` and `a, b`
in `U(d)`, then `a H a⁻¹ = G`, as `U(d)` is compact and `G` closed
(`Subgroup.smul_eq_of_le_smul_of_le_smul`). With `a` and `b` in the ambient group this is the
antisymmetry of the order on the conjugacy classes; for any `a` and `b` in `U(d)` it is the
antisymmetry of inclusion up to conjugacy in `U(d)`. -/
lemma smul_eq_toSubgroup_of_le_smul_of_le_smul {H : Subgroup (unitaryGroup (Fin G.degree) ℂ)}
    {a b : ConjAct (unitaryGroup (Fin G.degree) ℂ)} (h : G.toSubgroup ≤ a • H)
    (h' : H ≤ b • G.toSubgroup) : a • H = G.toSubgroup :=
  smul_eq_of_le_smul_of_le_smul G.isClosed h h'

end SatoTateGroup
