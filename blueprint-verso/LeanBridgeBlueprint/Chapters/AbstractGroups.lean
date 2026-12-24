import Verso
import VersoManual
import VersoBlueprint
import LeanBridgeBlueprint.Prelude

open Verso.Genre
open Verso.Genre.Manual
open Informal

#doc (Manual) "Abstract groups" =>

This section lists the LMFDB definitions in the category `group`. Each definition links back to its LMFDB knowl. `combin.hasse_diagram` and `commensurable.group` also belong here, although their ids put them in another LMFDB category. It also lists the knowl about the LMFDB's data on this subject that has mathematical content, from the category `portrait`.

:::definition "combin.hasse_diagram" (lean := "SimpleGraph.hasse, SimpleGraph.hasse_adj, CovBy")
*Hasse diagram.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/combin.hasse_diagram))

If $`(S, \leq)` is a finite partially ordered set, then a *Hasse diagram* for $`S` is a representation of $`S` in the plane where

- there is one node for each element of $`S`

- there is an edge connecting $`s_1` and $`s_2` if $`s_1` is maximal in $`\leq` for $`\{s\in S \mid s < s_2\}`, or vice versa

- if $`s_1` is connected to $`s_2` by an edge and $`s_1 < s_2`, then $`s_2` is higher in the plane in the sense of having a larger "$`y`-coordinate"

Tau Ceti Review: [`CovBy`](https://taucetiproject.org/review/#/d/CovBy).
:::

:::definition "commensurable.group" (lean := "Subgroup.Commensurable, Subgroup.IsFiniteRelIndex")
*commensurable group.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/commensurable.group))

Two groups $`G` and $`H` are commensurable if their intersection $`G \cap H` has finite index in $`G` and in $`H`.

Tau Ceti Review: [`Subgroup.Commensurable`](https://taucetiproject.org/review/#/d/Subgroup.Commensurable), [`Subgroup.IsFiniteRelIndex`](https://taucetiproject.org/review/#/d/Subgroup.IsFiniteRelIndex).
:::

:::definition "group" (lean := "Group")
*Definition of group.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/group))

A *group*   $`\langle G, *\rangle` is a set $`G` with a {bpref "alg.binary_operation"}[binary operation] $`*` such that

1. $`*` is {bpref "alg.binary_operation.associative"}[associative]
2. $`*` has an {bpref "alg.binary_operation.identity"}[identity element]
3. every element $`g\in G` has an {bpref "alg.binary_operation.inverse"}[inverse].

Tau Ceti Review: [`Group`](https://taucetiproject.org/review/#/d/Group).

Depends on: {uses "alg.binary_operation"}[] {uses "alg.binary_operation.associative"}[] {uses "alg.binary_operation.identity"}[] {uses "alg.binary_operation.inverse"}[]
:::

:::definition "group.a_group" (lean := "IsAGroup, IsZGroup.isAGroup, IsKleinFour.isAGroup, not_forall_isZGroup_of_isAGroup, IsMGroup.of_isSolvable_of_isAGroup")
*A-group.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/group.a_group))

An *A-group* is a group all of whose Sylow subgroups are {bpref "group.abelian"}[abelian].

Every {bpref "group.z_group"}[Z-group] is an A-group, but the converse does not hold, as shown by [these examples](https://beta.lmfdb.org/Groups/Abstract/?Agroup=yes&Zgroup=no).  Every {bpref "group.solvable"}[solvable] A-group is {bpref "group.monomial"}[monomial].

Depends on: {uses "group.abelian"}[] {uses "group.monomial"}[] {uses "group.solvable"}[] {uses "group.z_group"}[]
:::

:::definition "group.abelian" (lean := "CommGroup")
*Abelian group.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/group.abelian))

A {bpref "group"}[group] is *abelian* if its {bpref "alg.binary_operation"}[operation] is {bpref "alg.binary_operation.commutative"}[commutative].

Tau Ceti Review: [`CommGroup`](https://taucetiproject.org/review/#/d/CommGroup).

Depends on: {uses "alg.binary_operation"}[] {uses "alg.binary_operation.commutative"}[] {uses "group"}[]
:::

:::definition "group.abelian_invariants" (lean := "AddCommGroup.smithAbelianInvariants, AddCommGroup.smithAbelianInvariants_eq_iff, AddCommGroup.primaryAbelianInvariants, AddCommGroup.primaryAbelianInvariants_eq_iff, CommGroup.smithAbelianInvariants_additive_eq_iff")
*Abelian invariants.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/group.abelian_invariants))

There are two canonical forms for an abelian group $`A`:

1. The *Smith abelian invariants* of $`A` are the unique sequence of integers $`[m_1, \dots, m_k]`, all larger than $`1`, so that $`A \cong C_{m_1} \times \dots \times C_{m_k}`, $`m_i \mid m_{i+1}` for all $`i`.
2. The *primary abelian invariants* of $`A` are the unique sequence of integers $`[q_1, \dots, q_k]`, all larger than $`1`, so that $`A \cong C_{q_1} \times \dots \times C_{q_k}`, each $`q_i = p_i^{e_i}` for a prime $`p_i` and the $`q_i` are sorted first by $`p_i` and then in increasing order for fixed $`p_i`.
:::

:::definition "group.abelianization" (lean := "Abelianization, Abelianization.lift")
*Abelianization.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/group.abelianization))

The *abelianization* of a group $`G` is $`G/G'`, the quotient by its {bpref "group.commutator_subgroup"}[commutator subgroup]. The abelianization of $`G` is the largest {bpref "group.abelian"}[abelian] {bpref "group.quotient"}[quotient] of $`G` in the sense that any homomorphism $`G\to A` where $`A` is an abelian group factors as a composition of homomorphisms $`G\to G/G'\to A`.

Depends on: {uses "group.abelian"}[] {uses "group.commutator_subgroup"}[] {uses "group.quotient"}[]
:::

:::definition "group.action" (lean := "MulAction, MulAction.IsPretransitive")
*Group action.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/group.action))

A (left) *group action* of a {bpref "group"}[group] $`G` on a set $`A` is a function
$`\cdot : G\times A \to A`
such that
<ul>
<li> for all $`a\in A`, $`e\cdot a = a` where $`e` is the {bpref "alg.binary_operation.identity"}[identity] element of $`G`
  <li> for all $`g,h\in G` and all $`a\in A`, $`g\cdot (h\cdot a) = (gh)\cdot a`.
</ul>

The action is *transitive* if for all $`a,b\in A`, there exists $`g\in G` such that $`g\cdot a = b`.

Tau Ceti Review: [`MulAction`](https://taucetiproject.org/review/#/d/MulAction), [`MulAction.IsPretransitive`](https://taucetiproject.org/review/#/d/MulAction.IsPretransitive).

Depends on: {uses "alg.binary_operation.identity"}[] {uses "group"}[]
:::

:::definition "group.affine_general_linear" (lean := "Matrix.GeneralLinearGroup.mulVecMulAut, Matrix.AffineGeneralLinearGroup, Matrix.AffineGeneralLinearGroup.mulEquivAffineEquiv, Matrix.AffineGeneralLinearGroup.mulEquivAffineEquiv_apply, AffineEquiv.group, GaloisField")
*Affine general linear group.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/group.affine_general_linear))

The {bpref "group.general_linear"}[general linear group] $`\GL(n,q)` acts on the vector space $`\F_q^n` by matrix multiplication. The affine general linear group is the group $`\AGL(n,q) = \F_q^n \rtimes \GL(n,q)`. It is the group of all invertible affine transformations of $`\F_q^n`.

Tau Ceti Review: [`AffineEquiv.group`](https://taucetiproject.org/review/#/d/AffineEquiv.group), [`GaloisField`](https://taucetiproject.org/review/#/d/GaloisField).

Depends on: {uses "group.general_linear"}[]
:::

:::definition "group.affine_linear_automorphism" (lean := "AffineEquiv.AffineGeneralSemilinearGroup, AffineEquiv.AffineSpecialSemilinearGroup, AffineEquiv.conjAlgEquivHom, AffineEquiv.conjAlgEquiv_apply_eq_mulVec_add, AffineEquiv.conjAlgEquiv_mem_affineSpecialLinearGroup")
*Affine linear group twisted by automorphisms.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/group.affine_linear_automorphism))

The group $`\AGammaL(n,q)` is the semi-direct product of $`\AGL(n,q)`, the {bpref "group.affine_general_linear"}[affine general linear group], with the group $`A` of field automorphisms of $`\F_q/\F_p`.

Similarly, the group $`\ASigmaL(n,q)` is the semi-direct product of $`\ASL(n,q)`, the {bpref "group.affine_special_linear"}[affine special linear group], with $`A`.

Depends on: {uses "group.affine_general_linear"}[] {uses "group.affine_special_linear"}[]
:::

:::definition "group.affine_special_linear" (lean := "AffineEquiv.affineSpecialLinearGroup, AffineEquiv.mem_affineSpecialLinearGroup_iff_det, AffineEquiv.apply_eq_mulVec_add, AffineEquiv.group, AffineEquiv.linearHom")
*Affine special linear group.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/group.affine_special_linear))

The affine special linear group $`\ASL(n,q)` is the subgroup of the {bpref "group.affine_general_linear"}[affine general linear group] $`\AGL(n,q) = \F_q^n \rtimes \GL(n,q)` of all affine transformations $`x \mapsto Mx + v` such that $`\det(M)=1`. It is the affine analogue of the {bpref "group.special_linear"}[special linear group].

Tau Ceti Review: [`AffineEquiv.group`](https://taucetiproject.org/review/#/d/AffineEquiv.group), [`AffineEquiv.linearHom`](https://taucetiproject.org/review/#/d/AffineEquiv.linearHom).

Depends on: {uses "group.affine_general_linear"}[] {uses "group.special_linear"}[]
:::

:::definition "group.affine_symplectic" (lean := "AffineEquiv.affineSymplecticGroup, AffineEquiv.mem_affineSymplecticGroup_iff, AffineEquiv.linearMatrixHom, Matrix.symplecticGroup, TauCeti.GLSymplectic, Matrix.isometryGroup, Matrix.isometryGroupEquivSymplecticGroup")
*Affine symplectic group.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/group.affine_symplectic))

The affine symplectic group $`\ASp(n,q)` is the subgroup of the {bpref "group.affine_general_linear"}[affine general linear group] $`\AGL(n,q) = \F_q^n \rtimes \GL(n,q)` of all affine transformations $`x \mapsto Mx + v` such that $`M` is an element of the {bpref "group.symplectic"}[symplectic group] $`\Sp(n,q)`.

Tau Ceti Review: [`Matrix.symplecticGroup`](https://taucetiproject.org/review/#/d/Matrix.symplecticGroup), [`TauCeti.GLSymplectic`](https://taucetiproject.org/review/#/d/TauCeti.GLSymplectic).

Depends on: {uses "group.affine_general_linear"}[] {uses "group.symplectic"}[]
:::

:::definition "group.almost_simple" (lean := "IsAlmostSimple, IsSimpleGroup.isAlmostSimple, IsAlmostSimple.center_eq_bot, Matrix.SpecialLinearGroup.isQuasisimple_two_zmod_five, Matrix.SpecialLinearGroup.not_isAlmostSimple_two_zmod_five, Equiv.Perm.isAlmostSimple_fin_five, Equiv.Perm.not_isQuasisimple_fin_five")
*Almost simple group.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/group.almost_simple))

An *almost simple group* is a group $`G` that lies between a non-abelian {bpref "group.simple"}[simple] group $`S` and its {bpref "group.automorphism"}[automorphism] group Aut$`(S)`, i.e. $`S \subseteq G \subseteq`Aut$`(S).`

Every non-abelian simple group is almost simple, but it is not implied by $`G` being {bpref "group.quasisimple"}[quasisimple], as shown by [these examples](https://beta.lmfdb.org/Groups/Abstract/?almost_simple=yes&quasisimple=no).

Depends on: {uses "group.automorphism"}[] {uses "group.simple"}[]
:::

:::definition "group.alternating" (lean := "alternatingGroup, nat_card_alternatingGroup, alternatingGroup.index_eq_two, alternatingGroup.isSolvable, alternatingGroup.isSimpleGroup")
*Alternating group.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/group.alternating))

The *alternating group*, denoted $`A_n` is the {bpref "group.subgroup"}[subgroup] of the {bpref "group.symmetric"}[symmetric group]  consisting of the \*even\* permutations. For $`n\ge2` it is of {bpref "group.order"}[order] $`\frac{n!}{2}`, and is {bpref "group.subgroup.index"}[index] $`2` in $`S_n`. The group is {bpref "group.solvable"}[solvable] for $`n\leq 4` and {bpref "group.simple"}[simple] for $`n\geq 5`.

Tau Ceti Review: [`alternatingGroup`](https://taucetiproject.org/review/#/d/alternatingGroup).

Depends on: {uses "group.order"}[] {uses "group.simple"}[] {uses "group.solvable"}[] {uses "group.subgroup"}[] {uses "group.subgroup.index"}[] {uses "group.symmetric"}[]
:::

:::definition "group.ambient" (lean := "Subgroup")
*Ambient group.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/group.ambient))

If $`H \subseteq G` is a {bpref "group.subgroup"}[subgroup], we refer to $`G` as the *ambient group* of $`H`.

Tau Ceti Review: [`Subgroup`](https://taucetiproject.org/review/#/d/Subgroup).

Depends on: {uses "group.subgroup"}[]
:::

:::definition "group.aut_phi_ratio" (lean := "Group.autPhiRatio, IsCyclic.autPhiRatio_eq_one, IsCyclic.card_mulAut, MulAut, Nat.totient")
*$`\phi`-ratio.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/group.aut_phi_ratio))

Given a {bpref "group"}[group] $`G` and its {bpref "group.automorphism"}[automorphism] group $`A`, the $`\phi`-ratio is the size of the automorphism group divided by $`\phi(G)` where $`\phi` represents Euler's totient function, that is
$$`|A|/\phi(G).`

For {bpref "group.cyclic"}[cyclic] groups, the size of their automorphism group is always $`\phi(G)` and hence this ratio is $`1`.

Tau Ceti Review: [`IsCyclic.card_mulAut`](https://taucetiproject.org/review/#/d/IsCyclic.card_mulAut), [`MulAut`](https://taucetiproject.org/review/#/d/MulAut), [`Nat.totient`](https://taucetiproject.org/review/#/d/Nat.totient).

Depends on: {uses "group"}[] {uses "group.automorphism"}[] {uses "group.cyclic"}[]
:::

:::definition "group.autjugacy_class" (lean := "MulAction.orbit, MulAut, MulAut.orbit_eq_iUnion_carrier, MulAut.pairwiseDisjoint_carrier_orbit, MulAut.natCard_carrier_of_mem_orbit, MulAut.orderOf_of_mem_carrier_of_mem_orbit")
*Autjugacy class.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/group.autjugacy_class))

If $`G` is a group and $`x \in G`, the *autjugacy class* of $`x` is the orbit of $`x` under the action of the {bpref "group.automorphism"}[automorphism group], namely $`\{\varphi(x) : \varphi \in \operatorname{Aut}(G)\}`.  Any autjugacy class is a disjoint union of {bpref "group.conjugacy_class"}[conjugacy classes], each of the same size and {bpref "group.element_order"}[order].

Tau Ceti Review: [`MulAction.orbit`](https://taucetiproject.org/review/#/d/MulAction.orbit), [`MulAut`](https://taucetiproject.org/review/#/d/MulAut).

Depends on: {uses "group.automorphism"}[] {uses "group.conjugacy_class"}[] {uses "group.element_order"}[]
:::

:::definition "group.autjugate_subgroup" (lean := "Subgroup.pointwiseMulAction, MulAut.applyMulDistribMulAction, MulAction.orbit")
*Autjugate subgroups.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/group.autjugate_subgroup))

In analogy with conjugate subgroups, we say that two {bpref "group.subgroup"}[subgroups] $`H_1` and $`H_2` of a {bpref "group"}[group] $`G` are *autjugate* if there is an {bpref "group.automorphism"}[automorphism] $`\phi` of $`G` so that $`\phi(H_1) = \phi(H_2)`.

Tau Ceti Review: [`Subgroup.pointwiseMulAction`](https://taucetiproject.org/review/#/d/Subgroup.pointwiseMulAction), [`MulAut.applyMulDistribMulAction`](https://taucetiproject.org/review/#/d/MulAut.applyMulDistribMulAction), [`MulAction.orbit`](https://taucetiproject.org/review/#/d/MulAction.orbit).

Depends on: {uses "group"}[] {uses "group.automorphism"}[] {uses "group.subgroup"}[]
:::

:::definition "group.automorphism" (lean := "MulAut")
*Automorphisms of a group.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/group.automorphism))

If $`G` is a {bpref "group"}[group], an *automorphism* of $`G` is a {bpref "group.isomorphism"}[group isomorphism] $`f:G\to G`.

The set of automorphisms of $`G`, $`\Aut(G)`, is a group under composition.

Tau Ceti Review: [`MulAut`](https://taucetiproject.org/review/#/d/MulAut).

Depends on: {uses "group"}[] {uses "group.isomorphism"}[]
:::

:::definition "group.center" (lean := "Subgroup.center, Subgroup.mem_center_iff")
*Center of a group.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/group.center))

If $`G` is a {bpref "group"}[group], the *center* of $`G` is the set

$$`Z(G) = \{g\in G\mid gh=hg \text{ for all } h\in G\}.`

It is a {bpref "group.subgroup.normal"}[normal subgroup] of $`G`.

Tau Ceti Review: [`Subgroup.center`](https://taucetiproject.org/review/#/d/Subgroup.center), [`Subgroup.mem_center_iff`](https://taucetiproject.org/review/#/d/Subgroup.mem_center_iff).

Depends on: {uses "group"}[] {uses "group.subgroup.normal"}[]
:::

:::definition "group.central" (lean := "Subgroup.center, Subgroup.centralizer_eq_top_iff_subset")
*Central subgroup.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/group.central))

A subset, or {bpref "group.subgroup"}[subgroup], $`H` of a {bpref "group"}[group] $`G` is *central* if
$`gh=hg` for all $`g\in G` and all $`h\in H`.  Equivalently, it is central if and only if it is a subset of the {bpref "group.center"}[center] of the group.

Tau Ceti Review: [`Subgroup.center`](https://taucetiproject.org/review/#/d/Subgroup.center), [`Subgroup.centralizer_eq_top_iff_subset`](https://taucetiproject.org/review/#/d/Subgroup.centralizer_eq_top_iff_subset).

Depends on: {uses "group"}[] {uses "group.center"}[] {uses "group.subgroup"}[]
:::

:::definition "group.central_quotient" (lean := "Subgroup.center, QuotientGroup.Quotient.group, MulAut.conj, MulAut.ker_conj, QuotientGroup.quotientKerEquivRange")
*Central quotient.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/group.central_quotient))

The central quotient of a {bpref "group"}[group] $`G` is $`G/Z(G)`, where $`Z(G)` is the {bpref "group.center"}[center] of $`G`. The central quotient is isomorphic to the group of {bpref "group.inner_automorphism"}[inner automorphisms] of $`G`.

Tau Ceti Review: [`Subgroup.center`](https://taucetiproject.org/review/#/d/Subgroup.center), [`QuotientGroup.Quotient.group`](https://taucetiproject.org/review/#/d/QuotientGroup.Quotient.group), [`MulAut.conj`](https://taucetiproject.org/review/#/d/MulAut.conj), [`QuotientGroup.quotientKerEquivRange`](https://taucetiproject.org/review/#/d/QuotientGroup.quotientKerEquivRange).

Depends on: {uses "group"}[] {uses "group.center"}[] {uses "group.inner_automorphism"}[]
:::

:::definition "group.centralizer" (lean := "Subgroup.centralizer, Subgroup.mem_centralizer_iff")
*Centralizer of a subgroup.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/group.centralizer))

If $`G` is a {bpref "group"}[group] and $`H` is a subgroup of $`G`, then the *centralizer* of $`H` in $`G` is

$$`C_G(H) = \{g\in G\mid gh=hg \text{ for all } h\in H\}.`

Tau Ceti Review: [`Subgroup.centralizer`](https://taucetiproject.org/review/#/d/Subgroup.centralizer), [`Subgroup.mem_centralizer_iff`](https://taucetiproject.org/review/#/d/Subgroup.mem_centralizer_iff).

Depends on: {uses "group"}[]
:::

:::definition "group.characteristic_subgroup" (lean := "Subgroup.Characteristic")
*Characteristic subgroup.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/group.characteristic_subgroup))

A {bpref "group.subgroup"}[subgroup] $`H` of a {bpref "group"}[group] $`G`  is a *characteristic subgroup* if $`\phi(H)=H` for all {bpref "group.automorphism"}[automorphisms] $`\phi\in \Aut(G)`.

Tau Ceti Review: [`Subgroup.Characteristic`](https://taucetiproject.org/review/#/d/Subgroup.Characteristic).

Depends on: {uses "group"}[] {uses "group.automorphism"}[] {uses "group.subgroup"}[]
:::

:::definition "group.chevalley" (lean := "Matrix.SpecialLinearGroup, Matrix.symplecticGroup, QuadraticForm.chevalleyB, QuadraticForm.chevalleyD, QuadraticForm.chevalleyDOfCharTwo, TauCeti.QuadraticMap.specialOrthogonalGroup, Matrix.SpecialLinearGroup.isSimpleGroup_two_galoisField")
*Chevalley group.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/group.chevalley))

The *Chevalley groups* are examples of groups of {bpref "group.lie_type"}[Lie type] over finite {bpref "ring.field"}[fields].  They generalise the classical {bpref "group.general_linear"}[linear], {bpref "group.symplectic"}[symplectic], {bpref "group.orthogonal"}[orthogonal], and {bpref "group.unitary"}[unitary] matrix groups. In many cases, these are examples of finite {bpref "group.simple"}[simple] groups.

- $`A(n, q)` is the {bpref "group.special_linear"}[special linear] group $`\SL(n+1, q)`.

- $`B(n, q)` is the {bpref "group.orthogonal"}[orthogonal] group $`\Omega(2n + 1, q)`.

- $`C(n,q)` is the {bpref "group.symplectic"}[symplectic] group  $`\Sp(2n,q)`.

- $`D(n, q)` is the {bpref "group.orthogonal"}[orthogonal] group $`\OmegaPlus(2n,q)`.

Tau Ceti Review: [`Matrix.SpecialLinearGroup`](https://taucetiproject.org/review/#/d/Matrix.SpecialLinearGroup), [`Matrix.symplecticGroup`](https://taucetiproject.org/review/#/d/Matrix.symplecticGroup), [`TauCeti.QuadraticMap.specialOrthogonalGroup`](https://taucetiproject.org/review/#/d/TauCeti.QuadraticMap.specialOrthogonalGroup).

Depends on: {uses "group.general_linear"}[] {uses "group.orthogonal"}[] {uses "group.simple"}[] {uses "group.special_linear"}[] {uses "group.symplectic"}[] {uses "group.unitary"}[] {uses "ring.field"}[]
:::

:::definition "group.chief_series" (lean := "Subgroup.NormalSeries.IsChief, Subgroup.NormalSeries.compositionFactorMultiplicity, Subgroup.NormalSeries.IsChief.exists_isSimpleGroup_mulEquiv_pi, Subgroup.NormalSeries.IsChief.compositionFactorMultiplicity_eq_sum, Subgroup.NormalSeries.IsChief.compositionFactorMultiplicity_eq, Subgroup.NormalSeries.exists_isChief")
*Chief series of a group.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/group.chief_series))

If $`G` is a {bpref "group"}[group], the *chief series* of $`G` is a {bpref "group.normal_series"}[normal series]

$$`\langle e\rangle=N_0 \lhd N_1 \lhd \cdots \lhd N_k=G`

where each $`N_{i+1}/N_i` is a minimal {bpref "group.subgroup.normal"}[normal subgroup] of $`G/N_i`.

The factor groups $`N_{i+1}/N_i` are each isomorphic to a product of some number of copies of a single {bpref "group.simple"}[simple group] (which depends on $`i`).  These simple groups (together with their multiplicities) are the *composition factors* of $`G`.  While there may be many chief series for $`G`, the set of composition factors is a well defined invariant.

Depends on: {uses "group"}[] {uses "group.normal_series"}[] {uses "group.simple"}[] {uses "group.subgroup.normal"}[]
:::

:::definition "group.commutator_length" (lean := "commutatorLength, exists_list_length_le_commutatorLength, commutator_eq_closure, OuterProductGroup, OuterProductGroup.commutatorSet_ne_commutator, OuterProductGroup.one_lt_commutatorLength")
*Commutator length.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/group.commutator_length))

The {bpref "group.commutator_subgroup"}[commutator subgroup] is generated by commutators, but it's not necessarily the case that every element is a commutator.  The *commutator length* of $`G` is the minimal integer $`k` so that every element of $`G'` can be written as the product of $`k` commutators.

Tau Ceti Review: [`commutator_eq_closure`](https://taucetiproject.org/review/#/d/commutator_eq_closure).

Depends on: {uses "group.commutator_subgroup"}[]
:::

:::definition "group.commutator_subgroup" (lean := "commutator, commutatorSet, commutatorElement, commutator_eq_closure")
*Commutator subgroup of a group.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/group.commutator_subgroup))

Given a {bpref "group"}[group] $`G`, the *commutators* of $`G` are the elements $`a^{-1}b^{-1}ab` where $`a,b\in G`.

The {bpref "group.subgroup"}[subgroup] generated by all commutators of $`G` is the *commutator subgroup* or *derived subgroup* of $`G`, and is denoted by $`[G,G]` or $`G'`.

The commutator subgroup is always a {bpref "group.subgroup.normal"}[normal] subgroup, and the quotient group $`G/G'`, called the {bpref "group.abelianization"}[abelianization] of $`G`, is the largest {bpref "group.abelian"}[abelian] {bpref "group.quotient"}[quotient] of $`G` in the sense that any homomorphism $`G\to A` where $`A` is an abelian group factors as a composition of homomorphisms $`G\to G/G'\to A`.

Tau Ceti Review: [`commutator`](https://taucetiproject.org/review/#/d/commutator), [`commutatorSet`](https://taucetiproject.org/review/#/d/commutatorSet), [`commutatorElement`](https://taucetiproject.org/review/#/d/commutatorElement), [`commutator_eq_closure`](https://taucetiproject.org/review/#/d/commutator_eq_closure).

Depends on: {uses "group"}[] {uses "group.abelian"}[] {uses "group.quotient"}[] {uses "group.subgroup"}[] {uses "group.subgroup.normal"}[]
:::

:::definition "group.complete" (lean := "Group.IsComplete, MulAut.conj, Group.isComplete_iff, Group.isComplete_iff_forall_exists_isComplement', Subgroup.isComplement'_centralizer, Equiv.Perm.isComplete, Equiv.Perm.surjective_conj_of_card_ne_six, Equiv.Perm.center_eq_bot")
*Complete group.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/group.complete))

A group $`G` is *complete* if one of the following equivalent conditions holds:

- it has trivial center and every automorphism is inner,

- the natural map from $`G` to its inner automorphism group is an isomorphism,

- whenever it is embedded as a normal subgroup of a larger group, it is a direct factor.

For $`n \ne 2, 6`, the symmetric group $`S_n` is complete.

Tau Ceti Review: [`MulAut.conj`](https://taucetiproject.org/review/#/d/MulAut.conj).
:::

:::definition "group.complex_character_table" (lean := "TauCeti.characterTable, TauCeti.irreducibleCharacters")
*Complex character table of a finite group.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/group.complex_character_table))

The *complex character table* of a finite {bpref "group"}[group] $`G` is a square tabulation of the value of its irreducible {bpref "group.representation.character"}[complex characters], which encodes useful information about the group $`G` in a compact way. Each row of the table is labeled by an irreducible character (given by its  {bpref "group.label_complex_group_char"}[label]) and the entries in the row are the values of that character on some representative of the corresponding conjugacy class of $`G` given by its {bpref "group.label_conjugacy_class"}[label] on the columns.

Tau Ceti Review: [`TauCeti.characterTable`](https://taucetiproject.org/review/#/d/TauCeti.characterTable), [`TauCeti.irreducibleCharacters`](https://taucetiproject.org/review/#/d/TauCeti.irreducibleCharacters).

Depends on: {uses "group"}[] {uses "group.label_complex_group_char"}[] {uses "group.label_conjugacy_class"}[] {uses "group.representation.character"}[]
:::

:::definition "group.computing_subgroup_labels" (lean := "Subgroup.IsGassmannEquivalent, Subgroup.IsAutGassmannEquivalent, Subgroup.natCard_inter_eq_sum, Subgroup.mk_le_mk_iff_exists_smul_le, TauCeti.AffineGroup.Ioi_mk_map_inl_ne, Equiv.Perm.Ioi_mk_range_kleinFourOnFourHom_ne, DihedralGroup.isConjugate_zpowers_sr_zero_zpowers_sr_two, DihedralGroup.not_isConjugate_subgroupOf_centralizer, Subgroup.natCard_orbit_inter_eq_finsum, Subgroup.IsGassmannEquivalent.isAutGassmannEquivalent, Subgroup.mk_lt_mk_iff_exists_smul_le, TauCeti.AffineGroup.isGassmannEquivalent_map_inl, Equiv.Perm.isAutGassmannEquivalent_range_kleinFourOnFourHom")
*Computing labels of subgroups.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/group.computing_subgroup_labels))

In order to label {bpref "group.gassmann_equivalence"}[Gassmann classes] we first fix an ordering of the {bpref "group.conjugacy_class"}[conjugacy classes] of $`G`. Having fixed such an ordering, it is easy to compute a unique identifier for each Gassmann class: we count the intersection of $`H` with each $`G`-conjugacy class. We enumerate $`H`-conjugacy classes of elements of $`H` in any order, then determine which $`G`-conjugacy class they belong to, adding the size of the $`H`-conjugacy class to a running tally of the intersection.  An analogous process works for Gassman vectors up to automorphism, where we collect together $`G`-conjugacy classes that are related by an automorphism of $`G`.

If there are multiple subgroups up to automorphism (resp., conjugation) within a given Gassmann class, we use the subgroup lattice to further order those remaining subgroups. We first order subgroups $`H` in the same Gassmann class using the lex ordering on the sorted list of labels of all (proper) supergroups of $`H`. (One can and often does have Gassmann equivalent subgroups for which the lists of supergroups differ.)  Note that here "supergroup" refers to inclusions in the poset of subgroups up to automorphism (resp., conjugation), meaning we consider $`K` to be a supergroup of $`H` if it contains any  subgroup equivalent to $`H` up to automorphism (resp., conjugation).

In these cases where two or more Gassmann equivalent subgroups have the same set of supergroups, we resort to computing {bpref "group.permutation_representation"}[permutation representation] signatures. We can, in fact, compute with any supergroup $`K` of $`H` instead of $`G`.  This is much more efficient when the index $`[K:H]` is much smaller than $`[G:H]`, but does require some care to account for the fact that there may be two or more $`G`-conjugates of $`H` contained in $`K` that are not $`K`-conjugate.

Depends on: {uses "group.conjugacy_class"}[] {uses "group.gassmann_equivalence"}[] {uses "group.permutation_representation"}[]
:::

:::definition "group.conjugacy_class" (lean := "conjugatesOf, ConjClasses, ConjClasses.carrier, IsConj, SemiconjBy.orderOf_eq")
*Conjugacy class.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/group.conjugacy_class))

If $`G` is a {bpref "group"}[group] and $`x\in G`, the *conjugacy class* of $`x` is the set $`\{gxg^{-1}\mid g\in G\}`.  These sets partition $`G`, and the set of conjugacy classes is denoted by $`\mathrm{conj}(G)`.

Since conjugation by fixed $`g\in G` is an {bpref "group.automorphism"}[automorphism] of $`G`, all conjugate elements have the same {bpref "group.element_order"}[order] in the group.

Tau Ceti Review: [`ConjClasses`](https://taucetiproject.org/review/#/d/ConjClasses), [`ConjClasses.carrier`](https://taucetiproject.org/review/#/d/ConjClasses.carrier), [`IsConj`](https://taucetiproject.org/review/#/d/IsConj), [`SemiconjBy.orderOf_eq`](https://taucetiproject.org/review/#/d/SemiconjBy.orderOf_eq).

Depends on: {uses "group"}[] {uses "group.automorphism"}[] {uses "group.element_order"}[]
:::

:::definition "group.conjugacy_class.power_classes" (lean := "ConjClasses.pow, ConjClasses.mk_pow")
*Power classes.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/group.conjugacy_class.power_classes))

If $`G` is a {bpref "group"}[group], $`g\in G` is an element of a {bpref "group.conjugacy_class"}[conjugacy class] $`P`, and $`n` is a positive integer, then $`nP` denotes the conjugacy class of the element $`g^n`.

Tau Ceti Review: [`ConjClasses.pow`](https://taucetiproject.org/review/#/d/ConjClasses.pow), [`ConjClasses.mk_pow`](https://taucetiproject.org/review/#/d/ConjClasses.mk_pow).

Depends on: {uses "group"}[] {uses "group.conjugacy_class"}[]
:::

:::definition "group.core" (lean := "Subgroup.normalCore, Subgroup.normalCore_eq_iSup")
*Core of a subgroup.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/group.core))

If $`H` is a {bpref "group.subgroup"}[subgroup] of a {bpref "group"}[group] $`G`, then the *core* of $`H` is

$$`\bigcap_{g\in G} g^{-1} H g .`

It is the largest normal subgroup of $`G` contained in $`H`.

Tau Ceti Review: [`Subgroup.normalCore`](https://taucetiproject.org/review/#/d/Subgroup.normalCore).

Depends on: {uses "group"}[] {uses "group.subgroup"}[]
:::

:::definition "group.coset" (lean := "QuotientGroup.leftRel, QuotientGroup.rightRel, QuotientGroup.eq_class_eq_leftCoset, QuotientGroup.rightRel_r_eq_rightCosetEquivalence")
*Coset of a subgroup.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/group.coset))

If $`G` is a {bpref "group"}[group] and $`H` is a {bpref "group.subgroup"}[subgroup] of $`G`, then a left *coset* of $`H` is a set

$$`gH = \{ gh \mid h \in H\}`

and similarly, a right coset of $`H` is a set

$$`Hg = \{ hg \mid h \in H\}.`

The left cosets partition $`G`, as do the right cosets.

Tau Ceti Review: [`QuotientGroup.leftRel`](https://taucetiproject.org/review/#/d/QuotientGroup.leftRel), [`QuotientGroup.rightRel`](https://taucetiproject.org/review/#/d/QuotientGroup.rightRel), [`QuotientGroup.eq_class_eq_leftCoset`](https://taucetiproject.org/review/#/d/QuotientGroup.eq_class_eq_leftCoset).

Depends on: {uses "group"}[] {uses "group.subgroup"}[]
:::

:::definition "group.coxeter"
*Coxeter group.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/group.coxeter))

A finite *Coxeter group* is a finite group $`G` which has a group presentation of the form

$$`G = \langle s_1, s_2, \dots, s_n \mid (s_i s_j)^{m_{ij}} = 1 \rangle,`

where $`m_{ii} = 1` for all $`i = 1, \dots, n`, and where $`m_{ij} = m_{ji} \geq 2` for all $`i \not = j`. Examples of Coxeter groups include all Euclidean reflection groups (e.g. the {bpref "group.triangle_group"}[triangle group]).

Given a Coxeter group $`G` with the above group presentation, one can define the *Coxeter graph* of $`G` to be a graph with $`n` vertices, labelled $`1` to $`n`, with an edge between vertex $`i` and vertex $`j` if and only if $`m_{ij} \geq 3`.  If $`m_{ij} \geq 4`, then the edge between $`i` and $`j` is furthermore given a value of $`m_{ij}`.

A finite *irreducible Coxeter group* is a Coxeter group whose Coxeter graph is connected.

All finite irreducible Coxeter groups have been classified - every such group lies in either one of the four families $`W(A_n)`, $`W(B_n)`, $`W(D_n)`, $`I_2(n)`, or is one of the six exceptional groups $`W(E_6)`, $`W(E_7)`, $`W(E_8)`, $`W(F_4)`, $`H_3`, or $`H_4`.

- $`W(A_n)` is isomorphic to the {bpref "group.symmetric"}[symmetric group] $`S_{n+1}` of order $`(n+1)!`.

- $`W(B_n)` is a group of {bpref "group.order"}[order] $`2^n n!`, whose group structure can be written as a {bpref "group.wreath_product"}[wreath product] $`C_2 \wr S_n`.

- $`W(D_n)` is a group of order $`2^{n-1} n!`, whose group structure can be written as $`C_2^{n-1} . S_n`.

- $`I_2(n)` is isomorphic to the {bpref "group.dihedral"}[dihedral group] $`D_n` of order $`2n`.

Every finite Coxeter group is a {bpref "group.direct_product"}[direct product] of finite irreducible Coxeter groups.  In the LMFDB, we use the notation $`W( \_ )` to denote irreducible Coxeter groups which are also Weyl groups.  This avoids a clash of notation with the {bpref "group.alternating"}[alternating group] $`A_n`, the dihedral group $`D_n`, and the {bpref "group.frobenius"}[Frobenius group] $`F_n`.

*Partially formalised*: the Work tracker says what is missing. Declarations (LeanBridge): `CoxeterMatrix.coxeterGraph`, `IsIrreducibleCoxeterGroup`, `CoxeterSystem.mulEquivPerm`, `CoxeterSystem.mulEquivWreathProduct`, `CoxeterSystem.mulEquivTypeDWeylSubgroup`, `CoxeterSystem.mulEquivDihedralGroup`, `CoxeterSystem.piRestrictMulEquiv`, `CoxeterSystem.kerToPermOfDMulEquiv`, `isCoxeterGroup_iff_of_finite`, `IsCoxeterGroup.exists_mulEquiv_pi`, `LeanBridge.ExtendedTriangleGroup.isCoxeterGroup`, `RootPairing.isCoxeterGroup_weylGroup`, `CoxeterSystem.nat_card_of_A`, `CoxeterSystem.nat_card_of_B`, `CoxeterSystem.nat_card_of_D`, `CoxeterSystem.nat_card_of_two`.

Depends on: {uses "group.alternating"}[] {uses "group.dihedral"}[] {uses "group.direct_product"}[] {uses "group.frobenius"}[] {uses "group.order"}[] {uses "group.symmetric"}[] {uses "group.triangle_group"}[] {uses "group.wreath_product"}[]
:::

:::definition "group.cyclic" (lean := "IsCyclic")
*Cyclic group.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/group.cyclic))

A {bpref "group"}[group] $`G` is *cyclic* if it can be {bpref "group.generators"}[generated] by one element.

Tau Ceti Review: [`IsCyclic`](https://taucetiproject.org/review/#/d/IsCyclic).

Depends on: {uses "group"}[] {uses "group.generators"}[]
:::

:::definition "group.derived_series" (lean := "derivedSeries, derivedLength, derivedSeries_succ_derivedLength, derivedSeries_succ_lt_of_lt_derivedLength, Group.isSolvable_iff_derivedSeries_derivedLength_eq_bot, Group.exists_subnormalSeries_iff_derivedSeries_derivedLength_eq_bot")
*Derived series of a group.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/group.derived_series))

The *derived series* of a finite {bpref "group"}[group] $`G` is the chain of subgroups

$$`G =G^{(0)}\rhd G^{(1)} \rhd G^{(2)} \rhd \cdots \rhd G^{(k)}`

where $`G^{(i+1)}` is the {bpref "group.commutator_subgroup"}[commutator subgroup] of $`G^{(i)}` for all $`i`, each inclusion is {bpref "group.proper_subgroup"}[proper], and $`G^{(k+1)}=G^{(k)}`.  The final index $`k` is the *derived length* of $`G`.

A group is {bpref "group.solvable"}[solvable] if and only if $`G^{(k)}=\langle e\rangle`.

Depends on: {uses "group"}[] {uses "group.commutator_subgroup"}[] {uses "group.proper_subgroup"}[] {uses "group.solvable"}[]
:::

:::definition "group.dicyclic" (lean := "DihedralGroup, QuaternionGroup, QuaternionGroup.card, QuaternionGroup.presentedGroupMulEquiv, QuaternionGroup.not_isComplement'_quaternionRotations, nonempty_mulEquiv_quaternionGroup_of_forall_not_isComplement', TauCeti.isCyclic_quaternionRotations, TauCeti.index_quaternionRotations")
*Dicyclic group.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/group.dicyclic))

A *dicyclic group* of {bpref "group.order"}[order] $`4n`, denoted $`\mathrm{Dic}_n` or $`Q_{4n}`, is a non-split extension of a {bpref "group.cyclic"}[cyclic] {bpref "group"}[group] of order $`2n` by a cyclic group of order $`2`.  That is, $`\mathrm{Dic}_n` has a subgroup of index $`2` which is cyclic, but it is not a {bpref "group.semidirect_product"}[semidirect product] of that subgroup and a subgroup of order $`2`.

The dicyclic group of order $`4n` can be given by generators and relations:
$`\langle a,b \mid a^{2n}, a^n b^{-2}, bab^{-1}a\rangle`.

The group $`\textrm{Dic}_2` is isomorphic to the quaternion group of order $`8`.

Tau Ceti Review: [`DihedralGroup`](https://taucetiproject.org/review/#/d/DihedralGroup), [`QuaternionGroup`](https://taucetiproject.org/review/#/d/QuaternionGroup), [`QuaternionGroup.card`](https://taucetiproject.org/review/#/d/QuaternionGroup.card), [`TauCeti.isCyclic_quaternionRotations`](https://taucetiproject.org/review/#/d/TauCeti.isCyclic_quaternionRotations), [`TauCeti.index_quaternionRotations`](https://taucetiproject.org/review/#/d/TauCeti.index_quaternionRotations).

Depends on: {uses "group"}[] {uses "group.cyclic"}[] {uses "group.order"}[] {uses "group.semidirect_product"}[]
:::

:::definition "group.dihedral" (lean := "DihedralGroup, regularPolygonSymmetriesMulEquiv, DihedralGroup.presentedGroupMulEquiv, DihedralGroup.mulEquivSemidirectProduct, nonempty_mulEquiv_quaternionGroup_of_forall_not_isComplement', QuaternionGroup.not_isComplement'_quaternionRotations")
*Dihedral group.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/group.dihedral))

The *dihedral group* is the set of symmetries of a regular $`n`-gon under the operation of composition.  It consists of $`n` rotations and $`n` reflections, has {bpref "group.order"}[order] $`2n`, and can be generated by one rotation of order $`n` and one reflection of order $`2`.

$$`D_n = \langle g,h \mid g^n=h^2=1, hg=g^{-1}h \rangle = \{e,g,g_2,...,g_{n-1},h,gh,...,g_{n-1}h\}.`

It is the split extension $`C_n\rtimes C_2` with $`C_2` acting by $`-1`. The non-split extension in this case is the {bpref "group.dicyclic"}[dicyclic]  group.

Tau Ceti Review: [`DihedralGroup`](https://taucetiproject.org/review/#/d/DihedralGroup).

Depends on: {uses "group.dicyclic"}[] {uses "group.order"}[]
:::

:::definition "group.direct_product" (lean := "Prod.mk_mul_mk, MonoidHom.isDirectFactors_range_inl_range_inr, Prod.mk_left_injective, Subgroup.IsDirectFactors, Subgroup.IsDirectFactors.mulEquiv")
*Direct product of groups.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/group.direct_product))

Given two groups $`G_1` and $`G_2` with operations $`*_1` and $`*_2`, the *direct product* of sets $`G_1\times G_2` is a {bpref "group"}[group] under the operation

$$`(a_1, a_2)*(b_1, b_2) = (a_1*_1 b_1, a_2 *_2 b_2).`

This has {bpref "group.subgroup.normal"}[normal] subgroups

$$`H_1=\{(a,e_2) \mid a \in G_1\}\cong G_1`

and

$$`H_2=\{(e_1,a) \mid a \in G_2\}\cong G_2`

such that $`H_1\cap H_2 = \{(e_1,e_2)\}` and $`H_1H_2=G_1\times G_2`.

Conversely, if a group $`G` has normal subgroups $`H` and $`K` such that $`H\cap K=\{e\}` and $`HK=G`, then $`G\cong H\times K`.  We call $`H` and $`K` a *direct factors* of $`G` in this case.

Tau Ceti Review: [`Prod.mk_mul_mk`](https://taucetiproject.org/review/#/d/Prod.mk_mul_mk), [`Prod.mk_left_injective`](https://taucetiproject.org/review/#/d/Prod.mk_left_injective).

Depends on: {uses "group"}[] {uses "group.subgroup.normal"}[]
:::

:::definition "group.division" (lean := "IsRationallyConj, IsRationallyConj.equivalence, IsRationallyConj.setoid, RatConjClasses, IsConj.isRationallyConj, FDRep.IsRationalCharacter.character_eq_of_isRationallyConj")
*Divisions of a group.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/group.division))

A *division* (or *rational conjugacy classes*) of a finite {bpref "group"}[group] $`G` is an equivalence class under the following relation: $`x \sim y` if there exist $`g \in G` and $`n \in \Z` relatively prime to the {bpref "group.element_order"}[order] of $`x` with $`y = g^{-1} x^n g`.  It is a coarsening of conjugacy: any division is a union of {bpref "group.conjugacy_class"}[conjugacy classes].

Just as values of {bpref "group.representation.character"}[characters] are constant on conjugacy classes, values of {bpref "group.representation.rational_character"}[rational characters] are constant on rational conjugacy classes.

Depends on: {uses "group"}[] {uses "group.conjugacy_class"}[] {uses "group.element_order"}[] {uses "group.representation.character"}[]
:::

:::definition "group.division_maximal" (lean := "RatConjClasses.IsMaximal, Subgroup.IsMaximalCyclic, RatConjClasses.isMaximal_mk_iff")
*Maximal division of a group.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/group.division_maximal))

A {bpref "group.division"}[division] (or rational conjugacy classes) of a finite {bpref "group"}[group] $`G` is *maximal* if if a representative generates a maximal cyclic subgroup of $`G`.

Depends on: {uses "group"}[] {uses "group.division"}[]
:::

:::definition "group.division_small_large" (lean := "RatConjClasses.IsSmall, RatConjClasses.IsLarge, RatConjClasses.IsLargeBySize, MaximalSubgroupTree, MaximalSubgroupTree.narrowCount, RatConjClasses.isLarge_of_isLargeBySize, RatConjClasses.isLarge_iff_not_isSmall, RatConjClasses.isSmall_iff_of_key_eq")
*Small and large divisions of a group.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/group.division_small_large))

A {bpref "group.division_maximal"}[maximal division] of a group is either *small* or *large* (and not both), according to the following process.

Consider a division consisting of $`n` conjugacy classes, each of size $`m` with elements of order $`r`.  If $`n  \ge |G| / 2000` and either $`n \ge 20000` or $`n^2 \ge |G|`, then the division is considered large.  Otherwise, for divisions that don't meet these criteria, we compute the intersections down chains of maximal subgroups (i.e., with maximal subgroups, their maximal subgroups, etc.), greedily minimizing the intersection.  If we are able to decrease the size of the intersection below a threshold then we consider the division small; if the process terminates in a step where the remaining elements do not intersect nontrivially with any of the next steps in the subgroup tree, and we're still above the threshold, then we also consider the original division large.

Depends on: {uses "group.division_maximal"}[]
:::

:::definition "group.element_order" (lean := "orderOf, addOrderOf, orderOf_eq_zero_iff, Nat.card_zpowers")
*Order of a group element.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/group.element_order))

The *order* of an element $`g` in a multiplicative {bpref "group"}[group] $`G` is the least positive integer $`n` such that $`g^n` is the {bpref "alg.binary_operation.identity"}[identity element] of $`G`, if such an integer exist, and is $`\infty` otherwise.  In an additive group, the order of $`g` is the least positive integer $`n` such that $`ng=0`.  In both cases, the order of $`g` is also equal to the cardinality of the {bpref "group.cyclic"}[cyclic] {bpref "group.subgroup"}[subgroup] it generates.

Tau Ceti Review: [`orderOf`](https://taucetiproject.org/review/#/d/orderOf), [`addOrderOf`](https://taucetiproject.org/review/#/d/addOrderOf), [`orderOf_eq_zero_iff`](https://taucetiproject.org/review/#/d/orderOf_eq_zero_iff), [`Nat.card_zpowers`](https://taucetiproject.org/review/#/d/Nat.card_zpowers).

Depends on: {uses "alg.binary_operation.identity"}[] {uses "group"}[] {uses "group.cyclic"}[] {uses "group.subgroup"}[]
:::

:::definition "group.elementary" (lean := "TauCeti.IsElementary, TauCeti.IsPElementary, FDRep.character_mem_closure_indClassFun_linear_isElementary, FDRep.character_mem_closure_indClassFun_linear_isPElementary, Subgroup.indClassFun, LeanBridge.isPElementary_iff_exists_mulEquiv_prod")
*Elementary group.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/group.elementary))

A finite {bpref "group"}[group] is $`p`-*elementary* if it is the {bpref "group.direct_product"}[direct product] of a {bpref "group.cyclic"}[cyclic] group of order relatively prime to $`p` and a {bpref "group.pgroup"}[$`p`-group].  Brauer's induction theorem states that any {bpref "group.representation.character"}[character] of a finite group $`G` is an integer linear combination of inductions of linear characters from elementary subgroups of $`G` (for different primes $`p` dividing the order of $`G`).

Tau Ceti Review: [`TauCeti.IsElementary`](https://taucetiproject.org/review/#/d/TauCeti.IsElementary), [`TauCeti.IsPElementary`](https://taucetiproject.org/review/#/d/TauCeti.IsPElementary), [`Subgroup.indClassFun`](https://taucetiproject.org/review/#/d/Subgroup.indClassFun).

Depends on: {uses "group"}[] {uses "group.cyclic"}[] {uses "group.direct_product"}[] {uses "group.pgroup"}[] {uses "group.representation.character"}[]
:::

:::definition "group.exponent" (lean := "Monoid.exponent, Monoid.exponent_eq_zero_iff")
*Exponent of a group.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/group.exponent))

The *exponent of a {bpref "group"}[group]* $`G` is the smallest positive integer $`n` such that $`g^n=e` for all $`g\in G`.  If no such positive integer exists, then the exponent of the group is infinite.

Tau Ceti Review: [`Monoid.exponent`](https://taucetiproject.org/review/#/d/Monoid.exponent).

Depends on: {uses "group"}[]
:::

:::definition "group.fitting_subgroup" (lean := "Subgroup.fittingSubgroup, Subgroup.isNilpotent_fittingSubgroup, Subgroup.le_fittingSubgroup, Subgroup.isNilpotent_sup")
*Fitting subgroup of a group.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/group.fitting_subgroup))

The *Fitting subgroup* of a {bpref "group"}[group] $`G`, denoted $`\mathrm{Fit}(G)`, is the largest {bpref "group.subgroup.normal"}[normal] {bpref "group.subgroup"}[subgroup] of $`G` which is {bpref "group.nilpotent"}[nilpotent].  Since the product of a collection of normal nilpotent subgroups of a group is nilpotent, the Fitting subgroup is unique.

Depends on: {uses "group"}[] {uses "group.nilpotent"}[] {uses "group.subgroup"}[] {uses "group.subgroup.normal"}[]
:::

:::definition "group.frattini_subgroup" (lean := "frattini")
*Frattini subgroup of a group.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/group.frattini_subgroup))

If $`G` is a group, then the *Frattini subgroup* of $`G`, denoted $`\Phi(G)`, is the intersection of all {bpref "group.maximal_subgroup"}[maximal subgroups] of $`G`.  If there are no maximal subgroups of $`G`, then $`\Phi(G)=G`.

The Frattini subgroup is always a {bpref "group.characteristic_subgroup"}[characteristic subgroup], hence a {bpref "group.subgroup.normal"}[normal] subgroup, of $`G`.

Tau Ceti Review: [`frattini`](https://taucetiproject.org/review/#/d/frattini).

Depends on: {uses "group.characteristic_subgroup"}[] {uses "group.maximal_subgroup"}[] {uses "group.subgroup.normal"}[]
:::

:::definition "group.frobenius" (lean := "TauCeti.AffineGroup, TauCeti.AffineGroup.mem_range_toPermHom_iff, TauCeti.AffineGroup.mulEquivRangeToPermHom, TauCeti.card_affineGroup, TauCeti.AffineGroup.isSolvable, TauCeti.AffineGroup.isZGroup_iff, TauCeti.AffineGroup.isMetacyclic_iff, IsZGroup.isMetacyclic")
*Frobenius group.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/group.frobenius))

Given a prime power $`q`, the *Frobenius group* $`F_q` is the group of invertible affine transformations ($`x \mapsto ax + b`) on $`\F_q`.  Explicitly, it is the group

$$`F_q := \{ \varphi : \F_q \to \F_q \mid \exists a, b \in \F_q \text{ such that } a \neq 0 \text{ and } \varphi(x) = ax + b \text{ for all } x \in \F_q \}`

where the usual composition of maps is the group operation. It has {bpref "group.order"}[order] $`q(q-1)` and is a {bpref "group.z_group"}[Z-group] (and hence is {bpref "group.metacyclic"}[metacyclic] and {bpref "group.solvable"}[solvable]).

Tau Ceti Review: [`TauCeti.AffineGroup`](https://taucetiproject.org/review/#/d/TauCeti.AffineGroup), [`TauCeti.card_affineGroup`](https://taucetiproject.org/review/#/d/TauCeti.card_affineGroup).

Depends on: {uses "group.order"}[] {uses "group.solvable"}[] {uses "group.z_group"}[]
:::

:::definition "group.fuchsian" (lean := "Subgroup.IsCofinite")
*Fuchsian group.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/group.fuchsian))

A *Fuchsian group* is a discrete subgroup of $`\mathrm{PSL}(2,\mathbb{R})`  for the natural topology induced by the topology of $`2\times
2` real matrices.

We say that a Fuchsian group is of
the *first kind* if it has finite covolume for the hyperbolic metric {bpref "mf.upper_half_plane"}[$`d\mu=dxdy/y^2`], i.e.

$$`\text{covol}(G)=\int_{\mathfrak{F}(G)}d\mu<\infty,`

where $`\mathfrak{F}(G)` is the {bpref "group.fuchsian.fundamental_domain"}[fundamental domain] of $`G`.

Tau Ceti Review: [`Subgroup.IsCofinite`](https://taucetiproject.org/review/#/d/Subgroup.IsCofinite).

Depends on: {uses "group.fuchsian.fundamental_domain"}[] {uses "mf.upper_half_plane"}[]
:::

:::definition "group.fuchsian.action" (lean := "UpperHalfPlane.SLAction, UpperHalfPlane.coe_specialLinearGroup_apply, UpperHalfPlane.specialLinearGroup_apply")
*Action of $`\SL(2,\R)` in the upper half-plane.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/group.fuchsian.action))

The group $`\SL(2,\R)` acts on the {bpref "mf.upper_half_plane"}[upper half-plane] via
<b>linear fractional transformation</b>, given by

$$`\begin{pmatrix}a&b\\c&d \end{pmatrix}(z)
 =
\frac{a z + b}{c z + d} .`

Tau Ceti Review: [`UpperHalfPlane.SLAction`](https://taucetiproject.org/review/#/d/UpperHalfPlane.SLAction), [`UpperHalfPlane.coe_specialLinearGroup_apply`](https://taucetiproject.org/review/#/d/UpperHalfPlane.coe_specialLinearGroup_apply).

Depends on: {uses "mf.upper_half_plane"}[]
:::

:::definition "group.fuchsian.cusps" (lean := "Subgroup.CuspClasses, Subgroup.mk_eq_mk_iff_cusp, Matrix.SpecialLinearGroup.mapGL_smul_coe, Matrix.SpecialLinearGroup.mapGL_smul_infty")
*Cusps of a subgroup of the modular group.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/group.fuchsian.cusps))

The *cusps* of a subgroup $`\Gamma` of the {bpref "group.sl2z"}[modular group] are equivalence classes of points in $`\mathbb{Q}\cup\infty` under the action of $`\Gamma` by {bpref "group.fuchsian.action"}[linear fractional transformation], where for

$$`\gamma=\left(\begin{array}{ll}a&b\\c&d \end{array}\right)\in\Gamma,`

we define $`\gamma\infty = \frac{a}{c}` when $`c\neq 0`, and $`\gamma\infty = \infty` when $`c=0`.

Depends on: {uses "group.sl2z"}[]
:::

:::definition "group.fuchsian.cusps.width" (lean := "TauCeti.ModularForm.cuspTranslationOrbitWidth, TauCeti.Subgroup.integerCuspWidth")
*Width of a cusp.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/group.fuchsian.cusps.width))

The *width* of the {bpref "group.fuchsian.cusps"}[cusp] $`\infty`
for the group $`\Gamma` is the smallest number $`w` such that $`T^w=\left(\begin{matrix}1&w\\0&1\end{matrix}\right)\in\Gamma`. Furthermore, for a general $`x\in\mathbb{P}^1(\mathbb{Q})` and $`\gamma\in\Gamma` such that $`\gamma\infty=x`, we define the *width* of $`x` for $`\Gamma` to be the width of $`\infty` for $`\gamma^{-1}\Gamma\gamma`.

Note that $`T=\left(\begin{matrix}1&1\\0&1\end{matrix}\right)` is one of the *generators* of the {bpref "group.sl2z"}[modular group] $`\textrm{SL}_2(\mathbb{Z})`.

Tau Ceti Review: [`TauCeti.ModularForm.cuspTranslationOrbitWidth`](https://taucetiproject.org/review/#/d/TauCeti.ModularForm.cuspTranslationOrbitWidth), [`TauCeti.Subgroup.integerCuspWidth`](https://taucetiproject.org/review/#/d/TauCeti.Subgroup.integerCuspWidth).

Depends on: {uses "group.fuchsian.cusps"}[] {uses "group.sl2z"}[]
:::

:::definition "group.fuchsian.fundamental_domain" (lean := "ModularGroup.IsFundamentalDomain, ModularGroup.isFundamentalDomain_fd, ModularGroup.fd, UpperHalfPlane.Completed")
*Fundamental domain.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/group.fuchsian.fundamental_domain))

If $`G\subseteq\Gamma` is a subgroup of the {bpref "group.sl2z"}[modular group], then a closed set
$`F\in\mathcal{H}\cup\mathbb{Q}\cup\{\infty\}` is said
to be a *fundamental domain* for $`G` if:
<ol>
  <li> For any point $`z\in\mathcal{H}` there is a
$`g\in G` such that $`gz\in F`.</li>
  <li> If $`z\not=z'\in F` are equivalent with respect to the action of $`G`,
that is, if $`z'=gz` for some $`g\in G`, then $`z` and
$`z'` belong to $`\partial F`, the boundary of F.</li>
</ol>

Tau Ceti Review: [`ModularGroup.fd`](https://taucetiproject.org/review/#/d/ModularGroup.fd).

Depends on: {uses "group.sl2z"}[]
:::

:::definition "group.galois.absolute" (lean := "Field.absoluteGaloisGroup")
*Absolute Galois group.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/group.galois.absolute))

The *absolute Galois group* of a {bpref "ring.field"}[field] $`K` is the group of all automorphisms of the {bpref "nf.algebraic_closure"}[algebraic closure] of $`K` that fix the field $`K`.

Tau Ceti Review: [`Field.absoluteGaloisGroup`](https://taucetiproject.org/review/#/d/Field.absoluteGaloisGroup).

Depends on: {uses "ring.field"}[]
:::

:::definition "group.gassmann_equivalence" (lean := "Subgroup.IsGassmannEquivalent, Subgroup.gassmannClassLinearOrder, Subgroup.gassmannVector, Subgroup.gassmannSetoid, Subgroup.AlmostConjugate, Subgroup.isGassmannEquivalent_iff_nonempty_equiv_ofMulAction_rightRel, Subgroup.IsRepGassmannEquivalent, Subgroup.isRepGassmannEquivalent_iff_nonempty_equiv_ofMulAction_rightRel, Subgroup.isRepGassmannEquivalent_iff_isGassmannEquivalent, Subgroup.isRepGassmannEquivalent_iff_isGassmannEquivalent_map_mk', NumberField.dedekindZeta_fixedField_eq_of_isGassmannEquivalent, Subgroup.isRepGassmannEquivalent_equivalence, Subgroup.IsRepGassmannEquivalent.index_eq, Subgroup.isRepGassmannEquivalent_iff_forall_natCard_fixedBy_eq, Subgroup.isRepGassmannEquivalent_iff_isGassmannEquivalent_map, Subgroup.isRepGassmannEquivalent_iff_isGassmannEquivalent_map_normalCore, Subgroup.isGassmannEquivalent_iff_gassmannVector_eq, TauCeti.almostConjugate_iff_nonempty_equiv_ofMulAction")
*Gassmann equivalence.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/group.gassmann_equivalence))

Two {bpref "group.subgroup"}[subgroups] $`H_1` and $`H_2` of a finite {bpref "group"}[group] $`G` are *Gassmann equivalent* if, for every {bpref "group.conjugacy_class"}[conjugacy class] $`C` of $`G`, the sets $`C \cap H_1` and $`C \cap H_2` have the same size.  An ordering of the conjugacy classes of $`G` then induces an ordering of the Gassmann equivalence classes of subgroups of $`G`, just by lexicographically ordering the vectors of intersection counts.

An equivalent condition is that the permutation modules $`\Q[H_1\backslash G]` and $`\Q[H_2\backslash G]` are isomorphic as $`\Q[G]`-modules, which also applies to finite index subgroups $`H_1,H_2` of an infinite group $`G`; see Proposition 2.6 of \[[10.19086/da.29452](https://doi.org/10.19086/da.29452)\] for other equivalent definitions.

Gassmann equivalent subgroups of {bpref "gg.galois_group"}[Galois groups] of number fields give rise to {bpref "nf.arithmetically_equivalent"}[arithmetically equivalent] number fields.

Depends on: {uses "gg.galois_group"}[] {uses "group"}[] {uses "group.conjugacy_class"}[] {uses "group.subgroup"}[] {uses "nf.arithmetically_equivalent"}[]
:::

:::definition "group.general_linear" (lean := "Matrix.GeneralLinearGroup, GaloisField, Matrix.card_GL_field, Matrix.GeneralLinearGroup.mulEquivMulAut, Matrix.ProjGenLinGroup, Matrix.GeneralLinearGroup.center_eq_range_scalar")
*General linear group.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/group.general_linear))

The *general linear group* $`\GL(n,q)` is the group of $`n \times n` invertible matrices with entries in the {bpref "ring.field"}[field] $`\F_q` (the finite field with $`q` elements). It has order $`\prod_{k=0}^{n-1} (q^n - q^k)`.
If $`p` is prime, then $`\GL(n,p)` is the {bpref "group.automorphism"}[automorphism group] of the abelian group $`C_p^n`.

The *projective general linear group* $`\PGL(n, q)` is the {bpref "group.quotient"}[quotient] of $`\GL(n, q)` by its subgroup of scalar matrices.

Tau Ceti Review: [`Matrix.GeneralLinearGroup`](https://taucetiproject.org/review/#/d/Matrix.GeneralLinearGroup), [`GaloisField`](https://taucetiproject.org/review/#/d/GaloisField), [`Matrix.card_GL_field`](https://taucetiproject.org/review/#/d/Matrix.card_GL_field), [`Matrix.ProjGenLinGroup`](https://taucetiproject.org/review/#/d/Matrix.ProjGenLinGroup), [`Matrix.GeneralLinearGroup.center_eq_range_scalar`](https://taucetiproject.org/review/#/d/Matrix.GeneralLinearGroup.center_eq_range_scalar).

Depends on: {uses "group.automorphism"}[] {uses "group.quotient"}[] {uses "ring.field"}[]
:::

:::definition "group.generalized_quaternion" (lean := "QuaternionGroup, QuaternionGroup.card, QuaternionGroup.presentedGroupMulEquiv, QuaternionGroup.not_isComplement'_quaternionRotations, TauCeti.isCyclic_quaternionRotations, TauCeti.index_quaternionRotations")
*Generalized quaternion.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/group.generalized_quaternion))

The *(generalized) quaternion group* $`Q_n` is a special case of a {bpref "group.dicyclic"}[dicyclic] group $`\text{Dic}_m` when $`n=4m\geq 8` is a power of $`2`.

Tau Ceti Review: [`QuaternionGroup`](https://taucetiproject.org/review/#/d/QuaternionGroup), [`QuaternionGroup.card`](https://taucetiproject.org/review/#/d/QuaternionGroup.card), [`TauCeti.isCyclic_quaternionRotations`](https://taucetiproject.org/review/#/d/TauCeti.isCyclic_quaternionRotations), [`TauCeti.index_quaternionRotations`](https://taucetiproject.org/review/#/d/TauCeti.index_quaternionRotations).

Depends on: {uses "group.dicyclic"}[]
:::

:::definition "group.generators" (lean := "Subgroup.closure, Subgroup.closure_le, Subgroup.mem_closure")
*Generators of a group.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/group.generators))

If $`G` is a {bpref "group"}[group] and $`S` is a subset of $`G`, then $`S` is a set of *generators* if the smallest subgroup of $`G` containing $`S` equals $`G`.

Equivalently, $`S` generates $`G` if

$$`G=\bigcap_{S\subseteq H\leq G} H \,.`

The {bpref "group.automorphism"}[automorphism group] of $`G` acts on such $`S`, and we say $`S` and $`S'` are equivalent if they are related by this action.

Tau Ceti Review: [`Subgroup.closure`](https://taucetiproject.org/review/#/d/Subgroup.closure), [`Subgroup.closure_le`](https://taucetiproject.org/review/#/d/Subgroup.closure_le), [`Subgroup.mem_closure`](https://taucetiproject.org/review/#/d/Subgroup.mem_closure).

Depends on: {uses "group"}[] {uses "group.automorphism"}[]
:::

:::definition "group.group_mathlib_defn" (lean := "Monoid, Group, inv_mul_cancel")
*Group (mathlib).* ([LMFDB](https://beta.lmfdb.org/knowledge/show/group.group_mathlib_defn))

A group in mathlib is defined as a *monoid* (which has the data of a binary operation, an identity element $`1` and is associative) with an operation $`{}^{-1}` such that $`a^ {-1} * a = 1`.

Tau Ceti Review: [`Monoid`](https://taucetiproject.org/review/#/d/Monoid), [`Group`](https://taucetiproject.org/review/#/d/Group).
:::

:::definition "group.group_ring" (lean := "MonoidAlgebra")
*group ring.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/group.group_ring))

If $`G` is a {bpref "group"}[group] and $`R` is a {bpref "ring"}[ring], the *group ring* is the free $`R`-module with basis $`G` in which multiplication is defined via the distributive law.  It consists of all formal finite sums of the form $`\sum r_g g` with $`g\in G` and $`r_g\in R`.

Tau Ceti Review: [`MonoidAlgebra`](https://taucetiproject.org/review/#/d/MonoidAlgebra).

Depends on: {uses "group"}[] {uses "ring"}[]
:::

:::definition "group.haar_measure" (lean := "MeasureTheory.Measure.IsHaarMeasure, MeasureTheory.Measure.haarMeasure, MeasureTheory.Measure.haarMeasure_self, MeasureTheory.Measure.isHaarMeasure_eq_of_isProbabilityMeasure, MeasureTheory.Measure.regular_haarMeasure, MeasureTheory.Measure.isMulLeftInvariant_eq_smul_of_regular, TauCeti.haarProb_singleton")
*Haar measure of a topological group.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/group.haar_measure))

For $`G` a locally compact topological {bpref "group"}[group], a *Haar measure* on $`G` is a nonnegative, countably additive, real-valued measure on $`G` which is invariant under left translation on $`G`. Any such measure is also invariant under right translation on $`G`.

A Haar measure always exists and is unique up to multiplication by a positive scalar. If $`G` is compact, then the *normalized Haar measure* on $`G` is the unique Haar measure on $`G` under which $`G` has total measure 1.

As a special case, if $`G` is finite of {bpref "group.order"}[order] $`n`, then the normalized Haar measure is the uniform measure that assigns to each element the measure $`1/n`.

Tau Ceti Review: [`MeasureTheory.Measure.IsHaarMeasure`](https://taucetiproject.org/review/#/d/MeasureTheory.Measure.IsHaarMeasure), [`MeasureTheory.Measure.isHaarMeasure_eq_of_isProbabilityMeasure`](https://taucetiproject.org/review/#/d/MeasureTheory.Measure.isHaarMeasure_eq_of_isProbabilityMeasure), [`MeasureTheory.Measure.regular_haarMeasure`](https://taucetiproject.org/review/#/d/MeasureTheory.Measure.regular_haarMeasure), [`MeasureTheory.Measure.isMulLeftInvariant_eq_smul_of_regular`](https://taucetiproject.org/review/#/d/MeasureTheory.Measure.isMulLeftInvariant_eq_smul_of_regular), [`TauCeti.haarProb_singleton`](https://taucetiproject.org/review/#/d/TauCeti.haarProb_singleton).

Depends on: {uses "group"}[] {uses "group.order"}[]
:::

:::definition "group.hash"
*Hash for abstract groups.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/group.hash))

The data for abstract groups includes a hash (a 64-bit integer) which can be used to help identify groups up to isomorphism.  Isomorphic groups will have equal hash values; non-isomorphic groups will usually have different hashes but collisions are possible.

- If the group is of an order which can be identified by both Magma and Gap, we store the id number for that order as its hash.

- Otherwise, we define two subsidiary functions: $`\texttt{CollapseIntList}` and $`\texttt{EasyHash}`.

- $`\texttt{CollapseIntList}` takes a list $`\texttt{L}` of integers as input and produces a 64-bit integer, starting with $`\texttt{out} = 997\cdot\operatorname{len}(\texttt{L})` and sequentially setting $`\texttt{out} = \operatorname{xor}(\texttt{L}[\texttt{i}] \mod P, (1000003\cdot\texttt{out}) \mod P)` for $`i=1, \dots, \operatorname{len}(\texttt{L})`, where $`P = 9223372036854775783`.  When applied to list of lists, it is called recursively on each entry in the list.

- $`\texttt{EasyHash}` takes a group as input and returns the id number if both Magma and Gap can identify the group; otherwise it constructs the sorted list of triples $`[o,m,c]` where $`c` is the number of conjugacy classes of order $`o` and size $`m`, and returns the value of $`\texttt{CollapseIntList}` applied to that list.

- If the group is {bpref "group.abelian"}[abelian], the hash value is just $`\texttt{CollapseIntList}` applied to the {bpref "group.abelian_invariants"}[Smith abelian invariants].

- Otherwise, the hash value of $`G` is $`\texttt{CollapseIntList}` applied to the sorted list of pairs $`[\# H, \texttt{EasyHash}(H)]` as $`H` varies over $`G` and its maximal subgroups.

As an indication of the effectiveness of this hash function, there are 10,494,213 groups of order 512 and 10,487,714 distinct hash values among them.  Among the 544,831 groups currently in the LMFDB, there are 4,742 hash values that are duplicated; in 4,136 cases there are only two groups with that hash, and the largest number of groups with the same hash value is [22](/Groups/Abstract/?hash=5120%234714647875464396655).

Depends on: {uses "group.abelian"}[] {uses "group.abelian_invariants"}[]
:::

:::definition "group.heisenberg" (lean := "TauCeti.HeisenbergGroup, TauCeti.HeisenbergGroup.mulEquivUpperUnitriangularGroup, TauCeti.HeisenbergGroup.natCard_zmod, TauCeti.HeisenbergGroup.not_isMulCommutative, TauCeti.HeisenbergGroup.exists_forall_iff_nonempty_mulEquiv, TauCeti.HeisenbergGroup.nonempty_mulEquiv_or_nonempty_mulEquiv_modularPCubedGroup, TauCeti.HeisenbergGroup.exponent_zmod, TauCeti.HeisenbergGroup.nonempty_mulEquiv_of_exponent_eq")
*Heisenberg group.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/group.heisenberg))

Given a prime $`p`, the *Heisenberg group* $`\He_p` is the group of $`3 \times 3` unitriangular matrices over the finite field $`\F_p`.  Explicitly, it is given by

$$`\He_p := \left\{ \begin{pmatrix} 1 & a & b \\ 0 & 1 & c \\ 0 & 0 & 1 \\ \end{pmatrix} \mid a, b, c \in \F_p \right\}`

with the usual matrix multiplication as the group operation. It has order $`p^3`, and is one of only two non-abelian groups of order $`p^3`.  In particular, for an odd prime $`p`, it is the unique non-abelian group of order $`p^3` and exponent $`p`.

Tau Ceti Review: [`TauCeti.HeisenbergGroup`](https://taucetiproject.org/review/#/d/TauCeti.HeisenbergGroup).
:::

:::definition "group.homomorphism" (lean := "MonoidHom, MonoidHom.mk'")
*Group homomorphism.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/group.homomorphism))

If $`G` and $`H` are {bpref "group"}[groups], then a *group homomorphism* from $`G` to $`H` is a function

$$`f:G\to H`

such that for all $`a,b\in G`, $`f(a*b)=f(a)*f(b)`.

Tau Ceti Review: [`MonoidHom`](https://taucetiproject.org/review/#/d/MonoidHom), [`MonoidHom.mk'`](https://taucetiproject.org/review/#/d/MonoidHom.mk%27).

Depends on: {uses "group"}[]
:::

:::definition "group.hyperelementary" (lean := "TauCeti.IsHyperelementary, TauCeti.IsPHyperelementary, isHyperelementary_iff_exists_mulEquiv_semidirectProduct, isPHyperelementary_iff_exists_mulEquiv_semidirectProduct, one_mem_closure_indClassFun_one_isHyperelementary, one_mem_closure_character_ind_trivial_isHyperelementary, one_mem_closure_indClassFun_one_isPHyperelementary, one_mem_permCharSpan_isHyperelementary, one_mem_permCharSpan_isPHyperelementary, mul_mem_permCharSpan_isPHyperelementary, natCard_fixedBy_pHyperelementaryOfSylow_self, MulAction.natCard_fixedBy_modEq_pFreePart, natCard_fixedBy_mem_permCharSpan, exists_nsmul_one_mem_permCharSpan_isPHyperelementary, isPHyperelementary_pHyperelementaryOfSylow, TauCeti.IsPHyperelementary.isCyclic_of_not_dvd")
*Hyperelementary group.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/group.hyperelementary))

A finite {bpref "group"}[group] $`G` is *hyperelementary* if it is an {bpref "group.nonsplit_product"}[extension] $`G \simeq C \rtimes P` of a {bpref "group.pgroup"}[$`p`-group] $`P` by a {bpref "group.cyclic"}[cyclic] group $`C` of order prime to $`p`.  Solomon's induction theorem states that the trivial {bpref "group.representation.character"}[character] is an integer linear combination of inductions of trivial characters from hyperelementary subgroups of $`G` (for various primes dividing the {bpref "group.order"}[order] of $`G`).

Tau Ceti Review: [`TauCeti.IsHyperelementary`](https://taucetiproject.org/review/#/d/TauCeti.IsHyperelementary), [`TauCeti.IsPHyperelementary`](https://taucetiproject.org/review/#/d/TauCeti.IsPHyperelementary).

Depends on: {uses "group"}[] {uses "group.cyclic"}[] {uses "group.nonsplit_product"}[] {uses "group.order"}[] {uses "group.pgroup"}[] {uses "group.representation.character"}[]
:::

:::definition "group.inner_automorphism" (lean := "MulAut.conj, MulAut.conj_apply")
*Inner automorphism of a group.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/group.inner_automorphism))

If $`G` is a {bpref "group"}[group] and $`g\in G`, then the function $`\phi_g:G\to G` given by conjugation by $`g`

$$`\phi_g(x) = gxg^{-1}`

is an {bpref "group.automorphism"}[automorphism] of $`G` called an *inner automorphism*.

The set of inner automorphisms $`\mathrm{Inn}(G)` is a
{bpref "group.subgroup"}[subgroup] of $`\Aut(G)`, and

$$`\mathrm{Inn}(G) \cong G/Z(G)`

where $`Z(G)` is the {bpref "group.center"}[center] of $`G`.

Tau Ceti Review: [`MulAut.conj`](https://taucetiproject.org/review/#/d/MulAut.conj), [`MulAut.conj_apply`](https://taucetiproject.org/review/#/d/MulAut.conj_apply).

Depends on: {uses "group"}[] {uses "group.automorphism"}[] {uses "group.center"}[] {uses "group.subgroup"}[]
:::

:::definition "group.isoclinism" (lean := "Group.Isoclinism, Group.centralCommutatorMap, Group.IsIsoclinic, Group.Isoclinism.centerInfCommutatorEquiv, Group.exists_finite_isStemGroup_isIsoclinic, Group.not_forall_nat_card_eq_of_isIsoclinic, Group.IsIsoclinic.nilpotencyClass_eq, Group.IsIsoclinic.derivedLength_eq, Group.IsIsoclinic.derivedLength_eq_of_isPerfect_iff, Group.IsIsoclinic.refl, Group.IsIsoclinic.symm, Group.IsIsoclinic.trans, Group.exists_isStemGroup_isIsoclinic, Group.IsIsoclinic.isNilpotent_iff, Group.IsIsoclinic.isSolvable_iff, Group.IsIsoclinic.nilpotencyClass_ne_of_subsingleton, Group.IsIsoclinic.derivedLength_ne_of_subsingleton, Group.isIsoclinic_of_surjective, Group.isIsoclinic_quotient")
*Isoclinism.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/group.isoclinism))

For a group $`G` and its {bpref "group.commutator_subgroup"}[commutator] $`G'`, write $`\omega_G` for the map $`G \times G \to G'` defined by $`\omega_G(x, y) = x^{-1}y^{-1}xy`, and note that $`\omega_G` descends to a map on $`G / Z(G) \times G / Z(G)`.
An *isoclinism* between two groups $`G_1` and $`G_2` is a pair of isomorphisms between their {bpref "group.inner_automorphism"}[inner automorphism groups] and their {bpref "group.commutator_subgroup"}[commutator subgroups]

$$`\phi : G_1 / Z(G_1) \to G_2 / Z(G_2)`

$$`\sigma : G_1' \to G_2'`

 so that

$$`\sigma \circ \omega_{G_1} = \omega_{G_2} \circ (\phi \times \phi).`

This is an equivalence relation on groups, and each equivalence class contains at least one {bpref "group.stem_group"}[stem group].  Note that order is not an isoclinism invariant, but {bpref "group.nilpotent"}[nilpotency class] and {bpref "group.derived_series"}[solvable length] are (except for the trivial group).

Depends on: {uses "group.commutator_subgroup"}[] {uses "group.derived_series"}[] {uses "group.inner_automorphism"}[] {uses "group.nilpotent"}[]
:::

:::definition "group.isomorphism" (lean := "MulEquiv, MulEquiv.ofBijective")
*Group isomorphism.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/group.isomorphism))

A *group isomorphism* is a {bpref "group.homomorphism"}[group homomorphism] $`f:G\to H` which is bijective.

Tau Ceti Review: [`MulEquiv`](https://taucetiproject.org/review/#/d/MulEquiv), [`MulEquiv.ofBijective`](https://taucetiproject.org/review/#/d/MulEquiv.ofBijective).

Depends on: {uses "group.homomorphism"}[]
:::

:::definition "group.label"
*Label of a group.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/group.label))

The *label* for a {bpref "group"}[group] $`G` has the form $`\mathtt{N.i}`, where $`\mathtt{N}` is the {bpref "group.order"}[order] of the group and $`\mathtt{i}` is the small group id that distinguishes groups of the same order (as determined in GAP). If a group is not in GAP Small Groups database, we replace $`\mathtt{i}` with an incrementing letter code, assigning labels to groups as they are added to our database.

Subgroups are {bpref "group.subgroup_label"}[labeled] using the ambient group, index, and an ordering of subgroups up to automorphism and then up to conjugacy with the same  invariants.

*Partially formalised*: the Work tracker says what is missing. Declarations (LeanBridge): `Group.Label`, `Group.Label.toString`, `Group.Label.IsConsistent`, `Group.IsLabelling`, `Group.IsLabelling.eq_iff`.

Depends on: {uses "group"}[] {uses "group.order"}[]
:::

:::definition "group.label_complex_group_char"
*Label of irreducible complex characters of groups.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/group.label_complex_group_char))

The *label* of an irreducible complex character of a {bpref "group"}[group] has the format $`N.i.dcj` where $`N.i` is the label for the group, $`d` is the dimension, $`c` is a lower-case letter code for the rational class of this character, and $`j` is an enumeration of characters within that rational class ($`j` is omitted if the rational class is a singleton).

*Partially formalised*: the Work tracker says what is missing. Declarations (LeanBridge): `FDRep.ComplexCharacterLabel`, `FDRep.ComplexCharacterLabel.IsConsistent`, `FDRep.IsComplexCharacterLabelling`, `FDRep.rationalClass`, `FDRep.rationalClass_subsingleton_iff`.

Depends on: {uses "group"}[]
:::

:::definition "group.label_conjugacy_class"
*Label of a conjugacy class.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/group.label_conjugacy_class))

The *label* of a rational {bpref "group.conjugacy_class"}[conjugacy class] of a group $`G` has the format $`NA` where $`N` is the order of elements in the conjugacy class, $`A` is a sequence of capital letters.

The *label* of a complex {bpref "group.conjugacy_class"}[conjugacy class] of a group $`G` has the format $`NAj` where $`NA` is the label of the division containing it, (so $`N` is the order of elements in the conjugacy class), and $`j` is an enumeration of class within that rational conjugacy class ($`j` is omitted if there is a single class within rational conjugacy classes).

*Partially formalised*: the Work tracker says what is missing. Declarations (LeanBridge): `RatConjClasses.Label`, `RatConjClasses.Label.IsConsistent`, `ConjClasses.Label`, `ConjClasses.Label.IsConsistent`, `ConjClasses.IsLabelling`.

Depends on: {uses "group.conjugacy_class"}[]
:::

:::definition "group.label_rational_group_char"
*Label of rational character of a group.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/group.label_rational_group_char))

The *label of a rational character* of a {bpref "group"}[group] has the form $`N.i.oj` where $`N.i` is the label for the group, $`o` is the order of elements in this class and $`j` is a lower-case letter code.

*Partially formalised*: the Work tracker says what is missing. Declarations (LeanBridge): `FDRep.RationalCharacterLabel`, `FDRep.RationalCharacterLabel.IsConsistent`, `FDRep.IsRationalCharacterLabelling`, `FDRep.finrank_eq_of_rationalCharacter_eq`, `FDRep.rationalCharacter_apply_one`.

Depends on: {uses "group"}[]
:::

:::definition "group.lie_type"
*Finite Lie Group Names.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/group.lie_type))

We describe finite {bpref "group"}[groups] of Lie type as follows:

<ul>
<li> $`\mathrm{GL}(n,q)` denotes the {bpref "group.general_linear"}[general linear group] of degree $`n` over the finite field of order $`q`.

<li> $`\mathrm{O}(n,q)` denotes the general {bpref "group.orthogonal"}[orthogonal group] of degree $`n` over the finite field of order $`q`.

<li> $`\mathrm{U}(n,q)` denotes the {bpref "group.unitary"}[general unitary group] of degree $`n` over the finite field of order $`q`.

<li> $`\mathrm{SL}(n,q)` denotes the {bpref "group.special_linear"}[special linear group] of degree $`n` over the finite field of order $`q`.

<li> $`\mathrm{Sp}(n,q)` denotes the {bpref "group.symplectic"}[symplectic group] of degree $`n` over the finite field of order $`q`.

<li> $`\mathrm{SO}(n,q)` denotes the {bpref "group.orthogonal"}[special orthogonal group] of degree $`n` over the finite field of order $`q`.

<li> $`\mathrm{SU}(n,q)` denotes the {bpref "group.unitary"}[special unitary group] of degree $`n` over the finite field of order $`q`.

<li> $`\mathrm{Spin}(n,q)` denotes the spin group of degree $`n` over the finite field of order $`q`. It is a Lie group whose underlying manifold is the double cover of the special orthogonal group $`\mathrm{SO}(n,q)`.
</ul>

<ul>
<li> <b> Conformal groups: </b>
<ul>
<li>
$`\mathrm{GO}(n,q)` denotes the conformal orthogonal group of degree $`n` over the finite field of order $`q` consists of the product of the orthogonal group $`\mathrm{O}(n,q)` with the group of dilations. $`\mathrm{CSO}(n,q)` is defined in similar manner.

<li> $`\mathrm{GSp}(n,q)` denotes the conformal symplectic group of degree $`n` over the finite field of order $`q`. It preserves the standard alternating form up to a non-zero scalar multiple.

<li> $`\mathrm{GU}(n,q)` denotes the conformal symplectic group of degree $`n` over the finite field of order $`q`. It preserves the standard hermitian form up to a non-zero scalar multiple.

</ul>
</ul>

<ul>
<li> <b> Projective groups: </b> $`\mathrm{PG}(n,q)` denotes the projective version of the group $`G(n,q)`, which is the quotient of $`G(n,q)` by its {bpref "group.center"}[center].
</ul>

<ul>
<li> <b> {bpref "group.automorphism"}[Automorphism Groups]: </b>
<ul>
<li> $`\mathrm{P\Gamma L}(n,q)` denotes the automorphism group of $`\mathrm{PGL}(n,q)`.
<li> $`\mathrm{P\Sigma L}(n,q)` denotes the automorphism group of $`\mathrm{PSL}(n,q)`.
<li> $`\mathrm{P\Gamma U}(n,q)` denotes the automorphism group of $`\mathrm{PGU}(n,q)`.
<li> $`\mathrm{P\Sigma Sp}(n,q)` denotes the automorphism group of $`\mathrm{PSp}(n,q)`.
</ul>
</ul>

<ul>
<li>  When the degree $`n` is even, there are two inequivalent non-degenerate quadratic forms giving rise to two non-isomorphic orthogonal groups $`\mathrm{O}^{+}(n,q)` and $`\mathrm{O}^{-}(n,q)` (see this [wiki page](https://en.wikipedia.org/wiki/Orthogonal_group#Over_finite_fields)).

<br><br>
$`H^{+}(n,q)` and $`H^{-}(n,q)` are defined similarly for $`H=\mathrm{GO}, \mathrm{GSO}, \mathrm{SO}, \mathrm{PSO}, \mathrm{PGO}, \mathrm{Spin}`.

</ul>

<ul>
<li> For $`n\ge 3` odd, $`\Omega(n,q)` is the {bpref "group.subgroup"}[subgroup] of $`\mathrm{SO}(n,q)` such that  $`\mathrm{P}\Omega(n,q)` is {bpref "group.simple"}[simple]. If $`q` is odd, the group $`\Omega(n,q)` is the kernel of the spinor norm map on $`\mathrm{SO}(n,q)`; if $`q` is even, it is the kernel of the Dickson invariant.

<br><br>
For $`n\ge 2` even and $`q` is odd, $`\Omega^{+}(n,q)` (resp. $`\Omega^{-}(n,q)`) is the kernel of the spinor norm map on $`\mathrm{SO}^{+}(n,q)` (resp. $`\mathrm{SO}^{-}(n,q)`); if q is even, it is the kernel of the Dickson invariant.

$`\mathrm{P}\Omega^{+}(n,q)` and $`\mathrm{P}\Omega^{-}(n,q)` are defined in a similar manner.
</ul>

<ul>
<li> <b> Affine Groups: </b>
<ul>
<li> $`\mathrm{AGL}(n,q)` denotes the {bpref "group.affine_general_linear"}[affine general linear group] of degree $`n` over the finite field of order $`q`.
<li> $`\mathrm{ASL}(n,q)` denotes the {bpref "group.affine_special_linear"}[affine special linear group] of degree $`n` over the finite field of order $`q`.
<li> $`\mathrm{A\Sigma Sp}(n,q)` denotes the {bpref "group.affine_symplectic"}[affine special symplectic group ] of degree $`n` over the finite field of order $`q`.

<li> $`\mathrm{A\Gamma L}(n,q)`, $`\mathrm{A\Sigma L}(n,q)` and $`\mathrm{ASp}(n,q)` are defined in a similar manner.
</ul>
</ul>

<ul>
<li> <b> {bpref "group.chevalley"}[Chevalley groups]: </b>
<ul>
<li> $`\mathrm{A_n}(q)` is the special linear group $`\mathrm{SL}(n+1,q)`.
<li> $`\mathrm{B_n}(q)` is the orthogonal group $`\Omega(2n+1,q)`.
<li> $`\mathrm{C_n}(q)` is the symplectic group  $`\mathrm{Sp}(2n,q)`.
<li> $`\mathrm{D_n}(q)` is the orthogonal group $`\Omega^{+}(2n,q)`.

<li> $`\mathrm{E}(7,q)`, $`\mathrm{E}(8,q)`, $`\mathrm{F}(4,q)`, $`\mathrm{G}(2,q)` are the exceptional groups.
</ul>
</ul>

Note that Magma uses slightly different notation.  You can see the  [Magma documentation](https://magma.maths.usyd.edu.au/magma/handbook/text/770) for more details.

*Partially formalised*: the Work tracker says what is missing. Declarations (LeanBridge · Tau Ceti): `QuadraticForm.conformalOrthogonalGroup`, `Matrix.conformalUnitaryGroup`, `Matrix.ProjectiveGeneralUnitarySemilinearGroup`, `Matrix.ProjectiveSymplecticSemilinearGroup`, `AffineEquiv.AffineSymplecticSemilinearGroup`, `CliffordAlgebra.spinDoubleCoverSpinorNormKernel`, `Matrix.generalSymplecticGroup`, `QuadraticForm.omegaGroup`, `QuadraticForm.specialOrthogonalGroupParabolicFormEquiv`, `QuadraticForm.isEmpty_orthogonalGroup_hyperbolicForm_mulEquiv_ellipticForm`, `QuadraticForm.isSimpleGroup_projectiveOmegaGroup_parabolicForm_of_ne_zero`, `QuadraticForm.isSolvable_chevalleyB_one`, `QuadraticForm.not_isSimpleGroup_chevalleyB_one`, `QuadraticForm.not_isSimpleGroup_quotient_center_chevalleyB_one`, `QuadraticForm.not_isSimpleGroup_projectiveOmegaGroup_parabolicForm_one`, `QuadraticForm.isSimpleGroup_projectiveSpecialOrthogonalGroup_parabolicForm`, `QuadraticForm.not_isSimpleGroup_projectiveSpecialOrthogonalGroup_parabolicForm_two`.

Depends on: {uses "group"}[] {uses "group.affine_general_linear"}[] {uses "group.affine_special_linear"}[] {uses "group.affine_symplectic"}[] {uses "group.automorphism"}[] {uses "group.center"}[] {uses "group.chevalley"}[] {uses "group.general_linear"}[] {uses "group.orthogonal"}[] {uses "group.simple"}[] {uses "group.special_linear"}[] {uses "group.subgroup"}[] {uses "group.symplectic"}[] {uses "group.unitary"}[]
:::

:::definition "group.linear" (lean := "Matrix.ProjGenLinGroup, TauCeti.GeneralLinear.hopfIdealPointsSubgroup, TauCeti.ProjectiveGeneralLinear.coordinateHopfAlgebra, Matrix.GeneralLinearGroup.center_eq_range_scalar, Matrix.ProjGenLinGroup.mulEquivRangeToPermHom, Matrix.ProjectiveSpecialLinearGroup.isSimpleGroup_fin, Matrix.ProjGenLinGroup.isAlmostSimple_fin, Matrix.ProjGenLinGroup.isSimpleGroup_fin_iff, Matrix.ProjectiveSpecialLinearGroup.centralizer_range_toPGL, Matrix.ProjGenLinGroup.isAlmostSimple_of_isSimpleGroup, Matrix.ProjGenLinGroup.isSimpleGroup_iff_coprime, IsAlmostSimple.of_centralizer_eq_bot, Matrix.ProjectiveSpecialLinearGroup.toPGL_injective, Matrix.ProjGenLinGroup.toPermHom_injective")
*Linear and Projective Linear Groups.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/group.linear))

Over any field $`K`, linear group usually refers to an algebraic group which is a (Zariski closed) subgroup of the general linear group GL$`(n,K)` of invertible $`n\times n` matrices with coefficients in $`K`. Similarly, projective linear group refers to a closed subgroup of $`\text{PGL}(n,K)=\text{GL}(n,K)/\{\text{scalar matrices}\}`, the group of linear automorphisms of the projective $`n`-space. When $`K=\mathbb{F}_q` is a finite field, these groups are finite, and often simple or almost simple, and so they play an important role in the classification of finite simple groups.

Tau Ceti Review: [`Matrix.ProjGenLinGroup`](https://taucetiproject.org/review/#/d/Matrix.ProjGenLinGroup), [`TauCeti.GeneralLinear.hopfIdealPointsSubgroup`](https://taucetiproject.org/review/#/d/TauCeti.GeneralLinear.hopfIdealPointsSubgroup), [`TauCeti.ProjectiveGeneralLinear.coordinateHopfAlgebra`](https://taucetiproject.org/review/#/d/TauCeti.ProjectiveGeneralLinear.coordinateHopfAlgebra), [`Matrix.GeneralLinearGroup.center_eq_range_scalar`](https://taucetiproject.org/review/#/d/Matrix.GeneralLinearGroup.center_eq_range_scalar).
:::

:::definition "group.linear_automorphism" (lean := "Matrix.GeneralSemilinearGroup, Matrix.SpecialSemilinearGroup, Matrix.ProjectiveGeneralSemilinearGroup, Matrix.ProjectiveSpecialSemilinearGroup, Matrix.GeneralLinearGroup.entrywiseAut")
*Linear group twisted by automorphisms.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/group.linear_automorphism))

The group $`\Gamma\mathrm{L} (n,q)` is the semi-direct product of $`\GL(n,q)` with the group of field automorphisms $`A = \Aut(\F_q / \F_p)`, acting $`\GL(n,q)` entry-wise. Similarly, $`\Sigma \mathrm{L}(n,q)` is the semi-direct product of $`\SL(n,q)` with $`A`.

The projective linear groups twisted by automorphisms are $`\PGammaL(n,q)` and $`\PSigmaL(n,q)`, the quotients of $`\Gamma \mathrm{L}(n,q)` and $`\Sigma \mathrm{L}(n,q)`, respectively, by their subgroups of scalar matrices.
:::

:::definition "group.lower_central_series" (lean := "Subgroup.lowerCentralSeries, Subgroup.nilpotent_iff_lowerCentralSeries")
*Lower central series of a group.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/group.lower_central_series))

If $`G` is a {bpref "group"}[group], for subsets $`A` and $`B` let $`[A,B]` be the {bpref "group.subgroup"}[subgroup] generated by commutators of $`A` and $`B`, i.e.,

$$`[A,B] = \langle a^{-1}b^{-1}ab\mid a\in A \text{ and } b\in B\rangle.`

Further, let $`G^0=G` and for $`i>0`, $`G^i = [G,G^{i-1}]`.  Then, the *lower central series* of $`G` is a {bpref "group.normal_series"}[normal series] of subgroups

$$`G \unrhd G^1 \unrhd G^2 \unrhd \cdots .`

Then, $`G` is {bpref "group.nilpotent"}[nilpotent] if and only if $`G^k =\langle e\rangle` for some $`k>0`.

Tau Ceti Review: [`Subgroup.lowerCentralSeries`](https://taucetiproject.org/review/#/d/Subgroup.lowerCentralSeries), [`Subgroup.nilpotent_iff_lowerCentralSeries`](https://taucetiproject.org/review/#/d/Subgroup.nilpotent_iff_lowerCentralSeries).

Depends on: {uses "group"}[] {uses "group.nilpotent"}[] {uses "group.normal_series"}[] {uses "group.subgroup"}[]
:::

:::definition "group.matrix_group" (lean := "Matrix.GeneralLinearGroup, Subgroup")
*Matrix group.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/group.matrix_group))

A matrix group is a subgroup of $`\GL_n(R)` for some commutative ring $`R`.

A given abstract group may have more than one presentation as a matrix group over different rings $`R`.

The value $`z_k` in a given matrix represents a primitive element of the finite field $`\F_{p^k}` for some prime $`p`.

Tau Ceti Review: [`Matrix.GeneralLinearGroup`](https://taucetiproject.org/review/#/d/Matrix.GeneralLinearGroup), [`Subgroup`](https://taucetiproject.org/review/#/d/Subgroup).
:::

:::definition "group.maximal_quotient" (lean := "MonoidHom.IsMaximalQuotient, QuotientGroup.isMaximalQuotient_mk'")
*Maximal quotient of a group.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/group.maximal_quotient))

A *maximal quotient* $`M = G/K` of a {bpref "group"}[group] $`G` is a {bpref "group.quotient"}[quotient] of $`G` with the property that if $`H \le K` is normal in $`G` then either $`H=K` or $`H=1`.  Equivalently, $`K` is a {bpref "group.minimal_normal"}[minimal normal subgroup] of $`G`.

Depends on: {uses "group"}[] {uses "group.minimal_normal"}[] {uses "group.quotient"}[]
:::

:::definition "group.maximal_subgroup" (lean := "IsCoatom, IsCoatom.le_iff")
*Maximal subgroup of a group.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/group.maximal_subgroup))

If $`G` is a group, a subgroup $`M` is a *maximal subgroup* if for every subgroup $`H` such that $`M\subseteq H \subseteq G`, either $`H=M` or $`H=G`.

Tau Ceti Review: [`IsCoatom`](https://taucetiproject.org/review/#/d/IsCoatom), [`IsCoatom.le_iff`](https://taucetiproject.org/review/#/d/IsCoatom.le_iff).
:::

:::definition "group.metabelian" (lean := "IsMetabelian, Group.pRank, IsExtraspecial, isMetabelian_iff_exists_normal, IsMetacyclic.isMetabelian, DihedralGroup.isMetabelian, QuaternionGroup.isMetabelian, IsExtraspecial.isMetabelian, IsPGroup.isMetabelian_of_pRank_le_one, not_isMetacyclic_elementaryAbelian_two_three, isMetabelian_of_commutator_le_center")
*Metabelian group.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/group.metabelian))

A finite group $`G` is *metabelian* if its commutator subgroup is abelian. Equivalently, $`G` is an extension of an abelian group by an abelian group. Metabelian groups are {bpref "group.solvable"}[solvable], and they include all {bpref "group.abelian"}[abelian], {bpref "group.dihedral"}[dihedral], {bpref "group.generalized_quaternion"}[quaternion], {bpref "group.metacyclic"}[metacyclic], extra​special groups and groups of $`p`-rank one.

Every {bpref "group.metacyclic"}[metacylic] group is metabelian, but the converse does not hold, as shown by [these examples](https://beta.lmfdb.org/Groups/Abstract/?metacyclic=no&metabelian=yes).

Depends on: {uses "group.abelian"}[] {uses "group.dihedral"}[] {uses "group.generalized_quaternion"}[] {uses "group.solvable"}[]
:::

:::definition "group.metacyclic" (lean := "IsMetacyclic, IsMetacyclic.isSupersolvable, IsMetacyclic.isMGroup, IsZGroup.isMetacyclic, IsKleinFour.isMetacyclic, IsKleinFour.not_isZGroup")
*Metacyclic group.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/group.metacyclic))

A metacyclic group is an {bpref "group.nonsplit_product"}[extension] of a cyclic group by a cyclic group.  All metacyclic groups are {bpref "group.supersolvable"}[supersolvable] and in particular {bpref "group.monomial"}[monomial].

Every {bpref "group.z_group"}[Z-group] is metacyclic, but the converse does not hold, as shown by [these examples](https://beta.lmfdb.org/Groups/Abstract/?metacyclic=yes&Zgroup=no).

Depends on: {uses "group.monomial"}[] {uses "group.nonsplit_product"}[] {uses "group.supersolvable"}[] {uses "group.z_group"}[]
:::

:::definition "group.min_complex_irrep_deg" (lean := "irreducibleDegree, Matrix.GeneralLinearGroup.representation")
*Minimal degree of a complex irrep.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/group.min_complex_irrep_deg))

The smallest positive integer $`d` such that the group $`G` admits a {bpref "group.representation.faithful"}[faithful] {bpref "group.representation.irrep"}[irreducible] complex representation of degree $`d`.

Depends on: {uses "group.representation.faithful"}[] {uses "group.representation.irrep"}[]
:::

:::definition "group.min_complex_rep_deg" (lean := "minFaithfulDegree, isLeast_minFaithfulDegree, minFaithfulDegree_eq_linearDegree, minFaithfulDegree_eq_one, minFaithfulDegree_eq_max_linearDegree_one, linearDegree")
*Minimal degree of a complex representation.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/group.min_complex_rep_deg))

The smallest positive integer $`d` such that the group $`G` admits a {bpref "group.representation.faithful"}[faithful] complex representation of degree $`d`.

Depends on: {uses "group.representation.faithful"}[]
:::

:::definition "group.min_faithful_linear" (lean := "linearDegree, irreducibleDegree, linearDegree_eq, irreducibleDegree_eq, linearDegree_complex_eq, irreducibleDegree_complex_eq, IsKleinFour.irreducibleDegree_complex_eq_neg_one, FDRep.exists_character_eq_galoisOrbitSum, FDRep.galoisOrbitSum_faithful_iff_forall, FDRep.isLeast_schurIndex_galoisOrbitSum, toHomUnits_permMatrixHom_comp_injective, Representation.injective_iff_character_eq_character_one, QuaternionGroup.three_le_linearDegree_rat, FDRep.algEquiv_comp_faithful_iff, QuaternionGroup.isRational_two, QuaternionGroup.injective_twoDimHom, exists_injective_iff_exists_nsmul_sum, irreducibleDegree_complex_eq_neg_one_of_not_isCyclic, FDRep.faithful_iff_of_mem_realGaloisConjugates, FDRep.sum_faithful_iff, QuaternionGroup.not_exists_trace_eq_twoDimHom, FDRep.exists_character_eq_trace, IntermediateField.trace_inclusion, FDRep.schurIndex_dvd_finrank_hom_baseChange, FDRep.algebraMap_character_eq_schurIndex_mul_galoisOrbitSum, FDRep.exists_character_eq_iff_mem_closure_rationalCharacter, FDRep.exists_character_eq_iff_mem_closure_realCharacter, FDRep.exists_character_eq_mul_rationalCharacter_iff, FDRep.exists_character_eq_mul_realCharacter_iff, FDRep.schurIndex_real_pos, QuaternionGroup.trace_ratQuaternionHom")
*Minimal faithful linear representations.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/group.min_faithful_linear))

A {bpref "group"}[group] $`G` can always be represented as a {bpref "group.matrix_group"}[matrix group], but the degree of the matrix group is constrained both by $`G` and the {bpref "ring"}[ring] $`R` from which the matrix entries are drawn.  The *linear degree* $`\operatorname{lin}_R(G)` is the minimal degree $`n` of a {bpref "group.representation.faithful"}[faithful] {bpref "group.representation.irrep"}[linear representation] $`\rho : G \hookrightarrow \GL_n(R)`, and the *irreducible degree* $`\operatorname{irr}_R(G)` is the minimal degree $`n` of a faithful {bpref "group.representation.irrep"}[irreducible] representation $`\rho: G \hookrightarrow \GL_n(R)`.  Note that, while a faithful linear representation always exists, there may be no faithful irreducible representations of $`G` (in which case we conventionally set $`\operatorname{irr}_R(G) = -1`).

For fields $`R` of {bpref "ring.characteristic"}[characteristic] 0, these values can be characterized in terms of the {bpref "group.complex_character_table"}[character table] of $`G`.  A {bpref "group.representation.character"}[character] $`\chi` of degree $`n` is faithful if the only $`g \in G` with $`\chi(g) = n` is $`g=1`.  The value $`\operatorname{irr}_{\mathbb{C}}(G)` can thus be read off of the character table, but computing $`\operatorname{lin}_{\mathbb{C}}(G)` requires finding linear combinations of characters that are faithful.

For fields $`k` that are not algebraically closed, summing over Galois orbits of complex characters yields {bpref "group.representation.rational_character"}[characters with values in $`k`], and the resulting characters will be faithful if and only if each of the summands is.  However, the {bpref "group.representation.schur_index"}[Schur index] now plays a role, since multiple copies of the given $`k`-values character may be needed in order to produce an actual representation with matrix entries in $`k`.  Both $`\operatorname{lin}_R(G)` and $`\operatorname{irr}_R(G)` are defined in terms of the matrix degree of a representation, which may be larger than the degree of a minimal faithful $`k`-valued character.

Depends on: {uses "group"}[] {uses "group.complex_character_table"}[] {uses "group.representation.character"}[] {uses "group.representation.faithful"}[] {uses "group.representation.irrep"}[] {uses "group.representation.rational_character"}[] {uses "group.representation.schur_index"}[] {uses "ring"}[] {uses "ring.characteristic"}[]
:::

:::definition "group.min_rational_irrep_deg" (lean := "irreducibleDegree, Matrix.GeneralLinearGroup.representation")
*Minimal degree of a rational irrep.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/group.min_rational_irrep_deg))

The smallest positive integer $`d` such that the group $`G` admits a {bpref "group.representation.faithful"}[faithful] {bpref "group.representation.irrep"}[irreducible] rational representation of degree $`d`.

Depends on: {uses "group.representation.faithful"}[] {uses "group.representation.irrep"}[]
:::

:::definition "group.min_rational_rep_deg" (lean := "minFaithfulDegree, isLeast_minFaithfulDegree, minFaithfulDegree_eq_linearDegree, minFaithfulDegree_eq_one, minFaithfulDegree_eq_max_linearDegree_one, linearDegree")
*Minimal degree of a rational representation.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/group.min_rational_rep_deg))

The smallest positive integer $`d` such that the group $`G` admits a {bpref "group.representation.faithful"}[faithful] rational representation of degree $`d`.

Depends on: {uses "group.representation.faithful"}[]
:::

:::definition "group.minimal_normal" (lean := "Subgroup.IsMinimalNormal, Subgroup.isMinimalNormal_iff")
*Minimal normal subgroup.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/group.minimal_normal))

A *minimal normal subgroup* $`K` of a {bpref "group"}[group] $`G` is a {bpref "group.subgroup.normal"}[normal subgroup] of $`G` with the property that if $`H \le K` is normal in $`G` then either $`H=K` or $`H=1`.  Equivalently, $`G / K` is a {bpref "group.maximal_quotient"}[maximal quotient] of $`G`.

Depends on: {uses "group"}[] {uses "group.subgroup.normal"}[]
:::

:::definition "group.mobius_function" (lean := "Subgroup.mobius, Subgroup.normalMobius, Subgroup.mobius_eq_neg_finsum, Subgroup.normalMobius_eq_neg_finsum")
*Möbius function of subgroup lattice.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/group.mobius_function))

Given a finite group $`G`, we define the *möbius subgroup function* $`\mu_G(H)` on the lattice of subgroups of $`G` by setting $`\mu_G(G) = 1` and then inductively using the relation

$$`\mu_G(H) = -\sum_{H' > H} \mu_G(H').`

Similarly, we define the *möbius quotient function* $`\nu_G(N)` on the lattice of normal subgroups of $`G` by setting $`\nu_G(1) = 1` and inductively using the relation

$$`\nu_G(N) = -\sum_{N' < N} \nu_G(N').`

The möbius subgroup function is used in computing the {bpref "group.rank"}[rank] of $`G`, while the möbius quotient function is used in computing the number of faithful representations of $`G`.

Depends on: {uses "group.rank"}[]
:::

:::definition "group.monomial" (lean := "IsMGroup, IsMGroup.isSolvable, IsMGroup.of_isSupersolvable, IsMGroup.of_isSolvable_of_isAGroup, IsMGroup.of_isSupersolvable_quotient, not_forall_isSupersolvable_of_isMGroup, not_forall_isSupersolvable_of_isSolvable_of_isAGroup, not_forall_isMGroup_of_isSolvable")
*Monomial group.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/group.monomial))

A group $`G` is *monomial* or an *M-group* if every complex irreducible representation of $`G` is induced from a $`1`-dimensional representation of some subgroup. Such a group is always {bpref "group.solvable"}[solvable], and monomial groups include all {bpref "group.supersolvable"}[supersolvable] groups and solvable A-groups. A purely group-theoretic description of monomial groups is not known.

While every supersolvable group is monomial, the converse does not hold, as shown by [these examples](https://beta.lmfdb.org/Groups/Abstract/?monomial=yes&supersolvable=no).  Similarly, [these examples](https://beta.lmfdb.org/Groups/Abstract/?solvable=yes&Agroup=yes&supersolvable=no) show that not every solvable A-group is supersolvable.  There are also [examples](https://beta.lmfdb.org/Groups/Abstract/?solvable=yes&monomial=no) of solvable groups that are not monomial.

Depends on: {uses "group.solvable"}[] {uses "group.supersolvable"}[]
:::

:::definition "group.name" (lean := "TauCeti.AffineGroup, TauCeti.AffineGroup.mulEquivRangeToPermHom, OtherDihedralGroup, ZMod.involutionMulAut_otherDihedralUnit_ne_one, SemidirectProduct.nonempty_mulEquiv_otherDihedralGroup_iff, TauCeti.HeisenbergGroup.natCard_zmod, TauCeti.HeisenbergGroup.exponent_zmod, TauCeti.HeisenbergGroup.nonempty_mulEquiv_of_exponent_eq, TauCeti.HeisenbergGroup.not_isMulCommutative")
*Abstract group name.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/group.name))

We describe abstract groups using standard building blocks:
<ul>
 <li> $`C_n` denotes the {bpref "group.cyclic"}[cyclic] group of {bpref "group.order"}[order] $`n`.
 <li> $`S_n` denotes the {bpref "group.symmetric"}[symmetric group] on $`n` letters.
 <li> $`A_n` denotes the {bpref "group.alternating"}[alternating group] on $`n` letters.
 <li> $`D_n` denotes the {bpref "group.dihedral"}[dihedral group] of order $`2n`.
 <li> $`Q_n` denotes the (generalized) {bpref "group.generalized_quaternion"}[quaternion group] of order $`n`.
 <li> $`F_q` denotes the {bpref "group.frobenius"}[Frobenius group] for a prime power $`q`. It is the group of affine linear transformations of the finite field $`\mathbb{F}_q`. In other words, $`F_q` is a semidirect product  $`\mathbb{F}_q : \mathbb{F}_q^{\times}`.
 <li> {bpref "group.sporadic"}[Sporadic Groups] (refer to this [wikipage](https://en.wikipedia.org/wiki/Sporadic_group)):
<ul>
 <li> $`M_n` for $`n=11,12, 22,23, 24` denotes the Mathieu groups
 <li> $`\Ru` denotes the Rudvalis group
 <li> $`\McL` denotes the McLaughlin group
 <li> $`\He` denotes the Held group
 <li> $`\HS` denotes the Higman–Sims group
 <li> $`J_1`, $`J_2`, $`J_3` denote the Janko groups
 <li> $`\Co_2` and $`\Co_3` denote the Conway groups
</ul>
 <li> Here is a list of {bpref "group.lie_type"}[finite groups of Lie type].
 <li> $`\SD_n` denotes the {bpref "group.semi_dihedral"}[semidihedral group] or quasidihedral group of order $`n=2^k`.
 <li> $`\OD_n` denotes the {bpref "group.other_dihedral"}[other-dihedral group] (or modular maximal-cyclic group) of order $`n=2^k`. It is the non-trivial {bpref "group.semidirect_product"}[semidirect product] $`C_{2^{k-1}} : C_2` which is not isomorphic to either $`\SD_n` or $`D_{2^{k-1}}`.
 <li> $`\He_p` denotes the {bpref "group.heisenberg"}[Heisenberg group], the unique non-abelian group of order $`p^3` and exponent $`p` for an odd prime $`p`.
</ul>

Groups $`A` and $`B` may be used to construct a larger group:

- $`A\times B` for the {bpref "group.direct_product"}[direct product] of $`A` and $`B`.

- $`A:B` for the semidirect product of $`A` and $`B` (with {bpref "group.subgroup.normal"}[normal] subgroup $`A`).

- $`A.B` an {bpref "group.nonsplit_product"}[extension] with normal subgroup $`A` and quotient isomorphic to $`B`.

- $`A\wr B` for the {bpref "group.wreath_product"}[wreath product] of $`A` and $`B`.

Tau Ceti Review: [`TauCeti.AffineGroup`](https://taucetiproject.org/review/#/d/TauCeti.AffineGroup).

Depends on: {uses "group.alternating"}[] {uses "group.cyclic"}[] {uses "group.dihedral"}[] {uses "group.direct_product"}[] {uses "group.frobenius"}[] {uses "group.generalized_quaternion"}[] {uses "group.heisenberg"}[] {uses "group.lie_type"}[] {uses "group.nonsplit_product"}[] {uses "group.order"}[] {uses "group.other_dihedral"}[] {uses "group.semi_dihedral"}[] {uses "group.semidirect_product"}[] {uses "group.sporadic"}[] {uses "group.subgroup.normal"}[] {uses "group.symmetric"}[] {uses "group.wreath_product"}[]
:::

:::definition "group.nilpotent" (lean := "Group.IsNilpotent, Group.nilpotencyClass, Group.isNilpotent_of_finite_tfae, Subgroup.least_ascending_central_series_length_eq_nilpotencyClass, Group.IsNilpotent.isSupersolvable, Group.not_forall_isNilpotent_of_isNilpotent_quotient")
*Nilpotent group.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/group.nilpotent))

A finite {bpref "group"}[group] $`G` is *nilpotent* if it is a direct product of $`p`-groups. Equivalently, all Sylow subgroups of $`G` are normal. Equivalently, $`G` has a central series

$$`\{1\}=G_0 \lhd G_1 \lhd G_2 \lhd \ldots \lhd G_k = G,`

a nested sequence of normal subgroups with $`[G,G_{i+1}] \leq G_i`.

The smallest such $`k` is the *nilpotency class* of $`G`. It is $`0` for $`C_1`, $`1` for non-trivial {bpref "group.abelian"}[abelian] groups, and $`\geq 2` for all other nilpotent groups. By convention, one can define the nilpotency class of a non-nilpotent group to be $`-1`.

Nilpotent groups are closed under subgroups and quotients (but not extensions), and are {bpref "group.solvable"}[solvable], {bpref "group.supersolvable"}[supersolvable] and {bpref "group.monomial"}[monomial].

Tau Ceti Review: [`Group.IsNilpotent`](https://taucetiproject.org/review/#/d/Group.IsNilpotent), [`Group.nilpotencyClass`](https://taucetiproject.org/review/#/d/Group.nilpotencyClass).

Depends on: {uses "group"}[] {uses "group.abelian"}[] {uses "group.solvable"}[]
:::

:::definition "group.nonsplit_product" (lean := "GroupExtension, GroupExtension.Splitting, GroupExtension.Splitting.semidirectProductMulEquiv, Subgroup.IsComplement', nonempty_groupExtension_iff, GroupExtension.exists_isComplement'_iff_nonempty_splitting, Subgroup.isComplement'_iff_disjoint_and_mul_eq_univ, GroupExtension.complementMulEquiv, SemidirectProduct.mulEquivSubgroup")
*Split and non-split extension of groups.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/group.nonsplit_product))

If $`G` is a {bpref "group"}[group] with {bpref "group.subgroup.normal"}[normal subgroup] $`N` and {bpref "group.quotient"}[quotient] $`Q\cong G/N`, then $`G` is a *extension* of $`Q` by $`N`, denoted $`N.Q`. Equivalently there is a short exact sequence

$$`1 \to N \to G \to Q \to 1.`

If $`G` has a subgroup $`\tilde Q\leq G` such that $`\tilde Q\cap N=\langle e\rangle`, and $`\tilde QN=G`, then $`\tilde Q\cong Q` and $`G` is a {bpref "group.semidirect_product"}[semidirect product] of $`N` and $`\tilde Q`.  This is equivalent to the existence of a section of the quotient map $`G \to Q`. In this case we say $`G` is a *split extension* of $`Q` by $`N`.

If no such subgroup $`\tilde Q` exists, then $`G` is a *non-split extension* of $`Q` by $`N`.

Tau Ceti Review: [`GroupExtension`](https://taucetiproject.org/review/#/d/GroupExtension), [`GroupExtension.Splitting`](https://taucetiproject.org/review/#/d/GroupExtension.Splitting), [`GroupExtension.Splitting.semidirectProductMulEquiv`](https://taucetiproject.org/review/#/d/GroupExtension.Splitting.semidirectProductMulEquiv), [`Subgroup.IsComplement'`](https://taucetiproject.org/review/#/d/Subgroup.IsComplement%27), [`SemidirectProduct.mulEquivSubgroup`](https://taucetiproject.org/review/#/d/SemidirectProduct.mulEquivSubgroup).

Depends on: {uses "group"}[] {uses "group.quotient"}[] {uses "group.semidirect_product"}[] {uses "group.subgroup.normal"}[]
:::

:::definition "group.normal_series" (lean := "Subgroup.SubnormalSeries, Subgroup.NormalSeries, Subgroup.isSubnormal_iff_exists_subnormalSeries, Subgroup.SubnormalSeries.isSubnormal, Subgroup.IsSubnormal")
*Normal series of a group.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/group.normal_series))

If $`G` is a {bpref "group"}[group], a *subnormal series* for $`G` is a chain of subgroups

$$`\langle e\rangle =H_0 \lhd H_1  \lhd \cdots \lhd H_k=G`

where each {bpref "group.subgroup"}[subgroup] $`H_i` is {bpref "group.subgroup.normal"}[normal] in $`H_{i+1}` for all $`i`.

A subnormal series where $`H_i` is normal in $`G` for all $`i` is a *normal series*.

Depends on: {uses "group"}[] {uses "group.subgroup"}[] {uses "group.subgroup.normal"}[]
:::

:::definition "group.omega" (lean := "QuadraticForm.omegaGroup, QuadraticForm.dicksonOmegaGroup, QuadraticForm.quasideterminant, TauCeti.QuadraticMap.specialOrthogonalGroup, QuadraticForm.projectiveOmegaGroup, QuadraticForm.projectiveDicksonOmegaGroup, QuadraticForm.index_omegaGroup_eq_two_iff, QuadraticForm.index_chevalleyB")
*Omega (Lie group).* ([LMFDB](https://beta.lmfdb.org/knowledge/show/group.omega))

The groups $`\Omega(n,q)` and $`\Omega^{\pm}(n,q)` are subgroups of the {bpref "group.orthogonal"}[special orthogonal groups] $`\SO(n,q)` and $`\SO^{\pm}(n,q)`. Their specific definitions depend on the properties of $`n` and $`q`.

When $`n` is odd, $`\Omega(n,q)` is a subgroup of $`\SO(n,q)`. If $`q` is odd, $`\Omega(n,q)` is the kernel of the {bpref "group.spinor_norm"}[spinor norm map] $`\SO(n,q) \to (\F_q^\times)/(\F_q^\times)^2`, and is an index $`2` subgroup of $`\SO(n,q)`. When $`q` is even, we define $`\Omega(n,q) = \SO(n,q)`.

When $`n` is even, $`\Omega^{\pm}(n,q)` is a subgroup of $`\SO^{\pm}(n,q)`. To define it, we use the _quasideterminant_ map, sending $`g \in \SO(n,q)` to $`(-1)^d`, where $`d` is the dimension of the subspace of $`V = \F_q^n` fixed by $`g`. Then $`\Omega^{\pm}(n,q)` is the kernel of this map, i.e. all those $`g` fixing an even-dimensional subspace of $`V`.

The groups $`\POmega(n,q)` are $`\POmega^{\pm}(n,q)` are the quotients of $`\Omega(n,q)` and $`\Omega^{\pm}(n,q)`, respectively, by their subgroups of scalar matrices.

(see \[[MR:0827219](https://www.ams.org/mathscinet-getitem?mr=0827219)\], pages xi-xii)

Tau Ceti Review: [`TauCeti.QuadraticMap.specialOrthogonalGroup`](https://taucetiproject.org/review/#/d/TauCeti.QuadraticMap.specialOrthogonalGroup).

Depends on: {uses "group.orthogonal"}[] {uses "group.spinor_norm"}[]
:::

:::definition "group.order" (lean := "Nat.card, Cardinal.mk")
*Order of a group.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/group.order))

The *order* of a {bpref "group"}[group] is its cardinality as a set.

Tau Ceti Review: [`Nat.card`](https://taucetiproject.org/review/#/d/Nat.card), [`Cardinal.mk`](https://taucetiproject.org/review/#/d/Cardinal.mk).

Depends on: {uses "group"}[]
:::

:::definition "group.order_conjugacy_class" (lean := "IsConj.orderOf_eq, SemiconjBy.orderOf_eq, ConjClasses")
*Order of elements in a conjugacy class.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/group.order_conjugacy_class))

All elements in a particular {bpref "group.conjugacy_class"}[conjugacy class] are of the same {bpref "group.element_order"}[order] in the group.

Tau Ceti Review: [`SemiconjBy.orderOf_eq`](https://taucetiproject.org/review/#/d/SemiconjBy.orderOf_eq), [`ConjClasses`](https://taucetiproject.org/review/#/d/ConjClasses).

Depends on: {uses "group.conjugacy_class"}[] {uses "group.element_order"}[]
:::

:::definition "group.order_stats" (lean := "Monoid.orderStatistics, Monoid.count_orderStatistics")
*Order statistics of a group.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/group.order_stats))

The *order statistics* of a group $`G` is the multiset of {bpref "group.element_order"}[orders of elements] of $`G`, with multiplicities given by the number of elements in $`G` of that order.

For example, the Quaternion group of order 8 has order statistics $`\{1,2,4,4,4,4,4,4\}` which we denote in searches as 1^1, 2^1, 4^6.

Depends on: {uses "group.element_order"}[]
:::

:::definition "group.orthogonal" (lean := "TauCeti.QuadraticMap.orthogonalGroup, TauCeti.QuadraticMap.specialOrthogonalGroup, QuadraticForm.projectiveOrthogonalGroup, QuadraticForm.projectiveSpecialOrthogonalGroup, QuadraticForm.ellipticForm, QuadraticForm.exists_equivalent_smul_parabolicForm, QuadraticForm.equivalent_hyperbolicForm_or_equivalent_ellipticForm, QuadraticForm.not_equivalent_smul_hyperbolicForm_ellipticForm")
*Orthogonal group.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/group.orthogonal))

An *orthogonal group* over a vector space $`V` of dimension $`n` over a field $`F` is a subgroup of $`\GL_n(F)` that fixes a quadratic form $`Q`, i.e. all those $`m` such that $`Q(mx) = Q(x)` for all $`x \in V`.

Over a finite field, the orthogonal groups behave differently depending on the dimension $`n` of $`V`. When $`n` is odd, there is one equivalence class of quadratic forms, and so there is a unique orthogonal group (up to isomorphism), denoted $`\GO(n,q)`. When $`n` is even there are two equivalence classes of quadratic forms, called the $`+` and $`-` forms. These give rise to the orthogonal groups $`\GO^{+}(n,q)` and $`\GO^{-}(n,q)`.

The *special orthogonal groups* $`\SO(n,q)` and $`\SO^{\pm}(n,q)` are the subgroups of $`\GO(n,q)` and $`\GO^{\pm}(n,q)`, respectively, consisting of all matrices of determinant $`1`.

The *projective orthogonal groups* are given by the quotient of an orthogonal group by its subgroup of scalar matrices. In particular,  we have

$$`\begin{matrix} \PGO(n,q) = \GO(n,q)/\{ \pm I_n \}, & \PGO^{\pm}(n,q) = \begin{cases}\GO^{\pm}(n,q) & q \text{ even}, \\ \GO^{\pm}(n,q)/\{ \pm I_n \} & q \text{ odd}.\end{cases} \\ \\ \PSO(n,q) = \SO(n,q), & \PSO^{\pm}(n,q) = \begin{cases}\SO^{\pm}(n,q) & q \text{ even}, \\ \SO^{\pm}(n,q)/\{ \pm I_n \} & q \text{ odd}.\end{cases} \end{matrix}`

(see \[[MR:0827219](https://www.ams.org/mathscinet-getitem?mr=0827219)\], pages xi-xii)

Tau Ceti Review: [`TauCeti.QuadraticMap.orthogonalGroup`](https://taucetiproject.org/review/#/d/TauCeti.QuadraticMap.orthogonalGroup), [`TauCeti.QuadraticMap.specialOrthogonalGroup`](https://taucetiproject.org/review/#/d/TauCeti.QuadraticMap.specialOrthogonalGroup).
:::

:::definition "group.other_dihedral" (lean := "OtherDihedralGroup, OtherDihedralGroup.presentedGroupMulEquiv, OtherDihedralGroup.index_range_inl, OtherDihedralGroup.not_isMulCommutative, nonempty_mulEquiv_of_isCyclic_of_index_eq_two, DihedralGroup.isEmpty_mulEquiv_otherDihedralGroup, QuaternionGroup.isEmpty_mulEquiv_otherDihedralGroup, SemiDihedralGroup.isEmpty_mulEquiv_otherDihedralGroup")
*Other-dihedral group.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/group.other_dihedral))

The *other-dihedral group* $`\OD_{2^k}` is one of the four non-abelian groups of {bpref "group.order"}[order] $`2^k` containing a cyclic subgroup of index 2 (the other three being the {bpref "group.dihedral"}[dihedral group], the {bpref "group.generalized_quaternion"}[(generalized) quaternion group], and the {bpref "group.semi_dihedral"}[semi-dihedral group]).  It has the group presentation:

$$`\OD_{2^k} = \langle r,s \mid r^{2^{k-1}} = s^2 = 1,\ srs=r^{2^{k-2}+1}\rangle.`

It can also be given as the {bpref "group.semidirect_product"}[semidirect product] $`C_{2^{k-1}} \rtimes C_2` where the action of $`C_2` on $`C_{2^{k-1}}` is given by $`x \mapsto x^{2^{k-2}+1}`.

Depends on: {uses "group.dihedral"}[] {uses "group.generalized_quaternion"}[] {uses "group.order"}[] {uses "group.semi_dihedral"}[] {uses "group.semidirect_product"}[]
:::

:::definition "group.outer_aut" (lean := "MulAut.Out, MulAut.IsOuter, MulAut.isOuter_iff_ne_one, MulAut.conj")
*Outer automorphism group.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/group.outer_aut))

If $`G` is a {bpref "group"}[group], its {bpref "group.inner_automorphism"}[inner automorphism] group is a {bpref "group.subgroup.normal"}[normal subgroup] of the full {bpref "group.automorphism"}[automorphism group].  Then, the *outer automorphism group* of $`G` is

$$`\mathrm{Out}(G) = \Aut(G)/\mathrm{Inn}(G).`

Note that the term *outer automorphism* is often used to mean any automorphism of a group $`G` which is not an inner automorphism. In this case, the nontrivial elements of the outer automorphism group are cosets of outer automorphisms.

Tau Ceti Review: [`MulAut.conj`](https://taucetiproject.org/review/#/d/MulAut.conj).

Depends on: {uses "group"}[] {uses "group.automorphism"}[] {uses "group.inner_automorphism"}[] {uses "group.subgroup.normal"}[]
:::

:::definition "group.over_subgroup" (lean := "Subgroup, CovBy")
*Over-subgroup.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/group.over_subgroup))

If $`H \subseteq G` is a {bpref "group.subgroup"}[subgroup], an *over-subgroup* is a subgroup $`K \subseteq G` with $`H \subseteq K`.  A *minimal over-subgroup* is an over-subgroup $`K \ne H` that is minimal with respect to inclusion.

Tau Ceti Review: [`Subgroup`](https://taucetiproject.org/review/#/d/Subgroup), [`CovBy`](https://taucetiproject.org/review/#/d/CovBy).

Depends on: {uses "group.subgroup"}[]
:::

:::definition "group.paramodular" (lean := "SiegelUpperHalfSpace.paramodularLevel, SiegelUpperHalfSpace.mem_heckeGammaOf_paramodularLevel_iff, SymplecticGroup.paramodularLattice, SiegelUpperHalfSpace.paramodularLevel_eq_stabilizer, SiegelUpperHalfSpace.mem_paramodularLevel_iff_isParamodularWeakShape, SiegelUpperHalfSpace.isParamodularShape_of_isParamodularWeakShape")
*Paramodular group.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/group.paramodular))

The paramodular group $`K(N)` of level $`N` is defined as

$$`K(N)=\left\{
\left(\begin{matrix}
 * & N* & * &*\\
* & * & * & */N\\
* & N* &*&*\\
N*&N*&N*&*
\end{matrix}\right)
:
*\in{\Bbb Z}\right\}\cap \mathrm{Sp}(4, {\Bbb Q})`

where  $`\mathrm{Sp}(4, {\Bbb Q})`
is the {bpref "group.sp2gr"}[symplectic group]
with rational entries.

The paramodular group is defined more intrinsically as the stabilizer in $`\Sp(4,\Q)`
of $`\Z\oplus\Z\oplus\Z\oplus N\Z` (column vectors).
Thus it comprises the $`\Sp(4,\Q)` matrices

$$`\left(\begin{matrix}
 * & * & * &*/N\\
* & * & * & */N\\
* & * &*&*/N\\
N*&N*&N*&*\end{matrix}\right)`

but the symplectic conditions imply that such matrices satisfy the stronger entrywise conditions shown above.

Depends on: {uses "group.sp2gr"}[]
:::

:::definition "group.perfect" (lean := "Group.IsPerfect, Group.isPerfect_iff_forall_isCyclic, Group.isPerfect_iff_forall_commutative, Group.isPerfect_iff_forall_isSolvable, Group.isPerfect_SL_two_five, Matrix.ProjectiveSpecialLinearGroup.twoZModFiveEquivAlternatingGroup, Group.subsingleton_of_surjective_rat, Group.exists_card_factor_eq_two_SL_two_five, Matrix.SpecialLinearGroup.card_center_two_zmod_five")
*Perfect groups.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/group.perfect))

A {bpref "group"}[group] $`G` is *perfect* if it is equal to its own {bpref "group.commutator_subgroup"}[commutator subgroup] $`G'`. Equivalently, $`G` has no non-trivial cyclic (equivalently abelian, equivalently soluble) quotients. All non-abelian simple and quasisimple groups are perfect.

A perfect group may have cyclic composition factors, for example, $`\mathrm{SL}(2,5)=C_2.A_5` is perfect.

Tau Ceti Review: [`Group.IsPerfect`](https://taucetiproject.org/review/#/d/Group.IsPerfect).

Depends on: {uses "group"}[] {uses "group.commutator_subgroup"}[]
:::

:::definition "group.permutation_degree" (lean := "Group.minPermDegree, Group.exists_injective_minPermDegree, Group.minPermDegree_le")
*Permutation degree.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/group.permutation_degree))

Given a finite {bpref "group"}[group] $`G`, the *minimal permutation degree* of $`G` is the minimal degree of a faithful {bpref "group.permutation_representation"}[permutation representation] of $`G`. Equivalently, it is the smallest positive integer $`n` such that $`S_n` has a subgroup isomorphic to $`G` which may or may not be transitive.

Depends on: {uses "group"}[] {uses "group.permutation_representation"}[]
:::

:::definition "group.permutation_module" (lean := "Representation.ofMulAction, MulAction.toPermHom")
*permutation module.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/group.permutation_module))

If $`H` is a finite index subgroup of $`G`, then $`G` acts on the right cosets of $`H` via $`Hg\overset{g'}{\mapsto}Hgg'`, yielding a *permutation representation* that sends each $`g\in G` to the permutation of $`H\backslash G` given by its action.  This defines a homomorphism from $`G` to the symmetric group on $`n=[G:H]` letters.

For a commutative ring $`R`, the action of $`G` of $`H\backslash G` can be extended $`R`-linearly to an action of $`G` on  $`R[H\backslash G]`, the free $`R`-module with basis $`G\backslash H`, which is then a module over the {bpref "group.group_ring"}[group ring] $`R[G`\].  The $`R[G]`-module $`R[H\backslash G]` is a *permutation module* over $`R`.

Tau Ceti Review: [`Representation.ofMulAction`](https://taucetiproject.org/review/#/d/Representation.ofMulAction), [`MulAction.toPermHom`](https://taucetiproject.org/review/#/d/MulAction.toPermHom).

Depends on: {uses "group.group_ring"}[]
:::

:::definition "group.permutation_representation" (lean := "Equiv.Perm, MulAction.IsPretransitive, Equiv.permutationRepresentation, Equiv.isPretransitive_range_permutationRepresentation_iff")
*Permutation representation.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/group.permutation_representation))

A *permutation representation* of a finite group $`G` is a homomorphism $`\rho : G \to S_n` for some $`n`.  The integer $`n` is the *degree* of $`\rho`, and a representation is *faithful* if $`\rho` is injective.  The representation is *transitive* if the set $`\{1, \dots, n\}` cannot be broken up into smaller orbits under the action of $`G`, i.e. for all $`1 \le i \le j \le n` there is some $`g \in G` with $`\rho(g)(i) = j`.

Tau Ceti Review: [`Equiv.Perm`](https://taucetiproject.org/review/#/d/Equiv.Perm), [`MulAction.IsPretransitive`](https://taucetiproject.org/review/#/d/MulAction.IsPretransitive), [`Equiv.permutationRepresentation`](https://taucetiproject.org/review/#/d/Equiv.permutationRepresentation), [`Equiv.isPretransitive_range_permutationRepresentation_iff`](https://taucetiproject.org/review/#/d/Equiv.isPretransitive_range_permutationRepresentation_iff).
:::

:::definition "group.pgroup"
*$`p`-group.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/group.pgroup))

A *$`p`-group* is a {bpref "group"}[group] whose {bpref "group.order"}[order] is a power of a prime $`p`.  A result of Higman and Sims shows that the number of groups of order $`p^k` is $`p^{(2/27 + o(1))k^3}`, and this can be combined with a result of Pyber to show that, asymptotically, 100% of groups are $`p`-groups.

*Partially formalised*: the Work tracker says what is missing. Declarations (Mathlib): `IsPGroup`, `IsPGroup.iff_card`.

Tau Ceti Review: [`IsPGroup`](https://taucetiproject.org/review/#/d/IsPGroup), [`IsPGroup.iff_card`](https://taucetiproject.org/review/#/d/IsPGroup.iff_card).

Depends on: {uses "group"}[] {uses "group.order"}[]
:::

:::definition "group.picture_description" (lean := "ConjClasses, ConjClasses.elementOrder, IsConj.orderOf_eq, ConjClasses.orderOf_eq_elementOrder, ConjClasses.odd_elementOrder_div_two_pow, Nat.ordProj_mul_ordCompl_eq_self, ConjClasses.elementOrder_eq_one_iff")
*Explanation of pictures for abstract groups.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/group.picture_description))

Pictures for abstract groups consist of several disks arranged in concentric circles. The size, position, and brightness each encode information about the group.

*Quick summary ##*

- Each disk corresponds to a conjugacy class.

- Conjugacy classes with more elements are larger than those with fewer elements.

- Disks are arranged according to the number of prime divisors of the order of elements in the conjugacy class. The identity is in the center.

- Darker disks of the same hue typically have orders that are more divisible by $`2` than brighter disks with the same hue.

*In more detail ##*

Each disk corresponds to a {bpref "group.conjugacy_class"}[conjugacy class] in the group. The area of the disk is directly proportional to the number of elements in the corresponding conjugacy class. All elements in the conjugacy class have the same {bpref "group.element_order"}[order] $`o`, which we use to determine both the color of the disk and the location of the disk.

For the color, write the common order of a given conjugacy class as $`o = 2^A \times (\mathrm{odd})`, where $`A = v_2(o)`. Typically, larger $`A` corresponds to darker colors in the hue-saturation-brightness color model. The odd part $`\mathrm{odd}` determines the hue, chosen in a way that is aesthetically pleasing.

The position of each disk is determined by the number of prime divisors (counted with multiplicity) of the order. The identity element is in the center. An annulus around the identity contains all disks with order consisting of exactly $`1` prime. Within each annulus, disks are placed to fit nicely. There is usually a small gap between adjacent annuli.

*Implementation ##*

The algorithm to visualize abstract groups was designed and implemented by David Roe.

Tau Ceti Review: [`ConjClasses`](https://taucetiproject.org/review/#/d/ConjClasses), [`Nat.ordProj_mul_ordCompl_eq_self`](https://taucetiproject.org/review/#/d/Nat.ordProj_mul_ordCompl_eq_self).

Depends on: {uses "group.conjugacy_class"}[] {uses "group.element_order"}[]
:::

:::definition "group.presentation" (lean := "PresentedGroup, Subgroup.SubnormalSeries.IsPolycyclic, PolycyclicSequence, PolycyclicSequence.relOrder, PolycyclicPresentation.relators")
*Presentation of a finite group.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/group.presentation))

A *presentation* of a group $`G` is a description of $`G` as the quotient $`F/R` of a free group $`F` generated by a specified set of generators, modulo the normal subgroup $`R` generated by a set of words in those generators.  When $`G` is abelian we instead express $`G` as a quotient of a free abelian group $`F` so that we can omit commutator relations.

In what follows, we denote by $`g^h` the conjugate $`h^{-1}gh` and by $`[g, h]` the commutator $`ghg^{-1}h^{-1}`.

We only give presentations for finite solvable groups, where they can take a special form.  A *polycyclic series* is a {bpref "group.normal_series"}[subnormal series] $`G = G_1 \trianglerighteq G_2 \trianglerighteq \dots \trianglerighteq G_n \trianglerighteq G_{n+1} = \{1\}` so that $`G_i/G_{i+1}` is cyclic for each $`i`.  A *polycyclic sequence* is a sequence of elements $`(g_1, \dots, g_n)` of $`G` so that $`G_i/G_{i+1} = \langle g_i G_{i+1}\rangle`.  The *relative orders* of a polycyclic series are the orders $`r_i` of the cyclic quotients $`G_i / G_{i+1}`.  The *polycyclic presentation* associated to a polycyclic sequence has generators $`g_1, \dots, g_n` and relations of the following shape.

- $`g_i^{r_i} = \prod_{k=i+1}^n g_k^{a_{i,k}}` for all $`i`;

- $`g_i^{g_j} = \prod_{k=j+1}^n g_k^{b_{i,j,k}}` for $`j < i`.

Any finite solvable group has a polycyclic presentation.  When the size of $`G` is not too large, we choose a presentation with the following properties:

- it has a minimal number of generators;

- among such, it has a maximal number of $`i` so that all $`a_{i,k} = 0`;

- among such, it has a maximal number of commuting $`g_i`;

- among such, aim for an increasing sequence of relative orders;

- among such, minimize the sum of the $`b_{i,j,k}` for noncommuting generators $`g_i` and $`g_j`.

Tau Ceti Review: [`PresentedGroup`](https://taucetiproject.org/review/#/d/PresentedGroup).

Depends on: {uses "group.normal_series"}[]
:::

:::definition "group.primary_decomposition" (lean := "AddCommGroup.exists_addEquiv_pi_zmod_isPrimePow, AddCommGroup.exists_equiv_of_addEquiv_pi_zmod, AddCommGroup.primaryAbelianInvariants, AddCommGroup.primaryAbelianInvariants_eq_iff, AddCommGroup.equiv_directSum_zmod_of_finite")
*Primary decomposition of abelian group.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/group.primary_decomposition))

Every finite abelian group $`G` is isomorphic to a direct product of cyclic groups of prime power order, and this decomposition is unique up to reordering.  It is referred to as the *primary decomposition* of $`G`.
:::

:::definition "group.proper_subgroup" (lean := "Subgroup.IsProper, Subgroup, Subgroup.isProper_iff_coe_ne_univ")
*Proper subgroup.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/group.proper_subgroup))

A {bpref "group.subgroup"}[subgroup] of a {bpref "group"}[group] $`G` is *proper* if it is not equal to $`G`.

Tau Ceti Review: [`Subgroup`](https://taucetiproject.org/review/#/d/Subgroup).

Depends on: {uses "group"}[] {uses "group.subgroup"}[]
:::

:::definition "group.properties_interdependencies" (lean := "IsZGroup.isAGroup, IsMetacyclic.isMetabelian, Group.IsNilpotent.isSupersolvable, IsMGroup.of_isSupersolvable, IsMGroup.isSolvable, IsZGroup.isMetacyclic, IsSimpleGroup.isAlmostSimple, IsSimpleGroup.isQuasisimple, IsCyclic.isMulCommutative, CommGroup.isNilpotent")
*Interdependencies of group properties.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/group.properties_interdependencies))

Certain properties of groups automatically imply other properties. We briefly explain the connections here.

A {bpref "group.cyclic"}[cyclic group] is always {bpref "group.abelian"}[abelian]  by the way the group operation for cyclic groups is defined. Cyclic groups are also automatically {bpref "group.z_group"}[Z-groups] since all their subgroups (including their Sylow subgroups) are cyclic.

Since cyclic groups are always abelian, Z-groups are by definition {bpref "group.a_group"}[A-groups], and similarly {bpref "group.metacyclic"}[metacyclic] groups are {bpref "group.metabelian"}[metabelian] as well.

An abelian group is always {bpref "group.nilpotent"}[nilpotent] since the group is its own {bpref "group.center"}[center] and thus an {bpref "group.upper_central_series"}[upper central series] for the group exists.  In addition, abelian groups are {bpref "group.a_group"}[A-groups]  since all their subgroups (including their Sylow subgroups) are abelian.

Nilpotent groups that are also finite (as is the case for groups in this database) are {bpref "group.supersolvable"}[supersolvable] because the upper central series defining a nilpotent group has abelian subquotients which, in the case of finite groups, may be expanded to a chain with cyclic factors.

Supersolvable groups are {bpref "group.monomial"}[monomial] (see Corollary 3.5 in Chapter 2 of \[[MR:0655785](https://www.ams.org/mathscinet-getitem?mr=0655785)\]).

Monomial groups are also {bpref "group.solvable"}[solvable] by a result of Taketa \[[MR:1568284](https://www.ams.org/mathscinet-getitem?mr=1568284)\].

Since the definition of a metabelian group ensures the existence of a {bpref "group.subgroup.normal"}[normal] subgroup $`N \lhd G` so that $`G/N` is abelian, metabelian groups also satisfy the definition of solvable via the chain of subgroups $`\langle e\rangle \leq N \leq G`.

If all the Sylow subgroups are cyclic, then the group is  metacyclic. Hence Z-groups are metacyclic (see Theorem 9.4.3 in \[[MR:0103215](https://www.ams.org/mathscinet-getitem?mr=0103215)\]).

Nonabelian {bpref "group.simple"}[simple groups] are always {bpref "group.perfect"}[perfect groups] since the {bpref "group.commutator_subgroup"}[commutator subgroup] of a group is a normal subgroup and hence must be the whole group in this case. In addition, nonabelian simple groups are also {bpref "group.almost_simple"}[almost simple] and {bpref "group.quasisimple"}[quasi-simple].

Tau Ceti Review: [`IsCyclic.isMulCommutative`](https://taucetiproject.org/review/#/d/IsCyclic.isMulCommutative), [`CommGroup.isNilpotent`](https://taucetiproject.org/review/#/d/CommGroup.isNilpotent).

Depends on: {uses "group.a_group"}[] {uses "group.abelian"}[] {uses "group.almost_simple"}[] {uses "group.center"}[] {uses "group.commutator_subgroup"}[] {uses "group.cyclic"}[] {uses "group.metabelian"}[] {uses "group.metacyclic"}[] {uses "group.monomial"}[] {uses "group.nilpotent"}[] {uses "group.perfect"}[] {uses "group.quasisimple"}[] {uses "group.simple"}[] {uses "group.solvable"}[] {uses "group.subgroup.normal"}[] {uses "group.supersolvable"}[] {uses "group.upper_central_series"}[] {uses "group.z_group"}[]
:::

:::definition "group.pseudo_random_elements" (lean := "PseudoRandom.element, PseudoRandom.tuple, PseudoRandom.fstIndex, PseudoRandom.sndIndex, PseudoRandom.integer_eq, Nat.isGreatest_prime_lt_two_pow_128, PseudoRandom.sndIndex_ne_fstIndex, PseudoRandom.element_eq_mul")
*Generating deterministic sequences of pseudo-random group elements.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/group.pseudo_random_elements))

In order to generate labels for {bpref "group.division"}[divisions] and {bpref "group.conjugacy_class"}[conjugacy classes], we use a method for picking pseudo-random group elements.

We use an exponential pseudo-random number generator given by
$`a_j = a_0\, b^j \bmod p`
where

$$`\begin{aligned}
a_0 &= 123 \\
b&=25096281518912105342191851917838718629 \\
p &= 340282366920938463463374607431768211297.
\end{aligned}`

(Here $`p` is the largest prime less than $`2^{128}`.)

To produce a pseudo-random sequence of group elements we follow a standard method.  Starting with $`k` generators, $`g_1, \ldots, g_k` we initialize the process by forming the $`(k+5)`-tuple $`v` with $`v_i=g_i` (taking subscripts  modulo $`k`).  We then have $`20` rounds of picking distinct indices $`i` and $`j` and replace $`v_i` with $`v_i\cdot v_j`.  After this initialization step, we generate the sequence by again picking random subscripts $`i` and $`j` according to our pseudo-random sequence of integers, replacing $`v_i` with $`v_i\cdot v_j` and returning the new $`v_i`.

Depends on: {uses "group.conjugacy_class"}[] {uses "group.division"}[]
:::

:::definition "group.psl2r" (lean := "Matrix.ProjectiveSpecialLinearGroup, Matrix.SpecialLinearGroup.mem_center_iff")
The *projective special linear group* $`\text{PSL}_2(\mathbb{R})` is defined as the quotient $`\text{PSL}_2(\mathbb{R})=\text{SL}_2(\mathbb{R})/\{\pm I\}`.

Tau Ceti Review: [`Matrix.ProjectiveSpecialLinearGroup`](https://taucetiproject.org/review/#/d/Matrix.ProjectiveSpecialLinearGroup), [`Matrix.SpecialLinearGroup.mem_center_iff`](https://taucetiproject.org/review/#/d/Matrix.SpecialLinearGroup.mem_center_iff).
:::

:::definition "group.quasisimple" (lean := "IsQuasisimple, isQuasisimple_iff_isSimpleGroup_quotient_center, IsSimpleGroup.isQuasisimple, Group.IsPerfect, IsSimpleGroup, Equiv.Perm.isAlmostSimple_fin_five, Equiv.Perm.not_isQuasisimple_fin_five, Matrix.SpecialLinearGroup.isQuasisimple_two_zmod_five, Matrix.SpecialLinearGroup.not_isAlmostSimple_two_zmod_five")
*Quasisimple group.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/group.quasisimple))

A quasisimple group is a {bpref "group.perfect"}[perfect] group that is a central extension of a {bpref "group.simple"}[simple] group.

Every {bpref "group.abelian"}[nonabelian] simple group is quasisimple, but it is not implied by $`G` being {bpref "group.almost_simple"}[almost simple], as shown by [these examples](https://beta.lmfdb.org/Groups/Abstract/?almost_simple=no&quasisimple=yes).

Tau Ceti Review: [`Group.IsPerfect`](https://taucetiproject.org/review/#/d/Group.IsPerfect), [`IsSimpleGroup`](https://taucetiproject.org/review/#/d/IsSimpleGroup).

Depends on: {uses "group.abelian"}[] {uses "group.almost_simple"}[] {uses "group.perfect"}[] {uses "group.simple"}[]
:::

:::definition "group.quotient" (lean := "QuotientGroup.Quotient.group, QuotientGroup.mk'")
*Quotient group.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/group.quotient))

If $`G` is a {bpref "group"}[group] and $`N` is a {bpref "group.subgroup.normal"}[normal subgroup] of $`G`, then the operation on the set of left {bpref "group.coset"}[cosets] of $`N`

$$`(aN)*(bN) = (ab)N`

is well-defined.  The result is a group, called a *quotient group* of $`G` by $`N`.

Tau Ceti Review: [`QuotientGroup.Quotient.group`](https://taucetiproject.org/review/#/d/QuotientGroup.Quotient.group), [`QuotientGroup.mk'`](https://taucetiproject.org/review/#/d/QuotientGroup.mk%27).

Depends on: {uses "group"}[] {uses "group.coset"}[] {uses "group.subgroup.normal"}[]
:::

:::definition "group.quotient_size" (lean := "Subgroup.index, Subgroup.index_eq_card, QuotientGroup.Quotient.group")
*Size of a quotient.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/group.quotient_size))

The size of the quotient of a finite group by a subgroup is the number of corresponding {bpref "group.coset"}[cosets].  When the subgroup is normal, this number is the order of the {bpref "group.quotient"}[quotient group].

Tau Ceti Review: [`Subgroup.index`](https://taucetiproject.org/review/#/d/Subgroup.index), [`Subgroup.index_eq_card`](https://taucetiproject.org/review/#/d/Subgroup.index_eq_card), [`QuotientGroup.Quotient.group`](https://taucetiproject.org/review/#/d/QuotientGroup.Quotient.group).

Depends on: {uses "group.coset"}[] {uses "group.quotient"}[]
:::

:::definition "group.radical" (lean := "Subgroup.solvableRadical, Subgroup.isSolvable_solvableRadical, Subgroup.le_solvableRadical, Subgroup.isSolvable_sup")
*Radical of a group.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/group.radical))

If $`G` is a {bpref "group"}[group], then the *radical* of $`G` is the largest {bpref "group.subgroup.normal"}[normal] {bpref "group.subgroup"}[subgroup] of $`G` which is {bpref "group.solvable"}[solvable].  It is the subgroup generated by all normal subgroups which are solvable.

Depends on: {uses "group"}[] {uses "group.solvable"}[] {uses "group.subgroup"}[] {uses "group.subgroup.normal"}[]
:::

:::definition "group.rank" (lean := "Group.rank, Group.rank_spec, Group.rank_le, PolycyclicSequence.rank_le_length, PolycyclicSequence.rank_lt_length_perm_fin_four, IsPGroup.frattiniQuotientModule, IsPGroup.rank_eq_finrank_quotient_frattini, frattini")
*Rank.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/group.rank))

The *rank* of a finite {bpref "group"}[group] $`G` is the minimal number of elements required to {bpref "group.generators"}[generate] it, which is often smaller than the number of generators in a {bpref "group.presentation"}[polycyclic presentation].  For $`p`-groups, the rank can be computed by taking the $`\mathbb{F}_p`-dimension of the quotient by the {bpref "group.frattini_subgroup"}[Frattini subgroup].

Tau Ceti Review: [`Group.rank`](https://taucetiproject.org/review/#/d/Group.rank), [`Group.rank_spec`](https://taucetiproject.org/review/#/d/Group.rank_spec), [`Group.rank_le`](https://taucetiproject.org/review/#/d/Group.rank_le), [`frattini`](https://taucetiproject.org/review/#/d/frattini).

Depends on: {uses "group"}[] {uses "group.frattini_subgroup"}[] {uses "group.generators"}[] {uses "group.presentation"}[]
:::

:::definition "group.rational_character_table" (lean := "FDRep.rationalCharacterTable, FDRep.irreducibleRationalCharacters, RatConjClasses, FDRep.rationalCharacterTable_mk, FDRep.card_irreducibleRationalCharacters")
*Rational character table of a group.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/group.rational_character_table))

The *rational character table* of a finite {bpref "group"}[group] $`G` is a square tabulation of the values of {bpref "group.representation.rational_character"}[irreducible rational characters] on the {bpref "group.division"}[rational conjugacy classes] of $`G`.

The row corresponding to each rational character is marked by its {bpref "group.label_rational_group_char"}[label] and the columns by the {bpref "group.label_conjugacy_class"}[labels] of the corresponding rational conjugacy class.

Depends on: {uses "group"}[] {uses "group.division"}[] {uses "group.label_conjugacy_class"}[] {uses "group.label_rational_group_char"}[] {uses "group.representation.rational_character"}[]
:::

:::definition "group.rational_group" (lean := "Group.IsRational, Group.isRational_iff_forall_isConj_pow, Group.IsQGroup, Group.IsQGroup.isRational, QuaternionGroup.isRational_two, QuaternionGroup.not_isQGroup_two")
*Rational group.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/group.rational_group))

A group $`G` is *rational* if all of its {bpref "group.representation.character"}[characters] are rational valued. (Equivalently every $`g` and $`g^k` are conjugate for $`k` coprime to $`|G|`.) It is an unsolved problem to determine what {bpref "group.cyclic"}[cyclic] groups of order $`p` can be composition factors of rational groups.

Rational groups are sometimes also known as Q-groups, though some authors reserve that term for a stronger property that every representation of G can be realized over $`\mathbb{Q}`. (According to this terminology, $`Q_8` is rational but not a Q-group.)

Depends on: {uses "group.cyclic"}[] {uses "group.representation.character"}[]
:::

:::definition "group.representation.center" (lean := "FDRep.characterCenter, FDRep.mem_characterCenter_iff, FDRep.norm_character_eq_finrank_iff")
*Center of a character.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/group.representation.center))

The *center* of the {bpref "group.representation.character"}[character] $`\chi` of a group $`G` is the subgroup of $`G` given by the set:
$$`\{g \in G : |\chi(g)|=\chi(1)\}.`

Depends on: {uses "group.representation.character"}[]
:::

:::definition "group.representation.character" (lean := "FDRep.character, Representation.character")
*Character of a group representation.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/group.representation.character))

If $`G` is a {bpref "group"}[group] and $`\rho:G\to \GL_n(\C)` is a {bpref "group.representation.irrep"}[representation] of $`G`, then the *character* of $`\rho` is the function $`\operatorname{Tr}\circ \rho` where $`\operatorname{Tr}` is the function which takes the trace of a square matrix.  Since $`\operatorname{Tr}(AB) = \operatorname{Tr}(BA)`, the character of $`\rho` is well defined on {bpref "group.conjugacy_class"}[conjugacy classes]; the values $`\rho(g)` for $`g` ranging over the conjugacy classees of $`G` and $`\rho` ranging over all {bpref "group.representation.irrep"}[irreducible] characters of $`G` constitute the {bpref "group.complex_character_table"}[character table] of $`G`.

Tau Ceti Review: [`FDRep.character`](https://taucetiproject.org/review/#/d/FDRep.character), [`Representation.character`](https://taucetiproject.org/review/#/d/Representation.character).

Depends on: {uses "group"}[] {uses "group.conjugacy_class"}[] {uses "group.representation.irrep"}[]
:::

:::definition "group.representation.complex_char_deg" (lean := "FDRep.character, FDRep.char_one, TauCeti.characterDegree")
*Degree of a character.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/group.representation.complex_char_deg))

The *degree* of a {bpref "group.representation.character"}[character] $`\chi` of a group $`G` is the value given by $`\chi(1)` where $`1` is the trivial element of $`G`.

Tau Ceti Review: [`FDRep.character`](https://taucetiproject.org/review/#/d/FDRep.character), [`FDRep.char_one`](https://taucetiproject.org/review/#/d/FDRep.char_one), [`TauCeti.characterDegree`](https://taucetiproject.org/review/#/d/TauCeti.characterDegree).

Depends on: {uses "group.representation.character"}[]
:::

:::definition "group.representation.cyclotomic_n" (lean := "FDRep.characterField, FDRep.characterConductor, NumberField.abelianConductor, FDRep.isAbelianGalois_characterField, FDRep.characterConductor_pos, FDRep.isLeast_characterConductor, FDRep.characterField_le_adjoin_nth_roots_iff, IntermediateField.nonempty_algHom_cyclotomicField_iff_le")
*Conductor of the field generated by the character values.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/group.representation.cyclotomic_n))

Given a complex {bpref "group.representation.character"}[character] $`\chi` of a group $`G`, define $`\Q(\chi)` to be the smallest field containing $`\Q` and the character values of $`\chi`.  This field is abelian and hence has a *conductor*, a positive integer giving the minimum $`n` so that $`\Q(\chi) \subseteq  \Q(\zeta_n)`.

Tau Ceti Review: [`FDRep.characterField`](https://taucetiproject.org/review/#/d/FDRep.characterField).

Depends on: {uses "group.representation.character"}[]
:::

:::definition "group.representation.faithful" (lean := "MonoidHom.ker, MonoidHom.ker_eq_bot_iff, Representation.character, Representation.injective_iff_character_eq_character_one, Module.End.eq_one_of_trace_eq_finrank_of_charZero, FDRep.ker_eq_bot_iff")
*Faithful representation.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/group.representation.faithful))

A {bpref "group.representation.irrep"}[representation] $`\rho` is *faithful* if it is injective as a homomorphism to $`\GL(V)`.  In terms of the {bpref "group.representation.character"}[character] $`\chi` of $`\rho`, for representations of finite groups in characteristic $`0`, this will hold precisely when $`\chi(g) = \chi(1)` implies $`g = 1`.

Tau Ceti Review: [`MonoidHom.ker`](https://taucetiproject.org/review/#/d/MonoidHom.ker), [`MonoidHom.ker_eq_bot_iff`](https://taucetiproject.org/review/#/d/MonoidHom.ker_eq_bot_iff), [`Representation.character`](https://taucetiproject.org/review/#/d/Representation.character), [`FDRep.ker_eq_bot_iff`](https://taucetiproject.org/review/#/d/FDRep.ker_eq_bot_iff).

Depends on: {uses "group.representation.character"}[] {uses "group.representation.irrep"}[]
:::

:::definition "group.representation.image" (lean := "MonoidHom.range, Representation.asGroupHom")
*Image of a representation.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/group.representation.image))

The *image* of a {bpref "group.representation.irrep"}[representation] of a finite group $`G` is the image of the defining homomorphism $`\rho : G \to \GL(V)` for some vector  space $`V`.

Tau Ceti Review: [`MonoidHom.range`](https://taucetiproject.org/review/#/d/MonoidHom.range), [`Representation.asGroupHom`](https://taucetiproject.org/review/#/d/Representation.asGroupHom).

Depends on: {uses "group.representation.irrep"}[]
:::

:::definition "group.representation.irrep" (lean := "Representation, Representation.IsIrreducible, FDRep, TauCeti.SimpleFDRepClasses")
*Complex irreducible representation.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/group.representation.irrep))

A *representation* of a finite {bpref "group"}[group] $`G` is a homomorphism $`\rho : G \to \GL(V)` for some vector space $`V`.  A representation is *reducible* if there is some nontrivial subspace $`W \subset V` with $`\rho(g)(W) = W` for all $`g \in G`; otherwise it is *irreducible*.  We say two representations $`\rho : G \to \GL(V)` and $`\rho' : G \to \GL(V')` are equivalent if there is an isomorphism $`\sigma : V \to V'` so that $`\rho'(g) = \sigma^{-1} \rho(g) \sigma` for all $`g \in G`.  Up to equivalence, the complex irreducible representations of a finite group $`G` (also known as *irreps*) are determined by their {bpref "group.representation.character"}[characters], which are recorded in the {bpref "group.complex_character_table"}[character table] of $`G`.

Tau Ceti Review: [`Representation`](https://taucetiproject.org/review/#/d/Representation), [`Representation.IsIrreducible`](https://taucetiproject.org/review/#/d/Representation.IsIrreducible), [`FDRep`](https://taucetiproject.org/review/#/d/FDRep), [`TauCeti.SimpleFDRepClasses`](https://taucetiproject.org/review/#/d/TauCeti.SimpleFDRepClasses).

Depends on: {uses "group"}[]
:::

:::definition "group.representation.kernel" (lean := "MonoidHom.ker, FDRep.coe_ker, FDRep.mem_ker_iff_char_eq")
*Kernel of a character.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/group.representation.kernel))

The *kernel* of the {bpref "group.representation.character"}[character] $`\chi` of a group $`G` is the subgroup of $`G` given by the set:
$$`\ker(\chi)=\{g \in G : \chi(g)=\chi(1)\}.`

Tau Ceti Review: [`MonoidHom.ker`](https://taucetiproject.org/review/#/d/MonoidHom.ker), [`FDRep.coe_ker`](https://taucetiproject.org/review/#/d/FDRep.coe_ker), [`FDRep.mem_ker_iff_char_eq`](https://taucetiproject.org/review/#/d/FDRep.mem_ker_iff_char_eq).

Depends on: {uses "group.representation.character"}[]
:::

:::definition "group.representation.min_perm_rep"
*Minimum permutation representation.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/group.representation.min_perm_rep))

The smallest permutation representation containing the given {bpref "group.representation.character"}[character] $`\chi`, as a {bpref "gg.tnumber"}[transitive group].

*Partially formalised*: the Work tracker says what is missing. Declarations (LeanBridge): `Representation.IsMinPermutationContainer`, `Representation.HasMinPermRepLabel`, `Representation.HasMinPermRepLabel.degree_eq`, `Representation.minPermutationDegree`, `Representation.exists_index_eq_minPermutationDegree`.

Depends on: {uses "gg.tnumber"}[] {uses "group.representation.character"}[]
:::

:::definition "group.representation.rational_character" (lean := "FDRep.IsRationalCharacter, FDRep.rationalCharacter, FDRep.exists_isRationalCharacter_character_eq_rationalCharacter, FDRep.rationalCharacterSpace, FDRep.irreducibleRationalCharacterBasis, FDRep.IsRationalCharacter.character_eq_of_isRationallyConj, QuaternionGroup.isRational_two, QuaternionGroup.not_isQGroup_two")
*Rational character.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/group.representation.rational_character))

A *rational character* of a finite {bpref "group"}[group] $`G` is {bpref "group.representation.character"}[complex character] taking values in $`\Q`. Such a character can be obtained by taking the sum of Galois conjugates of an irreducible complex character, and we will refer to these as *irreducible rational characters* even though they are not irreducible as complex characters.  The irreducible rational characters form a $`\Q`-basis for the $`\Q`-vector space of rational characters.

Note that the representation corresponding to a rational character may not take values in $`\GL_n(\Q)` even though the character takes values in $`\Q` (the difference between the field of character values and the field in which matrix entries lie is measured by the Schur index).

The value taken by a rational character is constant on each {bpref "group.division"}[rational conjugacy classes].

Depends on: {uses "group"}[] {uses "group.division"}[] {uses "group.representation.character"}[]
:::

:::definition "group.representation.schur_index" (lean := "FDRep.schurIndex, FDRep.IsRealizedOver, FDRep.characterField, FDRep.schurIndex_pos, FDRep.exists_relfinrank_eq_schurIndex")
*Schur index.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/group.representation.schur_index))

Given a group $`G`, a field $`K \subseteq \mathbb{C}` with $`F` a subfield of $`K`, and  a character $`\chi` of an irreducible $`KG`-module $`V`, define the field extension $`F(\chi)` of $`F` formed by adjoining to $`F` all the values the character takes on:

$$`F(\chi)=F\left(\chi(g) :  g \in G\right).`

The *Schur index* of $`\chi` is the minimum of all indices $`[E:F(\chi)]` where E varies over all field $`F(\chi) \subseteq E \subseteq K` so that there is an $`EG`-module $`W` with $`V\cong K \otimes_E W`.

Tau Ceti Review: [`FDRep.characterField`](https://taucetiproject.org/review/#/d/FDRep.characterField).
:::

:::definition "group.representation.type" (lean := "Representation.IsRealizableOverReal, Representation.IsComplexType, Representation.IsQuaternionicType, Representation.frobeniusSchurIndicator_eq_one_iff_isRealizableOverReal, Representation.frobeniusSchurIndicator_eq_zero_iff_isComplexType, Representation.frobeniusSchurIndicator_eq_neg_one_iff_isQuaternionicType")
*Type of a complex group representation.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/group.representation.type))

Let $`\rho:G\to\GL_n(\C)` be an irreducible complex {bpref "group"}[group] representation.  Then $`\rho` is one of three *types*:

1. *Real* if $`\rho` is conjugate to a representation $`G\to \GL_n(\R)`
1. *Complex* if some {bpref "group.representation.character"}[character] value $`\textrm{Tr}(\rho(g))` is not contained in $`\R`
1. *Quaternionic (or Symplectic)* if the character values are all real but the representation is not conjugate to a real representation.

The type of the representation can be computed via its {bpref "artin.frobenius_schur_indicator"}[Frobenius-Schur indicator].

Tau Ceti Review: [`Representation.IsRealizableOverReal`](https://taucetiproject.org/review/#/d/Representation.IsRealizableOverReal), [`Representation.frobeniusSchurIndicator_eq_one_iff_isRealizableOverReal`](https://taucetiproject.org/review/#/d/Representation.frobeniusSchurIndicator_eq_one_iff_isRealizableOverReal).

Depends on: {uses "group"}[] {uses "group.representation.character"}[]
:::

:::definition "group.schur_multiplier" (lean := "groupHomology, Rep.trivial, GroupExtension.IsStem.surjective_H2ToKernel, GroupExtension.IsStem.nat_card_kernel_le, SchurCover.isStem_extension, SchurCover.isMaximalStem_extension, GroupExtension.IsMaximalStem.bijective_H2ToKernel, SchurCover.finite_H2")
*Schur multiplier.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/group.schur_multiplier))

If $`G` is a finite group then the *Schur multiplier* of $`G` is the homology group $`H_2(G, \Z)`.  It is the maximal kernel of a {bpref "group.stem_extension"}[stem extension] of $`G`. In the data, the Schur multiplier is represented as a list of invariant factors; e.g., '\[2,4,12\]' corresponds to the abelian group $`C_2 \times C_4 \times C_{12}`.

Tau Ceti Review: [`groupHomology`](https://taucetiproject.org/review/#/d/groupHomology), [`Rep.trivial`](https://taucetiproject.org/review/#/d/Rep.trivial).
:::

:::definition "group.semi_dihedral" (lean := "SemiDihedralGroup, SemiDihedralGroup.presentedGroupMulEquiv, SemiDihedralGroup.index_range_inl, SemiDihedralGroup.not_isMulCommutative, nonempty_mulEquiv_of_isCyclic_of_index_eq_two, DihedralGroup.isEmpty_mulEquiv_semiDihedralGroup, QuaternionGroup.isEmpty_mulEquiv_semiDihedralGroup, SemiDihedralGroup.isEmpty_mulEquiv_otherDihedralGroup")
*Semi-dihedral group.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/group.semi_dihedral))

The *semi-dihedral group* $`\SD_{2^k}` is one of the four non-abelian groups of {bpref "group.order"}[order] $`2^k` containing a cyclic subgroup of index 2 (the other three being the {bpref "group.dihedral"}[dihedral group], the {bpref "group.generalized_quaternion"}[(generalized) quaternion group], and the {bpref "group.other_dihedral"}[other-dihedral group]).  It has the group presentation:

$$`\SD_{2^k} = \langle r,s\mid r^{2^{k-1}}=s^{2}=1,\ srs=r^{2^{k-2}-1} \rangle.`

It can also be given as the {bpref "group.semidirect_product"}[semidirect product] $`C_{2^{k-1}} \rtimes C_2` where the action of $`C_2` on $`C_{2^{k-1}}` is given by $`x \mapsto x^{2^{k-2}-1}`.

Depends on: {uses "group.dihedral"}[] {uses "group.generalized_quaternion"}[] {uses "group.order"}[] {uses "group.semidirect_product"}[]
:::

:::definition "group.semidirect_product" (lean := "SemidirectProduct, SemidirectProduct.mulEquivProd, SemidirectProduct.mulEquivSubgroup, GroupExtension.Splitting, Subgroup.IsComplement'")
*Semidirect product of groups.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/group.semidirect_product))

Suppose $`H` and $`N` are {bpref "group"}[groups] with operations $`*_H` and $`*_N` and $`\phi:H\to \Aut(N)` is a {bpref "group.homomorphism"}[homomorphism] to the {bpref "group.automorphism"}[automorphism] group of $`N`. Then the set $`N\times H` with the operation

$$`(n_1, h_1)*(n_2, h_2) = (n_1*_N \phi(h_1)(n_2),  h_1 *_H h_2)`

is a group called a *semidirect product* of $`H` and $`N` denoted $`N:H` or $`N\rtimes H`.  If $`\phi` is the trivial homomorphism, then the resulting group is the {bpref "group.direct_product"}[direct product] $`N\times H`, so it is a *trivial semidirect product*.

The group $`N:H` has subgroups

$$`N' = \{(n,e)\mid n\in N\} \cong N`

and

$$`H' = \{(e,h) \mid h\in H\} \cong H`

satisfying $`N'\cap H'=\{(e,e)\}`, $`N'H'=N:H`, and $`N'` is a {bpref "group.subgroup.normal"}[normal] {bpref "group.subgroup"}[subgroup] of $`N:H`.

Conversely, if a group $`G` has a normal subgroup $`N` and a subgroup $`H` such that $`N\cap H=\{e\}` such that $`N\cap H=\{e\}` and $`NH=G`, then $`G\cong N:H` for some function $`\phi`.  We call $`N` a *semidirect factor* of $`G` in this case.

The semidirect product of $`N` and $`H` fits into a sequence

$$`1 \to N \to N \rtimes H \to H \to 1,`

and is distinguished by the existence of a homomorphism $`H \to N \rtimes H` with image $`H'` that splits the projection $`N \rtimes H \to H`.  We refer to such an {bpref "group.nonsplit_product"}[extension] as *split*, in contrast to other  *non-split* extensions.

Tau Ceti Review: [`SemidirectProduct`](https://taucetiproject.org/review/#/d/SemidirectProduct), [`SemidirectProduct.mulEquivSubgroup`](https://taucetiproject.org/review/#/d/SemidirectProduct.mulEquivSubgroup), [`GroupExtension.Splitting`](https://taucetiproject.org/review/#/d/GroupExtension.Splitting), [`Subgroup.IsComplement'`](https://taucetiproject.org/review/#/d/Subgroup.IsComplement%27).

Depends on: {uses "group"}[] {uses "group.automorphism"}[] {uses "group.direct_product"}[] {uses "group.homomorphism"}[] {uses "group.subgroup"}[] {uses "group.subgroup.normal"}[]
:::

:::definition "group.simple"
*Simple groups.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/group.simple))

A non-trivial {bpref "group"}[group] $`G` is *simple* if its only {bpref "group.subgroup.normal"}[normal] subgroups are the trivial group and $`G` itself.

Finite simple groups are building blocks for all finite groups, via extensions, and they are divided into {bpref "group.cyclic"}[cyclic] groups of prime {bpref "group.order"}[order] and the {bpref "group.abelian"}[nonabelian] simple groups. For small orders, nonabelian simple groups they are all alternating or linear.

*Partially formalised*: the Work tracker says what is missing. Declarations (Mathlib): `IsSimpleGroup`.

Tau Ceti Review: [`IsSimpleGroup`](https://taucetiproject.org/review/#/d/IsSimpleGroup).

Depends on: {uses "group"}[] {uses "group.abelian"}[] {uses "group.cyclic"}[] {uses "group.order"}[] {uses "group.subgroup.normal"}[]
:::

:::definition "group.size_conjugacy_class" (lean := "ConjClasses.carrier, ConjClasses.card_carrier")
*Size of a conjugacy class..* ([LMFDB](https://beta.lmfdb.org/knowledge/show/group.size_conjugacy_class))

The *size* of a {bpref "group.conjugacy_class"}[conjugacy class] of a finite group is the cardinality of the set of elements conjugate to each other.

By the Orbit-Stabilizer Theorem, the size of a conjugacy class divides the {bpref "group.order"}[order] of the group. Since conjugacy classes partition a group, the sum of the sizes of the conjugacy classes equals the size of the group.

A conjugacy class is of size $`1` if and only if the element is in the {bpref "group.center"}[center] of the group.

Tau Ceti Review: [`ConjClasses.carrier`](https://taucetiproject.org/review/#/d/ConjClasses.carrier).

Depends on: {uses "group.center"}[] {uses "group.conjugacy_class"}[] {uses "group.order"}[]
:::

:::definition "group.sl2z" (lean := "Matrix.SpecialLinearGroup, ModularGroup.S, ModularGroup.T, SpecialLinearGroup.SL2Z_generators")
The *modular group* is the group of  $`2\times2` matrices with integer coefficients and determinant $`1`; it is denoted by $`\mathrm{SL}(2,\mathbb{Z})` or $`\mathrm{SL}_2(\Z)`.

A standard set of generators for the modular group are the matrices:

$$`S:=\begin{pmatrix}0&-1\\1&0\end{pmatrix}\quad\text{and}\quad T:=\begin{pmatrix}1&1\\0&1
\end{pmatrix}.`

Tau Ceti Review: [`Matrix.SpecialLinearGroup`](https://taucetiproject.org/review/#/d/Matrix.SpecialLinearGroup), [`ModularGroup.S`](https://taucetiproject.org/review/#/d/ModularGroup.S), [`ModularGroup.T`](https://taucetiproject.org/review/#/d/ModularGroup.T), [`SpecialLinearGroup.SL2Z_generators`](https://taucetiproject.org/review/#/d/SpecialLinearGroup.SL2Z_generators).
:::

:::definition "group.sl2z.fundamental_domain" (lean := "ModularGroup.isFundamentalDomain_fd, ModularGroup.fd, ModularGroup.IsFundamentalDomain, UpperHalfPlane.Completed")
*Fundamental domain of $`\SL(2,\Z)`.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/group.sl2z.fundamental_domain))

Let $`\mathfrak{F}` be the following set:

$$`\mathfrak{F}=\{z\in\mathcal{H} : |z|\geq1 \text{ and
} |\Re(z)|\leq1/2\}\cup\{\infty\}.`

Then $`\mathfrak{F}` is a {bpref "group.fuchsian.fundamental_domain"}[fundamental domain] for the action of $`\Gamma` on $`\mathcal{H}`.

Tau Ceti Review: [`ModularGroup.fd`](https://taucetiproject.org/review/#/d/ModularGroup.fd).

Depends on: {uses "group.fuchsian.fundamental_domain"}[]
:::

:::definition "group.sl2z.genus_subgroup" (lean := "ModularGroup.riemannSurfaceGenus, Subgroup.CompactifiedQuotient, Subgroup.compactSpace_compactifiedQuotient_map_sl2zToPSL2R, TauCeti.RiemannSurface.genus, ModularGroup.eulerChar_compactifiedQuotient_eq_two_sub_two_mul_genus, ModularGroup.riemannSurfaceGenus_eq_genus, ModularGroup.genus, Subgroup.orbitRel_map_sl2zToPSL2R_iff, ModularGroup.eulerChar_compactifiedQuotient_eq_two_mul_sub_ramificationDegree, ModularGroup.finiteCWType_compl_of_finite")
*Genus of a subgroup of the modular group.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/group.sl2z.genus_subgroup))

The *genus* of a finite index subgroup $`G` of the {bpref "group.sl2z"}[modular group] is the genus of the corresponding compact {bpref "ag.riemann_surface"}[Riemann surface] arising from the compactification of $`G\backslash\mathcal{H},` which is obtained by adjoining the {bpref "group.fuchsian.cusps"}[cusps] of $`G`.

Here $`\mathcal{H}` denotes the complex upper halfplane  on which $`G` acts by linear fractional transformations, and $`G\backslash \mathcal{H}` denotes the quotient of $`\mathcal{H}` by this action (points of $`G\backslash\mathcal{H}` correspond to $`G`-orbits in $`\mathcal{H}`).

Tau Ceti Review: [`Subgroup.CompactifiedQuotient`](https://taucetiproject.org/review/#/d/Subgroup.CompactifiedQuotient).

Depends on: {uses "ag.riemann_surface"}[] {uses "group.fuchsian.cusps"}[] {uses "group.sl2z"}[]
:::

:::definition "group.sl2z.subgroup.gamma0n" (lean := "CongruenceSubgroup.Gamma0, CongruenceSubgroup.Gamma0_mem")
The group $`\Gamma_0(N)` is the subgroup of $`\textrm{SL}(2,\mathbb{Z})` that consists of matrices whose lower-left entry is 0 modulo $`N`.  That is,

$$`\Gamma_0(N) = \left\lbrace \left .\begin{pmatrix} a & b \\ c & d \end{pmatrix}\in \textrm{SL}(2,\mathbb{Z})\ \right|\  c\equiv 0 \bmod N \right\rbrace.`

Tau Ceti Review: [`CongruenceSubgroup.Gamma0`](https://taucetiproject.org/review/#/d/CongruenceSubgroup.Gamma0), [`CongruenceSubgroup.Gamma0_mem`](https://taucetiproject.org/review/#/d/CongruenceSubgroup.Gamma0_mem).
:::

:::definition "group.sl2z.subgroup.gamma1n" (lean := "CongruenceSubgroup.Gamma1, CongruenceSubgroup.Gamma1_mem")
The group $`\Gamma_1(N)` is the subgroup of $`\textrm{SL}(2,\mathbb{Z})` defined
by the congruences:

$$`\Gamma_1(N) = \left\lbrace \left .\begin{pmatrix} a & b \\ c & d \end{pmatrix}\in \textrm{SL}(2,\mathbb{Z})\ \right| \ c\equiv 0,\ a \equiv d\equiv 1 \bmod N \right\rbrace.`

Tau Ceti Review: [`CongruenceSubgroup.Gamma1`](https://taucetiproject.org/review/#/d/CongruenceSubgroup.Gamma1), [`CongruenceSubgroup.Gamma1_mem`](https://taucetiproject.org/review/#/d/CongruenceSubgroup.Gamma1_mem).
:::

:::definition "group.sl2z.subgroup.gamman" (lean := "CongruenceSubgroup.Gamma, CongruenceSubgroup.Gamma_mem")
The group $`\Gamma(N)` is the subgroup of {bpref "group.sl2z"}[$`\SL(2,\mathbb{Z})`]  that consists of matrices congruent to the identity matrix modulo $`N`.  That is,

$$`\Gamma(N)=\left\{ \begin{pmatrix} a&b\\ c&d \end{pmatrix}\in\textrm{SL}(2,\mathbb{Z})\ \Bigg|\  \begin{pmatrix} a & b \\ c & d \end{pmatrix}\equiv \begin{pmatrix} 1&0\\ 0&1 \end{pmatrix} \bmod N \right\} .`

Tau Ceti Review: [`CongruenceSubgroup.Gamma`](https://taucetiproject.org/review/#/d/CongruenceSubgroup.Gamma), [`CongruenceSubgroup.Gamma_mem`](https://taucetiproject.org/review/#/d/CongruenceSubgroup.Gamma_mem).

Depends on: {uses "group.sl2z"}[]
:::

:::definition "group.small_group_label"
*Labels for the small group database in GAP and Magma.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/group.small_group_label))

The computer algebra systems GAP and Magma both include a database of small groups that includes all groups of order up to 2000, except for groups of order 1024. Groups in this database are identified by an ordered pair $`[n,d]` where $`n` is the order of the group and $`d` is a positive integer that distinguishes the group from others of the same order (the value of $`d` is the same in both GAP and Magma).

In both systems, the command "SmallGroup($`n`,$`d`)" will return an explicit representation of the group in terms of generators and relations.

Magma also associates a descriptive name to each small group.  For example, the command "GroupName(SmallGroup(24,3))" returns the string "SL(2,3)".

*Partially formalised*: the Work tracker says what is missing. Declarations (LeanBridge): `Group.SmallGroupId`, `Group.SmallGroupId.IsConsistent`, `Group.IsSmallGroupIdentification`, `Group.DistinguishesIsoClasses`, `Group.exists_isSmallGroupIdentification`.
:::

:::definition "group.socle" (lean := "Subgroup.socle, Subgroup.le_socle, Subgroup.IsMinimalNormal, Subgroup.isMinimalNormal_iff, Subgroup.exists_mulEquiv_pi_zmod_prime_socle")
*Socle of a group.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/group.socle))

If $`G` is a {bpref "group"}[group], the *socle* of $`G`, denoted $`\mathrm{soc}(G)`, is the subgroup generated by all of the minimal {bpref "group.subgroup.normal"}[normal] subgroups of $`G`.

That is, it is the join of subgroups $`N` which are normal in $`G` such that $`N\neq \langle e \rangle` and if $`H` is a normal {bpref "group.subgroup"}[subgroup] of $`G` with $`H\subseteq N`, then $`H=N` or $`H=\langle e \rangle`.  If there are no such subgroups $`N`, then the socle of $`G` is defined to be $`\langle e\rangle`.

If $`G` is a finite {bpref "group.solvable"}[solvable] group, then $`\mathrm{soc}(G)` is isomorphic to a product of some number of {bpref "group.cyclic"}[cyclic] groups of prime {bpref "group.order"}[order].

Depends on: {uses "group"}[] {uses "group.cyclic"}[] {uses "group.order"}[] {uses "group.solvable"}[] {uses "group.subgroup"}[] {uses "group.subgroup.normal"}[]
:::

:::definition "group.solvable" (lean := "Group.IsSolvable, Group.isSolvable_iff_exists_subnormalSeries, Subgroup.SubnormalSeries, Subgroup.SubnormalSeries.factor, IsMulCommutative")
*Solvable group.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/group.solvable))

A {bpref "group"}[group] $`G` is *solvable* if there exists a chain of subgroups

$$`\langle e\rangle =H_0\leq H_1 \leq H_2 \leq \cdots \leq H_n=G`

such that for all $`i< n`, $`H_i` is a normal subgroup of $`H_{i+1}` (i.e., it is a {bpref "group.normal_series"}[subnormal series]) and each quotient $`H_{i+1}/H_i` is {bpref "group.abelian"}[abelian].

Tau Ceti Review: [`Group.IsSolvable`](https://taucetiproject.org/review/#/d/Group.IsSolvable), [`IsMulCommutative`](https://taucetiproject.org/review/#/d/IsMulCommutative).

Depends on: {uses "group"}[] {uses "group.abelian"}[] {uses "group.normal_series"}[]
:::

:::definition "group.sp2gr" (lean := "Matrix.symplecticGroup, Matrix.map_mem_symplecticGroup_iff, Matrix.pairPfaffian, Matrix.pairPfaffian_transpose_mul_mul, SymplecticGroup.det_eq_one, SymplecticGroup.toSL")
*Symplectic group.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/group.sp2gr))

The real symplectic group of degree $`g` denoted by $`\Sp(2g,\R)` is defined as

$$`\Sp(2g,\R)
=\left\{
\gamma=\left(\begin{matrix} a & b\\ c & d\end{matrix}\right)\in\GL(2g,\R):
\, \gamma^t J \gamma=J\right\},`

where
$`J=\left(\begin{matrix}0 & 1_g\\ -1_g & 0\end{matrix}\right)`
with $`1_g` is the identity matrix of size $`g`.

By using the following two properties of the Pfaffian:
$`\text{Pf}(\gamma^t J \gamma)=\text{Pf}(J)` and
$`\text{Pf}(\gamma^t J \gamma)=\det(\gamma)\text{Pf}(J)`, we see that
$`\Sp(2g,\R)` is a subgroup of $`\SL(2g,\R)`.

The *integral symplectic group* $`\Gamma_g=\Sp(2g,\Z)`, also called the Siegel modular group,
is defined as  $`\Gamma_g=\Sp(2g,\R)\cap{\rm M}(2g,\Z)`. Clearly $`\Gamma_1=\SL(2,\Z)`.

Tau Ceti Review: [`Matrix.symplecticGroup`](https://taucetiproject.org/review/#/d/Matrix.symplecticGroup), [`SymplecticGroup.det_eq_one`](https://taucetiproject.org/review/#/d/SymplecticGroup.det_eq_one).
:::

:::definition "group.sp2gr.gamma0" (lean := "SymplecticGroup.Gamma0, SymplecticGroup.mem_Gamma0_iff, SymplecticGroup.toSL, SymplecticGroup.Gamma0_fin_one, SymplecticGroup.map_toSL_Gamma0")
*Subgroup $`\Gamma_0(N)` of $`\Sp(2g,\Z)`.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/group.sp2gr.gamma0))

The group $`\Gamma_0(N)` in degree $`g` is the subgroup of the integral
{bpref "group.sp2gr"}[symplectic group]
$`\Sp(2g,\Z)`, defined by

$$`\Gamma_0(N)=\left\{
\begin{pmatrix}a&b\\c&d\end{pmatrix}\in \Sp(2g,\Z)
:
c \equiv 0 \bmod N
\right\}.`

The group $`\Gamma_0(N)` is sometimes called the Hecke
congruence subgroup of level $`N`.

For $`g=1`, it is the subgroup
{bpref "group.sl2z.subgroup.gamma0n"}[$`\Gamma_0(N)`] of
$`\SL(2,\Z)`.

Depends on: {uses "group.sl2z.subgroup.gamma0n"}[] {uses "group.sp2gr"}[]
:::

:::definition "group.sp2gr.gamma1" (lean := "SymplecticGroup.Gamma1, SymplecticGroup.mem_Gamma1_iff, SymplecticGroup.toSL, SymplecticGroup.Gamma1_fin_one, SymplecticGroup.map_toSL_Gamma1, CongruenceSubgroup.Gamma1")
*Subgroup Gamma1(N) of $`\Sp(2g,\Z)`.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/group.sp2gr.gamma1))

The subgroup $`\Gamma_1(N)` of the integral
{bpref "group.sp2gr"}[symplectic group]
$`\Sp(2g,\Z)`
is defined by:

$$`\Gamma_1(N)=
\left\{
\begin{pmatrix} a & b \\ c & d \end{pmatrix}\in \Sp(2g,\Z)\ \vert
\begin{pmatrix} a & b \\ c & d \end{pmatrix}\equiv
\begin{pmatrix} 1_g & * \\ 0 & 1_g \end{pmatrix}
 \bmod N
\right\}.`

For $`g=1`, it is the subgroup
{bpref "group.sl2z.subgroup.gamma1n"}[$`\Gamma_1(N)`] of
$`\SL(2,\Z)`.

Tau Ceti Review: [`CongruenceSubgroup.Gamma1`](https://taucetiproject.org/review/#/d/CongruenceSubgroup.Gamma1).

Depends on: {uses "group.sl2z.subgroup.gamma1n"}[] {uses "group.sp2gr"}[]
:::

:::definition "group.sp2gr.ppal.congruence" (lean := "SymplecticGroup.Gamma, SymplecticGroup.mem_Gamma_iff, SymplecticGroup.toSL, SymplecticGroup.Gamma_fin_one, SymplecticGroup.map_toSL_Gamma")
*Subgroup $`\Gamma(N)` of $`\Sp(2g,\Z)`.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/group.sp2gr.ppal.congruence))

The principal congruence subgroup of level $`N`, $`\Gamma(N)`,
of the integral {bpref "group.sp2gr"}[symplectic group]
$`\Sp(2g,\Z)`
is the subgroup of $`\Sp(2g,\Z)` that consists of matrices congruent to the identity matrix modulo $`N`:

$$`\Gamma(N)=\left\{
\begin{pmatrix}a&b\\c&d\end{pmatrix}\in \Sp(2g,{\Z})
:
\begin{pmatrix}a&b\\c&d\end{pmatrix} \equiv
\begin{pmatrix}1_g&0\\0&1_g\end{pmatrix}
 \bmod N
\right\}`

where $`1_g` stands for the identity matrix of size $`g`.
For $`g=1`, it is the subgroup
{bpref "group.sl2z.subgroup.gamman"}[$`\Gamma(N)`] of
$`\SL(2,\Z)`.

Depends on: {uses "group.sl2z.subgroup.gamman"}[] {uses "group.sp2gr"}[]
:::

:::definition "group.sp2gr.subgroup.congn" (lean := "SymplecticGroup.IsCongruenceOfLevel, SymplecticGroup.isCongruenceOfLevel_Gamma, SymplecticGroup.isCongruenceOfLevel_Gamma0")
*Congruence subgroup of level $`N` of $`\Sp(2g,\Z)`.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/group.sp2gr.subgroup.congn))

A subgroup of $`\Sp(2g,\Q)`
is called a congruence subgroup of level $`N`
if it contains the {bpref "group.sp2gr.ppal.congruence"}[principal congruence subgroup] $`\Gamma(N)`.

Examples of such subgroups are:
<ul>
<li>
the principal congruence subgroup
{bpref "group.sp2gr.ppal.congruence"}[$`\Gamma(N)`];
</li>
<li>
Hecke (or Siegel parabolic) subgroup
{bpref "group.sp2gr.gamma0"}[$`\Gamma_0(N)`];
</li>
<li>
the subgroup
{bpref "group.sp2gr.gamma1"}[$`\Gamma_1(N)`].
</li>
</ul>

Depends on: {uses "group.sp2gr.gamma0"}[] {uses "group.sp2gr.gamma1"}[] {uses "group.sp2gr.ppal.congruence"}[]
:::

:::definition "group.special_linear" (lean := "Matrix.SpecialLinearGroup, Matrix.card_GL_field, Matrix.card_SL_field, Matrix.ProjectiveSpecialLinearGroup, Matrix.SpecialLinearGroup.mem_center_iff, Matrix.ProjectiveSpecialLinearGroup.isSimpleGroup_fin, Matrix.ProjectiveSpecialLinearGroup.isSimpleGroup_of_three_le_card, GaloisField")
*Special linear group.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/group.special_linear))

The *special linear group* $`\SL(n,q)` is the group of $`n \times n` matrices with determinant 1 with entries in the {bpref "ring.field"}[field] $`\F_q` (the finite field with $`q` elements). It has {bpref "group.order"}[order] $`|\GL(n, q)|/(q-1) =  \frac{1}{q-1} \prod_{k=0}^{n-1} (q^n - q^k)`.

The *projective special linear group* $`\PSL(n, q)` is the {bpref "group.quotient"}[quotient] of $`\SL(n, q)` with the group of $`n \times n` scalar matrices over $`\F_q` with determinant 1.  If either $`n > 2` or $`q > 3`, then $`\PSL(n, q)` is a {bpref "group.simple"}[simple] group.

Tau Ceti Review: [`Matrix.SpecialLinearGroup`](https://taucetiproject.org/review/#/d/Matrix.SpecialLinearGroup), [`Matrix.card_GL_field`](https://taucetiproject.org/review/#/d/Matrix.card_GL_field), [`Matrix.ProjectiveSpecialLinearGroup`](https://taucetiproject.org/review/#/d/Matrix.ProjectiveSpecialLinearGroup), [`Matrix.SpecialLinearGroup.mem_center_iff`](https://taucetiproject.org/review/#/d/Matrix.SpecialLinearGroup.mem_center_iff), [`GaloisField`](https://taucetiproject.org/review/#/d/GaloisField).

Depends on: {uses "group.order"}[] {uses "group.quotient"}[] {uses "group.simple"}[] {uses "ring.field"}[]
:::

:::definition "group.spinor_norm" (lean := "CliffordAlgebra.spinorNorm, TauCeti.QuadraticMap.specialOrthogonalGroup, TauCeti.QuadraticMap.orthogonalGroup, TauCeti.QuadraticMap.reflection_apply_eq_sub_div, TauCeti.QuadraticMap.reflection_mem_orthogonalGroup, LeanBridge.QuadraticMap.exists_prod_ofFn_reflectionOrthogonal_eq, CliffordAlgebra.spinorNorm_eq_squareClassHom_prod, LeanBridge.subsingleton_squareClassGroup_of_ringChar_eq_two")
*Spinor norm.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/group.spinor_norm))

The {bpref "group.orthogonal"}[orthogonal group] $`\GO(n,q)` is the subgroup of $`\GL(n,q)` fixing a particular quadratic form $`Q`, and has the subgroup $`\SO(n,q)` of all matrices with determinant $`1`. One can associate to $`Q` a {bpref "alg.symmetric_bilinear_form"}[symmetric bilinear form] $`f \colon V^2 \to \F_q` (for $`V = \F_q^n`) by writing $`f(x,y) = Q(x+y) -Q(x) - Q(y)`. Then the reflection in a vector $`v \in V` such that $`Q(v) \neq 0` is the element of $`\SO(n,q)` that acts on $`V` by

$$`x \mapsto x - \frac{f(x,v)}{Q(v)} v.`

We can write any $`g \in \SO(n,q)` as a product of reflections: $`g = r_1 \cdot \ldots \cdot r_n`.

The *spinor norm* is the map $`\SO(n,q) \to (\F_q^\times) / (\F_q^\times)^2` that sends $`g` to the image of $`Q(r_1) \cdot \ldots \cdot Q(r_n)` in the quotient.

Tau Ceti Review: [`CliffordAlgebra.spinorNorm`](https://taucetiproject.org/review/#/d/CliffordAlgebra.spinorNorm), [`TauCeti.QuadraticMap.specialOrthogonalGroup`](https://taucetiproject.org/review/#/d/TauCeti.QuadraticMap.specialOrthogonalGroup), [`TauCeti.QuadraticMap.orthogonalGroup`](https://taucetiproject.org/review/#/d/TauCeti.QuadraticMap.orthogonalGroup), [`TauCeti.QuadraticMap.reflection_apply_eq_sub_div`](https://taucetiproject.org/review/#/d/TauCeti.QuadraticMap.reflection_apply_eq_sub_div), [`TauCeti.QuadraticMap.reflection_mem_orthogonalGroup`](https://taucetiproject.org/review/#/d/TauCeti.QuadraticMap.reflection_mem_orthogonalGroup).

Depends on: {uses "alg.symmetric_bilinear_form"}[] {uses "group.orthogonal"}[]
:::

:::definition "group.sporadic"
*Sporadic groups.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/group.sporadic))

By the classification of finite {bpref "group.simple"}[simple] groups, we know that every finite simple group is either {bpref "group.cyclic"}[cyclic] of prime {bpref "group.order"}[order], an {bpref "group.alternating"}[alternating] group, a member of one of 16 infinite families of simple groups of {bpref "group.lie_type"}[Lie type], or one of 26 exceptions called *sporadic groups*.

The 26 sporadic groups are:

- The Mathieu groups $`M_{11}`, $`M_{12}`, $`M_{22}`, $`M_{23}`, and $`M_{24}`.

- The Janko groups $`J_1`, $`J_2`, $`J_3`, and $`J_4`.

- The Conway groups $`\Co_1`, $`\Co_2`, and $`\Co_3`.

- The Fischer groups $`\text{Fi}_{22}`, $`\text{Fi}_{23}`, and $`\text{Fi}_{24}'`.

- The Higman-Sims groups $`\HS`.

- The McLaughlin group $`\McL`.

- The Held group $`\He`.

- The Rudvalis group $`\Ru`.

- The Suzuki group $`\text{Suz}`.

- The O'Nan group $`\text{O'N}`.

- The Harada-Norton group $`\text{HN}`.

- The Lyons group $`\text{Ly}`.

- The Thompson group $`\text{Th}`.

- The Baby Monster group $`\text{B}`.

- The Fischer-Griess Monster group $`\text{M}`.

The smallest sporadic group is the Mathieu group $`M_{11}` of order $`7920 = 2^4 \cdot 3^2 \cdot 5 \cdot 11`, and the largest sporadic group is the Fischer–Griess Monster group $`M` of order $`808 017 424 794 512 875 886 459 904 961 710 757 005 754 368 000 000 000 = 2^{46} \cdot 3^{20} \cdot 5^9 \cdot 7^6 \cdot 11^2 \cdot 13^3 \cdot 17 \cdot 19 \cdot 23 \cdot 29 \cdot 31 \cdot 41 \cdot 47 \cdot 59 \cdot 71`.

*Partially formalised*: the Work tracker says what is missing. Declarations (Tau Ceti): `TauCeti.ClassificationStatement`, `TauCeti.SporadicName`, `TauCeti.SporadicName.Group`, `TauCeti.SporadicName.presentation`, `TauCeti.SporadicName.natCard_group_M11`, `TauCeti.SporadicName.isSimpleGroup_group_M11`, `TauCeti.SporadicName.natCard_group_M12`, `TauCeti.SporadicName.natCard_group_J1`.

Tau Ceti Review: [`TauCeti.ClassificationStatement`](https://taucetiproject.org/review/#/d/TauCeti.ClassificationStatement), [`TauCeti.SporadicName`](https://taucetiproject.org/review/#/d/TauCeti.SporadicName), [`TauCeti.SporadicName.Group`](https://taucetiproject.org/review/#/d/TauCeti.SporadicName.Group), [`TauCeti.SporadicName.presentation`](https://taucetiproject.org/review/#/d/TauCeti.SporadicName.presentation).

Depends on: {uses "group.alternating"}[] {uses "group.cyclic"}[] {uses "group.order"}[] {uses "group.simple"}[]
:::

:::definition "group.stem_extension" (lean := "GroupExtension.IsStem, Subgroup.IsStem, GroupExtension.IsStem.nat_card_le, GroupExtension.IsMaximalStem, GroupExtension.IsMaximalStem.bijective_H2ToKernel, GroupExtension.IsMaximalStem.isIsoclinic, GroupExtension.not_forall_nonempty_mulEquiv_of_isMaximalStem, GroupExtension.IsMaximalStem.nonempty_mulEquiv")
*Stem extension.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/group.stem_extension))

A short exact sequence of groups

$$`1 \to K \to C \to G \to 1`

is a *stem extension* if $`K` is contained in both the {bpref "group.center"}[center] and the {bpref "group.commutator_subgroup"}[commutator] of $`G` (we also refer to $`K` as a *stem subgroup* of $`C`).  For fixed $`G`, the size of $`C` is bounded.  For any extension with $`C` of maximal size, the kernel $`K` is isomorphic to the {bpref "group.schur_multiplier"}[Schur multiplier] of $`G`.  In general, $`C` is only determined up to {bpref "group.isoclinism"}[isoclinism] in such an extension, but if $`G` is {bpref "group.perfect"}[perfect] then $`C` is determined up to isomorphism.

Depends on: {uses "group.center"}[] {uses "group.commutator_subgroup"}[] {uses "group.isoclinism"}[] {uses "group.perfect"}[] {uses "group.schur_multiplier"}[]
:::

:::definition "group.stem_group" (lean := "Group.IsStemGroup, Group.Isoclinism.centerInfCommutatorEquiv, Group.exists_isStemGroup_isIsoclinic, Group.exists_finite_isStemGroup_isIsoclinic, Group.not_forall_nonempty_mulEquiv_of_isStemGroup, Group.isIsoclinic_dihedralGroup_quaternionGroup, Group.IsStemGroup.nat_card_dvd, Group.IsStemGroup.finite_of_isIsoclinic, Group.IsStemGroup.lift_mk_dvd, Group.IsStemGroup.isStemGroup_iff_nat_card_eq, DihedralGroup.isStemGroup_four, QuaternionGroup.isStemGroup_two")
*Stem group.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/group.stem_group))

A *stem group* is a {bpref "group"}[group] $`G` whose {bpref "group.center"}[center] is contained in its {bpref "group.commutator_subgroup"}[commutator subgroup].  Any group is {bpref "group.isoclinism"}[isoclinic] to a stem group (not necessarily unique), and the order of a stem group divides the order of every other group in its isoclinism class.

Depends on: {uses "group"}[] {uses "group.center"}[] {uses "group.commutator_subgroup"}[] {uses "group.isoclinism"}[]
:::

:::definition "group.subgroup" (lean := "Subgroup, Set.IsGroupForInducedMul, Set.isGroupForInducedMul_iff, Set.isGroupForInducedMul_iff_exists_subgroup, Set.isGroupForInducedMul_coe")
*Subgroup of a group.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/group.subgroup))

If $`G` is a {bpref "group"}[group], a subset $`H\subseteq G` is a *subgroup* of $`G` if the {bpref "alg.binary_operation"}[binary operation] of $`G` restricts to a {bpref "alg.binary_operation"}[binary operation] on $`H`, and $`H` is a group for this induced operation.

Equivalently, the subset $`H` must satisfy the following conditions:

1. for all $`a,b\in H`, $`a*b\in H`
2. the {bpref "alg.binary_operation.identity"}[identity] of $`G` is an element of $`H`
3. for every $`a\in H`, the {bpref "alg.binary_operation.inverse"}[inverse] of $`a` in $`G` is also in $`H`.

Tau Ceti Review: [`Subgroup`](https://taucetiproject.org/review/#/d/Subgroup).

Depends on: {uses "alg.binary_operation"}[] {uses "alg.binary_operation.identity"}[] {uses "alg.binary_operation.inverse"}[] {uses "group"}[]
:::

:::definition "group.subgroup.centralizer" (lean := "Subgroup.centralizer")
*Centralizer of a subgroup.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/group.subgroup.centralizer))

If $`H` is a {bpref "group.subgroup"}[subgroup] of a {bpref "group"}[group] $`G`, then the *centralizer* of $`H` is the subgroup

$$`C_G(H) = \{ g\in G\mid gh=hg \text{ for all } h\in H\}.`

Tau Ceti Review: [`Subgroup.centralizer`](https://taucetiproject.org/review/#/d/Subgroup.centralizer).

Depends on: {uses "group"}[] {uses "group.subgroup"}[]
:::

:::definition "group.subgroup.complement" (lean := "Subgroup.IsComplement', Subgroup.isComplement'_iff_card_inf_eq_one_and_mul_eq_univ, Subgroup.isComplement'_iff_exists_splitting, Subgroup.exists_isComplement'_iff_nonempty_splitting, Subgroup.IsComplement'.QuotientMulEquiv, SemidirectProduct.mulEquivSubgroup")
*Complement.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/group.subgroup.complement))

If $`H \trianglelefteq G` is a {bpref "group.subgroup.normal"}[normal] {bpref "group.subgroup"}[subgroup], a *complement* of $`H` is a subgroup $`K \subseteq G` with $`\lvert H \cap K \rvert = 1` and $`HK=G` where

$$`HK = \{ hk \mid h\in H \text{ and } k\in K\}.`

In order for a complement to exist, the sequence

$$`1 \to H \to G \to G/H \to 1`

must {bpref "group.nonsplit_product"}[split], in which case the complements are precisely the images of the possible splittings $`G/H \to G`.  All complements are isomorphic to $`G/H`, and if $`K` is any complement then $`G` can be described as the internal {bpref "group.semidirect_product"}[semidirect product] $`H \rtimes K`.

Tau Ceti Review: [`Subgroup.IsComplement'`](https://taucetiproject.org/review/#/d/Subgroup.IsComplement%27), [`Subgroup.IsComplement'.QuotientMulEquiv`](https://taucetiproject.org/review/#/d/Subgroup.IsComplement%27.QuotientMulEquiv), [`SemidirectProduct.mulEquivSubgroup`](https://taucetiproject.org/review/#/d/SemidirectProduct.mulEquivSubgroup).

Depends on: {uses "group.nonsplit_product"}[] {uses "group.semidirect_product"}[] {uses "group.subgroup"}[] {uses "group.subgroup.normal"}[]
:::

:::definition "group.subgroup.diagram" (lean := "SimpleGraph.hasse, CovBy")
*Subgroup diagram.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/group.subgroup.diagram))

If $`G` is a {bpref "group"}[group], its *subgroup diagram* is the {bpref "combin.hasse_diagram"}[Hasse diagram] for the set of subgroups of $`G` under inclusion.  Generally, subgroups of the same {bpref "group.order"}[order] are drawn at the same height in the diagram.

Tau Ceti Review: [`CovBy`](https://taucetiproject.org/review/#/d/CovBy).

Depends on: {uses "combin.hasse_diagram"}[] {uses "group"}[] {uses "group.order"}[]
:::

:::definition "group.subgroup.diagram.lmfdb" (lean := "SimpleGraph.hasse, CovBy, Subgroup.conjClassesDiagram, Subgroup.mk_le_mk_iff_exists_smul_le, TauCeti.mem_orbit_conjAct_iff, Subgroup.index_normalizer_eq_ncard_orbit, Subgroup.normal_iff_ncard_orbit_le_one")
*Subgroup diagrams in the LMFDB.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/group.subgroup.diagram.lmfdb))

{bpref "group.subgroup.diagram"}[]

Subgroup diagrams in the LMFDB are different from typical subgroup diagrams in that it is the {bpref "combin.hasse_diagram"}[Hasse diagram] on the set of conjugacy classes of subgroups ordered by inclusion.  The number of subgroups in each conjugacy class is given as a left subscript if it is bigger then one.  Hence, {bpref "group.subgroup.normal"}[normal] subgroups are those which have no left subscripts.

Each subgroup in the diagram can be dragged to make it so that one can see parts of the diagram more clearly.

Clicking on a subgroup will highlight it, and information about the subgroup will display below the diagram.  Hovering the mouse over a subgroup anywhere on the page will cause all instances of that subgroup to have a highlit background throughout the page.

Tau Ceti Review: [`CovBy`](https://taucetiproject.org/review/#/d/CovBy), [`TauCeti.mem_orbit_conjAct_iff`](https://taucetiproject.org/review/#/d/TauCeti.mem_orbit_conjAct_iff), [`Subgroup.index_normalizer_eq_ncard_orbit`](https://taucetiproject.org/review/#/d/Subgroup.index_normalizer_eq_ncard_orbit).

Depends on: {uses "combin.hasse_diagram"}[] {uses "group.subgroup.diagram"}[] {uses "group.subgroup.normal"}[]
:::

:::definition "group.subgroup.hall" (lean := "Subgroup.IsHall, Subgroup.index, Sylow.isHall")
*Hall subgroup.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/group.subgroup.hall))

If $`H` is a {bpref "group.subgroup"}[subgroup] of a finite {bpref "group"}[group] $`G`, then $`H` is a *Hall subgroup* if the {bpref "group.order"}[order] of $`H` is relatively prime to its {bpref "group.subgroup.index"}[index].

Tau Ceti Review: [`Subgroup.index`](https://taucetiproject.org/review/#/d/Subgroup.index).

Depends on: {uses "group"}[] {uses "group.order"}[] {uses "group.subgroup"}[] {uses "group.subgroup.index"}[]
:::

:::definition "group.subgroup.index" (lean := "Subgroup.index, Subgroup.FiniteIndex, Subgroup.index_eq_ncard_range_smul, Subgroup.index_eq_zero_iff_infinite")
*Index of a subgroup.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/group.subgroup.index))

The *index* of a subgroup $`G'` of a group $`G`, denoted $`[G:G']`, is the order of the set of {bpref "group.coset"}[left cosets] of $`G'` in $`G`.

Tau Ceti Review: [`Subgroup.index`](https://taucetiproject.org/review/#/d/Subgroup.index).

Depends on: {uses "group.coset"}[]
:::

:::definition "group.subgroup.normal" (lean := "Subgroup.Normal, Subgroup.normal_iff_map_conj_eq, normal_iff_eq_cosets, QuotientGroup.Quotient.group")
*Normal subgroup of a group.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/group.subgroup.normal))

If $`H` is a {bpref "group.subgroup"}[subgroup] of a {bpref "group"}[group] $`G`, then $`H` is *normal* if any of the following equivalent conditions hold:

1. $`gHg^{-1}=H` for all $`g\in G`
2. $`gHg^{-1}\subseteq H` for all $`g\in G`
3. $`gH=Hg` for all $`g\in G`
4. $`(aH)*(bH)=(ab)H` is a well-defined {bpref "alg.binary_operation"}[binary operation] on the set of {bpref "group.coset"}[left cosets] of $`H`

If $`H` is a normal subgroup, we write $`H \lhd G`, and the set of left cosets $`G/H` form a group under the operation given in (4) above.

Tau Ceti Review: [`Subgroup.Normal`](https://taucetiproject.org/review/#/d/Subgroup.Normal), [`Subgroup.normal_iff_map_conj_eq`](https://taucetiproject.org/review/#/d/Subgroup.normal_iff_map_conj_eq), [`QuotientGroup.Quotient.group`](https://taucetiproject.org/review/#/d/QuotientGroup.Quotient.group).

Depends on: {uses "alg.binary_operation"}[] {uses "group"}[] {uses "group.coset"}[] {uses "group.subgroup"}[]
:::

:::definition "group.subgroup.normal_closure" (lean := "Subgroup.normalClosure")
*Normal closure of a subgroup.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/group.subgroup.normal_closure))

If $`H` is a {bpref "group.subgroup"}[subgroup] of a group $`G`, the *normal closure* of $`H` is the smallest {bpref "group.subgroup.normal"}[normal subgroup] of $`G` containing $`H`.  Alternatively, it is the subgroup generated by the set

$$`\bigcup_{g\in G} gHg^{-1}.`

Tau Ceti Review: [`Subgroup.normalClosure`](https://taucetiproject.org/review/#/d/Subgroup.normalClosure).

Depends on: {uses "group.subgroup"}[] {uses "group.subgroup.normal"}[]
:::

:::definition "group.subgroup.normalizer" (lean := "Subgroup.normalizer")
*Normalizer of a subgroup.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/group.subgroup.normalizer))

If $`H` is a {bpref "group.subgroup"}[subgroup] of a {bpref "group"}[group] $`G`, then the *normalizer* of $`H` is the subgroup

$$`N_G(H) = \{ g\in G\mid gHg^{-1} = H\}.`

Equivalently, $`N_G(H)` is the largest subgroup of $`G` containing $`H` in which $`H` is {bpref "group.subgroup.normal"}[normal].

Tau Ceti Review: [`Subgroup.normalizer`](https://taucetiproject.org/review/#/d/Subgroup.normalizer).

Depends on: {uses "group"}[] {uses "group.subgroup"}[] {uses "group.subgroup.normal"}[]
:::

:::definition "group.subgroup.projective_image" (lean := "Subgroup.map, QuotientGroup.mk', Subgroup.center")
*Projective image of a subgroup.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/group.subgroup.projective_image))

If $`H \subset G` is a subgroup, the *projective image* of $`H` is the image of $`H` in the {bpref "group.center"}[central] {bpref "group.quotient"}[quotient] $`G / Z(G)`.

Tau Ceti Review: [`Subgroup.map`](https://taucetiproject.org/review/#/d/Subgroup.map), [`QuotientGroup.mk'`](https://taucetiproject.org/review/#/d/QuotientGroup.mk%27), [`Subgroup.center`](https://taucetiproject.org/review/#/d/Subgroup.center).

Depends on: {uses "group.center"}[] {uses "group.quotient"}[]
:::

:::definition "group.subgroup_label"
*Subgroup labels.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/group.subgroup_label))

The full label of a {bpref "group.subgroup"}[subgroup] is of the form $`\mathtt{N.i.m.a}` or $`\mathtt{N.i.m.a.j}`.  In either case, $`\mathtt{N.i}` is the {bpref "group.label"}[label] of the {bpref "group.ambient"}[ambient group], $`\mathtt{m}` is the {bpref "group.subgroup.index"}[index] of the subgroup in the ambient group, $`\mathtt{a}` distinguishes subgroups up to {bpref "group.automorphism"}[automorphism] and $`\mathtt{j}` distinguishes subgroups up to conjugacy.  Both $`\mathtt{a}` and $`\mathtt{j}` take the form of a sequence of letters followed by an ordinal. The letters are a base 26 (a=0, z=25) encoding of the ordering up to {bpref "group.gassmann_equivalence"}[Gassmann-equivalence], and the integer following distinguishes groups in the same Gassmann class.  (For details on how we label Gassmann classes and order subgroups within a Gassmann class, see {bpref "group.computing_subgroup_labels"}[Computing labels of subgroups].) For some ambient groups, we only compute subgroups up to automorphism (in which case the first form is used, omitting the $`\mathtt{j}`.

When the ambient group is clear from context, sometimes the short label $`\mathtt{m.a}` or $`\mathtt{m.a.j}` is used instead.

*Partially formalised*: the Work tracker says what is missing. Declarations (LeanBridge): `Subgroup.Label`, `Subgroup.Label.IsConsistent`, `Subgroup.IsLabelling`, `Subgroup.IsAutLabelling`, `Subgroup.IsAutGassmannEquivalent`.

Depends on: {uses "group.ambient"}[] {uses "group.automorphism"}[] {uses "group.computing_subgroup_labels"}[] {uses "group.gassmann_equivalence"}[] {uses "group.label"}[] {uses "group.subgroup"}[] {uses "group.subgroup.index"}[]
:::

:::definition "group.subgroup_properties_interdependencies" (lean := "Subgroup.normal_of_characteristic, IsCyclic.isMulCommutative, CommGroup.isNilpotent, IsNilpotent.to_isSolvable, Subgroup.IsStem.le_center, Subgroup.isMulCommutative_of_le_center, Sylow.isPGroup, Sylow.isNilpotent")
*Interdependencies of subgroup properties.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/group.subgroup_properties_interdependencies))

Certain properties of subgroups automatically imply other properties. We briefly explain the connections here.

A {bpref "group.characteristic_subgroup"}[characteristic subgroup] is automatically {bpref "group.subgroup.normal"}[normal], since it is stabilized by all {bpref "group.automorphism"}[automorphisms] including the {bpref "group.inner_automorphism"}[inner automorphisms].

A {bpref "group.cyclic"}[cyclic group] is always {bpref "group.abelian"}[abelian] by the way the group operation for cyclic groups is defined.
An abelian group is always {bpref "group.nilpotent"}[nilpotent] since the group is its own center and thus an {bpref "group.upper_central_series"}[upper central series] for the group exists.
Nilpotent groups are are {bpref "group.solvable"}[solvable] because the upper central series defining a nilpotent group has abelian subquotients.

A {bpref "group.stem_extension"}[stem subgroup] is {bpref "group.central"}[central] by definition, and any central subgroup is abelian since its elements commute with the whole group.

A {bpref "group.sylow_subgroup"}[Sylow subgroup] is a $`p`-group and thus {bpref "group.nilpotent"}[nilpotent].

Tau Ceti Review: [`Subgroup.normal_of_characteristic`](https://taucetiproject.org/review/#/d/Subgroup.normal_of_characteristic), [`IsCyclic.isMulCommutative`](https://taucetiproject.org/review/#/d/IsCyclic.isMulCommutative), [`CommGroup.isNilpotent`](https://taucetiproject.org/review/#/d/CommGroup.isNilpotent), [`Sylow.isPGroup`](https://taucetiproject.org/review/#/d/Sylow.isPGroup).

Depends on: {uses "group.abelian"}[] {uses "group.automorphism"}[] {uses "group.central"}[] {uses "group.characteristic_subgroup"}[] {uses "group.cyclic"}[] {uses "group.inner_automorphism"}[] {uses "group.nilpotent"}[] {uses "group.solvable"}[] {uses "group.stem_extension"}[] {uses "group.subgroup.normal"}[] {uses "group.sylow_subgroup"}[] {uses "group.upper_central_series"}[]
:::

:::definition "group.subgroups_beyond_bound" (lean := "Subgroup.normalSublattice, Equiv.permutationRepresentation, Subgroup.IsConjugate, Sylow.natCard_eq_iff_isConjugate, Subgroup.one_lt_ncard_setOfPred_normal_isComplement'_kleinFour, Subgroup.faithfulSMul_quotient_iff, Subgroup.injective_permutationRepresentation, Subgroup.exists_permutationRepresentation_apply_eq")
*Subgroups beyond an index bound.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/group.subgroups_beyond_bound))

In cases where we do not compute the whole subgroup lattice of a group, we still attempt to compute all {bpref "group.subgroup"}[subgroups] up to a certain {bpref "group.subgroup.index"}[index] bound. However, we often still want to store the following subgroups, even if they happen to fall beyond the index bound.

- Since {bpref "group.sylow_subgroup"}[Sylow subgroups] are the unique subgroup of their order up to conjugacy, we can compute their labels a priori.

- We aim to compute the lattice of {bpref "group.subgroup.normal"}[normal subgroups] even when we cannot find all subgroups.  In this case, we can use the same scheme described above applied to the lattice or normal subgroups to obtain a label with the letter \texttt\{.N\} appended; such labels are used for non-Sylow normal subgroups beyond the index bound.

- We store {bpref "group.subgroup.complement"}[complements of normal subgroups] even beyond the index bound so that we can describe groups as {bpref "group.semidirect_product"}[semidirect products]. Given a normal subgroup with label $`\texttt{n.i.m.a.c.N}`, we label its complements $`\texttt{n.i.m.a.c.N1}`, $`\texttt{n.i.m.a.c.N2}`, $`\dots`.  Unfortunately, these labels are not canonical since they depend on the order that complements are produced.  Also note that a subgroup can appear as a complement of multiple normal subgroups; in this case we just label it based on the first normal subgroup where it arises.

- For non-Sylow, non-normal {bpref "group.maximal_subgroup"}[maximal subgroups] beyond the index bound, we apply the original labeling scheme restricted to maximal subgroups, and append the letter $`\texttt{.M}`.

- We also keep {bpref "group.core"}[core-free] subgroups beyond the index bound rather than discarding them, since these yield transitive permutation representations.  The labels here are just $`\texttt{n.i.m.CFk}`, where $`\texttt{k}` is a counter arbitrarily running over the core-free subgroups of a given index.

Tau Ceti Review: [`Equiv.permutationRepresentation`](https://taucetiproject.org/review/#/d/Equiv.permutationRepresentation).

Depends on: {uses "group.core"}[] {uses "group.maximal_subgroup"}[] {uses "group.semidirect_product"}[] {uses "group.subgroup"}[] {uses "group.subgroup.complement"}[] {uses "group.subgroup.index"}[] {uses "group.subgroup.normal"}[] {uses "group.sylow_subgroup"}[]
:::

:::definition "group.supersolvable" (lean := "Group.IsSupersolvable, Group.isSupersolvable_iff_exists_strictMono, Group.IsSupersolvable.isSolvable, Group.isSolvable_and_not_isSupersolvable_iff, IsMGroup.of_isSupersolvable, Group.IsSupersolvable.subgroup, Group.not_forall_isSupersolvable_of_isSupersolvable_quotient, Group.isSupersolvable_iff_forall_isCoatom_index_prime, Group.IsNilpotent.isSupersolvable, Group.IsSupersolvable.quotient")
*Supersolvable group.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/group.supersolvable))

A group is *supersolvable* if there are nested {bpref "group.subgroup.normal"}[normal] subgroups $`N_i\lhd G`

$$`{1}=N_0 < N_1 < N_2 < \ldots < N_k = G`

with all successive quotients $`N_{i+1}/N_i` cyclic. It is stronger than requiring $`N_{i+1}/N_i` to be abelian (because $`N_i \lhd G`), so not all {bpref "group.solvable"}[solvable] groups are supersolvable. The smallest solvable groups that are not supersolvable are $`A_4`, $`S_4`, SL$`_2(\mathbb{F}_3)` and $`C_2\times A_4`. All supersolvable groups are {bpref "group.monomial"}[monomial], and all {bpref "group.abelian"}[abelian], {bpref "group.nilpotent"}[nilpotent], {bpref "group.metacyclic"}[metacyclic] groups, Z-groups and groups of square-free order are supersolvable. Supersolvable groups are closed under subgroups and quotients (but not extensions), and a group is supersolvable if and only if each of its maximal subgroups has prime index.

While every nilpotent group is supersolvable, the converse does not hold as shown by [these examples](https://beta.lmfdb.org/Groups/Abstract/?nilpotent=no&supersolvable=yes).  Similarly, [these examples](https://beta.lmfdb.org/Groups/Abstract/?metacyclic=no&supersolvable=yes) show that not every supersolvable group is metacyclic.

Depends on: {uses "group.abelian"}[] {uses "group.nilpotent"}[] {uses "group.solvable"}[] {uses "group.subgroup.normal"}[]
:::

:::definition "group.sylow_subgroup" (lean := "Sylow, Sylow.card_eq_multiplicity, Sylow.ofCard, Sylow.nonempty")
*Sylow subgroup.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/group.sylow_subgroup))

If $`p` is a prime and $`G` is a finite {bpref "group"}[group] of {bpref "group.order"}[order] $`p^nm` where $`p\nmid m`, then a *$`p`-Sylow
subgroup*  of $`G` is any {bpref "group.subgroup"}[subgroup] of order $`p^n`.

Sylow subgroups exist for every finite group and prime $`p`.

Tau Ceti Review: [`Sylow`](https://taucetiproject.org/review/#/d/Sylow), [`Sylow.card_eq_multiplicity`](https://taucetiproject.org/review/#/d/Sylow.card_eq_multiplicity), [`Sylow.ofCard`](https://taucetiproject.org/review/#/d/Sylow.ofCard), [`Sylow.nonempty`](https://taucetiproject.org/review/#/d/Sylow.nonempty).

Depends on: {uses "group"}[] {uses "group.order"}[] {uses "group.subgroup"}[]
:::

:::definition "group.symmetric" (lean := "Equiv.Perm, Fintype.card_perm, Equiv.Perm.isSolvable, Equiv.Perm.isAlmostSimple, alternatingGroup.semidirectProductMulEquiv, alternatingGroup.isComplement'_zpowers_swap")
*Symmetric group.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/group.symmetric))

The *symmetric group* is the group $`S_n` of bijections from $`n` element sets to themselves (called permutations), which is of order $`n!`. This group is {bpref "group.solvable"}[solvable] for $`n\leq 4` and {bpref "group.almost_simple"}[almost simple] since $`S_n=A_n\rtimes C_2` for $`n\geq 5`.

Tau Ceti Review: [`Equiv.Perm`](https://taucetiproject.org/review/#/d/Equiv.Perm), [`Fintype.card_perm`](https://taucetiproject.org/review/#/d/Fintype.card_perm), [`Equiv.Perm.isSolvable`](https://taucetiproject.org/review/#/d/Equiv.Perm.isSolvable).

Depends on: {uses "group.almost_simple"}[] {uses "group.solvable"}[]
:::

:::definition "group.symplectic" (lean := "Matrix.symplecticGroup, Matrix.J, Subgroup.center, Matrix.isometryGroup, Matrix.isAlt_toBilin'_J, Matrix.exists_transpose_mul_mul_eq_of_isAlt, Matrix.exists_map_conj_isometryGroup_eq_of_isAlt, Matrix.isometryGroupEquivOfIsAlt, Matrix.isometryGroup_neg_J, Matrix.exists_map_conj_map_reindexGL_isometryGroup_eq, Matrix.isometryGroupEquivSymplecticGroup, TauCeti.GLSymplecticFin.mem_center_iff")
*Symplectic group.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/group.symplectic))

The *symplectic group* $`\Sp(2n, q)` is the group of invertible $`2n \times 2n` matrices $`M` with entries in $`\F_q`, which satisfy the condition that $`M^T \Omega M = \Omega`, for $`\Omega` is any fixed invertible {bpref "alg.matrix.skew_symmetric"}[skew-symmetric matrix] over $`\F_q`.   For example, $`\Omega` can be taken to be the block matrix

$$`\Omega = \begin{pmatrix} 0 & I_n \\ -I_n & 0 \end{pmatrix},`

where $`I_n` is the $`n \times n` identity matrix.

The *projective symplectic group* $`\PSp(2n, q)` is the {bpref "group.quotient"}[quotient] of $`\Sp(2n, q)` by the scalar matrices in $`\Sp(2n, q)` (equivalently, $`\PSp(2n, q)` is the quotient of $`\Sp(2n, q)` by its {bpref "group.center"}[center]).

(see \[[MR:0827219](https://www.ams.org/mathscinet-getitem?mr=0827219)\], pages x-xi)

Tau Ceti Review: [`Matrix.symplecticGroup`](https://taucetiproject.org/review/#/d/Matrix.symplecticGroup), [`Matrix.J`](https://taucetiproject.org/review/#/d/Matrix.J), [`Subgroup.center`](https://taucetiproject.org/review/#/d/Subgroup.center), [`TauCeti.GLSymplecticFin.mem_center_iff`](https://taucetiproject.org/review/#/d/TauCeti.GLSymplecticFin.mem_center_iff).

Depends on: {uses "group.center"}[] {uses "group.quotient"}[]
:::

:::definition "group.torsion" (lean := "IsMulTorsion, CommGroup.torsion, AddCommGroup.torsion")
*Torsion group.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/group.torsion))

A *torsion {bpref "group"}[group]* is a group in which every element has finite order.

The elements of finite order in an {bpref "group.abelian"}[abelian] group $`A` form a torsion group called the *torsion subgroup* of $`A`.

Tau Ceti Review: [`IsMulTorsion`](https://taucetiproject.org/review/#/d/IsMulTorsion), [`CommGroup.torsion`](https://taucetiproject.org/review/#/d/CommGroup.torsion), [`AddCommGroup.torsion`](https://taucetiproject.org/review/#/d/AddCommGroup.torsion).

Depends on: {uses "group"}[] {uses "group.abelian"}[]
:::

:::definition "group.transitive_degree" (lean := "Group.minTransitiveDegree, Group.exists_injective_isTransitive_minTransitiveDegree, Group.minTransitiveDegree_le, Group.isLeast_pretransitive_minTransitiveDegree, Group.isLeast_index_minTransitiveDegree, Group.minTransitiveDegree_congr")
*Transitive degree.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/group.transitive_degree))

Given a finite {bpref "group"}[group] $`G`, we call the minimal degree of a faithful transitive {bpref "group.permutation_representation"}[permutation representation] of $`G` the *minimal transitive degree* of $`G`.

Equivalently, it is the smallest positive integer $`n` such that $`S_n` has a transitive subgroup isomorphic to $`G`.

This can be computed as the minimal {bpref "group.subgroup.index"}[index] of a {bpref "group.subgroup"}[subgroup] with trivial {bpref "group.core"}[core].

Depends on: {uses "group"}[] {uses "group.core"}[] {uses "group.permutation_representation"}[] {uses "group.subgroup"}[] {uses "group.subgroup.index"}[]
:::

:::definition "group.triangle_group"
*Triangle group.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/group.triangle_group))

Given positive integers $`l, m, n \ge 2`, the *triangle group* $`\Delta(l, m, n)` is given by the presentation $`\langle a, b, c | a^2 = b^2 = c^2 = (ab)^l = (bc)^m = (ca)^n \rangle`.  It is a Coxeter group, and forms the symmetry group of a tiling of either the sphere (if $`\frac1l + \frac1m + \frac1n > 1`), the Euclidean plane (if $`\frac1l + \frac1m + \frac1n = 1`) or the hyperbolic plane (if $`\frac1l + \frac1m + \frac1n < 1`) by triangles with angles $`\frac{\pi}l, \frac{\pi}m` and $`\frac{\pi}n`.

The *Von Dyck group* $`D(l, m, n)` is the subgroup of index $`2` generated by $`x = ab, y = bc` and $`z = ca`.  It has presentation $`\langle x, y | x^l = y^m = (xy)^n \rangle` and can be interpreted as the orientation preserving elements of the triangle group.

*Partially formalised*: the Work tracker says what is missing. Declarations (LeanBridge): `LeanBridge.ExtendedTriangleGroup`, `LeanBridge.ExtendedTriangleGroup.vonDyckSubgroup`, `LeanBridge.ExtendedTriangleGroup.presentedGroupMulEquiv`, `LeanBridge.ExtendedTriangleGroup.triangleGroupMulEquiv`, `LeanBridge.ExtendedTriangleGroup.vonDyckSubgroupMulEquiv`, `LeanBridge.vonDyckRelators`, `LeanBridge.ExtendedTriangleGroup.coxeterSystem`, `LeanBridge.ExtendedTriangleGroup.coxeterMatrix`, `LeanBridge.ExtendedTriangleGroup.isCoxeterGroup`, `LeanBridge.ExtendedTriangleGroup.index_vonDyckSubgroup`, `LeanBridge.ExtendedTriangleGroup.isFundamentalDomain_triangleGroup_doubleTriangle`, `LeanBridge.ExtendedTriangleGroup.ker_sign`, `LeanBridge.ExtendedTriangleGroup.ker_lengthParity`, `LeanBridge.ExtendedTriangleGroup.exists_interiorAngle_eq_iff`, `LeanBridge.ExtendedTriangleGroup.isCofinite_triangleGroup`, `LeanBridge.ExtendedTriangleGroup.range_ofTriangleGroup`, `LeanBridge.ExtendedTriangleGroup.ofTriangleGroup_injective`.
:::

:::definition "group.trivial_subgroup" (lean := "Subgroup.mem_bot")
*Trivial subgroup.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/group.trivial_subgroup))

If $`G` is a {bpref "group"}[group] with {bpref "alg.binary_operation.identity"}[identity] element $`e`, then $`\{e\}` is a {bpref "group.subgroup"}[subgroup] isomorphic to the trivial group.  It is the *trivial subgroup* of $`G`, and all other subgroups are *non-trivial*.

Tau Ceti Review: [`Subgroup.mem_bot`](https://taucetiproject.org/review/#/d/Subgroup.mem_bot).

Depends on: {uses "alg.binary_operation.identity"}[] {uses "group"}[] {uses "group.subgroup"}[]
:::

:::definition "group.type" (lean := "Group.typeLength, Group.TypeLength, Group.compositionLength, derivedLength, Group.nilpotencyClass, Subgroup.SubnormalSeries.exists_isComposition, Group.compositionLength_eq_length, Group.typeLength_eq_nonsolvable")
*Type of groups.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/group.type))

For a finite {bpref "group"}[group] $`G`, we write *Type - length* as follows

<ul>
<li> If $`G` is {bpref "group.cyclic"}[cyclic] we write "Cyclic".  For {bpref "group.abelian"}[abelian] groups that are not cyclic we write "Abelian - $`n`", where $`n` is the number of cyclic groups in the unique cyclic decomposition of $`G` as $`C_{d_1} \times C_{d_2}\times \cdots \times C_{d_n}` with $`d_i\mid d_{i+1}` and $`d_i>0`.</li>

<li> If $`G` is {bpref "group.nilpotent"}[nilpotent] but not abelian then we write  "Nilpotent - $`n`", where $`n` is the nilpotency class of $`G`.</li>

<li> If $`G` is {bpref "group.solvable"}[solvable] but not nilpotent then we write  "Solvable - $`n`", where $`n` is the {bpref "group.derived_series"}[derived length] of $`G`.</li>

<li> If $`G` is simple we write "Simple".

 <li> For non-simple, non-solvable groups we write "Non-solvable - $`n`", where $`n` is the number of Jordan factors of $`G`.</li>
</ul>

Tau Ceti Review: [`Group.nilpotencyClass`](https://taucetiproject.org/review/#/d/Group.nilpotencyClass).

Depends on: {uses "group"}[] {uses "group.abelian"}[] {uses "group.cyclic"}[] {uses "group.derived_series"}[] {uses "group.nilpotent"}[] {uses "group.solvable"}[]
:::

:::definition "group.under_subgroup" (lean := "Subgroup, CovBy")
*Under-subgroup.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/group.under_subgroup))

If $`H \subseteq G` is a {bpref "group.subgroup"}[subgroup], an *under-subgroup* is a subgroup $`K \subseteq G` with $`K \subseteq H`.  A *maximal under-subgroup* is an under-subgroup $`K \ne H` that is maximal with respect to inclusion.

Tau Ceti Review: [`Subgroup`](https://taucetiproject.org/review/#/d/Subgroup), [`CovBy`](https://taucetiproject.org/review/#/d/CovBy).

Depends on: {uses "group.subgroup"}[]
:::

:::definition "group.unitary" (lean := "Matrix.generalUnitaryGroup, Matrix.specialUnitaryGroupFq, Matrix.projectiveGeneralUnitaryGroup, Matrix.projectiveSpecialUnitaryGroup, Matrix.center_generalUnitaryGroup, Matrix.center_specialUnitaryGroupFq")
*Unitary group.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/group.unitary))

The *(general) unitary group* $`\GU(n, q)` is the group of $`n \times n` unitary matrices with entries in the {bpref "ring.field"}[field] $`\F_{q^2}` (the finite field with $`q^2` elements).  Here, a matrix is \*unitary\* if the inverse of $`M` equals the conjugate transpose of $`M`.

For matrices $`M` over the finite field $`\F_{q^2}`, the \*conjugate\* of $`M` is defined as the matrix obtained by applying the map $`x \mapsto x^q` (i.e. the $`r`-th power of the Frobenius automorphism, where $`q = p^r`) to each entry of $`M`.

The *projective (general) unitary group* $`\PGU(n, q)` is the {bpref "group.quotient"}[quotient] of $`\GU(n, q)` by the scalar matrices in $`\GU(n, q)` (equivalently, $`\PGU(n, q)` is the quotient of $`\GU(n, q)` by its {bpref "group.center"}[center]).

The *special unitary group* $`\SU(n, q)` is the {bpref "group.subgroup"}[subgroup] of $`\GU(n, q)` consisting of those matrices with determinant 1.

The *projective special unitary group* $`\PSU(n, q)` is the quotient of $`\SU(n, q)` by the scalar matrices in $`\SU(n, q)` (equivalently, $`\PSU(n, q)` is the quotient of $`\SU(n, q)` by its center).

(see \[[MR:0827219](https://www.ams.org/mathscinet-getitem?mr=0827219)\], page x)

Depends on: {uses "group.center"}[] {uses "group.quotient"}[] {uses "group.subgroup"}[] {uses "ring.field"}[]
:::

:::definition "group.upper_central_series" (lean := "Subgroup.upperCentralSeries, Subgroup.upperCentralSeriesStep, Group.IsNilpotent, Subgroup.instCharacteristicUpperCentralSeries")
*Upper central series of a group.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/group.upper_central_series))

If $`G` is a {bpref "group"}[group], then its *upper central series* is a {bpref "group.normal_series"}[normal series] of subgroups

$$`\langle e\rangle = Z_0(G) \unlhd Z_1(G) \unlhd Z_2(G) \unlhd \cdots`

where $`Z_0(G)=\langle e\rangle` and $`Z_i(G)/Z_{i-1}(G)` is the {bpref "group.center"}[center] of $`G/Z_{i-1}(G)`, i.e., $`Z_i(G)` is the inverse image of the center of $`G/Z_{i-1}(G)`.

Each of the subgroups $`Z_i(G)` is characteristic.  The group is {bpref "group.nilpotent"}[nilpotent] if and only if $`Z_i(G)=G` for some $`i`.

Tau Ceti Review: [`Subgroup.upperCentralSeriesStep`](https://taucetiproject.org/review/#/d/Subgroup.upperCentralSeriesStep), [`Group.IsNilpotent`](https://taucetiproject.org/review/#/d/Group.IsNilpotent).

Depends on: {uses "group"}[] {uses "group.center"}[] {uses "group.nilpotent"}[] {uses "group.normal_series"}[]
:::

:::definition "group.weight_function" (lean := "Group.IsWeightFunction, Group.IsWeightFunction.apply_conj_pow")
*Weight function.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/group.weight_function))

Let $`G` be a finite group. A *weight function* on $`G` is a function $`w:G \to \R_{\geq 0}` such that:

1. $`w(g) = 0` if and only if $`g` equals the identity element of $`G`.
2. $`w(h g h^{-1}) = w(g)` for all $`g,h \in G`, i.e. $`w` is invariant under conjugacy.
3. $`w(g^n) = w(g)` for all $`g \in G` and all natural numbers $`n` with $`n \nmid \#G`, i.e. $`w` is invariant under invertible powering.

Any weight function takes constant value on each {bpref "group.division"}[rational conjugacy class] of $`G`.

Depends on: {uses "group.division"}[]
:::

:::definition "group.weyl_group" (lean := "Subgroup.weylGroup, Subgroup.weylGroupToMulAut, TauCeti.Lie.IsMaximalTorus.weylGroupEquiv, Subgroup.weylGroupToMulAut_injective, Subgroup.mem_range_weylGroupToMulAut_iff, TauCeti.Lie.exists_isMaximalTorus, TauCeti.Lie.IsMaximalTorus.setOfPred_isMaximalTorus_eq, TauCeti.Lie.IsMaximalTorus.centralizer_eq, TauCeti.Lie.IsMaximalTorus.finiteIndex_subgroupOf_normalizer, TauCeti.Lie.IsMaximalTorus.nonempty_weylGroup_mulEquiv, TauCeti.Lie.IsMaximalTorus.finite_weylGroup")
*Weyl group.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/group.weyl_group))

The *Weyl group* associated to a {bpref "group.subgroup"}[subgroup] $`H \subseteq G` is the quotient $`W = N_G(H) / Z_G(H)` of the {bpref "group.subgroup.normalizer"}[normalizer] of $`H` by the {bpref "group.centralizer"}[centralizer] of $`H`.  The terminology is taken from the theory of Lie groups, where there is a unique conjugacy class of maximal tori in a Lie group $`G` and if $`T` is any such maximal torus then $`Z_G(T) = T` has finite {bpref "group.subgroup.index"}[index] in $`N_G(T)`.  In that context we may thus speak of the Weyl group of $`G`.

When $`G` is an abstract group, we must specify $`H` as well, and the Weyl group naturally embeds into the {bpref "group.automorphism"}[automorphism] group $`\Aut(H)` and gives the subset of automorphisms of $`H` that are induced by conjugation within $`G`.

Depends on: {uses "group.automorphism"}[] {uses "group.centralizer"}[] {uses "group.subgroup"}[] {uses "group.subgroup.index"}[] {uses "group.subgroup.normalizer"}[]
:::

:::definition "group.wreath_product" (lean := "TauCeti.PermSubgroupWreathProduct, TauCeti.PermutationWreathProduct, SemidirectProduct, mulAutArrow, MulAction.IsPretransitive")
*Wreath product.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/group.wreath_product))

If $`S\leq S_n` and $`H` are {bpref "group"}[groups], the *wreath product* of $`H` and $`S` is the {bpref "group.semidirect_product"}[semidirect product]
$$`H \wr S = H^n \rtimes S`

where $`S` acts on $`H^n` via $`S\subseteq S_n`, permuting the $`n` copies of $`H`.

If $`S` is a transitive subgroup of $`S_n`, we say that the wreath product is *transitive*.

Tau Ceti Review: [`TauCeti.PermSubgroupWreathProduct`](https://taucetiproject.org/review/#/d/TauCeti.PermSubgroupWreathProduct), [`TauCeti.PermutationWreathProduct`](https://taucetiproject.org/review/#/d/TauCeti.PermutationWreathProduct), [`SemidirectProduct`](https://taucetiproject.org/review/#/d/SemidirectProduct), [`mulAutArrow`](https://taucetiproject.org/review/#/d/mulAutArrow), [`MulAction.IsPretransitive`](https://taucetiproject.org/review/#/d/MulAction.IsPretransitive).

Depends on: {uses "group"}[] {uses "group.semidirect_product"}[]
:::

:::definition "group.z_group" (lean := "IsZGroup, IsZGroup.isMetacyclic, IsZGroup.isSupersolvable, IsZGroup.isMGroup, DihedralGroup.isZGroup_three, DihedralGroup.not_isCyclic_three, not_forall_isCyclic_of_isZGroup")
*Z-group.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/group.z_group))

A *Z-group* is a (finite) group all of whose Sylow subgroups are {bpref "group.cyclic"}[cyclic]. Such groups are {bpref "group.metacyclic"}[metacyclic], {bpref "group.supersolvable"}[supersolvable] and {bpref "group.monomial"}[monomial].

Every cyclic group is a Z-group, but the converse does not hold, as shown by [these examples](https://beta.lmfdb.org/Groups/Abstract/?Zgroup=yes&cyclic=no).

Depends on: {uses "group.cyclic"}[] {uses "group.monomial"}[] {uses "group.supersolvable"}[]
:::

:::definition "portrait.groups.abstract" (lean := "ConjClasses, ConjClasses.elementOrder, IsConj.orderOf_eq, ConjClasses.orderOf_eq_elementOrder, ConjClasses.odd_elementOrder_div_two_pow, Nat.ordProj_mul_ordCompl_eq_self, ConjClasses.elementOrder_eq_one_iff")
*Explanation of pictures for abstract groups.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/portrait.groups.abstract))

Pictures for abstract groups consist of several disks arranged in concentric circles. The size, position, and brightness each encode information about the group.

*Quick summary ##*

- Each disk corresponds to a conjugacy class.

- Conjugacy classes with more elements are larger than those with fewer elements.

- Disks are arranged according to the number of prime divisors of the order of elements in the conjugacy class. The identity is in the center.

- Darker disks of the same hue typically have orders that are more divisible by $`2` than brighter disks with the same hue.

*In more detail ##*

Each disk corresponds to a {bpref "group.conjugacy_class"}[conjugacy class] in the group. The area of the disk is directly proportional to the number of elements in the corresponding conjugacy class. All elements in the conjugacy class have the same {bpref "group.element_order"}[order] $`o`, which we use to determine both the color of the disk and the location of the disk.

For the color, write the common order of a given conjugacy class as $`o = 2^A \times (\mathrm{odd})`, where $`A = v_2(o)`. Typically, larger $`A` corresponds to darker colors in the hue-saturation-brightness color model. The odd part $`\mathrm{odd}` determines the hue, chosen in a way that is aesthetically pleasing.

The position of each disk is determined by the number of prime divisors (counted with multiplicity) of the order. The identity element is in the center. An annulus around the identity contains all disks with order consisting of exactly $`1` prime. Within each annulus, disks are placed to fit nicely. There is usually a small gap between adjacent annuli.

*Implementation ##*

The algorithm to visualize abstract groups was designed and implemented by David Roe.

Tau Ceti Review: [`ConjClasses`](https://taucetiproject.org/review/#/d/ConjClasses), [`Nat.ordProj_mul_ordCompl_eq_self`](https://taucetiproject.org/review/#/d/Nat.ordProj_mul_ordCompl_eq_self).

Depends on: {uses "group.conjugacy_class"}[] {uses "group.element_order"}[]
:::
