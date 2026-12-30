import Verso
import VersoManual
import VersoBlueprint
import LeanBridgeBlueprint.Prelude

open Verso.Genre
open Verso.Genre.Manual
open Informal

#doc (Manual) "Higher genus families" =>

This section lists the LMFDB definitions in the category `curve`. Each definition links back to its LMFDB knowl. It also lists the knowls about the LMFDB's data on this subject that have mathematical content, from the categories `dq` and `rcs`.

:::definition "curve.highergenus.aut.braid_equivalence" (lean := "Hurwitz.braidOperation, Hurwitz.braidOperationGroup, Hurwitz.braidEquivalence, Hurwitz.prod_ofFn_of_mem_braidOperationGroup, Hurwitz.closure_range_of_mem_braidOperationGroup, Hurwitz.isConj_braidOperation_swap, Hurwitz.exists_perm_isConj_of_braidEquivalence, Hurwitz.prod_ofFn_eq_of_braidEquivalence")
*Braid Equivalence.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/curve.highergenus.aut.braid_equivalence))

Given a group $`G`, the *braid operations* on an $`n`-tuples of elements in $`G` are the maps

$$`Q_i: (g_1, \ldots, g_{i-1}, g_i, g_{i+1}, \ldots, g_n) \to (g_1, \ldots g_{i-1}, g_i+1, g_{i+1}^{-1}g_ig_{i+1}, \ldots, g_n)`

and their inverses, for $`1 \leq i \leq n-1`.  These operations generate an action on {bpref "curve.highergenus.aut.generatingvector"}[generating vectors] of one {bpref "curve.highergenus.aut.refinedpassport"}[refined passport].

Two generating vectors from the same refined passport are considered  *braid equivalent* if they are in the same orbit under this action.

Depends on: {uses "curve.highergenus.aut.generatingvector"}[] {uses "curve.highergenus.aut.refinedpassport"}[]
:::

:::definition "curve.highergenus.aut.branchpoints" (lean := "MulAction.branchPoints, MulAction.quotientChartedSpace, MulAction.quotientFiniteHolomorphicMap, TauCeti.Diff, MulAction.isManifold_quotientChartedSpace, MulAction.t2Space_quotient, MulAction.maximalAtlas_eq_atlas_quotientChartedSpace, MulAction.eventually_ncard_preimage_quotientMk, MulAction.branchValues_quotientFiniteHolomorphicMap, MulAction.mk_mem_branchPoints_iff, MulAction.finite_branchPoints, MulAction.finite_branchPoints_of_subgroup")
*Branch Points.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/curve.highergenus.aut.branchpoints))

If $`G` is a finite group of automorphisms acting on a {bpref "ag.riemann_surface"}[Riemann surface] $`X`, and $`\phi\colon X\to X/G` is the natural projection to the quotient $`X/G` (the compact Riemann surface whose points are the $`G`-orbits of $`X`), then all but finitely many fibers of the map $`\phi` have cardinality $`d:=|G|`.

The points $`P` of $`X/G` whose fibers $`\phi^{-1}(P)` have cardinality strictly less than $`d` are called *branch points*.

Tau Ceti Review: [`TauCeti.Diff`](https://taucetiproject.org/review/#/d/TauCeti.Diff).

Depends on: {uses "ag.riemann_surface"}[]
:::

:::definition "curve.highergenus.aut.characters"
*Automorphism group characters.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/curve.highergenus.aut.characters))

If $`G` is a {bpref "curve.highergenus.aut.group_action"}[group acting on a curve] $`X/\C` of {bpref "ag.curve.genus"}[genus] $`g`, the induced action of $`G` on the $`g`-dimensional $`\C`-vector space of holomorphic differentials of $`X` gives rise to a representation of $`G`.  The {bpref "curve.highergenus.aut.groupalgebradecomp"}[group algebra decomposition] of the {bpref "ag.jacobian"}[Jacobian] of $`X` into a product $`A_1^{e_1}\times \cdots\times A_r^{e_r}` of powers of $`r` abelian varieties gives rise to $`r` {bpref "group.representation.irrep"}[irreducible subrepresentations] of $`G`, each of which has an {bpref "group.representation.character"}[associated character].

The character of each of these representations is identified by its index in the {bpref "group.complex_character_table"}[character table] for $`G` as listed by Magma (which may differ from GAP).

*Partially formalised*: the Work tracker says what is missing. Declarations (LeanBridge · Tau Ceti): `LeanBridge.regularDifferentialRepresentation`, `LeanBridge.regularDifferentialCharacter`, `LeanBridge.regularDifferentialCharacter_one`, `TauCeti.irreducibleCharacters`.

Tau Ceti Review: [`TauCeti.irreducibleCharacters`](https://taucetiproject.org/review/#/d/TauCeti.irreducibleCharacters).

Depends on: {uses "ag.curve.genus"}[] {uses "ag.jacobian"}[] {uses "curve.highergenus.aut.group_action"}[] {uses "curve.highergenus.aut.groupalgebradecomp"}[] {uses "group.complex_character_table"}[] {uses "group.representation.character"}[] {uses "group.representation.irrep"}[]
:::

:::definition "curve.highergenus.aut.conjugacyclasses"
*Conjugacy classes.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/curve.highergenus.aut.conjugacyclasses))

Conjugacy classes in a group of automorphisms are identified by their index in the list of conjugacy clases returned by Magma.

For example, the unique conjugacy class in the group $`SL(2,3)` that contains elements of order 4 appears as the 5th conjugacy class in the list of conjugacy classes for this group and is identified by the ordinal $`5`. Information about this conjugacy class, including an explicit representative can be obtained in Magma using either of the commands below:

- "ConjugacyClasses(SL(2,3))\[5\];"

- "ConjugacyClasses(SmallGroup(24,3))\[5\];"

Here $`[24,3]` is the {bpref "group.small_group_label"}[group identifier] for the group $`SL(2,3)`.

*Partially formalised*: the Work tracker says what is missing. Declarations (Mathlib · LeanBridge): `ConjClasses`, `ConjClasses.mk`, `ConjClasses.elementOrder`.

Tau Ceti Review: [`ConjClasses`](https://taucetiproject.org/review/#/d/ConjClasses), [`ConjClasses.mk`](https://taucetiproject.org/review/#/d/ConjClasses.mk).

Depends on: {uses "group.small_group_label"}[]
:::

:::definition "curve.highergenus.aut.dimension"
*Dimension of a family of curves.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/curve.highergenus.aut.dimension))

Given a group of automorphisms $`G` acting on a curve $`X/\C` of genus $`g`, with {bpref "curve.highergenus.aut.signature"}[signature] $`[g_0;m_1, \ldots, m_r]`, the *dimension* of the family of curves with this signature is $`3g_0+r-3`, where $`r` is the number of {bpref "curve.highergenus.aut.branchpoints"}[branch points] of the map $`X \to X/G` and $`g_0` is the {bpref "curve.highergenus.aut.quotientgenus"}[quotient genus].

*Partially formalised*: the Work tracker says what is missing. Declarations (LeanBridge): `MulAction.signatureDimension`, `MulAction.quotientSignature`, `MulAction.signatureDimension_quotientSignature`.

Depends on: {uses "curve.highergenus.aut.branchpoints"}[] {uses "curve.highergenus.aut.quotientgenus"}[] {uses "curve.highergenus.aut.signature"}[]
:::

:::definition "curve.highergenus.aut.full" (lean := "TauCeti.Diff, MonoidHom.range, MonoidHom.range_eq_top")
*Full group of automorphisms.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/curve.highergenus.aut.full))

A group of automorphisms $`G` acting on a curve $`X` is necessarily a subgroup of the {bpref "g2c.aut_grp"}[automorphism group] $`\Aut(X)`, but need not equal $`\Aut(X)`.  When $`G=\Aut(X)` we say that $`G` is the *full group of automorphisms*.

Tau Ceti Review: [`TauCeti.Diff`](https://taucetiproject.org/review/#/d/TauCeti.Diff), [`MonoidHom.range`](https://taucetiproject.org/review/#/d/MonoidHom.range), [`MonoidHom.range_eq_top`](https://taucetiproject.org/review/#/d/MonoidHom.range_eq_top).

Depends on: {uses "g2c.aut_grp"}[]
:::

:::definition "curve.highergenus.aut.generatingvector"
*Generating Vector.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/curve.highergenus.aut.generatingvector))

The *generating vector* of a group of automorphisms $`G` acting on a compact {bpref "ag.riemann_surface"}[Riemann surface] $`X` is a list of generators for the {bpref "curve.highergenus.aut.monodromy"}[monodromy group] of $`G` obtained by taking the image of the {bpref "curve.highergenus.aut.generators"}[standard generators] for $`\pi_1(Y-B,y_0)` under the image of the map $`\rho\colon \pi_1(Y-B,y_0)\to S_d` used to define the monodromy group, where $`B` is the set of {bpref "curve.highergenus.aut.branchpoints"}[branch points] of the projection $`\phi\colon X\to Y=X/G`, and $`y_0` is any point on $`Y` that is not in $`B`.

*Partially formalised*: the Work tracker says what is missing. Declarations (LeanBridge): `MulAction.IsGeneratingVector`, `MulAction.IsGeneratingVector.closure_range`.

Depends on: {uses "ag.riemann_surface"}[] {uses "curve.highergenus.aut.branchpoints"}[] {uses "curve.highergenus.aut.generators"}[] {uses "curve.highergenus.aut.monodromy"}[]
:::

:::definition "curve.highergenus.aut.generators"
*Standard generators.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/curve.highergenus.aut.generators))

Let $`Y` be a compact {bpref "ag.riemann_surface"}[Riemann surface] of genus $`0`, let $`B` be a finite set of points in $`Y`, and let $`y_0` be a point in $`Y` that is not in $`B`.

*Standard generators* for the fundamental group $`\pi_1(Y - B, y_0)` are obtained by taking the homotopy classes of loops indexed by $`b\in B` that  start at $`y_0` and
make a counterclockwise loop about $`b` containing no other elements of
$`B`.  This construction associates a generator to each element of $`B` (there will typically be relations among these generators).

*Partially formalised*: the Work tracker says what is missing. Declarations (LeanBridge): `TauCeti.RiemannSurface.IsStandardGeneratingSystem`, `TauCeti.RiemannSurface.IsStandardGenerator`, `TauCeti.RiemannSurface.IsolatingDisc`, `TauCeti.RiemannSurface.IsolatingDisc.loop`, `LeanBridge.RiemannSurface.standardPresentation`, `LeanBridge.RiemannSurface.exists_isStandardGeneratingSystem`, `LeanBridge.RiemannSurface.not_injective_lift`, `TauCeti.RiemannSurface.exists_isStandardGenerator`.

Depends on: {uses "ag.riemann_surface"}[]
:::

:::definition "curve.highergenus.aut.group_action"
*A group acting on a compact Riemann Surface.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/curve.highergenus.aut.group_action))

A *group $`G` acts on a compact Riemann surface $`X`* if there is an injective homomorphism from $`G` to the {bpref "g2c.aut_grp"}[group of automorphisms] of $`X`, i.e. a homomorphism $`\phi: G \hookrightarrow \mathrm{Aut}(X)`.

Equivalently, a group $`G` acts on $`X` if there is a {bpref "group.fuchsian"}[Fuchsian group] $`\Gamma` and a surjective homomorphism $`\eta: \Gamma \to G` with $`\ker( \eta)` isomorphic to the fundamental group of $`X`.

*Partially formalised*: the Work tracker says what is missing. Declarations (Tau Ceti): `TauCeti.Diff`.

Tau Ceti Review: [`TauCeti.Diff`](https://taucetiproject.org/review/#/d/TauCeti.Diff).

Depends on: {uses "g2c.aut_grp"}[] {uses "group.fuchsian"}[]
:::

:::definition "curve.highergenus.aut.groupalgebradecomp"
*Group algebra decomposition of Jacobian varieties.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/curve.highergenus.aut.groupalgebradecomp))

Given a curve $`X`, the group action of the {bpref "g2c.aut_grp"}[automorphism group]  $`G=`Aut$`(X)` on $`X` may allow one to decompose its {bpref "ag.jacobian"}[Jacobian] $`J` as a product of abelian varieties of lower dimension. Idempotent relations in the group ring $`\mathbb{Q}[G]` correspond, via  a  natural map of  $`\mathbb{Q}`-algebras $`\rho:  \mathbb{Q}[G] \to \text{End}(J) \otimes_{\mathbb{Z}} \mathbb{Q}`, to
factorizations of the Jacobian variety into abelian varieties that are the images of the Jacobian under the {bpref "ag.endomorphism_ring"}[endomorphisms] determined by those idempotents. The dimensions of the factors in this *group algebra decomposition* are computed as inner products of certain characters of $`G` (and are thus canonical).

Note: factors in the group algebra decomposition need not be simple (it may be possible to decompose them further), and factors of the same dimension may be {bpref "av.isogeny"}[isogenous].

For further details see [the source of the automorphisms of curves data](http://www.lmfdb.org//HigherGenus/C/Aut/Source).

Depends on: {uses "ag.endomorphism_ring"}[] {uses "av.isogeny"}[] {uses "ag.jacobian"}[] {uses "g2c.aut_grp"}[]
:::

:::definition "curve.highergenus.aut.monodromy" (lean := "MulAction.monodromyGroup, MulAction.isCoveringMap_unbranchedProjection, MulAction.card_fiber_unbranchedProjection, MulAction.isPretransitive_monodromyGroup_of_mdifferentiable, MulAction.monodromyGroup_eq_map_permCongrHom, MulAction.exists_monodromyGroup_eq_map_permCongrHom")
*Monodromy Group.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/curve.highergenus.aut.monodromy))

Let $`G` be a group of automorphisms acting on a compact {bpref "ag.riemann_surface"}[Riemann surface] $`X` of genus $`g\ge 2`, let $`\phi` be the natural projection from $`X` to the quotient $`Y:=X/G`, let $`\mathcal B=\{y_1,\ldots,y_r\}` be the {bpref "curve.highergenus.aut.branchpoints"}[branch points] of $`\phi`, and let us fix a base point $`y_0 \in Y-\mathcal{B}`. The fiber $`\phi^{-1}(y_0)` consists of $`d:=|G|` points, say
$`\phi^{-1}(y_0)=:\{x_1, \ldots, x_d\} \subset X`.

Consider an element $`\gamma` of the fundamental group $`\pi_1(Y-\mathcal{B},y_0)` (homotopy classes of loops in $`Y-\mathcal{B}` with base point $`y_0`).
For each $`x_i\in \phi^{-1}(y_0),` the loop $`\gamma` lifts to a path in $`X`  which starts at $`x_i` and ends at some $`x_j \in \phi^{-1}(y_0)` uniquely determined by $`\gamma`.
This defines a permutation $`\sigma_{\gamma}` of the set $`\{x_1,\ldots,x_d\}` corresponding to a transitive right action of $`\pi_1(Y-\mathcal{B},y_0)`, and the map $`\gamma\mapsto \sigma_{\gamma}` defines a group homomorphism $`\rho\colon\pi_1(Y-\mathcal{B},y_0) \to S_d`.

The image of $`\rho` is the *(geometric) monodromy group* of $`G`; it is a transitive permutation group of degree $`d` and does not depend on the choice of the base point $`y_0`.

Depends on: {uses "ag.riemann_surface"}[] {uses "curve.highergenus.aut.branchpoints"}[]
:::

:::definition "curve.highergenus.aut.quotientgenus" (lean := "TauCeti.genus, TauCeti.AlgebraicGeometry.RegularProperCurveCat.genus_quotient")
*Quotient genus.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/curve.highergenus.aut.quotientgenus))

For a group of automorphisms $`G` acting on a curve $`X`, the {bpref "ag.curve.genus"}[genus] of the quotient curve $`X/G` is the *quotient genus* of $`G`.

Tau Ceti Review: [`TauCeti.genus`](https://taucetiproject.org/review/#/d/TauCeti.genus).

Depends on: {uses "ag.curve.genus"}[]
:::

:::definition "curve.highergenus.aut.refinedpassport"
*Refined passport.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/curve.highergenus.aut.refinedpassport))

Let $`G` be a group of automorphisms acting on a compact {bpref "ag.riemann_surface"}[Riemann surface] $`X` of genus $`g`,  let  $`(s_1, \ldots, s_n)` be a {bpref "curve.highergenus.aut.generatingvector"}[generating vector] for the action of $`G` on $`X`, and let $`\mathcal{C}=(C_1, \ldots, C_n)` be the corresponding vector of conjugacy classes of $`G`.

The tuple $`(g,G,\mathcal{C})` is called a *refined passport* (some authors say that $`X` is of ramification type $`(g,G,\mathcal{C})`).

*Partially formalised*: the Work tracker says what is missing. Declarations (LeanBridge): `MulAction.refinedPassports`, `MulAction.IsGeneratingTuple`, `RefinedPassport`, `RefinedPassport.ofGeneratingVector`, `RefinedPassport.ofGeneratingVector_eq_ofGeneratingVector_iff`, `MulAction.exists_isGeneratingTuple`, `MulAction.IsGeneratingTuple.ofFn_orderOf`.

Depends on: {uses "ag.riemann_surface"}[] {uses "curve.highergenus.aut.generatingvector"}[]
:::

:::definition "curve.highergenus.aut.signature" (lean := "MulAction.quotientSignature, TauCeti.Signature, MulAction.signaturePeriods, TauCeti.RiemannSurface.IsStandardGenerator, MulAction.h_quotientSignature, MulAction.exists_forall_isStandardGenerator, TauCeti.RiemannSurface.IsStandardGenerator.orderOf_monodromyPerm, MulAction.periods_quotientSignature")
*Signature of a group action on a curve.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/curve.highergenus.aut.signature))

Let $`G` be a group of automorphisms acting on a curve $`X/\C` of genus at least $`2`, let $`g_0` be the {bpref "curve.highergenus.aut.quotientgenus"}[genus of the quotient] $`Y:=X/G`, and let $`B` be the set of {bpref "curve.highergenus.aut.branchpoints"}[branch points] of the projection $`\phi\colon X\to Y`. For each {bpref "curve.highergenus.aut.generators"}[standard generator] for $`\pi_1(Y-B,y_0)` corresponding to the elements of $`B=\{y_1,\ldots,y_r\}` and a fixed pre-image of $`y_0`, there is a lift of that loop to a path in $`X - \phi^{-1}(B)` starting at the particular pre-image of $`y_0`. The lifted path ends at some (possibly different) pre-image of $`y_0`. Varying the particular pre-images of $`y_0` and then recording the end point corresponding to that starting point induces a permutation on those pre-images.

We define $`m_1 \leq m_2 \leq \ldots \leq m_r` to be the orders of the permutations described above, one for each of the $`r` standard generators.

The sequence of integers $`[g_0; m_1, \ldots, m_r]` is the *signature* of the group action.

Depends on: {uses "curve.highergenus.aut.branchpoints"}[] {uses "curve.highergenus.aut.generators"}[] {uses "curve.highergenus.aut.quotientgenus"}[]
:::

:::definition "curve.highergenus.aut.topological_equivalence"
*Topological Equivalence.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/curve.highergenus.aut.topological_equivalence))

Given a group $`G` {bpref "curve.highergenus.aut.group_action"}[acting] on a compact Riemann surface $`X` by the maps $`\phi_1: G \hookrightarrow \mathrm{Aut}(X)` and $`\phi_2: G \hookrightarrow \mathrm{Aut}(X)`, then $`\phi_1` and $`\phi_2` are *topologically equivalent* if there is an automorphism $`\omega` of $`G` and an orientation preserving homeomorphism $`h: X \to X` so that

$$`\phi_2(g)=h \phi_1(\omega(g)) h^{-1} \text{ for all } g \in G.`

Equivalently, if the actions are described as surjective homomorphisms $`\eta_1: \Gamma \to G` and $`\eta_2: \Gamma \to G` from a  {bpref "group.fuchsian"}[Fuchsian group] $`\Gamma` with kernel isomorphic to the fundamental group of $`X`, these actions are *topologically equivalent* if there is an automorphism $`\omega` of $`G`	and a homeomorphism $`h` of the upper half plane $`\mathbb{H}` normalizing $`\Gamma` such that the following diagram commutes.

$$`\begin{matrix}\Gamma & \xrightarrow{\mathit{\eta_1}}& G \\ \Big\downarrow h & & \Big\downarrow \omega  \\ \Gamma & \xrightarrow{\mathit{\eta_2}}& G  \end{matrix}`

*Partially formalised*: the Work tracker says what is missing. Declarations (LeanBridge): `Homeomorph.TopologicallyEquivalent`, `Homeomorph.IsOrientationPreserving`, `Homeomorph.topologicallyEquivalent_refl`.

Depends on: {uses "curve.highergenus.aut.group_action"}[] {uses "group.fuchsian"}[]
:::

:::definition "curve.highergenus.hurwitz_bound" (lean := "TauCeti.card_algEquiv_le_eighty_four_mul_genus_sub_one_of_charZero, TauCeti.finite_algEquiv_of_two_le_genus, MulAction.natCard_le_eighty_four_mul_genus_sub_one, MulAction.natCard_lt_eighty_four_of_genus_eq_two, LeanBridge.infinite_setOfPred_natCard_algEquiv_eq_eighty_four_mul_genus_sub_one, LeanBridge.exists_genus_eq_three_natCard_algEquiv_eq, LeanBridge.exists_genus_eq_seven_natCard_algEquiv_eq, RiemannSurface.genus_meromorphicFunction, LeanBridge.KleinQuartic.isFunctionField, TauCeti.genus_eq_three_of_pow_three_mul_add_pow_three_add_eq_zero, LeanBridge.KleinQuartic.natCard_algEquiv_functionField_eq_eighty_four_mul_genus_sub_one, LeanBridge.KleinQuartic.psl27MulEquivFunctionField")
*Hurwitz bound.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/curve.highergenus.hurwitz_bound))

For any integer $`g > 1`, the automorphism group of any curve of genus $`g` over $`\C` has order at most $`84(g-1)`. This is not best possible for every $`g`, but there do exist infinitely many $`g` for which the bound is achieved; examples include  ($`g=3`) and the  ($`g=7`). See also [Wikipedia](https://en.wikipedia.org/wiki/Hurwitz%27s_automorphisms_theorem).

Tau Ceti Review: [`TauCeti.card_algEquiv_le_eighty_four_mul_genus_sub_one_of_charZero`](https://taucetiproject.org/review/#/d/TauCeti.card_algEquiv_le_eighty_four_mul_genus_sub_one_of_charZero), [`TauCeti.finite_algEquiv_of_two_le_genus`](https://taucetiproject.org/review/#/d/TauCeti.finite_algEquiv_of_two_le_genus).
:::

:::definition "dq.curve.highergenus.aut.label"
*Labeling convention for families of higher genus curves.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/dq.curve.highergenus.aut.label))

Let $`X` be a compact {bpref "ag.riemann_surface"}[Riemann surface] (equivalently, a smooth projective {bpref "ag.curve"}[curve] over $`\C`) of genus $`g`, let $`G` be a group of automorphisms acting on $`X`, and let $`g_0` be the genus of the {bpref "ag.quotient_curve"}[quotient] $`Y:=X/G`.  The natural projection $`X \to Y` is {bpref "curve.highergenus.aut.branchpoints"}[branched]  at $`r` points in $`Y`, and the corresponding {bpref "curve.highergenus.aut.generators"}[generators] of the {bpref "curve.highergenus.aut.monodromy"}[monodromy group] have orders $`m_1`, $`m_2`, $`\ldots`, $`m_r`; the sequence of integers $`[g_0; m_1, \ldots, m_r]` is called the {bpref "curve.highergenus.aut.signature"}[signature] of the  group action.

The label for the family of higher genus curves with a group $`G \simeq` SmallGroup$`(n,d)` acting on it with signature $`[g_0; m_1, \ldots, m_r]` is given as

$$`g.n\text{-}d.g_0.m_1\text{-}m_2\text{-} \cdots \text{-}m_r`

For example, the genus 3 Hurwitz curve with automorphism group PSL$`(2,7) \simeq`SmallGroup$`(168,42)` and signature $`[0;2,3,7]` is labeled:

$$`\text{5.168-42.0.2-3-7}`

There may be several inequivalent actions described by that label, though.  We also distinguish the actions by which conjugacy classes in $`G` the monodromy generators are from, creating passport labels. For our previous example

$$`\text{5.168-42.0.2-3-7.1} \text{ and } \text{5.168-42.0.2-3-7.2}`

represent the two distinct actions of PSL$`(2,7)` as a Hurwitz group on a genus $`3` curve up to {bpref "curve.highergenus.aut.refinedpassport"}[refined passports].

The suffixes $`1` and $`2` are ordinals that are assigned by lexicographically ordering the sequence of {bpref "curve.highergenus.aut.conjugacyclasses"}[conjugacy class identifiers] associated to a refined passport.

In order to explicitly identify elements of $`G` listed in {bpref "curve.highergenus.aut.generatingvector"}[generating vectors] for a given refined passport (and elsewhere), we choose a particular permutation representation of $`G` as a subgroup of $`S_{|G|}`, the symmetric group on $`|G|` elements (this choice depends only on the isomorphism class of $`G` and is the same for all $`G` with the same {bpref "group.small_group_label"}[group identifier]).

*Partially formalised*: the Work tracker says what is missing. Declarations (LeanBridge): `LeanBridge.HurwitzGenusThree.hurwitzPassports`, `MulAction.quotientSignature`, `MulAction.refinedPassports`, `Group.SmallGroupId.toLabel`, `LeanBridge.HurwitzGenusThree.genus_eq_three`, `LeanBridge.HurwitzGenusThree.nonempty_mulEquiv_diff`, `LeanBridge.HurwitzGenusThree.periods_quotientSignature`, `LeanBridge.HurwitzGenusThree.h_quotientSignature`, `LeanBridge.HurwitzGenusThree.ncard_hurwitzPassports`.

Depends on: {uses "ag.curve"}[] {uses "ag.quotient_curve"}[] {uses "ag.riemann_surface"}[] {uses "curve.highergenus.aut.branchpoints"}[] {uses "curve.highergenus.aut.conjugacyclasses"}[] {uses "curve.highergenus.aut.generatingvector"}[] {uses "curve.highergenus.aut.generators"}[] {uses "group.small_group_label"}[] {uses "curve.highergenus.aut.monodromy"}[] {uses "curve.highergenus.aut.refinedpassport"}[] {uses "curve.highergenus.aut.signature"}[]
:::

:::definition "dq.curve.highergenus.aut.source"
*Source of the higher genus curves with automorphisms data.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/dq.curve.highergenus.aut.source))

A paper with a detailed description of the data may be found at \[[www.math.grinnell.edu/~paulhusj/Paulhus-lmfdb.pdf](http://www.math.grinnell.edu/~paulhusj/Paulhus-lmfdb.pdf)\].

*Original Data of Thomas Breuer*

The basis for this data is the work of Thomas Breuer \[[MR:1796706](https://www.ams.org/mathscinet-getitem?mr=1796706)\] to classify all group actions on {bpref "ag.riemann_surface"}[Riemann surfaces].  Breuer wrote code to implement his algorithm, and ran that code in GAP up to genus 48.  Using his data, and a slightly modified version of his code in Magma, given a group and a {bpref "curve.highergenus.aut.signature"}[signature], we compute {bpref "curve.highergenus.aut.generatingvector"}[generating vectors] for each list of conjugacy classes in the group  which correspond to the data in the signature.

*Full Automorphism Groups*

An algorithm written by Jennifer Paulhus, based on work of John F. X. Ries \[[MR:1097170](https://www.ams.org/mathscinet-getitem?mr=1097170)\], then determines whether the action (given as a generating vector) is the full action for that family in the moduli space. If not, the larger group which is the full automorphism group for a generic curve in the family is also computed.  The code may be found at \[[github.com/jenpaulhus/group-actions-RS](http://github.com/jenpaulhus/group-actions-RS)\].

*Additional Data*

*{bpref "ag.jacobian"}[Jacobian variety] decomposition* These decompositions, using the group action, are based on work described in \[[MR:2403651](https://www.ams.org/mathscinet-getitem?mr=2403651)\], and code found at \[[github.com/jenpaulhus/decompose-jacobians](http://github.com/jenpaulhus/decompose-jacobians)\]. The factors are notated with either an $`E` for an elliptic curve, or an $`A_d` for an abelian variety of dimension $`d`.

*Corresponding Character(s)* This entry is a list of positive integers (one for each factor in the {bpref "ag.jacobian"}[Jacobian variety] decomposition) enumerating  irreducible $`\mathbb{C}`-characters from the character table of the group (as listed in Magma).   Each factor in the Jacobian variety decomposition corresponds to a particular irreducible $`\mathbb{Q}`-character of the group, so these numbers each represent an irreducible $`\mathbb{C}`-character whose Galois orbit is the corresponding $`\mathbb{Q}`-character for that factor. A word of caution: the numbers in Magma may vary depending on how the group is represented.  The numbers in this entry are for the permutation group generated by the listed {bpref "curve.highergenus.aut.generatingvector"}[generating vectors].

*Dimension of the corresponding  {bpref "ag.shimura_variety"}[Shimura variety]* For their paper \[[MR:3455876](https://www.ams.org/mathscinet-getitem?mr=3455876)\],  Paola Frediani, Alessandro Ghigi, and Matteo Penegini wrote code which computes this dimension.  That code may be found at \[[www.dima.unige.it/~penegini/publications/PossGruppigFix\_v2Hwr.m](http://www.dima.unige.it/~penegini/publications/PossGruppigFix_v2Hwr.m)\].

*Hyperelliptic or Cyclic Trigonal Curves* Whether an action defines a hyperelliptic curve or a cyclic trigonal curve is determined using code written by David Swinarski \[[faculty.fordham.edu/dswinarski/RiemannSurfaceAutomorphisms/](http://faculty.fordham.edu/dswinarski/RiemannSurfaceAutomorphisms/)\] which is described in his paper \[[arXiv:1607.04778](https://arxiv.org/abs/1607.04778)\].

*Equations* Equations of hyperelliptic curves are from \[[MR:2035219](https://www.ams.org/mathscinet-getitem?mr=2035219)\].  Equations for all genus 3 curves with automorphisms come from \[[MR:1954371](https://www.ams.org/mathscinet-getitem?mr=1954371)\].  And equations for curves with large automorphisms (i.e. greater than 4(g-1) ) are found in \[[faculty.fordham.edu/dswinarski/RiemannSurfaceAutomorphisms/](http://faculty.fordham.edu/dswinarski/RiemannSurfaceAutomorphisms/)\].

*Partially formalised*: the Work tracker says what is missing. Declarations (LeanBridge): `FDRep.rationalCharacter`, `TauCeti.AlgebraicGeometry.AbelianVariety.IsJacobian`.

Depends on: {uses "ag.jacobian"}[] {uses "ag.riemann_surface"}[] {uses "ag.shimura_variety"}[] {uses "curve.highergenus.aut.generatingvector"}[] {uses "curve.highergenus.aut.signature"}[]
:::

:::definition "rcs.source.curve.highergenus.aut"
*Source of higher genus curves with automorphisms data.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/rcs.source.curve.highergenus.aut))

A paper with a detailed description of the data is cited at the bottom of the page and may be found \[[here](https://jenpaulhus.com/research/Paulhus-lmfdb2022.pdf)\].

*Original Data of Thomas Breuer*

The basis for this data is the work of Thomas Breuer \[[MR:1796706](https://www.ams.org/mathscinet-getitem?mr=1796706)\] to classify all group actions on {bpref "ag.riemann_surface"}[Riemann surfaces].  Breuer wrote code to implement his algorithm, and ran that code in GAP up to genus 48.  Using his data, and a slightly modified version of his code in Magma, given a group and a {bpref "curve.highergenus.aut.signature"}[signature], we compute {bpref "curve.highergenus.aut.generatingvector"}[generating vectors] for each list of conjugacy classes in the group  which correspond to the data in the signature.

*Full Automorphism Groups*

An algorithm written by Jennifer Paulhus, based on work of John F. X. Ries \[[MR:1097170](https://www.ams.org/mathscinet-getitem?mr=1097170)\], then determines whether the action (given as a generating vector) is the full action for that family in the moduli space. If not, the larger group which is the full automorphism group for a generic curve in the family is also computed.  The code may be found at \[[github.com/jenpaulhus/group-actions-RS](http://github.com/jenpaulhus/group-actions-RS)\].

*Additional Data*

*{bpref "ag.jacobian"}[Jacobian variety] decomposition* These decompositions, using the group action, are based on work described in \[[MR:2403651](https://www.ams.org/mathscinet-getitem?mr=2403651), [arXiv:math/0312284](https://arxiv.org/abs/math/0312284)\], and code found at \[[github.com/jenpaulhus/decompose-jacobians](http://github.com/jenpaulhus/decompose-jacobians)\]. The factors are notated with either an $`E` for an elliptic curve, or an $`A_d` for an abelian variety of dimension $`d`.

*Corresponding Character(s)* This entry is a list of positive integers (one for each factor in the {bpref "ag.jacobian"}[Jacobian variety] decomposition) enumerating  irreducible $`\mathbb{C}`-characters from the character table of the group (as listed in Magma).   Each factor in the Jacobian variety decomposition corresponds to a particular irreducible $`\mathbb{Q}`-character of the group, so these numbers each represent an irreducible $`\mathbb{C}`-character whose Galois orbit is the corresponding $`\mathbb{Q}`-character for that factor. A word of caution: the numbers in Magma may vary depending on how the group is represented.  The numbers in this entry are for the permutation group generated by the listed {bpref "curve.highergenus.aut.generatingvector"}[generating vectors].

*Dimension of the corresponding  {bpref "ag.shimura_variety"}[Shimura variety]* For their paper \[[MR:3455876](https://www.ams.org/mathscinet-getitem?mr=3455876)\],  Paola Frediani, Alessandro Ghigi, and Matteo Penegini wrote code which computes this dimension.  That code may be found at \[[www.dima.unige.it/~penegini/publications/PossGruppigFix\_v2Hwr.m](http://www.dima.unige.it/~penegini/publications/PossGruppigFix_v2Hwr.m)\].

*Hyperelliptic or Cyclic Trigonal Curves* Whether an action defines a hyperelliptic curve or a cyclic trigonal curve is determined using code written by David Swinarski \[[faculty.fordham.edu/dswinarski/RiemannSurfaceAutomorphisms/](http://faculty.fordham.edu/dswinarski/RiemannSurfaceAutomorphisms/)\] which is described in his paper \[[arXiv:1607.04778](https://arxiv.org/abs/1607.04778)\].

*Equations* Equations of hyperelliptic curves are from \[[MR:2035219](https://www.ams.org/mathscinet-getitem?mr=2035219)\].  Equations for all genus 3 curves with automorphisms come from \[[MR:1954371](https://www.ams.org/mathscinet-getitem?mr=1954371)\].  And equations for curves with large automorphisms (i.e. greater than 4(g-1) ) are found in \[[faculty.fordham.edu/dswinarski/RiemannSurfaceAutomorphisms/](http://faculty.fordham.edu/dswinarski/RiemannSurfaceAutomorphisms/)\].

*Partially formalised*: the Work tracker says what is missing. Declarations (LeanBridge): `FDRep.rationalCharacter`, `TauCeti.AlgebraicGeometry.AbelianVariety.IsJacobian`.

Depends on: {uses "ag.jacobian"}[] {uses "ag.riemann_surface"}[] {uses "ag.shimura_variety"}[] {uses "curve.highergenus.aut.generatingvector"}[] {uses "curve.highergenus.aut.signature"}[]
:::
