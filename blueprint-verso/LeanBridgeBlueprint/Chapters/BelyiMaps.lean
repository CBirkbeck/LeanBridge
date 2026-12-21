import Verso
import VersoManual
import VersoBlueprint
import LeanBridgeBlueprint.Prelude

open Verso.Genre
open Verso.Genre.Manual
open Informal

#doc (Manual) "Belyi maps" =>

This section lists the LMFDB definitions in the category `belyi`. Each definition links back to its LMFDB knowl. It also lists the knowl about the LMFDB's data on this subject that has mathematical content, from the category `rcs`.

:::definition "belyi.abc"
*abc triple for Belyi maps.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/belyi.abc))

The *$`(a,b,c)` triple* for a Belyi map is obtained by taking the orders of the elements in the corresponding {bpref "belyi.permutation_triple"}[transitive permutation triple].

*Partially formalised*: the Work tracker says what is missing. Declarations (LeanBridge · Tau Ceti): `TauCeti.AlgebraicBelyiPair.IsoClass.orderTriple`, `TauCeti.AlgebraicBelyiPair.IsoClass.IsMonodromyTriple`, `TauCeti.PermutationTriple.orderTriple`, `TauCeti.AlgebraicBelyiPair.IsoClass.IsMonodromyTriple.orderTriple_eq`, `TauCeti.AlgebraicBelyiPair.IsoClass.exists_isMonodromyTriple`, `TauCeti.AlgebraicBelyiPair.IsoClass.IsMonodromyTriple.equivalent`, `TauCeti.AlgebraicBelyiPair.IsoClass.IsMonodromyTriple.exists_analytic`, `TauCeti.AlgebraicBelyiPair.IsoClass.orderTriple_eq_lcm_localData`.

Tau Ceti Review: [`TauCeti.PermutationTriple.orderTriple`](https://taucetiproject.org/review/#/d/TauCeti.PermutationTriple.orderTriple).

Depends on: {uses "belyi.permutation_triple"}[]
:::

:::definition "belyi.base_field" (lean := "TauCeti.AlgebraicBelyiPair.IsoClass.IsDefinedOver, TauCeti.AlgebraicBelyiPair.Model, TauCeti.AlgebraicBelyiPair.IsoClass.fieldOfModuli, TauCeti.AlgebraicBelyiPair.IsoClass.IsDefinedOver.fieldOfModuli_le, TauCeti.AlgebraicBelyiPair.IsoClass.exists_finiteDimensional_isDefinedOver, TauCeti.AlgebraicBelyiPair.IsoClass.finiteDimensional_fieldOfModuli")
*Base field of a Belyi map.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/belyi.base_field))

The *base field* of a {bpref "belyi.galmap"}[Belyi map] $`\phi:X\to\mathbb{P}^1` is the field $`X` and $`\phi` are defined over.
(In the database, we take this base field to be the field of moduli whenever possible.)

Depends on: {uses "belyi.galmap"}[]
:::

:::definition "belyi.degree" (lean := "TauCeti.AlgebraicBelyiPair.IsoClass.degree, TauCeti.AlgebraicBelyiPair.IsoClass.degree_mk, TauCeti.IsAlgebraicBelyiPair, TauCeti.AnalyticBelyiPair, TauCeti.RiemannSurface.degree")
*Degree of a Belyi map.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/belyi.degree))

The *degree* of a {bpref "belyi.galmap"}[Belyi map] $`\phi:X\to\mathbb{P}^1` is the degree of $`\phi` as a finite map of curves.

Tau Ceti Review: [`TauCeti.IsAlgebraicBelyiPair`](https://taucetiproject.org/review/#/d/TauCeti.IsAlgebraicBelyiPair).

Depends on: {uses "belyi.galmap"}[]
:::

:::definition "belyi.galmap" (lean := "TauCeti.IsAlgebraicBelyiPair, TauCeti.isAlgebraicBelyiPair_iff, TauCeti.Place.zeroOneInfty, TauCeti.AnalyticBelyiPair")
*Belyi map.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/belyi.galmap))

A *Belyi map* over a field $`K` of characteristic zero is a finite morphism $`\phi\colon X\to\mathbb{P}^1` of (smooth, projective, geometrically irreducible) curves over $`K` that is unramified outside $`\{0,1,\infty\}`.

Tau Ceti Review: [`TauCeti.IsAlgebraicBelyiPair`](https://taucetiproject.org/review/#/d/TauCeti.IsAlgebraicBelyiPair).
:::

:::definition "belyi.genus" (lean := "TauCeti.AlgebraicBelyiPair.IsoClass.genus, TauCeti.AlgebraicBelyiPair.IsoClass.genus_mk, TauCeti.genus, TauCeti.IsAlgebraicBelyiPair")
*Genus of a Belyi map.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/belyi.genus))

The *genus* of a {bpref "belyi.galmap"}[Belyi map] $`\phi:X\to\mathbb{P}^1` is the genus of the source $`X`.

Tau Ceti Review: [`TauCeti.genus`](https://taucetiproject.org/review/#/d/TauCeti.genus), [`TauCeti.IsAlgebraicBelyiPair`](https://taucetiproject.org/review/#/d/TauCeti.IsAlgebraicBelyiPair).

Depends on: {uses "belyi.galmap"}[]
:::

:::definition "belyi.geometry_type"
*Geometry type of a Belyi map.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/belyi.geometry_type))

A {bpref "belyi.galmap"}[Belyi map] corresponds to a finite index subgroup of a {bpref "group.triangle_group"}[triangle group] $`\Delta(a,b,c)`. The *geometry type* of a Belyi map is spherical, Euclidean, or hyperbolic according to $`\frac{1}{a}+\frac{1}{b}+\frac{1}{c}` being $`>1`, $`=1`, or $`<1`, respectively.

*Partially formalised*: the Work tracker says what is missing. Declarations (LeanBridge · Tau Ceti): `TauCeti.AlgebraicBelyiPair.IsoClass.geometryType`, `TauCeti.GeometryType`, `TauCeti.TriangleGroup`, `TauCeti.TriangleGroup.cosetTriple`, `TauCeti.AlgebraicBelyiPair.IsoClass.exists_isMonodromyTriple_cosetTriple`, `TauCeti.AlgebraicBelyiPair.IsoClass.isMonodromyTriple_connectedIsoClassEquiv_symm_mk`, `TauCeti.AlgebraicBelyiPair.IsoClass.IsMonodromyTriple.exists_smul_eq_of_cosetTriple`, `TauCeti.AlgebraicBelyiPair.IsoClass.geometryType_eq_hyperbolic_iff`.

Tau Ceti Review: [`TauCeti.GeometryType`](https://taucetiproject.org/review/#/d/TauCeti.GeometryType), [`TauCeti.TriangleGroup`](https://taucetiproject.org/review/#/d/TauCeti.TriangleGroup).

Depends on: {uses "belyi.galmap"}[] {uses "group.triangle_group"}[]
:::

:::definition "belyi.group"
*Monodromy group of a Belyi map.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/belyi.group))

The *monodromy group* of a Belyi map $`\phi \colon X \to \mathbb{P}^1` of {bpref "belyi.degree"}[degree] $`d` is the transitive subgroup of $`S_d` generated by its associated transitive permutation triple $`\sigma`.  This group is the {bpref "curve.highergenus.aut.monodromy"}[geometric monodromy group] of the branched cover $`\phi`, or equivalently it is the geometric Galois group of the corresponding extension of function fields $`K(X) \supseteq K(\phi) \simeq K(\mathbb{P}^1)`.

*Partially formalised*: the Work tracker says what is missing. Declarations (LeanBridge): `TauCeti.AlgebraicBelyiPair.IsoClass.IsMonodromyGroup`, `TauCeti.AlgebraicBelyiPair.IsoClass.IsMonodromyTriple`, `TauCeti.AlgebraicBelyiPair.IsoClass.connectedIsoClassEquiv`, `TauCeti.AlgebraicBelyiPair.IsoClass.IsMonodromyGroup.isPretransitive`, `TauCeti.AlgebraicBelyiPair.IsoClass.IsMonodromyGroup.isMonodromyGroup_iff`, `TauCeti.AlgebraicBelyiPair.IsoClass.isMonodromyGroup_iff_exists_analytic`, `TauCeti.AlgebraicBelyiPair.IsoClass.isMonodromyGroup_mk_iff`, `TauCeti.AlgebraicBelyiPair.injective_permutationRepresentation_of_isNormalClosure`.

Depends on: {uses "belyi.degree"}[] {uses "curve.highergenus.aut.monodromy"}[]
:::

:::definition "belyi.label"
*Belyi map label.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/belyi.label))

The *label* of a {bpref "belyi.galmap"}[Belyi map] $`\phi` has the form $`d`T$`G`-$`\lambda_0\_{\lambda_1}\_{\lambda_}\infty`-m encoding the following data.

- $`d`T$`G` is the transitive group label of the {bpref "belyi.group"}[monodromy group] of $`\phi`. Here $`d` is the {bpref "belyi.degree"}[degree] of $`\phi`.

- $`\lambda_i` are partitions of $`d` specifying the {bpref "belyi.ramification_type"}[ramification type] of $`\phi`, each written using '.' as a separator between the parts of the partition.

- m is the Galois orbit label, a non-negative integer written in base 26 using the 26 symbols a, b, ..., z.

*Partially formalised*: the Work tracker says what is missing.

Depends on: {uses "belyi.degree"}[] {uses "belyi.galmap"}[] {uses "belyi.group"}[] {uses "belyi.ramification_type"}[]
:::

:::definition "belyi.num_orbits"
*Number of Galois orbits.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/belyi.num_orbits))

A {bpref "belyi.passport"}[passport] decomposes as a disjoint union of $`k` Galois orbits. We denote the number $`k` by *number of Galois orbits*.

*Partially formalised*: the Work tracker says what is missing. Declarations (LeanBridge · Tau Ceti): `TauCeti.AlgebraicBelyiPair.IsoClass.numOrbits`, `TauCeti.AlgebraicBelyiPair.IsoClass.HasPassport`, `TauCeti.AlgebraicBelyiPair.IsoClass.instMulAction`, `TauCeti.AlgebraicBelyiPair.IsoClass.hasPassport_smul_iff`, `TauCeti.AlgebraicBelyiPair.IsoClass.isMonodromyGroup_smul_iff`, `TauCeti.AlgebraicBelyiPair.IsoClass.IsMonodromyTriple.localData_eq`, `TauCeti.AlgebraicBelyiPair.IsoClass.natCard_hasPassport`, `TauCeti.AlgebraicBelyiPair.IsoClass.numOrbits_le_passportSize`.

Depends on: {uses "belyi.passport"}[]
:::

:::definition "belyi.orbit_size" (lean := "TauCeti.AlgebraicBelyiPair.IsoClass.trueOrbitSize, TauCeti.AlgebraicBelyiPair.IsoClass.trueOrbitSize_eq_index, TauCeti.AlgebraicBelyiPair.IsoClass.finite_orbit, TauCeti.AlgebraicBelyiPair.IsoClass.trueOrbitSize_pos, TauCeti.AlgebraicBelyiPair.IsoClass.finrank_fieldOfModuli_eq_trueOrbitSize, TauCeti.AlgebraicBelyiPair.conj")
*Orbit size.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/belyi.orbit_size))

The *orbit size* is the number of isomorphism classes of {bpref "belyi.galmap"}[Belyi maps] contained in a given Galois orbit.

Depends on: {uses "belyi.galmap"}[]
:::

:::definition "belyi.pass_size"
*Passport size of a Belyi map.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/belyi.pass_size))

The number of isomorphism classes of Belyi maps belonging to a given {bpref "belyi.passport"}[passport].

*Partially formalised*: the Work tracker says what is missing. Declarations (LeanBridge · Tau Ceti): `TauCeti.AlgebraicBelyiPair.IsoClass.HasPassport`, `TauCeti.PassportSpec`, `TauCeti.PassportSpec.passportSize`, `TauCeti.AlgebraicBelyiPair.IsoClass.hasPassportEquiv`, `TauCeti.AlgebraicBelyiPair.IsoClass.connectedIsoClassEquiv`, `TauCeti.AlgebraicBelyiPair.IsoClass.natCard_hasPassport`, `TauCeti.AlgebraicBelyiPair.IsoClass.hasPassport_iff`, `TauCeti.AlgebraicBelyiPair.IsoClass.IsMonodromyTriple.hasPassport_iff`.

Tau Ceti Review: [`TauCeti.PassportSpec`](https://taucetiproject.org/review/#/d/TauCeti.PassportSpec), [`TauCeti.PassportSpec.passportSize`](https://taucetiproject.org/review/#/d/TauCeti.PassportSpec.passportSize).

Depends on: {uses "belyi.passport"}[]
:::

:::definition "belyi.passport" (lean := "TauCeti.PassportSpec, TauCeti.PassportSpec.HasPassport, TauCeti.PassportSpec.IsAdmissible")
*Passport.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/belyi.passport))

A *passport* is the data of a transitive subgroup of the symmetric group $`S_d` along with a triple of conjugacy classes $`(C_0, C_1, C_{\infty})` of $`S_d`, (equivalently, a triple of partitions $`(\lambda_0, \lambda_1, \lambda_{\infty})` of $`d`).

Tau Ceti Review: [`TauCeti.PassportSpec`](https://taucetiproject.org/review/#/d/TauCeti.PassportSpec), [`TauCeti.PassportSpec.HasPassport`](https://taucetiproject.org/review/#/d/TauCeti.PassportSpec.HasPassport), [`TauCeti.PassportSpec.IsAdmissible`](https://taucetiproject.org/review/#/d/TauCeti.PassportSpec.IsAdmissible).
:::

:::definition "belyi.permutation_triple" (lean := "TauCeti.ConnectedTriple, TauCeti.PermutationTriple, TauCeti.PermutationTriple.IsConnected, TauCeti.PermutationTriple.equivOppositeConvention")
*Transitive permutation triple.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/belyi.permutation_triple))

A *permutation triple* is a triple of permutations $`\sigma=(\sigma_0,\sigma_1,\sigma_{\infty}) \in S_d^3` such that $`\sigma_{\infty}\sigma_1\sigma_0=1`.  A permutation triple is *transitive* if the subgroup $`\langle \sigma \rangle` is a transitive subgroup of the symmetric group $`S_d`.

Tau Ceti Review: [`TauCeti.ConnectedTriple`](https://taucetiproject.org/review/#/d/TauCeti.ConnectedTriple), [`TauCeti.PermutationTriple`](https://taucetiproject.org/review/#/d/TauCeti.PermutationTriple), [`TauCeti.PermutationTriple.IsConnected`](https://taucetiproject.org/review/#/d/TauCeti.PermutationTriple.IsConnected), [`TauCeti.PermutationTriple.equivOppositeConvention`](https://taucetiproject.org/review/#/d/TauCeti.PermutationTriple.equivOppositeConvention).
:::

:::definition "belyi.primitive"
*Primitive Belyi map.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/belyi.primitive))

A Belyi map is primitive if its {bpref "belyi.group"}[monodromy group] is {bpref "gg.primitive"}[primitive] as a transitive subgroup of $`S_d`.

*Partially formalised*: the Work tracker says what is missing. Declarations (LeanBridge · Mathlib): `TauCeti.AlgebraicBelyiPair.IsoClass.IsPrimitive`, `TauCeti.AlgebraicBelyiPair.IsoClass.IsMonodromyGroup`, `MulAction.IsPreprimitive`, `TauCeti.AlgebraicBelyiPair.IsoClass.connectedIsoClassEquiv`, `TauCeti.AlgebraicBelyiPair.IsoClass.IsMonodromyGroup.isPrimitive_iff`, `TauCeti.AlgebraicBelyiPair.IsoClass.IsMonodromyGroup.isPretransitive`.

Tau Ceti Review: [`MulAction.IsPreprimitive`](https://taucetiproject.org/review/#/d/MulAction.IsPreprimitive).

Depends on: {uses "belyi.group"}[] {uses "gg.primitive"}[]
:::

:::definition "belyi.primitivization"
*Primitivization of a Belyi map.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/belyi.primitivization))

Given a Belyi map $`\phi` the primitivization of $`\phi` is the subcover of minimal degree with primitive {bpref "belyi.group"}[monodromy group], which is unique up to isomorphism.

*Partially formalised*: the Work tracker says what is missing.

Depends on: {uses "belyi.group"}[]
:::

:::definition "belyi.ramification_type" (lean := "TauCeti.AlgebraicBelyiPair.IsoClass.weightedRamificationPartition, TauCeti.AlgebraicBelyiPair.IsoClass.parts_weightedRamificationPartition_of_isAlgClosed, TauCeti.Place.map_fst_localData_markedPlace_eq_parts_weightedRamificationPartition, TauCeti.Place.markedPlace, TauCeti.Place.weightedRamificationPartition")
*Ramification type.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/belyi.ramification_type))

The *ramification type* of a Belyi map $`\phi \colon X \to \mathbb{P}^1` is the triple of partitions $`\lambda_0,\lambda_1,\lambda_{\infty}` giving the ramification orders of the preimages of $`0,1,\infty`, respectively.
:::

:::definition "rcs.rigor.belyi" (lean := "TauCeti.genus, TauCeti.Place.ramificationIdx, TauCeti.Divisor.tameDifferent, TauCeti.hurwitz_genus_formula_ratFunc, LeanBridge.two_mul_genus_sub_two_eq_iff_forall_ramificationIdx_eq_one, LeanBridge.ramificationIdx_eq_one_of_two_mul_genus_sub_two_eq, TauCeti.Place.sum_ramificationIdx_mul_relativeDegree_eq_finrank_of_isSeparable")
*Reliability of Belyi map data.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/rcs.rigor.belyi))

To ensure that the map $`X \to \mathbb{P}^1` provided is indeed a {bpref "belyi.galmap"}[Belyi map], we first verify by taking (exact) preimages that the ramification above $`\{0,1,\infty\} \subseteq \mathbb{P}^1` is correct (in particular, it has the correct {bpref "belyi.degree"}[degree]).  We then also verify that $`X` has the correct {bpref "belyi.genus"}[genus]; it follows by the Riemann-Hurwitz theorem that there can be no other ramification, so the map is indeed a Belyi map.

The permutation triple, specified by the action of monodromy on preimages of the branch points, was certified a posteriori using a rigorous algorithm involving path tracking \[[arXiv:2604.15562](https://arxiv.org/abs/2604.15562)\].  Even without that, the complex accuracy set in the numerical {bpref "group.triangle_group"}[triangle group] method was almost surely enough to automatically ensure this.

Once the Belyi map is verified and associated with the correct permutation triple for all Belyi maps of a given degree, {bpref "ag.base_field"}[base fields] and Galois orbits can be read off directly.  Other invariants of the map or its orbits can then be obtained from the corresponding monodromy triple by means of a short calculation.

Tau Ceti Review: [`TauCeti.genus`](https://taucetiproject.org/review/#/d/TauCeti.genus), [`TauCeti.Place.ramificationIdx`](https://taucetiproject.org/review/#/d/TauCeti.Place.ramificationIdx), [`TauCeti.Divisor.tameDifferent`](https://taucetiproject.org/review/#/d/TauCeti.Divisor.tameDifferent), [`TauCeti.hurwitz_genus_formula_ratFunc`](https://taucetiproject.org/review/#/d/TauCeti.hurwitz_genus_formula_ratFunc), [`TauCeti.Place.sum_ramificationIdx_mul_relativeDegree_eq_finrank_of_isSeparable`](https://taucetiproject.org/review/#/d/TauCeti.Place.sum_ramificationIdx_mul_relativeDegree_eq_finrank_of_isSeparable).

Depends on: {uses "ag.base_field"}[] {uses "belyi.degree"}[] {uses "belyi.galmap"}[] {uses "belyi.genus"}[] {uses "group.triangle_group"}[]
:::
