import Verso
import VersoManual
import VersoBlueprint
import LeanBridgeBlueprint.Prelude

open Verso.Genre
open Verso.Genre.Manual
open Informal

#doc (Manual) "Abelian varieties over 𝔽\\_q" =>
%%%
tag := "abelian-varieties-fq"
file := "Abelian-varieties-over-Fq"
%%%

This section lists the LMFDB definitions in the subcategory `av.fq`. Each definition links back to its LMFDB knowl. `field.finite.conway_polynomial` also belongs here, although its id puts it in another LMFDB category. It also lists the knowl about the LMFDB's data on this subject that has mathematical content, from the category `rcs`.

:::definition "av.fq.all_polarizations_product"
*(In)decomposable polarized abelian variety.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/av.fq.all_polarizations_product))

A polarized {bpref "ag.abelian_variety"}[abelian variety] $`(A,\lambda)` is *decomposable* if there are polarized abelian varieties $`(A_1,\lambda_1)` and $`(A_2,\lambda_2)` and an isomorphism

$$`(A,\lambda) \simeq (A_1,\lambda_1) \times (A_2,\lambda_2).`

If this is not the case, we say that $`(A,\lambda)` is *indecomposable*.

Depends on: {uses "ag.abelian_variety"}[]
:::

:::definition "av.fq.angle_rank"
*Angle rank of a set.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/av.fq.angle_rank))

For any set $`\{\alpha_1, \alpha_2, \ldots, \alpha_s\}` of non-zero complex numbers, the *angle rank* of the set is the quantity

$$`\delta = \dim_{\Q}\left({\rm Span}_{\Q}\left\{ \frac{ {\rm Arg}( \alpha_i)}{2\pi}\right\} \cup \{1\} \right)-1.`

The angle rank of a polynomial is the angle rank of the set of its non-zero roots, and the angle rank of an {bpref "ag.abelian_variety"}[abelian variety] $`A` over a finite field is the angle rank of its {bpref "av.fq.weil_polynomial"}[Weil polynomial].  If $`A` has {bpref "ag.dimension"}[dimension] $`g` then $`0 \le \delta \le g`, and $`\delta = 0` if and only if $`A` is {bpref "av.fq.supersingular"}[supersingular].  We define the *angle corank* of $`A` to be $`g - \delta`.

*Partially formalised*: the Work tracker says what is missing. Declarations (LeanBridge): `Complex.angleRank`, `Polynomial.angleRank`, `Polynomial.angleCorank`, `Polynomial.IsWeilPolynomial`.

Depends on: {uses "ag.abelian_variety"}[] {uses "ag.dimension"}[] {uses "av.fq.supersingular"}[] {uses "av.fq.weil_polynomial"}[]
:::

:::definition "av.fq.bass_zfv"
*Bass Frobenius order.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/av.fq.bass_zfv))

The {bpref "av.fq.frobenius_order"}[Frobenius order] of an {bpref "av.isogeny_class"}[isogeny class] of abelian varieties over a finite field is *Bass* if all over-orders for the order $`\mathbb{Z}[F,V]` are Gorenstein, where $`F` is the Frobenius endomorphism and $`V` is the Verschiebung endomorphism.

*Partially formalised*: the Work tracker says what is missing. Declarations (LeanBridge): `Polynomial.HasBassFrobeniusOrder`, `Subalgebra.IsBass`, `Subalgebra.IsGorenstein`, `Subalgebra.overorders`, `Polynomial.frobeniusOrder`.

Depends on: {uses "av.isogeny_class"}[]
:::

:::definition "av.fq.class_number_1"
*Function fields of class number 1.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/av.fq.class_number_1))

There are exactly 8 isomorphism classes of curves over finite fields with trivial class group. Of these, 7 were identified by Madan and Queen in 1972 \[[10.4064/aa-20-4-423-432](https://doi.org/10.4064/aa-20-4-423-432), [MR:0306160](https://www.ams.org/mathscinet-getitem?mr=0306160)\]; it was claimed by Leitzel, Madan, and Queen in 1975 \[[0.1016/0022-314X(75)90004-9](https://doi.org/0.1016/0022-314X%2875%2990004-9), [MR:0369326](https://www.ams.org/mathscinet-getitem?mr=0369326)\] that this list is complete. The 8th example was found by Stirpe in 2014 \[[10.1016/j.jnt.2014.02.016](https://doi.org/10.1016/j.jnt.2014.02.016), [MR:3227356](https://www.ams.org/mathscinet-getitem?mr=3227356)\], and completeness of the resulting list was proved independently by Mercuri and Stirpe \[[arXiv:1406.5365](https://arxiv.org/abs/1406.5365), [10.1016/j.jnt.2015.02.008](https://doi.org/10.1016/j.jnt.2015.02.008), [MR:3339577](https://www.ams.org/mathscinet-getitem?mr=3339577)\] and Shen and Shi \[[arXiv:1412.3505](https://arxiv.org/abs/1412.3505), [10.1016/j.jnt.2015.02.005](https://doi.org/10.1016/j.jnt.2015.02.005), [MR:3339578](https://www.ams.org/mathscinet-getitem?mr=3339578)\].
:::

:::definition "av.fq.conductor" (lean := "Submodule.mem_div_iff_forall_mul_mem, integralClosure, conductor, TauCeti.GlobalNumberFields.NumberFieldOrder.conductor")
*Conductor of an order.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/av.fq.conductor))

The *conductor* $`\mathfrak{f}_R` of an {bpref "av.fq.order"}[order] $`R` in an étale algebra $`K` over $`\Q` with maximal order $`\mathcal{O}_K` is the biggest $`\mathcal{O}_K`-ideal contained in $`R`, that is,

$$`\mathfrak{f}_R = (R:\mathcal{O}_K) = \{ x \in K :\ x\mathcal{O}_K \subseteq R \}.`

If $`R\subseteq S` the *(relative) conductor* of $`R` in $`S` is the biggest $`S`-ideal contained in $`R`, that is,

$$`(R:S) = \{ x \in K :\ xS \subseteq R \}.`

Tau Ceti Review: [`Submodule.mem_div_iff_forall_mul_mem`](https://taucetiproject.org/review/#/d/Submodule.mem_div_iff_forall_mul_mem), [`integralClosure`](https://taucetiproject.org/review/#/d/integralClosure), [`conductor`](https://taucetiproject.org/review/#/d/conductor), [`TauCeti.GlobalNumberFields.NumberFieldOrder.conductor`](https://taucetiproject.org/review/#/d/TauCeti.GlobalNumberFields.NumberFieldOrder.conductor).

Depends on: {uses "av.fq.order"}[]
:::

:::definition "av.fq.conjugate_stable"
*Conjugate stable order.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/av.fq.conjugate_stable))

The étale algebra $`K=\Q[F]` generated by the Frobenius endomorphism of an abelian variety over $`\F_q` comes equipped with an algebra involution  induced by $`F\mapsto V=q/F`.
This is the *CM-involution* of $`K` and it is denoted by $`\overline{\cdot}`.
An order $`R` in $`K` is *conjugate stable* if $`R = \overline{R}`.

*Partially formalised*: the Work tracker says what is missing. Declarations (LeanBridge): `Polynomial.IsWeilPolynomial.cmInvolution`, `Polynomial.IsWeilPolynomial.IsConjugateStable`, `Polynomial.IsWeilPolynomial.algHom_cmInvolution`, `Polynomial.IsWeilPolynomial.isConjugateStable_frobeniusOrder`, `Polynomial.EtaleAlgebra`.
:::

:::definition "av.fq.curve_point_counts"
*Point counts of the curve.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/av.fq.curve_point_counts))

If an {bpref "ag.abelian_variety"}[abelian variety] $`A` {bpref "ag.base_field"}[defined] over a finite field $`\mathbb{F}_q` is the {bpref "ag.jacobian"}[Jacobian] of a curve $`X`, then from the data for $`A` we can produce a count of the (finite) number of points of $`X` defined over $`\mathbb{F}_q` and its extensions $`\mathbb{F}_{q^2}`, $`\mathbb{F}_{q^3}`, $`\mathbb{F}_{q^4}`, etc.

Even if $`A` is not known to be {bpref "av.isogeny"}[isogenous] to a Jacobian, we can still perform this computation. In that case, we refer to the virtual curve associated to $`A`, since we do not know a priori if the curve whose points we are counting exists. In particular, if the point count returns a negative number, or if the point count returns a number for $`\mathbb{F}_{q^n}` smaller than for $`\mathbb{F}_{q^d}` for some factor $`d \mid n`, then we know that $`A` is not isogenous to a Jacobian.

*Partially formalised*: the Work tracker says what is missing. Declarations (LeanBridge): `Polynomial.virtualPointCount`, `Polynomial.rootPowerSum`, `Polynomial.Monic.virtualPointCount_eq`, `Polynomial.IsWeilPolynomial.virtualPointCount_eq`, `WeierstrassCurve.virtualPointCount_eq_pointCount`, `WeierstrassCurve.virtualPointCount_le_virtualPointCount`.

Depends on: {uses "ag.abelian_variety"}[] {uses "ag.base_field"}[] {uses "ag.jacobian"}[] {uses "av.isogeny"}[]
:::

:::definition "av.fq.cyclic_group_points"
*Cyclic group of points.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/av.fq.cyclic_group_points))

We say that an {bpref "av.isogeny_class"}[isogeny class] of {bpref "ag.abelian_variety"}[abelian varieties] over a finite field $`\F_q` is *cyclic* if the group of points $`A(\F_q)` is {bpref "group.cyclic"}[cyclic] for every abelian variety $`A` in the isogeny class.

*Partially formalised*: the Work tracker says what is missing. Declarations (LeanBridge): `TauCeti.AlgebraicGeometry.AbelianVariety.IsCyclicIsogenyClass`, `TauCeti.AlgebraicGeometry.AbelianVariety.RationalPoint`, `TauCeti.AlgebraicGeometry.AbelianVariety.IsIsogenous`.

Depends on: {uses "ag.abelian_variety"}[] {uses "av.isogeny_class"}[] {uses "group.cyclic"}[]
:::

:::definition "av.fq.endomorphism_ring_notation"
*Endomorphism ring notation.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/av.fq.endomorphism_ring_notation))

In the graph, each vertex correspond to an {bpref "ag.endomorphism_ring"}[endomorphism] of abelian varieties in the {bpref "av.isogeny_class"}[isogeny class] and each edge correspond to an inclusion.

For each {bpref "ag.endomorphism_ring"}[endomorphism ring] $`S`, we use the following *notation* $`[\mathrm{index}]^{\#\mathrm{weak}\cdot \#\mathrm{Pic}}_i` :

- *$`\mathrm{index}`* is the index of the inclusion (of additive groups) $`S\subseteq \mathcal{O}`, where $`\mathcal{O}` is the maximal order of the étale $`\mathbb{Q}`-algebra $`\mathbb{Q}[F]`;

- *$`i`* is a counter that uniquely identifies the order $`S` among all the overorders of {bpref "av.fq.frobenius_order"}[$`\mathbb{Z}[F,V]`] with index in $`\mathcal{O}` equal to $`\mathrm{index}`. See also {bpref "av.fq.lmfdb_label"}[isogeny label].

- *$`\#\mathrm{weak}`* is the number of

{bpref "av.weak_equivalence_class"}[weak equivalence classes] represented
by fractional {bpref "av.fq.frobenius_order"}[$`\mathbb{Z}[F,V]`]-ideals $`I` with multiplicator ring equal to $`S`, that is, satisfying $`(I:I)=S`; if $`S` is Gorenstein, that is, *$`\#\mathrm{weak} = 1`* this number is omitted from the notation.

- *$`\#\mathrm{Pic}`* is the size of the Picard groups of $`S`, that is, the number of invertible fractional {bpref "av.fq.frobenius_order"}[$`S`]-ideals.

*Partially formalised*: the Work tracker says what is missing. Declarations (LeanBridge): `Subalgebra.maximalOrderIndex`, `Subalgebra.weakClassCount`, `Subalgebra.picardCard`, `FractionalIdeal.WeakEquivalenceClass`, `Polynomial.frobeniusOrder`.

Depends on: {uses "ag.endomorphism_ring"}[] {uses "av.fq.lmfdb_label"}[] {uses "av.isogeny_class"}[] {uses "av.weak_equivalence_class"}[]
:::

:::definition "av.fq.frobenius_angles"
*Frobenius angles.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/av.fq.frobenius_angles))

Given an {bpref "av.isogeny_class"}[isogeny class of abelian varieties] {bpref "ag.base_field"}[defined] over a finite field $`\F_q`, its {bpref "av.fq.weil_polynomial"}[Weil polynomial] is such that all of its roots $`\alpha_1,\alpha_2, \ldots, \alpha_{2g}` have absolute value $`\sqrt{q}`. Therefore all of the information on the roots is contained in the quantities

$$`{\rm Arg}(\alpha_i),`

which we call the *Frobenius angles* of the Weil polynomial.

*Partially formalised*: the Work tracker says what is missing. Declarations (LeanBridge): `Polynomial.frobeniusAngles`, `Polynomial.IsWeilPolynomial.sqrt_mul_exp_arg_mul_I`, `Polynomial.IsWeilPolynomial`.

Depends on: {uses "ag.base_field"}[] {uses "av.fq.weil_polynomial"}[] {uses "av.isogeny_class"}[]
:::

:::definition "av.fq.frobenius_order"
*Frobenius Order.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/av.fq.frobenius_order))

The subring $`\Z[F,V]` of the {bpref "ag.endomorphism_ring"}[endomorphism ring] generated by the Frobenius and Verschiebung endomorphisms of an {bpref "av.isogeny_class"}[isogeny class] of abelian varieties defined over $`\F_q`.

The Frobenius {bpref "av.fq.order"}[order] is an example of order in the étale algebra $`K=\Q[F]`.

*Partially formalised*: the Work tracker says what is missing. Declarations (LeanBridge): `Polynomial.frobeniusOrder`, `Polynomial.EtaleAlgebra`, `Polynomial.EtaleAlgebra.frobenius`, `Polynomial.EtaleAlgebra.verschiebung`.

Depends on: {uses "ag.endomorphism_ring"}[] {uses "av.fq.order"}[] {uses "av.isogeny_class"}[]
:::

:::definition "av.fq.galois_group"
*Galois group of an isogeny class of abelian varieties.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/av.fq.galois_group))

The Galois group attached to an {bpref "av.isogeny_class"}[isogeny class of abelian varieties] over a finite field is the Galois group of the splitting field of its Weil polynomial over $`\Q`.

*Partially formalised*: the Work tracker says what is missing. Declarations (Mathlib · LeanBridge): `Polynomial.Gal`, `Polynomial.IsWeilPolynomial`, `Polynomial.SplittingField`.

Tau Ceti Review: [`Polynomial.Gal`](https://taucetiproject.org/review/#/d/Polynomial.Gal), [`Polynomial.SplittingField`](https://taucetiproject.org/review/#/d/Polynomial.SplittingField).

Depends on: {uses "av.isogeny_class"}[]
:::

:::definition "av.fq.group_structure" (lean := "TauCeti.AlgebraicGeometry.AbelianVariety, TauCeti.AlgebraicGeometry.AbelianVariety.isCommMonObj, TauCeti.AlgebraicGeometry.AbelianVariety.RationalPoint, TauCeti.AlgebraicGeometry.AbelianVariety.Point, TauCeti.GroupScheme.restrictIntegralPointsHom, TauCeti.AlgebraicGeometry.AbelianVariety.baseChangePointInclusion, CategoryTheory.Hom.commGroup, TauCeti.AlgebraicGeometry.AbelianVariety.restrictIntegralPointsHom_injective, TauCeti.GroupScheme.baseChangeSectionMulEquiv, TauCeti.AlgebraicGeometry.AbelianVariety.baseChangePointInclusion_injective")
*Group of points.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/av.fq.group_structure))

The set of *rational $`k`-points* $`A(k)` of an {bpref "ag.abelian_variety"}[abelian variety] $`A` defined over a field $`k` is an abelian group. If $`k\subseteq K` is a field extension, then we have an inlcusion of abelian groups $`A(k)\subseteq A(K)`.

Tau Ceti Review: [`TauCeti.AlgebraicGeometry.AbelianVariety`](https://taucetiproject.org/review/#/d/TauCeti.AlgebraicGeometry.AbelianVariety), [`TauCeti.AlgebraicGeometry.AbelianVariety.isCommMonObj`](https://taucetiproject.org/review/#/d/TauCeti.AlgebraicGeometry.AbelianVariety.isCommMonObj), [`CategoryTheory.Hom.commGroup`](https://taucetiproject.org/review/#/d/CategoryTheory.Hom.commGroup).

Depends on: {uses "ag.abelian_variety"}[]
:::

:::definition "av.fq.honda_tate"
*Honda-Tate theorem.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/av.fq.honda_tate))

The Honda-Tate theorem states that {bpref "ag.abelian_variety"}[abelian varieties] $`A` and $`B` over $`\F_q` are isogenous if and only if they have the same {bpref "av.fq.weil_polynomial"}[characteristic polynomial], and it characterizes the polynomials that can arise as characteristic polynomials of abelian varieties over $`\F_q` as being the {bpref "nf.weil_polynomial"}[Weil polynomials] satisfying a condition on the multiplicities of factors.  The condition is given explicitly in Waterhouse, "Abelian varieties over finite fields" \[[MR:265369](https://www.ams.org/mathscinet-getitem?mr=265369), [10.24033/asens.1183](https://doi.org/10.24033/asens.1183)\].

Moreover, $`A` is isogenous to an abelian subvariety of $`B` if and only $`P_A(t)` divides $`P_B(t)`.

*Partially formalised*: the Work tracker says what is missing. Declarations (LeanBridge): `Polynomial.IsHondaTate`, `Polynomial.IsHondaTateMultiplicity`, `Polynomial.IsHondaTate.mul`, `Polynomial.isHondaTate_X_sub_C_sq`, `Polynomial.not_isHondaTate_X_sub_C`.

Depends on: {uses "ag.abelian_variety"}[] {uses "av.fq.weil_polynomial"}[] {uses "nf.weil_polynomial"}[]
:::

:::definition "av.fq.index_of_order" (lean := "Subalgebra.maximalOrderIndex, Subalgebra.maximalOrderIndex_pos, Subalgebra.isLattice_integralClosure, Submodule.IsFullLattice, integralClosure, AddSubgroup.relIndex")
*Index of an order.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/av.fq.index_of_order))

Let $`R` be an {bpref "av.fq.order"}[order] in an étale algebra $`K` with maximal order $`\mathcal{O}_K`.
Then the *index* $`[\mathcal{O}_K:R]` is a finite positive integer.

Tau Ceti Review: [`integralClosure`](https://taucetiproject.org/review/#/d/integralClosure), [`AddSubgroup.relIndex`](https://taucetiproject.org/review/#/d/AddSubgroup.relIndex).

Depends on: {uses "av.fq.order"}[]
:::

:::definition "av.fq.initial_coefficients"
*Initial coefficients of the L-polynomial.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/av.fq.initial_coefficients))

The LMFDB allows one to search for {bpref "av.isogeny_class"}[isogeny classes of abelian varieties] over finite fields by specifying the first few coefficients of the {bpref "av.fq.l-polynomial"}[L-polynomial] of the isogeny class. The coefficients are ordered in increasing order of the degree of the term, and the initial coefficients *do not include* the leading constant term 1.

*Partially formalised*: the Work tracker says what is missing. Declarations (LeanBridge): `TauCeti.AlgebraicGeometry.AbelianVariety.HasLPolynomial`, `TauCeti.AlgebraicGeometry.AbelianVariety.HasLPolynomial.coeff_zero_eq_one`, `TauCeti.AlgebraicGeometry.AbelianVariety.HasWeilPolynomial.coeff_zero_reverse`, `Polynomial.IsWeilPolynomial.coeff_zero_reverse`.

Depends on: {uses "av.fq.l-polynomial"}[] {uses "av.isogeny_class"}[]
:::

:::definition "av.fq.is_zconductor_sum" (lean := "Subalgebra.IsIntConductorSum, Subalgebra.IsConductorSum, Subalgebra.isIntConductorSum_iff_surjective, Subalgebra.relativeConductor, integralClosure")
*$`\Z`-conductor sum.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/av.fq.is_zconductor_sum))

Whether an {bpref "av.fq.order"}[order] $`R` in an étale algebra $`K` can be written as
$`R = \Z + \mathfrak{f}_R`,
where $`\mathfrak{f}_R` is the {bpref "av.fq.conductor"}[conductor] of $`R` in the maximal order $`\mathcal{O}_K` of $`K`.

Tau Ceti Review: [`integralClosure`](https://taucetiproject.org/review/#/d/integralClosure).

Depends on: {uses "av.fq.conductor"}[] {uses "av.fq.order"}[]
:::

:::definition "av.fq.is_zfvconductor_sum"
*$`\Z[F,V]`-conductor sum.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/av.fq.is_zfvconductor_sum))

Whether an {bpref "av.fq.order"}[overorder] $`R` of the {bpref "av.fq.frobenius_order"}[Frobenius order] $`\Z[F,V]` can be written as
$`R = \Z[F,V] + \mathfrak{f}_R`,
where $`\mathfrak{f}_R` is the {bpref "av.fq.conductor"}[conductor] of $`R` in the maximal order $`\mathcal{O}_K` of the étale algebra $`K=\Q[F]`.

*Partially formalised*: the Work tracker says what is missing. Declarations (LeanBridge): `Polynomial.IsFrobeniusConductorSum`, `Subalgebra.IsConductorSum`, `Subalgebra.isConductorSum_iff_surjective`, `Polynomial.isFrobeniusConductorSum_of_isIntConductorSum`, `Polynomial.frobeniusOrder`.

Depends on: {uses "av.fq.conductor"}[] {uses "av.fq.frobenius_order"}[] {uses "av.fq.order"}[]
:::

:::definition "av.fq.isogeny_class_size"
*Isomorphism classes within an isogeny class.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/av.fq.isogeny_class_size))

Each {bpref "av.isogeny_class"}[isogeny class] of abelian varieties is divided into isomorphism classes.  Since some of these abelian varieties might not be {bpref "av.princ_polarizable"}[principally polarizable], isomorphism means isomorphism of \*unpolarized\* abelian varieties.

*Partially formalised*: the Work tracker says what is missing. Declarations (Mathlib · LeanBridge): `CategoryTheory.isIsomorphicSetoid`, `TauCeti.AlgebraicGeometry.AbelianVariety.IsIsogenous`, `TauCeti.AlgebraicGeometry.AbelianVariety.isIsogenous_congr`.

Tau Ceti Review: [`CategoryTheory.isIsomorphicSetoid`](https://taucetiproject.org/review/#/d/CategoryTheory.isIsomorphicSetoid).

Depends on: {uses "av.isogeny_class"}[] {uses "av.princ_polarizable"}[]
:::

:::definition "av.fq.jacobian"
*Jacobian of a curve.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/av.fq.jacobian))

{bpref "ag.jacobian"}[]

*Partially formalised*: the Work tracker says what is missing. Declarations (LeanBridge · Tau Ceti): `TauCeti.AlgebraicGeometry.AbelianVariety.IsJacobian`, `TauCeti.AlgebraicGeometry.SchemeWeilDivisor.weightedDegreeZeroQuotientAddEquivPicZero`, `AlgebraicGeometry.Scheme.abelJacobiMorphism`, `TauCeti.AlgebraicGeometry.AbelianVariety.IsJacobian.nonempty_iso`, `TauCeti.AlgebraicGeometry.AbelianVariety.IsJacobian.nonempty_relativePicardDegreeZeroFunctor_iso`, `AlgebraicGeometry.Scheme.isClosedImmersion_abelJacobiMorphism_iff`, `AlgebraicGeometry.Scheme.not_isIso_abelJacobiMorphism`, `AlgebraicGeometry.Scheme.abelJacobiRationalPoint_bijective`.

Depends on: {uses "ag.jacobian"}[]
:::

:::definition "av.fq.l-polynomial"
*L-polynomial of an abelian variety.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/av.fq.l-polynomial))

Let $`A` be an {bpref "ag.abelian_variety"}[abelian variety] of {bpref "ag.dimension"}[dimension] $`g` {bpref "ag.base_field"}[defined] over $`\F_q`.  Let $`F_q` be the inverse of the field automorphism $`x \mapsto x^q` in $`\Gal(\overline{\F}_q/\F_q)`, which acts on $`\ell`-adic etale cohomology.  The *L-polynomial* of $`A` is

$$`L_A(t) = \det(1-t F_q|H^1(A_{\overline{\F}_q}, \Q_{\ell})).`

This is a polynomial of degree $`2g` with integer coefficients that are independent of $`\ell`.  Its constant term is $`1`.

The L-polynomial $`L_A(t)` is the reverse of the {bpref "av.fq.weil_polynomial"}[characteristic polynomial] $`P_A(t)`, which is a {bpref "nf.weil_polynomial"}[Weil $`q`-polynomial].  Thus the complex roots of $`L_A(t)` have absolute value $`q^{-1/2}`.

*Partially formalised*: the Work tracker says what is missing. Declarations (LeanBridge): `TauCeti.AlgebraicGeometry.AbelianVariety.HasLPolynomial`, `TauCeti.AlgebraicGeometry.AbelianVariety.HasWeilPolynomial.hasLPolynomial_reverse`, `TauCeti.AlgebraicGeometry.AbelianVariety.HasLPolynomial.hasWeilPolynomial_reverse`, `Polynomial.IsWeilPolynomial.coeff_zero_reverse`, `Polynomial.IsWeilPolynomial.norm_eq_inv_sqrt_of_mem_roots_reverse`.

Depends on: {uses "ag.abelian_variety"}[] {uses "ag.base_field"}[] {uses "ag.dimension"}[] {uses "av.fq.weil_polynomial"}[] {uses "nf.weil_polynomial"}[]
:::

:::definition "av.fq.lmfdb_label"
*Labels for isogeny classes of abelian varieties over finite fields.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/av.fq.lmfdb_label))

The LMFDB uses a systematic system to label
{bpref "av.isogeny_class"}[isogeny classes],
{bpref "ag.endomorphism_ring"}[endomorphism ring],
{bpref "av.weak_equivalence_class"}[weak equivalence classes],
{bpref "av.deligne_module"}[Deligne module], and
{bpref "av.polarization"}[polarizations] defined over finite fields.

The *label* format for an {bpref "av.isogeny_class"}[isogeny class] defined over a finite field is  *g.q.isog*, where

- *$`g`* is the dimension of the abelian varieties contained in the isogeny class,

- *$`q`* is the cardinality of the field over which the abelian varieties and the isogenies are defined, and

- *isog* specifies the isogeny class.

The label *isog* is obtained in the following manner: If the {bpref "av.fq.weil_polynomial"}[Weil $`q`-polynomial] of the isogeny class is

$$`1 + a_1 x + a_2 x^2 + \cdots +a_gx^g+ qa_{g-1}x^{g+1} \cdots + q^{g-1}a_1 x^{2g-1} + q^g x^{2g},`

the label contains the integer coefficients $`a_1, \ldots a_g`, encoded in base 26 with the symbols a, b, c... z, where a = 0, and separated by underscores. Negative numbers are distinguished from positive numbers by a leading a. For example, ae\_j\_ap denotes the polynomial

$$`1 -4x + 9x^2 - 15x^3 +9qx^4 - 4q^2 x^5 + q^3 x^6,`

where $`q` is the cardinality of the field, because e = 4, j = 9 and p = 15.

Each {bpref "ag.endomorphism_ring"}[endomorphism ring] of an {bpref "av.fq.ordinary"}[ordinary] abelian variety has a label  of the form  *g.q.isog.N.i*, where

- *$`N :=[\mathcal{O}_{\mathbb{Q}[F]}:R]`* is the index of the endomorphism ring $`R` in the maximal order $`\mathcal{O}_{\mathbb{Q}[F]}` of the field generated by the Frobenius endomorphism $`\mathbb{Q}[F]`,

- *$`i`* is an index that uniquely determines the endomorphism ring among all the overorders of $`\Z[F,V]` with index $`N` in $`\mathcal{O}_{\mathbb{Q}[F]}`.

Each {bpref "av.weak_equivalence_class"}[weak equivalence class] of an {bpref "av.fq.ordinary"}[ordinary] isogeny class has a label  of the form  *g.q.isog.N.i.w*, where

- *$`w`* is an index that uniquely determines the {bpref "av.weak_equivalence_class"}[weak equivalence class] class among all the with the same {bpref "ag.endomorphism_ring"}[endomorphism ring].

Each {bpref "av.deligne_module"}[Deligne module] of an {bpref "av.fq.ordinary"}[ordinary] isogeny class has a label  of the form  *g.q.isog.N.i.w.j*, where

- *$`j`* is an index that uniquely determines the isomorphism class of the Deligne module representing the unpolarized abelian variety within the same {bpref "av.weak_equivalence_class"}[weak equivalence class].

Each {bpref "av.polarization"}[polarizations] of an {bpref "av.fq.ordinary"}[ordinary] isogeny class has a label  of the form  *g.q.isog.N.i.w.j.d.k*, where

- *$`d`* is the degree of the polarization,

- *$`k`* is an index that determines the polarization among all the ones with the same degree.

*Partially formalised*: the Work tracker says what is missing. Declarations (LeanBridge): `Polynomial.isogenyClassLabel`, `Polynomial.weilLabelCoeffs`, `Polynomial.weilCoeffLetters`, `Polynomial.IsWeilPolynomial.eq_of_isogenyClassLabel_eq`, `Subalgebra.maximalOrderIndex`.

Depends on: {uses "ag.endomorphism_ring"}[] {uses "av.deligne_module"}[] {uses "av.fq.ordinary"}[] {uses "av.fq.weil_polynomial"}[] {uses "av.isogeny_class"}[] {uses "av.polarization"}[] {uses "av.weak_equivalence_class"}[]
:::

:::definition "av.fq.max_cohen_macaulay_type"
*Maximum Cohen-Macaulay.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/av.fq.max_cohen_macaulay_type))

The maximum {bpref "ag.cohen_macaulay_type"}[Cohen-Macaulay type] of the overorders of the {bpref "av.fq.bass_zfv"}[Frobenius order] of the isogeny class.

*Partially formalised*: the Work tracker says what is missing. Declarations (LeanBridge): `Polynomial.maxCohenMacaulayType`, `Subalgebra.maxCohenMacaulayType`, `Subalgebra.cohenMacaulayType`, `Subalgebra.overorders`, `Subalgebra.isBass_iff_maxCohenMacaulayType_eq_one`, `Subalgebra.cohenMacaulayType_eq_iSup_spanFinrank`.

Depends on: {uses "ag.cohen_macaulay_type"}[] {uses "av.fq.bass_zfv"}[]
:::

:::definition "av.fq.maximal_zfv"
*Maximal Frobenius order.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/av.fq.maximal_zfv))

The Frobenius order of the abelian variety is *maximal* if it equals $`\mathcal{O}_K`.

*Partially formalised*: the Work tracker says what is missing. Declarations (LeanBridge · Mathlib): `Polynomial.HasMaximalFrobeniusOrder`, `Polynomial.frobeniusOrder`, `Polynomial.EtaleAlgebra`, `Polynomial.IsWeilPolynomial.hasMaximalFrobeniusOrder_iff`, `integralClosure`.

Tau Ceti Review: [`integralClosure`](https://taucetiproject.org/review/#/d/integralClosure).
:::

:::definition "av.fq.newton_elevation"
*Newton polygon elevation.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/av.fq.newton_elevation))

The {bpref "lf.newton_polygon"}[Newton polygon] $`P` of an {bpref "ag.abelian_variety"}[abelian variety] of {bpref "ag.dimension"}[dimension] $`g` over a finite field is a piecewise linear function satisfying the following conditions:

- Its left endpoint is $`(0,0)` and its right endpoint is $`(2g, g)`.

- Its vertices are nonnegative integer lattice points.

- Its vertices are symmetric: $`(i,j)` is a vertex if and only if $`(2g-i, g-j)` is.

We call the set of polygons satisfying these conditions *eligible*.  The *elevation* of such a polygon is the number of nonnegative lattice points $`(x,y)` with $`0 \le x \le g` lying strictly below $`P`.  The set of eligible polygons forms a partially ordered set: $`P_1 \le P_2` if every point of $`P_1` is below $`P_2`.  This poset is catenary: any two maximal chains between two eligible polygons have the same length, the difference in their elevations.

The Newton polygon of an {bpref "av.fq.ordinary"}[ordinary] abelian variety has vertices $`(0,0)`, $`(g,0)`, and $`(2g,g)` and is the minimal element in this poset, with elevation $`0`.  The Newton polygon of a {bpref "av.fq.supersingular"}[supersingular] abelian variety has vertices $`(0,0)` and $`(2g,g)` and is the maximal element in this poset, with elevation $`\frac{(g+1)^2}{4}` ($`g` odd) or $`\frac{g(g+2)}{4}` ($`g` even).  There is a unique Newton polygon of elevation $`1`, with vertices $`(0,0)`, $`(g-1,0)`, $`(g+1,1)`, and $`(2g, g)`; abelian varieties with this Newton polygon are called *almost ordinary*.

*Partially formalised*: the Work tracker says what is missing.

Depends on: {uses "ag.abelian_variety"}[] {uses "ag.dimension"}[] {uses "av.fq.ordinary"}[] {uses "av.fq.supersingular"}[] {uses "lf.newton_polygon"}[]
:::

:::definition "av.fq.noncyclic_primes"
*Non-cyclic primes.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/av.fq.noncyclic_primes))

We say that an {bpref "av.isogeny_class"}[isogeny class] of {bpref "ag.abelian_variety"}[abelian varieties] over a finite field $`\F_q` is *non-cyclic at $`\ell`* if the {bpref "group.primary_decomposition"}[$`\ell`-primary part] of the group of points $`A(\F_q)` is {bpref "group.cyclic"}[non-cyclic] for some abelian variety $`A` in the isogeny class.  If an isogeny class is not {bpref "av.fq.cyclic_group_points"}[cyclic] then there exists at least one prime $`\ell` so that it is non-cyclic at $`\ell`.

*Partially formalised*: the Work tracker says what is missing. Declarations (LeanBridge · Mathlib): `TauCeti.AlgebraicGeometry.AbelianVariety.IsNonCyclicAt`, `TauCeti.AlgebraicGeometry.AbelianVariety.exists_isNonCyclicAt`, `CommGroup.isCyclic_of_forall_isCyclic_primaryComponent`, `CommGroup.primaryComponent`.

Tau Ceti Review: [`CommGroup.primaryComponent`](https://taucetiproject.org/review/#/d/CommGroup.primaryComponent).

Depends on: {uses "ag.abelian_variety"}[] {uses "av.fq.cyclic_group_points"}[] {uses "av.isogeny_class"}[] {uses "group.cyclic"}[] {uses "group.primary_decomposition"}[]
:::

:::definition "av.fq.number_field"
*Number field of an isogeny class of abelian varieties.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/av.fq.number_field))

If the {bpref "av.fq.weil_polynomial"}[Weil polynomial] of an {bpref "av.isogeny_class"}[isogeny class of abelian varieties] {bpref "ag.base_field"}[defined] over a finite field is irreducible, then the *number field* attached to this isogeny class is the finite extension of $`\Q` defined by this irreducible polynomial.

*Partially formalised*: the Work tracker says what is missing. Declarations (LeanBridge · Mathlib): `Polynomial.WeilNumberField`, `AdjoinRoot`, `Polynomial.IsWeilPolynomial`.

Tau Ceti Review: [`AdjoinRoot`](https://taucetiproject.org/review/#/d/AdjoinRoot).

Depends on: {uses "ag.base_field"}[] {uses "av.fq.weil_polynomial"}[] {uses "av.isogeny_class"}[]
:::

:::definition "av.fq.one_rational_point"
*Abelian varieties with one rational point.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/av.fq.one_rational_point))

The classification (up to {bpref "av.isogeny"}[isogeny]) of simple {bpref "ag.abelian_variety"}[abelian varieties] over finite fields with only one rational point has been given by Madan-Pal \[[MR:0439848](https://www.ams.org/mathscinet-getitem?mr=0439848), [zbl:0339.14028](https://zbmath.org/?q=0339.14028), [10.1515/crll.1977.291.78](https://doi.org/10.1515/crll.1977.291.78)\]. It consists of an infinite family of examples over $`\F_2`, together with six sporadic examples over $`\F_2` and one each over $`\F_3` and $`\F_4`.

The infinite family consists of, for each positive integer $`m \neq 1,2,7,30`, an abelian variety of dimension $`\varphi(m)` with Weil polynomial

$$`\prod_{1 \leq k \leq m/2; (k,m) = 1} \left(
1 -  \left(\left( 1 -  \cos \frac{2 \pi k}{m} \right)\pm \sqrt{ \left(2 + \cos \frac{2\pi k}{m} \right)^2 - 1 }\right) x + 2x^2
\right).`

Depends on: {uses "ag.abelian_variety"}[] {uses "av.isogeny"}[]
:::

:::definition "av.fq.order"
*Order in an étale algebra.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/av.fq.order))

An *étale algebra* over $`\Q` is a finite product of number fields.

An *order* $`R` in an étale algebra $`K` over $`\Q` is a subring $`R` of $`K` whose underlying
additive group is free of maximal rank, that is with rank equal to $`\dim_{\Q} K`.

If $`R` and $`S` are orders satisfying $`R \subseteq S`, we say that $`S` is an *overorder* of $`R`.

The product $`\mathcal{O}_K` of the {bpref "nf.ring_of_integers"}[ring of integers] of the {bpref "av.fq.number_field"}[number fields] that are the components of $`K` is called the *maximal order* of $`K`. It contains every order in $`K`.

The {bpref "av.fq.frobenius_order"}[Frobenius order] of an {bpref "av.isogeny_class"}[isogeny class] is an example of order.

*Partially formalised*: the Work tracker says what is missing. Declarations (Mathlib · Tau Ceti): `Algebra.Etale`, `Algebra.Etale.iff_exists_algEquiv_prod`, `Submodule.IsLattice`, `integralClosure`, `TauCeti.GlobalNumberFields.NumberFieldOrder`.

Tau Ceti Review: [`Algebra.Etale`](https://taucetiproject.org/review/#/d/Algebra.Etale), [`Algebra.Etale.iff_exists_algEquiv_prod`](https://taucetiproject.org/review/#/d/Algebra.Etale.iff_exists_algEquiv_prod), [`Submodule.IsLattice`](https://taucetiproject.org/review/#/d/Submodule.IsLattice), [`integralClosure`](https://taucetiproject.org/review/#/d/integralClosure), [`TauCeti.GlobalNumberFields.NumberFieldOrder`](https://taucetiproject.org/review/#/d/TauCeti.GlobalNumberFields.NumberFieldOrder).

Depends on: {uses "av.fq.number_field"}[] {uses "av.isogeny_class"}[] {uses "nf.ring_of_integers"}[]
:::

:::definition "av.fq.ordinary" (lean := "TauCeti.AlgebraicGeometry.AbelianVariety.IsOrdinary, TauCeti.AlgebraicGeometry.AbelianVariety.isOrdinary_congr, TauCeti.AlgebraicGeometry.AbelianVariety.IsOrdinary.pCorank_eq_zero, TauCeti.AlgebraicGeometry.AbelianVariety.pRank")
*Ordinary.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/av.fq.ordinary))

An {bpref "ag.abelian_variety"}[abelian variety] of {bpref "ag.dimension"}[dimension] $`g` {bpref "ag.base_field"}[defined] over a finite field $`\F_q` with $`q = p^r` is *ordinary* if it has {bpref "av.fq.p_rank"}[$`p`-rank] equal to $`g`.

Depends on: {uses "ag.abelian_variety"}[] {uses "ag.base_field"}[] {uses "ag.dimension"}[] {uses "av.fq.p_rank"}[]
:::

:::definition "av.fq.p_rank"
*p-rank.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/av.fq.p_rank))

Let $`A` be a $`g`-dimensional abelian variety over $`\F_q` where $`q=p^r`.
The *$`p`-rank* of $`A` is the dimension of the geometric $`p`-torsion as an $`\F_p`-vector space:
$$`p\operatorname{-rank}(A) = \dim_{\F_p}( A(\overline{\F}_p)[p] ).`
 The $`p`-rank is at most $`g`, with equality if and only if $`A` is {bpref "av.fq.ordinary"}[ordinary].  The difference between $`g` and the $`p`-rank is the *$`p`-corank* of $`A`.

*Partially formalised*: the Work tracker says what is missing. Declarations (LeanBridge): `TauCeti.AlgebraicGeometry.AbelianVariety.pRank`, `TauCeti.AlgebraicGeometry.AbelianVariety.pCorank`, `Polynomial.pRank`, `Polynomial.pRank_eq`, `Polynomial.pCorank`.
:::

:::definition "av.fq.picard_group" (lean := "CommRing.Pic, ClassGroup, ClassGroup.equivPic, TauCeti.GlobalNumberFields.Pic")
*Picard Group.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/av.fq.picard_group))

Let $`S` be an {bpref "av.fq.order"}[order] in an étale algebra $`K` over $`\Q`.
The *Picard group* $`\Pic(S)` of $`S` is the group of invertible fractional $`S`-ideals modulo $`S`-linear isomorphism. The group operation is ideal multiplication.

The Picard group $`\Pic(\mathcal{O}_K)` of the {bpref "nf.ring_of_integers"}[ring of integers] $`\mathcal{O}_K` of a {bpref "av.fq.number_field"}[number field] $`K` is also referred to as the {bpref "nf.ideal_class_group"}[ideal class group] of $`K`. Its size is the {bpref "nf.class_number"}[class number] of $`K`.

Tau Ceti Review: [`CommRing.Pic`](https://taucetiproject.org/review/#/d/CommRing.Pic), [`ClassGroup`](https://taucetiproject.org/review/#/d/ClassGroup), [`TauCeti.GlobalNumberFields.Pic`](https://taucetiproject.org/review/#/d/TauCeti.GlobalNumberFields.Pic).

Depends on: {uses "av.fq.number_field"}[] {uses "av.fq.order"}[] {uses "nf.class_number"}[] {uses "nf.ideal_class_group"}[] {uses "nf.ring_of_integers"}[]
:::

:::definition "av.fq.singular_dimensions" (lean := "Submodule.residueFinrank, Subalgebra.finite_quotient_of_isLattice, FractionalIdeal.finite_quotient_smul_top_of_isLattice, FractionalIdeal.residueFinrank_eq_one_iff_isPrincipal_localized, FractionalIdeal.isUnit_iff_forall_isPrincipal_localized, FractionalIdeal.mem_singularPrimes_of_not_isPrincipal_localized, Subalgebra.IsGorenstein.isUnit_of_div_self_eq_one, FractionalIdeal")
*Dimension of a fractional ideal at residue fields.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/av.fq.singular_dimensions))

Let $`R` be an {bpref "av.fq.order"}[order] in an étale algebra $`K` and $`I` a fractional $`R`-ideal.
For every prime $`\mathfrak{P}` of $`R`, the quotient $`I/\mathfrak{P} I` is a finite dimensional vector space over the finite field $`R/\mathfrak{P}`.
This dimension is $`1` if and only if the localization $`I_{\mathfrak{P}}` of $`I` at $`\mathfrak{P}` is a principal $`R_{\mathfrak{P}}`-ideal.
The ideal $`I` is *invertible* if and only if it is *locally principal* at every prime of $`R`.

If the ideal $`I` is not locally principal at $`\mathfrak{P}` then $`\mathfrak{P}` is a {bpref "av.fq.singular_primes"}[singular prime] of $`R`.

If $`R` is Gorenstein then every fractional $`R`-ideal $`I` with multiplicator ring $`(I:I)=R` is invertible (as an $`R`-ideal).

For each fractional $`R`-ideal $`I` with $`(I:I)=R`, we record the dimensions of $`I/\mathfrak{P}I` over $`R/\mathfrak{P}` where $`\mathfrak{P}` runs over the singular primes of $`R`.

Tau Ceti Review: [`FractionalIdeal`](https://taucetiproject.org/review/#/d/FractionalIdeal).

Depends on: {uses "av.fq.order"}[] {uses "av.fq.singular_primes"}[]
:::

:::definition "av.fq.singular_primes"
*Singular primes and singular support.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/av.fq.singular_primes))

A maximal ideal, or prime, $`\mathfrak{P}` of an {bpref "av.fq.order"}[order] $`R` in an étale algebra over $`\Q` is a *singular primes* if it divides the {bpref "av.fq.conductor"}[conductor] $`\mathfrak{f}_R=(R:\mathcal{O}_K)` of $`R`.

The *singular support* of an {bpref "av.fq.order"}[overorder] $`S` of the Frobenius order $`\Z[F,V]` is the set of singular primes of $`\Z[F,V]` that contain the {bpref "av.fq.conductor"}[relative conductor] $`(\Z[F,V]:S)`.

*Partially formalised*: the Work tracker says what is missing. Declarations (LeanBridge): `Subalgebra.singularPrimes`, `Polynomial.singularSupport`, `Subalgebra.relativeConductor`, `Subalgebra.singularPrimes_eq_empty_iff`, `Polynomial.frobeniusOrder`.

Depends on: {uses "av.fq.conductor"}[] {uses "av.fq.order"}[]
:::

:::definition "av.fq.supersingular"
*Supersingular abelian variety.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/av.fq.supersingular))

An {bpref "ag.abelian_variety"}[abelian variety] {bpref "ag.base_field"}[defined] over a finite field is *supersingular* if all of the {bpref "lf.newton_slopes"}[slopes] of the {bpref "lf.newton_polygon"}[Newton polygon] of its {bpref "av.fq.weil_polynomial"}[associated Weil polynomial] have value $`1/2`.

*Partially formalised*: the Work tracker says what is missing. Declarations (LeanBridge · Tau Ceti): `TauCeti.AlgebraicGeometry.AbelianVariety.IsSupersingular`, `Polynomial.IsSupersingular`, `LeanBridge.Padic.normalizedAddValuation`, `Polynomial.newtonSlopes`, `TauCeti.AlgebraicGeometry.AbelianVariety.HasWeilPolynomial`, `TauCeti.AlgebraicGeometry.AbelianVariety.HasWeilPolynomial.isSupersingular_iff`, `Polynomial.isSupersingular_X_sq_add_C`, `TauCeti.AlgebraicGeometry.AbelianVariety.isSupersingular_trivial`.

Depends on: {uses "ag.abelian_variety"}[] {uses "ag.base_field"}[] {uses "av.fq.weil_polynomial"}[] {uses "lf.newton_polygon"}[] {uses "lf.newton_slopes"}[]
:::

:::definition "av.fq.weak_equivalence_class" (lean := "FractionalIdeal.WeakEquivalenceClass, FractionalIdeal.weakEquivalenceSetoid, FractionalIdeal.WeaklyEquivalent, FractionalIdeal.weaklyEquivalent_iff_tensorProduct, LocalizedModule")
*Weak equivalence class.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/av.fq.weak_equivalence_class))

Two fractional $`S`-ideals $`I` and $`J` are in the same *weak equivalence class* if $`I_{\mathfrak{l}}=I\otimes_S S_{\mathfrak{l}}` and $`J_{\mathfrak{l}}=J\otimes_S S_{\mathfrak{l}}` are isomorphic as $`S_{\mathfrak{l}}`-modules for every maximal ideal $`\mathfrak{l}` of $`S`.
In the literature, weak equivalence classes are also called local isomorphism classes of genera.

Tau Ceti Review: [`LocalizedModule`](https://taucetiproject.org/review/#/d/LocalizedModule).
:::

:::definition "av.fq.weil_polynomial"
*Characteristic polynomial of an abelian variety over a finite field.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/av.fq.weil_polynomial))

Let $`A` be an abelian variety of {bpref "ag.dimension"}[dimension] $`g` {bpref "ag.base_field"}[defined] over $`\F_q`.  Fix a prime $`\ell \nmid q`.  The $`q`-power Frobenius endomorphism $`F` of $`A` induces an endomorphism of the Tate module $`T_{\ell} A`.  The *characteristic polynomial* (or *Weil polynomial*) of $`A` is the characteristic polynomial of the latter endomorphism:

$$`P_A(t) = \det(t-F|T_{\ell} A).`

It is a monic polynomial of degree $`2g` with integer coefficients that are independent of $`\ell`.  It is the reverse of the {bpref "av.fq.l-polynomial"}[$`L`-polynomial].  By a theorem of Weil, $`P_A(t)` is a {bpref "nf.weil_polynomial"}[Weil $`q`-polynomial].

Alternatively, $`P_A(t)` can be defined using $`\ell`-adic etale cohomology:
If $`F_q` is the \*inverse\* of the field automorphism $`x \mapsto x^q` in $`\Gal(\overline{\F}_q/\F_q)`, then

$$`P_A(t) = \det(t-F_q|H^1(A_{\overline{\F}_q}, \Q_{\ell})).`

*Partially formalised*: the Work tracker says what is missing. Declarations (LeanBridge): `TauCeti.AlgebraicGeometry.AbelianVariety.HasWeilPolynomial`, `TauCeti.AlgebraicGeometry.AbelianVariety.frobeniusTate`, `TauCeti.AlgebraicGeometry.AbelianVariety.HasWeilPolynomial.eq`, `TauCeti.AlgebraicGeometry.AbelianVariety.tateModuleRep`, `Polynomial.IsWeilPolynomial`.

Depends on: {uses "ag.base_field"}[] {uses "ag.dimension"}[] {uses "nf.weil_polynomial"}[]
:::

:::definition "av.fq.zfv_index"
*Index of maximal order.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/av.fq.zfv_index))

The *index* of the Frobenius order is the index of the ring $`\mathbb{Z}[F,V]` in $`\mathcal{O}_K`, where $`F` is the Frobenius endomorphism and $`V` is the Verschiebung endomorphism.

*Partially formalised*: the Work tracker says what is missing. Declarations (LeanBridge · Mathlib): `Polynomial.frobeniusOrderIndex`, `Polynomial.frobeniusOrder`, `Polynomial.IsWeilPolynomial.frobeniusOrder_le_integralClosure`, `AddSubgroup.relIndex`, `integralClosure`.

Tau Ceti Review: [`AddSubgroup.relIndex`](https://taucetiproject.org/review/#/d/AddSubgroup.relIndex), [`integralClosure`](https://taucetiproject.org/review/#/d/integralClosure).
:::

:::definition "av.fq.zfv_real_index"
*Index of Real Order.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/av.fq.zfv_real_index))

The *real index* is the index of $`\mathbb{Z}[F+V]` in the totally real ring $`\mathcal{O}_{K^+}`, where $`F` is the Frobenius endomorphism, $`V` is the Verschiebung endomorphism, and $`K^+=\mathbb{Q}[F+V]` is the totally real subfield of $`K=\mathbb{Q}[F,V]`.

*Partially formalised*: the Work tracker says what is missing. Declarations (LeanBridge · Mathlib): `Polynomial.realIndex`, `Polynomial.realOrder`, `Polynomial.realSubalgebra`, `Polynomial.IsWeilPolynomial.realOrder_le_integralClosure`, `AddSubgroup.relIndex`.

Tau Ceti Review: [`AddSubgroup.relIndex`](https://taucetiproject.org/review/#/d/AddSubgroup.relIndex).
:::

:::definition "av.fq.zfv_rel_disc_norm"
*Relative discriminant norm.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/av.fq.zfv_rel_disc_norm))

The *relative discriminant* norm is $`N_{K/\mathbb{Q}}(F-V)`, where $`F` is the Frobenius endomorphism, $`V` is the Verschiebung endomorphism, and $`K=\mathbb{Q}[F,V]`.  For this value, we have

$$`|N_{K/\mathbb{Q}}(F-V)|=|\Delta_R|/\Delta_{R^+}^2,`

where $`R=\mathbb{Q}[F,V]` is the Frobenius order and $`R^+=\mathbb{Z}[F+V]` is the real order.

*Partially formalised*: the Work tracker says what is missing. Declarations (LeanBridge · Mathlib): `Polynomial.relativeDiscriminantNorm`, `Polynomial.EtaleAlgebra`, `Polynomial.EtaleAlgebra.frobenius`, `Polynomial.EtaleAlgebra.verschiebung`, `Algebra.norm`.

Tau Ceti Review: [`Algebra.norm`](https://taucetiproject.org/review/#/d/Algebra.norm).
:::

:::definition "field.finite.conway_polynomial" (lean := "FiniteField.conwayPolynomial, FiniteField.conwayKey, FiniteField.conwayKey_lt_conwayKey_iff, FiniteField.IsConwayCompatible, FiniteField.minimalFor_conwayPolynomial")
*Conway polynomial.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/field.finite.conway_polynomial))

*Conway polynomials* give a standardized defining polynomial for defining finite fields.

For the finite field of order $`p^n` where $`p` is prime, we first set an ordering for the elements of $`\F_p=\Z/p\Z`, namely $`0<1<\cdots< p-1` where we represent classes modulo $`p` by an integer in $`\{0,\ldots, p-1\}`.

For two degree $`n` polynomials over $`\F_p`, $`f=a_n x^n + \cdots a_0` and $`g=b_n x^n+\cdots b_0`, we say $`f<g` if there exists $`j` such that $`a_i=b_i` for $`i>j` and $`(-1)^{n-j} a_j < (-1)^{n-j} b_j`.

Then, the Conway polynomial is the first polynomial $`f_{p,n}` of degree $`n` under this ordering such that

  1. a root of $`f_{p,n}` is primitive, i.e., it has order $`p^n-1` in $`\overline{\F}_p`
  2. for every positive divisor $`m` of $`n`,

$$`f_{p,m}(x^{(p^n-1)/(p^m-1)}) \equiv 0 \pmod{f_{p,n}},`

i.e., the $`(p^n-1)/(p^m-1)`th power of a root of $`f_{p,n}` is a root of $`f_{p,m}`.
:::

:::definition "rcs.source.av.fq"
*Source of isogeny classes of abelian varieties over finite fields.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/rcs.source.av.fq))

The computation is based of the {bpref "av.fq.honda_tate"}[Honda-Tate theorem] which states that isogeny classes of abelian varieties over finite fields are completely determined by the characteristic polynomial of their Frobenius automorphism acting on the first $`\ell`-adic cohomology group. For a given dimension $`g` and base field of size $`q`, a complete list of all {bpref "av.fq.weil_polynomial"}[Weil polynomials] that do occur can be enumerated using a technique developed by Kedlaya \[[MR:2459990](https://www.ams.org/mathscinet-getitem?mr=2459990), [arXiv:math/0608104](https://arxiv.org/abs/math/0608104)\]. In 2016, Dupuy, Kedlaya, Roe, and Vincent improved upon Kedlaya's original code to generate these tables and the data they contain \[[arXiv:2003.05380](https://arxiv.org/abs/2003.05380)\].

See also the article of Kedlaya and Sutherland \[[MR:3540942](https://www.ams.org/mathscinet-getitem?mr=3540942), [arXiv:1511.06945](https://arxiv.org/abs/1511.06945)\], where these techniques are used to compute Weil polynomials for K3 surfaces.

The determination of which isogeny classes contain Jacobians includes the constraint that if $`X` is a curve over $`\F_q`, then the number of degree-$`n` places of $`X` is nonnegative for all positive integers $`n`; together with additional constraints from: Howe and Lauter, New methods for bounding the number of points on curves over finite fields \[[MR:2987661](https://www.ams.org/mathscinet-getitem?mr=2987661), [arXiv:1202.6308](https://arxiv.org/abs/1202.6308), [10.4171/119-1/12](https://doi.org/10.4171/119-1/12)\]. This incorporates prior results from the following papers.

- Howe and Lauter, Improved upper bounds for the number of points on curves over finite fields \[[MR:2038778](https://www.ams.org/mathscinet-getitem?mr=2038778)\]

- Howe, Maisner, Nart, and Ritzenthaler, Principally polarizable isogeny classes of abelian surfaces over finite fields \[[MR:2367179](https://www.ams.org/mathscinet-getitem?mr=2367179), [10.4310/MRL.2008.v15.n1.a11](https://doi.org/10.4310/MRL.2008.v15.n1.a11)\]

- Howe, Nart, and Ritzenthaler, Jacobians in isogeny classes of abelian surfaces over finite fields \[[MR:2514865](https://www.ams.org/mathscinet-getitem?mr=2514865)\]

- Korchmáros and Torres, On the genus of a maximal curve \[[MR:1923698](https://www.ams.org/mathscinet-getitem?mr=1923698), [10.1023/A:1017553432375](https://doi.org/10.1023/A:1017553432375)\]

- Serre, Rational points on curves over finite fields, [URL](http://www.math.rug.nl/~top/Serrelectures.pdf) (see also [manYPoints database](https://manypoints.org))

- Stohr and Voloch, Weierstrass points and curves over finite field \[[MR:0812443](https://www.ams.org/mathscinet-getitem?mr=0812443), [10.1112/plms/s3-52.1.1](https://doi.org/10.1112/plms/s3-52.1.1)\]

- Zaytsev, An improvement of the Hasse-Weil-Serre bound for curves over some finite fields \[[MR:3249822](https://www.ams.org/mathscinet-getitem?mr=3249822), [10.1016/j.ffa.2014.06.003](https://doi.org/10.1016/j.ffa.2014.06.003)\]

- Zaytsev, Optimal curves of low genus over finite fields \[[MR:3426586](https://www.ams.org/mathscinet-getitem?mr=3426586), [10.1016/j.ffa.2015.09.008](https://doi.org/10.1016/j.ffa.2015.09.008)\]

The list of curves with Jacobian in a given isogeny class were computed by:

- Andrew Sutherland (dimensions $`2` and $`3` except as otherwise indicated);

- Everett Howe (hyperelliptics in dimensions $`3`, $`4`, and $`5` over $`\F_q` with $`q` odd; \[[arXiv:2401.15255](https://arxiv.org/abs/2401.15255)\]);

- Xavier Xarles (dimension $`4` over $`\F_2`; \[[arXiv:2007.07822](https://arxiv.org/abs/2007.07822)\]);

- Kiran Kedlaya (hyperelliptics in dimensions $`3` and $`4` over $`\F_q` with $`q>2` even, using the method of Xarles);

- Jonas Bergström, Carel Faber, and Sam Payne (dimension $`4` over $`\F_3`; \[[arXiv:2206.07759](https://arxiv.org/abs/2206.07759)\]);

- Dusan Dragutinović (dimension $`5` over $`\F_2`; \[[arXiv:2202.07809](https://arxiv.org/abs/2202.07809)\]);

- Steve Huang, Kiran Kedlaya and Jun Bo Lau (dimension $`6` over $`\F_2`; \[[arXiv:2402.00716](https://arxiv.org/abs/2402.00716)\]).

{bpref "av.fq.cyclic_group_points"}[Cyclic] isogeny classes and lists of {bpref "av.fq.noncyclic_primes"}[noncyclic primes] primes were computed by Haonan Gu, using results of Alejandro J. Giangreco-Maidana \[[arXiv:1806.10842](https://arxiv.org/abs/1806.10842)\].

Depends on: {uses "av.fq.cyclic_group_points"}[] {uses "av.fq.honda_tate"}[] {uses "av.fq.weil_polynomial"}[]
:::
