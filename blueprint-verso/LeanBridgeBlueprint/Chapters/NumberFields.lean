import Verso
import VersoManual
import VersoBlueprint
import LeanBridgeBlueprint.Prelude

open Verso.Genre
open Verso.Genre.Manual
open Informal

#doc (Manual) "Number fields" =>

This section lists the LMFDB definitions in the category `nf`. Each definition links back to its LMFDB knowl.

:::definition "nf" (lean := "NumberField")
*Number field.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/nf))

A *number field* is a field extension of finite {bpref "nf.degree"}[degree] of the field $`\Q` of rational numbers. In the LMFDB, number fields are identified by a {bpref "nf.label"}[label].

Tau Ceti Review: [`NumberField`](https://taucetiproject.org/review/#/d/NumberField).

Depends on: {uses "nf.degree"}[]
:::

:::definition "nf.abelian" (lean := "IsAbelianGalois")
*Abelian number field.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/nf.abelian))

A {bpref "nf"}[number field] $`K` is *abelian* if it is Galois over $`\Q` and its {bpref "nf.galois_group"}[Galois group] $`\Gal(K/\Q)` is abelian.

Tau Ceti Review: [`IsAbelianGalois`](https://taucetiproject.org/review/#/d/IsAbelianGalois).

Depends on: {uses "nf"}[] {uses "nf.galois_group"}[]
:::

:::definition "nf.abs_discriminant" (lean := "NumberField.discr, NumberField.absDiscr, NumberField.natCast_absDiscr")
*Absolute discriminant of a number field.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/nf.abs_discriminant))

The *absolute discriminant* of a {bpref "nf"}[number field] is the absolute value of its {bpref "nf.discriminant"}[discriminant].

Tau Ceti Review: [`NumberField.discr`](https://taucetiproject.org/review/#/d/NumberField.discr).

Depends on: {uses "nf"}[] {uses "nf.discriminant"}[]
:::

:::definition "nf.absolute_value" (lean := "Archimedean, AbsoluteValue, IsNonarchimedean, AbsoluteValue.charZero_of_not_isNonarchimedean, AbsoluteValue.isNonarchimedean_trivial, AbsoluteValue.isEquiv_iff_exists_eq_rpow, AbsoluteValue.equivalence_exists_eq_rpow")
*Absolute value of a field.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/nf.absolute_value))

An *absolute value* of a field $`k` is a function $`|\ |:k\to \R_{\ge 0}` that satisfies:

- $`|x|=0` if and only if $`x=0`;

- $`|xy| = |x||y|`;

- $`|x+y| \le |x|+|y|`.

Absolute values that satisfy the stronger condition $`|x+y|\le \max(|x|,|y|)` are *nonarchimedean*, while those that do not are *archimedean*; the latter arise only in fields of characteristic zero.  The *trivial absolute value* assigns 1 to every nonzero element of $`k`; it is a nonarchimedean absolute value.

Absolute values $`|\ |_1` and $`|\ |_2` are *equivalent* if there exists a positive real number $`c` such that $`|x|_1 = |x|_2^c` for all $`x\in k`; this defines an equivalence relation on the set of absolute values of $`k`.

Tau Ceti Review: [`Archimedean`](https://taucetiproject.org/review/#/d/Archimedean), [`AbsoluteValue`](https://taucetiproject.org/review/#/d/AbsoluteValue), [`IsNonarchimedean`](https://taucetiproject.org/review/#/d/IsNonarchimedean).
:::

:::definition "nf.algebraic_closure" (lean := "IsAlgClosure, AlgebraicClosure, isAlgClosure_iff_forall_isAlgClosed_eq_top, IsAlgClosure.equiv, nontrivial_algEquiv_of_not_isSepClosed, NumberField.ringEquivAlgebraicClosure")
*Algebraic closure of a field.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/nf.algebraic_closure))

An algebraic closure of a field $`K` is a minimal algebraically closed field extension of $`K`.  It is unique up to (non-canonical) isomorphism. It is usually denoted $`\overline{K}`.

For any {bpref "nf"}[number field], its algebraic closure is usually denoted by $`\overline{\Q}`, and it is isomorphic to the field of all algebraic numbers in $`\C`.

Tau Ceti Review: [`IsAlgClosure`](https://taucetiproject.org/review/#/d/IsAlgClosure), [`AlgebraicClosure`](https://taucetiproject.org/review/#/d/AlgebraicClosure), [`IsAlgClosure.equiv`](https://taucetiproject.org/review/#/d/IsAlgClosure.equiv).

Depends on: {uses "nf"}[]
:::

:::definition "nf.arithmetically_equivalent" (lean := "NumberField.dedekindZeta, NumberField.HasArithmeticallyEquivalentSibling, NumberField.finrank_eq_of_dedekindZeta_eq, NumberField.nrRealPlaces_eq_of_dedekindZeta_eq, NumberField.nrComplexPlaces_eq_of_dedekindZeta_eq, NumberField.discr_eq_of_dedekindZeta_eq, NumberField.nonempty_mulEquiv_of_dedekindZeta_eq, NumberField.hasArithmeticallyEquivalentSibling_iff_of_mulEquiv, NumberField.galoisClosure_eq_of_dedekindZeta_eq, NumberField.isSibling_of_dedekindZeta_eq, NumberField.hasArithmeticallyEquivalentSibling_iff, NumberField.hasArithmeticallyEquivalentSibling_qEighthRootThree, LeanBridge.completedDedekindZeta_one_sub, LeanBridge.dedekindZetaC_one_sub, LeanBridge.meromorphicOrderAt_dedekindZetaC_zero, LeanBridge.meromorphicOrderAt_dedekindZetaC_neg_one")
*Arithmetically equivalent fields.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/nf.arithmetically_equivalent))

Two {bpref "nf"}[number fields] are *arithmetically equivalent* if they have the same Dedekind $`\zeta`-functions. Arithmetically equivalent fields share many invariants, such as their {bpref "nf.degree"}[degrees], {bpref "nf.signature"}[signatures], {bpref "nf.discriminant"}[discriminants], and {bpref "nf.galois_group"}[Galois groups].  For a given field, the existence of an arithmetically equivalent {bpref "nf.sibling"}[sibling] depends only on the Galois group.

Tau Ceti Review: [`NumberField.dedekindZeta`](https://taucetiproject.org/review/#/d/NumberField.dedekindZeta).

Depends on: {uses "nf"}[] {uses "nf.degree"}[] {uses "nf.discriminant"}[] {uses "nf.galois_group"}[] {uses "nf.sibling"}[] {uses "nf.signature"}[]
:::

:::definition "nf.class_number" (lean := "NumberField.classNumber")
*Class number of a number field.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/nf.class_number))

The *class number* of a {bpref "nf"}[number field] $`K` is the order of the {bpref "nf.ideal_class_group"}[ideal class group] of $`K`.

Tau Ceti Review: [`NumberField.classNumber`](https://taucetiproject.org/review/#/d/NumberField.classNumber).

Depends on: {uses "nf"}[] {uses "nf.ideal_class_group"}[]
:::

:::definition "nf.class_number_formula" (lean := "NumberField.ClassNumberFormula, LeanBridge.classNumberFormula, TauCeti.LFunctions.dedekindZetaC, LeanBridge.dedekindZetaC_eq_dedekindZeta, LeanBridge.analyticAt_dedekindZetaC, LeanBridge.meromorphicOrderAt_dedekindZetaC_one, LeanBridge.tendsto_sub_one_mul_dedekindZetaC, NumberField.dedekindZeta_residue")
*Analytic class number formula.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/nf.class_number_formula))

If $`K` is a {bpref "nf"}[number field] with {bpref "nf.signature"}[signature] $`(r_1, r_2)`, {bpref "nf.discriminant"}[discriminant] $`D`, {bpref "nf.regulator"}[regulator] $`R`, {bpref "nf.class_number"}[class number] $`h`, containing $`w` roots of unity, and Dedekind $`\zeta`-function $`\zeta_K`, then $`\zeta_K` has a meromorphic continuation to the whole complex plane with a single pole at $`s=1`, which is of order $`1`.  The *analytic class number formula* gives the residue at this pole:

$$`\lim_{s\to 1}\ (s-1)\zeta_K(s) = \frac{2^{r_1}\cdot (2\pi)^{r_2}\cdot R\cdot  h}{w\cdot\sqrt{|D|}} .`

Tau Ceti Review: [`NumberField.dedekindZeta_residue`](https://taucetiproject.org/review/#/d/NumberField.dedekindZeta_residue).

Depends on: {uses "nf"}[] {uses "nf.class_number"}[] {uses "nf.discriminant"}[] {uses "nf.regulator"}[] {uses "nf.signature"}[]
:::

:::definition "nf.cm_field" (lean := "NumberField.IsCMField, NumberField.IsCMField.ofCMExtension, NumberField.isTotallyReal_maximalRealSubfield")
*CM number field.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/nf.cm_field))

A *CM field* is a {bpref "nf.totally_imaginary"}[totally complex] quadratic extension of a {bpref "nf.totally_real"}[totally real] {bpref "nf"}[number field].

Tau Ceti Review: [`NumberField.IsCMField`](https://taucetiproject.org/review/#/d/NumberField.IsCMField), [`NumberField.IsCMField.ofCMExtension`](https://taucetiproject.org/review/#/d/NumberField.IsCMField.ofCMExtension), [`NumberField.isTotallyReal_maximalRealSubfield`](https://taucetiproject.org/review/#/d/NumberField.isTotallyReal_maximalRealSubfield).

Depends on: {uses "nf"}[] {uses "nf.totally_imaginary"}[] {uses "nf.totally_real"}[]
:::

:::definition "nf.complex_embedding" (lean := "NumberField.ComplexEmbedding.IsReal, NumberField.ComplexEmbedding.conjugate, NumberField.InfinitePlace.card_complex_embeddings")
*Complex embedding.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/nf.complex_embedding))

A *complex embedding* of a {bpref "nf"}[number field] $`K` is a nonzero field homomorphism $`K\to \C` whose image is not contained in $`\R`.

A single number field may have several distinct complex embeddings.

For $`K=\Q(a)` where $`a` is an algebraic number with {bpref "nf.minimal_polynomial"}[minimal polynomial] $`f(X)`, the embeddings $`\iota:K\to\C` are determined by the value $`z=\iota(a)` which is one of the complex roots of $`f(X)`, and the embedding is complex when $`z\notin\R`.  The complex embeddings come in conjugate pairs.

Tau Ceti Review: [`NumberField.ComplexEmbedding.IsReal`](https://taucetiproject.org/review/#/d/NumberField.ComplexEmbedding.IsReal), [`NumberField.ComplexEmbedding.conjugate`](https://taucetiproject.org/review/#/d/NumberField.ComplexEmbedding.conjugate).

Depends on: {uses "nf"}[] {uses "nf.minimal_polynomial"}[]
:::

:::definition "nf.conductor" (lean := "NumberField.abelianConductor, NumberField.exists_nonempty_algHom_cyclotomicField, TauCeti.ClassFieldTheory.kroneckerWeber, NumberField.abelianConductor_pos, NumberField.isLeast_abelianConductor, NumberField.abelianConductor_pos_iff_isAbelianGalois, NumberField.nonempty_algHom_cyclotomicField_iff, NumberField.abelianConductor_eq_absNorm_finitePart")
*Conductor of an abelian number field.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/nf.conductor))

If a {bpref "nf"}[number field] $`K` is {bpref "nf.abelian"}[abelian], then $`K\subseteq \Q(\zeta_n)` for some positive integer $`n`.  The minimum such $`n` is the *conductor* of $`K`.

Depends on: {uses "nf"}[] {uses "nf.abelian"}[]
:::

:::definition "nf.defining_polynomial" (lean := "IsAdjoinRoot, AdjoinRoot, IntermediateField.adjoinRootEquivAdjoin, IsAdjoinRoot.nonempty_iff, IsAdjoinRoot.primitive_element_of_aeval_eq_zero")
*Defining Polynomial of a Number Field.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/nf.defining_polynomial))

A *defining polynomial* of a {bpref "nf"}[number field] $`K` is an irreducible polynomial $`f\in\Q[x]` such that $`K\cong \mathbb{Q}(a)`, where $`a` is a root of $`f(x)`. Equivalently, it is a polynomial $`f\in \Q[x]` such that $`K \cong \Q[x]/(f)`.

A root $`a \in K` of the defining polynomial is a {bpref "nf.generator"}[generator] of $`K`.

Tau Ceti Review: [`IsAdjoinRoot`](https://taucetiproject.org/review/#/d/IsAdjoinRoot), [`AdjoinRoot`](https://taucetiproject.org/review/#/d/AdjoinRoot), [`IntermediateField.adjoinRootEquivAdjoin`](https://taucetiproject.org/review/#/d/IntermediateField.adjoinRootEquivAdjoin).

Depends on: {uses "nf"}[]
:::

:::definition "nf.defining_polynomial.normalization" (lean := "NumberField.polredabs, NumberField.IsPolredabs, Polynomial.t2Norm, NumberField.exists_isPolredabs, NumberField.IsPolredabs.eq")
*Normalization of defining polynomials for number fields.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/nf.defining_polynomial.normalization))

A number field can be {bpref "nf.defining_polynomial"}[defined] by many different irreducible polynomials $`f(x)\in\Q[x]`.
The normalized polynomial is the {bpref "nf.polredabs"}[output of gp/pari's <code>polredabs</code>], which is effectively a canonically chosen defining polynomial.

Normalized polynomials are always monic with integer coefficients, such that the sum of the squares of the absolute values of all complex roots of $`f(x)` is minimized.  When there is more than one such polynomial, the tie is broken based on the size of the polynomial's coefficients and discriminant.

Depends on: {uses "nf.defining_polynomial"}[] {uses "nf.polredabs"}[]
:::

:::definition "nf.degree" (lean := "Module.finrank")
*Degree of a number field.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/nf.degree))

The *degree* of a {bpref "nf"}[number field] $`K` is its degree as an extension of the rational field $`\mathbb{Q}`, i.e., the dimension of $`K` as a $`\mathbb{Q}`-vector space.  The degree of $`K/\Q` is written $`[K:\mathbb{Q}]`.

Tau Ceti Review: [`Module.finrank`](https://taucetiproject.org/review/#/d/Module.finrank).

Depends on: {uses "nf.degree_mathlib_def"}[]
:::

:::definition "nf.degree_mathlib_def" (lean := "Module.finrank")
*Number field degree (mathlib).* ([LMFDB](https://beta.lmfdb.org/knowledge/show/nf.degree_mathlib_def))

This is also defined in mathlib as 'finrank ℚ K', where $`K` is the number field and 'finrank ℚ' is its *module rank* over the rationals.

Tau Ceti Review: [`Module.finrank`](https://taucetiproject.org/review/#/d/Module.finrank).
:::

:::definition "nf.dirichlet_group" (lean := "NumberField.dirichletCharacterGroup, NumberField.abelianConductor_pos, IsCyclotomicExtension.Rat.galEquivZMod, MulChar.mulEquivToUnitHom, NumberField.restrictCyclotomic_surjective, NumberField.range_dualToDirichletCharacter, NumberField.dualMulEquivDirichletCharacterGroup, NumberField.dirichletCharacterGroup_eq")
*Dirichlet group of an Abelian number field.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/nf.dirichlet_group))

If $`K` is an {bpref "nf.abelian"}[abelian number field], then $`K\subseteq \Q(\zeta_n)` for some positive integer $`n`.  Take the minimal such $`n`, i.e., the {bpref "nf.conductor"}[conductor] of $`K`.

The Galois group $`\Gal(\Q(\zeta_n)/\Q)` is canonically isomorphic to $`\Z_n^\times`.  The {bpref "character.dirichlet"}[Dirichlet characters] modulo $`n` form the dual group of homomorphisms $`\chi:\Z_n^\times\to\C^\times`.  Since $`\Gal(K/\Q)` is a quotient group of $`\Gal(\Q(\zeta_n)/\Q)`, its dual group is a subgroup of the group of Dirichlet characters modulo $`n`, called the *Dirichlet character group* of $`K`.

Tau Ceti Review: [`IsCyclotomicExtension.Rat.galEquivZMod`](https://taucetiproject.org/review/#/d/IsCyclotomicExtension.Rat.galEquivZMod).

Depends on: {uses "character.dirichlet"}[] {uses "nf.abelian"}[] {uses "nf.conductor"}[]
:::

:::definition "nf.discriminant" (lean := "NumberField.discr, NumberField.discr_ne_zero, NumberField.not_dvd_discr_iff_isUnramifiedIn")
*Discriminant of a number field.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/nf.discriminant))

The *discriminant* of a {bpref "nf"}[number field] $`K` is the square of the determinant of the matrix

$$`\left( \begin{array}{ccc}
 \sigma_1(\beta_1) & \cdots & \sigma_1(\beta_n) \\
\vdots & & \vdots \\
\sigma_n(\beta_1) & \cdots & \sigma_n(\beta_n) \\
\end{array} \right)`

where $`\sigma_1,..., \sigma_n` are the embeddings of $`K` into the complex numbers $`\mathbb{C}`, and $`\{\beta_1, \ldots, \beta_n\}` is an {bpref "nf.integral_basis"}[integral basis] for the ring of integers of $`K`.

The discriminant of $`K` is a non-zero integer divisible exactly by the primes which {bpref "nf.ramified_primes"}[ramify] in $`K`.

Tau Ceti Review: [`NumberField.discr`](https://taucetiproject.org/review/#/d/NumberField.discr), [`NumberField.not_dvd_discr_iff_isUnramifiedIn`](https://taucetiproject.org/review/#/d/NumberField.not_dvd_discr_iff_isUnramifiedIn).

Depends on: {uses "nf"}[] {uses "nf.integral_basis"}[]
:::

:::definition "nf.discriminant_root_field" (lean := "Polynomial.discr, TauCeti.discrField, Polynomial.isSquare_discr_mul_discr, Polynomial.discrField_eq_discrField, TauCeti.evenAutSubgroup, TauCeti.fixedField_evenAutSubgroup")
*Discriminant root field.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/nf.discriminant_root_field))

If $`K/F` is a finite algebraic extension, it can be defined by a polynomial $`f(x)\in F[x]`.  The *polynomial discriminant*, $`\mathrm{disc}(f)`, is well-defined up a factor of a non-zero square.  The *discriminant root field* of the extension is $`F(\sqrt{\mathrm{disc}(f)})`, which is well-defined.

If $`n=[K:F]`, then the Galois group $`G` for $`K/F` is a subgroup of $`S_n`, well-defined up to conjugation.  The discriminant root field can alternatively be described as the fixed field of $`G\cap A_n`.

Tau Ceti Review: [`Polynomial.discr`](https://taucetiproject.org/review/#/d/Polynomial.discr), [`TauCeti.discrField`](https://taucetiproject.org/review/#/d/TauCeti.discrField), [`TauCeti.evenAutSubgroup`](https://taucetiproject.org/review/#/d/TauCeti.evenAutSubgroup), [`TauCeti.fixedField_evenAutSubgroup`](https://taucetiproject.org/review/#/d/TauCeti.fixedField_evenAutSubgroup).
:::

:::definition "nf.embedding" (lean := "RingHom, NumberField.Embeddings.card, NumberField.ComplexEmbedding.isReal_iff_range_subset, NumberField.ComplexEmbedding.ne_and_mk_eq_iff_eq_conjugate, NumberField.ComplexEmbedding.equivRootSet, NumberField.ComplexEmbedding.isReal_iff_apply_mem_range")
*Embedding of a number field.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/nf.embedding))

An *embedding* of a {bpref "nf"}[number field] $`K` is a field homomorphism $`K\to \C`.  A number field of {bpref "nf.degree"}[degree] $`n` has $`n` distinct embeddings, which may be distinguished as {bpref "nf.real_embedding"}[real] or {bpref "nf.complex_embedding"}[complex] depending on whether the image of the embedding is contained in $`\R` or not.

Complex embeddings necessarily come in conjugate pairs.  The {bpref "nf.signature"}[signature] of a number field is determined by the number of real embeddings and the number of pairs of conjugate complex embeddings.

For $`K=\Q(a)`, where $`a` is an algebraic number with {bpref "nf.minimal_polynomial"}[minimal polynomial] $`f(X)`, each embedding $`\iota` is uniquely determined by the value $`z=\iota(a)`, which is one of the complex roots of $`f(X)`. The embedding is real if $`z\in\R` and complex if $`z\notin\R`.

Tau Ceti Review: [`RingHom`](https://taucetiproject.org/review/#/d/RingHom), [`NumberField.Embeddings.card`](https://taucetiproject.org/review/#/d/NumberField.Embeddings.card).

Depends on: {uses "nf"}[] {uses "nf.complex_embedding"}[] {uses "nf.degree"}[] {uses "nf.minimal_polynomial"}[] {uses "nf.real_embedding"}[] {uses "nf.signature"}[]
:::

:::definition "nf.frobenius_cycle_types" (lean := "NumberField.frobeniusCycleType, NumberField.fullCycleType_toPerm_eq_frobeniusCycleType, NumberField.frobeniusCycleType_congr, IsArithFrobAt, Ideal.inertiaDeg")
*Frobenius cycle types.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/nf.frobenius_cycle_types))

If $`K` is a degree $`n` extension of $`\mathbb{Q}`, $`\hat{K}` its normal closure and $`G=\text{Gal}(\hat{K}/\mathbb{Q})`, then $`G` acts on the set of $`n` embeddings of $`K\to \hat{K}` giving an embedding $`G\to S_n`.  Let $`\mathcal{O}_K` be the ring of integers of $`K` and $`p` a prime number.  Then

$$`p\mathcal{O}_K = P_1^{e_1}\cdots P_g^{e_g}`

where the $`P_i` are distinct prime ideals of $`\mathcal{O}_K`.  The prime $`p` is *unramified* if $`e_i=1` for all $`i`.

Suppose hereafter that $`p` is unramified. For each $`P_i`, there is a unique element
of $`G` that fixes $`P_i` and acts on the quotient $`\mathcal{O}_K/P_i` via the Frobenius automorphism $`x \mapsto x^p`; this element is the *Frobenius element* associated to $`P_i`. The Frobenius elements associated to the different $`P_i` are conjugate to each other, so their images in $`S_n` all have the same lengths of cycles in their disjoint cycle decompositions. This is the *Frobenius cycle type* of $`p`.

Alternatively, for each prime $`P_i`, its *residue degree* $`f_i` is defined by $`|\mathcal{O}_K/P_i| = p^{f_i}`.  The list of $`f_i` is the same partition of $`n` as the cycle decomposition described above.

Tau Ceti Review: [`IsArithFrobAt`](https://taucetiproject.org/review/#/d/IsArithFrobAt), [`Ideal.inertiaDeg`](https://taucetiproject.org/review/#/d/Ideal.inertiaDeg).
:::

:::definition "nf.fundamental_units" (lean := "NumberField.Units.fundSystem, NumberField.Units.basisModTorsion, NumberField.Units.exist_unique_eq_mul_prod")
*Fundamental units of a number field.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/nf.fundamental_units))

A minimal set of generators of a maximal torsion-free subgroup of the {bpref "nf.unit_group"}[unit group] of a {bpref "nf"}[number field] $`K` is called a set of *fundamental units* for $`K`.

Tau Ceti Review: [`NumberField.Units.fundSystem`](https://taucetiproject.org/review/#/d/NumberField.Units.fundSystem), [`NumberField.Units.exist_unique_eq_mul_prod`](https://taucetiproject.org/review/#/d/NumberField.Units.exist_unique_eq_mul_prod).

Depends on: {uses "nf"}[] {uses "nf.unit_group"}[]
:::

:::definition "nf.galois_closure" (lean := "IntermediateField.normalClosure, IsNormalClosure, IsGalois.normalClosure_of_isSeparable, IntermediateField.normalClosure_le_iff_of_normal")
*Galois closure of an extension.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/nf.galois_closure))

If $`K` is a {bpref "nf.separable"}[separable] algebraic extension of a field $`F`, then its *Galois closure* is the smallest extension field, in terms of inclusion, which contains $`K` and is Galois over $`F`.  If $`K=F(\alpha)` where $`\alpha` has irreducible polynomial $`f` over $`F`, then the Galois closure of $`K` is the splitting field of $`f` over $`F`.

Tau Ceti Review: [`IntermediateField.normalClosure`](https://taucetiproject.org/review/#/d/IntermediateField.normalClosure), [`IsNormalClosure`](https://taucetiproject.org/review/#/d/IsNormalClosure), [`IsGalois.normalClosure_of_isSeparable`](https://taucetiproject.org/review/#/d/IsGalois.normalClosure_of_isSeparable), [`IntermediateField.normalClosure_le_iff_of_normal`](https://taucetiproject.org/review/#/d/IntermediateField.normalClosure_le_iff_of_normal).

Depends on: {uses "nf.separable"}[]
:::

:::definition "nf.galois_group" (lean := "Polynomial.Gal, Polynomial.Gal.galActionHom, Polynomial.Gal.galActionHom_injective, TauCeti.galEquivNormalClosure")
*Galois group.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/nf.galois_group))

Let $`K` be a finite {bpref "nf.degree"}[degree] $`n` {bpref "nf.separable"}[separable extension] of a {bpref "ring.field"}[field] $`F`, and $`K^{gal}` be its
{bpref "nf.galois_closure"}[Galois (or normal) closure].
The *Galois group* for $`K/F` is the {bpref "lf.automorphism_group"}[automorphism group] $`\Aut(K^{gal}/F)`.

This automorphism group acts on the $`n` embeddings $`K\hookrightarrow K^{gal}` via composition.  As a result, we get an injection $`\Aut(K^{gal}/F)\hookrightarrow S_n`, which is well-defined up to the labelling of the $`n` embeddings, which corresponds to being well-defined up to conjugation in $`S_n`.

We use the notation $`\Gal(K/F)` for $`\Aut(K/F)` when $`K=K^{gal}`.

There is a {bpref "nf.galois_group.name"}[naming convention] for Galois groups up to degree $`47`.

Tau Ceti Review: [`Polynomial.Gal`](https://taucetiproject.org/review/#/d/Polynomial.Gal), [`Polynomial.Gal.galActionHom`](https://taucetiproject.org/review/#/d/Polynomial.Gal.galActionHom), [`Polynomial.Gal.galActionHom_injective`](https://taucetiproject.org/review/#/d/Polynomial.Gal.galActionHom_injective), [`TauCeti.galEquivNormalClosure`](https://taucetiproject.org/review/#/d/TauCeti.galEquivNormalClosure).

Depends on: {uses "lf.automorphism_group"}[] {uses "nf.degree"}[] {uses "nf.galois_closure"}[] {uses "nf.separable"}[] {uses "ring.field"}[]
:::

:::definition "nf.galois_group.gmodule_v4_type_i_i" (lean := "NumberField.Units.IsMazurUllomTypeI₁, NumberField.Units.QuadraticUnitFrame, NumberField.Units.QuadraticUnitFrame.unitClass, NumberField.Units.IsFundamentalUnit, NumberField.Units.IsMazurUllomType, NumberField.Units.existsUnique_isMazurUllomType, NumberField.Units.MazurUllomBasicType.rep, NumberField.Units.isMazurUllomBasicType_iff, NumberField.Units.MazurUllomBasicType.eq_of_equiv, NumberField.Units.exists_equiv_iff, TauCeti.NumberField.Units.torsion_eq_one_or_neg_one_of_isSemireal, NumberField.Units.isMazurUllomType_iff_forall")
*Galois module structure of Type I (i) for units in biquadratic number fields.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/nf.galois_group.gmodule_v4_type_i_i))

The notation follows Mazur and Ullom, Galois module structure of units in real biquadratic number fields, Acta Arithmetica 111.2 (2004) \[[10.4064/aa111-2-1](https://doi.org/10.4064/aa111-2-1), [MR:2039416](https://www.ams.org/mathscinet-getitem?mr=2039416)\].  There are four basic types, I-IV, which describe the structure of the units $`U` modulo roots of unity. The subtype describes the actual structure of the units. Type I (i) means that there is a generating set for $`U/\{\pm 1\}` consisting of fundamental units of the quadratic subfields.
:::

:::definition "nf.galois_group.gmodule_v4_type_i_ii" (lean := "NumberField.Units.IsMazurUllomTypeI₂, NumberField.Units.QuadraticUnitFrame, NumberField.Units.QuadraticUnitFrame.unitClass, NumberField.Units.IsFundamentalUnit, NumberField.Units.IsMazurUllomType, NumberField.Units.existsUnique_isMazurUllomType, NumberField.Units.MazurUllomBasicType.rep, NumberField.Units.isMazurUllomBasicType_iff, NumberField.Units.MazurUllomBasicType.eq_of_equiv, NumberField.Units.exists_equiv_iff, NumberField.Units.finrank_modTorsion_eq_three, NumberField.Units.isMazurUllomType_iff_forall")
*Galois module structure of Type I (ii) for units in biquadratic number fields.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/nf.galois_group.gmodule_v4_type_i_ii))

The notation follows Mazur and Ullom, Galois module structure of units in real biquadratic number fields, Acta Arithmetica 111.2 (2004) \[[10.4064/aa111-2-1](https://doi.org/10.4064/aa111-2-1), [MR:2039416](https://www.ams.org/mathscinet-getitem?mr=2039416)\]. There are four basic types, I-IV, which describe the structure of the units $`U` modulo roots of unity. The subtype describes the actual structure of the units. Type I (ii) means that there are fundamental units $`e_1,e_2,e_3` of the three quadratic subfields such that $`\sqrt{e_1},e_2,e_3` generate the rank 3 group $`U/\{\pm 1\}`.
:::

:::definition "nf.galois_group.gmodule_v4_type_i_iii" (lean := "NumberField.Units.IsMazurUllomTypeI₃, NumberField.Units.QuadraticUnitFrame, NumberField.Units.QuadraticUnitFrame.unitClass, NumberField.Units.IsFundamentalUnit, NumberField.Units.IsMazurUllomType, NumberField.Units.existsUnique_isMazurUllomType, NumberField.Units.MazurUllomBasicType.rep, NumberField.Units.isMazurUllomBasicType_iff, NumberField.Units.MazurUllomBasicType.eq_of_equiv, NumberField.Units.exists_equiv_iff, NumberField.Units.finrank_modTorsion_eq_three, NumberField.Units.isMazurUllomType_iff_forall")
*Galois module structure of Type I (iii) for units in biquadratic number fields.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/nf.galois_group.gmodule_v4_type_i_iii))

The notation follows Mazur and Ullom, Galois module structure of units in real biquadratic number fields, Acta Arithmetica 111.2 (2004) \[[10.4064/aa111-2-1](https://doi.org/10.4064/aa111-2-1), [MR:2039416](https://www.ams.org/mathscinet-getitem?mr=2039416)\]. There are four basic types, I-IV, which describe the structure of the units $`U` modulo roots of unity. The subtype describes the actual structure of the units. Type I (iii) means that there are fundamental units $`e_1,e_2,e_3` of the three quadratic subfields such that $`\sqrt{e_1},\sqrt{e_2},e_3` generate the rank 3 group $`U/\{\pm 1\}`.
:::

:::definition "nf.galois_group.gmodule_v4_type_ii_i" (lean := "NumberField.Units.IsMazurUllomTypeII₁, NumberField.Units.QuadraticUnitFrame, NumberField.Units.QuadraticUnitFrame.unitClass, NumberField.Units.IsFundamentalUnit, NumberField.Units.IsMazurUllomType, NumberField.Units.existsUnique_isMazurUllomType, NumberField.Units.MazurUllomBasicType.rep, NumberField.Units.isMazurUllomBasicType_iff, NumberField.Units.MazurUllomBasicType.eq_of_equiv, NumberField.Units.exists_equiv_iff, NumberField.Units.finrank_modTorsion_eq_three, NumberField.Units.isMazurUllomType_iff_forall")
*Galois module structure of Type II (i) for units in biquadratic number fields.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/nf.galois_group.gmodule_v4_type_ii_i))

The notation follows Mazur and Ullom, Galois module structure of units in real biquadratic number fields, Acta Arithmetica 111.2 (2004) \[[10.4064/aa111-2-1](https://doi.org/10.4064/aa111-2-1), [MR:2039416](https://www.ams.org/mathscinet-getitem?mr=2039416)\]. There are four basic types, I-IV, which describe the structure of the units $`U` modulo roots of unity. The subtype describes the actual structure of the units. Type II (i) means that there are fundamental units $`e_1,e_2,e_3` of the three quadratic subfields such that $`\sqrt{e_1e_2},e_2,e_3` generate the rank 3 group $`U/\{\pm 1\}`.
:::

:::definition "nf.galois_group.gmodule_v4_type_ii_ii" (lean := "NumberField.Units.IsMazurUllomTypeII₂, NumberField.Units.QuadraticUnitFrame, NumberField.Units.QuadraticUnitFrame.unitClass, NumberField.Units.IsFundamentalUnit, NumberField.Units.IsMazurUllomType, NumberField.Units.existsUnique_isMazurUllomType, NumberField.Units.MazurUllomBasicType.rep, NumberField.Units.isMazurUllomBasicType_iff, NumberField.Units.MazurUllomBasicType.eq_of_equiv, NumberField.Units.exists_equiv_iff, NumberField.Units.finrank_modTorsion_eq_three, NumberField.Units.isMazurUllomType_iff_forall")
*Galois module structure of Type II (ii) for units in biquadratic number fields.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/nf.galois_group.gmodule_v4_type_ii_ii))

The notation follows Mazur and Ullom, Galois module structure of units in real biquadratic number fields, Acta Arithmetica 111.2 (2004) \[[10.4064/aa111-2-1](https://doi.org/10.4064/aa111-2-1), [MR:2039416](https://www.ams.org/mathscinet-getitem?mr=2039416)\]. There are four basic types, I-IV, which describe the structure of the units $`U` modulo roots of unity. The subtype describes the actual structure of the units. Type II (ii) means that there are fundamental units $`e_1,e_2,e_3` of the three quadratic subfields such that $`\sqrt{e_1e_2},e_2,\sqrt{e_3}` generate the rank 3 group $`U/\{\pm 1\}`.
:::

:::definition "nf.galois_group.gmodule_v4_type_iii" (lean := "NumberField.Units.IsMazurUllomTypeIII, NumberField.Units.QuadraticUnitFrame, NumberField.Units.QuadraticUnitFrame.unitClass, NumberField.Units.IsFundamentalUnit, NumberField.Units.IsMazurUllomType, NumberField.Units.existsUnique_isMazurUllomType, NumberField.Units.MazurUllomBasicType.rep, NumberField.Units.isMazurUllomBasicType_iff, NumberField.Units.MazurUllomBasicType.eq_of_equiv, NumberField.Units.exists_equiv_iff, NumberField.Units.finrank_modTorsion_eq_three, NumberField.Units.isMazurUllomType_iff_forall")
*Galois module structure of Type III for units in biquadratic number fields.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/nf.galois_group.gmodule_v4_type_iii))

The notation follows Mazur and Ullom, Galois module structure of units in real biquadratic number fields, Acta Arithmetica 111.2 (2004) \[[10.4064/aa111-2-1](https://doi.org/10.4064/aa111-2-1), [MR:2039416](https://www.ams.org/mathscinet-getitem?mr=2039416)\]. There are four basic types, I-IV, which describe the structure of the units $`U` modulo roots of unity. The subtype describes the actual structure of the units. Type III means that there are fundamental units $`e_1,e_2,e_3` of the three quadratic subfields such that $`\sqrt{e_1e_2},\sqrt{e_2e_3},\sqrt{e_3e_1}` generate the rank 3 group $`U/\{\pm 1\}`.
:::

:::definition "nf.galois_group.gmodule_v4_type_iv" (lean := "NumberField.Units.IsMazurUllomTypeIV, NumberField.Units.QuadraticUnitFrame, NumberField.Units.QuadraticUnitFrame.unitClass, NumberField.Units.IsFundamentalUnit, NumberField.Units.IsMazurUllomType, NumberField.Units.existsUnique_isMazurUllomType, NumberField.Units.MazurUllomBasicType.rep, NumberField.Units.isMazurUllomBasicType_iff, NumberField.Units.MazurUllomBasicType.eq_of_equiv, NumberField.Units.exists_equiv_iff, NumberField.Units.finrank_modTorsion_eq_three, NumberField.Units.isMazurUllomType_iff_forall")
*Galois module structure of Type IV for units in biquadratic number fields.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/nf.galois_group.gmodule_v4_type_iv))

The notation follows Mazur and Ullom, Galois module structure of units in real biquadratic number fields, Acta Arithmetica 111.2 (2004) \[[10.4064/aa111-2-1](https://doi.org/10.4064/aa111-2-1), [MR:2039416](https://www.ams.org/mathscinet-getitem?mr=2039416)\]. There are four basic types, I-IV, which describe the structure of the units $`U` modulo roots of unity. The subtype describes the actual structure of the units. Type IV means that there are fundamental units $`e_1,e_2,e_3` of the three quadratic subfields such that $`\sqrt{e_1e_2e_3},e_2,e_3` generate the rank 3 group $`U/\{\pm 1\}`.
:::

:::definition "nf.galois_group.name" (lean := "Polynomial.Gal.galActionHom, Polynomial.exists_card_rootSet_eq_six_and_nonempty_gal_mulEquiv, Polynomial.galXPowThreeSubTwoMulEquiv, Polynomial.bijective_galActionHom_X_pow_three_sub_two, Polynomial.card_rootSet_X_pow_three_sub_two, TauCeti.hasGaloisLabel_X_pow_three_sub_two, Polynomial.galMinpolySplittingFieldXPowThreeSubTwoMulEquiv, Polynomial.card_rootSet_minpoly_splittingField_X_pow_three_sub_two")
*Galois group of a number field -- naming convention.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/nf.galois_group.name))

Each Galois group is identified by its {bpref "gg.degree"}[degree] and an index called its {bpref "gg.tnumber"}[T-number].  This specifies both the abstract group and a faithful transitive permutation of that group.  One may search for a group in the form $`n`T$`t` where $`n` is the degree and $`t` is the T-number.  The search results will then only show fields where the Galois group matches the requested permutation representation.

For familiar groups one can use short names of the form <code>Cj</code>
 <code>Dj</code>, <code>Sj</code>, <code>Aj</code> ($`1\leq j\leq 47`), for cyclic, dihedral, symmetric, and alternating groups, or from the table below.

An abstract group may have more than one
representation as a Galois group.  Correspondingly, the familiar
symbol for a group may represent several
Galois groups.  When searching for fields using the name of an abstract group, e.g., <code>S3</code>, the results may contain fields with different degrees and permutation representations.

Tau Ceti Review: [`Polynomial.Gal.galActionHom`](https://taucetiproject.org/review/#/d/Polynomial.Gal.galActionHom), [`TauCeti.hasGaloisLabel_X_pow_three_sub_two`](https://taucetiproject.org/review/#/d/TauCeti.hasGaloisLabel_X_pow_three_sub_two).

Depends on: {uses "gg.degree"}[] {uses "gg.tnumber"}[]
:::

:::definition "nf.galois_root_discriminant" (lean := "NumberField.rootDiscr, IntermediateField.normalClosure, IsNormalClosure")
*Galois root discriminant.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/nf.galois_root_discriminant))

The *Galois root discriminant* of a {bpref "nf"}[number field] is the {bpref "nf.root_discriminant"}[root discriminant] of its {bpref "nf.galois_closure"}[Galois closure].

Tau Ceti Review: [`IntermediateField.normalClosure`](https://taucetiproject.org/review/#/d/IntermediateField.normalClosure), [`IsNormalClosure`](https://taucetiproject.org/review/#/d/IsNormalClosure).

Depends on: {uses "nf"}[] {uses "nf.galois_closure"}[] {uses "nf.root_discriminant"}[]
:::

:::definition "nf.galois_search" (lean := "Polynomial.Gal, Polynomial.Gal.galActionHom, Polynomial.Gal.galActionHom_injective, TauCeti.galEquivNormalClosure")
*Galois group.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/nf.galois_search))

{bpref "nf.galois_group"}[]

To specify a Galois group, you can give its {bpref "group.small_group_label"}[GAP id] (e.g. \[8,3\] or \[16,7\]), a {bpref "nf.galois_group.name"}[name] (e.g. C5 or S12) or a {bpref "gg.label"}[transitive group label] (e.g. 7T2 or 11T5).

Tau Ceti Review: [`Polynomial.Gal`](https://taucetiproject.org/review/#/d/Polynomial.Gal), [`Polynomial.Gal.galActionHom`](https://taucetiproject.org/review/#/d/Polynomial.Gal.galActionHom), [`Polynomial.Gal.galActionHom_injective`](https://taucetiproject.org/review/#/d/Polynomial.Gal.galActionHom_injective), [`TauCeti.galEquivNormalClosure`](https://taucetiproject.org/review/#/d/TauCeti.galEquivNormalClosure).

Depends on: {uses "gg.label"}[] {uses "group.small_group_label"}[] {uses "nf.galois_group"}[] {uses "nf.galois_group.name"}[]
:::

:::definition "nf.generator" (lean := "IntermediateField.adjoin, IntermediateField.adjoinRootEquivAdjoin, Field.exists_primitive_element")
*Generator of a number field.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/nf.generator))

A *generator* of a {bpref "nf"}[number field] $`K` is an element $`a\in K` such that $`K=\Q(a)`.
The {bpref "nf.minimal_polynomial"}[minimal polynomial] of a generator is a {bpref "nf.defining_polynomial"}[defining polynomial] for $`K`.

Tau Ceti Review: [`IntermediateField.adjoin`](https://taucetiproject.org/review/#/d/IntermediateField.adjoin), [`IntermediateField.adjoinRootEquivAdjoin`](https://taucetiproject.org/review/#/d/IntermediateField.adjoinRootEquivAdjoin), [`Field.exists_primitive_element`](https://taucetiproject.org/review/#/d/Field.exists_primitive_element).

Depends on: {uses "nf"}[] {uses "nf.defining_polynomial"}[] {uses "nf.minimal_polynomial"}[]
:::

:::definition "nf.ideal.label.hmf"
*Hilbert modular form convention for the label of a number field ideal.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/nf.ideal.label.hmf))

In the Hilbert modular form pages, an ideal $`I` of a number field is represented by the label $`[N,m,\alpha]`, where $`N` is the absolute norm of the ideal, $`m` is the smallest rational integer in the ideal, and $`\alpha` is an element chosen so that $`(m,\alpha)=I`.

*Partially formalised*: the Work tracker says what is missing. Declarations (LeanBridge · Mathlib): `Ideal.IsHMFLabel`, `Ideal.isHMFLabel_iff`, `Ideal.exists_isHMFLabel`, `Ideal.IsHMFLabel.eq`, `Int.absNorm_under_eq_sInf`.
:::

:::definition "nf.ideal_class_group" (lean := "ClassGroup, NumberField.RingOfIntegers.instFintypeClassGroup, AddCommGroup.exists_isChain_dvd_addEquiv_pi_zmod")
*Ideal class group of a number field.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/nf.ideal_class_group))

The *ideal class group* of a {bpref "nf"}[number field] $`K` with {bpref "nf.ring_of_integers"}[ring of integers] $`O_K` is the group of equivalence classes of ideals, given by the quotient of the multiplicative group of all {bpref "ring.fractional_ideal"}[fractional ideals] of $`O_K` by the subgroup of {bpref "ring.principal_fractional_ideal"}[principal fractional ideals].

Since $`K` is a {bpref "nf"}[number field], the ideal class group of $`K` is a finite abelian group, and so has the structure of a product of cyclic groups encoded by a finite list $`[a_1,\dots,a_n]`, where the $`a_i` are positive integers with $`a_i\mid a_{i+1}` for $`1\leq i < n`.

Tau Ceti Review: [`ClassGroup`](https://taucetiproject.org/review/#/d/ClassGroup).

Depends on: {uses "nf"}[] {uses "nf.ring_of_integers"}[] {uses "ring.fractional_ideal"}[] {uses "ring.principal_fractional_ideal"}[]
:::

:::definition "nf.ideal_labels" (lean := "NumberField.lmfdbIdealLabel, NumberField.idealLabel, NumberField.IdealLT, NumberField.idealLabel_injective, NumberField.primeKey, NumberField.padicFactor")
*Ideal labels.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/nf.ideal_labels))

In the LMFDB ideals in rings of integers of number fields are identified using the labeling system developed by John Cremona, Aurel Page and Andrew Sutherland \[[arXiv:2005.09491](https://arxiv.org/abs/2005.09491)\].

In a number field $`K`, each nonzero ideal $`I` of its ring of integers $`\mathcal{O}_K` is assigned an *ideal label* of the form $`\texttt{N.i}`, where $`N` and $`i` are positive integers, in which $`N:=[\mathcal{O}_K:I]` is the norm of the ideal and $`i` is the index of the ideal in a sorted list of all ideals of norm $`N`.  Once an integral primitive element $`\alpha` for the field $`K` is fixed, the ordering of ideals of the same norm is defined in a deterministic fashion (involving no arbitrary choices).

In the LMFDB we always represent number fields as $`K = \mathbb{Q}[X]/(g(X))` where $`g` is the unique monic integral polynomial which satisfies the {bpref "nf.polredabs"}[polredabs] condition. In this representation the image of $`X` under the quotient map $`\mathbb{Q}[X]\rightarrow\mathbb{Q}[X]/(g(X))` is a canonical integral primitive element $`\alpha` for $`K`.  Fixing this element determines a unique ordering of all $`\mathcal{O}_K`-ideals of the same norm.

Depends on: {uses "nf.polredabs"}[]
:::

:::definition "nf.index" (lean := "TauCeti.GlobalNumberFields.NumberFieldOrder.index, TauCeti.GlobalNumberFields.NumberFieldOrder.index_def, TauCeti.GlobalNumberFields.NumberFieldOrder")
*Index of an order.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/nf.index))

Let $`\mathcal{O}` be an {bpref "nf.order"}[order] in a {bpref "nf"}[number field] $`K`. The index of $`\mathcal{O}` is its index as a sublattice of the {bpref "nf.ring_of_integers"}[ring of integers] of $`K`.

Tau Ceti Review: [`TauCeti.GlobalNumberFields.NumberFieldOrder.index`](https://taucetiproject.org/review/#/d/TauCeti.GlobalNumberFields.NumberFieldOrder.index), [`TauCeti.GlobalNumberFields.NumberFieldOrder.index_def`](https://taucetiproject.org/review/#/d/TauCeti.GlobalNumberFields.NumberFieldOrder.index_def), [`TauCeti.GlobalNumberFields.NumberFieldOrder`](https://taucetiproject.org/review/#/d/TauCeti.GlobalNumberFields.NumberFieldOrder).

Depends on: {uses "nf"}[] {uses "nf.order"}[] {uses "nf.ring_of_integers"}[]
:::

:::definition "nf.inertial_height_function" (lean := "NumberField.WeightFunction, NumberField.WeightFunction.localHeight, NumberField.WeightFunction.inertialHeight, NumberField.WeightFunction.localHeight_eq, Padic.finite_continuousMonoidHom_absoluteGaloisGroup, NumberField.WeightFunction.finite_mulSupport_inertialHeight, NumberField.WeightFunction.inertialHeight_pos, NumberField.WeightFunction.inertialHeight_indicator_eq_finprod_ramifiedPrimes, NumberField.forall_apply_map_eq_one_iff_notMem_ramifiedPrimes")
*Inertial height function.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/nf.inertial_height_function))

Let $`G` be a finite group. A *weight function* on $`G` is a a function $`w:G \to \R_{\geq 0}` such that:

1. $`w(g) = 0` if and only if $`g` equals the identity element of $`G`.
2. $`w(h g h^{-1}) = w(g)` for all $`g,h \in G`, i.e. $`w` is invariant under conjugacy.
3. $`w(g^n) = w(g)` for all $`g \in G` and all natural numbers $`n` with $`n \nmid \#G`, i.e. $`w` is invariant under invertible powering.

Let $`p` be a prime with $`p \nmid \#G` and $`\Gamma_{\Q_p}` the absolute Galois group of $`\Q_p`. We define the *local height function* associated to $`w` to be

$$`H_{w,p}: \Hom(\Gamma_{\Q_p}, G) \to \R_{>0}, \quad \varphi \mapsto w(\varphi(\tau_p))`

where $`\tau_p` is any choice of generator of the tame inertia group of $`\Gamma_{\Q_p}`.

For $`p \mid \#G`, we take $`H_p: \Hom(\Gamma_{\Q_p}, G) \to \R_{>0}` to be any positive function on the finite set $`\Hom(\Gamma_{\Q_p}, G)`. We define the associated *inertial height function* to be

$$`H: \Hom(\Gamma_{\Q}, G) \to \R_{>0}, \quad \varphi \mapsto \prod_{p \mid \#G} H_p(\varphi) \prod_{p \mid \#G} H_{w,p}(\varphi)`

the product of local heights.

For example taking the weight function $`w` with $`w(g) = 1` for all non-identity elements $`g \in G`, an associated inertial height function is the *radical discriminant*: the product of primes which are ramified in the corresponding number field.

More general weight functions can be considered over more general base number fields. See ??? for further details.
:::

:::definition "nf.inessential_prime" (lean := "TauCeti.NumberField.IntegralPrimitiveElement.index, TauCeti.NumberField.IsCommonIndexDivisor")
*Inessential prime.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/nf.inessential_prime))

An *inessential prime* of a {bpref "nf"}[number field] is a prime divisor of its {bpref "nf.zk_index"}[index].

Tau Ceti Review: [`TauCeti.NumberField.IntegralPrimitiveElement.index`](https://taucetiproject.org/review/#/d/TauCeti.NumberField.IntegralPrimitiveElement.index), [`TauCeti.NumberField.IsCommonIndexDivisor`](https://taucetiproject.org/review/#/d/TauCeti.NumberField.IsCommonIndexDivisor).

Depends on: {uses "nf"}[] {uses "nf.zk_index"}[]
:::

:::definition "nf.integral" (lean := "IsIntegral")
*Integral elements.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/nf.integral))

An element of a {bpref "nf"}[number field] $`K` is *integral* if it is {bpref "ring.integral"}[integral] over $`\Z`.

Tau Ceti Review: [`IsIntegral`](https://taucetiproject.org/review/#/d/IsIntegral).

Depends on: {uses "nf"}[] {uses "ring.integral"}[]
:::

:::definition "nf.integral_basis" (lean := "NumberField.RingOfIntegers.basis, NumberField.integralBasis, NumberField.integralBasis_apply")
*Integral basis of a number field.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/nf.integral_basis))

An *integral basis* of a {bpref "nf"}[number field] $`K` is a $`\mathbb{Z}`-basis for the {bpref "nf.ring_of_integers"}[ring of integers] of $`K`.  This is also a $`\mathbb{Q}`-basis for $`K`.

Tau Ceti Review: [`NumberField.RingOfIntegers.basis`](https://taucetiproject.org/review/#/d/NumberField.RingOfIntegers.basis).

Depends on: {uses "nf"}[] {uses "nf.ring_of_integers"}[]
:::

:::definition "nf.intermediate_fields" (lean := "IntermediateField.IsProper, IntermediateField, IntermediateField.isProper_iff_ne")
*Intermediate fields.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/nf.intermediate_fields))

For a number field $`K`, *intermediate fields* $`F` are fields with $`\Q\subsetneqq F \subsetneqq K`.

Tau Ceti Review: [`IntermediateField`](https://taucetiproject.org/review/#/d/IntermediateField).
:::

:::definition "nf.is_galois" (lean := "IsGalois, IsGalois.tfae")
*Is a Galois extension.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/nf.is_galois))

Let $`F` be a subfield of $`K`,

$$`\Aut(K/F)=\{ \sigma:K\to K\mid \sigma(a)=a \text{ for all } a\in F \text{ and } \sigma \text{ is a ring homomorphism}\},`

and

$$`K^{\Aut(K/F)} = \{ a\in K \mid \sigma(a)=a\}.`

Then $`K` is *Galois* over $`F` if $`K^{\Aut(K/F)} = F`.

Tau Ceti Review: [`IsGalois`](https://taucetiproject.org/review/#/d/IsGalois).
:::

:::definition "nf.label"
*Number field label.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/nf.label))

Each (global) number field has a unique label of the form d.r.D.i where
<ul>
<li>$`d` is the {bpref "nf.degree"}[degree];
<li>$`r` is the real signature;  the full {bpref "nf.signature"}[signature] is therefore $`[r,(d-r)/2]`;
<li>$`D` is the absolute value of the {bpref "nf.discriminant"}[discriminant];
<li>$`i` is the index, counting from 1.  This is in case there is more than one
  field with the same signature and absolute value of the
  discriminant: for example [4.0.1008.1](/NumberField/4.0.1008.1) and [4.0.1008.2](/NumberField/4.0.1008.2).
</ul>
The discriminant portion of the label can take the form $`a_1` e $`\epsilon_1` \textit\{ $`a}2` e $`\epsilon_2` _$`\cdots`_ $`a_k` e $`\epsilon_k` to mean the absolute value of the
discriminant equals $`a_1^{\epsilon_1}a_2^{\epsilon_2}\cdots a_k^{\epsilon_k}`.  The separators are the letter e and the underscore symbol.

*Partially formalised*: the Work tracker says what is missing. Declarations (LeanBridge): `NumberField.labelPrefix`, `NumberField.labelPrefix_eq_iff`, `NumberField.labelPrefix_eq_of_algEquiv`, `NumberField.finite_setOfPred_labelPrefix_eq`, `NumberField.nrComplexPlaces_eq_finrank_sub_nrRealPlaces_div_two`.

Depends on: {uses "nf.degree"}[] {uses "nf.discriminant"}[] {uses "nf.signature"}[]
:::

:::definition "nf.local_algebra" (lean := "TensorProduct, Padic, Algebra.Etale.baseChange, Algebra.Etale.iff_exists_algEquiv_prod")
*Local algebra.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/nf.local_algebra))

Given a global {bpref "nf"}[number field] $`K` and a prime $`p`, the *local algebra* for $`K` is $`K\otimes \Q_p`.  This is a finite {bpref "nf.separable_algebra"}[separable algebra] over $`\Q_p` which is isomorphic to a finite direct product of finite extension fields of $`\Q_p`.

Tau Ceti Review: [`TensorProduct`](https://taucetiproject.org/review/#/d/TensorProduct), [`Padic`](https://taucetiproject.org/review/#/d/Padic), [`Algebra.Etale.baseChange`](https://taucetiproject.org/review/#/d/Algebra.Etale.baseChange), [`Algebra.Etale.iff_exists_algEquiv_prod`](https://taucetiproject.org/review/#/d/Algebra.Etale.iff_exists_algEquiv_prod).

Depends on: {uses "nf"}[] {uses "nf.separable_algebra"}[]
:::

:::definition "nf.max_p" (lean := "NumberField.ramifiedPrimes, NumberField.finite_ramifiedPrimes, NumberField.ramifiedPrimes_rat, NumberField.ramifiedPrimes_nonempty_iff")
*Maximum ramified prime.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/nf.max_p))

If $`K` is a {bpref "nf"}[number field], the *maximum ramified prime* is simply the largest prime {bpref "nf.ramified_primes"}[ramified] in $`K`.  By convention, we take this to be $`0` for $`\Q`, the unique unramified extension of $`\Q`.

Tau Ceti Review: [`NumberField.ramifiedPrimes`](https://taucetiproject.org/review/#/d/NumberField.ramifiedPrimes), [`NumberField.finite_ramifiedPrimes`](https://taucetiproject.org/review/#/d/NumberField.finite_ramifiedPrimes), [`NumberField.ramifiedPrimes_rat`](https://taucetiproject.org/review/#/d/NumberField.ramifiedPrimes_rat).

Depends on: {uses "nf"}[] {uses "nf.ramified_primes"}[]
:::

:::definition "nf.maximal_cm_subfield" (lean := "NumberField.maximalCMSubfield, NumberField.isCMField_maximalCMSubfield_iff, NumberField.IsCMField.le_maximalCMSubfield, NumberField.IsCMField.eq_maximalCMSubfield, NumberField.maximalCMSubfield_eq_maximalRealSubfield_iff")
*Maximal CM subfield.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/nf.maximal_cm_subfield))

The *maximal CM subfield* of a {bpref "nf"}[number field] is the largest subfield by {bpref "nf.degree"}[degree] which is a {bpref "nf.cm_field"}[CM field].

Depends on: {uses "nf"}[] {uses "nf.cm_field"}[] {uses "nf.degree"}[]
:::

:::definition "nf.minimal_polynomial" (lean := "minpoly, minpoly.unique, minpoly.irreducible")
*Minimal polynomial.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/nf.minimal_polynomial))

The *minimal polynomial* of an element $`a` in a {bpref "nf"}[number field] $`K` is the unique monic polynomial $`f(X)\in\Q[X]` of minimal degree such that $`f(a)=0`. It is necessarily irreducible over $`\Q.`

Tau Ceti Review: [`minpoly`](https://taucetiproject.org/review/#/d/minpoly), [`minpoly.irreducible`](https://taucetiproject.org/review/#/d/minpoly.irreducible).

Depends on: {uses "nf"}[]
:::

:::definition "nf.minimal_sibling"
*Minimal sibling.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/nf.minimal_sibling))

The *minimal sibling* of a {bpref "nf"}[number field] is a {bpref "nf.sibling"}[sibling] that is minimal with respect to the following quantities considered in order:

- its {bpref "nf.degree"}[degree]

- the {bpref "gg.tnumber"}[T-number] of its {bpref "nf.galois_group"}[Galois group]

- the absolute value of its {bpref "nf.discriminant"}[discriminant]

- the vector $`(a_0, a_1, \ldots, a_{n-1})` of coefficients of its {bpref "nf.defining_polynomial.normalization"}[normalized defining polynomial]

$`x^n+a_{n-1} x^{n-1}+\cdots +a_0`

*Partially formalised*: the Work tracker says what is missing. Declarations (LeanBridge): `NumberField.IsMinimalSibling`, `NumberField.siblingKey`, `NumberField.TNumbering`, `NumberField.exists_isMinimalSibling`, `NumberField.IsMinimalSibling.nonempty_algEquiv`.

Depends on: {uses "nf"}[] {uses "nf.degree"}[] {uses "nf.discriminant"}[] {uses "nf.galois_group"}[] {uses "nf.sibling"}[]
:::

:::definition "nf.monogenic" (lean := "TauCeti.NumberField.IsMonogenic")
*Monogenic field.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/nf.monogenic))

A {bpref "nf"}[number field] $`K` is *monogenic* if its {bpref "nf.ring_of_integers"}[ring of integers] $`\mathcal{O}_K` equals $`\Z[\alpha]` for some $`\alpha \in \mathcal{O}_K`.

Tau Ceti Review: [`TauCeti.NumberField.IsMonogenic`](https://taucetiproject.org/review/#/d/TauCeti.NumberField.IsMonogenic).

Depends on: {uses "nf"}[] {uses "nf.ring_of_integers"}[]
:::

:::definition "nf.monomial_order" (lean := "TauCeti.GlobalNumberFields.NumberFieldOrder, TauCeti.GlobalNumberFields.NumberFieldOrder.IsMonomial, TauCeti.GlobalNumberFields.NumberFieldOrder.isIntegral_of_toSubalgebra_eq_adjoin, TauCeti.GlobalNumberFields.NumberFieldOrder.primitive_element_of_toSubalgebra_eq_adjoin, TauCeti.GlobalNumberFields.NumberFieldOrder.isMonomial_iff")
*Monomial order.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/nf.monomial_order))

A *monomial order* in a {bpref "nf"}[number field] $`K` is an {bpref "nf.order"}[order] of the form $`\Z[\alpha]`, where $`\alpha` is an element of $`K`. The element $`\alpha` is necessarily both an {bpref "nf.ring_of_integers"}[algebraic integer] and a {bpref "nf.primitive_element"}[primitive element] for $`K`.

Tau Ceti Review: [`TauCeti.GlobalNumberFields.NumberFieldOrder`](https://taucetiproject.org/review/#/d/TauCeti.GlobalNumberFields.NumberFieldOrder).

Depends on: {uses "nf"}[] {uses "nf.order"}[] {uses "nf.ring_of_integers"}[]
:::

:::definition "nf.multiplicative_gal_module" (lean := "TauCeti.NumberField.Units.unitLatticeSubrep, TauCeti.NumberField.Units.logSpaceRep, NumberField.Units.unitLattice, NumberField.Units.logEmbedding, NumberField.Units.dirichletUnitTheorem.logEmbedding_ker")
*Multiplicative Galois Module Structure.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/nf.multiplicative_gal_module))

Let $`K` be a number field with Galois closure $`K^{gal}` and $`U` be the group of units of the ring of integers of $`K^{gal}`. Let $`\mu \subset U` be the subgroup of roots of unity which lie in $`K^{gal}`.  Let $`M=U/\mu` be the units modulo its torsion subgroup. This is a lattice which is a module for $`\Z[G]` where $`G=\textrm{Gal}(K^{gal}/\Q)`. We give a decomposition of $`M` as a direct sum of indecomposable submodules.

Tau Ceti Review: [`TauCeti.NumberField.Units.unitLatticeSubrep`](https://taucetiproject.org/review/#/d/TauCeti.NumberField.Units.unitLatticeSubrep), [`TauCeti.NumberField.Units.logSpaceRep`](https://taucetiproject.org/review/#/d/TauCeti.NumberField.Units.logSpaceRep), [`NumberField.Units.unitLattice`](https://taucetiproject.org/review/#/d/NumberField.Units.unitLattice), [`NumberField.Units.logEmbedding`](https://taucetiproject.org/review/#/d/NumberField.Units.logEmbedding), [`NumberField.Units.dirichletUnitTheorem.logEmbedding_ker`](https://taucetiproject.org/review/#/d/NumberField.Units.dirichletUnitTheorem.logEmbedding_ker).
:::

:::definition "nf.narrow_class_group" (lean := "NumberField.IsTotallyPositive, NumberField.NarrowClassGroup, NumberField.NarrowClassGroup.toClassGroup, NumberField.narrowPrincipalSubgroup, NumberField.NarrowClassGroup.instFinite")
*Narrow class group.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/nf.narrow_class_group))

The *narrow class group* (also called the *strict class group*) of a {bpref "nf"}[number field] $`K` is the group of equivalence classes of ideals, given by the quotient of the multiplicative group of all fractional ideals of $`K` by the subgroup of principal fractional ideals which have a {bpref "nf.totally_positive"}[totally positive] generator.  It is a
finite abelian group whose order is the {bpref "nf.narrow_class_number"}[narrow class number].

Tau Ceti Review: [`NumberField.IsTotallyPositive`](https://taucetiproject.org/review/#/d/NumberField.IsTotallyPositive), [`NumberField.NarrowClassGroup`](https://taucetiproject.org/review/#/d/NumberField.NarrowClassGroup), [`NumberField.NarrowClassGroup.toClassGroup`](https://taucetiproject.org/review/#/d/NumberField.NarrowClassGroup.toClassGroup), [`NumberField.narrowPrincipalSubgroup`](https://taucetiproject.org/review/#/d/NumberField.narrowPrincipalSubgroup).

Depends on: {uses "nf"}[] {uses "nf.totally_positive"}[]
:::

:::definition "nf.narrow_class_number" (lean := "NumberField.NarrowClassGroup, NumberField.NarrowClassGroup.exists_card_eq_card_classGroup_mul_two_pow, NumberField.NarrowClassGroup.toClassGroupEquiv")
*Narrow class number.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/nf.narrow_class_number))

The *narrow class number* (also called the *strict class number*) of an {bpref "nf"}[algebraic number field] is the order of its {bpref "nf.narrow_class_group"}[narrow class group].
Since the ordinary {bpref "nf.ideal_class_group"}[ideal class group] is a quotient of the {bpref "nf.narrow_class_group"}[narrow class group], the narrow class number is a multiple of the {bpref "nf.class_number"}[class number].  Moreover, the ratio is a power of $`2`. The two class numbers are the same in many cases, for example when the number field is {bpref "nf.totally_imaginary"}[totally complex].

Tau Ceti Review: [`NumberField.NarrowClassGroup`](https://taucetiproject.org/review/#/d/NumberField.NarrowClassGroup).

Depends on: {uses "nf"}[] {uses "nf.class_number"}[] {uses "nf.ideal_class_group"}[] {uses "nf.narrow_class_group"}[] {uses "nf.totally_imaginary"}[]
:::

:::definition "nf.nickname" (lean := "IsCyclotomicExtension, NumberField.maximalRealSubfield, IsPrimitiveRoot.maximalRealSubfield_eq_adjoin_add_inv, IsPrimitiveRoot.add_inv_mem_maximalRealSubfield, TauCeti.IsCyclotomicExtension.Rat.toSubfield_fixedField_zpowers_galEquivZMod_symm_neg_one")
*Number field nicknames.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/nf.nickname))

The LMFDB supports *nicknames*, short human-readable names for
various fields.  Examples include:

- "$`\texttt{Q}`", for the rationals $`\mathbb{Q}`,

- "$`\texttt{Qi}`", for $`\mathbb{Q}(i)`,

- "$`\texttt{QsqrtN}`", for $`\mathbb{Q}(\sqrt{N})`, as in Qsqrt-5 for $`\mathbb{Q}(\sqrt{-5})`,

- "$`\texttt{QzetaN}`", for $`\mathbb{Q}(\zeta_N)`, where $`\zeta_N` is a primitive $`N`th root of unity,

- "$`\texttt{QzetaN+}`", for $`\mathbb{Q}(\zeta_N)^+`; i.e. the maximal real subfield of $`\mathbb{Q}(\zeta_N)` (equivalently, the field $`\mathbb{Q}(\zeta_N + \zeta_N^{-1})`).

- more generally, "$`\texttt{Q(s1, s2, ... ,sk)}`", for the field generated by algebraic numbers $`s_1,s_2,\dots,s_k`.

In the general syntax, each $`\texttt{si}` may be built using the functions $`\texttt{sqrt}` (or $`\texttt{root}`) and $`\texttt{cbrt}`, together with the usual arithmetic operations $`\texttt{+}`, $`\texttt{-}`, $`\texttt{*}`, $`\texttt{/}`, ^, and parentheses.  The usual constants $`\texttt{i}`, $`\texttt{zetaN}` and $`\texttt{phi}` (for $`(1 + \sqrt{5})/2`) are also supported.  Some examples include:  "$`\texttt{Q(sqrt2,sqrt3)}`", "$`\texttt{Q(sqrt(1+sqrt2))}`","$`\texttt{Q(cbrt(1+zeta7))}`", and "$`\texttt{Q(5}`^$`\texttt{(1/12))}`".

Tau Ceti Review: [`IsCyclotomicExtension`](https://taucetiproject.org/review/#/d/IsCyclotomicExtension), [`NumberField.maximalRealSubfield`](https://taucetiproject.org/review/#/d/NumberField.maximalRealSubfield), [`TauCeti.IsCyclotomicExtension.Rat.toSubfield_fixedField_zpowers_galEquivZMod_symm_neg_one`](https://taucetiproject.org/review/#/d/TauCeti.IsCyclotomicExtension.Rat.toSubfield_fixedField_zpowers_galEquivZMod_symm_neg_one).
:::

:::definition "nf.order" (lean := "TauCeti.GlobalNumberFields.NumberFieldOrder, TauCeti.GlobalNumberFields.maximalNumberFieldOrder, TauCeti.GlobalNumberFields.NumberFieldOrder.le_ringOfIntegers")
*Order.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/nf.order))

An *order* in a {bpref "nf"}[number field] $`K` is a subring of $`K` which is also a lattice in $`K`. Every order in $`K` is contained in the ring of integers of $`K`, which is itself an order in $`K`; for this reason, the ring of integers is sometimes called the _maximal order_.

Example: $`\Z[\sqrt{5}]` is an order in $`K=\Q(\sqrt{5})`. However, it is not maximal, since the maximal order (i.e. ring of integers) of $`K` is $`\Z\left[\frac{1+\sqrt{5}}2\right]`.

Tau Ceti Review: [`TauCeti.GlobalNumberFields.NumberFieldOrder`](https://taucetiproject.org/review/#/d/TauCeti.GlobalNumberFields.NumberFieldOrder), [`TauCeti.GlobalNumberFields.maximalNumberFieldOrder`](https://taucetiproject.org/review/#/d/TauCeti.GlobalNumberFields.maximalNumberFieldOrder).

Depends on: {uses "nf"}[]
:::

:::definition "nf.padic_completion" (lean := "IsDedekindDomain.HeightOneSpectrum.adicCompletion, IsDedekindDomain.HeightOneSpectrum.isFractionRing_adicCompletion, IsDedekindDomain.HeightOneSpectrum.dist_toAbs_adicAbv, IsDedekindDomain.HeightOneSpectrum.adicAbvCompletionRingEquiv, IsDedekindDomain.HeightOneSpectrum.adicAbvCompletionRingEquiv_coe, NumberField.adjoinRootEquivCompletion, NumberField.exists_eq_minpoly_algebraMap, IsDedekindDomain.HeightOneSpectrum.adicCompletionSemilocalEquiv, IsDedekindDomain.HeightOneSpectrum.valuation")
*$`p`-adic completion of a number field.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/nf.padic_completion))

Let $`K` be a {bpref "nf"}[number field], $`\mathcal{O}_K` its {bpref "lf.ring_of_integers"}[ring of integers], $`\mathfrak{P}` a non-zero {bpref "nf.prime"}[prime ideal] of $`\mathcal{O}_K`, and $`p\in \Z\cap \mathfrak{P}`.
There are a couple of ways to construct $`K_{\mathfrak{P}}`, the *$`p`-adic completion of $`K` at $`\mathfrak{P}`*.

First, we can take the inverse limit

$$`\lim_{\leftarrow} \mathcal{O}_K/\mathfrak{P}^n`

which is an {bpref "ring.integral_domain"}[integral domain].  Its {bpref "ring.field_of_fractions"}[field of fractions] is $`K_{\mathfrak{P}}`.

Second, since $`\mathcal{O}_K` is a {bpref "ring.dedekind_domain"}[Dedekind domain], if $`\alpha\in K^*` the {bpref "ring.fractional_ideal"}[fractional ideal]

$$`\langle \alpha\rangle = \prod_{\mathfrak{Q}} \mathfrak{Q}^{e_{\mathfrak{Q}}}`

where the product is over all non-zero prime ideals $`\mathfrak{Q}`, all $`e_{\mathfrak{Q}}\in\Z`, and all but finitely many $`e_{\mathfrak{Q}}=0`.  Then we define
$`v_{\mathfrak{P}}(\alpha)=e_{\mathfrak{P}}`, and then the metric $`d` on $`K` by
$`d(\alpha, \beta) = p^{-v_{\mathfrak{P}}(\alpha-\beta)}` if $`\alpha\neq \beta` and $`d(\alpha,\alpha)=0`.  Then the completion of $`K` with respect to this metric is $`K_{\mathfrak{P}}`.

If $`K=\Q(a)`, and $`f\in\Q[x]` is the monic {bpref "ring.irreducible"}[irreducible] polynomial for $`a` over $`\Q`, then adjoining the roots of $`f` to $`\Q_p` provide another means of constructing the completions.

Finally, the {bpref "nf.local_algebra"}[local algebra] of $`K`, $`\prod_{j=1}^g K_j` is a product of the $`p`-adic completions of $`K`.  The $`p`-adic completions of $`K` correspond to the nonarchimedian {bpref "nf.place"}[places] of $`K`.

Tau Ceti Review: [`IsDedekindDomain.HeightOneSpectrum.adicCompletion`](https://taucetiproject.org/review/#/d/IsDedekindDomain.HeightOneSpectrum.adicCompletion), [`IsDedekindDomain.HeightOneSpectrum.valuation`](https://taucetiproject.org/review/#/d/IsDedekindDomain.HeightOneSpectrum.valuation).

Depends on: {uses "lf.ring_of_integers"}[] {uses "nf"}[] {uses "nf.local_algebra"}[] {uses "nf.prime"}[] {uses "ring.dedekind_domain"}[] {uses "ring.field_of_fractions"}[] {uses "ring.fractional_ideal"}[] {uses "ring.integral_domain"}[] {uses "ring.irreducible"}[]
:::

:::definition "nf.padic_completion.search" (lean := "AbsoluteValue.QuotientPlace, AbsoluteValue.QuotientPlace.IsArchimedean, AbsoluteValue.QuotientPlace.isArchimedean_iff_isReal_or_isComplex, AbsoluteValue.QuotientPlace.not_isArchimedean_iff_exists_finitePlace, AbsoluteValue.Completion, AbsoluteValue.QuotientPlace.Completion, AbsoluteValue.QuotientPlace.completionRingEquiv")
*Searching $`p`-adic completions of a number field.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/nf.padic_completion.search))

{bpref "nf.place"}[]

When searching for number fields with a list of $`p`-adic completions, the results will contain fields which match all of the completions in the list.

Tau Ceti Review: [`AbsoluteValue.Completion`](https://taucetiproject.org/review/#/d/AbsoluteValue.Completion).

Depends on: {uses "nf.place"}[]
:::

:::definition "nf.picture" (lean := "PrimeSpectrum, AlgebraicGeometry.Scheme.isoSpec, MvPolynomial.zeroLocusToMaximalSpectrum, MvPolynomial.bijective_zeroLocusToMaximalSpectrum, Ideal.primesOver, PrimeSpectrum.preimage_comap_singleton_eq_primesOver, AlgebraicGeometry.Scheme.Hom.fiber, NumberField.range_fiberι_spec_map_algebraMap_int")
*Pictures for number fields.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/nf.picture))

For each {bpref "nf"}[number field] $`F`, the picture displays the {bpref "nf.spectrum_ring_of_integers"}[prime spectrum] of the {bpref "nf.ring_of_integers"}[ring of integers] $`\mathcal{O}_F` of $`F`, visualized as a curve over $`\operatorname{Spec} \mathbb{Z}`. This is by analogy with algebraic curves, since points on a curve over $`\mathbb{C}` are in bijection with prime ideals of its coordinate ring. Each prime ideal in $`\operatorname{Spec} \mathcal{O}_F` is drawn as a point, and the lines connecting the points are purely for aesthetical purposes, having no deeper meaning.

- A point is colored if it corresponds to a {bpref "nf.ramified_primes"}[ramified prime], with ramification index corresponding to the hue of the point.

- The radius of a point is proportional to its {bpref "nf.frobenius_cycle_types"}[residue degree].

In the portrait in the properties box, only the spectrum of $`\mathcal{O}_F` is drawn, while at the bottom of the number field page, we also draw $`\operatorname{Spec} \mathbb{Z}`. This way we can intuitively study the fibers of the map $`\operatorname{Spec} \mathcal{O}_F \to \operatorname{Spec} \mathbb{Z}`, where the fiber above a rational prime $`p` is the set of primes of $`\mathcal{O}_F` lying above $`p`.

Tau Ceti Review: [`PrimeSpectrum`](https://taucetiproject.org/review/#/d/PrimeSpectrum), [`AlgebraicGeometry.Scheme.isoSpec`](https://taucetiproject.org/review/#/d/AlgebraicGeometry.Scheme.isoSpec), [`Ideal.primesOver`](https://taucetiproject.org/review/#/d/Ideal.primesOver), [`AlgebraicGeometry.Scheme.Hom.fiber`](https://taucetiproject.org/review/#/d/AlgebraicGeometry.Scheme.Hom.fiber).

Depends on: {uses "nf"}[] {uses "nf.frobenius_cycle_types"}[] {uses "nf.ramified_primes"}[] {uses "nf.ring_of_integers"}[] {uses "nf.spectrum_ring_of_integers"}[]
:::

:::definition "nf.place" (lean := "AbsoluteValue.QuotientPlace, AbsoluteValue.QuotientPlace.IsArchimedean, AbsoluteValue.QuotientPlace.isArchimedean_iff_isReal_or_isComplex, AbsoluteValue.QuotientPlace.not_isArchimedean_iff_exists_finitePlace, AbsoluteValue.Completion, AbsoluteValue.QuotientPlace.Completion, AbsoluteValue.QuotientPlace.completionRingEquiv, AbsoluteValue.QuotientPlace.equivPlace")
*Place of a number field.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/nf.place))

A *place* $`v` of a field $`K` is an equivalence class of non-trivial {bpref "nf.absolute_value"}[absolute values] on $`K`.  As with absolute values, places may be classified as archimedean or nonarchimedean, since these properties are preserved under equivalence.

Each place induces a distance metric that gives $`K` a metric topology.  The {bpref "nf.padic_completion"}[*completion*] $`K_v` of $`K` at $`v` is the completion of this metric space, which is also a topological field.

When $`K` is a {bpref "nf"}[number field] each nonarchimedean place arises from the valuation associated to each {bpref "ring.prime_ideal"}[prime ideal] in the {bpref "nf.ring_of_integers"}[ring of integers] of $`K`, while archimedean places arise from embeddings of $`K` into the complex numbers: each {bpref "nf.real_embedding"}[real embedding] determines a *real place*, and each conjugate pair of {bpref "nf.complex_embedding"}[complex embeddings] determines a *complex place*. The archimedean places of a number field are also called *infinite places*.

Tau Ceti Review: [`AbsoluteValue.Completion`](https://taucetiproject.org/review/#/d/AbsoluteValue.Completion).

Depends on: {uses "nf"}[] {uses "nf.absolute_value"}[] {uses "nf.complex_embedding"}[] {uses "nf.real_embedding"}[] {uses "nf.ring_of_integers"}[] {uses "ring.prime_ideal"}[]
:::

:::definition "nf.polredabs" (lean := "NumberField.IsPolredabs, NumberField.polredabs, NumberField.IsDefiningPolynomial, NumberField.exists_isPolredabs, NumberField.IsPolredabs.eq")
*Canonical defining polynomial for number fields.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/nf.polredabs))

Every {bpref "nf"}[number field] $`K` can be represented as $`K = \Q[X]/P(x)` for some monic $`P\in\Z[X]`, called a *defining polynomial* for $`K`.  Among all such defining polynomials, we define the *reduced defining polynomial* as follows.

Recall that for a monic polynomial $`P(x) = \prod_i(x-\alpha_i)`, the $`T_2` norm of $`P` is $`T_2(P) = \sum_i |\alpha_i|^2`.

- Let $`L_0` be the list of (monic integral) defining polynomials for $`K` that are minimal with respect to the $`T_2` norm.

- Let $`L_1` be the sublist of $`L_0` of polynomials whose {bpref "nf.poly_discriminant"}[discriminant] has minimal absolute value.

- For a polynomial $`P = x^n + a_1x^{n-1} + \dots + a_n`, let $`S(P) = (|a_1|,a_1,\dots,|a_n|,a_n)`, and order the polynomials in $`L_1` by the lexicographic order of the vectors $`S(P)`.

Then the reduced defining polynomial of $`K` is the first polynomial in $`L_1` with respect to this order.

The pari/gp function <code>polredabs()</code> computes reduced defining polynomials, which are also commonly called <code>polredabs</code> polynomials.

Depends on: {uses "nf"}[] {uses "nf.poly_discriminant"}[]
:::

:::definition "nf.poly_discriminant" (lean := "Polynomial.discr, Polynomial.Monic.discr_eq_prod_roots_sub_sq, TauCeti.NumberField.IntegralPrimitiveElement.discr_minpoly_eq_index_sq_mul_discr")
*Discriminant of polynomial.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/nf.poly_discriminant))

The *discriminant* of a monic polynomial $`f(x) = \prod_{i=1}^d (x - \alpha_i)` is the quantity

$$`\Delta = \prod_{i < j} (\alpha_i - \alpha_j)^2.`

If $`f` has integral coefficients, $`K` is the {bpref "nf"}[number field] defined by $`f` and $`\alpha` is a root of $`f` in $`K`, then the {bpref "nf.discriminant"}[discriminant] $`D` of $`K` divides $`\Delta` and the ratio $`\Delta/D` is the square of the index of $`\Z[\alpha]` in the {bpref "nf.ring_of_integers"}[ring of integers] of $`K`.

Tau Ceti Review: [`Polynomial.discr`](https://taucetiproject.org/review/#/d/Polynomial.discr), [`Polynomial.Monic.discr_eq_prod_roots_sub_sq`](https://taucetiproject.org/review/#/d/Polynomial.Monic.discr_eq_prod_roots_sub_sq), [`TauCeti.NumberField.IntegralPrimitiveElement.discr_minpoly_eq_index_sq_mul_discr`](https://taucetiproject.org/review/#/d/TauCeti.NumberField.IntegralPrimitiveElement.discr_minpoly_eq_index_sq_mul_discr).

Depends on: {uses "nf"}[] {uses "nf.discriminant"}[] {uses "nf.ring_of_integers"}[]
:::

:::definition "nf.prime" (lean := "IsDedekindDomain.HeightOneSpectrum, Ideal.LiesOver, Ideal.under, Ideal.primesOver")
*Prime of a number field.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/nf.prime))

A *prime* $`\mathfrak p` of a {bpref "nf"}[number field] $`K` is a nonzero {bpref "ring.prime_ideal"}[prime ideal] of its {bpref "nf.ring_of_integers"}[ring of integers] $`\mathcal O_K`.

The ideal $`\mathfrak p \cap\mathcal O_K` is a nonzero prime ideal of $`\Z` (a prime of $`\Q`), which is necessarily a principal ideal $`(p)` for some prime number $`p`.  The prime $`\mathfrak p` is then said to be a *prime above* $`p`.

Tau Ceti Review: [`IsDedekindDomain.HeightOneSpectrum`](https://taucetiproject.org/review/#/d/IsDedekindDomain.HeightOneSpectrum), [`Ideal.LiesOver`](https://taucetiproject.org/review/#/d/Ideal.LiesOver), [`Ideal.under`](https://taucetiproject.org/review/#/d/Ideal.under), [`Ideal.primesOver`](https://taucetiproject.org/review/#/d/Ideal.primesOver).

Depends on: {uses "nf"}[] {uses "nf.ring_of_integers"}[] {uses "ring.prime_ideal"}[]
:::

:::definition "nf.primitive_element" (lean := "IntermediateField.adjoin, Field.exists_primitive_element")
*Primitive element.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/nf.primitive_element))

A primitive element for a {bpref "nf"}[number field] $`K` is a {bpref "nf.generator"}[field generator] of $`K`. In other words, it is an element $`\alpha \in K` such that the inclusion $`\Q(\alpha) \subseteq K` is an equality. The _primitive element theorem_ asserts that every {bpref "nf"}[number field] admits a primitive element.

Tau Ceti Review: [`IntermediateField.adjoin`](https://taucetiproject.org/review/#/d/IntermediateField.adjoin), [`Field.exists_primitive_element`](https://taucetiproject.org/review/#/d/Field.exists_primitive_element).

Depends on: {uses "nf"}[] {uses "nf.generator"}[]
:::

:::definition "nf.radical_discriminant" (lean := "UniqueFactorizationMonoid.radical, NumberField.discr, Int.radical_eq_prod_primeFactors, NumberField.not_dvd_discr_iff_isUnramifiedIn")
*Radical discriminant of a number field.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/nf.radical_discriminant))

The *radical discriminant* of a {bpref "nf"}[number field] $`K` is the product of the primes dividing the {bpref "nf.discriminant"}[discriminant] of $`K`, i.e. the product of the primes which ramify in $`K`.

Tau Ceti Review: [`UniqueFactorizationMonoid.radical`](https://taucetiproject.org/review/#/d/UniqueFactorizationMonoid.radical), [`NumberField.discr`](https://taucetiproject.org/review/#/d/NumberField.discr), [`NumberField.not_dvd_discr_iff_isUnramifiedIn`](https://taucetiproject.org/review/#/d/NumberField.not_dvd_discr_iff_isUnramifiedIn).

Depends on: {uses "nf"}[] {uses "nf.discriminant"}[]
:::

:::definition "nf.ramified_primes" (lean := "Algebra.IsUnramifiedIn, Algebra.isUnramifiedIn_iff_forall_ramificationIdx_eq_one, Ideal.ramificationIdx, Ideal.IsDedekindDomain.ramificationIdx_eq_normalizedFactors_count, NumberField.not_dvd_discr_iff_isUnramifiedIn")
*Ramified (rational) prime of a number field.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/nf.ramified_primes))

A prime integer $`p` is a *ramified prime* of a number field $`K` if, when the ideal generated by $`p` is factored into prime ideals in the ring of integers
$`\mathcal{O}_K` of $`K`,

$$`p\mathcal{O}_K= \mathcal{P_1}^{e_1}\cdots \mathcal{P_k}^{e_k},`

there is an $`i` such that $`e_i\geq 2`.

The ramified primes of $`K` are the primes dividing the {bpref "nf.discriminant"}[discriminant] of $`K`.

Tau Ceti Review: [`Algebra.IsUnramifiedIn`](https://taucetiproject.org/review/#/d/Algebra.IsUnramifiedIn), [`Algebra.isUnramifiedIn_iff_forall_ramificationIdx_eq_one`](https://taucetiproject.org/review/#/d/Algebra.isUnramifiedIn_iff_forall_ramificationIdx_eq_one), [`Ideal.ramificationIdx`](https://taucetiproject.org/review/#/d/Ideal.ramificationIdx), [`Ideal.IsDedekindDomain.ramificationIdx_eq_normalizedFactors_count`](https://taucetiproject.org/review/#/d/Ideal.IsDedekindDomain.ramificationIdx_eq_normalizedFactors_count), [`NumberField.not_dvd_discr_iff_isUnramifiedIn`](https://taucetiproject.org/review/#/d/NumberField.not_dvd_discr_iff_isUnramifiedIn).
:::

:::definition "nf.rank" (lean := "NumberField.Units.rank, NumberField.Units.finrank_modTorsion, NumberField.InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces")
*Rank of a number field.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/nf.rank))

The *rank* of a {bpref "nf"}[number field] $`K` is the size of any set of  {bpref "nf.fundamental_units"}[fundamental units] of $`K`. It is equal to $`r = r_1 + r_2 -1` where $`r_1` is the number of real embeddings of $`K` into $`\C` and $`2r_2` is the number of complex embeddings of $`K` into $`\C.`

Tau Ceti Review: [`NumberField.Units.rank`](https://taucetiproject.org/review/#/d/NumberField.Units.rank), [`NumberField.InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces`](https://taucetiproject.org/review/#/d/NumberField.InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces).

Depends on: {uses "nf"}[] {uses "nf.fundamental_units"}[]
:::

:::definition "nf.real_embedding" (lean := "RingHom, NumberField.ComplexEmbedding.IsReal, NumberField.ComplexEmbedding.IsReal.embedding, NumberField.InfinitePlace.card_real_embeddings")
*Real embedding.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/nf.real_embedding))

A *real embedding* of a number field $`K` is a field homomorphism $`K\to \R`.  A single number field may have several distinct real embeddings.

Tau Ceti Review: [`RingHom`](https://taucetiproject.org/review/#/d/RingHom), [`NumberField.ComplexEmbedding.IsReal`](https://taucetiproject.org/review/#/d/NumberField.ComplexEmbedding.IsReal), [`NumberField.ComplexEmbedding.IsReal.embedding`](https://taucetiproject.org/review/#/d/NumberField.ComplexEmbedding.IsReal.embedding).
:::

:::definition "nf.reflex_field" (lean := "NumberField.CMType, NumberField.CMType.reflexField, NumberField.CMType.stabilizer, NumberField.CMType.reflexField_compl, NumberField.CMType.card_cmType")
*Reflex field.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/nf.reflex_field))

Let $`K` be a {bpref "nf.cm_field"}[CM number field] and let $`\overline{\mathbb{Q}}` be the algebraic closure of $`\Q` in $`\C`. A subset $`\Phi \subset \mathrm{Hom}(K, \overline{\mathbb{Q}})` is called a *CM type* if for every {bpref "nf.embedding"}[embedding] $`\iota \in \mathrm{Hom}(K, \overline{\mathbb{Q}})` either $`\iota \in \Phi` or $`\overline{\iota} \in \Phi`, but not both, where $`\overline{\iota}` is the complex conjugate of $`\iota`.

Given a {bpref "nf.cm_field"}[CM field] $`K` and a CM type $`\Phi`, the *reflex field* is the fixed field inside $`\overline{\Q}` corresponding to the {bpref "group.subgroup"}[subgroup] $`\{ \rho \in \Gal(\overline{\Q}/\Q) : \rho \Phi = \Phi \}` of $`\Gal(\overline{\Q}/\Q)`. A CM type $`\Phi` and its complement $`\overline{\Phi}`, which is the same as the set of complex conjugate embeddings, have the same reflex field. The number of complex conjugate pairs of CM types is $`2^{g-1}`, where $`2g=[K:\Q]`, the {bpref "nf.degree"}[degree] of $`K` over $`\Q`.

To specify a CM type $`\Phi` for the CM field $`K=\Q(a)`:
<ol>
<li>fix an order
$`(\iota_1,\overline{\iota_1}), \dots,  (\iota_g,\overline{\iota_g})`
of the pairs of {bpref "nf.complex_embedding"}[complex embeddings] of $`K`;
<li> then $`\Phi=(\varphi_1,\dots,\varphi_g)` where $`\varphi_j\in\{\iota_j,\overline{\iota_j}\}` for $`1\le j\le g`;
<li> now $`\Phi` can be encoded by the list $`(\text{sign}(\text{im}(\varphi_1(a))),\dots,\text{sign}(\text{im}(\varphi_g(a))))`.
</ol>

The CM types in the LMFDB are grouped in Galois orbits under the action of $`\mathrm{Gal}(\overline{\mathbb{Q}}/\mathbb{Q})` described above.

<!--- (commented out by John Cremona: this information should be in the completeness knowl for number fields)
In the LMFDB, there is a potentially incomplete list of reflex fields for each CM field $`K` of {bpref "nf.degree"}[degree] at most 12.  For each reflex field, it is indicated for how many of the $`2^{[K:\mathbb{Q}]/2 - 1}` pairs of complementary CM types this particular field is the reflex field. The only reflex fields listed are those of degree at most 36.

--->

Depends on: {uses "group.subgroup"}[] {uses "nf.cm_field"}[] {uses "nf.complex_embedding"}[] {uses "nf.degree"}[] {uses "nf.embedding"}[]
:::

:::definition "nf.reflex_reflex_field" (lean := "NumberField.CMType.reflexReflexField, NumberField.CMType.IsInducedFrom, NumberField.CMType.induce, NumberField.CMType.precompStabilizer, NumberField.CMType.inverseType, NumberField.CMType.inverseTypeStabilizer, NumberField.CMType.mem_inverseType_iff_comp_imageFieldConj_notMem, NumberField.CMType.map_algebraMap_reflexReflexField_eq_fixedField_inverseTypeStabilizer, NumberField.CMType.map_algebraMap_reflexReflexField, NumberField.CMType.isLeast_reflexReflexField, NumberField.CMType.map_reflexReflexField_eq_reflexField_reflexType, NumberField.CMType.isInducedFrom_reflexReflexField, NumberField.CMType.mem_precompStabilizer_iff_image_comp_eq")
*Reflex field of the reflex field.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/nf.reflex_reflex_field))

Let $`K` be a {bpref "nf.cm_field"}[CM number field] and let $`N` a normal closure of $`K`, let $`\Phi \subset \mathrm{Hom}(K, \overline{\mathbb{Q}})` be a {bpref "nf.reflex_field"}[CM type] and $`L` its associated {bpref "nf.reflex_field"}[reflex field]. Then $`\Phi` induces a CM type $`\Phi_N \subset \mathrm{Hom}(N, \mathbb{C})` by taking the maps that restrict to a map inside $`\Phi` on $`K`. The maps in $`\Phi_N` are isomorphisms on the image $`F` of $`N` inside $`\overline{\mathbb{Q}}` and by inverting them, we obtain a CM type on $`F` with values in $`N`. The *reflex field of the reflex field* is the reflex field of this CM type.

It can also be computed as follows. Consider the right action of $`\mathrm{Gal}(N/K)` on the set of CM types on $`K`. Then the reflex field of the reflex field is the subfield corresponding to the subgroup stabilising $`\Phi`.

The reflex field of the reflex field is also the smallest field of definition of the CM type $`\Phi`, i.e. it is the largest subfield $`M` of $`K` such that $`\Phi` is induced from a CM type on $`M`.

Depends on: {uses "nf.cm_field"}[] {uses "nf.reflex_field"}[]
:::

:::definition "nf.regulator" (lean := "NumberField.Units.regulator, NumberField.Units.regulator_eq_det")
*Regulator of a number field.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/nf.regulator))

Let $`\sigma_1,\ldots,\sigma_{r_1}` be the real embeddings of a {bpref "nf"}[number field] $`K` into the complex numbers $`\mathbb{C}`, and $`\sigma_{r_1+ 1},\ldots,\sigma_{r_1+r_2}` be complex embeddings of $`K` into $`\C` such that no two are complex conjugate. Let $`u_1,\ldots,u_r` be a set of {bpref "nf.fundamental_units"}[fundamental units] of $`K`. Then $`r = r_1 + r_2 -1`.

Let $`M` be the $`(r_1+ r_2-1)\times (r_1+r_2)` matrix
$`(d_j\log{ |\sigma_j(u_i)|})`, where $`d_j=1` if $`j\leq r_1`, i.e, if $`\sigma_j` is a real embedding, and $`d_j=2` otherwise, i.e., if $`\sigma_j` is a complex embedding.  The sum of the columns of $`M` is the zero vector.

The *regulator* of $`K` is the absolute value of the determinant of the sub-matrix of $`M` where one column is removed.  Its value is independent of the choice of column which is removed.

Tau Ceti Review: [`NumberField.Units.regulator`](https://taucetiproject.org/review/#/d/NumberField.Units.regulator), [`NumberField.Units.regulator_eq_det`](https://taucetiproject.org/review/#/d/NumberField.Units.regulator_eq_det).

Depends on: {uses "nf"}[] {uses "nf.fundamental_units"}[]
:::

:::definition "nf.relative_class_number" (lean := "LeanBridge.relativeClassNumber, NumberField.IsCMField, NumberField.maximalRealSubfield, NumberField.isTotallyReal_maximalRealSubfield, NumberField.classNumber, LeanBridge.classNumber_maximalRealSubfield_dvd, LeanBridge.classNumber_maximalRealSubfield_mul_relativeClassNumber, LeanBridge.classNumber_dvd_of_isQuadraticExtension")
*Relative class number of a CM field.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/nf.relative_class_number))

If $`K` is a {bpref "nf"}[number field] with {bpref "nf.cm_field"}[CM] with {bpref "nf.class_number"}[class number] $`h`, and $`K^+` is its maximal {bpref "nf.totally_real"}[totally real] subfield with class number $`h^+`, then $`h^+` divides $`h` and the *relative class number* is
$`h/h^+`.

Tau Ceti Review: [`NumberField.IsCMField`](https://taucetiproject.org/review/#/d/NumberField.IsCMField), [`NumberField.maximalRealSubfield`](https://taucetiproject.org/review/#/d/NumberField.maximalRealSubfield), [`NumberField.isTotallyReal_maximalRealSubfield`](https://taucetiproject.org/review/#/d/NumberField.isTotallyReal_maximalRealSubfield), [`NumberField.classNumber`](https://taucetiproject.org/review/#/d/NumberField.classNumber).

Depends on: {uses "nf"}[] {uses "nf.class_number"}[] {uses "nf.cm_field"}[] {uses "nf.totally_real"}[]
:::

:::definition "nf.ring_of_integers" (lean := "NumberField.RingOfIntegers")
*Ring of integers of a number field.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/nf.ring_of_integers))

The *ring of integers* of a {bpref "nf"}[number field] $`K` is the {bpref "ring.integral"}[integral closure] of $`\Z` in $`K`.

Tau Ceti Review: [`NumberField.RingOfIntegers`](https://taucetiproject.org/review/#/d/NumberField.RingOfIntegers).

Depends on: {uses "nf"}[] {uses "ring.integral"}[]
:::

:::definition "nf.root_discriminant" (lean := "NumberField.rootDiscr, NumberField.rootDiscr_def, NumberField.discr, NumberField.abs_discr_eq_pow_of_ramificationIdx_eq_one, NumberField.rootDiscr_eq_of_ramificationIdx_eq_one")
*Root discriminant of a number field.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/nf.root_discriminant))

If $`K` is a {bpref "nf"}[number field] of {bpref "nf.degree"}[degree] $`n` and {bpref "nf.discriminant"}[discriminant] $`D`, then the *root discriminant* of $`K` is

$$`\textrm{rd}(K) = |D|^{1/n}.`

It gives a measure of the discriminant of a number field which is normalized for the degree.  For example, if $`K\subseteq L` are number fields and $`L/K` is unramified, then $`\textrm{rd}(K)=\textrm{rd}(L)`.

Tau Ceti Review: [`NumberField.discr`](https://taucetiproject.org/review/#/d/NumberField.discr).

Depends on: {uses "nf"}[] {uses "nf.degree"}[] {uses "nf.discriminant"}[]
:::

:::definition "nf.separable" (lean := "IsSeparable, Algebra.IsSeparable, Polynomial.Separable, Polynomial.nodup_aroots_iff_of_splits")
*Separable extension.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/nf.separable))

If $`K/F` is a finite {bpref "nf.degree"}[degree] field extension, $`\alpha\in K` is *separable* over $`F` if its monic irreducible polynomial has distinct roots in the algebraic closure $`\overline{F}`.

The extension $`K/F` is *separable* if every $`\alpha\in K` is separable over $`F`.

All algebraic extensions of local and global number fields are separable.

Tau Ceti Review: [`IsSeparable`](https://taucetiproject.org/review/#/d/IsSeparable), [`Algebra.IsSeparable`](https://taucetiproject.org/review/#/d/Algebra.IsSeparable), [`Polynomial.Separable`](https://taucetiproject.org/review/#/d/Polynomial.Separable), [`Polynomial.nodup_aroots_iff_of_splits`](https://taucetiproject.org/review/#/d/Polynomial.nodup_aroots_iff_of_splits).

Depends on: {uses "nf.degree"}[]
:::

:::definition "nf.separable_algebra" (lean := "Algebra.Etale, Algebra.Etale.iff_exists_algEquiv_prod, Algebra.Etale.baseChange")
*Separable algebra.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/nf.separable_algebra))

A (finite) *separable algebra* $`A` over a field $`F`, also called an *\'etale $`F`-algebra*, is an  $`F`-algebra of finite dimension that is isomorphic to a product of {bpref "nf.separable"}[separable] field extensions of $`F`.

If $`L/K` is a field extension and $`A` is a separable $`K`-algebra then $`A\otimes_K L` is a separable $`L`-algebra (which is typically not a field, even when $`A` is).

Tau Ceti Review: [`Algebra.Etale`](https://taucetiproject.org/review/#/d/Algebra.Etale), [`Algebra.Etale.iff_exists_algEquiv_prod`](https://taucetiproject.org/review/#/d/Algebra.Etale.iff_exists_algEquiv_prod), [`Algebra.Etale.baseChange`](https://taucetiproject.org/review/#/d/Algebra.Etale.baseChange).

Depends on: {uses "nf.separable"}[]
:::

:::definition "nf.serre_odlyzko_bound"
*Serre Odlyzko bound.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/nf.serre_odlyzko_bound))

For each positive integer $`n`, let $`C_n` for the minimum {bpref "nf.root_discriminant"}[root discriminant] for all {bpref "nf"}[number fields] of {bpref "nf.degree"}[degree] $`n`.  Assuming the {bpref "lfunction.rh"}[Generalized Riemann Hypothesis], $`\limsup C_n \geq \Omega` where

$$`\Omega = 8\pi e^\gamma\approx 44.7632\ldots`

and $`\gamma` is the Euler–Mascheroni constant.  Lower bounds for the $`C_n` were deduced by analytic methods through the work of Odlyzko and others.  In particular, Serre introduced the constant $`\Omega` which  we refer to as the *Serre Odlyzko bound*,

Consequently, any number field whose root discriminant lies below $`\Omega` can be considered to have small discriminant.

*Partially formalised*: the Work tracker says what is missing. Declarations (LeanBridge · Tau Ceti): `NumberField.serreOdlyzkoBound`, `NumberField.minRootDiscr`, `NumberField.SerreOdlyzkoInequality`, `NumberField.minRootDiscr_le`, `NumberField.exists_rootDiscr_eq_minRootDiscr`, `NumberField.serreOdlyzkoBound_gt_d4`, `NumberField.serreOdlyzkoBound_lt_d4`, `TauCeti.LFunctions.PrimitiveRayClassCharacter.rieszRemainder_one_eq_dedekindZetaRieszZeroSide`.

Depends on: {uses "lfunction.rh"}[] {uses "nf"}[] {uses "nf.degree"}[] {uses "nf.root_discriminant"}[]
:::

:::definition "nf.sextic_twin" (lean := "Algebra.IsSexticTwin, Equiv.Perm.outerAutFinSix, Algebra.exists_isSexticTwin, Equiv.Perm.exists_isOuter_iff, Equiv.Perm.exists_eq_outerAutFinSix_mul_conj, Equiv.Perm.map_stabilizer_outerAutFinSix, Equiv.Perm.natDegree_specialize_pglTwoFiveResolventSpec, Algebra.not_isField_sexticTwin_adjoin_seventh_roots")
*Twin sextic algebra.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/nf.sextic_twin))

If $`A` is a {bpref "nf.separable_algebra"}[separable algebra] of degree 6 over a field $`F` (so $`\dim_F A=6`), then it has a _twin algebra_ $`B` that is also a separable algebra of degree 6 over $`F`; the $`F`-algebras $`A` and $`B` are related by the non-trivial outer automorphism of $`S_6`.

The symmetric group $`S_n` has a non-trivial outer automorphism if and only if $`n=6`, in which case it is unique up to inner automorphisms.  This automorphism interchanges $`S_5\leq S_6` with $`\PGL_2(5)\leq S_6`.  In terms of Galois theory, this inclusion gives an absolute resolvent of degree $`[G:\PGL_2(5)]=6`.

A common situation is when $`A` is a field but $`B` is not.  Then the nature of the factorization of $`B` assists in the study of $`A`.

Depends on: {uses "nf.separable_algebra"}[]
:::

:::definition "nf.sibling" (lean := "Algebra.IsSibling, Algebra.galoisClosure, Algebra.isSibling_iff, Algebra.isNormalClosure_galoisClosure, Algebra.galoisClosure_eq_iSup_normalClosure, Algebra.Etale.iff_exists_algEquiv_prod")
*Sibling fields and algebras.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/nf.sibling))

Two finite {bpref "nf.separable"}[separable extension fields] $`K_1` and $`K_2` of a ground field $`F` are called *siblings* if they are not isomorphic, but have isomorphic {bpref "nf.galois_closure"}[Galois closures].

A finite dimensional separable $`\Q`-algebra is isomorphic to a product of number fields.  By its Galois closure, we mean the compositum of the Galois closures of the constituent fields.  Then two algebras are *siblings* if they have isomorphic Galois closures, but are not isomorphic as $`\Q`-algebras.

Tau Ceti Review: [`Algebra.Etale.iff_exists_algEquiv_prod`](https://taucetiproject.org/review/#/d/Algebra.Etale.iff_exists_algEquiv_prod).

Depends on: {uses "nf.galois_closure"}[] {uses "nf.separable"}[]
:::

:::definition "nf.signature" (lean := "NumberField.InfinitePlace.nrRealPlaces, NumberField.InfinitePlace.nrComplexPlaces, NumberField.InfinitePlace.card_real_embeddings, NumberField.InfinitePlace.card_complex_embeddings, NumberField.InfinitePlace.card_add_two_mul_card_eq_rank")
*Signature of a number field.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/nf.signature))

The *signature* of a {bpref "nf"}[number field] $`K` is the pair $`[r_1,r_2]` where $`r_1` is the number of {bpref "nf.real_embedding"}[real embeddings] of $`K` and $`r_2` is the number of conjugate pairs of {bpref "nf.complex_embedding"}[complex embeddings].

The {bpref "nf.degree"}[degree] of $`K` is $`r_1+2r_2`.

Tau Ceti Review: [`NumberField.InfinitePlace.nrRealPlaces`](https://taucetiproject.org/review/#/d/NumberField.InfinitePlace.nrRealPlaces), [`NumberField.InfinitePlace.nrComplexPlaces`](https://taucetiproject.org/review/#/d/NumberField.InfinitePlace.nrComplexPlaces), [`NumberField.InfinitePlace.card_add_two_mul_card_eq_rank`](https://taucetiproject.org/review/#/d/NumberField.InfinitePlace.card_add_two_mul_card_eq_rank).

Depends on: {uses "nf"}[] {uses "nf.complex_embedding"}[] {uses "nf.degree"}[] {uses "nf.real_embedding"}[]
:::

:::definition "nf.spectrum_ring_of_integers" (lean := "PrimeSpectrum, AlgebraicGeometry.Spec, NumberField.RingOfIntegers")
*Prime spectrum of ring of integers in a number field.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/nf.spectrum_ring_of_integers))

The \*(prime) spectrum\* of a ring $`R`, $`\operatorname{Spec} R`, is the set of prime ideals in $`R`. In particular, if $`F` is a number field with ring of integers $`\mathcal{O}_F`, the spectrum $`\operatorname{Spec} \mathcal{O}_F` can be thought of as a curve over
$`\operatorname{Spec} \mathbb{Z}`.

Tau Ceti Review: [`PrimeSpectrum`](https://taucetiproject.org/review/#/d/PrimeSpectrum), [`AlgebraicGeometry.Spec`](https://taucetiproject.org/review/#/d/AlgebraicGeometry.Spec), [`NumberField.RingOfIntegers`](https://taucetiproject.org/review/#/d/NumberField.RingOfIntegers).
:::

:::definition "nf.stem_field" (lean := "IsNormalClosure, IntermediateField.adjoin, AdjoinRoot, IntermediateField.adjoinRootEquivAdjoin")
*Stem field for a Galois extension.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/nf.stem_field))

If $`K/F` is a {bpref "nf.is_galois"}[Galois] extension of fields, a *stem field* for $`K/F` is a field $`E` such that $`F\subseteq E\subseteq K` and $`K` is the {bpref "nf.galois_closure"}[Galois closure] of $`E/F`.

This is connected to the notion of the stem field of a polynomial.
If $`f\in F[x]` is a separable irreducible polynomial of degree $`n` with roots $`\alpha_1, \ldots, \alpha_n` (in some extension field), then the fields $`F(\alpha_i)` are the *stem fields of the polynomial* $`f`.  The splitting field of $`f` is $`K=F(\alpha_1,\ldots,\alpha_n)`, which is a Galois extension of $`F`, and the fields $`F(\alpha_i)` are stem fields for $`K/F` as defined above.

Tau Ceti Review: [`IsNormalClosure`](https://taucetiproject.org/review/#/d/IsNormalClosure), [`IntermediateField.adjoin`](https://taucetiproject.org/review/#/d/IntermediateField.adjoin), [`AdjoinRoot`](https://taucetiproject.org/review/#/d/AdjoinRoot), [`IntermediateField.adjoinRootEquivAdjoin`](https://taucetiproject.org/review/#/d/IntermediateField.adjoinRootEquivAdjoin).

Depends on: {uses "nf.galois_closure"}[] {uses "nf.is_galois"}[]
:::

:::definition "nf.torsion" (lean := "NumberField.Units.torsion, IsPrimitiveRoot, NumberField.Units.torsionOrder, NumberField.Units.rootsOfUnity_eq_torsion, IsPrimitiveRoot.zpowers_eq")
*Unit group torsion.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/nf.torsion))

A *torsion generator* of a {bpref "nf"}[number field] is a primitive root of unity that generates the torsion subgroup of the {bpref "nf.unit_group"}[unit group] (which is necessarily cyclic).

Tau Ceti Review: [`NumberField.Units.torsion`](https://taucetiproject.org/review/#/d/NumberField.Units.torsion), [`IsPrimitiveRoot`](https://taucetiproject.org/review/#/d/IsPrimitiveRoot), [`NumberField.Units.torsionOrder`](https://taucetiproject.org/review/#/d/NumberField.Units.torsionOrder), [`IsPrimitiveRoot.zpowers_eq`](https://taucetiproject.org/review/#/d/IsPrimitiveRoot.zpowers_eq).

Depends on: {uses "nf"}[] {uses "nf.unit_group"}[]
:::

:::definition "nf.totally_imaginary" (lean := "NumberField.IsTotallyComplex, NumberField.IsTotallyComplex.complexEmbedding_not_isReal, NumberField.nrRealPlaces_eq_zero_iff")
*Totally imaginary.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/nf.totally_imaginary))

A {bpref "nf"}[number field] $`K` is *totally imaginary* (or *totally complex*) if it cannot be embedded in the real numbers $`\R`; equivalently, $`\R` does not contain the image of any of the homomorphisms from $`K` to $`\C`.

Tau Ceti Review: [`NumberField.IsTotallyComplex`](https://taucetiproject.org/review/#/d/NumberField.IsTotallyComplex), [`NumberField.nrRealPlaces_eq_zero_iff`](https://taucetiproject.org/review/#/d/NumberField.nrRealPlaces_eq_zero_iff).

Depends on: {uses "nf"}[]
:::

:::definition "nf.totally_positive" (lean := "NumberField.IsTotallyPositive, NumberField.totallyPositiveUnits")
*Totally positive.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/nf.totally_positive))

An element $`\alpha` in a {bpref "nf"}[number field] $`K` is *totally positive* if $`\sigma(\alpha)>0` for all real embeddings $`\sigma` of $`K` into $`\R`.

Tau Ceti Review: [`NumberField.IsTotallyPositive`](https://taucetiproject.org/review/#/d/NumberField.IsTotallyPositive), [`NumberField.totallyPositiveUnits`](https://taucetiproject.org/review/#/d/NumberField.totallyPositiveUnits).

Depends on: {uses "nf"}[]
:::

:::definition "nf.totally_real" (lean := "NumberField.IsTotallyReal, Field.exists_primitive_element, minpoly.irreducible, NumberField.isTotallyReal_iff_rootSet_minpoly_subset, NumberField.isTotallyReal_iff_forall_range_subset")
*Totally real.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/nf.totally_real))

A {bpref "nf"}[global number field] $`K` is always of the form $`K=\Q(\alpha)` where $`\alpha` has monic irreducible polynomial $`f(x)\in\Q[x]`.  The field is *totally real* if all of the roots of $`f(x)` in $`\C` lie in the real numbers $`\R`.

Equivalently, $`K` is totally real if all the embeddings of $`K` into $`\C` have image contained in $`\R`.

Tau Ceti Review: [`NumberField.IsTotallyReal`](https://taucetiproject.org/review/#/d/NumberField.IsTotallyReal), [`Field.exists_primitive_element`](https://taucetiproject.org/review/#/d/Field.exists_primitive_element), [`minpoly.irreducible`](https://taucetiproject.org/review/#/d/minpoly.irreducible).

Depends on: {uses "nf"}[]
:::

:::definition "nf.unit_group" (lean := "NumberField.RingOfIntegers, Units, NumberField.Units.torsion, NumberField.Units.exist_unique_eq_mul_prod")
*Unit group of a number field.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/nf.unit_group))

The *unit group* of a {bpref "nf"}[number field] $`K` is the group of units of the {bpref "nf.ring_of_integers"}[ring of integers] of $`K`.  It is a finitely generated abelian group with cyclic torsion subgroup.  A set of generators of a maximal torsion-free subgroup is called a set of {bpref "nf.fundamental_units"}[fundamental units] for $`K`.

The unit group of $`K` has as invariants the {bpref "nf.rank"}[rank]
 and the {bpref "nf.regulator"}[regulator] of $`K`.

Tau Ceti Review: [`NumberField.RingOfIntegers`](https://taucetiproject.org/review/#/d/NumberField.RingOfIntegers), [`Units`](https://taucetiproject.org/review/#/d/Units), [`NumberField.Units.torsion`](https://taucetiproject.org/review/#/d/NumberField.Units.torsion), [`NumberField.Units.exist_unique_eq_mul_prod`](https://taucetiproject.org/review/#/d/NumberField.Units.exist_unique_eq_mul_prod).

Depends on: {uses "nf"}[] {uses "nf.ring_of_integers"}[]
:::

:::definition "nf.unit_signature_rank" (lean := "NumberField.elementSignature, NumberField.unitSignatureRank, NumberField.unitSignatureRank_eq_finrank, NumberField.unitSignatureRank_pos, NumberField.unitSignatureRank_le, NumberField.unitSignatureRank_eq_ite, NumberField.unitSignatureRank_eq_zero_iff")
*Unit signature rank of a number field.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/nf.unit_signature_rank))

Let $`K` be a {bpref "nf"}[number field] with at least one {bpref "nf.real_embedding"}[real embedding], and let $`\sigma_1, \dots, \sigma_{r_1} : K \to \R` be the $`r_1` real embeddings of $`K`.  The *signature* of a nonzero element $`\alpha \in K` is the $`r_1`-tuple of signs of $`\sigma(\alpha)` over all real embeddings $`\sigma` of $`K`, viewed as lying in the additive group $`\F_2`. I.e. the signature is the vector $`(\text{sign}(\sigma_1(\alpha)), \dots, \text{sign}(\sigma_{r_1}(\alpha))) \in \F_2^{r_1}`, where $`\text{sign}(x) = 0` if $`x` is positive, otherwise $`\text{sign}(x) = 1` if $`x` is negative.

The collection of all signatures of units $`\alpha \in \mathcal{O}_K^\times` can be viewed as a subspace of $`\F_2^{r_1}`.  The dimension of this subspace (over $`\F_2`) is the *unit signature rank* of $`K`.

By convention, we define the unit signature rank of a totally complex field to be $`0`.

If $`K` has at least one real embedding, then the unit signature rank is always a positive integer which is at most the number of real embeddings $`r_1` of $`K`.  If $`K` is a real quadratic field, then the unit signature rank of $`K` is $`1` if the fundamental unit for $`K` has norm $`1`, otherwise the unit signature rank of $`K` is $`2` if the fundamental unit for $`K` has norm $`-1`.

Depends on: {uses "nf"}[] {uses "nf.real_embedding"}[]
:::

:::definition "nf.unramified_prime" (lean := "Algebra.IsUnramifiedIn, Algebra.isUnramifiedIn_iff_forall_ramificationIdx_eq_one, Ideal.ramificationIdx, Ideal.IsDedekindDomain.ramificationIdx_eq_normalizedFactors_count, NumberField.not_dvd_discr_iff_isUnramifiedIn")
*Unramified (rational) prime of a number field.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/nf.unramified_prime))

A *unramified (rational) prime* of a {bpref "nf"}[number field ] $`K` is a prime integer $`p` such that the ideal generated by $`p` is factored into distinct prime ideals in the ring of integers $`\mathcal{O}_K` of $`K`
$$`p\mathcal{O}_K = \mathcal{P}_1\cdots \mathcal{P}_k.`

The unramified primes of $`K` are the primes which do not divide the {bpref "nf.discriminant"}[discriminant] of $`K`.

Tau Ceti Review: [`Algebra.IsUnramifiedIn`](https://taucetiproject.org/review/#/d/Algebra.IsUnramifiedIn), [`Algebra.isUnramifiedIn_iff_forall_ramificationIdx_eq_one`](https://taucetiproject.org/review/#/d/Algebra.isUnramifiedIn_iff_forall_ramificationIdx_eq_one), [`Ideal.ramificationIdx`](https://taucetiproject.org/review/#/d/Ideal.ramificationIdx), [`Ideal.IsDedekindDomain.ramificationIdx_eq_normalizedFactors_count`](https://taucetiproject.org/review/#/d/Ideal.IsDedekindDomain.ramificationIdx_eq_normalizedFactors_count), [`NumberField.not_dvd_discr_iff_isUnramifiedIn`](https://taucetiproject.org/review/#/d/NumberField.not_dvd_discr_iff_isUnramifiedIn).

Depends on: {uses "nf"}[] {uses "nf.discriminant"}[]
:::

:::definition "nf.valuation_equivalence" (lean := "AddValuation.exists_rpowAbs_eq_rpow_iff_isEquiv, AddValuation.isEquiv_iff_le_iff_le, AddValuation.isEquiv_iff_exists_eq_mul, AddValuation.rpowAbs, AddValuation.IsEquiv, Valuation.IsEquiv")
*Two notions of equivalence for valuations.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/nf.valuation_equivalence))

Let $`v_1` and $`v_2` are valuations of a ring $`R`, $`p \in \mathbb{R}_{>1}`, and we set $`\lvert x \rvert_1 = p^{-v_1(x)}` and $`\lvert x \rvert_2 = p^{-v_2(x)}`, the following are equivalent:

- there exists a positive real number $`c` such that $`|x|_1 = |x|_2^c` for all $`x\in R`,

- for all elements $`r, s \in R`, $`v_1(r) \le v_1(s)` if and only if $`v_2(r) \le v_2(s)`.

The second form is the definition used in [mathlib](https://leanprover-community.github.io/mathlib4_docs/Mathlib/RingTheory/Valuation/Basic.html#Valuation.IsEquiv).

Tau Ceti Review: [`Valuation.IsEquiv`](https://taucetiproject.org/review/#/d/Valuation.IsEquiv).
:::

:::definition "nf.weil_height"
*Weil height.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/nf.weil_height))

The (*logarithmic*) *Weil height* of a nonzero rational number $`a/b\in\mathbb{Q}` in lowest terms is the quantity

$$`h(a/b) = \log\max\bigl\{|a|,|b|\bigr\}.`
 The height of $`0` is taken to be $`0.`

The (*absolute logarithmic*) *Weil height* of an element $`\alpha` in a {bpref "nf"}[number field] $`K` is the quantity

$$`h(\alpha) = \frac{1}{[K:\mathbb{Q}]} \sum_{v\in M_K} [K_v:\mathbb{Q}_v]\log\max\bigl\{\|\alpha\|_v,1\bigr\},`

where $`M_K` is an appropriately normalized set of inequivalent absolute values on $`K`. More generally, the height of a point $`P=[\alpha_0,\alpha_1,\ldots,\alpha_n]` in projective space $`\mathbb{P}^n(K)` is given by

$$`h(P) = \frac{1}{[K:\mathbb{Q}]} \sum_{v\in M_K} [K_v:\mathbb{Q}_v]\log\max_{0\le i\le n}\bigl\{\|\alpha_i\|_v\bigr\}.`

If $`\mathcal{L}` is a very amply line bundle on a {bpref "ag.variety"}[projective variety] $`V` inducing an embedding $`\iota \colon V \hookrightarrow \mathbb{P}^n`, then the Weil height associated on $`X` associated to $`\mathcal{L}` is given by

$$`h_{\mathcal{L}}(P) = h(\iota(P)).`

This definition can be extended to all line bundles by using the following linearity:

$$`h_{\mathcal{L}_1 \otimes \mathcal{L}_2}(P) = h_{\mathcal{L}_1}(P) + h_{\mathcal{L}_2}(P).`

*Partially formalised*: the Work tracker says what is missing. Declarations (Mathlib · LeanBridge): `NumberField.absLogHeight₁`, `Projectivization.absLogHeight`, `AlgebraicGeometry.Scheme.Hom.lineBundleHeight`, `Rat.logHeight₁_eq_log_max`, `AlgebraicGeometry.Scheme.Hom.isHomogeneousCoordinates_comp_projectiveMap_iff`, `AlgebraicGeometry.Scheme.isGloballyGenerated_of_isRelativelyVeryAmple`, `AlgebraicGeometry.Scheme.exists_abs_sectionsHeight_sub_lineBundleHeight_le`, `AlgebraicGeometry.Scheme.exists_lineBundleHeight_add_le`.

Tau Ceti Review: [`NumberField.absLogHeight₁`](https://taucetiproject.org/review/#/d/NumberField.absLogHeight%E2%82%81).

Depends on: {uses "ag.variety"}[] {uses "nf"}[]
:::

:::definition "nf.weil_polynomial"
*Weil polynomial.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/nf.weil_polynomial))

For a prime power $`q`, a *Weil $`q`-polynomial* is a monic polynomial with integer coefficients whose complex roots are of absolute value $`\sqrt{q}`.

Given $`q` and a nonnegative integer $`d`, there are only finitely many Weil $`q`-polynomials of degree $`d`.

The {bpref "av.fq.weil_polynomial"}[characteristic polynomial] of an {bpref "ag.abelian_variety"}[abelian variety] over $`\F_q` is a Weil $`q`-polynomial, but it is not quite true that every Weil $`q`-polynomial arises in this way.  Every irreducible Weil $`q`-polynomial has a unique power that is the characteristic polynomial of a {bpref "av.simple"}[simple abelian variety] over $`\F_q`; it is the products of these powers that arise from abelian varieties.

*Partially formalised*: the Work tracker says what is missing. Declarations (LeanBridge): `Polynomial.IsWeilPolynomial`, `Polynomial.finite_setOfPred_isWeilPolynomial`, `Polynomial.IsWeilPolynomial.mahlerMeasure_le`.

Depends on: {uses "ag.abelian_variety"}[] {uses "av.simple"}[]
:::

:::definition "nf.zk_index" (lean := "NumberField.fieldIndex, NumberField.dvd_fieldIndex_iff, TauCeti.NumberField.IntegralPrimitiveElement.index, NumberField.isCommonIndexDivisor_iff_dvd_fieldIndex, NumberField.fieldIndex_eq_one_of_isMonogenic")
*Index of a number field.* ([LMFDB](https://beta.lmfdb.org/knowledge/show/nf.zk_index))

If $`K` is a {bpref "nf"}[number field] with {bpref "nf.ring_of_integers"}[ring of integers] $`\mathcal{O}_K`, then for all $`\alpha\in\mathcal{O}_K` such that $`K=\Q(\alpha)`, the index of $`\alpha`, $`i(\alpha)` is the {bpref "nf.index"}[index] of the {bpref "nf.order"}[order] $`\Z[\alpha]`.

The *index of the number field* is the greatest common divisor of all $`i(\alpha)` with $`\alpha` as above.

Tau Ceti Review: [`TauCeti.NumberField.IntegralPrimitiveElement.index`](https://taucetiproject.org/review/#/d/TauCeti.NumberField.IntegralPrimitiveElement.index).

Depends on: {uses "nf"}[] {uses "nf.order"}[] {uses "nf.ring_of_integers"}[]
:::
