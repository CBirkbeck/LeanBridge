import Mathlib.FieldTheory.Galois.Infinite
import TauCeti.AlgebraicGeometry.AbelianVariety.End.Etale
import TauCeti.AlgebraicGeometry.AbelianVariety.Isogeny.TangentSpace
import TauCeti.AlgebraicGeometry.AbelianVariety.TateModule.Divisibility
import TauCeti.AlgebraicGeometry.FiniteEtale.Fiber
import TauCeti.AlgebraicGeometry.GroupScheme.Torsion.Etale
import TauCeti.AlgebraicGeometry.RationalPoint.FixedField
import TauCeti.RepresentationTheory.Homological.ContCohomology.LongExact
import LeanBridge.ForMathlib.AlgebraicGeometry.AbelianVariety.BaseChangeInjective
import LeanBridge.ForMathlib.AlgebraicGeometry.AbelianVariety.GaloisCoefficients

/-!
# The Kummer maps of an abelian variety

Let `A` be an abelian variety over a field `K`, `L` a field extension of `K`, `Lˢ` its separable
closure and `G_L = Gal(Lˢ / L)`. The points `A(L)` of `A` with values in `L`
(`TauCeti.AlgebraicGeometry.AbelianVariety.Point`, here written additively) are the morphisms
`Spec L ⟶ A` over `Spec K`, a commutative group under the group law of `A`. For `L = K` they are the
rational points `A(K)`, and for the completion `K_v` of a number field `K` at a place `v` the local
points `A(K_v)`.

By Galois descent of points, `A(L)` is the group `H⁰(G_L, A(Lˢ))` of the points of `A(Lˢ)` fixed by
`G_L`. If `n` is invertible in `K`, multiplication by `n` on `A` is an étale isogeny, so `A(Lˢ)` is
divisible by `n`, and the Kummer sequence `0 → A(Lˢ)[n] → A(Lˢ) → A(Lˢ) → 0` of discrete
`G_L`-modules is exact. Its connecting homomorphism, read on `A(L)`, is the **Kummer map**
`A(L) → H¹(G_L, A[n])`: the class of `P` is that of the cocycle `σ ↦ σ Q - Q`, for any `Q ∈ A(Lˢ)`
with `n Q = P`. By the long exact sequence of continuous cohomology, its kernel is `n A(L)`, so it
induces an injection `A(L) / n A(L) → H¹(G_L, A[n])`, whose image is the kernel of the map
`H¹(G_L, A[n]) → H¹(G_L, A(Lˢ))` induced by the inclusion `A[n] → A`. For `L = K` this is the
connecting homomorphism `A(K) / n A(K) → H¹(G_K, A[n])`, and for `L = K_v` the local one
`A(K_v) / n A(K_v) → H¹(G_{K_v}, A[n])`, of the Selmer groups (LMFDB `ag.selmer_group`). The same
sequence shows that the image of `H¹(G_L, A[n]) → H¹(G_L, A(Lˢ))` is the `n`-torsion of
`H¹(G_L, A(Lˢ))`.

## Main definitions

* `TauCeti.AlgebraicGeometry.AbelianVariety.pointMap`: the map `A(L) → A(L')` along a `K`-algebra
  homomorphism `L → L'`.
* `TauCeti.AlgebraicGeometry.AbelianVariety.basePointCoeff` and
  `TauCeti.AlgebraicGeometry.AbelianVariety.basePointEquivInvariants`: the map `A(L) → A(Lˢ)` and
  the isomorphism `A(L) ≃ H⁰(G_L, A(Lˢ))`.
* `TauCeti.AlgebraicGeometry.AbelianVariety.kummerShortExact`: the Kummer sequence
  `0 → A(Lˢ)[n] → A(Lˢ) → A(Lˢ) → 0`.
* `TauCeti.AlgebraicGeometry.AbelianVariety.kummerMap`: the Kummer map `A(L) → H¹(G_L, A[n])`.
* `TauCeti.AlgebraicGeometry.AbelianVariety.kummerCocycle`: the cocycle `σ ↦ σ Q - Q`.
* `TauCeti.AlgebraicGeometry.AbelianVariety.kummerClassMap` (LMFDB `ag.selmer_group`): the
  connecting homomorphism `A(L) / n A(L) → H¹(G_L, A[n])`.

## Main results

* `TauCeti.AlgebraicGeometry.AbelianVariety.range_basePointCoeff`: the points of `A(Lˢ)` fixed by
  `G_L` are those of `A(L)`.
* `TauCeti.AlgebraicGeometry.AbelianVariety.pointCoeffMap_basePointCoeff`: the map `A(Kˢ) → A(Lˢ)`
  along an embedding of separable closures extends the map `A(K) → A(L)`.
* `TauCeti.AlgebraicGeometry.AbelianVariety.nsmul_surjective_pointCoeff`: `A(Lˢ)` is divisible by
  every `n` invertible in `K`.
* `TauCeti.AlgebraicGeometry.AbelianVariety.finite_torsionCoeff`: `A(Lˢ)[n]` is finite for every `n`
  invertible in `K`.
* `TauCeti.AlgebraicGeometry.AbelianVariety.kummerMap_eq_H1pi`: the Kummer class of `P` is the class
  of `σ ↦ σ Q - Q`, for any `Q` with `n Q = P`.
* `TauCeti.AlgebraicGeometry.AbelianVariety.ker_kummerMap`: the kernel of the Kummer map is
  `n A(L)`.
* `TauCeti.AlgebraicGeometry.AbelianVariety.kummerClassMap_injective` (LMFDB `ag.selmer_group`):
  `A(L) / n A(L)` injects into `H¹(G_L, A[n])`.
* `TauCeti.AlgebraicGeometry.AbelianVariety.range_kummerClassMap` (LMFDB `ag.selmer_group`): the
  image of `A(L) / n A(L)` is the kernel of `H¹(G_L, A[n]) → H¹(G_L, A(Lˢ))`.
* `TauCeti.AlgebraicGeometry.AbelianVariety.range_explicitCoeff1_torsionCoeffIncl`: the image of
  `H¹(G_L, A[n]) → H¹(G_L, A(Lˢ))` is the `n`-torsion of `H¹(G_L, A(Lˢ))`.

## References

* J. S. Milne, *Abelian Varieties*, version 2.0 (2008), Theorem 7.2 and Remark 7.3.
* J. S. Milne, *Arithmetic Duality Theorems*, 2nd ed. (2006), Chapter I, §6.
* [J. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], X.4, for elliptic curves.
-/

open AddSubgroup CategoryTheory AlgebraicGeometry MonObj TauCeti ContCohomology

universe u

namespace TauCeti.AlgebraicGeometry.AbelianVariety

variable {K : Type u} [Field K] (A : AbelianVariety K) (L : Type u) [Field L] [Algebra K L] (n : ℕ)
  (hn : (n : K) ≠ 0) {L' : Type u} [Field L'] [Algebra K L'] (φ : L →ₐ[K] L')
  (P : Additive (A.Point L))

variable {L} in
/-- The map `A(L) → A(L')` along a `K`-algebra homomorphism `φ : L → L'` of field extensions of `K`:
a point `Spec L ⟶ A` is sent to its composite with `Spec φ : Spec L' ⟶ Spec L`. -/
noncomputable def pointMap : Additive (A.Point L) →+ Additive (A.Point L') where
  toFun P := Additive.ofMul (φ.specOverHom ≫ P.toMul)
  map_zero' := congrArg Additive.ofMul (comp_one _)
  map_add' _ _ := congrArg Additive.ofMul (comp_mul _ _ _)

variable {L} in
lemma pointMap_comp {L'' : Type u} [Field L''] [Algebra K L''] (ψ : L' →ₐ[K] L'') :
    A.pointMap (ψ.comp φ) P = A.pointMap ψ (A.pointMap φ P) :=
  congrArg Additive.ofMul <| (congrArg (· ≫ P.toMul) (φ.specOverHom_comp ψ)).trans <|
    Category.assoc _ _ _

variable {L} in
lemma pointMap_injective : Function.Injective (A.pointMap φ) :=
  fun _ _ h ↦ Additive.toMul.injective <| (Over.forget _).map_injective <|
    (cancel_epi (Spec.map (CommRingCat.ofHom φ.toRingHom))).mp <|
      congrArg (fun P : Additive (A.Point L') ↦ P.toMul.left) h

/-- The map `A(L) → A(Lˢ)` induced by the inclusion of `L` into its separable closure `Lˢ`: a point
`Spec L ⟶ A` is sent to its composite with `Spec Lˢ ⟶ Spec L`. -/
noncomputable def basePointCoeff : Additive (A.Point L) →+ A.PointCoeff L :=
  A.pointMap (IsScalarTower.toAlgHom K L (SeparableClosure L))

lemma basePointCoeff_injective : Function.Injective (A.basePointCoeff L) :=
  A.pointMap_injective _

lemma smul_basePointCoeff (g : AbsoluteGaloisGroup L) :
    g • A.basePointCoeff L P = A.basePointCoeff L P :=
  (A.pointMap_comp _ P (g.toAlgHom.restrictScalars K)).symm.trans <|
    congrArg (A.pointMap · P) (AlgHom.ext g.commutes)

/-- **Galois descent of points**: the points of `A(Lˢ)` fixed by `G_L` are those of `A(L)`. -/
lemma range_basePointCoeff :
    (A.basePointCoeff L).range = H0 (AbsoluteGaloisGroup L) (A.PointCoeff L) := by
  refine le_antisymm (fun _ ⟨P, hP⟩ ↦ hP ▸ A.smul_basePointCoeff L P) fun Q hQ ↦ ?_
  let S : Set (SeparableClosure L →+* SeparableClosure L) :=
    Set.range fun g : AbsoluteGaloisGroup L ↦ (g : SeparableClosure L →+* SeparableClosure L)
  have hS : Set.range (IsScalarTower.toAlgHom K L (SeparableClosure L)) = {a | ∀ σ ∈ S, σ a = a} :=
    Set.ext fun a ↦ by simpa [S] using InfiniteGalois.mem_range_algebraMap_iff_fixed a
  have hQS : ∀ σ ∈ S, Spec.map (CommRingCat.ofHom σ) ≫ Q.toMul.left = Q.toMul.left :=
    Set.forall_mem_range.mpr fun g ↦ congrArg (fun P : A.PointCoeff L ↦ P.toMul.left) (hQ g)
  exact ⟨.ofMul <| Over.homMk _ ((AlgHom.fromSpecOverEquivOfRangeEq _ S hS A.toOver.hom).symm
    ⟨_, Over.w Q.toMul, hQS⟩).2, congrArg Additive.ofMul <| (Over.forget _).map_injective <|
      AlgHom.SpecMap_comp_fromSpecOverEquivOfRangeEq_symm_apply _ S hS A.toOver.hom _⟩

/-- The isomorphism `A(L) ≃ H⁰(G_L, A(Lˢ))` given by the map `A(L) → A(Lˢ)`
(`TauCeti.AlgebraicGeometry.AbelianVariety.basePointCoeff`). -/
noncomputable def basePointEquivInvariants :
    Additive (A.Point L) ≃+ H0 (AbsoluteGaloisGroup L) (A.PointCoeff L) :=
  (AddMonoidHom.ofInjective (A.basePointCoeff_injective L)).trans <|
    AddEquiv.addSubgroupCongr (A.range_basePointCoeff L)

/-- The map `A(Kˢ) → A(Lˢ)` along a `K`-embedding `τ : Kˢ → Lˢ` of separable closures extends the
map `A(K) → A(L)`. -/
lemma pointCoeffMap_basePointCoeff (τ : SeparableClosure K →ₐ[K] SeparableClosure L)
    (R : Additive (A.Point K)) : A.pointCoeffMap τ (A.basePointCoeff K R) =
      A.basePointCoeff L (A.pointMap (Algebra.ofId K L) R) :=
  (A.pointMap_comp _ R τ).symm.trans <| (congrArg (A.pointMap · R) (Subsingleton.elim _ _)).trans <|
    A.pointMap_comp _ R _

/-- **The group `A(Lˢ)` is divisible by every `n` invertible in `K`**: multiplication by `n` on `A`
is then an étale isogeny, so its fibre over a point with values in the separably closed field `Lˢ`
has a point with values in `Lˢ`. -/
lemma nsmul_surjective_pointCoeff (h : (n : K) ≠ 0) :
    Function.Surjective (nsmulAddMonoidHom n : A.PointCoeff L →+ A.PointCoeff L) := by
  intro P
  have h' : ((n : ℤ) : K) ≠ 0 := (Int.cast_natCast n).trans_ne h
  have : Surjective (Hom.toSchemeHom (A.mulBy n)) := (A.isIsogeny_mulBy_of_ne_zero h').surjective
  have : Etale (Hom.toSchemeHom (A.mulBy n)) := A.etale_mulBy_of_intCast_ne_zero h'
  rcases A.exists_zpow_eq_of_isSepClosed n P.toMul with ⟨Q, hQ⟩
  exact ⟨Additive.ofMul Q, congrArg Additive.ofMul <| (zpow_natCast Q n).symm.trans hQ⟩

/-- **The torsion `A(Lˢ)[n]` is finite for every `n` invertible in `K`**: the kernel `A[n]` of
multiplication by `n` is then a finite étale group scheme over `K`, and `A(Lˢ)[n]` is its group of
points with values in `Lˢ`. -/
lemma finite_torsionCoeff (h : (n : K) ≠ 0) : Finite (A.TorsionCoeff L n) := by
  have h' : ((n : ℤ) : K) ≠ 0 := (Int.cast_natCast n).trans_ne h
  let G : CommGrp (Over (Spec (.of K))) := .mk A.toOver
  let x : Spec (.of (SeparableClosure L)) ⟶ Spec (.of K) :=
    Spec.map (CommRingCat.ofHom (algebraMap K (SeparableClosure L)))
  have : IsFinite (GroupScheme.torsion G n).X.hom := A.isFinite_torsion_hom_of_intCast_ne_zero h'
  have : Etale (GroupScheme.torsion G n).X.hom :=
    GroupScheme.etale_torsion_hom_of_intCast_ne_zero G h'
  have : Finite (Over.mk x ⟶ (GroupScheme.torsion G n).X) :=
    .of_equiv ((FiniteEtaleScheme.fiber x).obj (.ofHom (GroupScheme.torsion G n).X.hom))
      ((FiniteEtaleScheme.fiberCompInclIso x).app _).toEquiv
  exact .of_injective (fun P ↦ (GroupScheme.torsionPointsMulEquiv G n (Over.mk x)).symm
    ⟨P.1.toMul, (zpow_natCast _ n).trans (torsionBy.nsmul_iff.mp P.2)⟩) fun _ _ h ↦ Subtype.ext <|
      congrArg Subtype.val ((GroupScheme.torsionPointsMulEquiv G n _).symm.injective h)

/-- The **Kummer sequence** `0 → A(Lˢ)[n] → A(Lˢ) → A(Lˢ) → 0` of an abelian variety `A` over `K`,
for `n` invertible in `K` and a field extension `L` of `K`: a short exact sequence of discrete
`G_L`-modules, whose last map is multiplication by `n`. -/
noncomputable def kummerShortExact : DiscreteShortExact (AbsoluteGaloisGroup L) (A.TorsionCoeff L n)
    (A.PointCoeff L) (A.PointCoeff L) where
  incl := (A.PointCoeff L)[n].subtype
  proj := nsmulAddMonoidHom n
  incl_equivariant _ _ := rfl
  proj_equivariant g P := smul_comm n g P
  incl_injective := Subtype.val_injective
  proj_surjective := A.nsmul_surjective_pointCoeff L n hn
  exact _ := torsionBy.nsmul_iff.symm.trans (Set.ext_iff.mp Subtype.range_coe _).symm

/-- The **Kummer map** `A(L) → H¹(G_L, A(Lˢ)[n])` of an abelian variety `A` over `K`, for `n`
invertible in `K` and a field extension `L` of `K`: the connecting homomorphism
`H⁰(G_L, A(Lˢ)) → H¹(G_L, A(Lˢ)[n])` of the Kummer sequence
(`TauCeti.AlgebraicGeometry.AbelianVariety.kummerShortExact`), read on `A(L)` through the
isomorphism `A(L) ≃ H⁰(G_L, A(Lˢ))`. -/
noncomputable def kummerMap :
    Additive (A.Point L) →+ H1 (AbsoluteGaloisGroup L) (A.TorsionCoeff L n) :=
  (A.kummerShortExact L n hn).explicitDelta0.comp (A.basePointEquivInvariants L).toAddMonoidHom

variable {A L n P} in
/-- The **Kummer cocycle** `σ ↦ σ Q - Q` of `G_L` with values in `A(Lˢ)[n]`, for a point `Q` of
`A(Lˢ)` whose multiple `n Q` is a point `P` of `A(L)`. -/
noncomputable def kummerCocycle {Q : A.PointCoeff L} (hQ : n • Q = A.basePointCoeff L P) :
    Z1 (AbsoluteGaloisGroup L) (A.TorsionCoeff L n) :=
  ⟨fun σ ↦ ⟨σ • Q - Q, torsionBy.nsmul_iff.mpr <| by
      rw [nsmul_sub, smul_comm, hQ, smul_basePointCoeff, sub_self]⟩,
    mem_Z1_of_injective_comp_eq_d0 (A.PointCoeff L)[n].subtype_injective (fun _ _ ↦ rfl)
      fun _ ↦ rfl⟩

variable {A L n P} in
/-- **The Kummer class of a point `P` of `A(L)` is the class of the cocycle `σ ↦ σ Q - Q`**
(`TauCeti.AlgebraicGeometry.AbelianVariety.kummerCocycle`), for any point `Q` of `A(Lˢ)` with
`n Q = P`. -/
lemma kummerMap_eq_H1pi {Q : A.PointCoeff L} (hQ : n • Q = A.basePointCoeff L P) :
    A.kummerMap L n hn P = H1pi _ _ (kummerCocycle hQ) :=
  (A.kummerShortExact L n hn).explicitDelta0_apply _ hQ fun _ ↦ rfl

/-- **The kernel of the Kummer map `A(L) → H¹(G_L, A[n])` is `n A(L)`.** -/
lemma ker_kummerMap : (A.kummerMap L n hn).ker = (nsmulAddMonoidHom n).range :=
  (A.kummerShortExact L n hn).ker_explicitDelta0_comp (A.basePointEquivInvariants L).injective
    (eY := (A.basePointEquivInvariants L).toAddMonoidHom) (A.basePointEquivInvariants L).surjective
    fun P ↦ Subtype.ext (map_nsmul (A.basePointCoeff L) n P).symm

/-- The **connecting homomorphism** `A(L) / n A(L) → H¹(G_L, A(Lˢ)[n])` (LMFDB `ag.selmer_group`) of
an abelian variety `A` over `K`, for `n` invertible in `K` and a field extension `L` of `K`: the
homomorphism induced by the Kummer map (`TauCeti.AlgebraicGeometry.AbelianVariety.kummerMap`), whose
kernel is `n A(L)`. For a number field `K` and `n ≥ 1`, the case `L = K` is the connecting
homomorphism `A(K) / n A(K) → H¹(G_K, A[n])`, and the case `L = K_v` is the homomorphism
`A(K_v) / n A(K_v) → H¹(G_{K_v}, A[n])` at a place `v` of `K`. -/
noncomputable def kummerClassMap : Additive (A.Point L) ⧸ (nsmulAddMonoidHom n).range →+
    H1 (AbsoluteGaloisGroup L) (A.TorsionCoeff L n) :=
  QuotientAddGroup.lift _ (A.kummerMap L n hn) (A.ker_kummerMap L n hn).ge

/-- **The homomorphism `A(L) / n A(L) → H¹(G_L, A[n])` is injective** (LMFDB `ag.selmer_group`). -/
lemma kummerClassMap_injective : Function.Injective (A.kummerClassMap L n hn) :=
  (QuotientAddGroup.injective_lift_iff _ _ _).mpr (A.ker_kummerMap L n hn).symm

/-- **The image of `A(L) / n A(L) → H¹(G_L, A[n])` is the kernel of the map
`H¹(G_L, A[n]) → H¹(G_L, A(Lˢ))`** (LMFDB `ag.selmer_group`) induced by the inclusion `A[n] → A`. -/
lemma range_kummerClassMap : (A.kummerClassMap L n hn).range =
    (explicitCoeff1 _ _ (A.torsionCoeffIncl L n) continuous_of_discreteTopology).ker :=
  (AddMonoidHom.exact_iff.mp <| (A.kummerShortExact L n hn).exact_lift_explicitDelta0_comp
    (A.basePointEquivInvariants L).surjective (A.ker_kummerMap L n hn).ge).symm

/-- **The image of `H¹(G_L, A[n]) → H¹(G_L, A(Lˢ))` is the `n`-torsion of `H¹(G_L, A(Lˢ))`** for `n`
invertible in `K`, by the long exact sequence of the Kummer sequence
(`TauCeti.AlgebraicGeometry.AbelianVariety.kummerShortExact`): multiplication by `n` on `A(Lˢ)`
induces multiplication by `n` on `H¹(G_L, A(Lˢ))`. -/
lemma range_explicitCoeff1_torsionCoeffIncl (h : (n : K) ≠ 0) :
    (explicitCoeff1 _ _ (A.torsionCoeffIncl L n) continuous_of_discreteTopology).range =
      (H1 (AbsoluteGaloisGroup L) (A.PointCoeff L))[n] :=
  (A.kummerShortExact L n h).explicitLongExact_H1B.trans <| AddSubgroup.ext fun c ↦ by
    rw [AddMonoidHom.mem_ker, explicitCoeff1_eq_nsmul _ _ _ _ fun _ ↦ rfl, torsionBy.nsmul_iff]

end TauCeti.AlgebraicGeometry.AbelianVariety
