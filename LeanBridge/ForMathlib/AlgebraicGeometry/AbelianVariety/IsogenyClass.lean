import LeanBridge.ForMathlib.AlgebraicGeometry.AbelianVariety.Isogenous
import LeanBridge.ForMathlib.AlgebraicGeometry.AbelianVariety.MulByIsogeny
import TauCeti.AlgebraicGeometry.GroupScheme.Isogeny.FactorisationDual
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Dimension

/-!
# Isogeny classes of abelian varieties

Two abelian varieties over a field `K` are isogenous if there is an isogeny between them (LMFDB
`av.isogeny`), and the isogeny class of an abelian variety `A` is the set of isomorphism classes of
abelian varieties over `K` isogenous to `A` (LMFDB `av.isogeny_class`, `g2c.isogeny_class`), with
an isogeny from `A` or to `A`. This file proves that being isogenous is symmetric, hence an
equivalence relation, when `K` has characteristic zero, so that the isogenies from `A` are then
enough, and two abelian varieties have the same isogeny class exactly when they are isogenous.

An isogeny `f : A ⟶ B`, a finite and surjective homomorphism, is flat, so it is an isogeny of group
schemes over `Spec K` whose degree, the rank of its kernel `A ×_B Spec K` over `K`, is a positive
integer `n`, constant since `Spec K` is a point. By Tau Ceti's
`TauCeti.GroupScheme.factorisationDual`, multiplication by `n` on `A` factors through `f`: there is
a homomorphism `f' : B ⟶ A` with `f ≫ f' = [n]` and `f' ≫ f = [n]`. If `n` is invertible in `K`,
then `[n]` is surjective (`TauCeti.AlgebraicGeometry.AbelianVariety.surjective_mulBy`), so `f'` is
surjective too, and it is an isogeny since `A` and `B` have the same dimension.

In characteristic `p > 0` this covers the isogenies of degree prime to `p`. For the others, that
`[p]` is surjective needs the theorem of the cube, which is not formalised, so the symmetry of being
isogenous over a field of positive characteristic, such as a finite field, is not proved.

## Main definitions

* `TauCeti.AlgebraicGeometry.AbelianVariety.Hom.degree`: the degree of a homomorphism of abelian
  varieties, the rank of its kernel.
* `TauCeti.AlgebraicGeometry.AbelianVariety.IsIsogeny.factorisationDual`: the homomorphism
  `f' : B ⟶ A` with `f ≫ f' = [n]` for an isogeny `f : A ⟶ B` of degree `n`.
* `TauCeti.AlgebraicGeometry.AbelianVariety.IsomorphismClass`: the isomorphism classes of abelian
  varieties over `K`.
* `TauCeti.AlgebraicGeometry.AbelianVariety.isogenyClass` (LMFDB `av.isogeny_class`,
  `g2c.isogeny_class`): the isogeny class of an abelian variety.

## Main results

* `TauCeti.AlgebraicGeometry.AbelianVariety.IsIsogeny.dim_eq`: isogenous abelian varieties have
  the same dimension.
* `TauCeti.AlgebraicGeometry.AbelianVariety.IsIsogeny.isogenyOfDegree`: an isogeny of abelian
  varieties is an isogeny of group schemes of constant degree, Tau Ceti's
  `TauCeti.GroupScheme.IsogenyOfDegree`.
* `TauCeti.AlgebraicGeometry.AbelianVariety.IsIsogeny.comp_factorisationDual` and
  `TauCeti.AlgebraicGeometry.AbelianVariety.IsIsogeny.factorisationDual_comp`: both composites of an
  isogeny of degree `n` with its factorisation dual are multiplication by `n`.
* `TauCeti.AlgebraicGeometry.AbelianVariety.IsIsogeny.isIsogeny_factorisationDual`: the
  factorisation dual of an isogeny whose degree is invertible in `K` is an isogeny.
* `TauCeti.AlgebraicGeometry.AbelianVariety.IsIsogenous.symm` (LMFDB `av.isogeny`): over a field of
  characteristic zero, being isogenous is symmetric.
* `TauCeti.AlgebraicGeometry.AbelianVariety.isIsogenous_equivalence` (LMFDB `av.isogeny`): over a
  field of characteristic zero, being isogenous is an equivalence relation.
* `TauCeti.AlgebraicGeometry.AbelianVariety.mk_mem_isogenyClass_iff` (LMFDB `av.isogeny_class`):
  the isomorphism class of `B` lies in the isogeny class of `A` exactly when there is an isogeny
  from `A` to `B` or from `B` to `A`.
* `TauCeti.AlgebraicGeometry.AbelianVariety.mk_mem_isogenyClass_iff_isIsogenous` (LMFDB
  `g2c.isogeny_class`): over a field of characteristic zero, the isomorphism class of `B` lies in
  the isogeny class of `A` exactly when `A` is isogenous to `B`.
* `TauCeti.AlgebraicGeometry.AbelianVariety.isogenyClass_eq_iff` (LMFDB `g2c.isogeny_class`): over
  a field of characteristic zero, two abelian varieties have the same isogeny class exactly when
  they are isogenous.

## References

* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, §2.4.
* J. S. Milne, *Abelian Varieties*, Chapter I, §7.
-/

open CategoryTheory AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.AbelianVariety

open scoped MonObj Hom

universe u

variable {K : Type u} [Field K] {A B : AbelianVariety K} {f : A ⟶ B} (n : ℕ)

variable (f) in
lemma Hom.toOverHom_pow : Hom.toOverHom (f ^ n) = Hom.toOverHom f ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, Hom.toOverHom_one]
  | succ m ih => rw [pow_succ, pow_succ, Hom.toOverHom_mul, ih]

variable (A) in
lemma toOverHom_mulBy_natCast : Hom.toOverHom (A.mulBy n) = 𝟙 A.toOver ^ n := by
  rw [mulBy_eq_zpow, zpow_natCast, Hom.toOverHom_pow, Hom.toOverHom_id]

variable (A) in
lemma hom_mulBy_natCast : (A.mulBy n).hom = (n : CategoryTheory.End (CommGrp.mk A.toOver)).asHom :=
  CommGrp.hom_ext _ _ <| (A.toOverHom_mulBy_natCast n).trans
    ((CommGrp.mk A.toOver).natCast_hom_hom_hom n).symm

/-- **Isogenous abelian varieties have the same dimension**: an isogeny is finite, flat and
surjective. -/
lemma IsIsogeny.dim_eq (hf : IsIsogeny f) : A.dim = B.dim :=
  have : IsFinite (Hom.toSchemeHom f) := hf.isFinite
  have : Surjective (Hom.toSchemeHom f) := hf.surjective
  have : Flat (Hom.toSchemeHom f) := hf.flat
  (Hom.toSchemeHom f).topologicalKrullDim_eq_of_flat_of_surjective_of_locallyQuasiFinite

instance : LocallyOfFinitePresentation f.hom.hom.hom.hom.left :=
  have : IsProper (Hom.toSchemeHom f) := isProper_toSchemeHom f
  inferInstanceAs (LocallyOfFinitePresentation (Hom.toSchemeHom f))

variable (f) in
/-- The **degree** of a homomorphism `f : A ⟶ B` of abelian varieties over `K`: the rank over `K`
of its kernel `A ×_B Spec K`, Tau Ceti's degree `TauCeti.GroupScheme.degree` of the underlying
homomorphism of group schemes at the point of `Spec K`. It is meaningful when `f` is an isogeny,
and then positive. -/
noncomputable def Hom.degree : ℕ :=
  GroupScheme.degree ((CommGrp.forget₂Grp _).map f.hom) (IsLocalRing.closedPoint K)

/-- **An isogeny of abelian varieties is an isogeny of group schemes of constant degree**: the
underlying homomorphism of group schemes over `Spec K` of an isogeny `f` is finite, flat and
surjective, of degree `Hom.degree f` at the point of `Spec K`. -/
lemma IsIsogeny.isogenyOfDegree (hf : IsIsogeny f) :
    GroupScheme.IsogenyOfDegree ((CommGrp.forget₂Grp _).map f.hom) (Hom.degree f) where
  isIsogeny := (isIsogeny_iff_groupScheme_isIsogeny f).mp hf
  degree_eq s := congrArg _ (Subsingleton.elim s _)

lemma IsIsogeny.degree_pos (hf : IsIsogeny f) : 0 < Hom.degree f :=
  have : IsFinite ((CommGrp.forget₂Grp _).map f.hom).hom.hom.left := hf.isFinite
  have : Flat ((CommGrp.forget₂Grp _).map f.hom).hom.hom.left := hf.flat
  GroupScheme.degree_pos _ _

/-- The **factorisation dual** of an isogeny `f : A ⟶ B` of degree `n`: the homomorphism
`f' : B ⟶ A` with `f ≫ f' = [n]` (`IsIsogeny.comp_factorisationDual`), Tau Ceti's
`TauCeti.GroupScheme.factorisationDual` of the underlying isogeny of group schemes. It also
satisfies `f' ≫ f = [n]` (`IsIsogeny.factorisationDual_comp`), and it is an isogeny when `n` is
invertible in `K` (`IsIsogeny.isIsogeny_factorisationDual`). -/
noncomputable def IsIsogeny.factorisationDual (hf : IsIsogeny f) : B ⟶ A :=
  InducedCategory.homMk (GroupScheme.factorisationDual f.hom hf.isogenyOfDegree)

/-- **Multiplication by the degree factors through an isogeny**: for an isogeny `f : A ⟶ B` of
degree `n`, the composite of `f` with its factorisation dual is `[n]` on `A`. -/
lemma IsIsogeny.comp_factorisationDual (hf : IsIsogeny f) :
    f ≫ hf.factorisationDual = A.mulBy (Hom.degree f) :=
  InducedCategory.hom_ext <| (GroupScheme.comp_factorisationDual f.hom hf.isogenyOfDegree).trans
    (A.hom_mulBy_natCast _).symm

/-- **The other composite is multiplication by the degree too**: for an isogeny `f : A ⟶ B` of
degree `n`, the composite of its factorisation dual with `f` is `[n]` on `B`. -/
lemma IsIsogeny.factorisationDual_comp (hf : IsIsogeny f) :
    hf.factorisationDual ≫ f = B.mulBy (Hom.degree f) :=
  InducedCategory.hom_ext <| (GroupScheme.factorisationDual_comp f.hom hf.isogenyOfDegree).trans
    (B.hom_mulBy_natCast _).symm

/-- **The factorisation dual of an isogeny of degree invertible in `K` is an isogeny**: if the
degree `n` of an isogeny `f : A ⟶ B` is nonzero in `K`, then `[n]` on `A` is surjective, hence so
is the factorisation dual `B ⟶ A`, which is then an isogeny since `A` and `B` have the same
dimension. -/
lemma IsIsogeny.isIsogeny_factorisationDual (hf : IsIsogeny f) (hn : (Hom.degree f : K) ≠ 0) :
    IsIsogeny hf.factorisationDual :=
  have : Surjective (Hom.toSchemeHom f ≫ Hom.toSchemeHom hf.factorisationDual) := by
    rw [← Hom.toSchemeHom_comp, hf.comp_factorisationDual]
    exact A.surjective_mulBy <| (Int.cast_natCast _).trans_ne hn
  have : Surjective (Hom.toSchemeHom hf.factorisationDual) := .of_comp (Hom.toSchemeHom f) _
  isIsogeny_of_surjective_of_dim_eq _ hf.dim_eq.symm

variable [CharZero K] in
/-- **Being isogenous is symmetric in characteristic zero** (LMFDB `av.isogeny`): over a field of
characteristic zero, if `A` is isogenous to `B`, then `B` is isogenous to `A`, through the
factorisation dual of an isogeny `A ⟶ B`. -/
lemma IsIsogenous.symm (h : IsIsogenous A B) : IsIsogenous B A :=
  h.elim fun _ hf ↦
    (hf.isIsogeny_factorisationDual <| Nat.cast_ne_zero.mpr hf.degree_pos.ne').isIsogenous

variable [CharZero K] in
lemma isIsogenous_comm : IsIsogenous A B ↔ IsIsogenous B A :=
  ⟨.symm, .symm⟩

variable (K) [CharZero K] in
/-- **Being isogenous is an equivalence relation in characteristic zero** (LMFDB `av.isogeny`):
over a field of characteristic zero, being isogenous is reflexive, symmetric and transitive. It
only depends on the isomorphism classes (`isIsogenous_congr`), so it is an equivalence relation on
the set of isomorphism classes. -/
lemma isIsogenous_equivalence : Equivalence fun A B : AbelianVariety K ↦ IsIsogenous A B :=
  ⟨IsIsogenous.refl, IsIsogenous.symm, IsIsogenous.trans⟩

variable (K) in
/-- The **isomorphism classes** of abelian varieties over `K` (LMFDB `av.isogeny_class`,
`g2c.isogeny_class`): the quotient of `AbelianVariety K` by the relation of being isomorphic. -/
abbrev IsomorphismClass : Type (u + 1) :=
  Quotient (isIsomorphicSetoid (AbelianVariety K))

variable (A) in
/-- The **isogeny class** of an abelian variety `A` over `K` (LMFDB `av.isogeny_class`,
`g2c.isogeny_class`): the set of isomorphism classes of abelian varieties over `K` isogenous to `A`,
that is with an isogeny between them (LMFDB `av.isogeny`), from `A` or to `A`. Over a field of
characteristic zero, the isogenies from `A` are enough (`mk_mem_isogenyClass_iff_isIsogenous`), and
two abelian varieties have the same isogeny class exactly when they are isogenous
(`isogenyClass_eq_iff`). -/
noncomputable def isogenyClass : Set (IsomorphismClass K) :=
  Quotient.mk _ '' {B | IsIsogenous A B ∨ IsIsogenous B A}

/-- **The class of `B` lies in the isogeny class of `A` exactly when there is an isogeny between
them** (LMFDB `av.isogeny_class`), from `A` to `B` or from `B` to `A`: being isogenous only depends
on isomorphism classes. -/
lemma mk_mem_isogenyClass_iff :
    (⟦B⟧ : IsomorphismClass K) ∈ A.isogenyClass ↔ IsIsogenous A B ∨ IsIsogenous B A :=
  ⟨fun ⟨_, h, hB⟩ ↦ h.imp (isIsogenous_congr (.refl A) (Quotient.exact hB).some).mp
    (isIsogenous_congr (Quotient.exact hB).some (.refl A)).mp, fun h ↦ ⟨B, h, rfl⟩⟩

variable [CharZero K] in
/-- **In characteristic zero, the class of `B` lies in the isogeny class of `A` exactly when `A` is
isogenous to `B`** (LMFDB `g2c.isogeny_class`): an isogeny `B ⟶ A` gives one `A ⟶ B`. -/
lemma mk_mem_isogenyClass_iff_isIsogenous :
    (⟦B⟧ : IsomorphismClass K) ∈ A.isogenyClass ↔ IsIsogenous A B :=
  mk_mem_isogenyClass_iff.trans <| or_iff_left_of_imp IsIsogenous.symm

variable (A) in
lemma mk_mem_isogenyClass_self : (⟦A⟧ : IsomorphismClass K) ∈ A.isogenyClass :=
  mk_mem_isogenyClass_iff.mpr <| .inl <| .refl A

lemma isogenyClass_congr (e : A ≅ B) : A.isogenyClass = B.isogenyClass :=
  Set.ext <| Quotient.ind fun C ↦ mk_mem_isogenyClass_iff.trans <|
    (or_congr (isIsogenous_congr e (.refl C)) (isIsogenous_congr (.refl C) e)).trans
      mk_mem_isogenyClass_iff.symm

variable [CharZero K] in
/-- **Two abelian varieties have the same isogeny class exactly when they are isogenous** (LMFDB
`g2c.isogeny_class`), over a field of characteristic zero. -/
lemma isogenyClass_eq_iff : A.isogenyClass = B.isogenyClass ↔ IsIsogenous A B := by
  refine ⟨fun h ↦ mk_mem_isogenyClass_iff_isIsogenous.mp (h ▸ mk_mem_isogenyClass_self B),
    fun h ↦ Set.ext <| Quotient.ind fun C ↦ ?_⟩
  rw [mk_mem_isogenyClass_iff_isIsogenous, mk_mem_isogenyClass_iff_isIsogenous]
  exact ⟨h.symm.trans, h.trans⟩

end TauCeti.AlgebraicGeometry.AbelianVariety
