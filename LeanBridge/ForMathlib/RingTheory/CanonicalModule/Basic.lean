import Mathlib.Algebra.Category.ModuleCat.Ext.Finite
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.RingTheory.FiniteLength
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.HopkinsLevitzki
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
import Mathlib.RingTheory.OrderOfVanishing.Basic
import Mathlib.RingTheory.Regular.Category
import TauCeti.Algebra.Homology.Ext.Basic
import TauCeti.RingTheory.Depth.Basic

/-!
# Canonical modules

A canonical module of a Cohen–Macaulay local ring `A` with residue field `k` is a finite maximal
Cohen–Macaulay `A`-module `C` of type one and of finite injective dimension (Bruns–Herzog,
Definition 3.3.1): `depth C = dim A`, the `A`-module `Ext^{depth C}(k, C)` is simple (it is killed
by the maximal ideal, so this says that it is a one-dimensional `k`-vector space: the type of `C`
is one), and `C` has a finite injective resolution. A canonical module of a Cohen–Macaulay ring `R`
is a finite `R`-module `C` whose localisation `C_𝔪` is a canonical module of `R_𝔪` at every maximal
ideal `𝔪` (Bruns–Herzog, Definition 3.3.16).

This file states both definitions and proves the homological lemmas behind their uniqueness and
existence in dimension one. For an element `x` of a ring `A` that kills an `A`-module `X` and is
regular on an `A`-module `C`, composing with the extension class of `0 → C → C → C/xC → 0` is a
bijection from `Hom(X, C/xC)` to `Ext¹(X, C)`, so that the type of a module of depth one is read on
the socle `Hom(k, C/xC)` of `C/xC`. Over a local ring, an `Ext` group into a module vanishes on
every module of finite length once it vanishes on the residue field. Over a one-dimensional
Noetherian local ring, an element that is not a zero divisor is regular on every canonical module,
and conversely a finite module of finite injective dimension with a regular element `x` in the
maximal ideal is a canonical module as soon as the socle of `C/xC` is simple. Being a canonical
module is invariant under isomorphism.

## Main definitions

* `IsLocalRing.IsCanonicalModule`: a canonical module of a local ring.
* `Module.IsCanonicalModule`: a canonical module of a ring.

## Main results

* `ModuleCat.bijective_postcomp_extClass`: for `x` killing `X` and regular on `C`, composing with
  the extension class of `0 → C → C → C/xC → 0` is a bijection `Hom(X, C/xC) ≅ Ext¹(X, C)`.
* `IsLocalRing.ext_eq_zero_of_isFiniteLength`: an `Ext` group into a module that vanishes on the
  residue field vanishes on every module of finite length.
* `IsLocalRing.IsCanonicalModule.isSMulRegular`: over a one-dimensional Noetherian local ring, a
  non-zero-divisor is regular on every canonical module.
* `IsLocalRing.isCanonicalModule_of_isSimpleModule`: over a one-dimensional local ring, a finite
  module `C` of finite injective dimension with a regular element `x` in the maximal ideal is a
  canonical module if the socle of `C/xC` is simple.
* `IsLocalRing.IsCanonicalModule.of_linearEquiv`: a module isomorphic to a canonical module is a
  canonical module.

## References

* W. Bruns and J. Herzog, *Cohen–Macaulay rings*, Cambridge Studies in Advanced Mathematics 39,
  revised edition, Cambridge University Press, 1998, Section 3.3.
-/

open CategoryTheory Abelian IsLocalRing Module Submodule TauCeti

open scoped nonZeroDivisors

universe u

variable {A : Type u} [CommRing A] {M C C' : Type u} [AddCommGroup M] [Module A M] [AddCommGroup C]
  [Module A C] [AddCommGroup C'] [Module A C'] {X Y Z : ModuleCat.{u} A} {x : A} {n : ℕ}

namespace IsLocalRing

variable (A C) in
/-- A **canonical module** of a Cohen–Macaulay local ring `A` with residue field `k` (Bruns–Herzog,
Definition 3.3.1): a finite `A`-module `C` that is maximal Cohen–Macaulay (`depth C = dim A`), of
type one (`Ext^{depth C}(k, C)` is a simple `A`-module, a one-dimensional `k`-vector space) and of
finite injective dimension. -/
structure IsCanonicalModule [IsLocalRing A] : Prop where
  finite : Module.Finite A C
  depth_eq : (depth (ModuleCat.of A C) : WithBot ℕ∞) = ringKrullDim A
  isSimpleModule_ext : IsSimpleModule A
    (Ext (ModuleCat.of A (A ⧸ maximalIdeal A)) (ModuleCat.of A C) (depth (ModuleCat.of A C)).toNat)
  injectiveDimension_lt_top : injectiveDimension (ModuleCat.of A C) < ⊤

end IsLocalRing

namespace Module

variable (A C) in
/-- A **canonical module** of a Cohen–Macaulay ring `A` (LMFDB `ag.cohen_macaulay_type`;
Bruns–Herzog, Definition 3.3.16): a finite `A`-module `C` whose localisation `C_𝔪` is a canonical
module of the local ring `A_𝔪` at every maximal ideal `𝔪` of `A`. -/
structure IsCanonicalModule : Prop where
  finite : Module.Finite A C
  isCanonicalModule_localizedModule (𝔪 : Ideal A) [𝔪.IsMaximal] :
    IsLocalRing.IsCanonicalModule (Localization.AtPrime 𝔪) (LocalizedModule 𝔪.primeCompl C)

end Module

namespace ModuleCat

lemma smul_ext_eq_zero (hx : x ∈ Module.annihilator A X) (e : Ext X Y n) : x • e = 0 := by
  have h : x • 𝟙 X = 0 := by
    ext v
    exact Module.mem_annihilator.mp hx v
  rw [← Ext.mk₀_id_comp e, ← Ext.smul_comp, ← Ext.mk₀_smul, h, Ext.mk₀_zero, Ext.zero_comp]

lemma hom_eq_zero_of_isSMulRegular (hreg : IsSMulRegular Z x) (hx : x ∈ Module.annihilator A X)
    (f : X ⟶ Z) : f = 0 :=
  hom_ext <| (hreg.linearMap_subsingleton_of_mem_annihilator hx).elim _ _

/-- **The type of a module is read on the socle of a quotient by a regular element.** If `x` kills
`X` and is regular on `C`, composing with the extension class of `0 → C → C → C/xC → 0` is a
bijection from `Hom(X, C/xC) = Ext⁰(X, C/xC)` to `Ext¹(X, C)`. -/
lemma bijective_postcomp_extClass (hreg : IsSMulRegular Z x) (hx : x ∈ Module.annihilator A X) :
    Function.Bijective (hreg.smulShortComplex_shortExact.extClass.postcomp X (zero_add 1)) := by
  refine ⟨(injective_iff_map_eq_zero _).mpr fun e he ↦ ?_, fun y ↦ ?_⟩
  · rcases Ext.covariant_sequence_exact₃ X hreg.smulShortComplex_shortExact e (zero_add 1) he with
      ⟨e₂, rfl⟩
    rw [← Ext.mk₀_addEquiv₀_apply e₂, hom_eq_zero_of_isSMulRegular hreg hx (Ext.addEquiv₀ e₂),
      Ext.mk₀_zero, Ext.zero_comp]
  · exact Ext.covariant_sequence_exact₁ X hreg.smulShortComplex_shortExact y
      ((Ext.smul_eq_comp_mk₀ y x).symm.trans (smul_ext_eq_zero hx y)) (zero_add 1)

lemma isSimpleModule_ext_one_iff (hreg : IsSMulRegular Z x) (hx : x ∈ Module.annihilator A X) :
    IsSimpleModule A (Ext X Z 1) ↔ IsSimpleModule A (Ext X (of A (QuotSMulTop x Z)) 0) :=
  (LinearEquiv.ofBijective (hreg.smulShortComplex_shortExact.extClass.postcompOfLinear A X
    (zero_add 1)) (bijective_postcomp_extClass hreg hx)).isSimpleModule_iff.symm

lemma mk₀_smulShortComplex_f_comp (e : Ext Z Y n) :
    (Ext.mk₀ (Z.smulShortComplex x).f).comp e (zero_add n) = x • e :=
  (congrArg (Ext.comp · e (zero_add n)) (Ext.mk₀_smul x (𝟙 Z))).trans
    ((Ext.smul_comp _ e (zero_add n) x).trans (congrArg (x • ·) (Ext.mk₀_id_comp e)))

end ModuleCat

lemma ext_quotSMulTop_eq_zero (hx : x ∈ A⁰)
    (e : Ext (ModuleCat.of A (QuotSMulTop x A)) Y (n + 2)) : e = 0 := by
  rcases Ext.contravariant_sequence_exact₃ (Flat.isSMulRegular_of_nonZeroDivisors hx :
    IsSMulRegular (ModuleCat.of A A) x).smulShortComplex_shortExact Y e
    (Ext.eq_zero_of_projective (P := ModuleCat.of A A) _) (n₀ := n + 1) (by omega) with ⟨e₁, rfl⟩
  rw [Ext.eq_zero_of_projective (P := ModuleCat.of A A) e₁, Ext.comp_zero]

variable [IsNoetherianRing A] [Module.Finite A M] in
lemma isFiniteLength_of_mem_annihilator [Ring.KrullDimLE 1 A] (hx : x ∈ A⁰)
    (hxM : x ∈ Module.annihilator A M) : IsFiniteLength A M := by
  have : IsArtinianRing (A ⧸ Ideal.span {x}) := isArtinian_of_tower A
    (isFiniteLength_iff_isNoetherian_isArtinian.mp (isFiniteLength_quotient_span_singleton A hx)).2
  have hM : IsTorsionBySet A M (Ideal.span {x}) :=
    (isTorsionBySet_span_singleton_iff x).mpr fun _ ↦ Module.mem_annihilator.mp hxM _
  let : Module (A ⧸ Ideal.span {x}) M := hM.module
  have : IsScalarTower A (A ⧸ Ideal.span {x}) M := hM.isScalarTower
  have : Module.Finite (A ⧸ Ideal.span {x}) M := .of_restrictScalars_finite A (A ⧸ Ideal.span {x}) M
  have : IsArtinian A M := isArtinian_of_surjective_algebraMap (mkQ_surjective (Ideal.span {x}))
  exact isFiniteLength_iff_isNoetherian_isArtinian.mpr ⟨inferInstance, this⟩

variable [IsNoetherianRing A] [Module.Finite A M] in
lemma isFiniteLength_quotSMulTop (hA : ringKrullDim A = 1) (hx : x ∈ A⁰) :
    IsFiniteLength A (QuotSMulTop x M) :=
  have : Ring.KrullDimLE 1 A := Ring.krullDimLE_iff.mpr hA.le
  isFiniteLength_of_mem_annihilator hx (QuotSMulTop.mem_annihilator M x)

namespace IsLocalRing

variable [IsLocalRing A] in
lemma exists_injective_of_isArtinian [IsArtinian A M] [Nontrivial M] :
    ∃ f : A ⧸ maximalIdeal A →ₗ[A] M, Function.Injective f := by
  rcases (eq_bot_or_exists_atom_le (⊤ : Submodule A M)).resolve_left top_ne_bot with ⟨S, hS, -⟩
  have : IsSimpleModule A S := isSimpleModule_iff_isAtom.mpr hS
  rcases S.ne_bot_iff.mp hS.1 with ⟨m, hmS, hm⟩
  have hker : LinearMap.ker (LinearMap.toSpanSingleton A M m) = maximalIdeal A := by
    rw [← eq_maximalIdeal (IsSimpleModule.ker_toSpanSingleton_isMaximal A
      (by simpa using hm : (⟨m, hmS⟩ : S) ≠ 0))]
    ext a
    simp
  exact ⟨(maximalIdeal A).liftQ _ hker.ge,
    LinearMap.ker_eq_bot.mp (ker_liftQ_eq_bot _ _ _ hker.le)⟩

variable [IsLocalRing A] in
/-- **`Ext` vanishing on modules of finite length.** Over a local ring, if `Extⁿ(k, Y) = 0` for the
residue field `k`, then `Extⁿ(M, Y) = 0` for every module `M` of finite length. -/
lemma ext_eq_zero_of_isFiniteLength
    (h : ∀ e : Ext (ModuleCat.of A (A ⧸ maximalIdeal A)) Y n, e = 0) (hM : IsFiniteLength A M)
    (e : Ext (ModuleCat.of A M) Y n) : e = 0 := by
  induction hM with
  | of_subsingleton =>
    exact (subsingleton_ext_of_isZero_left (ModuleCat.isZero_of_subsingleton _) Y n).elim e 0
  | @of_simple_quotient M _ _ N _ _ ih =>
    rcases Ext.contravariant_sequence_exact₂ (ModuleCat.shortComplex_shortExact
      (ModuleCat.shortComplexOfCompEqZero N.subtype N.mkQ
        (LinearMap.exact_subtype_mkQ N).linearMap_comp_eq_zero)
      (LinearMap.exact_subtype_mkQ N) N.injective_subtype N.mkQ_surjective) Y e (ih _) with
      ⟨e₃, rfl⟩
    rcases isSimpleModule_iff_quot_maximal.mp ‹IsSimpleModule A (M ⧸ N)› with ⟨I, hI, ⟨φ⟩⟩
    rcases eq_maximalIdeal hI with rfl
    rw [ext_eq_zero_of_iso φ.toModuleIso h e₃, Ext.comp_zero]

variable [IsLocalRing A] in
lemma IsCanonicalModule.depth_eq_one (hA : ringKrullDim A = 1) (hC : IsCanonicalModule A C) :
    depth (ModuleCat.of A C) = 1 := by
  exact_mod_cast hC.depth_eq.trans hA

variable [IsLocalRing A] in
lemma IsCanonicalModule.isSimpleModule_ext_one (hA : ringKrullDim A = 1)
    (hC : IsCanonicalModule A C) :
    IsSimpleModule A (Ext (ModuleCat.of A (A ⧸ maximalIdeal A)) (ModuleCat.of A C) 1) := by
  rw [← ENat.toNat_one, ← hC.depth_eq_one hA]
  exact hC.isSimpleModule_ext

variable [IsLocalRing A] [IsNoetherianRing A] in
/-- **A non-zero-divisor is regular on a canonical module** of a one-dimensional Noetherian local
ring: otherwise it kills a nonzero cyclic submodule, which has finite length and so contains a copy
of the residue field, and the canonical module would have depth zero. -/
lemma IsCanonicalModule.isSMulRegular (hA : ringKrullDim A = 1) (hx : x ∈ A⁰)
    (hC : IsCanonicalModule A C) : IsSMulRegular C x := by
  have : Ring.KrullDimLE 1 A := Ring.krullDimLE_iff.mpr hA.le
  refine isSMulRegular_iff_right_eq_zero_of_smul.mpr fun c hc ↦ ?_
  by_contra hc0
  have : Nontrivial (A ∙ c) :=
    nontrivial_of_ne ⟨c, mem_span_singleton_self c⟩ 0 (by simpa using hc0)
  have : IsArtinian A (A ∙ c) := (isFiniteLength_iff_isNoetherian_isArtinian.mp
    (isFiniteLength_of_mem_annihilator hx ((mem_annihilator_span_singleton c x).mpr hc))).2
  rcases exists_injective_of_isArtinian (A := A) (M := A ∙ c) with ⟨f, hf⟩
  have hf0 : (A ∙ c).subtype ∘ₗ f ≠ 0 := fun h ↦ one_ne_zero (hf (Subtype.ext
    ((LinearMap.congr_fun h 1).trans (by simp))))
  have h0 : depth (ModuleCat.of A C) = 0 :=
    depth_eq_zero_iff_nontrivial_linearMap.mpr (nontrivial_of_ne _ 0 hf0)
  exact one_ne_zero ((hC.depth_eq_one hA).symm.trans h0)

variable [IsLocalRing A] in
lemma isSimpleModule_ext_one_iff_linearMap (hxm : x ∈ maximalIdeal A) (hreg : IsSMulRegular C x) :
    IsSimpleModule A (Ext (ModuleCat.of A (A ⧸ maximalIdeal A)) (ModuleCat.of A C) 1) ↔
      IsSimpleModule A ((A ⧸ maximalIdeal A) →ₗ[A] QuotSMulTop x C) := by
  rw [ModuleCat.isSimpleModule_ext_one_iff hreg (by rwa [Ideal.annihilator_quotient])]
  exact (Ext.linearEquiv₀.trans ModuleCat.homLinearEquiv).isSimpleModule_iff

variable [IsLocalRing A] in
/-- **A criterion for canonical modules in dimension one.** Over a one-dimensional local ring with
residue field `k`, a finite module `C` of finite injective dimension with a regular element `x` in
the maximal ideal is a canonical module as soon as the socle `Hom(k, C/xC)` of `C/xC` is a simple
module: then `C/xC` has depth zero, so `C` has depth one, and `Ext¹(k, C)` is that socle. -/
lemma isCanonicalModule_of_isSimpleModule (hA : ringKrullDim A = 1) [Module.Finite A C]
    (hxm : x ∈ maximalIdeal A) (hreg : IsSMulRegular C x)
    (hs : IsSimpleModule A ((A ⧸ maximalIdeal A) →ₗ[A] QuotSMulTop x C))
    (hC : injectiveDimension (ModuleCat.of A C) < ⊤) : IsCanonicalModule A C := by
  have h1 : depth (ModuleCat.of A C) = 1 := by
    rw [← depth_quotSMulTop_succ_eq_depth hreg hxm,
      depth_eq_zero_iff_nontrivial_linearMap.mpr (IsSimpleModule.nontrivial A _), zero_add]
  refine ⟨‹_›, ?_, ?_, hC⟩
  · rw [h1, hA]
    rfl
  · rw [h1, ENat.toNat_one]
    exact (isSimpleModule_ext_one_iff_linearMap hxm hreg).mpr hs

variable [IsLocalRing A] in
/-- **Being a canonical module is invariant under isomorphism.** -/
lemma IsCanonicalModule.of_linearEquiv (e : C ≃ₗ[A] C') (hC : IsCanonicalModule A C) :
    IsCanonicalModule A C' := by
  have : Module.Finite A C := hC.finite
  have hd : depth (ModuleCat.of A C) = depth (ModuleCat.of A C') := depth_eq_of_linearEquiv e
  refine ⟨.equiv e, hd ▸ hC.depth_eq, ?_, ?_⟩
  · rw [← hd]
    exact hC.isSimpleModule_ext.congr ((linearExtFunctorObj A (ModuleCat.of A (A ⧸ maximalIdeal A))
      _).mapIso e.toModuleIso).toLinearEquiv.symm
  · exact (injectiveDimension_eq_of_iso e.toModuleIso).symm.trans_lt hC.injectiveDimension_lt_top

end IsLocalRing
