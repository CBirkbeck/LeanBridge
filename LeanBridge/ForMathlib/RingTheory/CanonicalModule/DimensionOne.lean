import LeanBridge.ForMathlib.RingTheory.CanonicalModule.Basic

/-!
# Uniqueness of canonical modules in dimension one

Let `A` be a one-dimensional Noetherian local ring with residue field `k` and `x` a non-zero-divisor
in its maximal ideal, so that `A` is Cohen–Macaulay and `A/xA` is Artinian. Any two canonical
modules `C` and `C'` of `A` are isomorphic (Bruns–Herzog, Theorem 3.3.4 (b), in dimension one). The
proof follows Bruns–Herzog:

1. `x` is regular on `C`, and `C/xC` has finite length;
2. `Extʲ(L, C) = 0` for `j ≥ 2` and every module `L` of finite length: as `C` has finite injective
   dimension, this vanishing holds for large `j` on `k`, and it descends to `j = 2` along
   `0 → k → A/xA → Q → 0`, since `A/xA` has projective dimension one;
3. hence a map from a submodule of a module `L` of finite length killed by `x` to `C/xC` extends to
   `L`, by the bijection `Hom(L, C/xC) ≅ Ext¹(L, C)`; the socle of `C/xC` is `Hom(k, C/xC)`, a copy
   of `Ext¹(k, C) ≅ k`, so `C/xC` embeds into `C'/xC'` and back, and the two are isomorphic;
4. `Ext¹(C, C') = 0` by Nakayama's lemma, since multiplication by `x` on it is onto, its cokernel
   lying in `Ext²(C/xC, C') = 0`; so the isomorphism `C/xC ≅ C'/xC'` lifts to a map `C → C'`,
   which is onto by Nakayama's lemma and one-to-one as `x` is regular on `C'`.

## Main results

* `IsLocalRing.IsCanonicalModule.nonempty_linearEquiv`: two canonical modules of a one-dimensional
  Cohen–Macaulay local ring are isomorphic.

## References

* W. Bruns and J. Herzog, *Cohen–Macaulay rings*, Cambridge Studies in Advanced Mathematics 39,
  revised edition, Cambridge University Press, 1998, Theorem 3.3.4.
-/

open CategoryTheory Abelian IsLocalRing Module Submodule TauCeti

open scoped nonZeroDivisors Pointwise

universe u

namespace IsLocalRing

variable {A : Type u} [CommRing A] [IsLocalRing A] [IsNoetherianRing A] {x : A} {C C' M N : Type u}
  [AddCommGroup C] [Module A C] [AddCommGroup C'] [Module A C'] [AddCommGroup M] [Module A M]
  [AddCommGroup N] [Module A N]

lemma IsCanonicalModule.ext_residueField_eq_zero (hA : ringKrullDim A = 1)
    (hxm : x ∈ maximalIdeal A) (hx : x ∈ A⁰) (hC : IsCanonicalModule A C) (j : ℕ)
    (e : Ext (ModuleCat.of A (A ⧸ maximalIdeal A)) (ModuleCat.of A C) (j + 2)) : e = 0 := by
  rcases (injectiveDimension_ne_top_iff _).mp hC.injectiveDimension_lt_top.ne with ⟨n, hn⟩
  have hQ : IsFiniteLength A (QuotSMulTop x A) := isFiniteLength_quotSMulTop hA hx
  have : IsArtinian A (QuotSMulTop x A) := (isFiniteLength_iff_isNoetherian_isArtinian.mp hQ).2
  have : Nontrivial (QuotSMulTop x A) := Quotient.nontrivial_iff.mpr fun h ↦ by
    rcases (mem_smul_pointwise_iff_exists (1 : A) x (⊤ : Submodule A A)).mp (h.symm ▸ mem_top) with
      ⟨a, -, ha⟩
    exact notMem_maximalIdeal.mpr (IsUnit.of_mul_eq_one a ha) hxm
  rcases exists_injective_of_isArtinian (A := A) (M := QuotSMulTop x A) with ⟨ι, hι⟩
  have hS : (ModuleCat.shortComplexOfCompEqZero ι (LinearMap.range ι).mkQ
      (LinearMap.exact_map_mkQ_range ι).linearMap_comp_eq_zero).ShortExact :=
    ModuleCat.shortComplex_shortExact _ (LinearMap.exact_map_mkQ_range ι) hι
      (LinearMap.range ι).mkQ_surjective
  have key : ∀ d i, n ≤ i + d →
      ∀ e : Ext (ModuleCat.of A (A ⧸ maximalIdeal A)) (ModuleCat.of A C) (i + 2), e = 0 := by
    intro d
    induction d with
    | zero => exact fun i hi e ↦ e.eq_zero_of_hasInjectiveDimensionLT (n + 1) (by omega)
    | succ d ih =>
      intro i hi e
      rcases Ext.contravariant_sequence_exact₁ hS _ e (n₁ := i + 1 + 2) (by omega)
        (ext_eq_zero_of_isFiniteLength (ih (i + 1) (by omega))
          (hQ.of_surjective (LinearMap.range ι).mkQ_surjective) _) with ⟨e₂, rfl⟩
      rw [ext_quotSMulTop_eq_zero hx e₂, Ext.comp_zero]
  exact key n j (by omega) e

lemma IsCanonicalModule.isSimpleModule_linearMap (hA : ringKrullDim A = 1)
    (hxm : x ∈ maximalIdeal A) (hx : x ∈ A⁰) (hC : IsCanonicalModule A C) :
    IsSimpleModule A ((A ⧸ maximalIdeal A) →ₗ[A] QuotSMulTop x C) :=
  (isSimpleModule_ext_one_iff_linearMap hxm (hC.isSMulRegular hA hx)).mp
    (hC.isSimpleModule_ext_one hA)

lemma IsCanonicalModule.exists_comp_eq (hA : ringKrullDim A = 1) (hxm : x ∈ maximalIdeal A)
    (hx : x ∈ A⁰) (hC : IsCanonicalModule A C) {f : M →ₗ[A] N} (hf : Function.Injective f)
    (hN : x ∈ Module.annihilator A N) (hQ : IsFiniteLength A (N ⧸ LinearMap.range f))
    (φ : M →ₗ[A] QuotSMulTop x C) : ∃ ψ : N →ₗ[A] QuotSMulTop x C, ψ ∘ₗ f = φ := by
  have hreg : IsSMulRegular (ModuleCat.of A C) x := hC.isSMulRegular hA hx
  have hM : x ∈ Module.annihilator A M := Module.mem_annihilator.mpr fun v ↦
    hf (by rw [map_smul, Module.mem_annihilator.mp hN, map_zero])
  rcases Ext.contravariant_sequence_exact₁ (ModuleCat.shortComplex_shortExact
    (ModuleCat.shortComplexOfCompEqZero f (LinearMap.range f).mkQ
      (LinearMap.exact_map_mkQ_range f).linearMap_comp_eq_zero) (LinearMap.exact_map_mkQ_range f)
    hf (LinearMap.range f).mkQ_surjective) _
    ((Ext.mk₀ (ModuleCat.ofHom φ)).comp hreg.smulShortComplex_shortExact.extClass (zero_add 1))
    rfl (ext_eq_zero_of_isFiniteLength (hC.ext_residueField_eq_zero hA hxm hx 0) hQ _)
    with ⟨e₂, he₂⟩
  rcases (ModuleCat.bijective_postcomp_extClass hreg hN).2 e₂ with ⟨ψ, rfl⟩
  have h : Ext.mk₀ (ModuleCat.ofHom f ≫ Ext.addEquiv₀ ψ) = Ext.mk₀ (ModuleCat.ofHom φ) :=
    (ModuleCat.bijective_postcomp_extClass hreg hM).1 (by
      rw [← Ext.mk₀_comp_mk₀, Ext.mk₀_addEquiv₀_apply]
      simpa using he₂)
  exact ⟨(Ext.addEquiv₀ ψ).hom, congrArg (·.hom) ((Ext.mk₀_bijective _ _).1 h)⟩

lemma IsCanonicalModule.exists_injective (hA : ringKrullDim A = 1) (hxm : x ∈ maximalIdeal A)
    (hx : x ∈ A⁰) (hC : IsCanonicalModule A C) (hC' : IsCanonicalModule A C') :
    ∃ f : QuotSMulTop x C →ₗ[A] QuotSMulTop x C', Function.Injective f := by
  have : Module.Finite A C := hC.finite
  have : IsSimpleModule A (A ⧸ maximalIdeal A) :=
    isSimpleModule_iff_quot_maximal.mpr ⟨_, inferInstance, ⟨LinearEquiv.refl _ _⟩⟩
  have hN : IsFiniteLength A (QuotSMulTop x C) := isFiniteLength_quotSMulTop hA hx
  have : IsArtinian A (QuotSMulTop x C) := (isFiniteLength_iff_isNoetherian_isArtinian.mp hN).2
  have : IsSimpleModule A ((A ⧸ maximalIdeal A) →ₗ[A] QuotSMulTop x C) :=
    hC.isSimpleModule_linearMap hA hxm hx
  have : IsSimpleModule A ((A ⧸ maximalIdeal A) →ₗ[A] QuotSMulTop x C') :=
    hC'.isSimpleModule_linearMap hA hxm hx
  have : Nontrivial ((A ⧸ maximalIdeal A) →ₗ[A] QuotSMulTop x C) := IsSimpleModule.nontrivial A _
  have : Nontrivial ((A ⧸ maximalIdeal A) →ₗ[A] QuotSMulTop x C') := IsSimpleModule.nontrivial A _
  rcases exists_ne (0 : (A ⧸ maximalIdeal A) →ₗ[A] QuotSMulTop x C) with ⟨s, hs⟩
  rcases exists_ne (0 : (A ⧸ maximalIdeal A) →ₗ[A] QuotSMulTop x C') with ⟨t, ht⟩
  rcases hC'.exists_comp_eq hA hxm hx (LinearMap.injective_of_ne_zero hs)
    (QuotSMulTop.mem_annihilator C x) (hN.of_surjective (mkQ_surjective _)) t with ⟨ψ, hψ⟩
  refine ⟨ψ, LinearMap.ker_eq_bot.mp (not_ne_iff.mp fun hker ↦ ?_)⟩
  have : Nontrivial (LinearMap.ker ψ) := nontrivial_iff_ne_bot.mpr hker
  rcases exists_injective_of_isArtinian (A := A) (M := LinearMap.ker ψ) with ⟨u, hu⟩
  rcases IsSimpleModule.toSpanSingleton_surjective A hs ((LinearMap.ker ψ).subtype ∘ₗ u) with
    ⟨a, ha⟩
  rw [LinearMap.toSpanSingleton_apply] at ha
  by_cases ham : a ∈ maximalIdeal A
  · have hak : a ∈ Module.annihilator A (A ⧸ maximalIdeal A) := by
      rwa [Ideal.annihilator_quotient]
    have h0 : (LinearMap.ker ψ).subtype ∘ₗ u = 0 := by
      rw [← ha]
      exact LinearMap.ext fun v ↦ by
        rw [LinearMap.smul_apply, ← map_smul, Module.mem_annihilator.mp hak v, map_zero,
          LinearMap.zero_apply]
    exact one_ne_zero (hu (Subtype.ext ((LinearMap.congr_fun h0 1).trans (by simp))))
  · refine ht ((notMem_maximalIdeal.mp ham).smul_eq_zero.mp ?_)
    rw [← hψ, ← LinearMap.comp_smul, ha]
    exact LinearMap.ext fun v ↦ LinearMap.mem_ker.mp (u v).2

lemma IsCanonicalModule.nonempty_linearEquiv_quotSMulTop (hA : ringKrullDim A = 1)
    (hxm : x ∈ maximalIdeal A) (hx : x ∈ A⁰) (hC : IsCanonicalModule A C)
    (hC' : IsCanonicalModule A C') : Nonempty (QuotSMulTop x C ≃ₗ[A] QuotSMulTop x C') := by
  have : Module.Finite A C := hC.finite
  have : IsArtinian A (QuotSMulTop x C) :=
    (isFiniteLength_iff_isNoetherian_isArtinian.mp (isFiniteLength_quotSMulTop hA hx)).2
  rcases hC.exists_injective hA hxm hx hC' with ⟨f, hf⟩
  rcases hC'.exists_injective hA hxm hx hC with ⟨g, hg⟩
  exact ⟨(LinearEquiv.ofBijective g ⟨hg, fun y ↦
    (IsArtinian.surjective_of_injective_endomorphism (g ∘ₗ f) (hg.comp hf) y).elim
      fun z hz ↦ ⟨f z, hz⟩⟩).symm⟩

lemma IsCanonicalModule.ext_one_eq_zero (hA : ringKrullDim A = 1) (hxm : x ∈ maximalIdeal A)
    (hx : x ∈ A⁰) (hC : IsCanonicalModule A C) (hC' : IsCanonicalModule A C')
    (e : Ext (ModuleCat.of A C) (ModuleCat.of A C') 1) : e = 0 := by
  have : Module.Finite A C := hC.finite
  have : Module.Finite A C' := hC'.finite
  have hreg : IsSMulRegular (ModuleCat.of A C) x := hC.isSMulRegular hA hx
  have hle :
      (⊤ : Submodule A (Ext (ModuleCat.of A C) (ModuleCat.of A C') 1)) ≤ Ideal.span {x} • ⊤ := by
    intro e _
    rcases Ext.contravariant_sequence_exact₁ hreg.smulShortComplex_shortExact _ e rfl
      (ext_eq_zero_of_isFiniteLength (hC'.ext_residueField_eq_zero hA hxm hx 0)
        (isFiniteLength_quotSMulTop hA hx) _) with ⟨e₂, rfl⟩
    rw [ModuleCat.mk₀_smulShortComplex_f_comp]
    exact smul_mem_smul (Ideal.mem_span_singleton_self x) mem_top
  have h : (⊤ : Submodule A (Ext (ModuleCat.of A C) (ModuleCat.of A C') 1)) = ⊥ :=
    eq_bot_of_le_smul_of_le_jacobson _ _ Finite.fg_top hle (by
      rwa [ringJacobson_eq_maximalIdeal, Ideal.span_singleton_le_iff_mem])
  exact (mem_bot A).mp (h ▸ mem_top)

/-- **Canonical modules are unique in dimension one** (Bruns–Herzog, Theorem 3.3.4 (b)): two
canonical modules of a one-dimensional Noetherian local ring with a non-zero-divisor in its maximal
ideal are isomorphic. -/
lemma IsCanonicalModule.nonempty_linearEquiv (hA : ringKrullDim A = 1) (hxm : x ∈ maximalIdeal A)
    (hx : x ∈ A⁰) (hC : IsCanonicalModule A C) (hC' : IsCanonicalModule A C') :
    Nonempty (C ≃ₗ[A] C') := by
  have : Module.Finite A C := hC.finite
  have : Module.Finite A C' := hC'.finite
  rcases hC.nonempty_linearEquiv_quotSMulTop hA hxm hx hC' with ⟨σ⟩
  have hreg' : IsSMulRegular (ModuleCat.of A C') x := hC'.isSMulRegular hA hx
  rcases Ext.covariant_sequence_exact₃ (ModuleCat.of A C) hreg'.smulShortComplex_shortExact
    (Ext.mk₀ (ModuleCat.ofHom (σ.toLinearMap ∘ₗ (x • ⊤ : Submodule A C).mkQ))) (zero_add 1)
    (hC.ext_one_eq_zero hA hxm hx hC' _) with ⟨φ₀, hφ₀⟩
  have hφ : Ext.addEquiv₀ φ₀ ≫ ((ModuleCat.of A C').smulShortComplex x).g =
      ModuleCat.ofHom (σ.toLinearMap ∘ₗ (x • ⊤ : Submodule A C).mkQ) :=
    Ext.homEquiv₀.symm.injective (by
      rw [Ext.homEquiv₀_symm_apply, Ext.homEquiv₀_symm_apply, ← Ext.mk₀_comp_mk₀,
        Ext.mk₀_addEquiv₀_apply, hφ₀])
  have hmk (c : C) : (x • ⊤ : Submodule A C').mkQ ((Ext.addEquiv₀ φ₀).hom c) =
      σ ((x • ⊤ : Submodule A C).mkQ c) := by
    simpa [ModuleCat.smulShortComplex] using LinearMap.congr_fun (congrArg (·.hom) hφ) c
  have hjac : Ideal.span {x} ≤ Ring.jacobson A := by
    rwa [ringJacobson_eq_maximalIdeal, Ideal.span_singleton_le_iff_mem]
  have hsurj : Function.Surjective (Ext.addEquiv₀ φ₀).hom := by
    refine LinearMap.range_eq_top.mp (top_le_iff.mp
      (le_of_le_smul_of_le_jacobson (Finite.fg_top : (⊤ : Submodule A C').FG) hjac
        fun c' _ ↦ ?_))
    rcases mkQ_surjective _ (σ.symm ((x • ⊤ : Submodule A C').mkQ c')) with ⟨c, hc⟩
    have h : c' - (Ext.addEquiv₀ φ₀).hom c ∈ x • (⊤ : Submodule A C') := by
      rw [← ker_mkQ (x • ⊤ : Submodule A C'), LinearMap.mem_ker, map_sub, sub_eq_zero, hmk, hc,
        LinearEquiv.apply_symm_apply]
    rw [ideal_span_singleton_smul]
    exact mem_sup.mpr ⟨_, LinearMap.mem_range_self _ c, _, h, add_sub_cancel _ _⟩
  have hinj : Function.Injective (Ext.addEquiv₀ φ₀).hom := by
    refine LinearMap.ker_eq_bot.mp (eq_bot_of_le_smul_of_le_jacobson _ _ (IsNoetherian.noetherian _)
      (fun c hc ↦ ?_) hjac)
    have h : (x • ⊤ : Submodule A C).mkQ c = 0 := σ.injective (by
      rw [← hmk, LinearMap.mem_ker.mp hc, map_zero, map_zero])
    rcases (mem_smul_pointwise_iff_exists c x ⊤).mp ((Quotient.mk_eq_zero _).mp h) with ⟨c₁, -, rfl⟩
    rw [ideal_span_singleton_smul]
    exact smul_mem_pointwise_smul c₁ x _ (LinearMap.mem_ker.mpr (hreg'
      ((map_smul (Ext.addEquiv₀ φ₀).hom x c₁).symm.trans ((LinearMap.mem_ker.mp hc).trans
        (smul_zero x).symm))))
  exact ⟨.ofBijective _ ⟨hinj, hsurj⟩⟩

end IsLocalRing
