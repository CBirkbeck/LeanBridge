import Mathlib.Algebra.Category.Grp.Injective
import Mathlib.RingTheory.LocalProperties.InjectiveDimension
import Mathlib.Topology.Instances.AddCircle.Defs
import TauCeti.Algebra.Module.Injective.Dual
import LeanBridge.ForMathlib.NumberTheory.NumberField.WeilPolynomial.TracePairing
import LeanBridge.ForMathlib.RingTheory.CanonicalModule.DimensionOne
import LeanBridge.ForMathlib.RingTheory.CanonicalModule.Localization

/-!
# The trace dual of an order is a canonical module

Let `R` be an order in an étale `ℚ`-algebra `K`, a finite product of number fields, and
`Rᵗ = {a ∈ K | Tr(aR) ⊆ ℤ}` its trace dual. This file proves that `Rᵗ` is a canonical module of `R`
in the sense of Bruns–Herzog (`Module.IsCanonicalModule`). As canonical modules of the
one-dimensional local rings `R_𝔩` are unique up to isomorphism, the Cohen–Macaulay type of `R`
(`Subalgebra.cohenMacaulayType`, LMFDB `ag.cohen_macaulay_type`), defined as the largest dimension
of `Rᵗ / 𝔩Rᵗ` over `R / 𝔩`, is the largest minimal number of generators of the localisations `C_𝔩`
of any canonical module `C` of `R`, at the maximal ideals `𝔩`.

That `Rᵗ_𝔩` is a canonical module of `A = R_𝔩` is checked on the criterion
`IsLocalRing.isCanonicalModule_of_isSimpleModule`, with a nonzero natural number `n ∈ 𝔩` as regular
element.
* `A` has dimension one (`Subalgebra.ringKrullDim_localization_eq_one`).
* `Rᵗ` has finite injective dimension over `R`, hence over `A`: the trace pairing identifies `K`
  with `Hom_ℤ(R, ℚ)` and `K / Rᵗ` with `Hom_ℤ(R, ℚ/ℤ)`, which are injective `R`-modules as `ℚ` and
  `ℚ/ℤ` are divisible groups.
* The socle of `Rᵗ/nRᵗ` is a line over `R/𝔩`: an element `t ∈ Rᵗ` with `𝔩t ⊆ nRᵗ` is `n` times an
  element of the trace dual `𝔩ᵗ = (Rᵗ : 𝔩)` of `𝔩`, and `𝔩ᵗ` is spanned over `Rᵗ` by any of its
  elements outside `Rᵗ`, by duality from the maximality of `𝔩`.

## Main results

* `Subalgebra.bijective_tracePairing`: the trace pairing of an order in an étale `ℚ`-algebra is
  bijective.
* `Subalgebra.isCanonicalModule_traceDual` (LMFDB `ag.cohen_macaulay_type`): the trace dual of an
  order in an étale `ℚ`-algebra is a canonical module.
* `Subalgebra.spanFinrank_localizedModule_of_isCanonicalModule`: the localisation at a maximal
  ideal `𝔩` of a canonical module of an order needs `Subalgebra.cohenMacaulayTypeAt` generators.
* `Subalgebra.cohenMacaulayType_eq_iSup_spanFinrank` (LMFDB `ag.cohen_macaulay_type`): the
  Cohen–Macaulay type of an order is the largest minimal number of generators of the localisations
  of any of its canonical modules.

## References

* W. Bruns and J. Herzog, *Cohen–Macaulay rings*, Cambridge Studies in Advanced Mathematics 39,
  revised edition, Cambridge University Press, 1998, Section 3.3.
-/

open CategoryTheory IsLocalRing IsLocalization Module Submodule

open Algebra (FormallyUnramified traceForm)

open scoped Pointwise

universe u

namespace Subalgebra

variable {K : Type u} [CommRing K] [Algebra ℚ K] [Algebra.Etale ℚ K] (R : Subalgebra ℤ K)
  [(toSubmodule R).IsFullLattice ℚ] (𝔪 : Ideal R) [𝔪.IsMaximal] {C : Type u} [AddCommGroup C]
  [Module R C]

/-- **The trace pairing of an order in an étale `ℚ`-algebra is bijective**: for an order `R` in an
étale `ℚ`-algebra `K`, every `ℤ`-linear map `R → ℚ` is `x ↦ Tr(ax)` for a unique `a ∈ K`, as a
`ℤ`-basis of `R` is a `ℚ`-basis of `K` and the trace form of `K` is nondegenerate. -/
lemma bijective_tracePairing : Function.Bijective R.tracePairing := by
  have : Free ℤ (toSubmodule R) := IsLattice.free ℚ _
  have : Module.Finite ℤ (toSubmodule R) := IsLattice.finite ℚ _
  have : FiniteDimensional ℚ K := FormallyUnramified.finite_of_free ℚ K
  let b : Basis (Free.ChooseBasisIndex ℤ (toSubmodule R)) ℤ (toSubmodule R) := Free.chooseBasis ℤ _
  have he (i : Free.ChooseBasisIndex ℤ (toSubmodule R)) :
      ((R.toSubmoduleEquiv (b i) : R) : K) = b.extendOfIsFullLattice ℚ i :=
    (b.extendOfIsFullLattice_apply ℚ i).symm
  refine ⟨(injective_iff_map_eq_zero _).mpr fun a ha ↦ (traceForm_nondegenerate_of_etale K).1 a
    fun y ↦ LinearMap.congr_fun ((b.extendOfIsFullLattice ℚ).ext (f₂ := 0) fun i ↦ ?_) y,
    fun φ ↦ ⟨((traceForm ℚ K).toDual (traceForm_nondegenerate_of_etale K)).symm
      ((b.extendOfIsFullLattice ℚ).constr ℚ fun i ↦ φ (R.toSubmoduleEquiv (b i))),
      (b.map R.toSubmoduleEquiv).ext fun i ↦ ?_⟩⟩
  · rw [← he, LinearMap.zero_apply]
    exact LinearMap.congr_fun ha (R.toSubmoduleEquiv (b i))
  · rw [Basis.map_apply, tracePairing_apply, he]
    exact (LinearMap.congr_fun (((traceForm ℚ K).toDual
      (traceForm_nondegenerate_of_etale K)).apply_symm_apply _) _).trans
      ((b.extendOfIsFullLattice ℚ).constr_basis ℚ _ i)

lemma moduleInjective_of_isLattice : Module.Injective R K := by
  have : Module.Injective ℤ ℚ := (Baer.of_isDivisibleBy ℚ).injective
  exact (LinearEquiv.ofBijective _ R.bijective_tracePairing).moduleInjective_of_dual_regular
    R.tracePairing_smul_apply

lemma moduleInjective_quotient_traceDual : Module.Injective R (K ⧸ R.traceDual) := by
  have : Fact ((0 : ℚ) < 1) := ⟨one_pos⟩
  have : Module.Injective ℤ (AddCircle (1 : ℚ)) := (Baer.of_isDivisibleBy _).injective
  have : Free ℤ (toSubmodule R) := IsLattice.free ℚ _
  have : Free ℤ R := .of_equiv R.toSubmoduleEquiv
  let π : ℚ →ₗ[ℤ] AddCircle (1 : ℚ) := (QuotientAddGroup.mk' _).toIntLinearMap
  let Ψ : K →ₗ[ℤ] R →ₗ[ℤ] AddCircle (1 : ℚ) := LinearMap.llcomp ℤ R ℚ _ π ∘ₗ R.tracePairing
  have hΨ (a : K) (x : R) : Ψ a x = (R.tracePairing a x : AddCircle (1 : ℚ)) :=
    rfl
  have hker : R.traceDual.restrictScalars ℤ = LinearMap.ker Ψ := by
    ext a
    rw [restrictScalars_mem, R.mem_traceDual, LinearMap.mem_ker, LinearMap.ext_iff, Subtype.forall]
    refine forall₂_congr fun y hy ↦ ?_
    rw [hΨ, LinearMap.zero_apply, AddCircle.coe_eq_zero_iff, tracePairing_apply,
      Algebra.traceForm_apply, RingHom.mem_range]
    simp
  have hsurj : Function.Surjective Ψ := fun φ ↦ by
    rcases projective_lifting_property π φ (QuotientAddGroup.mk'_surjective _) with ⟨h, hh⟩
    rcases R.bijective_tracePairing.2 h with ⟨a, rfl⟩
    exact ⟨a, hh⟩
  exact ((Quotient.restrictScalarsEquiv ℤ R.traceDual).symm ≪≫ₗ quotEquivOfEq _ _ hker ≪≫ₗ
    Ψ.quotKerEquivOfSurjective hsurj).moduleInjective_of_dual_regular fun r q x ↦ by
      rcases mkQ_surjective _ q with ⟨a, rfl⟩
      rw [← map_smul (mkQ _) r, mkQ_apply, mkQ_apply]
      simp only [LinearEquiv.trans_apply, Quotient.restrictScalarsEquiv_symm_mk, quotEquivOfEq_mk,
        LinearMap.quotKerEquivOfSurjective_apply_mk, hΨ, tracePairing_smul_apply]

lemma injectiveDimension_traceDual_lt_top :
    injectiveDimension (ModuleCat.of R R.traceDual) < ⊤ := by
  have : Module.Injective R K := R.moduleInjective_of_isLattice
  have : Module.Injective R (K ⧸ R.traceDual) := R.moduleInjective_quotient_traceDual
  have : Injective (ModuleCat.of R K) := injective_object_of_injective_module R K
  have : Injective (ModuleCat.of R (K ⧸ R.traceDual)) := injective_object_of_injective_module R _
  exact lt_top_of_lt <| injectiveDimension_lt_iff.mpr <| (ModuleCat.shortComplex_shortExact
    (ModuleCat.shortComplexOfCompEqZero R.traceDual.subtype R.traceDual.mkQ
      (LinearMap.exact_subtype_mkQ _).linearMap_comp_eq_zero) (LinearMap.exact_subtype_mkQ _)
    (injective_subtype _) (mkQ_surjective _)).hasInjectiveDimensionLT_X₁ 1 inferInstance
      (hasInjectiveDimensionLT_of_ge (ModuleCat.of R K) 1 2 (by norm_num))

lemma injectiveDimension_localizedModule_traceDual_lt_top : injectiveDimension
    (ModuleCat.of (Localization.AtPrime 𝔪) (LocalizedModule 𝔪.primeCompl R.traceDual)) < ⊤ :=
  (injectiveDimension_eq_of_iso (Shrink.linearEquiv.{u} (Localization.AtPrime 𝔪)
    (LocalizedModule 𝔪.primeCompl R.traceDual)).toModuleIso).symm.trans_lt <|
    (ModuleCat.injectiveDimension_le_injectiveDimension_of_isLocalizedModule 𝔪.primeCompl
      (ModuleCat.of R R.traceDual)).trans_lt R.injectiveDimension_traceDual_lt_top

lemma exists_mem_traceDualSubmodule_notMem_traceDual :
    ∃ b ∈ R.traceDualSubmodule (Submodule.map (Algebra.linearMap R K) 𝔪), b ∉ R.traceDual := by
  by_contra! h
  have : ((Submodule.map (Algebra.linearMap R K) 𝔪).restrictScalars ℤ).IsFullLattice ℚ :=
    R.isLattice_map_algebraLinearMap 𝔪
  have h1 : Submodule.map (Algebra.linearMap R K) 𝔪 = 1 := by
    rw [← R.traceDualSubmodule_traceDualSubmodule (Submodule.map _ 𝔪),
      le_antisymm h (R.traceDual_le_traceDualSubmodule_map 𝔪), ← traceDualSubmodule_one,
      traceDualSubmodule_traceDualSubmodule]
  rcases Submodule.mem_map.mp (Submodule.one_le.mp h1.ge) with ⟨y, hy, hy1⟩
  have hy1' : y = 1 := Subtype.ext hy1
  exact ‹𝔪.IsMaximal›.ne_top ((Ideal.eq_top_iff_one 𝔪).mpr (hy1' ▸ hy))

lemma traceDualSubmodule_le_traceDual_sup_span_singleton {b : K}
    (hb : b ∈ R.traceDualSubmodule (Submodule.map (Algebra.linearMap R K) 𝔪))
    (hbT : b ∉ R.traceDual) :
    R.traceDualSubmodule (Submodule.map (Algebra.linearMap R K) 𝔪) ≤ R.traceDual ⊔ span R {b} := by
  have : ((R.traceDual ⊔ span R {b}).restrictScalars ℤ).IsFullLattice ℚ :=
    R.isLattice_restrictScalars_of_isUnit (R.fg_traceDual_of_isLattice.sup (fg_span_singleton b))
      (mem_sup_left R.one_mem_traceDual_of_isLattice) isUnit_one
  have hL : R.traceDualSubmodule (R.traceDualSubmodule (R.traceDual ⊔ span R {b})) =
      R.traceDual ⊔ span R {b} :=
    R.traceDualSubmodule_traceDualSubmodule _
  by_cases h1 : (1 : K) ∈ R.traceDualSubmodule (R.traceDual ⊔ span R {b})
  · exact absurd (hL.ge.trans (R.traceDualSubmodule_le_traceDualSubmodule (Submodule.one_le.mpr h1))
      (mem_sup_right (mem_span_singleton_self b))) hbT
  have hle :
      Submodule.map (Algebra.linearMap R K) 𝔪 ≤ R.traceDualSubmodule (R.traceDual ⊔ span R {b}) :=
    (R.le_traceDualSubmodule_traceDualSubmodule _).trans <|
      R.traceDualSubmodule_le_traceDualSubmodule <|
        sup_le (R.traceDual_le_traceDualSubmodule_map 𝔪) ((span_singleton_le_iff_mem _ _).mpr hb)
  have hJ : 𝔪 = (R.traceDualSubmodule (R.traceDual ⊔ span R {b})).comap (Algebra.linearMap R K) :=
    ‹𝔪.IsMaximal›.eq_of_le (fun hJ ↦ h1 (by simpa using (Ideal.eq_top_iff_one _).mp hJ))
      fun r hr ↦ hle (Submodule.mem_map_of_mem hr)
  refine (R.traceDualSubmodule_le_traceDualSubmodule fun y hy ↦ ?_).trans hL.le
  have hy1 : y ∈ (1 : Submodule R K) := by
    rw [← R.traceDualSubmodule_traceDualSubmodule 1, traceDualSubmodule_one]
    exact R.traceDualSubmodule_le_traceDualSubmodule le_sup_left hy
  rcases Submodule.mem_one.mp hy1 with ⟨r, rfl⟩
  exact Submodule.mem_map_of_mem (hJ ▸ hy : r ∈ 𝔪)

lemma isSimpleModule_linearMap_quotSMulTop : IsSimpleModule (Localization.AtPrime 𝔪)
    ((Localization.AtPrime 𝔪 ⧸ maximalIdeal (Localization.AtPrime 𝔪)) →ₗ[Localization.AtPrime 𝔪]
      QuotSMulTop (algebraMap R (Localization.AtPrime 𝔪) (Ideal.absNorm (𝔪.under ℤ)))
        (LocalizedModule 𝔪.primeCompl R.traceDual)) := by
  have hn : Ideal.absNorm (𝔪.under ℤ) ≠ 0 := R.absNorm_under_ne_zero 𝔪
  have hn𝔪 : (Ideal.absNorm (𝔪.under ℤ) : R) ∈ 𝔪 := Int.absNorm_under_mem 𝔪
  generalize Ideal.absNorm (𝔪.under ℤ) = n at hn hn𝔪 ⊢
  have hu : IsUnit (n : K) := TauCeti.isUnit_natCast_of_ne_zero ℚ hn
  have hn' : (n : K) ∈ Submodule.map (Algebra.linearMap R K) 𝔪 := by
    rw [← map_natCast (algebraMap R K), ← Algebra.linearMap_apply]
    exact Submodule.mem_map_of_mem hn𝔪
  rcases R.exists_mem_traceDualSubmodule_notMem_traceDual 𝔪 with ⟨b, hb, hbT⟩
  refine isSimpleModule_linearMap_quotSMulTop_localizedModule 𝔪
    (m₀ := (⟨b * n, R.mul_mem_traceDual hb hn'⟩ : R.traceDual)) (fun h0 ↦ hbT ?_)
    (fun r hr ↦ ?_) fun t ht ↦ ?_
  · rcases (mem_smul_pointwise_iff_exists _ _ _).mp h0 with ⟨s, -, hs⟩
    have h : (n : K) * s = b * n := congrArg Subtype.val hs
    exact hu.mul_left_cancel (h.trans (mul_comm b n)) ▸ s.2
  · exact (mem_smul_pointwise_iff_exists _ _ _).mpr ⟨⟨b * r, R.mul_mem_traceDual hb
      (Submodule.mem_map_of_mem hr)⟩, mem_top,
      Subtype.ext (by ring1 : (n : K) * (b * r) = r * (b * n))⟩
  have hc :
      ↑hu.unit⁻¹ * (t : K) ∈ R.traceDualSubmodule (Submodule.map (Algebra.linearMap R K) 𝔪) := by
    rw [← traceDual_div_eq_traceDualSubmodule, mem_div_iff_forall_mul_mem]
    intro y hy
    rcases Submodule.mem_map.mp hy with ⟨r, hr, rfl⟩
    rcases (mem_smul_pointwise_iff_exists _ _ _).mp (ht r hr) with ⟨s, -, hs⟩
    have h : (n : K) * s = Algebra.linearMap R K r * t := congrArg Subtype.val hs
    rw [mul_assoc, mul_comm (t : K), ← h, ← mul_assoc, hu.val_inv_mul, one_mul]
    exact s.2
  rcases mem_sup.mp (R.traceDualSubmodule_le_traceDual_sup_span_singleton 𝔪 hb hbT hc) with
    ⟨t', ht', z, hz, htz⟩
  rcases mem_span_singleton.mp hz with ⟨s, rfl⟩
  have ht : (t : K) = n * (t' + s • b) := by
    rw [htz, ← mul_assoc, hu.mul_val_inv, one_mul]
  have h : (n : K) * -t' = s * (b * n) - t := by
    rw [ht, smul_def, smul_eq_mul]
    ring1
  exact ⟨s, (mem_smul_pointwise_iff_exists _ _ _).mpr ⟨⟨-t', neg_mem ht'⟩, mem_top, Subtype.ext h⟩⟩

/-- **The trace dual of an order is a canonical module** (LMFDB `ag.cohen_macaulay_type`): for an
order `R` in an étale `ℚ`-algebra `K`, the trace dual `Rᵗ = {a ∈ K | Tr(aR) ⊆ ℤ}` is a canonical
module of `R` in the sense of Bruns–Herzog, Definition 3.3.16. -/
lemma isCanonicalModule_traceDual : Module.IsCanonicalModule R R.traceDual := by
  have : Module.Finite R R.traceDual := Finite.iff_fg.mpr R.fg_traceDual_of_isLattice
  exact ⟨this, fun 𝔪 _ ↦ isCanonicalModule_of_isSimpleModule (R.ringKrullDim_localization_eq_one 𝔪)
    ((AtPrime.to_map_mem_maximal_iff _ 𝔪 _).mpr (Int.absNorm_under_mem 𝔪))
    ((R.isSMulRegular_natCast R.traceDual (R.absNorm_under_ne_zero 𝔪)).of_isLocalizedModule _
      𝔪.primeCompl (LocalizedModule.mkLinearMap 𝔪.primeCompl R.traceDual))
    (R.isSimpleModule_linearMap_quotSMulTop 𝔪)
    (R.injectiveDimension_localizedModule_traceDual_lt_top 𝔪)⟩

/-- **Canonical modules of an order are locally generated by Cohen–Macaulay type many elements**:
for an order `R` in an étale `ℚ`-algebra, a canonical module `C` of `R` and a maximal ideal `𝔪`,
the minimal number of generators of `C_𝔪` over `R_𝔪` is the dimension of `Rᵗ / 𝔪Rᵗ` over `R / 𝔪`,
as `C_𝔪` and `Rᵗ_𝔪` are canonical modules of the one-dimensional local ring `R_𝔪`, hence
isomorphic. -/
lemma spanFinrank_localizedModule_of_isCanonicalModule (hC : Module.IsCanonicalModule R C) :
    (⊤ : Submodule (Localization.AtPrime 𝔪) (LocalizedModule 𝔪.primeCompl C)).spanFinrank =
      R.cohenMacaulayTypeAt 𝔪 := by
  have : Module.Finite R R.traceDual := Finite.iff_fg.mpr R.fg_traceDual_of_isLattice
  rcases (hC.isCanonicalModule_localizedModule 𝔪).nonempty_linearEquiv
    (R.ringKrullDim_localization_eq_one 𝔪)
    ((AtPrime.to_map_mem_maximal_iff _ 𝔪 _).mpr (Int.absNorm_under_mem 𝔪))
    (R.algebraMap_natCast_mem_nonZeroDivisors 𝔪 (R.absNorm_under_ne_zero 𝔪))
    (R.isCanonicalModule_traceDual.isCanonicalModule_localizedModule 𝔪) with ⟨e⟩
  rw [← spanFinrank_map_eq_of_injective e.toLinearMap e.injective, Submodule.map_top,
    LinearEquiv.range]
  exact spanFinrank_localizedModule 𝔪

/-- **The Cohen–Macaulay type through any canonical module** (LMFDB `ag.cohen_macaulay_type`): the
Cohen–Macaulay type of an order `R` in an étale `ℚ`-algebra, defined as the largest dimension of
`Rᵗ / 𝔩Rᵗ` over `R / 𝔩` for `𝔩` maximal, is the largest minimal number of generators of the
localisations `C_𝔩` of any canonical module `C` of `R`. -/
lemma cohenMacaulayType_eq_iSup_spanFinrank (hC : Module.IsCanonicalModule R C) :
    R.cohenMacaulayType = ⨆ 𝔩 : MaximalSpectrum R, (⊤ : Submodule (Localization.AtPrime 𝔩.asIdeal)
      (LocalizedModule 𝔩.asIdeal.primeCompl C)).spanFinrank :=
  iSup_congr fun 𝔩 ↦ (R.spanFinrank_localizedModule_of_isCanonicalModule 𝔩.asIdeal hC).symm

end Subalgebra
