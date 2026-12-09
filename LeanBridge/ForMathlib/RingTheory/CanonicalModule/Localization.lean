import Mathlib.Algebra.Module.FinitePresentation
import Mathlib.Algebra.Module.LocalizedModule.Submodule
import Mathlib.Algebra.Module.SpanRankOperations
import Mathlib.LinearAlgebra.Dimension.Basic
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Localization.Finiteness
import Mathlib.RingTheory.SimpleModule.Basic
import TauCeti.RingTheory.Localization.Module

/-!
# Socles and minimal numbers of generators at a maximal ideal

Let `𝔪` be a maximal ideal of a commutative ring `R`, `A = R_𝔪` the localisation, with residue field
`k = A/𝔪A`, and `M` an `R`-module. This file compares two invariants of the localisation `M_𝔪` with
invariants of `M` read modulo `𝔪`, as needed to read canonical modules of `A` on `R`-modules.

The socle `Hom_A(k, M_𝔪)` of `M_𝔪` is a simple `A`-module, a line over `k`, as soon as the elements
of `M` killed by `𝔪` form the line spanned by a nonzero element `m₀`, for `R` Noetherian: an
`A`-linear map `k → M_𝔪` lifts, up to an element of `R ∖ 𝔪`, to a map `R/𝔪 → M`, which is a
multiple of `m₀`. Applied to `M/xM`, whose localisation is `M_𝔪/xM_𝔪`, this reads the socle of
`M_𝔪/xM_𝔪` on the elements of `M` that `𝔪` sends into `xM`.

The minimal number of generators of `M_𝔪` over `A` is the dimension of `M/𝔪M` over `R/𝔪`, for `M`
finite: by Nakayama's lemma it is the dimension of `M_𝔪/𝔪M_𝔪` over `k`, and `M_𝔪/𝔪M_𝔪` is the
localisation of `M/𝔪M`, which is `M/𝔪M` itself since `R ∖ 𝔪` acts invertibly on it.

## Main results

* `isSimpleModule_linearMap_localizedModule`: the socle of `M_𝔪` is simple if the elements of `M`
  killed by `𝔪` form a line.
* `spanFinrank_localizedModule`: the minimal number of generators of `M_𝔪` over `R_𝔪` is the
  dimension of `M/𝔪M` over `R/𝔪`.
-/

open IsLocalRing IsLocalization Module Submodule

open scoped Pointwise

variable {R : Type*} [CommRing R] (𝔪 : Ideal R) [𝔪.IsMaximal] {M : Type*} [AddCommGroup M]
  [Module R M] {m₀ : M}

lemma eq_zero_of_smul_eq_zero_of_notMem {m : M} (hm : ∀ r ∈ 𝔪, r • m = 0) {u : R} (hu : u ∉ 𝔪)
    (hum : u • m = 0) : m = 0 := by
  rcases ‹𝔪.IsMaximal›.exists_inv hu with ⟨v, w, hw, hvw⟩
  rw [← one_smul R m, ← hvw, add_smul, mul_smul, hum, smul_zero, hm w hw, zero_add]

variable [IsNoetherianRing R] in
/-- **The socle of a localisation at a maximal ideal.** If the elements of an `R`-module `M` killed
by a maximal ideal `𝔪` of a Noetherian ring `R` are the multiples of a nonzero element `m₀`, then
the socle `Hom(k, M_𝔪)` of the localisation, for `k` the residue field of `R_𝔪`, is a simple
`R_𝔪`-module. -/
lemma isSimpleModule_linearMap_localizedModule (h0 : m₀ ≠ 0) (hm₀ : ∀ r ∈ 𝔪, r • m₀ = 0)
    (h : ∀ m : M, (∀ r ∈ 𝔪, r • m = 0) → ∃ r : R, r • m₀ = m) : IsSimpleModule
      (Localization.AtPrime 𝔪) ((Localization.AtPrime 𝔪 ⧸ maximalIdeal (Localization.AtPrime 𝔪)) →ₗ[
        Localization.AtPrime 𝔪] LocalizedModule 𝔪.primeCompl M) := by
  have hker : maximalIdeal (Localization.AtPrime 𝔪) ≤ LinearMap.ker (LinearMap.toSpanSingleton
      (Localization.AtPrime 𝔪) _ (LocalizedModule.mk m₀ 1 : LocalizedModule 𝔪.primeCompl M)) :=
    fun a ha ↦ by
      rcases exists_mk'_eq 𝔪.primeCompl a with ⟨r, s, rfl⟩
      rw [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply, ← Localization.mk_eq_mk'_apply,
        LocalizedModule.mk_smul_mk, hm₀ r ((AtPrime.mk'_mem_maximal_iff _ 𝔪 r s).mp ha),
        LocalizedModule.zero_mk]
  have hg₀ : (maximalIdeal (Localization.AtPrime 𝔪)).liftQ _ hker 1 = LocalizedModule.mk m₀ 1 :=
    one_smul (Localization.AtPrime 𝔪) _
  generalize (maximalIdeal (Localization.AtPrime 𝔪)).liftQ _ hker = g₀ at hg₀
  have h1 : (maximalIdeal (Localization.AtPrime 𝔪)).mkQ 1 = 1 := rfl
  have key (g : (Localization.AtPrime 𝔪 ⧸ maximalIdeal (Localization.AtPrime 𝔪)) →ₗ[
      Localization.AtPrime 𝔪] LocalizedModule 𝔪.primeCompl M) :
      ∃ a : Localization.AtPrime 𝔪, a • g₀ = g := by
    have : FinitePresentation R (R ⧸ 𝔪) := finitePresentation_of_finite R (R ⧸ 𝔪)
    rcases FinitePresentation.exists_lift_of_isLocalizedModule 𝔪.primeCompl
      (LocalizedModule.mkLinearMap 𝔪.primeCompl M) (g.restrictScalars R ∘ₗ
        (AtPrime.equivQuotMaximalIdeal 𝔪 (Localization.AtPrime 𝔪)).toLinearMap) with ⟨l, s, hl⟩
    rcases h (l 1) fun r hr ↦ by
      rw [← map_smul, Module.mem_annihilator.mp (Ideal.annihilator_quotient.ge hr), map_zero] with
      ⟨r, hr⟩
    have hs : s • g 1 = s • (LocalizedModule.mk (l 1) s : LocalizedModule 𝔪.primeCompl M) := by
      rw [Submonoid.smul_def s (LocalizedModule.mk (l 1) s), LocalizedModule.smul'_mk,
        ← Submonoid.smul_def, LocalizedModule.mk_cancel]
      simpa using (LinearMap.congr_fun hl 1).symm
    refine ⟨Localization.mk r s, linearMap_qext _ (LinearMap.ext_ring ?_)⟩
    rw [LinearMap.comp_apply, LinearMap.comp_apply, h1, LinearMap.smul_apply, hg₀,
      LocalizedModule.mk_smul_mk, mul_one, hr,
      IsLocalizedModule.smul_injective (LocalizedModule.mkLinearMap 𝔪.primeCompl M) s hs]
  have hzero {a : Localization.AtPrime 𝔪} (ha : a ∈ maximalIdeal (Localization.AtPrime 𝔪)) :
      a • g₀ = 0 :=
    linearMap_qext _ (LinearMap.ext_ring (by
      rw [LinearMap.comp_apply, h1, LinearMap.smul_apply, hg₀, LinearMap.zero_comp,
        LinearMap.zero_apply]
      exact hker ha))
  have hne : g₀ ≠ 0 := fun hg ↦ h0 <| by
    have h2 :
        (LocalizedModule.mk m₀ 1 : LocalizedModule 𝔪.primeCompl M) = LocalizedModule.mk 0 1 := by
      rw [← hg₀, hg, LinearMap.zero_apply, LocalizedModule.zero_mk]
    rcases LocalizedModule.mk_eq.mp h2 with ⟨u, hu⟩
    exact eq_zero_of_smul_eq_zero_of_notMem 𝔪 hm₀ u.2 (by simpa [Submonoid.smul_def] using hu)
  refine isSimpleModule_iff_toSpanSingleton_surjective.mpr ⟨nontrivial_of_ne _ 0 hne,
    fun g hg g' ↦ ?_⟩
  rcases key g with ⟨a, rfl⟩
  rcases key g' with ⟨a', rfl⟩
  have ha : IsUnit a := notMem_maximalIdeal.mp fun ha ↦ hg (hzero ha)
  exact ⟨a' * ↑ha.unit⁻¹, by
    rw [LinearMap.toSpanSingleton_apply, smul_smul, mul_assoc, ha.val_inv_mul, mul_one]⟩

variable [IsNoetherianRing R] in
lemma isSimpleModule_linearMap_quotSMulTop_localizedModule {x : R}
    (h0 : m₀ ∉ x • (⊤ : Submodule R M)) (hm₀ : ∀ r ∈ 𝔪, r • m₀ ∈ x • (⊤ : Submodule R M))
    (h : ∀ m : M, (∀ r ∈ 𝔪, r • m ∈ x • (⊤ : Submodule R M)) →
      ∃ r : R, r • m₀ - m ∈ x • (⊤ : Submodule R M)) : IsSimpleModule (Localization.AtPrime 𝔪)
      ((Localization.AtPrime 𝔪 ⧸ maximalIdeal (Localization.AtPrime 𝔪)) →ₗ[Localization.AtPrime 𝔪]
        QuotSMulTop (algebraMap R (Localization.AtPrime 𝔪) x) (LocalizedModule 𝔪.primeCompl M)) :=
  (TauCeti.localizedQuotSMulTopEquiv M x 𝔪.primeCompl).congrRight.isSimpleModule_iff.mp
    (isSimpleModule_linearMap_localizedModule 𝔪 (m₀ := mkQ (x • (⊤ : Submodule R M)) m₀)
      (fun h' ↦ h0 ((ker_mkQ _).le (LinearMap.mem_ker.mpr h'))) (fun r hr ↦ by
        rw [← map_smul, ← LinearMap.mem_ker, ker_mkQ]
        exact hm₀ r hr) fun m hm ↦ by
      rcases mkQ_surjective _ m with ⟨m, rfl⟩
      rcases h m fun r hr ↦ by
        rw [← ker_mkQ (x • (⊤ : Submodule R M)), LinearMap.mem_ker, map_smul]
        exact hm r hr with ⟨r, hr⟩
      refine ⟨r, ?_⟩
      rw [← map_smul, ← sub_eq_zero, ← map_sub, ← LinearMap.mem_ker, ker_mkQ]
      exact hr)

/-- **The minimal number of generators of a localisation at a maximal ideal**: for a finite module
`M` over `R` and a maximal ideal `𝔪`, the localisation `M_𝔪` needs as many generators over `R_𝔪` as
the dimension of `M/𝔪M` over `R/𝔪`. -/
lemma spanFinrank_localizedModule [Module.Finite R M] :
    (⊤ : Submodule (Localization.AtPrime 𝔪) (LocalizedModule 𝔪.primeCompl M)).spanFinrank =
      finrank (R ⧸ 𝔪) (M ⧸ 𝔪 • (⊤ : Submodule R M)) := by
  have hV (r : R) (hr : r ∈ 𝔪) (v : M ⧸ 𝔪 • (⊤ : Submodule R M)) : r • v = 0 := by
    rcases mkQ_surjective _ v with ⟨m, rfl⟩
    rw [← map_smul, mkQ_apply, Quotient.mk_eq_zero]
    exact smul_mem_smul hr mem_top
  have hbij : Function.Bijective (LocalizedModule.mkLinearMap 𝔪.primeCompl
      (M ⧸ 𝔪 • (⊤ : Submodule R M))) := by
    refine ⟨(injective_iff_map_eq_zero _).mpr fun v hv ↦ ?_, fun y ↦ ?_⟩
    · rcases LocalizedModule.mk_eq.mp (hv.trans (LocalizedModule.zero_mk 1).symm) with ⟨u, hu⟩
      exact eq_zero_of_smul_eq_zero_of_notMem 𝔪 (hV · · v) u.2
        (by simpa [Submonoid.smul_def] using hu)
    · induction y using LocalizedModule.induction_on with | h v s => ?_
      rcases ‹𝔪.IsMaximal›.exists_inv s.2 with ⟨t, w, hw, htw⟩
      refine ⟨t • v, LocalizedModule.mk_eq.mpr ⟨1, ?_⟩⟩
      rw [one_smul, one_smul, one_smul, Submonoid.smul_def, smul_smul, mul_comm,
        ← add_zero ((t * s) • v), ← hV w hw v, ← add_smul, htw, one_smul]
  let e : (M ⧸ 𝔪 • (⊤ : Submodule R M)) ≃ₗ[R] (↥(⊤ : Submodule (Localization.AtPrime 𝔪)
      (LocalizedModule 𝔪.primeCompl M)) ⧸ maximalIdeal (Localization.AtPrime 𝔪) • ⊤) :=
    (LinearEquiv.ofBijective _ hbij).trans <| ((localizedQuotientEquiv _ _).symm ≪≫ₗ
      quotEquivOfEq _ _ (by
        rw [localized, localized'_smul, Ideal.localized'_eq_map, localized'_top,
          AtPrime.map_eq_maximalIdeal]) ≪≫ₗ
      Quotient.equiv _ _ topEquiv.symm (by
        rw [map_smul'', Submodule.map_top, LinearEquiv.range])).restrictScalars R
  rw [spanFinrank_eq_finrank_quotient ⊤ Finite.fg_top]
  refine (Cardinal.toNat_lift _).symm.trans <| (congrArg Cardinal.toNat
    (lift_rank_eq_of_equiv_equiv (AtPrime.equivQuotMaximalIdeal 𝔪 (Localization.AtPrime 𝔪))
      e.toAddEquiv (AtPrime.equivQuotMaximalIdeal 𝔪 _).bijective fun r v ↦ ?_).symm).trans
    (Cardinal.toNat_lift _)
  have hsurj : Function.Surjective (algebraMap R (R ⧸ 𝔪)) := mkQ_surjective 𝔪
  rcases hsurj r with ⟨r, rfl⟩
  rw [AlgEquiv.commutes, algebraMap_smul, algebraMap_smul]
  exact e.map_smul r v
