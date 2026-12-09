import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.KrullDimension.PID
import TauCeti.RingTheory.KrullDimension.Integral
import LeanBridge.ForMathlib.NumberTheory.NumberField.WeilPolynomial.GorensteinOrder

/-!
# The trace pairing and the maximal ideals of an order

Let `R` be a subring of a commutative `ℚ`-algebra `K`. This file defines the trace pairing
`K → Hom_ℤ(R, ℚ)`, `a ↦ (x ↦ Tr(ax))`, which is `R`-semilinear, and gathers the facts on trace duals
and on the maximal ideals `𝔪` of an order `R` from which its trace dual is a canonical module
(`Subalgebra.isCanonicalModule_traceDual`): taking trace duals reverses inclusions, the natural
numbers other than zero are regular on the `R`-submodules of `K`, `𝔪` contains the nonzero natural
number `|ℤ / (𝔪 ∩ ℤ)|`, and the localisation `R_𝔪` has dimension one.

## Main definitions

* `Subalgebra.tracePairing`: the trace pairing `K → Hom_ℤ(R, ℚ)`, `a ↦ (x ↦ Tr(ax))`.

## Main results

* `Subalgebra.ringKrullDim_localization_eq_one`: the localisations of an order at its maximal
  ideals have dimension one.
-/

open IsLocalRing IsLocalization Module Submodule

open Algebra (traceForm)

open scoped nonZeroDivisors

namespace Subalgebra

variable {K : Type*} [CommRing K] [Algebra ℚ K] (R : Subalgebra ℤ K) (𝔪 : Ideal R) [𝔪.IsMaximal]
  {I : Submodule R K} {n : ℕ}

/-- The **trace pairing** of a subring `R` of a commutative `ℚ`-algebra `K`: the `ℤ`-linear map
`K → Hom_ℤ(R, ℚ)` sending `a` to `x ↦ Tr(ax)`, for the trace `Tr` of `K` over `ℚ`. -/
noncomputable def tracePairing : K →ₗ[ℤ] R →ₗ[ℤ] ℚ :=
  ((traceForm ℚ K).restrictScalars₁₂ ℤ ℤ).compl₂ R.val.toLinearMap

lemma tracePairing_apply (a : K) (x : R) : R.tracePairing a x = traceForm ℚ K a x :=
  rfl

lemma tracePairing_smul_apply (r : R) (a : K) (x : R) :
    R.tracePairing (r • a) x = R.tracePairing a (x * r) := by
  rw [tracePairing_apply, tracePairing_apply, Algebra.traceForm_apply, Algebra.traceForm_apply,
    MulMemClass.coe_mul, smul_def, smul_eq_mul]
  exact congrArg (Algebra.trace ℚ K) (by ring1)

lemma traceDualSubmodule_le_traceDualSubmodule {J : Submodule R K} (h : I ≤ J) :
    R.traceDualSubmodule J ≤ R.traceDualSubmodule I := fun _ hx ↦
  mem_traceDualSubmodule.mpr fun y hy ↦ mem_traceDualSubmodule.mp hx y (h hy)

variable (I) in
lemma le_traceDualSubmodule_traceDualSubmodule :
    I ≤ R.traceDualSubmodule (R.traceDualSubmodule I) := fun y hy ↦
  mem_traceDualSubmodule.mpr fun x hx ↦ by
    rw [mul_comm]
    exact mem_traceDualSubmodule.mp hx y hy

lemma mul_mem_traceDual {b y : K} (hb : b ∈ R.traceDualSubmodule I) (hy : y ∈ I) :
    b * y ∈ R.traceDual :=
  mem_div_iff_forall_mul_mem.mp ((R.traceDual_div_eq_traceDualSubmodule I).ge hb) y hy

lemma traceDual_le_traceDualSubmodule_map (𝔞 : Ideal R) :
    R.traceDual ≤ R.traceDualSubmodule (Submodule.map (Algebra.linearMap R K) 𝔞) :=
  R.traceDualSubmodule_le_traceDualSubmodule fun _ hy ↦ by
    rcases Submodule.mem_map.mp hy with ⟨r, -, rfl⟩
    exact Submodule.mem_one.mpr ⟨r, rfl⟩

variable (I) in
lemma isSMulRegular_natCast (hn : n ≠ 0) : IsSMulRegular I (n : R) :=
  fun _ _ h ↦ Subtype.ext <| (TauCeti.isUnit_natCast_of_ne_zero ℚ hn).mul_left_cancel
    (congrArg Subtype.val h :)

lemma algebraMap_natCast_mem_nonZeroDivisors (hn : n ≠ 0) :
    algebraMap R (Localization.AtPrime 𝔪) n ∈ (Localization.AtPrime 𝔪)⁰ :=
  map_nonZeroDivisors_le 𝔪.primeCompl _ <|
    Submonoid.mem_map_of_mem _ (R.natCast_mem_nonZeroDivisors hn)

variable [(toSubmodule R).IsFullLattice ℚ] in
lemma absNorm_under_ne_zero : Ideal.absNorm (𝔪.under ℤ) ≠ 0 :=
  Ideal.absNorm_eq_zero_iff.not.mpr (Ring.ne_bot_of_isMaximal_of_not_isField inferInstance
    Int.not_isField)

variable [(toSubmodule R).IsFullLattice ℚ] in
/-- **The localisations of an order at its maximal ideals have dimension one**: for an order `R` in
a commutative `ℚ`-algebra and a maximal ideal `𝔪`, the dimension of `R_𝔪` is at most that of `ℤ`,
as `R` is finite over `ℤ`, and at least one, as `𝔪` contains a nonzero natural number, which is not
a zero divisor. -/
lemma ringKrullDim_localization_eq_one : ringKrullDim (Localization.AtPrime 𝔪) = 1 := by
  refine le_antisymm ?_ ?_
  · rw [AtPrime.ringKrullDim_eq_height 𝔪, ← IsPrincipalIdealRing.ringKrullDim_eq_one ℤ
      Int.not_isField]
    exact Ideal.height_le_ringKrullDim_of_isPrime.trans TauCeti.ringKrullDim_le_of_isIntegral
  · have : Nontrivial (Localization.AtPrime 𝔪 ⧸
        Ideal.span {algebraMap R (Localization.AtPrime 𝔪) (Ideal.absNorm (𝔪.under ℤ))}) :=
      Quotient.nontrivial_iff.mpr <| ne_top_of_le_ne_top (maximalIdeal.isMaximal _).ne_top <|
        (Ideal.span_singleton_le_iff_mem _).mpr
          ((AtPrime.to_map_mem_maximal_iff _ 𝔪 _).mpr (Int.absNorm_under_mem 𝔪))
    exact (le_add_of_nonneg_left ringKrullDim_nonneg_of_nontrivial).trans
      (ringKrullDim_quotient_succ_le_of_nonZeroDivisor
        (R.algebraMap_natCast_mem_nonZeroDivisors 𝔪 (R.absNorm_under_ne_zero 𝔪)))

variable [(toSubmodule R).IsFullLattice ℚ] in
lemma isLattice_map_algebraLinearMap :
    ((Submodule.map (Algebra.linearMap R K) 𝔪).restrictScalars ℤ).IsFullLattice ℚ := by
  have h : (Ideal.absNorm (𝔪.under ℤ) : K) ∈ Submodule.map (Algebra.linearMap R K) 𝔪 := by
    rw [← map_natCast (algebraMap R K), ← Algebra.linearMap_apply]
    exact Submodule.mem_map_of_mem (Int.absNorm_under_mem 𝔪)
  exact R.isLattice_restrictScalars_of_isUnit ((IsNoetherian.noetherian 𝔪).map _) h
    (TauCeti.isUnit_natCast_of_ne_zero ℚ (R.absNorm_under_ne_zero 𝔪))

end Subalgebra
