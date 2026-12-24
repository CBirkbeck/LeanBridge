import TauCeti.NumberTheory.ModularForms.HeckeSlash.BadPrime.Eigenvector
import TauCeti.NumberTheory.ModularForms.Newforms.Associated
import TauCeti.NumberTheory.ModularForms.Newforms.BadPrime.AtkinLehner
import TauCeti.NumberTheory.ModularForms.Newforms.FullEigenform

/-!
# Eigenforms of prime level that come from level one

Let `ℓ` be a prime and let `F ≠ 0` be a cusp form of weight `k` on `Γ₀(ℓ)` with `F ∣ T(p) = a_p F`
for the primes `p ≠ ℓ`. By the theory of newforms there is a newform `f` of a level `M ∣ ℓ` with
`a_p(f) = a_p` for `p ≠ ℓ` such that `F` is a linear combination of the `f(dτ)` with `dM ∣ ℓ`. This
file gives a condition on the coefficients `b_i` of `F` at `ℓ^i`, `i ≤ 3`, under which `M = 1` and
`a_ℓ(f)` is a given number `a_ℓ`. It is

`b₁ = (a_ℓ - s) b₀`, `b₂ = a_ℓ b₁ - ℓ^{k-1} b₀`, `b₃ = a_ℓ b₂ - ℓ^{k-1} b₁`, where `s² = ℓ^{k-2}`.

* If `M = ℓ` then `F = α f` and `a_ℓ(f)² = ℓ^{k-2}`. The first two equations give
  `a_ℓ(f) = a_ℓ - s` and `ℓ^{k-1} = a_ℓ(f) s`, and squaring the last one gives `ℓ² = 1`.
* If `M = 1` then `F(τ) = α f(τ) + β f(ℓτ)`. By the last two equations `a_ℓ(f) ≠ a_ℓ` would imply
  `α = β = 0`.

This applies to the Shimura lifts of a form of weight `k/2 + 1/2` in Kohnen's plus space, which are
of level `ℓ = 2`: there `s = ±2^{k/2-1}` appears because the Shimura lift leaves out the Euler
factor at `2` of the quadratic character.

## Main results

* `ModularForm.exists_newform_one_coeff_prime_eq`: under the condition above there is a newform `f`
  of level `1` with `a_p(f) = a_p` for all primes `p`.

## References

* A. O. L. Atkin and J. Lehner, *Hecke operators on `Γ₀(m)`*, Math. Ann. 185 (1970), 134–160.
* W. Kohnen, *Modular forms of half-integral weight on `Γ₀(4)`*, Math. Ann. 248 (1980), 249–266.
-/

open CongruenceSubgroup HeckeRing GL2 Matrix SpecialLinearGroup TauCeti UpperHalfPlane

open scoped MatrixGroups

namespace ModularForm

variable {ℓ : ℕ} [Fact ℓ.Prime] {k : ℤ} {F : CuspForm ((Gamma1 ℓ).map (mapGL ℝ)) k} {a : ℕ → ℂ}
  {s : ℂ}

private lemma exists_coeff_qExpansion_eq_of_mem_span {M : ℕ} [NeZero M] {f : Newform M k}
    (hF : F ∈ Submodule.span ℂ {G : CuspForm ((Gamma1 ℓ).map (mapGL ℝ)) k |
      ∃ (d : ℕ) (_ : NeZero d) (h : d * M ∣ ℓ),
        CuspForm.levelRaise d (Gamma1_map_le_conjAct_scaleGL_of_dvd h) f.toCuspForm = G}) :
    ∃ α β : ℂ, (M = ℓ → β = 0) ∧ ∀ n, (qExpansion 1 F).coeff n =
      α * (qExpansion 1 f.toCuspForm).coeff n +
        if ℓ ∣ n then β * (qExpansion 1 f.toCuspForm).coeff (n / ℓ) else 0 := by
  have hℓ : ℓ.Prime := Fact.out
  induction hF using Submodule.span_induction with
  | mem G hG =>
    rcases hG with ⟨d, _, hd, rfl⟩
    rcases (Nat.dvd_prime hℓ).mp (dvd_of_mul_right_dvd hd) with rfl | rfl
    · refine ⟨1, 0, fun _ ↦ rfl, fun n ↦ ?_⟩
      rw [CuspForm.qExpansion_levelRaise_one]
      simp
    · refine ⟨0, 1, ?_, fun n ↦ ?_⟩
      · rintro rfl
        exact absurd (Nat.le_of_dvd hℓ.pos hd) (by nlinarith [hℓ.two_le])
      · rw [CuspForm.qExpansion_levelRaise_coeff (one_mem_strictPeriods_Gamma1_map _)]
        simp
  | zero => exact ⟨0, 0, fun _ ↦ rfl, fun n ↦ by simp [qExpansion_zero]⟩
  | add G G' _ _ hG hG' =>
    rcases hG with ⟨α, β, hβ, h⟩
    rcases hG' with ⟨α', β', hβ', h'⟩
    refine ⟨α + α', β + β', fun hM ↦ by rw [hβ hM, hβ' hM, add_zero], fun n ↦ ?_⟩
    rw [← CuspForm.qExpansionCoeffₗ_apply one_pos (one_mem_strictPeriods_Gamma1_map ℓ), map_add,
      CuspForm.qExpansionCoeffₗ_apply, CuspForm.qExpansionCoeffₗ_apply, h, h']
    split_ifs <;> ring1
  | smul c G _ hG =>
    rcases hG with ⟨α, β, hβ, h⟩
    refine ⟨c * α, c * β, fun hM ↦ by rw [hβ hM, mul_zero], fun n ↦ ?_⟩
    rw [← CuspForm.qExpansionCoeffₗ_apply one_pos (one_mem_strictPeriods_Gamma1_map ℓ), map_smul,
      CuspForm.qExpansionCoeffₗ_apply, h, smul_eq_mul]
    split_ifs <;> ring1

/-- **An eigenform of prime level that comes from level one**: let `F ≠ 0` be a cusp form of weight
`k` on `Γ₀(ℓ)`, `ℓ` prime, with `F ∣ T(p) = a_p F` for the primes `p ≠ ℓ`. If the coefficients `b_i`
of `F` at `ℓ^i` satisfy `b₁ = (a_ℓ - s) b₀`, `b₂ = a_ℓ b₁ - ℓ^{k-1} b₀` and
`b₃ = a_ℓ b₂ - ℓ^{k-1} b₁` for numbers `a_ℓ` and `s` with `s² = ℓ^{k-2}`, then there is a newform
`f` of level `1` with `a_p(f) = a_p` for all primes `p`, including `ℓ`. -/
lemma exists_newform_one_coeff_prime_eq (hF : F ∈ cuspFormCharSpace k 1) (hF₀ : F ≠ 0)
    (ha : ∀ (p : ℕ) (hp : p.Prime), p ≠ ℓ → heckeTCuspNat k p (_hn := ⟨hp.ne_zero⟩) F = a p • F)
    (hs : s ^ 2 = (ℓ : ℂ) ^ (k - 2))
    (h₁ : (qExpansion 1 F).coeff ℓ = (a ℓ - s) * (qExpansion 1 F).coeff 1)
    (h₂ : (qExpansion 1 F).coeff (ℓ ^ 2) =
      a ℓ * (qExpansion 1 F).coeff ℓ - (ℓ : ℂ) ^ (k - 1) * (qExpansion 1 F).coeff 1)
    (h₃ : (qExpansion 1 F).coeff (ℓ ^ 3) =
      a ℓ * (qExpansion 1 F).coeff (ℓ ^ 2) - (ℓ : ℂ) ^ (k - 1) * (qExpansion 1 F).coeff ℓ) :
    ∃ f : Newform 1 k, ∀ p, p.Prime → (qExpansion 1 f.toCuspForm).coeff p = a p := by
  have hℓ : ℓ.Prime := Fact.out
  have hℓ₀ : (ℓ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hℓ.ne_zero
  have hq : (ℓ : ℂ) ^ (k - 1) = ℓ * (ℓ : ℂ) ^ (k - 2) := by
    rw [← zpow_one_add₀ hℓ₀, (by ring1 : 1 + (k - 2) = k - 1)]
  rcases Newform.exists_newform_mem_span_levelRaise_of_forall_heckeTCuspNat_eq_smul hF hF₀
    (a := fun p _ _ ↦ a p) (fun p hp hpℓ ↦ ha p hp (by
      rintro rfl
      exact hp.one_lt.ne' ((Nat.coprime_self p).mp hpℓ))) with ⟨M, _, hM, f, hχ, hfa, hspan, -⟩
  rcases exists_coeff_qExpansion_eq_of_mem_span hspan with ⟨α, β, hβ, h⟩
  have h' (m : ℕ) : (qExpansion 1 F).coeff (ℓ * m) = α * (qExpansion 1 f.toCuspForm).coeff (ℓ * m) +
      β * (qExpansion 1 f.toCuspForm).coeff m := by
    rw [h, ite_eq_left (dvd_mul_right ℓ m), Nat.mul_div_cancel_left m hℓ.pos]
  have hb₀ : (qExpansion 1 F).coeff 1 = α := by
    rw [h, ite_eq_right hℓ.not_dvd_one, f.qExpansion_coeff_one, mul_one, add_zero]
  have hb₁ : (qExpansion 1 F).coeff ℓ = α * (qExpansion 1 f.toCuspForm).coeff ℓ + β := by
    simpa using h' 1
  have hαβ : ¬(α = 0 ∧ β = 0) := fun ⟨hα, hβ⟩ ↦ hF₀ <|
    CuspForm.qExpansion_injective one_pos (one_mem_strictPeriods_Gamma1_map ℓ) <|
      PowerSeries.ext fun n ↦ by simp [h n, hα, hβ, qExpansion_zero]
  rw [sq, h', hb₁, hb₀] at h₂
  rw [hb₁, hb₀] at h₁
  rw [pow_succ', sq, h', h', hb₁] at h₃
  rcases (Nat.dvd_prime hℓ).mp hM with rfl | hMℓ
  · have hf (m : ℕ) : (qExpansion 1 f.toCuspForm).coeff (ℓ * m) =
        (qExpansion 1 f.toCuspForm).coeff ℓ * (qExpansion 1 f.toCuspForm).coeff m -
          if ℓ ∣ m then (ℓ : ℂ) ^ (k - 1) * (qExpansion 1 f.toCuspForm).coeff (m / ℓ) else 0 := by
      rw [(heckeTCuspNat_eq_smul_iff_forall_qExpansion_coeff_prime_mul_ofUnitHom hℓ f.mem_charSpace
        _).mp (f.heckeTCuspNat_eq_qExpansion_coeff_smul hℓ) m, Subsingleton.elim (ℓ : ZMod 1) 1,
        map_one, one_mul]
    have hf₂ : (qExpansion 1 f.toCuspForm).coeff (ℓ * ℓ) =
        (qExpansion 1 f.toCuspForm).coeff ℓ ^ 2 - (ℓ : ℂ) ^ (k - 1) := by
      rw [hf, ite_eq_left dvd_rfl, Nat.div_self hℓ.pos, f.qExpansion_coeff_one, mul_one, sq]
    rw [hf₂] at h₂
    rw [hf (ℓ * ℓ), ite_eq_left (dvd_mul_right ℓ ℓ), Nat.mul_div_cancel_left ℓ hℓ.pos, hf₂] at h₃
    refine ⟨f, fun p hp ↦ ?_⟩
    by_cases hpℓ : p = ℓ
    · subst hpℓ
      by_contra hap
      have hsub : (qExpansion 1 f.toCuspForm).coeff p - a p ≠ 0 := sub_ne_zero.mpr hap
      have e₁ : α * (qExpansion 1 f.toCuspForm).coeff p + β = 0 :=
        mul_left_cancel₀ hsub (by linear_combination h₂)
      have e₂ : α * (p : ℂ) ^ (k - 1) = 0 :=
        mul_left_cancel₀ hsub (by
          linear_combination -h₃ + ((qExpansion 1 f.toCuspForm).coeff p - a p) *
            (qExpansion 1 f.toCuspForm).coeff p * e₁)
      have hα : α = 0 := (mul_eq_zero.mp e₂).resolve_right (zpow_ne_zero _ hℓ₀)
      exact hαβ ⟨hα, by simpa [hα] using e₁⟩
    · have hpℓ' : p.Coprime ℓ := (Nat.coprime_primes hp hℓ).mpr hpℓ
      rw [← hfa p hp hpℓ']
      exact f.qExpansion_coeff_eq_eigenvalue ⟨p, hp.pos⟩ (hpℓ'.coprime_dvd_right hM)
  · subst hMℓ
    have hβ₀ : β = 0 := hβ rfl
    have hα : α ≠ 0 := fun hα ↦ hαβ ⟨hα, hβ₀⟩
    have hf (m : ℕ) : (qExpansion 1 f.toCuspForm).coeff (M * m) =
        (qExpansion 1 f.toCuspForm).coeff M * (qExpansion 1 f.toCuspForm).coeff m :=
      (heckeUCuspNat_eq_smul_iff_forall_qExpansion_coeff_prime_mul k hℓ hM _).mp
        (f.heckeUCuspNat_eq_qExpansion_coeff_smul hℓ hM) m
    have hu : (qExpansion 1 f.toCuspForm).coeff M ^ 2 = (M : ℂ) ^ (k - 2) := by
      rw [f.qExpansion_coeff_prime_sq_of_isExactDivisor hℓ
        (Nat.isExactDivisor_self hℓ.ne_zero) (χ₀ := 1) (by
          rw [MonoidHom.one_comp, ← hχ, ZMod.unitsMap_self, MonoidHom.comp_id])]
      simp
    have e₁ : (qExpansion 1 f.toCuspForm).coeff M = a M - s :=
      mul_left_cancel₀ hα (by linear_combination h₁ - hβ₀)
    have e₂ : (M : ℂ) ^ (k - 1) = (qExpansion 1 f.toCuspForm).coeff M * s :=
      mul_left_cancel₀ hα (by
        rw [hf, hβ₀] at h₂
        linear_combination h₂ - α * (qExpansion 1 f.toCuspForm).coeff M * e₁)
    rw [hq] at e₂
    have e₃ : ((M : ℂ) ^ 2 - 1) * ((M : ℂ) ^ (k - 2)) ^ 2 = 0 := by
      linear_combination (M * (M : ℂ) ^ (k - 2) + (qExpansion 1 f.toCuspForm).coeff M * s) * e₂ +
        s ^ 2 * hu + (M : ℂ) ^ (k - 2) * hs
    have e₄ : (M : ℂ) ^ 2 = 1 := sub_eq_zero.mp <|
      (mul_eq_zero.mp e₃).resolve_right (pow_ne_zero 2 (zpow_ne_zero _ hℓ₀))
    have e₅ : M ^ 2 = 1 := mod_cast e₄
    exact absurd ((Nat.pow_eq_one.mp e₅).resolve_right two_ne_zero) hℓ.ne_one

end ModularForm
