import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Basic
import TauCeti.NumberTheory.ModularForms.DedekindEta.Power
import TauCeti.NumberTheory.ModularForms.SturmBound

/-!
# Modular forms on `Γ(2)`: `η¹²` and Sturm's bound

The principal congruence subgroup `Γ(2)` of `SL(2, ℤ)` has index 6 and contains `-1`, and its strict
period at `i∞` is 2, so the `q`-expansions of its forms are in `q₂ = e^{πiτ}`. The twelfth power
`η¹²` of Dedekind's eta function is a modular form of weight 6 on `Γ(2)`, as `η^{2k}` is invariant
under `Γ(N)` when `12 ∣ kN`. It vanishes nowhere on `ℍ`, and `η¹² ∣_6 σ = ε(σ)¹² η¹²` for every
`σ ∈ SL(2, ℤ)`, with `ε(σ) ≠ 0` and `η¹²(τ) ~ e^{πiτ}` at `i∞`, so `e^{-π Im(τ)} = O(η¹² ∣_6 σ)` at
every cusp. A form of weight `w` on `Γ(2)` whose `q₂`-expansion has order greater than Sturm's bound
`⌊6w / 12⌋ = ⌊w / 2⌋` is zero. Let `p` and `c` be forms of weight 2 on `Γ(2)` such that the
`q₂`-expansions of `p` and `p - c` have orders 0 and 1. The monomials `p^{w/2 - i} (p - c)^i` of
weight `w` have orders `i = 0, 1, …, w/2`, so subtracting multiples of them raises the order of a
form of even weight `w` past Sturm's bound, and the forms of odd weight vanish as `-1 ∈ Γ(2)`: the
monomials `p^a c^i` with `2a + 2i = w` span the forms of weight `w` on `Γ(2)`.

## Main definitions

* `ModularForm.etaTwelve`: `η¹²`, a modular form of weight 6 on `Γ(2)`.

## Main results

* `ModularForm.mem_span_pow_mul_pow_of_Gamma_two`: for such `p` and `c`, every form of weight `w` on
  `Γ(2)` is a combination of the monomials `p^a c^i` with `2a + 2i = w`.

## References

* J. Sturm, *On the congruence of modular forms*, in *Number theory (New York, 1984–1985)*, Lecture
  Notes in Mathematics 1240, Springer, 1987, 275–280.
-/

open Asymptotics CongruenceSubgroup Complex Filter Submodule UpperHalfPlane TauCeti ModularForm

open scoped MatrixGroups Real Topology

/-- `2` is a strict period of `Γ(2)` at `i∞`. -/
lemma two_mem_strictPeriods_Gamma_two :
    (2 : ℝ) ∈ (Gamma 2 : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by
  simp

namespace ModularForm

variable {k : ℤ} {L : ℂ}

/-- The twelfth power **`η¹²`** of Dedekind's eta function, a modular form of weight 6 on `Γ(2)`:
`η^{2k}` is invariant under `Γ(N)` when `12 ∣ kN`, and `η^{2k} = O(e^{-πk Im(τ)/6})` at `i∞`. -/
noncomputable def etaTwelve : ModularForm (Gamma 2) 6 where
  toFun τ := η τ ^ (2 * 6 : ℤ)
  slash_action_eq' γ hγ := by
    rcases hγ with ⟨γ, hγ, rfl⟩
    exact eta_zpow_two_mul_slash_of_mem_Gamma (by norm_num) hγ
  holo' := mdifferentiable_eta_zpow (2 * 6)
  bdd_at_cusps' hc := (OnePoint.isBoundedAt_iff_forall_SL2Z
    (hc.mono (Subgroup.map_le_range _ _))).mpr fun σ _ ↦ by
      rw [IsBoundedAtImInfty, BoundedAtFilter, eta_zpow_two_mul_slash]
      refine ((isBigO_eta_zpow_atImInfty (2 * 6)).trans <|
        isBigO_of_le _ fun τ ↦ ?_).const_smul_left _
      rw [Pi.one_apply, norm_one, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
      push_cast
      nlinarith [τ.im_pos, Real.pi_pos]

/-- The value `η(τ)¹²` of `η¹²` at `τ`. -/
@[simp]
lemma etaTwelve_apply (τ : ℍ) : etaTwelve τ = η τ ^ 12 :=
  zpow_ofNat _ 12

/-- `η¹²` vanishes nowhere on `ℍ`. -/
lemma etaTwelve_apply_ne_zero (τ : ℍ) : etaTwelve τ ≠ 0 :=
  zpow_ne_zero _ (eta_ne_zero τ.im_pos)

/-- `e^{-π Im(τ)} = O(η¹² ∣_6 σ)` at `i∞` for every `σ ∈ SL(2, ℤ)`, as `η¹² ∣_6 σ = ε(σ)¹² η¹²` with
`ε(σ) ≠ 0` and `η¹²(τ) / e^{πiτ} → 1`. -/
lemma isBigO_etaTwelve_slash (σ : SL(2, ℤ)) :
    (fun τ : ℍ ↦ rexp (-π * τ.im)) =O[atImInfty] (⇑etaTwelve ∣[(6 : ℤ)] σ) := by
  have h : Tendsto (fun τ : ℍ ↦ η τ ^ (2 * 6 : ℤ) / cexp (π * I * τ)) atImInfty (𝓝 1) :=
    (((tendsto_eta_div_exp.comp tendsto_coe_atImInfty).pow 12).congr fun τ ↦ by
      rw [Function.comp_apply, div_pow, ← Complex.exp_natCast_mul]
      push_cast
      congr 2
      ring1).mono_right (by norm_num)
  have hσ :
      ⇑etaTwelve ∣[(6 : ℤ)] σ = fun τ : ℍ ↦ etaMultiplier σ ^ (2 * 6 : ℤ) * η τ ^ (2 * 6 : ℤ) :=
    eta_zpow_two_mul_slash 6 σ
  have h₁ : (fun τ : ℍ ↦ rexp (-π * τ.im)) =O[atImInfty] fun τ : ℍ ↦ cexp (π * I * τ) :=
    isBigO_of_le _ fun τ ↦ le_of_eq <| by
      simp [Complex.norm_exp]
  rw [hσ]
  exact (isBigO_const_mul_right_iff (zpow_ne_zero _ (etaMultiplier_ne_zero σ))).mpr
    (h₁.trans (isTheta_of_div_tendsto_nhds_ne_zero h one_ne_zero).isBigO)

/-- If `f → L ≠ 0` at `i∞`, the `q₂`-expansion of a form `f` on `Γ(2)` has order 0. -/
lemma qExpansion_order_eq_zero_of_tendsto_of_Gamma_two {f : ModularForm (Gamma 2) k}
    (hf : Tendsto f atImInfty (𝓝 L)) (hL : L ≠ 0) : (qExpansion 2 f).order = 0 :=
  PowerSeries.order_eq_nat.mpr ⟨by rwa [qExpansion_coeff_zero two_pos
    (ModularFormClass.analyticAt_cuspFunction_zero f two_pos two_mem_strictPeriods_Gamma_two)
    (SlashInvariantFormClass.periodic_comp_ofComplex f two_mem_strictPeriods_Gamma_two),
    valueAtInfty, hf.limUnder_eq], by simp⟩

/-- If `f(τ) / e^{πiτ} → L ≠ 0` at `i∞`, the `q₂`-expansion of a form `f` on `Γ(2)` has order 1. -/
lemma qExpansion_order_eq_one_of_tendsto_of_Gamma_two {f : ModularForm (Gamma 2) k}
    (hf : Tendsto (fun τ : ℍ ↦ f τ / cexp (π * I * τ)) atImInfty (𝓝 L)) (hL : L ≠ 0) :
    (qExpansion 2 f).order = 1 := by
  have h2 : (2 : ℝ) ∈ (Gamma 2 : Subgroup (GL (Fin 2) ℝ)).strictPeriods :=
    two_mem_strictPeriods_Gamma_two
  have hq (τ : ℍ) : Function.Periodic.qParam 2 τ = cexp (π * I * τ) := by
    rw [Function.Periodic.qParam]
    congr 1
    push_cast
    ring1
  have hF : AnalyticAt ℂ (cuspFunction 2 f) 0 :=
    ModularFormClass.analyticAt_cuspFunction_zero f two_pos h2
  have hf₀ : Tendsto f atImInfty (𝓝 0) :=
    mul_zero L ▸ (hf.mul (qParam_tendsto_atImInfty two_pos)).congr fun τ ↦ by
      rw [hq, div_mul_cancel₀ _ (exp_ne_zero _)]
  have h0 : cuspFunction 2 f 0 = 0 := by
    rw [cuspFunction_apply_zero two_pos hF (SlashInvariantFormClass.periodic_comp_ofComplex f h2),
      valueAtInfty, hf₀.limUnder_eq]
  have hd :
      Tendsto (fun τ : ℍ ↦ f τ / cexp (π * I * τ)) atImInfty (𝓝 (deriv (cuspFunction 2 f) 0)) :=
    (hF.differentiableAt.hasDerivAt.tendsto_slope_zero.comp
      ((Function.Periodic.qParam_tendsto two_pos).comp tendsto_coe_atImInfty)).congr fun τ ↦ by
        simp only [Function.comp_apply, zero_add, h0, sub_zero,
          SlashInvariantFormClass.eq_cuspFunction f τ h2 two_ne_zero]
        rw [hq, smul_eq_mul, inv_mul_eq_div]
  refine PowerSeries.order_eq_nat.mpr ⟨?_, fun _ hi ↦ ?_⟩
  · simpa [qExpansion_coeff, tendsto_nhds_unique hd hf] using hL
  · simpa [Nat.lt_one_iff.mp hi, qExpansion_coeff] using h0

/-- **The forms on `Γ(2)` are polynomials in two forms of weight 2**: if the `q₂`-expansions of `p`
and `p - c` have orders 0 and 1, every form `f` of weight `w` on `Γ(2)` is a combination of the
monomials `p^a c^i` with `2a + 2i = w`, by Sturm's bound `⌊w / 2⌋` on `Γ(2)`. -/
lemma mem_span_pow_mul_pow_of_Gamma_two (p c : ModularForm (Gamma 2) 2)
    (hp : (qExpansion 2 p).order = 0) (hpc : (qExpansion 2 ⇑(p - c)).order = 1) (w : ℕ)
    (f : ModularForm (Gamma 2) w) :
    ⇑f ∈ span ℂ {h | ∃ a i, 2 * a + 2 * i = w ∧ h = ⇑p ^ a * ⇑c ^ i} := by
  rcases Nat.even_or_odd' w with ⟨w, rfl | rfl⟩
  swap
  · rw [eq_zero_of_neg_one_mem (Γ := Gamma 2)
      ⟨-1, neg_one_mem_Gamma_iff.mpr dvd_rfl, by ext; simp⟩ (by simp) f]
    exact zero_mem _
  let S : Submodule ℂ (ℍ → ℂ) := span ℂ {h | ∃ a i, 2 * a + 2 * i = 2 * w ∧ h = ⇑p ^ a * ⇑c ^ i}
  have h2 : (2 : ℝ) ∈ (Gamma 2 : Subgroup (GL (Fin 2) ℝ)).strictPeriods :=
    two_mem_strictPeriods_Gamma_two
  have hS (a j n : ℕ) (h : a + j + n = w) : ⇑p ^ a * ⇑c ^ j * (⇑p - ⇑c) ^ n ∈ S := by
    induction n generalizing a j with
    | zero => exact subset_span ⟨a, j, by omega, by rw [pow_zero, mul_one]⟩
    | succ n ih =>
      rw [show ⇑p ^ a * ⇑c ^ j * (⇑p - ⇑c) ^ (n + 1) = ⇑p ^ (a + 1) * ⇑c ^ j * (⇑p - ⇑c) ^ n -
        ⇑p ^ a * ⇑c ^ (j + 1) * (⇑p - ⇑c) ^ n by ring1]
      exact sub_mem (ih _ _ (by omega)) (ih _ _ (by omega))
  have H (n : ℕ) (hn : n ≤ w + 1) :
      ∃ g : ModularForm (Gamma 2) ↑(2 * w), ⇑g ∈ S ∧ (n : ℕ∞) ≤ (qExpansion 2 ⇑(f - g)).order := by
    induction n with
    | zero => exact ⟨0, zero_mem _, by simp⟩
    | succ n ih =>
      rcases ih (by omega) with ⟨g, hg, hfg⟩
      let m : ModularForm (Gamma 2) ↑(2 * w) :=
        ((p.pow (w - n)).mul ((p - c).pow n)).mcast (by push_cast; omega)
      have hm : (qExpansion 2 m).order = n := by
        rw [ModularForm.qExpansion_mcast, ModularForm.qExpansion_mul two_pos h2,
          ModularForm.qExpansion_pow two_pos h2, ModularForm.qExpansion_pow two_pos h2,
          PowerSeries.order_mul, PowerSeries.order_pow, PowerSeries.order_pow, hp, hpc]
        simp
      rcases PowerSeries.order_eq_nat.mp hm with ⟨hm0, hm⟩
      refine ⟨g + ((qExpansion 2 ⇑(f - g)).coeff n / (qExpansion 2 m).coeff n) • m,
        add_mem hg (smul_mem _ _ ?_), PowerSeries.nat_le_order _ _ fun i hi ↦ ?_⟩
      · simpa [m] using hS (w - n) 0 n (by omega)
      rw [sub_add_eq_sub_sub, FunLike.coe_sub, ModularForm.qExpansion_sub two_pos h2,
        FunLike.coe_smul, ModularForm.qExpansion_smul two_pos h2, map_sub,
        PowerSeries.coeff_smul, smul_eq_mul]
      rcases (Nat.lt_succ_iff.mp hi).lt_or_eq with hi | rfl
      · rw [PowerSeries.coeff_of_lt_order i ((Nat.cast_lt.mpr hi).trans_le hfg), hm i hi,
          mul_zero, sub_zero]
      · rw [div_mul_cancel₀ _ hm0, sub_self]
  rcases H _ le_rfl with ⟨g, hg, hfg⟩
  have h : f - g = 0 := sturm_bound_finiteIndex_SL2Z _ <| by
    rw [index_Gamma_two, strictWidthInfty_Gamma]
    exact hfg.trans_lt' (by norm_cast; omega)
  exact sub_eq_zero.mp h ▸ hg

end ModularForm
