import LeanBridge.ForMathlib.NumberTheory.ModularForms.EtaQuotientCusp
import LeanBridge.ForMathlib.NumberTheory.ModularForms.Gamma0Generators

/-!
# The eta quotients `η(τ)⁶ η(3τ)⁶` and `η(τ)⁴ η(2τ)² η(4τ)⁴` on `Γ₁(3)` and `Γ₁(4)`

An eta quotient `f = ∏_{δ ∣ N} η(δ τ)^{r_δ}` (`TauCeti.ModularForm.etaQuotient`) with `∑_δ r_δ = 2k`
transforms under `Γ₀(N)` in weight `k` by a multiplier, which is `1` at the generator of the
stabilizer of a cusp exactly when the width of the cusp times the order of `f` there is an integer.
For `N = 3, 4` the generators `T` and `(1, 0; -N, 1)` of the stabilizers of the cusps `∞` and `0`,
of widths `1` and `N`, generate `Γ₁(N)` (`CongruenceSubgroup.Gamma1_eq_closure`). So `f` is a
modular form on `Γ₁(N)` when its orders at `∞` and `0` times `1` and `N` are integers and its orders
at all cusps are nonnegative. The eta quotients `η(τ)⁶ η(3τ)⁶` of weight `6` and
`η(τ)⁴ η(2τ)² η(4τ)⁴` of weight `5` have the order `gcd(N, c) / N` at a cusp `a / c`, which is `1`
at `∞` and `1 / N` at `0`, so they are modular forms on `Γ₁(3)` and `Γ₁(4)` (the second one not on
`Γ₀(4)`, as its weight is odd). They vanish nowhere on `ℍ`, and
`e^{-2π gcd(N, c) Im τ / N} = O(f ∣_k σ)` at `i∞` for `σ = (a, b; c, d)`, written with the natural
number `N / gcd(N, c)`, which is the cusp period `SiegelUpperHalfSpace.Ibukiyama.cuspPeriod N σ`.

## Main definitions

* `ModularForm.etaQuotientGamma1`: an eta quotient of level `3` or `4` with such orders, as a
  modular form on `Γ₁(N)`.
* `ModularForm.etaQuotientLevelThree`: `η(τ)⁶ η(3τ)⁶`, of weight `6` on `Γ₁(3)`.
* `ModularForm.etaQuotientLevelFour`: `η(τ)⁴ η(2τ)² η(4τ)⁴`, of weight `5` on `Γ₁(4)`.

## Main results

* `ModularForm.isBigO_etaQuotientLevelThree_slash`, `ModularForm.isBigO_etaQuotientLevelFour_slash`:
  `e^{-2π gcd(N, c) Im τ / N} = O(f ∣_k σ)` at `i∞`.
-/

open CongruenceSubgroup Matrix SpecialLinearGroup ModularGroup UpperHalfPlane TauCeti ModularForm

open scoped MatrixGroups Real

namespace ModularForm

variable {N : ℕ} {r : ℕ → ℤ} {k : ℤ}

/-- An eta quotient of weight `k` is invariant under the generator of the stabilizer of the cusp
`σ ∞` in `Γ₀(N)` if the width times the order of the eta quotient there is an integer. -/
lemma etaQuotient_slash_cuspGeneratorGamma0 (hk : ∑ δ ∈ N.divisors, r δ = 2 * k) {σ : SL(2, ℤ)}
    (hσ : ∃ n : ℤ, (cuspWidthGamma0 N σ : ℚ) * etaQuotientOrder N r (σ 1 0) = n) :
    (fun τ : ℍ ↦ etaQuotient N r τ) ∣[k] (cuspGeneratorGamma0 N σ : SL(2, ℤ)) =
      fun τ : ℍ ↦ etaQuotient N r τ := by
  rw [etaQuotient_slash N r hk, (etaQuotientMultiplier_cuspGeneratorGamma0_eq_one_iff N r
    ⟨k, by rw [hk, two_mul]⟩ σ).mpr hσ, one_smul]

variable (N) [NeZero N] in
private lemma coe_cuspGeneratorGamma0_one : (cuspGeneratorGamma0 N 1 : SL(2, ℤ)) = T := by
  simp

variable (N) in
private lemma coe_cuspGeneratorGamma0_S :
    (cuspGeneratorGamma0 N S : SL(2, ℤ)) = lowerUnipotent (-N) := by
  ext i j
  rw [coe_cuspGeneratorGamma0_matrix, coe_lowerUnipotent, cuspWidthGamma0_def]
  fin_cases i <;> fin_cases j <;> simp

/-- An eta quotient of level `N = 3, 4` and weight `k` as a modular form on `Γ₁(N)`, if its orders
at the cusps are nonnegative and its orders at `∞` and `0` times the widths `1` and `N` of these
cusps are integers. These two conditions at `∞` and `0` are the hypotheses `24 ∣ ∑_δ δ r_δ` and
`24 ∣ ∑_δ (N / δ) r_δ` of `TauCeti.ModularForm.etaQuotientModularForm`, of which this is the case
`N = 3, 4`, proved from the generators of `Γ₁(N)`. -/
noncomputable def etaQuotientGamma1 (h₃ : 3 ≤ N) (h₄ : N ≤ 4) (hk : ∑ δ ∈ N.divisors, r δ = 2 * k)
    (hinf : ∃ n : ℤ, etaQuotientOrder N r 0 = n) (hzero : ∃ n : ℤ, N * etaQuotientOrder N r 1 = n)
    (hord : ∀ c, 0 ≤ etaQuotientOrder N r c) : ModularForm (Gamma1 N) k where
  toFun τ := etaQuotient N r τ
  slash_action_eq' :=
    have : NeZero N := ⟨by omega⟩
    slash_eq_self_of_mem_Gamma1 h₃ h₄
      (coe_cuspGeneratorGamma0_one N ▸ etaQuotient_slash_cuspGeneratorGamma0 hk
        (by simpa using hinf))
      (coe_cuspGeneratorGamma0_S N ▸ etaQuotient_slash_cuspGeneratorGamma0 hk
        (by simpa [cuspWidthGamma0_def] using hzero))
  holo' := mdifferentiable_etaQuotient N r
  bdd_at_cusps' hc :=
    (OnePoint.isBoundedAt_iff_forall_SL2Z (hc.mono (Subgroup.map_le_range _ _))).mpr fun γ _ ↦
      (isBoundedAtImInfty_etaQuotient_slash_iff N r hk γ).mpr (hord _)

/-- The eta quotient `η(τ)⁶ η(3τ)⁶`, a modular form of weight `6` on `Γ₁(3)`. -/
noncomputable def etaQuotientLevelThree : ModularForm (Gamma1 3) 6 :=
  etaQuotientGamma1 (r := fun _ ↦ 6) le_rfl (by norm_num) rfl
    ⟨1, by rw [etaQuotientOrder_three 0 ?_ ?_] <;> norm_num⟩
    ⟨1, by rw [etaQuotientOrder_three 1 ?_ ?_] <;> norm_num⟩
    fun c ↦ by rw [etaQuotientOrder_three c ?_ ?_] <;> first | positivity | rfl

/-- The function underlying `etaQuotientLevelThree` is `η(τ)⁶ η(3τ)⁶`. -/
@[simp]
lemma coe_etaQuotientLevelThree :
    ⇑etaQuotientLevelThree = fun τ : ℍ ↦ etaQuotient 3 (fun _ ↦ 6) τ :=
  rfl

/-- The eta quotient `η(τ)⁶ η(3τ)⁶` vanishes nowhere on `ℍ`. -/
lemma etaQuotientLevelThree_apply_ne_zero (τ : ℍ) : etaQuotientLevelThree τ ≠ 0 :=
  etaQuotient_ne_zero 3 _ τ.im_pos

/-- **`η(τ)⁶ η(3τ)⁶` is bounded below at the cusp `σ ∞` by its order `gcd(3, c) / 3`**:
`e^{-2π gcd(3, c) Im τ / 3} = O(f ∣_6 σ)` at `i∞` for `σ = (a, b; c, d)`, written with the natural
number `3 / gcd(3, c)`. -/
lemma isBigO_etaQuotientLevelThree_slash (σ : SL(2, ℤ)) :
    (fun τ : ℍ ↦ rexp (-2 * π * τ.im / (3 / Nat.gcd 3 (σ 1 0).natAbs : ℕ))) =O[atImInfty]
      (⇑etaQuotientLevelThree ∣[(6 : ℤ)] σ) := by
  refine (isBigO_etaQuotient_slash rfl σ).congr_left fun τ ↦ ?_
  rw [etaQuotientOrder_three _ ?_ ?_, Nat.cast_div (Nat.gcd_dvd_left 3 _) (by positivity),
    div_div_eq_mul_div]
  · congr 1
    push_cast
    ring1
  all_goals rfl

/-- The eta quotient `η(τ)⁴ η(2τ)² η(4τ)⁴`, a modular form of weight `5` on `Γ₁(4)`. -/
noncomputable def etaQuotientLevelFour : ModularForm (Gamma1 4) 5 :=
  etaQuotientGamma1 (r := fun δ ↦ if δ = 2 then 2 else 4) (by norm_num) le_rfl rfl
    ⟨1, by rw [etaQuotientOrder_four 0 ?_ ?_ ?_] <;> norm_num⟩
    ⟨1, by rw [etaQuotientOrder_four 1 ?_ ?_ ?_] <;> norm_num⟩
    fun c ↦ by rw [etaQuotientOrder_four c ?_ ?_ ?_] <;> first | positivity | rfl

/-- The function underlying `etaQuotientLevelFour` is `η(τ)⁴ η(2τ)² η(4τ)⁴`. -/
@[simp]
lemma coe_etaQuotientLevelFour :
    ⇑etaQuotientLevelFour = fun τ : ℍ ↦ etaQuotient 4 (fun δ ↦ if δ = 2 then 2 else 4) τ :=
  rfl

/-- The eta quotient `η(τ)⁴ η(2τ)² η(4τ)⁴` vanishes nowhere on `ℍ`. -/
lemma etaQuotientLevelFour_apply_ne_zero (τ : ℍ) : etaQuotientLevelFour τ ≠ 0 :=
  etaQuotient_ne_zero 4 _ τ.im_pos

/-- **`η(τ)⁴ η(2τ)² η(4τ)⁴` is bounded below at the cusp `σ ∞` by its order `gcd(4, c) / 4`**:
`e^{-2π gcd(4, c) Im τ / 4} = O(f ∣_5 σ)` at `i∞` for `σ = (a, b; c, d)`, written with the natural
number `4 / gcd(4, c)`. At the cusp `1 / 2` the order is `1 / 2`. -/
lemma isBigO_etaQuotientLevelFour_slash (σ : SL(2, ℤ)) :
    (fun τ : ℍ ↦ rexp (-2 * π * τ.im / (4 / Nat.gcd 4 (σ 1 0).natAbs : ℕ))) =O[atImInfty]
      (⇑etaQuotientLevelFour ∣[(5 : ℤ)] σ) := by
  refine (isBigO_etaQuotient_slash rfl σ).congr_left fun τ ↦ ?_
  rw [etaQuotientOrder_four _ ?_ ?_ ?_, Nat.cast_div (Nat.gcd_dvd_left 4 _) (by positivity),
    div_div_eq_mul_div]
  · congr 1
    push_cast
    ring1
  all_goals rfl

end ModularForm
