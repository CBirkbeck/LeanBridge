import TauCeti.NumberTheory.ModularForms.DedekindEta.Quotient

/-!
# Eta quotients at the cusps

Let `f = ∏_{δ ∣ N} η(δ τ)^{r_δ}` be an eta quotient (`TauCeti.ModularForm.etaQuotient`) with
`∑_δ r_δ = 2k`, and let `σ = (a, b; c, d) ∈ SL(2, ℤ)`. As `Im τ → ∞`, `(f ∣_k σ)(τ) / e^{2πi L τ}`
tends to a nonzero constant, where `L = ∑_{δ ∣ N} gcd(δ, c)² r_δ / (24 δ)` is the order of `f` at
the cusp `σ ∞` (`TauCeti.ModularForm.etaQuotientOrder`). Hence `e^{-2π L Im τ} = O(f ∣_k σ)` at
`i∞`, the bound below that division by a power of `f` needs (`ModularForm.divPow`). The order
depends on `c` only through `gcd(N, c)`, so for the eta quotients `(η(τ) η(2τ))^8`, `(η(τ) η(3τ))^6`
and `η(τ)^4 η(2τ)^2 η(4τ)^4` of levels `N = 2, 3, 4` a computation at the divisors of `N` shows that
it is `gcd(N, c) / N`.

## Main results

* `ModularForm.isBigO_etaQuotient_slash`: `e^{-2π L Im τ} = O(f ∣_k σ)` at `i∞`.
-/

open Asymptotics Complex UpperHalfPlane TauCeti ModularForm

open scoped MatrixGroups Real

namespace ModularForm

variable {N : ℕ} {r : ℕ → ℤ} {k : ℤ} (c : ℤ)

/-- **An eta quotient at a cusp is bounded below by its order**: if `∑_δ r_δ = 2k`, then
`e^{-2π L Im τ} = O(f ∣_k σ)` at `i∞`, where `f = etaQuotient N r` and `L` is its order at the cusp
`σ ∞`. -/
lemma isBigO_etaQuotient_slash (hk : ∑ δ ∈ N.divisors, r δ = 2 * k) (σ : SL(2, ℤ)) :
    (fun τ : ℍ ↦ rexp (-2 * π * etaQuotientOrder N r (σ 1 0) * τ.im)) =O[atImInfty]
      ((fun τ : ℍ ↦ etaQuotient N r τ) ∣[k] σ) := by
  rcases exists_tendsto_etaQuotient_smul_div N r σ with ⟨_, hC, hT⟩
  have h : ((fun τ : ℍ ↦ etaQuotient N r τ) ∣[k] σ) = fun τ : ℍ ↦
      etaQuotient N r (σ • τ : ℍ) / sqrt ((σ 1 0 : ℂ) * τ + σ 1 1) ^ ∑ δ ∈ N.divisors, r δ := by
    ext τ
    rw [SL_slash_apply, hk, zpow_mul, zpow_ofNat, sq_sqrt, zpow_neg, div_eq_mul_inv]
    simp [denom]
  rw [h]
  refine (isBigO_of_le _ fun τ ↦ le_of_eq ?_).trans
    (isTheta_of_div_tendsto_nhds_ne_zero (hT.congr fun τ ↦ by rw [div_div]) hC).isBigO
  simp [norm_exp]

/-- At level `2`, the eta quotient `(η(τ) η(2τ))^8` has order `gcd(2, c) / 2` at a cusp with
denominator `c`. -/
lemma etaQuotientOrder_two (h₁ : r 1 = 8) (h₂ : r 2 = 8) :
    etaQuotientOrder 2 r c = Nat.gcd 2 c.natAbs / 2 := by
  rw [← etaQuotientOrder_gcd, etaQuotientOrder_def, Int.natAbs_natCast, Nat.prime_two.divisors]
  rcases (Nat.dvd_prime Nat.prime_two).mp (Nat.gcd_dvd_left 2 c.natAbs) with h | h <;>
    norm_num [h, h₁, h₂]

/-- At level `3`, the eta quotient `(η(τ) η(3τ))^6` has order `gcd(3, c) / 3` at a cusp with
denominator `c`. -/
lemma etaQuotientOrder_three (h₁ : r 1 = 6) (h₃ : r 3 = 6) :
    etaQuotientOrder 3 r c = Nat.gcd 3 c.natAbs / 3 := by
  rw [← etaQuotientOrder_gcd, etaQuotientOrder_def, Int.natAbs_natCast, Nat.prime_three.divisors]
  rcases (Nat.dvd_prime Nat.prime_three).mp (Nat.gcd_dvd_left 3 c.natAbs) with h | h <;>
    norm_num [h, h₁, h₃]

/-- At level `4`, the eta quotient `η(τ)^4 η(2τ)^2 η(4τ)^4` has order `gcd(4, c) / 4` at a cusp with
denominator `c`. -/
lemma etaQuotientOrder_four (h₁ : r 1 = 4) (h₂ : r 2 = 2) (h₄ : r 4 = 4) :
    etaQuotientOrder 4 r c = Nat.gcd 4 c.natAbs / 4 := by
  rw [← etaQuotientOrder_gcd, etaQuotientOrder_def, Int.natAbs_natCast,
    (by rfl : Nat.divisors 4 = {1, 2, 4})]
  have h : Nat.gcd 4 c.natAbs ∈ ({1, 2, 4} : Finset ℕ) :=
    Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left 4 c.natAbs, four_ne_zero⟩
  rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with h | h | h <;> norm_num [h, h₁, h₂, h₄]

end ModularForm
