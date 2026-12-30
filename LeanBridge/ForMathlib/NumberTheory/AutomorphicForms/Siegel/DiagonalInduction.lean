import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Siegel.DegreeTwoCuspBound
import LeanBridge.ForMathlib.NumberTheory.ModularForms.NonvanishingDivision
import LeanBridge.ForMathlib.NumberTheory.ModularForms.SymmetricTensors
import TauCeti.NumberTheory.ModularForms.SturmBound

/-!
# The induction along the diagonal for Siegel modular forms of degree 2 on `Γ₀(N)`

Aoki and Ibukiyama find the rings of Siegel modular forms of degree 2 on `Γ₀(N)` for `N = 2, 3, 4`
by an induction on the order of vanishing along the diagonal `z = 0`. This file does the induction
for every level, from elliptic data on `Γ₁(N)` (`SiegelUpperHalfSpace.Ibukiyama.DiagonalData`):
functions `p` and `c` of weights `wp` and `wc = wp e` whose monomials of weight `w` span the modular
forms of weight `w` on `Γ₁(N)`, and a nowhere vanishing modular form `D` of weight `wG + 2` on
`Γ₁(N)` with `e^{-2π Im(τ)/λ} = O(D ∣ σ)` at the cusp `σ∞`, `λ = N / gcd(N, c)`.

Let `F` be a form of weight `k` on `Γ₀(N)` with a character `ψ` through `det D (mod N)` whose Taylor
coefficients `f_i` along the diagonal vanish for `i < ν`. By the cusp bound
(`SiegelUpperHalfSpace.Ibukiyama.isBigO_taylorCoeff_slash`), `f_ν(τ, ·)` is `D ^ m` times a modular
form on `Γ₁(N)`, `m = ⌈ν/2⌉`, or `m = ⌊ν/2⌋ + 2` if `ψ(R) (-1)^k = -1`; this form is symmetric or
antisymmetric in `(τ, ω)`, so it is a polynomial in `u = p ⊗ p`, `v = c ⊗ c` and
`s = p ^ e ⊗ c + c ⊗ p ^ e`, times `t = p ^ e ⊗ c - c ⊗ p ^ e` in the antisymmetric case
(`ModularForm.exists_isWeightedHomogeneous_forall_apply_eq_aeval_of_symm`). Given Siegel forms `U`,
`V`, `S` restricting to `u`, `v`, `s`, a form `G` of weight `wG` with `f₂(G) = a D ⊗ D` and a form
`χ` of weight `2 (wG + 2) + wc - 1` and odd type with `f₁(χ) = b (D ⊗ D)² t` (`a, b ≠ 0`),
subtracting `G ^ j P(U, V, S)` or `χ G ^ j P(U, V, S)` raises the order of vanishing, and a form
vanishing to an order `2j` with `k < j wG` is zero
(`SiegelUpperHalfSpace.Ibukiyama.DiagonalData.Generators`). The forms of even type are taken in
spaces `M k`, those of odd type in spaces `M' k` with `M m M' n ⊆ M' (m + n)`: at levels 3 and 4,
the characters `ψ_N ^ k` and `ψ_N ^ (k + 1)` of weight `k`.

## Main results

* `SiegelUpperHalfSpace.Ibukiyama.DiagonalData.exists_taylorCoeff_eq_of_even`: for `ψ(R) (-1)^k = 1`
  and `f_i = 0` for `i < 2j`, `f_{2j} = (D ⊗ D) ^ j P(u, v, s)` with `P` of weight `k - j wG`.
* `SiegelUpperHalfSpace.Ibukiyama.DiagonalData.exists_taylorCoeff_eq_of_odd`: for `ψ(R) (-1)^k = -1`
  and `f_i = 0` for `i < 2j + 1`, `f_{2j + 1} = (D ⊗ D) ^ (j + 2) t P(u, v, s)` with `P` of weight
  `k + 2j + 1 - (j + 2) (wG + 2) - wc`.
* `SiegelUpperHalfSpace.Ibukiyama.DiagonalData.Generators.exists_eq_pow_mul_of_even`: a form in
  `M k` of even type with `f_i = 0` for `i < 2j` is `G ^ j` times a polynomial in `U`, `V`, `S`,
  `G`.
* `SiegelUpperHalfSpace.Ibukiyama.DiagonalData.Generators.exists_eq_mul_pow_mul_of_odd`: a form in
  `M' k` of odd type with `f_i = 0` for `i < 2j + 1` is `χ G ^ j` times a polynomial in `U`, `V`,
  `S`, `G`.
-/

open CongruenceSubgroup ModularForm MvPolynomial Real Submodule UpperHalfPlane

open scoped MatrixGroups

namespace SiegelUpperHalfSpace.Ibukiyama

variable {N : ℕ} {k m : ℤ} {i j n q ν : ℕ} {ψ : gamma0 N →* ℂˣ}
  {b F G H χ : SiegelUpperHalfSpace (Fin 2) → ℂ} {τ ω : ℍ} {P : MvPolynomial (Fin 3) ℂ}

/-- The factor `g` of a leading Taylor coefficient `f_ν = g ⊗ g` as a modular form of weight `k + ν`
on `Γ₁(N)`: the leading form at `τ₀` divided by `g(τ₀)`. -/
noncomputable def pureFactor [NeZero N] (hψ : IsDetModCharacter ψ)
    (hF : F ∈ modularForms (TauCeti.detPowerRep ℂ 2 k) (gamma0 N) ψ)
    (hν : ∀ i < ν, ∀ τ ω, taylorCoeff F i τ ω = 0) (g : ℍ → ℂ) (τ₀ : ℍ) :
    ModularForm (Gamma1 N) (k + ν) :=
  (g τ₀)⁻¹ • leadingFormGamma1 hψ hF hν τ₀

/-- The factor of `f_ν = g ⊗ g` at a point `τ₀` with `g(τ₀) ≠ 0` is `g`. -/
lemma coe_pureFactor [NeZero N] (hψ : IsDetModCharacter ψ)
    (hF : F ∈ modularForms (TauCeti.detPowerRep ℂ 2 k) (gamma0 N) ψ)
    (hν : ∀ i < ν, ∀ τ ω, taylorCoeff F i τ ω = 0) {g : ℍ → ℂ}
    (hg : ∀ τ ω, taylorCoeff F ν τ ω = g τ * g ω) {τ₀ : ℍ} (hτ₀ : g τ₀ ≠ 0) :
    ⇑(pureFactor hψ hF hν g τ₀) = g :=
  funext fun ω ↦ by simp [pureFactor, hg, hτ₀]

/-- A form `F` on `Γ₀(N)` that is `g(τ)g(ω)` on the diagonal, with `g ≠ 0`, makes `g` a modular form
of the same weight on `Γ₁(N)`. -/
lemma exists_coe_eq [NeZero N] (hψ : IsDetModCharacter ψ)
    (hF : F ∈ modularForms (TauCeti.detPowerRep ℂ 2 k) (gamma0 N) ψ) {g : ℍ → ℂ}
    (hg : ∀ τ ω, taylorCoeff F 0 τ ω = g τ * g ω) (h : g ≠ 0) :
    ∃ f : ModularForm (Gamma1 N) k, ⇑f = g :=
  (Function.ne_iff.mp h).elim fun τ₀ hτ₀ ↦
    ⟨(pureFactor hψ hF (ν := 0) nofun g τ₀).mcast (by simp), coe_pureFactor hψ hF _ hg hτ₀⟩

/-- The elliptic data of the induction along the diagonal at level `N`: functions `p` and `c` on `ℍ`
of weights `wp` and `wc = wp e` whose monomials of weight `w` span the modular forms of weight `w`
on `Γ₁(N)`, and a modular form `D` of weight `wG + 2` on `Γ₁(N)` that vanishes nowhere on `ℍ` with
`e^{-2π Im(τ)/λ} = O(D ∣ σ)` at the cusp `σ∞`, `λ = N / gcd(N, c)`. -/
structure DiagonalData (N : ℕ) where
  /-- The weight of `p`. -/
  wp : ℕ
  /-- The weight of `c`. -/
  wc : ℕ
  /-- The ratio of the weights of `c` and `p`. -/
  e : ℕ
  /-- The weight of the form that starts the induction; `D` has weight `wG + 2`. -/
  wG : ℕ
  /-- The first function. -/
  p : ℍ → ℂ
  /-- The second function. -/
  c : ℍ → ℂ
  /-- The nowhere vanishing form. -/
  D : ModularForm (Gamma1 N) (wG + 2 : ℕ)
  wp_pos : 0 < wp
  e_pos : 0 < e
  wG_pos : 0 < wG
  wc_eq : wc = wp * e
  mem_span (w : ℕ) (f : ModularForm (Gamma1 N) w) :
    ⇑f ∈ span ℂ {h | ∃ a i, wp * a + wc * i = w ∧ h = p ^ a * c ^ i}
  D_ne_zero (τ : ℍ) : D τ ≠ 0
  isBigO_D (σ : SL(2, ℤ)) :
    (fun τ : ℍ ↦ rexp (-2 * π * τ.im / cuspPeriod N σ)) =O[atImInfty] (⇑D ∣[((wG + 2 : ℕ) : ℤ)] σ)

namespace DiagonalData

variable (d : DiagonalData N)

/-- The symmetric functions `(p ⊗ p, c ⊗ c, p ^ e ⊗ c + c ⊗ p ^ e)` at `(τ, ω)`. -/
def diag (τ ω : ℍ) : Fin 3 → ℂ :=
  ![d.p τ * d.p ω, d.c τ * d.c ω, d.p τ ^ d.e * d.c ω + d.c τ * d.p ω ^ d.e]

/-- The antisymmetric function `p ^ e ⊗ c - c ⊗ p ^ e` at `(τ, ω)`. -/
def anti (τ ω : ℍ) : ℂ :=
  d.p τ ^ d.e * d.c ω - d.c τ * d.p ω ^ d.e

/-- `f = O(e^{-2π n Im/l})` and `e^{-2π Im/l} = O(g)` give `f = O(g ^ n)`. -/
private lemma isBigO_pow {f g : ℍ → ℂ} {l : ℝ}
    (hf : f =O[atImInfty] fun ω ↦ rexp (-2 * π * n * ω.im / l))
    (hg : (fun ω : ℍ ↦ rexp (-2 * π * ω.im / l)) =O[atImInfty] g) :
    f =O[atImInfty] fun ω ↦ g ω ^ n :=
  hf.trans <| (hg.pow n).congr_left fun ω ↦ by
    rw [← Real.exp_natCast_mul]
    congr 1
    ring1

/-- If `f_ν(τ, ·) ∣ σ = O(e^{-2π n Im/λ})` at every cusp `σ∞`, then `f_ν = (D ⊗ D) ^ n q` for a
family `q` of modular forms of weight `k + ν - n (wG + 2)` on `Γ₁(N)`. -/
private lemma exists_taylorCoeff_eq_pow_mul [NeZero N] (hψ : IsDetModCharacter ψ)
    (hF : F ∈ modularForms (TauCeti.detPowerRep ℂ 2 k) (gamma0 N) ψ)
    (hν : ∀ i < ν, ∀ τ ω, taylorCoeff F i τ ω = 0)
    (hn : ∀ τ (σ : SL(2, ℤ)), (taylorCoeff F ν τ ∣[k + ν] σ) =O[atImInfty]
      fun ω ↦ rexp (-2 * π * n * ω.im / cuspPeriod N σ)) :
    ∃ q : ℍ → ModularForm (Gamma1 N) (k + ν - n * (d.wG + 2 : ℕ)),
      ∀ τ ω, taylorCoeff F ν τ ω = d.D τ ^ n * d.D ω ^ n * q τ ω := by
  refine ⟨fun τ ↦ (d.D τ ^ n)⁻¹ • divPow (Subgroup.map_le_range _ _) d.D_ne_zero
    (f := leadingFormGamma1 hψ hF hν τ) fun σ ↦ isBigO_pow (hn τ σ) (d.isBigO_D σ), fun τ ω ↦ ?_⟩
  simp only [smul_apply, coe_divPow, Pi.div_apply, Pi.pow_apply, leadingFormGamma1_apply,
    smul_eq_mul]
  field_simp [d.D_ne_zero]

/-- A form of weight `k` on `Γ₀(N)` with a character through `det D (mod N)` that vanishes to order
`2j` along the diagonal is zero if `k < j wG`: for `i ≥ 2j`, `f_i` is `(D ⊗ D) ^ ⌈i/2⌉` times a
family of forms of negative weight. -/
lemma eq_zero_of_lt_mul [NeZero N] (hψ : IsDetModCharacter ψ)
    (hF : F ∈ modularForms (TauCeti.detPowerRep ℂ 2 k) (gamma0 N) ψ)
    (hj : ∀ i < 2 * j, ∀ τ ω, taylorCoeff F i τ ω = 0) (hk : k < j * d.wG) : F = 0 := by
  refine eq_zero_of_taylorCoeff hF.1 fun i ↦ ?_
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    rcases lt_or_ge i (2 * j) with hi | hi
    · exact hj i hi
    · rcases d.exists_taylorCoeff_eq_pow_mul hψ hF ih fun τ σ ↦
        isBigO_taylorCoeff_slash σ τ hψ hF ih with ⟨q, hq⟩
      have h₁ : (j : ℤ) * d.wG ≤ ((i + 1) / 2 : ℕ) * d.wG :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : j ≤ (i + 1) / 2)) (by positivity)
      have h₂ : (i : ℤ) ≤ 2 * ((i + 1) / 2 : ℕ) := by
        exact_mod_cast (by omega : i ≤ 2 * ((i + 1) / 2))
      intro τ ω
      rw [hq, coe_eq_zero_of_neg_weight (by rw [Nat.cast_add, Nat.cast_ofNat]; linarith) (q τ)]
      simp

/-- A polynomial of weight `0` for the weights `(wp, wc, wc)` is constant. -/
private lemma aeval_eq_coeff_zero (hP : P.IsWeightedHomogeneous ![(d.wp : ℤ), d.wc, d.wc] m)
    (hm : m = 0) (x : Fin 3 → ℂ) : aeval x P = P.coeff 0 := by
  have h : P = C (P.coeff 0) := by
    ext n
    rw [coeff_C]
    split_ifs with hn
    · rw [hn]
    · refine hP.coeff_eq_zero n fun h ↦ hn (Finsupp.ext fun i ↦ ?_)
      simp [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_three] at h
      have hp : 0 < d.wp := d.wp_pos
      have hc : 0 < d.wc := d.wc_eq ▸ Nat.mul_pos d.wp_pos d.e_pos
      fin_cases i <;> simp <;> nlinarith
  rw [h, aeval_C, Algebra.algebraMap_self, RingHom.id_apply, coeff_zero_C]

/-- Natural weights of polynomials as integer weights. -/
private lemma isWeightedHomogeneous_cast {w : ℕ}
    (hP : P.IsWeightedHomogeneous ![d.wp, d.wc, d.wc] w) :
    P.IsWeightedHomogeneous ![(d.wp : ℤ), d.wc, d.wc] w := by
  have h : (Nat.castAddMonoidHom ℤ : ℕ → ℤ) ∘ ![d.wp, d.wc, d.wc] = ![(d.wp : ℤ), d.wc, d.wc] :=
    funext fun i ↦ by fin_cases i <;> rfl
  exact h ▸ hP.comp_weight (Nat.castAddMonoidHom ℤ)

/-- An antisymmetric family of modular forms of weight `w < wc` on `Γ₁(N)` vanishes: its members are
multiples of `p ^ (w / wp)`, so `g(τ, ω) g(ω, τ) = g(τ, τ) g(ω, ω) = 0`. -/
private lemma eq_zero_of_antisymm_of_lt {w : ℕ} (hw : w < d.wc) {g : ℍ → ModularForm (Gamma1 N) w}
    (hg : ∀ τ ω, g τ ω = -g ω τ) : g τ ω = 0 := by
  have h (τ : ℍ) : ∃ a : ℂ, a • d.p ^ (w / d.wp) = ⇑(g τ) := by
    refine mem_span_singleton.mp (span_mono ?_ (d.mem_span w (g τ)))
    rintro _ ⟨a, i, hai, rfl⟩
    rcases i with _ | i
    · rw [Set.mem_singleton_iff, pow_zero, mul_one, ← hai, mul_zero, add_zero,
        Nat.mul_div_cancel_left a d.wp_pos]
    · have hle : d.wc ≤ d.wc * (i + 1) := Nat.le_mul_of_pos_right d.wc i.succ_pos
      omega
  choose a ha using h
  have h₁ (τ ω : ℍ) : g τ ω = a τ * d.p ω ^ (w / d.wp) := by
    rw [← ha]
    rfl
  have h₂ (τ : ℍ) : a τ * d.p τ ^ (w / d.wp) = 0 := by
    linear_combination hg τ τ / 2 - h₁ τ τ
  have h₃ : g τ ω = -g ω τ := hg τ ω
  rw [h₁, h₁] at h₃
  rw [h₁]
  exact pow_eq_zero_iff two_ne_zero |>.mp <| by
    linear_combination a τ * d.p ω ^ (w / d.wp) * h₃ - a τ * d.p τ ^ (w / d.wp) * h₂ ω

/-- **The leading Taylor coefficient of even order**: if `F` has weight `k` on `Γ₀(N)` with a
character `ψ` through `det D (mod N)`, `ψ(R) (-1)^k = 1` and `f_i = 0` for `i < 2j`, then
`f_{2j} = (D ⊗ D) ^ j P(p ⊗ p, c ⊗ c, p ^ e ⊗ c + c ⊗ p ^ e)` for a polynomial `P` of weight
`k - j wG`. -/
lemma exists_taylorCoeff_eq_of_even [NeZero N] (hψ : IsDetModCharacter ψ)
    (hF : F ∈ modularForms (TauCeti.detPowerRep ℂ 2 k) (gamma0 N) ψ)
    (he : (ψ (reflectionGamma0 N) : ℂ) * (-1) ^ k = 1)
    (hj : ∀ i < 2 * j, ∀ τ ω, taylorCoeff F i τ ω = 0) : ∃ P : MvPolynomial (Fin 3) ℂ,
      P.IsWeightedHomogeneous ![(d.wp : ℤ), d.wc, d.wc] (k - j * d.wG) ∧
        ∀ τ ω, taylorCoeff F (2 * j) τ ω = d.D τ ^ j * d.D ω ^ j * aeval (d.diag τ ω) P := by
  rcases d.exists_taylorCoeff_eq_pow_mul hψ hF hj (n := j) fun τ σ ↦ by
    simpa only [(by omega : (2 * j + 1) / 2 = j)] using isBigO_taylorCoeff_slash σ τ hψ hF hj
    with ⟨q, hq⟩
  have hq' (τ ω : ℍ) : q τ ω = q ω τ := by
    refine mul_left_cancel₀ (mul_ne_zero (pow_ne_zero j (d.D_ne_zero τ))
      (pow_ne_zero j (d.D_ne_zero ω))) ?_
    rw [← hq, mul_comm (d.D τ ^ j), ← hq, taylorCoeff_comm_of_mem_modularForms hF,
      hψ.apply_coordSwapGamma0, he, one_mul]
  rcases lt_or_ge (k - j * d.wG) 0 with hk | hk
  · refine ⟨0, isWeightedHomogeneous_zero _ _ _, fun τ ω ↦ ?_⟩
    rw [hq, coe_eq_zero_of_neg_weight (by push_cast; linarith) (q τ)]
    simp
  · rcases Int.eq_ofNat_of_zero_le hk with ⟨w, hw⟩
    rcases exists_isWeightedHomogeneous_forall_apply_eq_aeval_of_symm d.wp_pos d.wc_eq
      (g := fun τ ↦ mcast (by push_cast; linear_combination hw) (q τ)) hq' (d.mem_span w)
      with ⟨P, hP, h⟩
    refine ⟨P, hw ▸ d.isWeightedHomogeneous_cast hP, fun τ ω ↦ ?_⟩
    rw [hq]
    exact congrArg (d.D τ ^ j * d.D ω ^ j * ·) (h τ ω)

/-- **The leading Taylor coefficient of odd order**: if `F` has weight `k` on `Γ₀(N)` with a
character `ψ` through `det D (mod N)`, `ψ(R) (-1)^k = -1` and `f_i = 0` for `i < 2j + 1`, then
`f_{2j + 1} = (D ⊗ D) ^ (j + 2) (p ^ e ⊗ c - c ⊗ p ^ e) P(p ⊗ p, c ⊗ c, p ^ e ⊗ c + c ⊗ p ^ e)` for
a polynomial `P` of weight `k + 2j + 1 - (j + 2) (wG + 2) - wc`. -/
lemma exists_taylorCoeff_eq_of_odd [NeZero N] (hψ : IsDetModCharacter ψ)
    (hF : F ∈ modularForms (TauCeti.detPowerRep ℂ 2 k) (gamma0 N) ψ)
    (he : (ψ (reflectionGamma0 N) : ℂ) * (-1) ^ k = -1)
    (hj : ∀ i < 2 * j + 1, ∀ τ ω, taylorCoeff F i τ ω = 0) : ∃ P : MvPolynomial (Fin 3) ℂ,
      P.IsWeightedHomogeneous ![(d.wp : ℤ), d.wc, d.wc]
          (k + 2 * j + 1 - (j + 2) * (d.wG + 2) - d.wc) ∧ ∀ τ ω, taylorCoeff F (2 * j + 1) τ ω =
            d.D τ ^ (j + 2) * d.D ω ^ (j + 2) * d.anti τ ω * aeval (d.diag τ ω) P := by
  rcases d.exists_taylorCoeff_eq_pow_mul hψ hF hj (n := j + 2) fun τ σ ↦ by
    simpa only [(by omega : (2 * j + 1 + 4) / 2 = j + 2)] using
      isBigO_taylorCoeff_slash_of_odd σ τ hψ hF he hj
    with ⟨q, hq⟩
  have hq' (τ ω : ℍ) : q τ ω = -q ω τ := by
    refine mul_left_cancel₀ (mul_ne_zero (pow_ne_zero (j + 2) (d.D_ne_zero τ))
      (pow_ne_zero (j + 2) (d.D_ne_zero ω))) ?_
    rw [← hq, mul_neg, mul_comm (d.D τ ^ (j + 2)), ← hq, taylorCoeff_comm_of_mem_modularForms hF,
      hψ.apply_coordSwapGamma0, he, neg_one_mul]
  rcases lt_or_ge (k + 2 * j + 1 - (j + 2) * (d.wG + 2)) d.wc with hk | hk
  · refine ⟨0, isWeightedHomogeneous_zero _ _ _, fun τ ω ↦ ?_⟩
    rcases lt_or_ge (k + 2 * j + 1 - (j + 2) * (d.wG + 2)) 0 with hk' | hk'
    · rw [hq, coe_eq_zero_of_neg_weight (by push_cast; linarith) (q τ)]
      simp
    · rcases Int.eq_ofNat_of_zero_le hk' with ⟨w, hw⟩
      have h : q τ ω = 0 := d.eq_zero_of_antisymm_of_lt (w := w) (by omega)
        (g := fun τ ↦ mcast (by push_cast; linear_combination hw) (q τ)) hq'
      rw [hq, h]
      simp
  · rcases Int.eq_ofNat_of_zero_le (by linarith : (0 : ℤ) ≤ k + 2 * j + 1 - (j + 2) * (d.wG + 2))
      with ⟨w, hw⟩
    rcases exists_isWeightedHomogeneous_forall_apply_eq_mul_aeval_of_antisymm d.wp_pos d.wc_eq
      (g := fun τ ↦ mcast (by push_cast; linear_combination hw) (q τ)) hq' (d.mem_span w)
      with ⟨P, hP, h⟩
    have hw' : ((w - d.wc : ℕ) : ℤ) = k + 2 * j + 1 - (j + 2) * (d.wG + 2) - d.wc := by
      rw [Nat.cast_sub (by omega), ← hw]
    refine ⟨P, hw' ▸ d.isWeightedHomogeneous_cast hP, fun τ ω ↦ ?_⟩
    rw [hq, mul_assoc _ (d.anti τ ω)]
    exact congrArg (d.D τ ^ (j + 2) * d.D ω ^ (j + 2) * ·) (h τ ω)

/-- The second Taylor coefficient of a form `G` of weight `wG` on `Γ₀(N)` with a character `ψ`
through `det D (mod N)`, `ψ(R) (-1)^wG = 1` and `f₀(G) = 0` is a multiple of `D ⊗ D`. -/
lemma exists_taylorCoeff_two_eq [NeZero N] (hψ : IsDetModCharacter ψ)
    (hG : G ∈ modularForms (TauCeti.detPowerRep ℂ 2 d.wG) (gamma0 N) ψ)
    (he : (ψ (reflectionGamma0 N) : ℂ) * (-1) ^ (d.wG : ℤ) = 1)
    (hG₀ : ∀ τ ω, taylorCoeff G 0 τ ω = 0) :
    ∃ a : ℂ, ∀ τ ω, taylorCoeff G 2 τ ω = a * d.D τ * d.D ω := by
  have hj : ∀ i < 2 * 1, ∀ τ ω, taylorCoeff G i τ ω = 0 := fun i hi τ ω ↦ by
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · exact hG₀ τ ω
    · exact taylorCoeff_eq_zero_of_mem_modularForms hG (by rw [he]; norm_num)
  rcases d.exists_taylorCoeff_eq_of_even hψ hG he hj with ⟨P, hP, h⟩
  refine ⟨P.coeff 0, fun τ ω ↦ ?_⟩
  rw [h, d.aeval_eq_coeff_zero hP (by push_cast; ring1)]
  ring1

/-- The first Taylor coefficient of a form `χ` of weight `2 (wG + 2) + wc - 1` on `Γ₀(N)` with a
character `ψ` through `det D (mod N)` and `ψ(R) (-1)^k = -1` is a multiple of
`(D ⊗ D)² (p ^ e ⊗ c - c ⊗ p ^ e)`. -/
lemma exists_taylorCoeff_one_eq [NeZero N] (hψ : IsDetModCharacter ψ)
    (hχ : χ ∈ modularForms (TauCeti.detPowerRep ℂ 2 (2 * (d.wG + 2) + d.wc - 1)) (gamma0 N) ψ)
    (he : (ψ (reflectionGamma0 N) : ℂ) * (-1) ^ (2 * (d.wG + 2) + d.wc - 1 : ℤ) = -1) :
    ∃ b : ℂ, ∀ τ ω, taylorCoeff χ 1 τ ω = b * (d.D τ * d.D ω) ^ 2 * d.anti τ ω := by
  have hj : ∀ i < 2 * 0 + 1, ∀ τ ω, taylorCoeff χ i τ ω = 0 := fun i hi τ ω ↦ by
    rw [(by omega : i = 0)]
    exact taylorCoeff_eq_zero_of_mem_modularForms hχ (by rw [he]; norm_num)
  rcases d.exists_taylorCoeff_eq_of_odd hψ hχ he hj with ⟨P, hP, h⟩
  refine ⟨P.coeff 0, fun τ ω ↦ ?_⟩
  rw [h, d.aeval_eq_coeff_zero hP (by push_cast; ring1)]
  ring1

/-- Siegel modular forms of degree 2 on `Γ₀(N)` that generate along the diagonal, for spaces `M k`
and `M' k` of forms of weight `k` with characters `ψ k` and `ψ' k` through `det D (mod N)`, with
`M m M' n ⊆ M' (m + n)`: forms `U`, `V` and `S` in `M wp`, `M wc` and `M wc` that restrict to
`p ⊗ p`, `c ⊗ c` and `p ^ e ⊗ c + c ⊗ p ^ e`, a form `G` in `M wG` with `f₀(G) = f₁(G) = 0` and
`f₂(G) = a D ⊗ D`, and a form `χ` in `M' (2 (wG + 2) + wc - 1)` with `f₀(χ) = 0` and
`f₁(χ) = b (D ⊗ D)² (p ^ e ⊗ c - c ⊗ p ^ e)`, for nonzero `a` and `b`. The forms of even type lie in
`M`, those of odd type in `M'`; at levels 3 and 4, `M k` and `M' k` have the characters `ψ_N ^ k`
and `ψ_N ^ (k + 1)`. -/
structure Generators (M M' : ℤ → Submodule ℂ (SiegelUpperHalfSpace (Fin 2) → ℂ)) where
  /-- The characters of the spaces `M k`. -/
  ψ : ℤ → gamma0 N →* ℂˣ
  /-- The characters of the spaces `M' k`. -/
  ψ' : ℤ → gamma0 N →* ℂˣ
  le_modularForms (k : ℤ) : M k ≤ modularForms (TauCeti.detPowerRep ℂ 2 k) (gamma0 N) (ψ k)
  le_modularForms' (k : ℤ) : M' k ≤ modularForms (TauCeti.detPowerRep ℂ 2 k) (gamma0 N) (ψ' k)
  isDetModCharacter (k : ℤ) : IsDetModCharacter (ψ k)
  isDetModCharacter' (k : ℤ) : IsDetModCharacter (ψ' k)
  mul_mem {m n : ℤ} {F H : SiegelUpperHalfSpace (Fin 2) → ℂ} (hF : F ∈ M m) (hH : H ∈ M' n) :
    F * H ∈ M' (m + n)
  /-- The form restricting to `p ⊗ p`. -/
  U : SiegelUpperHalfSpace (Fin 2) → ℂ
  /-- The form restricting to `c ⊗ c`. -/
  V : SiegelUpperHalfSpace (Fin 2) → ℂ
  /-- The form restricting to `p ^ e ⊗ c + c ⊗ p ^ e`. -/
  S : SiegelUpperHalfSpace (Fin 2) → ℂ
  /-- The form vanishing to order `2` along the diagonal. -/
  G : SiegelUpperHalfSpace (Fin 2) → ℂ
  /-- The form vanishing to order `1` along the diagonal. -/
  χ : SiegelUpperHalfSpace (Fin 2) → ℂ
  /-- The leading coefficient of `G`. -/
  a : ℂ
  /-- The leading coefficient of `χ`. -/
  b : ℂ
  U_mem : U ∈ M d.wp
  V_mem : V ∈ M d.wc
  S_mem : S ∈ M d.wc
  G_mem : G ∈ M d.wG
  χ_mem : χ ∈ M' (2 * (d.wG + 2) + d.wc - 1)
  a_ne_zero : a ≠ 0
  b_ne_zero : b ≠ 0
  taylorCoeff_zero_U (τ ω : ℍ) : taylorCoeff U 0 τ ω = d.p τ * d.p ω
  taylorCoeff_zero_V (τ ω : ℍ) : taylorCoeff V 0 τ ω = d.c τ * d.c ω
  taylorCoeff_zero_S (τ ω : ℍ) : taylorCoeff S 0 τ ω = d.p τ ^ d.e * d.c ω + d.c τ * d.p ω ^ d.e
  taylorCoeff_G_of_lt_two : ∀ i < 2, ∀ τ ω, taylorCoeff G i τ ω = 0
  taylorCoeff_two_G (τ ω : ℍ) : taylorCoeff G 2 τ ω = a * d.D τ * d.D ω
  taylorCoeff_zero_χ (τ ω : ℍ) : taylorCoeff χ 0 τ ω = 0
  taylorCoeff_one_χ (τ ω : ℍ) : taylorCoeff χ 1 τ ω = b * (d.D τ * d.D ω) ^ 2 * d.anti τ ω

namespace Generators

variable {d} {M M' : ℤ → Submodule ℂ (SiegelUpperHalfSpace (Fin 2) → ℂ)} (g : d.Generators M M')

/-- The form `G` is holomorphic. -/
private lemma isHolomorphic_G : IsHolomorphic g.G :=
  (g.le_modularForms _ g.G_mem).1

/-- A polynomial in `U`, `V`, `S` lies in `ℂ[U, V, S, G]`. -/
private lemma aeval_mem_adjoin :
    aeval ![g.U, g.V, g.S] P ∈ Algebra.adjoin ℂ {g.U, g.V, g.S, g.G} := by
  refine Algebra.adjoin_le (Set.range_subset_iff.mpr fun i ↦ ?_)
    (aeval_range (R := ℂ) ![g.U, g.V, g.S] ▸ AlgHom.mem_range_self _ P)
  fin_cases i <;> exact Algebra.subset_adjoin (by simp)

/-- The Taylor coefficient `f₀` of `P(U, V, S)` is `P(p ⊗ p, c ⊗ c, p ^ e ⊗ c + c ⊗ p ^ e)`. -/
private lemma taylorCoeff_zero_aeval :
    taylorCoeff (aeval ![g.U, g.V, g.S] P) 0 τ ω = aeval (d.diag τ ω) P := by
  rw [taylorCoeff_zero]
  refine (comp_aeval_apply _ (Pi.evalAlgHom ℂ (fun _ ↦ ℂ) (diagonalPoint τ ω)) P).trans
    (congrArg (fun f ↦ aeval f P) (funext fun i ↦ ?_))
  fin_cases i <;> simp [← taylorCoeff_zero, g.taylorCoeff_zero_U, g.taylorCoeff_zero_V,
    g.taylorCoeff_zero_S, diag]

/-- If `f_i(H)` vanishes at `(τ, ω)` for `i < q`, then so does `f_i(G ^ j H)` for `i < 2j + q`. -/
private lemma taylorCoeff_pow_mul_eq_zero (hH : IsHolomorphic H)
    (hq : ∀ i < q, taylorCoeff H i τ ω = 0) (hi : i < 2 * j + q) :
    taylorCoeff (g.G ^ j * H) i τ ω = 0 :=
  taylorCoeff_mul_eq_zero_of_lt_add (p := j * 2) (g.isHolomorphic_G.pow j) hH
    (fun _ ↦ taylorCoeff_pow_eq_zero_of_lt_mul g.isHolomorphic_G fun i hi ↦
      g.taylorCoeff_G_of_lt_two i hi τ ω) hq (by omega)

/-- If `f_i(H)` vanishes at `(τ, ω)` for `i < q`, then `f_{2j + q}(G ^ j H) = (a D ⊗ D) ^ j f_q(H)`
there. -/
private lemma taylorCoeff_pow_mul (hH : IsHolomorphic H) (hq : ∀ i < q, taylorCoeff H i τ ω = 0) :
    taylorCoeff (g.G ^ j * H) (2 * j + q) τ ω =
      (g.a * (d.D τ * d.D ω)) ^ j * taylorCoeff H q τ ω := by
  rw [mul_comm 2 j, taylorCoeff_mul_add_eq_mul (g.isHolomorphic_G.pow j) hH
    (fun _ ↦ taylorCoeff_pow_eq_zero_of_lt_mul g.isHolomorphic_G fun i hi ↦
      g.taylorCoeff_G_of_lt_two i hi τ ω) hq, taylorCoeff_pow_mul_eq_pow g.isHolomorphic_G
    fun i hi ↦ g.taylorCoeff_G_of_lt_two i hi τ ω, g.taylorCoeff_two_G, mul_assoc]

variable (b) in
/-- The induction on the order of vanishing along the diagonal: if every form in `L`, of weight `k`
and type `(-1) ^ e`, that vanishes to order `2j + e` agrees to order `2j + e + 1` with some
`b G ^ j H`, `H ∈ ℂ[U, V, S, G]`, then every such form is one. -/
lemma exists_eq_mul_of_step [NeZero N] {L : Submodule ℂ (SiegelUpperHalfSpace (Fin 2) → ℂ)} (e : ℕ)
    (hψ : IsDetModCharacter ψ) (hL : L ≤ modularForms (TauCeti.detPowerRep ℂ 2 k) (gamma0 N) ψ)
    (he : (ψ (reflectionGamma0 N) : ℂ) * (-1) ^ k = (-1) ^ e)
    (step : ∀ j F, F ∈ L → (∀ i < 2 * j + e, ∀ τ ω, taylorCoeff F i τ ω = 0) →
      ∃ H ∈ Algebra.adjoin ℂ {g.U, g.V, g.S, g.G}, b * g.G ^ j * H ∈ L ∧
        ∀ i ≤ 2 * j + e, ∀ τ ω, taylorCoeff (b * g.G ^ j * H) i τ ω = taylorCoeff F i τ ω)
    (hF : F ∈ L) (hν : ∀ i < 2 * j + e, ∀ τ ω, taylorCoeff F i τ ω = 0) :
    ∃ H ∈ Algebra.adjoin ℂ {g.U, g.V, g.S, g.G}, F = b * g.G ^ j * H := by
  have hd : k < j * d.wG + (k.toNat + 1 : ℕ) := by
    have : (0 : ℤ) ≤ j * d.wG := by positivity
    omega
  generalize k.toNat + 1 = n at hd
  induction n generalizing j F with
  | zero =>
    refine ⟨0, zero_mem _, ?_⟩
    rw [d.eq_zero_of_lt_mul (j := j) hψ (hL hF) (fun i hi ↦ hν i (by omega)) (by simpa using hd),
      mul_zero]
  | succ n ih =>
    rcases step j F hF hν with ⟨H, hH, hbH, hFH⟩
    have hν' : ∀ i < 2 * (j + 1) + e, ∀ τ ω, taylorCoeff (F - b * g.G ^ j * H) i τ ω = 0 :=
      fun i _ τ ω ↦ by
        rcases (by omega : i ≤ 2 * j + e ∨ i = 2 * j + e + 1) with hi | rfl
        · rw [taylorCoeff_sub (hL hF).1 (hL hbH).1, hFH i hi τ ω, sub_self]
        · refine taylorCoeff_eq_zero_of_mem_modularForms (hL (sub_mem hF hbH)) ?_
          rcases neg_one_pow_eq_or ℂ e with h | h <;> norm_num [h, he, pow_add]
    rcases ih (sub_mem hF hbH) hν' (by push_cast at hd ⊢; linarith [d.wG_pos]) with ⟨H', hH', h⟩
    refine ⟨H + g.G * H', add_mem hH (Subalgebra.mul_mem _ (Algebra.subset_adjoin (by simp)) hH'),
      ?_⟩
    linear_combination h

variable [SetLike.GradedMonoid M]

/-- A polynomial `P(U, V, S)` of weight `m` for the weights `(wp, wc, wc)` lies in `M m`. -/
private lemma aeval_mem (hP : P.IsWeightedHomogeneous ![(d.wp : ℤ), d.wc, d.wc] m) :
    aeval ![g.U, g.V, g.S] P ∈ M m :=
  hP.aeval_mem fun i ↦ by
    fin_cases i
    exacts [g.U_mem, g.V_mem, g.S_mem]

/-- The step of the induction for forms of even type: a form in `M k` with `f_i = 0` for `i < 2j`
agrees to order `2j + 1` with some `G ^ j H` in `M k`, `H ∈ ℂ[U, V, S, G]`. -/
private lemma exists_step_of_even [NeZero N] (hF : F ∈ M k)
    (he : (g.ψ k (reflectionGamma0 N) : ℂ) * (-1) ^ k = 1)
    (hν : ∀ i < 2 * j + 0, ∀ τ ω, taylorCoeff F i τ ω = 0) :
    ∃ H ∈ Algebra.adjoin ℂ {g.U, g.V, g.S, g.G}, 1 * g.G ^ j * H ∈ M k ∧
      ∀ i ≤ 2 * j + 0, ∀ τ ω, taylorCoeff (1 * g.G ^ j * H) i τ ω = taylorCoeff F i τ ω := by
  rcases d.exists_taylorCoeff_eq_of_even (g.isDetModCharacter k) (g.le_modularForms k hF) he hν
    with ⟨P, hP, h⟩
  have hH : (g.a ^ j)⁻¹ • aeval ![g.U, g.V, g.S] P ∈ M (k - j * d.wG) :=
    Submodule.smul_mem _ _ (g.aeval_mem hP)
  refine ⟨(g.a ^ j)⁻¹ • aeval ![g.U, g.V, g.S] P, Subalgebra.smul_mem _ g.aeval_mem_adjoin _, ?_,
    fun i hi τ ω ↦ ?_⟩
  · rw [one_mul]
    convert SetLike.mul_mem_graded (SetLike.pow_mem_graded j g.G_mem) hH using 2
    rw [nsmul_eq_mul]
    ring1
  · rw [one_mul]
    rcases hi.lt_or_eq with hi | rfl
    · rw [hν i hi τ ω, g.taylorCoeff_pow_mul_eq_zero (q := 0) (g.le_modularForms _ hH).1 (by simp)
        hi]
    · rw [g.taylorCoeff_pow_mul (g.le_modularForms _ hH).1 (by simp), add_zero, h,
        taylorCoeff_const_smul, g.taylorCoeff_zero_aeval]
      field_simp [g.a_ne_zero]
      ring1

/-- The step of the induction for forms of odd type: a form in `M' k` with `f_i = 0` for
`i < 2j + 1` agrees to order `2j + 2` with some `χ G ^ j H` in `M' k`, `H ∈ ℂ[U, V, S, G]`. -/
private lemma exists_step_of_odd [NeZero N] (hF : F ∈ M' k)
    (he : (g.ψ' k (reflectionGamma0 N) : ℂ) * (-1) ^ k = -1)
    (hν : ∀ i < 2 * j + 1, ∀ τ ω, taylorCoeff F i τ ω = 0) :
    ∃ H ∈ Algebra.adjoin ℂ {g.U, g.V, g.S, g.G}, g.χ * g.G ^ j * H ∈ M' k ∧
      ∀ i ≤ 2 * j + 1, ∀ τ ω, taylorCoeff (g.χ * g.G ^ j * H) i τ ω = taylorCoeff F i τ ω := by
  rcases d.exists_taylorCoeff_eq_of_odd (g.isDetModCharacter' k) (g.le_modularForms' k hF) he hν
    with ⟨P, hP, h⟩
  have hH : (g.b * g.a ^ j)⁻¹ • aeval ![g.U, g.V, g.S] P ∈ M
      (k + 2 * j + 1 - (j + 2) * (d.wG + 2) - d.wc) :=
    Submodule.smul_mem _ _ (g.aeval_mem hP)
  refine ⟨(g.b * g.a ^ j)⁻¹ • aeval ![g.U, g.V, g.S] P,
    Subalgebra.smul_mem _ g.aeval_mem_adjoin _, ?_, fun i hi τ ω ↦ ?_⟩
  · rw [mul_assoc, mul_comm g.χ]
    convert g.mul_mem (SetLike.mul_mem_graded (SetLike.pow_mem_graded j g.G_mem) hH) g.χ_mem using 2
    rw [nsmul_eq_mul]
    ring1
  · have h₀ : ∀ i < 1, taylorCoeff g.χ i τ ω = 0 := fun i hi ↦ by
      rw [Nat.lt_one_iff.mp hi]
      exact g.taylorCoeff_zero_χ τ ω
    have hχ : IsHolomorphic g.χ := (g.le_modularForms' _ g.χ_mem).1
    have hH' : IsHolomorphic ((g.b * g.a ^ j)⁻¹ • aeval ![g.U, g.V, g.S] P) :=
      (g.le_modularForms _ hH).1
    have h₁ :
        ∀ i < 1, taylorCoeff (g.χ * ((g.b * g.a ^ j)⁻¹ • aeval ![g.U, g.V, g.S] P)) i τ ω = 0 :=
      fun _ hi ↦ taylorCoeff_mul_eq_zero_of_lt_add (q := 0) hχ hH' h₀ (by simp) hi
    rw [mul_comm g.χ, mul_assoc]
    rcases hi.lt_or_eq with hi | rfl
    · rw [hν i hi τ ω, g.taylorCoeff_pow_mul_eq_zero (hχ.mul hH') h₁ hi]
    · rw [g.taylorCoeff_pow_mul (hχ.mul hH') h₁, taylorCoeff_mul_add_eq_mul (q := 0) hχ hH' h₀
        (by simp), g.taylorCoeff_one_χ, taylorCoeff_const_smul, g.taylorCoeff_zero_aeval, h]
      field_simp [g.a_ne_zero, g.b_ne_zero]
      ring1

/-- **The induction along the diagonal, even type**: if `F ∈ M k`, `ψ(R) (-1)^k = 1` and `f_i = 0`
for `i < 2j`, then `F = G ^ j H` for a polynomial `H` in `U`, `V`, `S`, `G`. -/
lemma exists_eq_pow_mul_of_even [NeZero N] (hF : F ∈ M k)
    (he : (g.ψ k (reflectionGamma0 N) : ℂ) * (-1) ^ k = 1)
    (hj : ∀ i < 2 * j, ∀ τ ω, taylorCoeff F i τ ω = 0) :
    ∃ H ∈ Algebra.adjoin ℂ {g.U, g.V, g.S, g.G}, F = g.G ^ j * H := by
  simpa using g.exists_eq_mul_of_step 1 0 (g.isDetModCharacter k) (g.le_modularForms k)
    (by simpa using he) (fun _ _ hF hν ↦ g.exists_step_of_even hF he hν) hF hj

/-- **The induction along the diagonal, odd type**: if `F ∈ M' k`, `ψ'(R) (-1)^k = -1` and `f_i = 0`
for `i < 2j + 1`, then `F = χ G ^ j H` for a polynomial `H` in `U`, `V`, `S`, `G`. -/
lemma exists_eq_mul_pow_mul_of_odd [NeZero N] (hF : F ∈ M' k)
    (he : (g.ψ' k (reflectionGamma0 N) : ℂ) * (-1) ^ k = -1)
    (hj : ∀ i < 2 * j + 1, ∀ τ ω, taylorCoeff F i τ ω = 0) :
    ∃ H ∈ Algebra.adjoin ℂ {g.U, g.V, g.S, g.G}, F = g.χ * g.G ^ j * H :=
  g.exists_eq_mul_of_step g.χ 1 (g.isDetModCharacter' k) (g.le_modularForms' k) (by simpa using he)
    (fun _ _ hF hν ↦ g.exists_step_of_odd hF he hν) hF hj

/-- A form `F ∈ M k` with `ψ(R) (-1)^k = 1` is a polynomial in `U`, `V`, `S`, `G`. -/
lemma mem_adjoin_of_even [NeZero N] (hF : F ∈ M k)
    (he : (g.ψ k (reflectionGamma0 N) : ℂ) * (-1) ^ k = 1) :
    F ∈ Algebra.adjoin ℂ {g.U, g.V, g.S, g.G} := by
  rcases g.exists_eq_pow_mul_of_even (j := 0) hF he (by simp) with ⟨_, hH, rfl⟩
  simpa using hH

/-- A form `F ∈ M' k` with `ψ'(R) (-1)^k = -1` is `χ` times a polynomial in `U`, `V`, `S`, `G`. -/
lemma exists_eq_mul_of_odd [NeZero N] (hF : F ∈ M' k)
    (he : (g.ψ' k (reflectionGamma0 N) : ℂ) * (-1) ^ k = -1) :
    ∃ H ∈ Algebra.adjoin ℂ {g.U, g.V, g.S, g.G}, F = g.χ * H := by
  simpa using g.exists_eq_mul_pow_mul_of_odd (j := 0) hF he fun i hi τ ω ↦
    taylorCoeff_eq_zero_of_mem_modularForms (g.le_modularForms' k hF)
      (by rw [Nat.lt_one_iff.mp hi, he]; norm_num)

end Generators

end DiagonalData

end SiegelUpperHalfSpace.Ibukiyama
