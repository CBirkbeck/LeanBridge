import LeanBridge.ForMathlib.NumberTheory.ModularForms.Analytic.SturmBound

/-!
# The Sturm bound for `Γ₁(N)`

The LMFDB's Sturm bound of the space `M_k(Γ₁(N))` of modular forms of weight `k` and level `N` is
the integer `B = ⌊k m / 12⌋`, where `m = [SL₂(ℤ) : Γ₁(N)] = N ^ 2 ∏_{p ∣ N} (1 - 1 / p ^ 2)`
(LMFDB `cmf.sturm_bound_gamma1`): two forms of `M_k(Γ₁(N))` whose `q`-expansions agree at every
index up to `B` are equal, in particular two newforms of level `N` and weight `k`.

The closed form of the index comes from `[SL₂(ℤ) : Γ₁(N)] = φ(N) [SL₂(ℤ) : Γ₀(N)]` (Tau Ceti's
`CongruenceSubgroup.Gamma1_index`), Dedekind's formula `[SL₂(ℤ) : Γ₀(N)] = N ∏_{p ∣ N} (1 + 1 / p)`
(Tau Ceti's `CongruenceSubgroup.Gamma0_index_mul_prod_primeFactors`) and Euler's product
`φ(N) = N ∏_{p ∣ N} (1 - 1 / p)` (Mathlib's `Nat.totient_eq_mul_prod_factors`). The bound is Tau
Ceti's Sturm bound for the subgroups of finite index of `SL₂(ℤ)` (`ModularForm.eq_of_sturm_bound`)
read for `Γ₁(N)`, whose width at `∞` is `1`; in negative weight both forms vanish.

For newforms of the same level, weight and character the bound `⌊k [SL₂(ℤ) : Γ₀(N)] / 12⌋` of
`M_k(N, χ)` suffices (LeanBridge's `HeckeRing.GL2.Newform.eq_of_sturmBoundGamma0`, LMFDB
`cmf.sturm_bound`), which is at most the Sturm bound of `M_k(Γ₁(N))` and smaller at level `3` and
weight `12`: these are the better bounds for newforms in certain cases that the knowl mentions.

## Main definitions

* `ModularForm.sturmBoundGamma1` (LMFDB `cmf.sturm_bound_gamma1`): the Sturm bound `⌊k m / 12⌋`.

## Main results

* `CongruenceSubgroup.index_Gamma1_eq_sq_mul_prod` (LMFDB `cmf.sturm_bound_gamma1`):
  `[SL₂(ℤ) : Γ₁(N)] = N ^ 2 ∏_{p ∣ N} (1 - 1 / p ^ 2)`.
* `ModularForm.sturmBoundGamma1_eq`: the Sturm bound is `⌊k N ^ 2 ∏_{p ∣ N} (1 - 1 / p ^ 2) / 12⌋`.
* `ModularForm.sturmBoundGamma1_eq_sturmLength_sub_one`: for `k ≥ 0` the Sturm bound is Tau Ceti's
  `ModularForm.sturmLength` of `Γ₁(N)` minus one.
* `ModularForm.eq_of_sturmBoundGamma1`: two forms of `M_k(Γ₁(N))` whose `q`-expansions agree up to
  the Sturm bound are equal.
* `HeckeRing.GL2.Newform.eq_of_sturmBoundGamma1`: two newforms of level `N` and weight `k` whose
  `q`-expansions agree up to the Sturm bound are equal.
* `ModularForm.sturmBoundGamma0_le_sturmBoundGamma1`: the bound of `M_k(N, χ)` is at most the Sturm
  bound of `M_k(Γ₁(N))`.
* `ModularForm.sturmBoundGamma0_three_twelve_lt_sturmBoundGamma1`: at level `3` and weight `12` it
  is smaller.

## References

* W. Stein, *Modular forms, a computational approach*, Graduate Studies in Mathematics 79, AMS,
  2007, Corollary 9.19.
-/

open CongruenceSubgroup Matrix SpecialLinearGroup UpperHalfPlane

namespace CongruenceSubgroup

/-- **The index of `Γ₁(N)`** (LMFDB `cmf.sturm_bound_gamma1`):
`[SL₂(ℤ) : Γ₁(N)] = N ^ 2 ∏_{p ∣ N} (1 - 1 / p ^ 2)`. At `N = 0` both sides vanish. -/
lemma index_Gamma1_eq_sq_mul_prod (N : ℕ) :
    ((Gamma1 N).index : ℚ) = N ^ 2 * ∏ p ∈ N.primeFactors, (1 - 1 / (p : ℚ) ^ 2) := by
  rcases eq_or_ne N 0 with rfl | hN
  · simp [Gamma1_index]
  have : NeZero N := ⟨hN⟩
  rw [Gamma1_index, Nat.cast_mul, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
    Nat.totient_eq_mul_prod_factors, index_Gamma0_eq_mul_prod, mul_mul_mul_comm, ← sq,
    ← Finset.prod_mul_distrib]
  exact congrArg _ (Finset.prod_congr rfl fun p _ ↦ by ring1)

end CongruenceSubgroup

namespace ModularForm

variable (N : ℕ) (k : ℤ)

/-- The **Sturm bound** `B(M_k(Γ₁(N))) = ⌊k m / 12⌋` of the space `M_k(Γ₁(N))` of modular forms of
weight `k` and level `N`, where `m = [SL₂(ℤ) : Γ₁(N)]` (LMFDB `cmf.sturm_bound_gamma1`). Two forms
of `M_k(Γ₁(N))` whose `q`-expansions agree at every index up to it are equal
(`ModularForm.eq_of_sturmBoundGamma1`), and `m = N ^ 2 ∏_{p ∣ N} (1 - 1 / p ^ 2)`
(`CongruenceSubgroup.index_Gamma1_eq_sq_mul_prod`). -/
noncomputable def sturmBoundGamma1 : ℤ :=
  ⌊(k * (Gamma1 N).index : ℚ) / 12⌋

/-- **The Sturm bound of `M_k(Γ₁(N))` in closed form** (LMFDB `cmf.sturm_bound_gamma1`):
`B(M_k(Γ₁(N))) = ⌊k N ^ 2 ∏_{p ∣ N} (1 - 1 / p ^ 2) / 12⌋`. -/
lemma sturmBoundGamma1_eq : sturmBoundGamma1 N k =
    ⌊(k : ℚ) * (N ^ 2 * ∏ p ∈ N.primeFactors, (1 - 1 / (p : ℚ) ^ 2)) / 12⌋ := by
  rw [sturmBoundGamma1, index_Gamma1_eq_sq_mul_prod]

variable {N k} in
/-- **The Sturm bound of `M_k(Γ₁(N))` is Tau Ceti's Sturm length minus one** (LMFDB
`cmf.sturm_bound_gamma1`): for `k ≥ 0`, the Sturm bound `ModularForm.sturmBoundGamma1 N k` is
`ModularForm.sturmLength Γ k - 1` for `Γ` the image of `Γ₁(N)` in `GL₂(ℝ)`, where Tau Ceti's
`sturmLength` is the number of `q`-expansion coefficients at `∞` that determine a modular form of
weight `k` on `Γ`. -/
lemma sturmBoundGamma1_eq_sturmLength_sub_one (hk : 0 ≤ k) :
    sturmBoundGamma1 N k = sturmLength ((Gamma1 N).map (mapGL ℝ)) k - 1 := by
  rw [sturmLength_def, Subgroup.card_quotient_mapGL_eq_index, Nat.cast_add, Nat.cast_one,
    add_sub_cancel_right, Int.natCast_div, Int.toNat_of_nonneg (mul_nonneg hk (Nat.cast_nonneg _)),
    sturmBoundGamma1]
  exact_mod_cast Rat.floor_intCast_div_natCast (k * (Gamma1 N).index) 12

variable {N k} [NeZero N] {f g : ModularForm ((Gamma1 N).map (mapGL ℝ)) k}

/-- **Sturm's theorem for `Γ₁(N)`** (LMFDB `cmf.sturm_bound_gamma1`): two modular forms of weight
`k` and level `Γ₁(N)` whose `q`-expansions agree at every index up to the Sturm bound
`⌊k [SL₂(ℤ) : Γ₁(N)] / 12⌋` are equal. -/
lemma eq_of_sturmBoundGamma1 (h : ∀ n : ℕ, (n : ℤ) ≤ sturmBoundGamma1 N k →
    (qExpansion 1 f).coeff n = (qExpansion 1 g).coeff n) : f = g := by
  rcases lt_or_ge k 0 with hk | hk
  · rw [isZero_of_neg_weight hk f, isZero_of_neg_weight hk g]
  refine eq_of_sturm_bound f g fun i hi ↦ ?_
  rw [Subgroup.card_quotient_mapGL_eq_index, Nat.le_div_iff_mul_le (by norm_num)] at hi
  rw [strictWidthInfty_Gamma1]
  refine h i ?_
  have hm : (i * 12 : ℤ) ≤ k * (Gamma1 N).index := by
    have hnn : 0 ≤ k * ((Gamma1 N).index : ℤ) := mul_nonneg hk (Nat.cast_nonneg _)
    rw [← Int.toNat_of_nonneg hnn]
    exact_mod_cast hi
  rw [sturmBoundGamma1, Int.le_floor, le_div_iff₀ (by norm_num)]
  exact_mod_cast hm

/-- **The Sturm bound of `M_k(N, χ)` is at most that of `M_k(Γ₁(N))`** (LMFDB
`cmf.sturm_bound_gamma1`): `⌊k [SL₂(ℤ) : Γ₀(N)] / 12⌋ ≤ ⌊k [SL₂(ℤ) : Γ₁(N)] / 12⌋` for `k ≥ 0`.
The smaller bound suffices for two newforms of the same level, weight and character
(`HeckeRing.GL2.Newform.eq_of_sturmBoundGamma0`; Stein, Corollary 9.19), one of the better bounds
for newforms that the LMFDB mentions. -/
lemma sturmBoundGamma0_le_sturmBoundGamma1 (hk : 0 ≤ k) :
    (sturmBoundGamma0 N k : ℤ) ≤ sturmBoundGamma1 N k := by
  have h₁ : sturmBoundGamma0 N k * 12 ≤ (k * (Gamma0 N).index).toNat :=
    Nat.div_mul_le_self _ 12
  have h₂ : k * ((Gamma0 N).index : ℤ) ≤ k * (Gamma1 N).index :=
    mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Subgroup.index_antitone (Gamma1_le_Gamma0 N))) hk
  have h₃ : 0 ≤ k * ((Gamma0 N).index : ℤ) :=
    mul_nonneg hk (Nat.cast_nonneg _)
  have h : (sturmBoundGamma0 N k : ℤ) * 12 ≤ k * (Gamma1 N).index := by
    omega
  rw [sturmBoundGamma1, Int.le_floor, le_div_iff₀ (by norm_num)]
  exact_mod_cast h

/-- **The bound for a fixed character can be strictly smaller** (LMFDB `cmf.sturm_bound_gamma1`):
in level `3` and weight `12` it is `⌊12 · 4 / 12⌋ = 4`, while the Sturm bound of `M₁₂(Γ₁(3))` is
`⌊12 · 8 / 12⌋ = 8`. -/
lemma sturmBoundGamma0_three_twelve_lt_sturmBoundGamma1 :
    (sturmBoundGamma0 3 12 : ℤ) < sturmBoundGamma1 3 12 := by
  rw [sturmBoundGamma0, sturmBoundGamma1_eq, Gamma0_prime_index 3 Nat.prime_three,
    Nat.prime_three.primeFactors]
  norm_num

end ModularForm

namespace HeckeRing.GL2.Newform

variable {N : ℕ} [NeZero N] {k : ℤ} {f g : Newform N k}

/-- **Newforms agreeing up to the Sturm bound of `Γ₁(N)` are equal** (LMFDB
`cmf.sturm_bound_gamma1`): two newforms of level `N` and weight `k`, of any characters, whose
`q`-expansions agree at every index up to `ModularForm.sturmBoundGamma1 N k` are equal. -/
lemma eq_of_sturmBoundGamma1 (h : ∀ n : ℕ, (n : ℤ) ≤ ModularForm.sturmBoundGamma1 N k →
    (qExpansion 1 f.toCuspForm).coeff n = (qExpansion 1 g.toCuspForm).coeff n) : f = g :=
  Newform.ext <| CuspForm.toModularFormₗ_injective <| ModularForm.eq_of_sturmBoundGamma1 h

end HeckeRing.GL2.Newform
