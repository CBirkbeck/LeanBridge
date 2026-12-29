import LeanBridge.ForMathlib.NumberTheory.ModularForms.Analytic.SturmBound
import TauCeti.NumberTheory.ModularForms.Parity

/-!
# Modular forms on `Γ₁(N)` as polynomials in two forms, when `(ℤ/Nℤ)ˣ = {±1}`

At the levels `N = 1, 2, 3, 4, 6` every unit modulo `N` is `±1`, and `-1` acts on the modular forms
of weight `k` on `Γ₁(N)` by `(-1)^k`, so all of them have the character `χ` with `χ(-1) = (-1)^k`.
Hence Sturm's bound for `M_k(N, χ)` holds for every form on `Γ₁(N)`. Let `p` and `c` be forms on
`Γ₁(N)` of weights `w_p` and `w_c`, with `w_p` dividing `w_c` and `w`, whose `q`-expansions have
order `0` and `1`, and let the Sturm bound of weight `w` be at most `⌊w / w_c⌋`. The monomials
`p^a c^i` of weight `w_p a + w_c i = w` have `q`-expansions of every order `i = 0, 1, …, ⌊w / w_c⌋`,
so subtracting multiples of them raises the order of a form of weight `w` past the Sturm bound: the
monomials span `M_w(Γ₁(N))`. At the levels `2`, `3` and `4`, where `[SL(2, ℤ) : Γ₀(N)]` is `3`, `4`
and `6`, the Sturm bound of weight `w` is `⌊w / 4⌋`, `⌊w / 3⌋` and `⌊w / 2⌋`, that is `⌊w / w_c⌋`
for generators of weights `(w_p, w_c) = (2, 4)`, `(1, 3)` and `(1, 2)`.

## Main results

* `ModularForm.modFormCharSpace_eq_top`: if every unit modulo `N` is `1`, or `-1` with
  `χ(-1) = (-1)^k`, then `M_k(Γ₁(N), χ)` is the whole of `M_k(Γ₁(N))`.
* `ModularForm.eq_zero_of_sturmBoundGamma0_lt_order_of_forall`: Sturm's theorem for every form on
  `Γ₁(N)` when every unit modulo `N` is `±1`.
* `ModularForm.mem_span_pow_mul_pow`: for such `p` and `c`, every form of weight `w` on `Γ₁(N)` is a
  combination of the monomials `p^a c^i` of weight `w`.
-/

open CongruenceSubgroup Matrix SpecialLinearGroup Submodule UpperHalfPlane TauCeti

namespace ModularForm

variable {N : ℕ} {k : ℤ} {χ : (ZMod N)ˣ →* ℂˣ} {wp wc w : ℕ}
    {p : ModularForm ((Gamma1 N).map (mapGL ℝ)) wp} {c : ModularForm ((Gamma1 N).map (mapGL ℝ)) wc}

/-- **The forms on `Γ₁(N)` have the character of their weight when `(ℤ/Nℤ)ˣ = {±1}`**: if every unit
modulo `N` is `1`, or `-1` with `χ(-1) = (-1)^k`, then `M_k(Γ₁(N), χ)` is the whole of `M_k(Γ₁(N))`,
since the diamond operator `⟨-1⟩` acts by `(-1)^k`. -/
lemma modFormCharSpace_eq_top (hχ : ∀ d : (ZMod N)ˣ, d = 1 ∨ d = -1 ∧ (χ d : ℂ) = (-1) ^ k) :
    modFormCharSpace k χ = ⊤ := by
  refine eq_top_iff'.mpr fun f ↦ (mem_modFormCharSpace_iff k χ f).mpr fun d ↦ ?_
  rcases hχ d with rfl | ⟨rfl, h⟩
  · simp
  · rw [diamondOpHom_apply, diamondOp_neg_one, h]

variable [NeZero N] in
/-- **Sturm's theorem on `Γ₁(N)` when `(ℤ/Nℤ)ˣ = {±1}`**: if every unit modulo `N` is `±1`, as for
`N = 1, 2, 3, 4, 6`, a modular form of weight `k` on `Γ₁(N)` whose `q`-expansion has order greater
than the Sturm bound `⌊k [SL(2, ℤ) : Γ₀(N)] / 12⌋` is zero. -/
lemma eq_zero_of_sturmBoundGamma0_lt_order_of_forall (hN : ∀ d : (ZMod N)ˣ, d = 1 ∨ d = -1)
    {f : ModularForm ((Gamma1 N).map (mapGL ℝ)) k}
    (hf : (sturmBoundGamma0 N k : ℕ∞) < (qExpansion 1 f).order) : f = 0 := by
  let χ : (ZMod N)ˣ →* ℂˣ :=
    { toFun d := if d = 1 then 1 else (-1) ^ k
      map_one' := ite_eq_left rfl
      map_mul' d d' := by
        rcases hN d with rfl | rfl <;> rcases hN d' with rfl | rfl <;> split_ifs <;>
          simp_all [← mul_zpow] }
  have hχ : modFormCharSpace k χ = ⊤ := modFormCharSpace_eq_top fun d ↦
    or_iff_not_imp_left.mpr fun h ↦ ⟨(hN d).resolve_left h, by simp [χ, h]⟩
  exact eq_zero_of_sturmBoundGamma0_lt_order (eq_top_iff'.mp hχ f) hf

variable (w) in
/-- At level `2` the Sturm bound of weight `w` is `⌊w / 4⌋`, since `[SL(2, ℤ) : Γ₀(2)] = 3`. -/
lemma sturmBoundGamma0_two : sturmBoundGamma0 2 w = w / 4 := by
  rw [sturmBoundGamma0, Gamma0_prime_index 2 Nat.prime_two]
  omega

variable (w) in
/-- At level `3` the Sturm bound of weight `w` is `⌊w / 3⌋`, since `[SL(2, ℤ) : Γ₀(3)] = 4`. -/
lemma sturmBoundGamma0_three : sturmBoundGamma0 3 w = w / 3 := by
  rw [sturmBoundGamma0, Gamma0_prime_index 3 Nat.prime_three]
  omega

variable (w) in
/-- At level `4` the Sturm bound of weight `w` is `⌊w / 2⌋`, since `[SL(2, ℤ) : Γ₀(4)] = 6`. -/
lemma sturmBoundGamma0_four : sturmBoundGamma0 4 w = w / 2 := by
  rw [sturmBoundGamma0, Gamma0_four_index]
  omega

variable [NeZero N] in
/-- **The forms on `Γ₁(N)` are polynomials in two forms when `(ℤ/Nℤ)ˣ = {±1}`**: if every unit
modulo `N` is `±1`, the `q`-expansions of `p` and `c` have orders `0` and `1`, the weight of `p`
divides those of `c` and `f`, and the Sturm bound of the weight `w` of `f` is at most `⌊w / w_c⌋`,
then `f` is a combination of the monomials `p^a c^i` with `w_p a + w_c i = w`. -/
lemma mem_span_pow_mul_pow (hN : ∀ d : (ZMod N)ˣ, d = 1 ∨ d = -1) (hp : (qExpansion 1 p).order = 0)
    (hc : (qExpansion 1 c).order = 1) (hpc : wp ∣ wc) (hw : wp ∣ w)
    (hB : sturmBoundGamma0 N w ≤ w / wc) (f : ModularForm ((Gamma1 N).map (mapGL ℝ)) w) :
    ⇑f ∈ span ℂ {h | ∃ a i, wp * a + wc * i = w ∧ h = ⇑p ^ a * ⇑c ^ i} := by
  have h1 : (1 : ℝ) ∈ ((Gamma1 N).map (mapGL ℝ)).strictPeriods := one_mem_strictPeriods_Gamma1_map N
  have H (n : ℕ) (hn : n ≤ w / wc + 1) : ∃ g : ModularForm ((Gamma1 N).map (mapGL ℝ)) w,
      ⇑g ∈ span ℂ {h | ∃ a i, wp * a + wc * i = w ∧ h = ⇑p ^ a * ⇑c ^ i} ∧
        (n : ℕ∞) ≤ (qExpansion 1 ⇑(f - g)).order := by
    induction n with
    | zero => exact ⟨0, zero_mem _, by simp⟩
    | succ n ih =>
      rcases ih (by omega) with ⟨g, hg, hfg⟩
      have hle : wc * n ≤ w := (Nat.mul_le_mul_left wc (by omega)).trans (Nat.mul_div_le w wc)
      rcases Nat.dvd_sub hw (hpc.mul_right n) with ⟨a, ha⟩
      have ha' : wp * a + wc * n = w := ha ▸ Nat.sub_add_cancel hle
      let m : ModularForm ((Gamma1 N).map (mapGL ℝ)) w :=
        ((p.pow a).mul (c.pow n)).mcast (by rw [← ha']; push_cast; ring1)
      have hm : (qExpansion 1 m).order = n := by
        rw [ModularForm.qExpansion_mcast, ModularForm.qExpansion_mul one_pos h1,
          ModularForm.qExpansion_pow one_pos h1, ModularForm.qExpansion_pow one_pos h1,
          PowerSeries.order_mul, PowerSeries.order_pow, PowerSeries.order_pow, hp, hc]
        simp
      rcases PowerSeries.order_eq_nat.mp hm with ⟨hm0, hm⟩
      refine ⟨g + ((qExpansion 1 ⇑(f - g)).coeff n / (qExpansion 1 m).coeff n) • m,
        add_mem hg (smul_mem _ _ (subset_span ⟨a, n, ha', by simp [m]⟩)),
        PowerSeries.nat_le_order _ _ fun i hi ↦ ?_⟩
      rw [sub_add_eq_sub_sub, FunLike.coe_sub, ModularForm.qExpansion_sub one_pos h1,
        FunLike.coe_smul, ModularForm.qExpansion_smul one_pos h1, map_sub,
        PowerSeries.coeff_smul, smul_eq_mul]
      rcases (Nat.lt_succ_iff.mp hi).lt_or_eq with hi | rfl
      · rw [PowerSeries.coeff_of_lt_order i ((Nat.cast_lt.mpr hi).trans_le hfg), hm i hi,
          mul_zero, sub_zero]
      · rw [div_mul_cancel₀ _ hm0, sub_self]
  rcases H _ le_rfl with ⟨g, hg, hfg⟩
  have h : f - g = 0 := eq_zero_of_sturmBoundGamma0_lt_order_of_forall hN <|
    (Nat.cast_le.mpr hB).trans_lt ((Nat.cast_lt.mpr (Nat.lt_succ_self _)).trans_le hfg)
  exact sub_eq_zero.mp h ▸ hg

end ModularForm
