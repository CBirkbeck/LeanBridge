import LeanBridge.ForMathlib.NumberTheory.ModularForms.Multiplier.HalfIntegralHecke
import LeanBridge.ForMathlib.NumberTheory.ModularForms.Multiplier.ShimuraLiftTheorem
import TauCeti.NumberTheory.ModularForms.HeckeSlash.LevelSupported

/-!
# The `q`-expansion of Shimura's Hecke operators `T(p²)`

Let `k = 2 l + 1`, `4 ∣ N`, `χ` a Dirichlet character modulo `N` and `p` a prime. For
`g = ∑ a(n) qⁿ ∈ S_{k/2}(N, χ)`, Shimura's Theorem 1.7 computes the `q`-expansion of the operator
`T(p²)` of the double coset `Γ₀(N) ξ Γ₀(N)`: `T(p²) g = ∑ b(n) qⁿ` with
`b(n) = a(p² n) + χ(p) ((-1)^l n / p) p^(l - 1) a(n) + χ(p²) p^(k - 2) a(n / p²)`,
the coefficients `ModularForm.halfIntegralHeckeCoeff` of LMFDB
`mf.half_integral_weight.shimura_decomposition`. So `T(p²)` is Shimura's `T_{p²}` for `p ∤ N`, and
`U_{p²}`, with `b(n) = a(p² n)`, for `p ∣ N`.

The proof sorts the cosets `Γ' ρ`, `Γ' = Γ₀(N) ∩ Γ⁰(p²)`, by the upper left entry `a` of
`ρ = (a, b; c, d)`: two matrices of `Γ₀(N)` lie in the same coset if and only if their upper rows
are proportional modulo `p²`.
* If `p ∤ a`, the coset is that of `T^β`, `β ≡ b / a` modulo `p²`, and the `p²` terms
  `g((z + β) / p²)` add up to `p² ∑ a(p² n) qⁿ`.
* If `p ∥ a`, which needs `p ∤ N`, the coset is that of `R = (p α, α j - p m; N, 1 + N j)` for
  some `j ≡ b / (a / p)` modulo `p` with `4 ∣ j`. Then `R z / p² = γ (z + j / p)` with
  `γ = (α, -m; p N, p + N j (p - 1)) ∈ Γ₀(N)`, and quadratic reciprocity turns the theta multiplier
  of `γ` into `(j / p) ε_p⁻¹ p^(1/2)` times that of `R`. Summed over `j`, the quadratic Gauss sum
  `∑ (j / p) e(n j / p) = (n / p) ε_p p^(1/2)` gives the middle term.
* If `p² ∣ a`, which also needs `p ∤ N`, there is a single coset, with term `χ(p²) p^k g(p² z)`.

So the Shimura lift `Sh_t` (LMFDB `cmf.shimura_correspondence`) intertwines `T(p²)` with the Hecke
operator `T_p` of weight `k - 1` on `Γ₁(N / 2)`, for every prime `p`: this is the Hecke linearity of
the correspondence. The spaces `S_{k/2}(N, χ, F)` of LMFDB
`mf.half_integral_weight.shimura_decomposition` are the joint eigenspaces of the operators
`T(p²)`, `p ∤ N`, in `S₀'(N, χ)`.

## Main results

* `ModularForm.hasSum_halfIntegralHeckeFun`: the `q`-expansion of `T(p²) g`, Shimura's
  Theorem 1.7.
* `ModularForm.coeff_qExpansion_halfIntegralHeckeFun`: its coefficients.
* `ModularForm.shimuraLift_comp_halfIntegralHeckeOperator`: `Sh_t ∘ T(p²) = T_p ∘ Sh_t`.
* `ModularForm.mem_shimuraEigenspace_iff`: `S_{k/2}(N, χ, F)` is the joint eigenspace of the
  operators `T(p²)`, `p ∤ N`, in `S₀'(N, χ)`.

## References

* G. Shimura, *On modular forms of half integral weight*, Ann. of Math. 97 (1973), 440–481,
  Theorem 1.7.
* N. Koblitz, *Introduction to Elliptic Curves and Modular Forms*, 2nd ed., GTM 97, Chapter IV, §3.
-/

open UpperHalfPlane hiding I I_re I_im

open Complex CongruenceSubgroup Matrix SpecialLinearGroup HeckeRing GL2 TauCeti

open scoped Real MatrixGroups NumberTheorySymbols

open jacobiSym (legendreSym.to_jacobiSym)

namespace ModularForm

variable {N : ℕ} {χ : DirichletCharacter ℂ N} {p l t j : ℕ} {a b : ℤ} {g : ℍ → ℂ} {x y R : SL(2, ℤ)}
  {r : ZMod p → ℕ} (z : ℍ) (n : ℕ)

/-! ### The cosets of `Γ₀(N) ∩ Γ⁰(p²)` -/

private lemma mem_Gamma0_of_apply_one_zero_eq (h : x 1 0 = N) : x ∈ Gamma0 N :=
  Gamma0_mem.mpr (h ▸ (Int.cast_natCast N).trans (ZMod.natCast_self N))

private lemma natCast_dvd_of_sq_dvd (h : ((p ^ 2 : ℕ) : ℤ) ∣ a) : (p : ℤ) ∣ a :=
  (Int.natCast_dvd_natCast.mpr (dvd_pow_self p two_ne_zero)).trans h

private lemma not_dvd_apply_zero_one (hp : p.Prime) (h : (p : ℤ) ∣ x 0 0) : ¬(p : ℤ) ∣ x 0 1 := by
  intro h'
  have hdet : x 0 0 * x 1 1 - x 0 1 * x 1 0 = 1 := x.fin_two_mul_sub_mul_eq_one
  refine (Nat.prime_iff_prime_int.mp hp).not_dvd_one ?_
  rw [← hdet]
  exact dvd_sub (dvd_mul_of_dvd_left h _) (dvd_mul_of_dvd_left h' _)

private lemma not_dvd_apply_zero_zero (hp : p.Prime) (hpN : p ∣ N) (hx : x ∈ Gamma0 N) :
    ¬(p : ℤ) ∣ x 0 0 := by
  intro h
  have h10 : (N : ℤ) ∣ x 1 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).mp (Gamma0_mem.mp hx)
  have hdet : x 0 0 * x 1 1 - x 0 1 * x 1 0 = 1 := x.fin_two_mul_sub_mul_eq_one
  refine (Nat.prime_iff_prime_int.mp hp).not_dvd_one ?_
  rw [← hdet]
  exact dvd_sub (dvd_mul_of_dvd_left h _)
    (dvd_mul_of_dvd_right ((Int.natCast_dvd_natCast.mpr hpN).trans h10) _)

private lemma not_dvd_apply_zero_zero_div (hx : (p : ℤ) ∣ x 0 0)
    (hx' : ¬((p ^ 2 : ℕ) : ℤ) ∣ x 0 0) : ¬(p : ℤ) ∣ x 0 0 / p := by
  refine fun h ↦ hx' ?_
  rw [Nat.cast_pow, sq, ← Int.mul_ediv_cancel' hx]
  exact mul_dvd_mul_left _ h

private lemma isCoprime_of_not_dvd (hp : p.Prime) (h : ¬(p : ℤ) ∣ a) : IsCoprime (p : ℤ) a :=
  (Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mpr h

private lemma isCoprime_natCast_of_not_dvd (hp : p.Prime) (h : ¬p ∣ j) : IsCoprime (p : ℤ) j :=
  isCoprime_of_not_dvd hp (Int.natCast_dvd_natCast.not.mpr h)

private lemma isUnit_intCast_of_not_dvd (hp : p.Prime) (h : ¬(p : ℤ) ∣ a) : IsUnit (a : ZMod p) :=
  (ZMod.isUnit_intCast_iff_isCoprime a p).mpr (isCoprime_of_not_dvd hp h)

private lemma isUnit_intCast_sq_of_not_dvd (hp : p.Prime) (h : ¬(p : ℤ) ∣ a) :
    IsUnit (a : ZMod (p ^ 2)) := by
  rw [ZMod.isUnit_intCast_iff_isCoprime, Nat.cast_pow]
  exact (isCoprime_of_not_dvd hp h).pow_left

private lemma dvd_mul_sub_mul_iff {m : ℕ} {c d : ℤ} (hb : IsUnit (b : ZMod m))
    (hd : IsUnit (d : ZMod m)) :
    (m : ℤ) ∣ c * b - d * a ↔ (a : ZMod m) * (b : ZMod m)⁻¹ = (c : ZMod m) * (d : ZMod m)⁻¹ := by
  have hb' : (b : ZMod m) * (b : ZMod m)⁻¹ = 1 := ZMod.mul_inv_of_unit _ hb
  have hd' : (d : ZMod m) * (d : ZMod m)⁻¹ = 1 := ZMod.mul_inv_of_unit _ hd
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · linear_combination (-((b : ZMod m)⁻¹ * (d : ZMod m)⁻¹)) * h -
      ((a : ZMod m) * (b : ZMod m)⁻¹) * hd' + ((c : ZMod m) * (d : ZMod m)⁻¹) * hb'
  · linear_combination (-((b : ZMod m) * (d : ZMod m))) * h + ((a : ZMod m) * (d : ZMod m)) * hb' -
      ((c : ZMod m) * (b : ZMod m)) * hd'

private lemma dvd_apply_zero_zero_of_dvd (hp : p.Prime)
    (h : ((p ^ 2 : ℕ) : ℤ) ∣ y 0 1 * x 0 0 - y 0 0 * x 0 1) (hx : (p : ℤ) ∣ x 0 0) :
    (p : ℤ) ∣ y 0 0 := by
  have h1 : (p : ℤ) ∣ y 0 0 * x 0 1 := by
    simpa using dvd_sub (dvd_mul_of_dvd_right hx (y 0 1)) (natCast_dvd_of_sq_dvd h)
  exact ((Nat.prime_iff_prime_int.mp hp).dvd_or_dvd h1).resolve_right
    (not_dvd_apply_zero_one hp hx)

private lemma sq_dvd_apply_zero_zero_of_sq_dvd (hp : p.Prime)
    (h : ((p ^ 2 : ℕ) : ℤ) ∣ y 0 1 * x 0 0 - y 0 0 * x 0 1) (hx : ((p ^ 2 : ℕ) : ℤ) ∣ x 0 0) :
    ((p ^ 2 : ℕ) : ℤ) ∣ y 0 0 := by
  have hc : IsCoprime ((p ^ 2 : ℕ) : ℤ) (x 0 1) := by
    rw [Nat.cast_pow]
    exact (isCoprime_of_not_dvd hp (not_dvd_apply_zero_one hp (natCast_dvd_of_sq_dvd hx))).pow_left
  exact hc.dvd_of_dvd_mul_right (by simpa using dvd_sub (dvd_mul_of_dvd_right hx (y 0 1)) h)

private lemma sq_dvd_iff_of_dvd (hp : p.Prime) (hx : (p : ℤ) ∣ x 0 0)
    (hx' : ¬((p ^ 2 : ℕ) : ℤ) ∣ x 0 0) (hy : (p : ℤ) ∣ y 0 0) (hy' : ¬((p ^ 2 : ℕ) : ℤ) ∣ y 0 0) :
    ((p ^ 2 : ℕ) : ℤ) ∣ y 0 1 * x 0 0 - y 0 0 * x 0 1 ↔
      ((x 0 1 : ℤ) : ZMod p) * ((x 0 0 / p : ℤ) : ZMod p)⁻¹ =
        ((y 0 1 : ℤ) : ZMod p) * ((y 0 0 / p : ℤ) : ZMod p)⁻¹ := by
  have ex : (p : ℤ) * (x 0 0 / p) = x 0 0 := Int.mul_ediv_cancel' hx
  have ey : (p : ℤ) * (y 0 0 / p) = y 0 0 := Int.mul_ediv_cancel' hy
  have e : y 0 1 * x 0 0 - y 0 0 * x 0 1 = p * (y 0 1 * (x 0 0 / p) - y 0 0 / p * x 0 1) := by
    linear_combination (-y 0 1) * ex + x 0 1 * ey
  rw [e, Nat.cast_pow, sq, mul_dvd_mul_iff_left (Nat.cast_ne_zero.mpr hp.ne_zero)]
  exact dvd_mul_sub_mul_iff (isUnit_intCast_of_not_dvd hp (not_dvd_apply_zero_zero_div hx hx'))
    (isUnit_intCast_of_not_dvd hp (not_dvd_apply_zero_zero_div hy hy'))

variable [Fact p.Prime] in
private lemma intCast_mul_inv_ne_zero (hx : (p : ℤ) ∣ x 0 0) (hx' : ¬((p ^ 2 : ℕ) : ℤ) ∣ x 0 0) :
    ((x 0 1 : ℤ) : ZMod p) * ((x 0 0 / p : ℤ) : ZMod p)⁻¹ ≠ 0 :=
  mul_ne_zero (isUnit_intCast_of_not_dvd Fact.out (not_dvd_apply_zero_one Fact.out hx)).ne_zero
    (inv_ne_zero (isUnit_intCast_of_not_dvd Fact.out (not_dvd_apply_zero_zero_div hx hx')).ne_zero)

private lemma sq_dvd_out_mk (ρ : Gamma0 N) : ((p ^ 2 : ℕ) : ℤ) ∣
    (ρ : SL(2, ℤ)) 0 1 * ((Quotient.mk _ ρ : HalfIntegralHeckeCosets N p).out : SL(2, ℤ)) 0 0 -
      (ρ : SL(2, ℤ)) 0 0 * ((Quotient.mk _ ρ : HalfIntegralHeckeCosets N p).out : SL(2, ℤ)) 0 1 :=
  rightRel_halfIntegralHeckeSubgroup_iff.mp (Quotient.mk_out ρ)

/-! ### The terms at the representatives -/

private lemma weightFactor_eq_pow :
    weightFactor (2 * l + 1) x z = thetaFactor x z ^ (2 * l + 1) := by
  rw [weightFactor, ite_eq_right (Int.not_even_two_mul_add_one l)]
  norm_cast

private lemma natCast_mul_cpow_half (w : ℂ) :
    ((p : ℂ) * w) ^ (1 / 2 : ℂ) = (p : ℂ) ^ (1 / 2 : ℂ) * w ^ (1 / 2 : ℂ) := by
  have h : (((p : ℝ) : ℂ) * w) ^ (1 / 2 : ℂ) = ((p : ℝ) : ℂ) ^ (1 / 2 : ℂ) * w ^ (1 / 2 : ℂ) :=
    ofReal_mul_cpow p.cast_nonneg w _
  rwa [ofReal_natCast] at h

private lemma cpow_half_mul_cpow_half (hp : p ≠ 0) :
    (p : ℂ) ^ (1 / 2 : ℂ) * (p : ℂ) ^ (1 / 2 : ℂ) = p := by
  rw [← cpow_add _ _ (Nat.cast_ne_zero.mpr hp), add_halves, cpow_one]

private lemma halfIntegralHeckeTerm_T_zpow :
    halfIntegralHeckeTerm χ (2 * l + 1) p g (ModularGroup.T ^ b) z =
      g (ofComplex (((z : ℂ) + b) / (p : ℂ) ^ 2)) := by
  have h : thetaFactor (ModularGroup.T ^ b) z = 1 := by
    rw [thetaFactor, ModularGroup.denom_apply, ModularGroup.coe_T_zpow]
    simp [shimuraSymbol, thetaEpsilon]
  rw [halfIntegralHeckeTerm, weightFactor_eq_pow, h, ModularGroup.coe_T_zpow_smul_eq,
    ModularGroup.coe_T_zpow]
  simp

private lemma ne_two_of_not_dvd (h4 : 4 ∣ N) (hpN : ¬p ∣ N) : p ≠ 2 := by
  rintro rfl
  omega

private lemma jacobiSym_sq_eq_one (hp : p.Prime) (h : ¬p ∣ j) : J((j : ℤ) | p) ^ 2 = 1 :=
  jacobiSym.sq_one (Int.isCoprime_iff_gcd_eq_one.mp (isCoprime_natCast_of_not_dvd hp h).symm)

private lemma shimuraSymbol_natCast_left : shimuraSymbol N a = J((N : ℤ) | a.natAbs) :=
  ite_eq_right fun h ↦ not_lt.mpr (Int.natCast_nonneg N) h.1

private lemma natCast_add_mul_mul_sub_one (hp : p.Prime) :
    ((p + N * j * (p - 1) : ℕ) : ℤ) = -(N * j) + p * (1 + N * j) := by
  push_cast [Nat.cast_sub hp.one_le]
  ring1

private lemma jacobiSym_mul_eq (hp : p.Prime) (hp2 : p ≠ 2) (hpN : ¬p ∣ N) (hj : 4 ∣ j) :
    J((p : ℤ) * N | p + N * j * (p - 1)) = J((j : ℤ) | p) := by
  have hodd : Odd p := hp.odd_of_ne_two hp2
  rcases hj with ⟨i, rfl⟩
  have e : p + N * (4 * i) * (p - 1) = p + 4 * N * (i * (p - 1)) := by
    ring1
  have hdodd : Odd (p + N * (4 * i) * (p - 1)) := by
    rw [e]
    exact hodd.add_even ⟨2 * N * (i * (p - 1)), by ring1⟩
  have hdN : (p + N * (4 * i) * (p - 1)) % (4 * N) = p % (4 * N) := by
    rw [e, Nat.add_mul_mod_self_left]
  have hd4 : (p + N * (4 * i) * (p - 1)) % 4 = p % 4 := by
    rw [e, mul_assoc, Nat.add_mul_mod_self_left]
  have hNd : J((N : ℤ) | p + N * (4 * i) * (p - 1)) = J((N : ℤ) | p) := by
    rw [jacobiSym.mod_right' N hdodd, jacobiSym.mod_right' N hodd, hdN]
  have hmod : ((p + N * (4 * i) * (p - 1) : ℕ) : ℤ) % p = (-1 * N * ((4 * i : ℕ) : ℤ)) % p := by
    rw [natCast_add_mul_mul_sub_one hp, Int.add_mul_emod_self_left, neg_one_mul, neg_mul]
  have hdp : J(((p + N * (4 * i) * (p - 1) : ℕ) : ℤ) | p) =
      J(-1 | p) * J((N : ℤ) | p) * J(((4 * i : ℕ) : ℤ) | p) := by
    rw [jacobiSym.mod_left' hmod, jacobiSym.mul_left, jacobiSym.mul_left]
  have hsq : J((N : ℤ) | p) ^ 2 = 1 := jacobiSym_sq_eq_one hp hpN
  rw [jacobiSym.mul_left, hNd]
  rcases Nat.odd_mod_four_iff.mp (Nat.odd_iff.mp hodd) with h1 | h3
  · rw [jacobiSym.quadratic_reciprocity_one_mod_four h1 hdodd, hdp, jacobiSym.at_neg_one hodd,
      ZMod.χ₄_nat_one_mod_four h1]
    linear_combination J(((4 * i : ℕ) : ℤ) | p) * hsq
  · rw [jacobiSym.quadratic_reciprocity_three_mod_four h3 (hd4.trans h3), hdp,
      jacobiSym.at_neg_one hodd, ZMod.χ₄_nat_three_mod_four h3]
    linear_combination J(((4 * i : ℕ) : ℤ) | p) * hsq

private lemma ofComplex_smul_div_sq_eq_smul (hp : p ≠ 0) {w : ℍ} {c : ℂ}
    (hden : (y 1 0 : ℂ) * w + y 1 1 = c * ((x 1 0 : ℂ) * z + x 1 1))
    (hnum : (p : ℂ) ^ 2 * ((y 0 0 : ℂ) * w + y 0 1) = c * ((x 0 0 : ℂ) * z + x 0 1)) :
    ofComplex (((x • z : ℍ) : ℂ) / (p : ℂ) ^ 2) = y • w := by
  ext1
  rw [coe_ofComplex_div_sq _ hp, coe_smul_eq_div x z, coe_smul_eq_div y w, div_div,
    div_eq_div_iff (mul_ne_zero (denomZ_ne_zero x z) (pow_ne_zero 2 (Nat.cast_ne_zero.mpr hp)))
      (denomZ_ne_zero y w), hden]
  linear_combination (-((x 1 0 : ℂ) * z + x 1 1)) * hnum

private lemma halfIntegralHeckeTerm_eq_of_eq_smul (hg : g ∈ halfIntegralWeightSpace χ (2 * l + 1))
    (h4 : 4 ∣ N) (hx : x ∈ Gamma0 N) (hy : y ∈ Gamma0 N) {w : ℍ} {c : ℂ}
    (hxy : ofComplex (((x • z : ℍ) : ℂ) / (p : ℂ) ^ 2) = y • w)
    (hθ : thetaFactor y w = c * thetaFactor x z) : halfIntegralHeckeTerm χ (2 * l + 1) p g x z =
      χ (x 0 0) * χ (y 1 1) * c ^ (2 * l + 1) * g w := by
  have hc : weightFactor (2 * l + 1) y w = c ^ (2 * l + 1) * weightFactor (2 * l + 1) x z := by
    rw [weightFactor_eq_pow, weightFactor_eq_pow, hθ, mul_pow]
  have h : (weightFactor (2 * l + 1) x z)⁻¹ * weightFactor (2 * l + 1) x z = 1 :=
    inv_mul_cancel₀ (weightFactor_ne_zero z (by simp) (Gamma0_le_Gamma0_of_dvd h4 hx))
  rw [halfIntegralHeckeTerm, hxy, hg.2.1 y hy w, hc]
  linear_combination (χ (x 0 0) * χ (y 1 1) * c ^ (2 * l + 1) * g w) * h

variable [Fact p.Prime] in
private lemma halfIntegralHeckeTerm_eq_of_sq_dvd (hg : g ∈ halfIntegralWeightSpace χ (2 * l + 1))
    (h4 : 4 ∣ N) (hpN : ¬p ∣ N) (h00 : R 0 0 = p ^ 2) (h10 : R 1 0 = N) :
    halfIntegralHeckeTerm χ (2 * l + 1) p g R z =
      χ (p ^ 2) * (p : ℂ) ^ (2 * l + 1) * g (natMul (p ^ 2).pos_of_neZero z) := by
  have hp : p.Prime := Fact.out
  have hdet : R 0 0 * R 1 1 - R 0 1 * R 1 0 = 1 := R.fin_two_mul_sub_mul_eq_one
  rw [h00, h10] at hdet
  let γ : SL(2, ℤ) := ⟨!![1, R 0 1; N, p ^ 2 * R 1 1], by
    rw [det_fin_two_of]
    linear_combination hdet⟩
  have g00 : γ 0 0 = 1 := rfl
  have g01 : γ 0 1 = R 0 1 := rfl
  have g10 : γ 1 0 = N := rfl
  have g11 : γ 1 1 = p ^ 2 * R 1 1 := rfl
  set w : ℍ := natMul (p ^ 2).pos_of_neZero z with hw
  have hwc : (w : ℂ) = (p : ℂ) ^ 2 * z := by
    rw [hw, coe_natMul, Nat.cast_pow]
  have hden : (γ 1 0 : ℂ) * w + γ 1 1 = (p : ℂ) ^ 2 * ((R 1 0 : ℂ) * z + R 1 1) := by
    rw [g10, g11, h10, hwc]
    push_cast
    ring1
  have e1 : ofComplex (((R • z : ℍ) : ℂ) / (p : ℂ) ^ 2) = γ • w :=
    ofComplex_smul_div_sq_eq_smul z hp.ne_zero hden (by
      rw [g00, g01, hwc, h00]
      push_cast
      ring1)
  have hu : R 1 1 ≠ 0 := fun h0 ↦ by
    have h1 : (N : ℤ) ∣ 1 := ⟨-R 0 1, by linear_combination -hdet + (p : ℤ) ^ 2 * h0⟩
    have h2 : N = 1 := Nat.dvd_one.mp (Int.natCast_dvd_natCast.mp (by exact_mod_cast h1))
    omega
  have hs : shimuraSymbol (γ 1 0) (γ 1 1) = shimuraSymbol (R 1 0) (R 1 1) := by
    rw [g10, g11, h10, shimuraSymbol_natCast_left, shimuraSymbol_natCast_left, Int.natAbs_mul,
      Int.natAbs_pow, Int.natAbs_natCast,
      jacobiSym.mul_right' _ (pow_ne_zero 2 hp.ne_zero) (Int.natAbs_ne_zero.mpr hu),
      jacobiSym.pow_right, jacobiSym_sq_eq_one hp hpN, one_mul]
  have he : thetaEpsilon (γ 1 1) = thetaEpsilon (R 1 1) := by
    have hm : ((p : ℤ) ^ 2 * R 1 1) % 4 = R 1 1 % 4 := by
      rw [Int.mul_emod,
        Int.sq_emod_four_eq_one_of_odd (hp.odd_of_ne_two (ne_two_of_not_dvd h4 hpN)).natCast,
        one_mul, Int.emod_emod]
    rw [thetaEpsilon, thetaEpsilon, g11, hm]
  have hd : denom γ w = (p : ℂ) * ((p : ℂ) * denom R z) := by
    rw [ModularGroup.denom_apply, ModularGroup.denom_apply, hden]
    ring1
  have hθ : thetaFactor γ w = p * thetaFactor R z := by
    rw [thetaFactor, thetaFactor, hs, he, hd, natCast_mul_cpow_half, natCast_mul_cpow_half]
    linear_combination ((shimuraSymbol (R 1 0) (R 1 1) : ℂ) * (thetaEpsilon (R 1 1))⁻¹ *
      denom R z ^ (1 / 2 : ℂ)) * cpow_half_mul_cpow_half hp.ne_zero
  have hχ : χ ((R 0 0 : ℤ) : ZMod N) * χ ((γ 1 1 : ℤ) : ZMod N) = χ (p ^ 2) := by
    have hc : ((R 0 0 * γ 1 1 : ℤ) : ZMod N) = (((p : ℤ) ^ 2 : ℤ) : ZMod N) :=
      (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mpr ⟨-R 0 1 * p ^ 2, by
        rw [h00, g11]
        linear_combination (-(p : ℤ) ^ 2) * hdet⟩
    rw [← map_mul, ← Int.cast_mul, hc, Int.cast_pow, Int.cast_natCast]
  rw [halfIntegralHeckeTerm_eq_of_eq_smul z hg h4 (mem_Gamma0_of_apply_one_zero_eq h10)
    (mem_Gamma0_of_apply_one_zero_eq g10) e1 hθ, hχ]

variable [Fact p.Prime] in
private lemma halfIntegralHeckeTerm_eq_of_dvd (hg : g ∈ halfIntegralWeightSpace χ (2 * l + 1))
    (h4 : 4 ∣ N) (hpN : ¬p ∣ N) (hj : 4 ∣ j) (hpj : ¬p ∣ j) {α m : ℤ} (h00 : R 0 0 = p * α)
    (h01 : R 0 1 = α * j - p * m) (h10 : R 1 0 = N) (h11 : R 1 1 = (1 + N * j : ℕ)) :
    halfIntegralHeckeTerm χ (2 * l + 1) p g R z =
      χ p * ((thetaEpsilon p)⁻¹ * (p : ℂ) ^ (1 / 2 : ℂ)) ^ (2 * l + 1) *
          (((J((j : ℤ) | p) : ℤ) : ℂ) * g (ofComplex ((z : ℂ) + j / p))) := by
  have hp : p.Prime := Fact.out
  have hdet : R 0 0 * R 1 1 - R 0 1 * R 1 0 = 1 := R.fin_two_mul_sub_mul_eq_one
  rw [h00, h01, h10, h11] at hdet
  push_cast at hdet
  have hbez : α * ((p + N * j * (p - 1) : ℕ) : ℤ) + m * (p * N) = 1 := by
    rw [natCast_add_mul_mul_sub_one hp]
    linear_combination hdet
  let γ : SL(2, ℤ) := ⟨!![α, -m; p * N, ((p + N * j * (p - 1) : ℕ) : ℤ)], by
    rw [det_fin_two_of]
    linear_combination hbez⟩
  have g00 : γ 0 0 = α := rfl
  have g01 : γ 0 1 = -m := rfl
  have g10 : γ 1 0 = p * N := rfl
  have g11 : γ 1 1 = ((p + N * j * (p - 1) : ℕ) : ℤ) := rfl
  have hγ : γ ∈ Gamma0 N := by
    rw [Gamma0_mem, g10]
    simp
  have him : 0 < ((z : ℂ) + j / p).im := by
    simpa using z.im_pos
  set w : ℍ := ofComplex ((z : ℂ) + j / p) with hw
  have hwc : (w : ℂ) = (z : ℂ) + j / p := by
    rw [hw, ofComplex_apply_of_im_pos him]
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hden : (γ 1 0 : ℂ) * w + γ 1 1 = p * ((R 1 0 : ℂ) * z + R 1 1) := by
    rw [g10, g11, h10, h11, hwc, natCast_add_mul_mul_sub_one hp]
    push_cast
    field_simp
    ring1
  have e1 : ofComplex (((R • z : ℍ) : ℂ) / (p : ℂ) ^ 2) = γ • w :=
    ofComplex_smul_div_sq_eq_smul z hp.ne_zero hden (by
      rw [g00, g01, hwc, h00, h01]
      push_cast
      field_simp
      ring1)
  have hs : shimuraSymbol (γ 1 0) (γ 1 1) = J((j : ℤ) | p) := by
    rw [shimuraSymbol, g10, g11, ite_eq_right fun hc ↦ not_lt.mpr (Nat.cast_nonneg _) hc.2,
      Int.natAbs_natCast, jacobiSym_mul_eq hp (ne_two_of_not_dvd h4 hpN) hpN hj]
  have he : thetaEpsilon (γ 1 1) = thetaEpsilon p := by
    have hm : ((p + N * j * (p - 1) : ℕ) : ℤ) % 4 = (p : ℤ) % 4 := by
      rcases h4 with ⟨N', rfl⟩
      have e : ((p + 4 * N' * j * (p - 1) : ℕ) : ℤ) = p + 4 * ((N' * j * (p - 1) : ℕ) : ℤ) := by
        push_cast
        ring1
      rw [e, Int.add_mul_emod_self_left]
    rw [thetaEpsilon, thetaEpsilon, g11, hm]
  have hsR : shimuraSymbol (R 1 0) (R 1 1) = 1 := by
    rcases hj with ⟨i, rfl⟩
    have e' : 1 + N * (4 * i) = 1 + 4 * N * i := by
      ring1
    have e : (1 + N * (4 * i)) % (4 * N) = 1 := by
      rw [e', Nat.add_mul_mod_self_left, Nat.one_mod_eq_one.mpr (by omega)]
    rw [h10, shimuraSymbol_natCast_left, h11, Int.natAbs_natCast,
      jacobiSym.mod_right' N ⟨2 * N * i, by ring1⟩, e, jacobiSym.one_right]
  have heR : thetaEpsilon (R 1 1) = 1 := by
    rcases hj with ⟨i, rfl⟩
    have e : ((1 + N * (4 * i) : ℕ) : ℤ) = 1 + 4 * ((N * i : ℕ) : ℤ) := by
      push_cast
      ring1
    rw [thetaEpsilon, h11, e, Int.add_mul_emod_self_left]
    exact ite_eq_left rfl
  have hθ : thetaFactor γ w = ((J((j : ℤ) | p) : ℤ) : ℂ) *
      ((thetaEpsilon p)⁻¹ * (p : ℂ) ^ (1 / 2 : ℂ)) * thetaFactor R z := by
    have hd : denom γ w = (p : ℂ) * denom R z := by
      rw [ModularGroup.denom_apply, ModularGroup.denom_apply, hden]
    rw [thetaFactor, thetaFactor, hsR, heR, hs, he, hd, natCast_mul_cpow_half]
    push_cast
    ring1
  have hJ2 : ((J((j : ℤ) | p) : ℤ) : ℂ) ^ 2 = 1 := mod_cast jacobiSym_sq_eq_one hp hpj
  have hJ : ((J((j : ℤ) | p) : ℤ) : ℂ) ^ (2 * l + 1) = J((j : ℤ) | p) := by
    rw [pow_succ, pow_mul, hJ2, one_pow, one_mul]
  have hχ : χ ((R 0 0 : ℤ) : ZMod N) * χ ((γ 1 1 : ℤ) : ZMod N) = χ p := by
    have hc : ((R 0 0 * γ 1 1 : ℤ) : ZMod N) = ((p : ℤ) : ZMod N) :=
      (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mpr ⟨m * p * p, by
        rw [h00, g11]
        linear_combination (-(p : ℤ)) * hbez⟩
    rw [← map_mul, ← Int.cast_mul, hc, Int.cast_natCast]
  rw [halfIntegralHeckeTerm_eq_of_eq_smul z hg h4 (mem_Gamma0_of_apply_one_zero_eq h10) hγ e1 hθ,
    hχ, mul_pow, hJ]
  ring1

/-! ### The sums over the three kinds of cosets -/

variable [Fact p.Prime] in
private lemma sum_filter_not_dvd (hg : g ∈ halfIntegralWeightSpace χ (2 * l + 1)) (h4 : 4 ∣ N) :
    ∑ q : HalfIntegralHeckeCosets N p with ¬(p : ℤ) ∣ (q.out : SL(2, ℤ)) 0 0,
      halfIntegralHeckeTerm χ (2 * l + 1) p g q.out z =
        ∑ c : ZMod (p ^ 2), g (ofComplex (((z : ℂ) + (c.val : ℤ)) / (p : ℂ) ^ 2)) := by
  have hp : p.Prime := Fact.out
  have hT (k : ℤ) : ModularGroup.T ^ k ∈ Gamma0 N := by
    rw [Gamma0_mem, ModularGroup.coe_T_zpow]
    simp
  have hT00 (k : ℤ) : (ModularGroup.T ^ k : SL(2, ℤ)) 0 0 = 1 := by
    simp [ModularGroup.coe_T_zpow]
  have hT01 (k : ℤ) : (ModularGroup.T ^ k : SL(2, ℤ)) 0 1 = k := by
    simp [ModularGroup.coe_T_zpow]
  have hu (k : ℤ) : IsUnit (((ModularGroup.T ^ k : SL(2, ℤ)) 0 0 : ℤ) : ZMod (p ^ 2)) := by
    rw [hT00, Int.cast_one]
    exact isUnit_one
  have he (c : ZMod (p ^ 2)) :
      (((ModularGroup.T ^ (c.val : ℤ) : SL(2, ℤ)) 0 1 : ℤ) : ZMod (p ^ 2)) *
          (((ModularGroup.T ^ (c.val : ℤ) : SL(2, ℤ)) 0 0 : ℤ) : ZMod (p ^ 2))⁻¹ = c := by
    rw [hT00, hT01, Int.cast_one, ZMod.inv_one, mul_one, Int.cast_natCast, ZMod.natCast_zmod_val]
  refine Finset.sum_bij (fun q _ ↦ (((q.out : SL(2, ℤ)) 0 1 : ℤ) : ZMod (p ^ 2)) *
      (((q.out : SL(2, ℤ)) 0 0 : ℤ) : ZMod (p ^ 2))⁻¹) (fun _ _ ↦ Finset.mem_univ _)
    (fun q₁ hq₁ q₂ hq₂ h ↦ ?_) (fun c _ ↦ ?_) fun q hq ↦ ?_
  · rw [Finset.mem_filter] at hq₁ hq₂
    exact Quotient.out_equiv_out.mp (rightRel_halfIntegralHeckeSubgroup_iff.mpr
      ((dvd_mul_sub_mul_iff (isUnit_intCast_sq_of_not_dvd hp hq₁.2)
        (isUnit_intCast_sq_of_not_dvd hp hq₂.2)).mpr h))
  · let x : Gamma0 N := ⟨ModularGroup.T ^ (c.val : ℤ), hT _⟩
    let q : HalfIntegralHeckeCosets N p := Quotient.mk _ x
    have hq : ¬(p : ℤ) ∣ (q.out : SL(2, ℤ)) 0 0 := fun h ↦ by
      have h1 : (p : ℤ) ∣ (ModularGroup.T ^ (c.val : ℤ) : SL(2, ℤ)) 0 0 :=
        dvd_apply_zero_zero_of_dvd hp (sq_dvd_out_mk x) h
      rw [hT00] at h1
      exact (Nat.prime_iff_prime_int.mp hp).not_dvd_one h1
    exact ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩, ((dvd_mul_sub_mul_iff
      (isUnit_intCast_sq_of_not_dvd hp hq) (hu _)).mp (sq_dvd_out_mk x)).trans (he c)⟩
  · rw [Finset.mem_filter] at hq
    let x : Gamma0 N := ⟨ModularGroup.T ^ (((((q.out : SL(2, ℤ)) 0 1 : ℤ) : ZMod (p ^ 2)) *
      (((q.out : SL(2, ℤ)) 0 0 : ℤ) : ZMod (p ^ 2))⁻¹).val : ℤ), hT _⟩
    have hrel : QuotientGroup.rightRel (halfIntegralHeckeSubgroup N p) x q.out :=
      rightRel_halfIntegralHeckeSubgroup_iff.mpr
        ((dvd_mul_sub_mul_iff (hu _) (isUnit_intCast_sq_of_not_dvd hp hq.2)).mpr (he _))
    rw [halfIntegralHeckeTerm_eq_of_rel z hg (by simp) h4 hp.ne_zero hrel]
    exact halfIntegralHeckeTerm_T_zpow z

variable [Fact p.Prime] in
private lemma sum_filter_sq_dvd (hg : g ∈ halfIntegralWeightSpace χ (2 * l + 1)) (h4 : 4 ∣ N)
    (hpN : ¬p ∣ N) : ∑ q ∈ (Finset.univ.filter fun q : HalfIntegralHeckeCosets N p ↦
      (p : ℤ) ∣ (q.out : SL(2, ℤ)) 0 0).filter fun q ↦ ((p ^ 2 : ℕ) : ℤ) ∣ (q.out : SL(2, ℤ)) 0 0,
      halfIntegralHeckeTerm χ (2 * l + 1) p g q.out z =
        χ (p ^ 2) * (p : ℂ) ^ (2 * l + 1) * g (natMul (p ^ 2).pos_of_neZero z) := by
  have hp : p.Prime := Fact.out
  have hc : IsCoprime ((p : ℤ) ^ 2) N := (isCoprime_natCast_of_not_dvd hp hpN).pow_left
  rcases hc with ⟨u, v, huv⟩
  let R : SL(2, ℤ) := ⟨!![(p : ℤ) ^ 2, -v; N, u], by
    rw [det_fin_two_of]
    linear_combination huv⟩
  let x : Gamma0 N := ⟨R, mem_Gamma0_of_apply_one_zero_eq rfl⟩
  let q₀ : HalfIntegralHeckeCosets N p := Quotient.mk _ x
  have hx : ((p ^ 2 : ℕ) : ℤ) ∣ (x : SL(2, ℤ)) 0 0 := dvd_of_eq (p.cast_pow 2)
  have hrel : QuotientGroup.rightRel (halfIntegralHeckeSubgroup N p) x q₀.out :=
    Quotient.exact q₀.out_eq.symm
  have hq₀ : ((p ^ 2 : ℕ) : ℤ) ∣ (q₀.out : SL(2, ℤ)) 0 0 :=
    sq_dvd_apply_zero_zero_of_sq_dvd hp (rightRel_halfIntegralHeckeSubgroup_iff.mp hrel) hx
  rw [Finset.sum_eq_single_of_mem q₀ (Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, natCast_dvd_of_sq_dvd hq₀⟩, hq₀⟩)
    fun q hq hne ↦ absurd ?_ hne, halfIntegralHeckeTerm_eq_of_rel z hg (by simp) h4 hp.ne_zero hrel]
  · exact halfIntegralHeckeTerm_eq_of_sq_dvd z hg h4 hpN rfl rfl
  · rw [Finset.mem_filter] at hq
    rw [← q.out_eq]
    exact Quotient.sound (rightRel_halfIntegralHeckeSubgroup_iff.mpr
      (dvd_sub (dvd_mul_of_dvd_right hq.2 _) (dvd_mul_of_dvd_left hx _)))

variable [Fact p.Prime] in
private lemma sum_filter_not_sq_dvd (hg : g ∈ halfIntegralWeightSpace χ (2 * l + 1)) (h4 : 4 ∣ N)
    (hpN : ¬p ∣ N) (hr4 : ∀ s, 4 ∣ r s) (hr : ∀ s, (r s : ZMod p) = s) :
    ∑ q ∈ (Finset.univ.filter fun q : HalfIntegralHeckeCosets N p ↦
      (p : ℤ) ∣ (q.out : SL(2, ℤ)) 0 0).filter fun q ↦ ¬((p ^ 2 : ℕ) : ℤ) ∣ (q.out : SL(2, ℤ)) 0 0,
      halfIntegralHeckeTerm χ (2 * l + 1) p g q.out z =
        χ p * ((thetaEpsilon p)⁻¹ * (p : ℂ) ^ (1 / 2 : ℂ)) ^ (2 * l + 1) * ∑ s : ZMod p with s ≠ 0,
          ((J((r s : ℤ) | p) : ℤ) : ℂ) * g (ofComplex ((z : ℂ) + r s / p)) := by
  have hp : p.Prime := Fact.out
  have hp0 : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hpN' : IsCoprime (p : ℤ) N := isCoprime_natCast_of_not_dvd hp hpN
  have key (s : ZMod p) (hs : s ≠ 0) : ∃ x : Gamma0 N, (p : ℤ) ∣ (x : SL(2, ℤ)) 0 0 ∧
      ¬((p ^ 2 : ℕ) : ℤ) ∣ (x : SL(2, ℤ)) 0 0 ∧
      (((x : SL(2, ℤ)) 0 1 : ℤ) : ZMod p) * (((x : SL(2, ℤ)) 0 0 / p : ℤ) : ZMod p)⁻¹ = s ∧
      halfIntegralHeckeTerm χ (2 * l + 1) p g x z =
        χ p * ((thetaEpsilon p)⁻¹ * (p : ℂ) ^ (1 / 2 : ℂ)) ^ (2 * l + 1) *
            (((J((r s : ℤ) | p) : ℤ) : ℂ) * g (ofComplex ((z : ℂ) + r s / p))) := by
    have hph : ¬p ∣ r s := fun hd ↦ hs ((hr s).symm.trans ((ZMod.natCast_eq_zero_iff _ _).mpr hd))
    have hph' : IsCoprime (r s : ℤ) p := (isCoprime_natCast_of_not_dvd hp hph).symm
    have e2 : ((p + N * r s * (p - 1) : ℕ) : ℤ) = -(N * r s) + p * (1 + N * r s) :=
      natCast_add_mul_mul_sub_one hp
    have e1 : ((p + N * r s * (p - 1) : ℕ) : ℤ) = p + N * (r s * ((p : ℤ) - 1)) := by
      rw [e2]
      ring1
    have hc : IsCoprime ((p + N * r s * (p - 1) : ℕ) : ℤ) (p * N) := by
      refine IsCoprime.mul_right ?_ ?_
      · rw [e2]
        exact (hpN'.symm.mul_left hph').neg_left.add_mul_left_left _
      · rw [e1]
        exact hpN'.add_mul_left_left _
    rcases hc with ⟨α, m, hbez⟩
    let R : SL(2, ℤ) := ⟨!![p * α, α * r s - p * m; N, ((1 + N * r s : ℕ) : ℤ)], by
      rw [det_fin_two_of]
      push_cast
      linear_combination hbez - α * e2⟩
    have hα : ¬(p : ℤ) ∣ α := fun hd ↦ (Nat.prime_iff_prime_int.mp hp).not_dvd_one <| by
      rw [← hbez]
      exact dvd_add (dvd_mul_of_dvd_left hd _) (dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
    have hinv : ((α * r s - p * m : ℤ) : ZMod p) * ((p * α / p : ℤ) : ZMod p)⁻¹ = s := by
      have hαu : (α : ZMod p) * (α : ZMod p)⁻¹ = 1 :=
        ZMod.mul_inv_of_unit _ (isUnit_intCast_of_not_dvd hp hα)
      rw [Int.mul_ediv_cancel_left α hp0]
      push_cast [ZMod.natCast_self, hr]
      linear_combination s * hαu
    refine ⟨⟨R, mem_Gamma0_of_apply_one_zero_eq rfl⟩, dvd_mul_right _ _, fun hd ↦ hα ?_, hinv,
      halfIntegralHeckeTerm_eq_of_dvd z hg h4 hpN (hr4 s) hph rfl rfl rfl rfl⟩
    rw [Nat.cast_pow, sq] at hd
    exact (mul_dvd_mul_iff_left hp0).mp hd
  rw [Finset.mul_sum]
  refine Finset.sum_bij (fun q _ ↦ (((q.out : SL(2, ℤ)) 0 1 : ℤ) : ZMod p) *
      (((q.out : SL(2, ℤ)) 0 0 / p : ℤ) : ZMod p)⁻¹) (fun q hq ↦ ?_) (fun q₁ hq₁ q₂ hq₂ h ↦ ?_)
    (fun s hs ↦ ?_) fun q hq ↦ ?_
  · rw [Finset.mem_filter, Finset.mem_filter] at hq
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, intCast_mul_inv_ne_zero hq.1.2 hq.2⟩
  · rw [Finset.mem_filter, Finset.mem_filter] at hq₁ hq₂
    exact Quotient.out_equiv_out.mp (rightRel_halfIntegralHeckeSubgroup_iff.mpr
      ((sq_dvd_iff_of_dvd hp hq₁.1.2 hq₁.2 hq₂.1.2 hq₂.2).mpr h))
  · rcases key s (Finset.mem_filter.mp hs).2 with ⟨x, hx, hx', hxs, -⟩
    let q : HalfIntegralHeckeCosets N p := Quotient.mk _ x
    have h2 : ((p ^ 2 : ℕ) : ℤ) ∣ (q.out : SL(2, ℤ)) 0 1 * (x : SL(2, ℤ)) 0 0 -
        (q.out : SL(2, ℤ)) 0 0 * (x : SL(2, ℤ)) 0 1 :=
      rightRel_halfIntegralHeckeSubgroup_iff.mp (Quotient.exact q.out_eq.symm)
    have hq : (p : ℤ) ∣ (q.out : SL(2, ℤ)) 0 0 := dvd_apply_zero_zero_of_dvd hp h2 hx
    have hq' : ¬((p ^ 2 : ℕ) : ℤ) ∣ (q.out : SL(2, ℤ)) 0 0 := fun hd ↦
      hx' (sq_dvd_apply_zero_zero_of_sq_dvd hp (sq_dvd_out_mk x) hd)
    exact ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩, hq'⟩,
      ((sq_dvd_iff_of_dvd hp hx hx' hq hq').mp h2).symm.trans hxs⟩
  · rw [Finset.mem_filter, Finset.mem_filter] at hq
    rcases key _ (intCast_mul_inv_ne_zero hq.1.2 hq.2) with ⟨x, hx, hx', hxs, hxt⟩
    have hrel : QuotientGroup.rightRel (halfIntegralHeckeSubgroup N p) x q.out :=
      rightRel_halfIntegralHeckeSubgroup_iff.mpr ((sq_dvd_iff_of_dvd hp hx hx' hq.1.2 hq.2).mpr hxs)
    rw [halfIntegralHeckeTerm_eq_of_rel z hg (by simp) h4 hp.ne_zero hrel, hxt]

/-! ### The `q`-expansions of the three sums -/

variable [NeZero p] in
private lemma sum_cexp_eq :
    ∑ c : ZMod (p ^ 2), cexp (2 * π * I * n * ((c.val : ℤ) : ℂ) / (p : ℂ) ^ 2) =
      if p ^ 2 ∣ n then (p : ℂ) ^ 2 else 0 := by
  have h (c : ZMod (p ^ 2)) : cexp (2 * π * I * n * ((c.val : ℤ) : ℂ) / (p : ℂ) ^ 2) =
      ZMod.stdAddChar (c * (n : ZMod (p ^ 2))) := by
    have e : c * (n : ZMod (p ^ 2)) = (((c.val * n : ℕ) : ℤ) : ZMod (p ^ 2)) := by
      simp
    rw [e, ZMod.stdAddChar_coe]
    push_cast
    congr 1
    ring1
  rw [Finset.sum_congr rfl fun c _ ↦ h c, AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar _),
    ZMod.card]
  by_cases hn : p ^ 2 ∣ n
  · rw [ite_eq_left ((ZMod.natCast_eq_zero_iff _ _).mpr hn), ite_eq_left hn, Nat.cast_pow]
  · rw [ite_eq_right (mt (ZMod.natCast_eq_zero_iff _ _).mp hn), ite_eq_right hn, Nat.cast_zero]

variable [NeZero p] in
private lemma hasSum_sum_zmod (hg : g ∈ halfIntegralWeightCuspSpace χ (2 * l + 1)) :
    HasSum (fun n : ℕ ↦ (p : ℂ) ^ 2 * (qExpansion 1 g).coeff (p ^ 2 * n) * cexp (2 * π * I * n * z))
      (∑ c : ZMod (p ^ 2), g (ofComplex (((z : ℂ) + (c.val : ℤ)) / (p : ℂ) ^ 2))) := by
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  have hc (c : ZMod (p ^ 2)) : HasSum (fun m : ℕ ↦ (qExpansion 1 g).coeff m *
      cexp (2 * π * I * m * (((z : ℂ) + (c.val : ℤ)) / (p : ℂ) ^ 2)))
      (g (ofComplex (((z : ℂ) + (c.val : ℤ)) / (p : ℂ) ^ 2))) := by
    rw [← ModularGroup.coe_T_zpow_smul_eq]
    exact (hasSum_qExpansion_of_mem_halfIntegralWeightCuspSpace g hg _).congr_fun fun m ↦ by
      rw [coe_ofComplex_div_sq _ (NeZero.ne p)]
  have hF (m : ℕ) : (qExpansion 1 g).coeff m * cexp (2 * π * I * m * z / (p : ℂ) ^ 2) *
      (if p ^ 2 ∣ m then (p : ℂ) ^ 2 else 0) = ∑ c : ZMod (p ^ 2), (qExpansion 1 g).coeff m *
          cexp (2 * π * I * m * (((z : ℂ) + (c.val : ℤ)) / (p : ℂ) ^ 2)) := by
    rw [← sum_cexp_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    have e : 2 * π * I * m * (((z : ℂ) + (c.val : ℤ)) / (p : ℂ) ^ 2) =
        2 * π * I * m * z / (p : ℂ) ^ 2 + 2 * π * I * m * ((c.val : ℤ) : ℂ) / (p : ℂ) ^ 2 := by
      ring1
    rw [e, Complex.exp_add]
    ring1
  refine (((mul_right_injective₀ (pow_ne_zero 2 (NeZero.ne p))).hasSum_iff fun m hm ↦ ?_).mpr
    ((hasSum_sum fun c _ ↦ hc c).congr_fun hF)).congr_fun fun n ↦ ?_
  · rw [ite_eq_right fun ⟨n, hn⟩ ↦ hm ⟨n, hn.symm⟩, mul_zero]
  · dsimp only [Function.comp_apply]
    have e : 2 * π * I * ((p ^ 2 * n : ℕ) : ℂ) * z / (p : ℂ) ^ 2 = 2 * π * I * n * z := by
      push_cast
      field_simp
    rw [ite_eq_left (dvd_mul_right _ _), e]
    ring1

variable [NeZero N] [NeZero p] in
private lemma hasSum_natMul (hg : g ∈ halfIntegralWeightCuspSpace χ (2 * l + 1)) (h4 : 4 ∣ N) :
    HasSum (fun n : ℕ ↦ (if p ^ 2 ∣ n then (qExpansion 1 g).coeff (n / p ^ 2) else 0) *
        cexp (2 * π * I * n * z)) (g (natMul (p ^ 2).pos_of_neZero z)) := by
  simpa only [coeff_qExpansion_comp_natMul h4 _ hg, Function.comp_apply] using
    hasSum_qExpansion_of_mem_halfIntegralWeightCuspSpace _
      (comp_natMul_mem_halfIntegralWeightCuspSpace h4 (p ^ 2).pos_of_neZero hg) z

variable [Fact p.Prime] in
private lemma quadraticGaussSum_one_eq_mul (hp2 : p ≠ 2) :
    ZMod.quadraticGaussSum 1 p = thetaEpsilon p * (p : ℂ) ^ (1 / 2 : ℂ) := by
  have hσ : (p : ℂ) ^ (1 / 2 : ℂ) = (Real.sqrt p : ℂ) := by
    rw [← ofReal_natCast, ← ofReal_ofNat, ← ofReal_one, ← ofReal_div,
      ← ofReal_cpow (Nat.cast_nonneg _), ← Real.sqrt_eq_rpow]
  rcases Nat.odd_mod_four_iff.mp (Nat.odd_iff.mp ((Fact.out : p.Prime).odd_of_ne_two hp2)) with
    h | h
  · have h' : (p : ℤ) % 4 = 1 := by
      omega
    rw [ZMod.quadraticGaussSum_one_of_mod_four_eq_one p h, thetaEpsilon, ite_eq_left h', one_mul,
      hσ]
  · have h' : ¬(p : ℤ) % 4 = 1 := by
      omega
    rw [ZMod.quadraticGaussSum_one_of_mod_four_eq_three p h, thetaEpsilon, ite_eq_right h', hσ]

variable [Fact p.Prime] in
private lemma sum_jacobiSym_mul_cexp (hp2 : p ≠ 2) (hr : ∀ s, (r s : ZMod p) = s) :
    ∑ s : ZMod p with s ≠ 0, ((J((r s : ℤ) | p) : ℤ) : ℂ) * cexp (2 * π * I * n * r s / p) =
      ((J((n : ℤ) | p) : ℤ) : ℂ) * (thetaEpsilon p * (p : ℂ) ^ (1 / 2 : ℂ)) := by
  have hF : ringChar (ZMod p) ≠ 2 := by
    rwa [ZMod.ringChar_zmod_n]
  have hψ : (ZMod.stdAddChar : AddChar (ZMod p) ℂ) ≠ 1 := by
    simpa using ZMod.isPrimitive_stdAddChar p one_ne_zero
  have hterm (s : ZMod p) : ((J((r s : ℤ) | p) : ℤ) : ℂ) * cexp (2 * π * I * n * r s / p) =
      (quadraticChar (ZMod p) s : ℂ) * ZMod.stdAddChar (s * (n : ZMod p)) := by
    have e : s * (n : ZMod p) = (((r s * n : ℕ) : ℤ) : ZMod p) := by
      push_cast
      rw [hr]
    rw [← legendreSym.to_jacobiSym, legendreSym, Int.cast_natCast, hr, e, ZMod.stdAddChar_coe]
    push_cast
    congr 2
    ring1
  rw [Finset.sum_congr rfl fun s _ ↦ hterm s, Finset.sum_filter_of_ne fun s _ hs ↦ ?_,
    TauCeti.sum_quadraticChar_mul_addChar_mul hF hψ, ← quadraticGaussSum_one_eq_mul hp2,
    ← legendreSym.to_jacobiSym, legendreSym, Int.cast_natCast, TauCeti.quadraticExpSum_def,
    ZMod.quadraticGaussSum, Int.cast_one]
  rintro rfl
  simp at hs

variable [Fact p.Prime] in
private lemma hasSum_sum_jacobiSym (hg : g ∈ halfIntegralWeightCuspSpace χ (2 * l + 1))
    (hp2 : p ≠ 2) (hr : ∀ s, (r s : ZMod p) = s) : HasSum (fun n : ℕ ↦ ((J((n : ℤ) | p) : ℤ) : ℂ) *
        (thetaEpsilon p * (p : ℂ) ^ (1 / 2 : ℂ)) * (qExpansion 1 g).coeff n *
        cexp (2 * π * I * n * z)) (∑ s : ZMod p with s ≠ 0,
          ((J((r s : ℤ) | p) : ℤ) : ℂ) * g (ofComplex ((z : ℂ) + r s / p))) := by
  have hs (s : ZMod p) : HasSum (fun n : ℕ ↦ ((J((r s : ℤ) | p) : ℤ) : ℂ) *
      ((qExpansion 1 g).coeff n * cexp (2 * π * I * n * ((z : ℂ) + r s / p))))
      (((J((r s : ℤ) | p) : ℤ) : ℂ) * g (ofComplex ((z : ℂ) + r s / p))) := by
    have him : 0 < ((z : ℂ) + r s / p).im := by
      simpa using z.im_pos
    rw [ofComplex_apply_of_im_pos him]
    exact (hasSum_qExpansion_of_mem_halfIntegralWeightCuspSpace g hg ⟨_, him⟩).mul_left _
  refine (hasSum_sum fun s _ ↦ hs s).congr_fun fun n ↦ ?_
  have e (s : ZMod p) : ((J((r s : ℤ) | p) : ℤ) : ℂ) * ((qExpansion 1 g).coeff n *
      cexp (2 * π * I * n * ((z : ℂ) + r s / p))) = (qExpansion 1 g).coeff n *
          cexp (2 * π * I * n * z) *
          (((J((r s : ℤ) | p) : ℤ) : ℂ) * cexp (2 * π * I * n * r s / p)) := by
    have ex :
        2 * π * I * n * ((z : ℂ) + r s / p) = 2 * π * I * n * z + 2 * π * I * n * r s / p := by
      ring1
    rw [ex, Complex.exp_add]
    ring1
  rw [Finset.sum_congr rfl fun s _ ↦ e s, ← Finset.mul_sum, sum_jacobiSym_mul_cexp n hp2 hr]
  ring1

variable (l) in
private lemma inv_sq_mul_thetaEpsilon (hp : p.Prime) (hp2 : p ≠ 2) : ((p : ℂ) ^ 2)⁻¹ *
    (((thetaEpsilon p)⁻¹ * (p : ℂ) ^ (1 / 2 : ℂ)) ^ (2 * l + 1) *
        (thetaEpsilon p * (p : ℂ) ^ (1 / 2 : ℂ))) =
      ((J(-1 | p) : ℤ) : ℂ) ^ l * (p : ℂ) ^ ((l : ℤ) - 1) := by
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hσ : (p : ℂ) ^ (1 / 2 : ℂ) * (p : ℂ) ^ (1 / 2 : ℂ) = p := cpow_half_mul_cpow_half hp.ne_zero
  have hP : (p : ℂ) * (p : ℂ)⁻¹ = 1 := mul_inv_cancel₀ hp0
  have hεJ : thetaEpsilon p * thetaEpsilon p * ((J(-1 | p) : ℤ) : ℂ) = 1 := by
    have hodd : Odd p := hp.odd_of_ne_two hp2
    rw [jacobiSym.at_neg_one hodd, thetaEpsilon]
    rcases Nat.odd_mod_four_iff.mp (Nat.odd_iff.mp hodd) with h | h
    · have h' : (p : ℤ) % 4 = 1 := by
        omega
      rw [ZMod.χ₄_nat_one_mod_four h, ite_eq_left h']
      norm_num
    · have h' : ¬(p : ℤ) % 4 = 1 := by
        omega
      rw [ZMod.χ₄_nat_three_mod_four h, ite_eq_right h']
      push_cast
      linear_combination -I_sq
  have hε : thetaEpsilon p * (thetaEpsilon p)⁻¹ = 1 := mul_inv_cancel₀ fun h ↦ by
    simp [h] at hεJ
  have hc : ((thetaEpsilon p)⁻¹ * (p : ℂ) ^ (1 / 2 : ℂ)) ^ 2 = ((J(-1 | p) : ℤ) : ℂ) * p := by
    linear_combination (p : ℂ) ^ (1 / 2 : ℂ) * (p : ℂ) ^ (1 / 2 : ℂ) * ((J(-1 | p) : ℤ) : ℂ) *
      ((thetaEpsilon p)⁻¹ * thetaEpsilon p + 1) * hε -
      (p : ℂ) ^ (1 / 2 : ℂ) * (p : ℂ) ^ (1 / 2 : ℂ) * (thetaEpsilon p)⁻¹ ^ 2 * hεJ +
      ((J(-1 | p) : ℤ) : ℂ) * hσ
  rw [pow_succ _ (2 * l), pow_mul, hc, zpow_sub₀ hp0, zpow_natCast, zpow_one, mul_pow]
  linear_combination ((p : ℂ)⁻¹ ^ 2 * ((J(-1 | p) : ℤ) : ℂ) ^ l * (p : ℂ) ^ l *
    (p : ℂ) ^ (1 / 2 : ℂ) * (p : ℂ) ^ (1 / 2 : ℂ)) * hε +
    ((p : ℂ)⁻¹ ^ 2 * ((J(-1 | p) : ℤ) : ℂ) ^ l * (p : ℂ) ^ l) * hσ +
    (((J(-1 | p) : ℤ) : ℂ) ^ l * (p : ℂ) ^ l * (p : ℂ)⁻¹) * hP

/-! ### The `q`-expansion of `T(p²) g` -/

/-- **Shimura's Theorem 1.7** (LMFDB `mf.half_integral_weight.shimura_decomposition`): for
`g = ∑ a(n) qⁿ ∈ S_{k/2}(N, χ)`, `k = 2 l + 1`, and a prime `p`, `T(p²) g = ∑ b(n) qⁿ` with
`b(n) = a(p² n) + χ(p) ((-1)^l n / p) p^(l - 1) a(n) + χ(p²) p^(k - 2) a(n / p²)`. -/
lemma hasSum_halfIntegralHeckeFun (hg : g ∈ halfIntegralWeightCuspSpace χ (2 * l + 1)) (h4 : 4 ∣ N)
    (hp : p.Prime) : HasSum (fun n : ℕ ↦ halfIntegralHeckeCoeff χ (2 * l + 1) p
      (fun m ↦ (qExpansion 1 g).coeff m) n * cexp (2 * π * I * n * z))
      (halfIntegralHeckeFun χ (2 * l + 1) p g z) := by
  have : Fact p.Prime := ⟨hp⟩
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hpp : ((p : ℂ) ^ 2)⁻¹ * (p : ℂ) ^ 2 = 1 := inv_mul_cancel₀ (pow_ne_zero 2 hp0)
  rw [halfIntegralHeckeFun_eq_sum, ← Finset.sum_filter_add_sum_filter_not _
    fun q : HalfIntegralHeckeCosets N p ↦ (p : ℤ) ∣ (q.out : SL(2, ℤ)) 0 0,
    sum_filter_not_dvd z hg.1 h4]
  by_cases hpN : p ∣ N
  · have hχ : χ p = 0 := χ.map_nonunit fun h ↦ (ZMod.isUnit_prime_iff_not_dvd hp).mp h hpN
    rw [Finset.filter_false_of_mem fun q _ ↦ not_dvd_apply_zero_zero hp hpN q.out.2,
      Finset.sum_empty, zero_add]
    refine ((hasSum_sum_zmod z hg).mul_left ((p : ℂ) ^ 2)⁻¹).congr_fun fun n ↦ ?_
    rw [halfIntegralHeckeCoeff, map_pow, hχ]
    linear_combination (-((qExpansion 1 g).coeff (p ^ 2 * n) * cexp (2 * π * I * n * z))) * hpp
  have : NeZero N := ⟨fun h ↦ hpN (h ▸ dvd_zero p)⟩
  have hp2 : p ≠ 2 := ne_two_of_not_dvd h4 hpN
  have hr4 (s : ZMod p) : 4 ∣ s.val * (p + 1) ^ 2 := by
    rcases hp.odd_of_ne_two hp2 with ⟨i, rfl⟩
    exact dvd_mul_of_dvd_right ⟨(i + 1) ^ 2, by ring1⟩ _
  have hr (s : ZMod p) : ((s.val * (p + 1) ^ 2 : ℕ) : ZMod p) = s := by
    simp
  rw [← Finset.sum_filter_add_sum_filter_not _
      fun q : HalfIntegralHeckeCosets N p ↦ ((p ^ 2 : ℕ) : ℤ) ∣ (q.out : SL(2, ℤ)) 0 0,
    sum_filter_sq_dvd z hg.1 h4 hpN, sum_filter_not_sq_dvd z hg.1 h4 hpN hr4 hr]
  refine ((((hasSum_natMul z hg h4).mul_left (χ (p ^ 2) * (p : ℂ) ^ (2 * l + 1))).add
    ((hasSum_sum_jacobiSym z hg hp2 hr).mul_left
      (χ p * ((thetaEpsilon p)⁻¹ * (p : ℂ) ^ (1 / 2 : ℂ)) ^ (2 * l + 1)))).add
    (hasSum_sum_zmod z hg)).mul_left ((p : ℂ) ^ 2)⁻¹ |>.congr_fun fun n ↦ ?_
  have e1 : ((2 * (l : ℤ) + 1 - 1) / 2).toNat = l := by
    omega
  have e2 : (2 * (l : ℤ) + 1 - 1) / 2 - 1 = (l : ℤ) - 1 := by
    omega
  have hz : ((p : ℂ) ^ 2)⁻¹ * (p : ℂ) ^ (2 * l + 1) = (p : ℂ) ^ (2 * (l : ℤ) + 1 - 2) := by
    rw [zpow_sub₀ hp0, div_eq_inv_mul]
    norm_cast
  rw [halfIntegralHeckeCoeff, e1, e2, jacobiSym.mul_left, jacobiSym.pow_left, Int.cast_mul,
    Int.cast_pow]
  linear_combination (-((qExpansion 1 g).coeff (p ^ 2 * n) * cexp (2 * π * I * n * z))) * hpp -
    (χ p * (qExpansion 1 g).coeff n * cexp (2 * π * I * n * z) * ((J((n : ℤ) | p) : ℤ) : ℂ)) *
      inv_sq_mul_thetaEpsilon l hp hp2 -
    (χ (p ^ 2) * (if p ^ 2 ∣ n then (qExpansion 1 g).coeff (n / p ^ 2) else 0) *
      cexp (2 * π * I * n * z)) * hz

variable [NeZero N] in
/-- **The `q`-expansion of `T(p²)`** (LMFDB `mf.half_integral_weight.shimura_decomposition`): the
coefficients of `T(p²) g` are those of Shimura's Theorem 1.7. -/
lemma coeff_qExpansion_halfIntegralHeckeFun (hg : g ∈ halfIntegralWeightCuspSpace χ (2 * l + 1))
    (h4 : 4 ∣ N) (hp : p.Prime) : (qExpansion 1 (halfIntegralHeckeFun χ (2 * l + 1) p g)).coeff n =
      halfIntegralHeckeCoeff χ (2 * l + 1) p (fun m ↦ (qExpansion 1 g).coeff m) n :=
  have : NeZero p := ⟨hp.ne_zero⟩
  coeff_qExpansion_eq_of_hasSum (halfIntegralHeckeFun_mem_halfIntegralWeightCuspSpace hg h4)
    (hasSum_halfIntegralHeckeFun · hg h4 hp) n

variable [NeZero N] in
/-- **The Shimura correspondence is Hecke linear** (LMFDB `cmf.shimura_correspondence`): for every
prime `p`, `Sh_t ∘ T(p²) = T_p ∘ Sh_t`, where `T(p²)` is Shimura's operator on `S_{k/2}(N, χ)`, that
is `T_{p²}` for `p ∤ N` and `U_{p²}` for `p ∣ N`, and `T_p` is the Hecke operator of weight `k - 1`
on `Γ₁(N / 2)`, that is `U_p` for `p ∣ N`. -/
lemma shimuraLift_comp_halfIntegralHeckeOperator (h4 : 4 ∣ N) (hl : l ≠ 0) (ht : 0 < t)
    (hsq : Squarefree t) (hp : p.Prime) :
    haveI : NeZero (N / 2) := neZero_div_two h4
    haveI : NeZero p := ⟨hp.ne_zero⟩
    (shimuraLift χ h4 hl ht hsq).comp (halfIntegralHeckeOperator χ p h4) =
      (heckeTNat (2 * (l : ℤ)) p).comp (shimuraLift χ h4 hl ht hsq) := by
  have : NeZero (N / 2) := neZero_div_two h4
  have : NeZero p := ⟨hp.ne_zero⟩
  refine LinearMap.ext fun f ↦ ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply]
  by_cases hpN : p.Coprime (N / 2)
  · exact shimuraLift_eq_heckeTNat h4 hl ht hsq hp hpN
      (funext (coeff_qExpansion_halfIntegralHeckeFun · f.2 h4 hp))
  have hN2 : p ∣ N / 2 := hp.dvd_iff_not_coprime.mpr hpN
  have hχ : χ (p ^ 2) = 0 := by
    rw [map_pow, χ.map_nonunit fun h ↦ (ZMod.isUnit_prime_iff_not_dvd hp).mp h
      (hN2.trans (Nat.div_dvd_of_dvd ((by norm_num : 2 ∣ 4).trans h4))), zero_pow two_ne_zero]
  have ht2 : ¬p ^ 2 ∣ t := fun h ↦ hp.not_isUnit (hsq p (by rwa [← sq]))
  have e0 : (0 : ℤ) ≤ (2 * (l : ℤ) + 1 - 1) / 2 := by
    omega
  refine (qExpansion_inj one_pos (one_mem_strictPeriods_Gamma1_map _)).1
    (PowerSeries.ext fun n ↦ ?_)
  rw [qExpansion_coeff_heckeTNat_of_primeFactors_subset _ p
      (Nat.primeFactors_mono hN2 (NeZero.ne _)), coeff_qExpansion_shimuraLift,
    coeff_qExpansion_shimuraLift, coe_halfIntegralHeckeOperator,
    funext (coeff_qExpansion_halfIntegralHeckeFun · f.2 h4 hp)]
  rcases eq_or_ne n 0 with rfl | hn
  · simp [shimuraCoeff]
  rw [shimuraCoeff_halfIntegralHeckeCoeff hp ht2 e0 hn, hχ, zero_mul, zero_mul, add_zero]

/-- **The spaces `S_{k/2}(N, χ, F)` are joint eigenspaces of Shimura's operators** (LMFDB
`mf.half_integral_weight.shimura_decomposition`): `f ∈ S_{k/2}(N, χ, F)` if and only if
`f ∈ S₀'(N, χ)` and `T(p²) f = a_p(F) f` for every prime `p ∤ N`. -/
lemma mem_shimuraEigenspace_iff {M : ℕ} [NeZero M] (F : Newform M (2 * (l : ℤ) + 1 - 1))
    (h4 : 4 ∣ N) : g ∈ shimuraEigenspace χ (2 * l + 1) F ↔ g ∈ shimuraComplement χ (2 * l + 1) ∧
      ∀ p, p.Prime → ¬p ∣ N →
        halfIntegralHeckeFun χ (2 * l + 1) p g = (qExpansion 1 F.toCuspForm).coeff p • g := by
  constructor
  · rintro ⟨hg, a, ha, hap⟩
    refine ⟨hg, fun p hp hpN ↦ funext fun z ↦ ?_⟩
    have e : (fun m ↦ (qExpansion 1 g).coeff m) = a := funext
      (eq_of_forall_hasSum_cexp (hasSum_qExpansion_of_mem_halfIntegralWeightCuspSpace g hg.1) ha)
    refine (hasSum_halfIntegralHeckeFun z hg.1 h4 hp).unique ?_
    rw [e, hap p hp hpN, Pi.smul_apply, smul_eq_mul]
    exact ((ha z).mul_left _).congr_fun fun n ↦ by rw [Pi.smul_apply, smul_eq_mul, mul_assoc]
  · rintro ⟨hg, hT⟩
    refine ⟨hg, fun m ↦ (qExpansion 1 g).coeff m,
      hasSum_qExpansion_of_mem_halfIntegralWeightCuspSpace g hg.1, fun p hp hpN ↦ funext fun n ↦ ?_⟩
    refine eq_of_forall_hasSum_cexp (fun z ↦ hasSum_halfIntegralHeckeFun z hg.1 h4 hp)
      (fun z ↦ ?_) n
    rw [hT p hp hpN, Pi.smul_apply, smul_eq_mul]
    exact ((hasSum_qExpansion_of_mem_halfIntegralWeightCuspSpace g hg.1 z).mul_left _).congr_fun
      fun m ↦ by rw [Pi.smul_apply, smul_eq_mul, mul_assoc]

end ModularForm
