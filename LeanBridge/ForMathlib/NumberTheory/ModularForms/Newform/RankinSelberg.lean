import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Siegel.MiyawakiLift
import LeanBridge.ForMathlib.NumberTheory.LFunction.RankinSelberg
import LeanBridge.ForMathlib.NumberTheory.ModularForms.Newform.AnalyticLFunction

/-!
# The Rankin–Selberg product of the L-functions of two newforms

At a prime `p` not dividing the level, the Satake parameters of the L-function of a newform `f` of
weight `k`, as an analytic L-function (`HeckeRing.GL2.Newform.analyticLFunction`), are the Satake
parameters `γ₊, γ₋` of `f` (`HeckeRing.GL2.Newform.satakeParameters`, with `γ₊ + γ₋ = a_p` and
`γ₊ γ₋ = χ(p) p ^ (k - 1)`) divided by `p ^ ((k - 1) / 2)`, as the L-function is in the analytic
normalisation. So, for a second newform `g` of weight `ℓ` with Satake parameters `δ₊, δ₋`, the
Euler factor at `p` that a Rankin–Selberg product of the two L-functions has
(`AnalyticLFunction.rankinSelbergEulerFactor`, LMFDB `lfunction.underlying_object`) is
`∏ (1 - γ_± δ_± T / p ^ ((k + ℓ - 2) / 2))`. At level `1` this is
`Q_p(f ⊗ g, p ^ (-(k + ℓ - 2) / 2) T)`, for the Rankin–Selberg Euler factor
`Q_p(f ⊗ g, X) = ∏ (1 - γ_± δ_± X)` of `f` and `g`
(`HeckeRing.GL2.Newform.rankinSelbergEulerFactor`, LMFDB `mf.siegel.lift.miyawaki`). That a
Rankin–Selberg product of the two L-functions exists as an analytic L-function is not proved.

## Main results

* `AnalyticLFunction.satakeParameters_eq_of_eulerPolynomial_eq`: the Satake parameters of an
  analytic L-function are the `αⱼ` of any factorisation `∏ⱼ (1 - αⱼ T)` of its Euler factor.
* `HeckeRing.GL2.Newform.eulerPolynomial_eq_prod_satakeParameters`: the Euler factor of the
  L-function of a newform is `∏ (1 - γ_± T / p ^ ((k - 1) / 2))`.
* `HeckeRing.GL2.Newform.satakeParameters_analyticLFunction`: the Satake parameters of the
  L-function of a newform are those of the newform divided by `p ^ ((k - 1) / 2)`.
* `HeckeRing.GL2.Newform.rankinSelbergEulerFactor_analyticLFunction`: the Rankin–Selberg Euler
  factor of the L-functions of two newforms is `∏ (1 - γ_± δ_± T / p ^ ((k + ℓ - 2) / 2))`.
* `HeckeRing.GL2.Newform.rankinSelbergEulerFactor_analyticLFunction_eq_comp`: at level `1`, it is
  `Q_p(f ⊗ g, p ^ (-(k + ℓ - 2) / 2) T)`.
-/

open Polynomial Complex

lemma Polynomial.roots_one_sub_C_mul_X {K : Type*} [Field K] {a : K} (ha : a ≠ 0) :
    (1 - C a * X).roots = {a⁻¹} := by
  rw [← neg_sub, roots_neg, ← C_1, roots_C_mul_X_sub_C _ ha, mul_one]

lemma Polynomial.roots_multiset_prod_one_sub_C_mul_X {K : Type*} [Field K] {s : Multiset K}
    (hs : (0 : K) ∉ s) : (s.map fun a ↦ 1 - C a * X).prod.roots = s.map (·⁻¹) := by
  rw [roots_multiset_prod, Multiset.bind_map, ← Multiset.bind_singleton]
  · exact Multiset.bind_congr fun _ ha ↦ roots_one_sub_C_mul_X (ne_of_mem_of_not_mem ha hs)
  · intro h
    rcases Multiset.mem_map.mp h with ⟨_, -, h₀⟩
    simpa using congrArg (fun q : K[X] ↦ q.coeff 0) h₀

namespace AnalyticLFunction

/-- **The Satake parameters are read off any factorisation of the Euler factor**: if
`L_p(T) = ∏ⱼ (1 - αⱼ T)` with every `αⱼ ≠ 0`, then the `αⱼ` are the Satake parameters of `L`
at `p`. -/
lemma satakeParameters_eq_of_eulerPolynomial_eq {L : AnalyticLFunction} {p : ℕ} {s : Multiset ℂ}
    (hs : (0 : ℂ) ∉ s) (h : L.eulerPolynomial p = (s.map fun a ↦ 1 - C a * X).prod) :
    L.satakeParameters p = s := by
  rw [satakeParameters, h, roots_multiset_prod_one_sub_C_mul_X hs, Multiset.map_map]
  simp

end AnalyticLFunction

namespace HeckeRing.GL2.Newform

variable {N : ℕ} [NeZero N] {k : ℤ} (f : Newform N k) {p : ℕ}

lemma eulerPolynomial_analyticLFunction (hk : 0 < k) (hp : p.Prime) :
    (f.analyticLFunction hk).eulerPolynomial p = f.eulerPolynomial p :=
  AnalyticLFunction.eulerPolynomial_eq hp (f.eulerPolynomial_mul_mk hp)

/-- **The Euler factor of the L-function of a newform is
`(1 - γ₊ T / p ^ ((k - 1) / 2)) (1 - γ₋ T / p ^ ((k - 1) / 2))`** for the Satake parameters `γ_±`
of the newform at `p`. -/
lemma eulerPolynomial_eq_prod_satakeParameters (hp : p ≠ 0) : f.eulerPolynomial p =
    ((f.satakeParameters p).map fun γ ↦ 1 - C (γ * (p : ℂ) ^ (-(((k : ℂ) - 1) / 2))) * X).prod := by
  rcases f.exists_satakeParameters_eq_pair p with ⟨α, β, h⟩
  rcases (f.satakeParameters_eq_pair_iff p).mp h with ⟨hs, hpr⟩
  have hc : (p : ℂ) ^ (k - 1) * ((p : ℂ) ^ (-(((k : ℂ) - 1) / 2))) ^ 2 = 1 := by
    rw [← cpow_nat_mul, ← cpow_intCast, ← cpow_add _ _ (Nat.cast_ne_zero.mpr hp)]
    refine (congrArg ((p : ℂ) ^ ·) ?_).trans (cpow_zero _)
    rw [Int.cast_sub, Int.cast_one, Nat.cast_ofNat]
    ring1
  have hχ : f.dirichletLift p = α * β * ((p : ℂ) ^ (-(((k : ℂ) - 1) / 2))) ^ 2 := by
    rw [hpr, mul_assoc, hc, mul_one]
  rw [h, eulerPolynomial, analyticCoeff, div_eq_mul_inv, ← cpow_neg, ← hs, hχ]
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, Multiset.prod_cons,
    Multiset.prod_singleton, map_add, map_mul, map_pow]
  ring1

/-- **The Satake parameters of the L-function of a newform** `f` of weight `k` at a prime `p` not
dividing the level are those of `f` divided by `p ^ ((k - 1) / 2)`, as the L-function is in the
analytic normalisation. -/
lemma satakeParameters_analyticLFunction (hk : 0 < k) (hp : p.Prime) (hpN : ¬p ∣ N) :
    (f.analyticLFunction hk).satakeParameters p = (f.satakeParameters p).map
      (· * (p : ℂ) ^ (-(((k : ℂ) - 1) / 2))) := by
  have hc : (p : ℂ) ^ (-(((k : ℂ) - 1) / 2)) ≠ 0 :=
    cpow_ne_zero_iff.mpr (.inl (Nat.cast_ne_zero.mpr hp.ne_zero))
  refine AnalyticLFunction.satakeParameters_eq_of_eulerPolynomial_eq (fun h ↦ ?_) ?_
  · rcases Multiset.mem_map.mp h with ⟨γ, hγ, h₀⟩
    exact f.zero_notMem_satakeParameters hp.ne_zero (hp.coprime_iff_not_dvd.mpr hpN)
      ((mul_eq_zero.mp h₀).resolve_right hc ▸ hγ)
  · rw [f.eulerPolynomial_analyticLFunction hk hp,
      f.eulerPolynomial_eq_prod_satakeParameters hp.ne_zero, Multiset.map_map]
    rfl

/-- **The Rankin–Selberg Euler factor of the L-functions of two newforms** (LMFDB
`lfunction.underlying_object`): for newforms `f` and `g` of weights `k` and `ℓ` and a prime `p`
dividing neither level, `AnalyticLFunction.rankinSelbergEulerFactor` of their L-functions at `p` is
`∏ (1 - γ_± δ_± T / p ^ ((k + ℓ - 2) / 2))`, for the Satake parameters `γ_±` of `f` and `δ_±` of
`g` at `p`. -/
lemma rankinSelbergEulerFactor_analyticLFunction {N' : ℕ} [NeZero N'] {ℓ : ℤ} (g : Newform N' ℓ)
    (hk : 0 < k) (hℓ : 0 < ℓ) (hp : p.Prime) (hpN : ¬p ∣ N) (hpN' : ¬p ∣ N') :
    (f.analyticLFunction hk).rankinSelbergEulerFactor (g.analyticLFunction hℓ) p =
      ((f.satakeParameters p ×ˢ g.satakeParameters p).map fun x ↦
        1 - C (x.1 * x.2 * (p : ℂ) ^ (-(((k : ℂ) + ℓ - 2) / 2))) * X).prod := by
  have hc : (p : ℂ) ^ (-(((k : ℂ) - 1) / 2)) * (p : ℂ) ^ (-(((ℓ : ℂ) - 1) / 2)) =
      (p : ℂ) ^ (-(((k : ℂ) + ℓ - 2) / 2)) := by
    rw [← cpow_add _ _ (Nat.cast_ne_zero.mpr hp.ne_zero)]
    congr 1
    ring1
  rw [AnalyticLFunction.rankinSelbergEulerFactor, AnalyticLFunction.rankinSelbergSatakeParameters,
    f.satakeParameters_analyticLFunction hk hp hpN, g.satakeParameters_analyticLFunction hℓ hp hpN',
    Multiset.map_map, Multiset.prod_map_product_eq_prod_prod,
    Multiset.prod_map_product_eq_prod_prod, Multiset.map_map]
  refine congrArg Multiset.prod (Multiset.map_congr rfl fun _ _ ↦ ?_)
  rw [Function.comp_apply, Multiset.map_map]
  refine congrArg Multiset.prod (Multiset.map_congr rfl fun _ _ ↦ ?_)
  simp only [Function.comp_apply, ← hc, map_mul]
  ring1

end HeckeRing.GL2.Newform

namespace HeckeRing.GL2.Newform

/-- **The Rankin–Selberg Euler factor of the L-functions of two newforms of level `1`** `f` and
`g`, of weights `k` and `ℓ`, is `Q_p(f ⊗ g, p ^ (-(k + ℓ - 2) / 2) T)` at every prime `p`, for the
Rankin–Selberg Euler factor `Q_p(f ⊗ g, X)` of `f` and `g` in the arithmetic normalisation
(`HeckeRing.GL2.Newform.rankinSelbergEulerFactor`). -/
lemma rankinSelbergEulerFactor_analyticLFunction_eq_comp {k ℓ : ℤ} (f : Newform 1 k)
    (g : Newform 1 ℓ) (hk : 0 < k) (hℓ : 0 < ℓ) {p : ℕ} (hp : p.Prime) :
    (f.analyticLFunction hk).rankinSelbergEulerFactor (g.analyticLFunction hℓ) p =
      (f.rankinSelbergEulerFactor g p).comp (C ((p : ℂ) ^ (-(((k : ℂ) + ℓ - 2) / 2))) * X) := by
  rw [f.rankinSelbergEulerFactor_analyticLFunction g hk hℓ hp hp.not_dvd_one hp.not_dvd_one,
    rankinSelbergEulerFactor, multiset_prod_comp, Multiset.map_map]
  refine congrArg Multiset.prod (Multiset.map_congr rfl fun _ _ ↦ ?_)
  simp only [Function.comp_apply, sub_comp, one_comp, mul_comp, C_comp, X_comp, map_mul]
  ring1

end HeckeRing.GL2.Newform
