import LeanBridge.ForMathlib.NumberTheory.LocalField.LocallyCompact
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.LaurentSeries
import TauCeti.RingTheory.LaurentSeries.LocalField

/-!
# Nonarchimedean local fields of characteristic `p` are finite extensions of `𝔽_p((t))`

Let `K` be a nonarchimedean local field (LMFDB `lf.local_field`) of characteristic `p`, with
absolute value `v`, and let `t ∈ K` be nonzero with `v t < 1`, which exists since `v` is nontrivial.
The nonzero elements of `𝔽_p` have absolute value `1`, so a polynomial over `𝔽_p` not divisible by
`X` has a value of absolute value `1` at `t`. Hence `t` is transcendental over `𝔽_p`, and `X ↦ t`
defines a ring homomorphism `𝔽_p(X) → K` mapping the rational functions of `X`-adic valuation at
most `1` into the unit ball. It is therefore uniformly continuous for the `X`-adic topology, and
extends to a continuous ring homomorphism `𝔽_p((X)) → K` sending `X` to `t`. As `𝔽_p((X))` is a
nonarchimedean local field in Mathlib's sense (Tau Ceti's
`TauCeti.LaurentSeries.isNonarchimedeanLocalField`), Riesz's theorem over it makes `K` a finite
extension of `𝔽_p((X))` as a topological field: `K` is finite-dimensional over `𝔽_p((X))`, with the
module topology. The residue field of `K` has characteristic `p`. Conversely, `𝔽_p((X))` is a
nonarchimedean local field of characteristic `p` for its normalized absolute value.

## Main definitions

* `AbsoluteValue.ratFuncHom`: the ring homomorphism `𝔽_p(X) → K`, `X ↦ t`.
* `AbsoluteValue.IsLocalField.laurentSeriesHom`: its continuous extension `𝔽_p((X)) → K`.

## Main results

* `AbsoluteValue.IsLocalField.finiteDimensional_laurentSeriesHom`,
  `AbsoluteValue.IsLocalField.isModuleTopology_laurentSeriesHom` (LMFDB `lf.local_field`): a
  nonarchimedean local field of characteristic `p` is a finite extension of `𝔽_p((t))` as a
  topological field.
* `AbsoluteValue.ringChar_residueField_eq_of_charP` (LMFDB `lf.local_field`): its residue field has
  characteristic `p`.
* `AbsoluteValue.isLocalField_laurentSeries`: `𝔽_p((X))` is a nonarchimedean local field.

## References

* J.-P. Serre, *Local Fields*, Chapter II, §4.
* J. Neukirch, *Algebraic Number Theory*, Chapter II, §5.
-/

open IsDedekindDomain HeightOneSpectrum Polynomial

open scoped LaurentSeries nonZeroDivisors ValuativeRel

namespace AbsoluteValue

variable {K : Type*} [Field K] {v : AbsoluteValue K ℝ} {p : ℕ} [Fact p.Prime] [CharP K p] {t : K}

lemma apply_zmodCast_eq_one {c : ZMod p} (hc : c ≠ 0) : v (ZMod.castHom dvd_rfl K c) = 1 := by
  have h : v (ZMod.castHom dvd_rfl K c) ^ (p - 1) = 1 := by
    rw [← map_pow, ← map_pow, ZMod.pow_card_sub_one_eq_one hc, map_one, map_one]
  exact (pow_eq_one_iff_of_nonneg (v.nonneg _)
    (Nat.sub_ne_zero_of_lt (Fact.out : p.Prime).one_lt)).1 h

lemma apply_zmodCast_le_one (c : ZMod p) : v (ZMod.castHom dvd_rfl K c) ≤ 1 := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · exact (apply_zmodCast_eq_one hc).le

lemma apply_eval₂_le_one (hna : IsNonarchimedean v) (ht : v t ≤ 1) (P : (ZMod p)[X]) :
    v (P.eval₂ (ZMod.castHom dvd_rfl K) t) ≤ 1 := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
    rw [eval₂_add]
    exact (hna _ _).trans (max_le hP hQ)
  | monomial n c =>
    rw [eval₂_monomial, map_mul, map_pow]
    exact (mul_le_of_le_one_left (pow_nonneg (v.nonneg t) n) (apply_zmodCast_le_one c)).trans
      (pow_le_one₀ (v.nonneg t) ht)

lemma apply_eval₂_eq_one (hna : IsNonarchimedean v) (ht : v t < 1) {Q : (ZMod p)[X]} (hQ : ¬X ∣ Q) :
    v (Q.eval₂ (ZMod.castHom dvd_rfl K) t) = 1 := by
  rw [X_dvd_iff] at hQ
  have h :
      v (t * Q.divX.eval₂ (ZMod.castHom dvd_rfl K) t) < v (ZMod.castHom dvd_rfl K (Q.coeff 0)) := by
    rw [apply_zmodCast_eq_one hQ, map_mul]
    exact (mul_le_of_le_one_right (v.nonneg t) (apply_eval₂_le_one hna ht.le _)).trans_lt ht
  rw [← X_mul_divX_add Q, eval₂_add, eval₂_mul, eval₂_X, eval₂_C,
    hna.add_eq_right_of_lt v.map_neg h, apply_zmodCast_eq_one hQ]

lemma eval₂_ne_zero (hna : IsNonarchimedean v) (ht0 : t ≠ 0) (ht1 : v t < 1) {P : (ZMod p)[X]}
    (hP : P ≠ 0) : P.eval₂ (ZMod.castHom dvd_rfl K) t ≠ 0 := by
  rcases exists_eq_pow_rootMultiplicity_mul_and_not_dvd P hP 0 with ⟨Q, hPQ, hQ⟩
  rw [map_zero, sub_zero] at hPQ hQ
  rw [hPQ, eval₂_mul, eval₂_X_pow]
  exact mul_ne_zero (pow_ne_zero _ ht0) fun h ↦ by simpa [h] using apply_eval₂_eq_one hna ht1 hQ

lemma nonZeroDivisors_le_comap_eval₂RingHom (hna : IsNonarchimedean v) (ht0 : t ≠ 0)
    (ht1 : v t < 1) : (ZMod p)[X]⁰ ≤ K⁰.comap (eval₂RingHom (ZMod.castHom dvd_rfl K) t) :=
  fun _ hP ↦ mem_nonZeroDivisors_of_ne_zero <| eval₂_ne_zero hna ht0 ht1 <|
    nonZeroDivisors.ne_zero hP

variable (hv : v.IsLocalField) (hna : IsNonarchimedean v) (ht0 : t ≠ 0) (ht1 : v t < 1)

/-- The ring homomorphism `𝔽_p(X) → K`, `X ↦ t`, for a nonarchimedean absolute value `v` on a field
`K` of characteristic `p` and `t ≠ 0` with `v t < 1`. -/
noncomputable def ratFuncHom : RatFunc (ZMod p) →+* WithAbs v :=
  (WithAbs.equiv v).symm.toRingHom.comp <| RatFunc.liftRingHom _ <|
    nonZeroDivisors_le_comap_eval₂RingHom hna ht0 ht1

lemma ratFuncHom_X : ratFuncHom hna ht0 ht1 RatFunc.X = WithAbs.toAbs v t := by
  simp [ratFuncHom]

lemma norm_ratFuncHom_le_one {g : RatFunc (ZMod p)} (hg : Valued.v g ≤ 1) :
    ‖ratFuncHom hna ht0 ht1 g‖ ≤ 1 := by
  have hden : ¬X ∣ g.denom := by
    intro hX
    have hnum : g.num ∉ (idealX (ZMod p)).asIdeal := by
      rw [idealX_span, Ideal.mem_span_singleton]
      exact fun hn ↦ not_isUnit_X ((RatFunc.isCoprime_num_denom g).isUnit_of_dvd' hn hX)
    have hlt : (idealX (ZMod p)).intValuation g.denom < 1 := by
      rwa [intValuation_lt_one_iff_mem, idealX_span, Ideal.mem_span_singleton]
    rw [← RatFunc.num_div_denom g, RatFunc.v_def, map_div₀, valuation_of_algebraMap,
      valuation_of_algebraMap, intValuation_eq_one_iff.2 hnum,
      div_le_one₀ (pos_iff_ne_zero.2 (intValuation_ne_zero _ _ g.denom_ne_zero))] at hg
    exact hg.not_gt hlt
  rw [ratFuncHom, RingHom.comp_apply, RatFunc.liftRingHom_apply, RingEquiv.toRingHom_eq_coe,
    RingHom.coe_coe, WithAbs.equiv_symm_apply, WithAbs.norm_toAbs_eq, map_div₀, coe_eval₂RingHom,
    apply_eval₂_eq_one hna ht1 hden, div_one]
  exact apply_eval₂_le_one hna ht1.le _

lemma norm_ratFuncHom_le_pow {g : RatFunc (ZMod p)} {n : ℕ}
    (hg : Valued.v g ≤ Valued.v (RatFunc.X ^ n : RatFunc (ZMod p))) :
    ‖ratFuncHom hna ht0 ht1 g‖ ≤ v t ^ n := by
  have hX : (RatFunc.X ^ n : RatFunc (ZMod p)) ≠ 0 := pow_ne_zero n RatFunc.X_ne_zero
  have h : Valued.v (g / RatFunc.X ^ n) ≤ 1 := by
    rwa [map_div₀, div_le_one₀ (pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 hX))]
  rw [← div_mul_cancel₀ g hX, map_mul, norm_mul, map_pow, ratFuncHom_X, norm_pow,
    WithAbs.norm_toAbs_eq]
  exact mul_le_of_le_one_left (pow_nonneg (v.nonneg t) n) (norm_ratFuncHom_le_one hna ht0 ht1 h)

lemma uniformContinuous_ratFuncHom : UniformContinuous (ratFuncHom hna ht0 ht1) := by
  refine uniformContinuous_of_continuousAt_zero _ ?_
  rw [ContinuousAt, map_zero, Metric.tendsto_nhds]
  intro ε hε
  rcases exists_pow_lt_of_lt_one hε ht1 with ⟨n, hn⟩
  refine Valued.mem_nhds_zero.2
    ⟨Units.mk0 (Valued.v.restrict (RatFunc.X ^ n : RatFunc (ZMod p))) ?_, fun g hg ↦ ?_⟩
  · simp [RatFunc.X_ne_zero]
  · rw [Set.mem_ofPred_eq, dist_zero_right]
    exact (norm_ratFuncHom_le_pow hna ht0 ht1
      ((Valuation.restrict_lt_iff _).1 (by simpa using hg)).le).trans_lt hn

/-- The continuous ring homomorphism `𝔽_p((X)) → K`, `X ↦ t`, of a nonarchimedean local field `K`
of characteristic `p`, for `t ≠ 0` with `v t < 1`: the continuous extension of `𝔽_p(X) → K`. -/
noncomputable def IsLocalField.laurentSeriesHom : (ZMod p)⸨X⸩ →+* WithAbs v :=
  haveI : CompleteSpace (WithAbs v) := hv.completeSpace
  IsDenseInducing.extendRingHom LaurentSeries.inducing_coe LaurentSeries.coe_range_dense
    (uniformContinuous_ratFuncHom hna ht0 ht1)

lemma IsLocalField.continuous_laurentSeriesHom : Continuous (hv.laurentSeriesHom hna ht0 ht1) := by
  have : CompleteSpace (WithAbs v) := hv.completeSpace
  exact (uniformContinuous_uniformly_extend LaurentSeries.inducing_coe LaurentSeries.coe_range_dense
    (uniformContinuous_ratFuncHom hna ht0 ht1)).continuous

lemma IsLocalField.laurentSeriesHom_single_one :
    hv.laurentSeriesHom hna ht0 ht1 (HahnSeries.single 1 1) = WithAbs.toAbs v t := by
  have : CompleteSpace (WithAbs v) := hv.completeSpace
  rw [← RatFunc.coe_X, ← ratFuncHom_X hna ht0 ht1]
  exact (LaurentSeries.inducing_coe.isDenseInducing LaurentSeries.coe_range_dense).extend_eq
    (uniformContinuous_ratFuncHom hna ht0 ht1).continuous _

/-- **A nonarchimedean local field of characteristic `p` is a finite extension of `𝔽_p((t))`**
(LMFDB `lf.local_field`). -/
lemma IsLocalField.finiteDimensional_laurentSeriesHom :
    letI : Algebra (ZMod p)⸨X⸩ (WithAbs v) := (hv.laurentSeriesHom hna ht0 ht1).toAlgebra
    FiniteDimensional (ZMod p)⸨X⸩ (WithAbs v) := by
  let _ : Algebra (ZMod p)⸨X⸩ (WithAbs v) := (hv.laurentSeriesHom hna ht0 ht1).toAlgebra
  have : ContinuousSMul (ZMod p)⸨X⸩ (WithAbs v) :=
    continuousSMul_of_algebraMap _ _ (hv.continuous_laurentSeriesHom hna ht0 ht1)
  have : LocallyCompactSpace (WithAbs v) := hv.locallyCompactSpace
  exact IsNonarchimedeanLocalField.finiteDimensional_of_locallyCompactSpace _ _

/-- **The topology of a nonarchimedean local field of characteristic `p` is the topology of a
finite extension of `𝔽_p((t))`**: the module topology. -/
lemma IsLocalField.isModuleTopology_laurentSeriesHom :
    letI : Algebra (ZMod p)⸨X⸩ (WithAbs v) := (hv.laurentSeriesHom hna ht0 ht1).toAlgebra
    IsModuleTopology (ZMod p)⸨X⸩ (WithAbs v) := by
  let _ : Algebra (ZMod p)⸨X⸩ (WithAbs v) := (hv.laurentSeriesHom hna ht0 ht1).toAlgebra
  have : ContinuousSMul (ZMod p)⸨X⸩ (WithAbs v) :=
    continuousSMul_of_algebraMap _ _ (hv.continuous_laurentSeriesHom hna ht0 ht1)
  have : FiniteDimensional (ZMod p)⸨X⸩ (WithAbs v) :=
    hv.finiteDimensional_laurentSeriesHom hna ht0 ht1
  exact IsNonarchimedeanLocalField.isModuleTopology_of_finiteDimensional (ZMod p)⸨X⸩ (WithAbs v)

/-- **The residue field of a nonarchimedean local field of characteristic `p` has characteristic
`p`** (LMFDB `lf.local_field`). -/
lemma ringChar_residueField_eq_of_charP :
    letI : ValuativeRel (WithAbs v) := valuativeRel hna
    ringChar 𝓀[WithAbs v] = p :=
  ringChar_residueField_eq hna Fact.out (by simp)

variable (p) in
/-- **`𝔽_p((X))` is a nonarchimedean local field** of characteristic `p`, for its normalized
absolute value. -/
lemma isLocalField_laurentSeries :
    (IsNonarchimedeanLocalField.absoluteValue (ZMod p)⸨X⸩).IsLocalField :=
  IsNonarchimedeanLocalField.isLocalField_absoluteValue _

variable (p) in
lemma isNonarchimedean_laurentSeries :
    IsNonarchimedean (IsNonarchimedeanLocalField.absoluteValue (ZMod p)⸨X⸩) :=
  IsNonarchimedeanLocalField.isNonarchimedean_absoluteValue _

end AbsoluteValue

namespace LaurentSeries

lemma charP (F : Type*) [Field F] (p : ℕ) [CharP F p] : CharP F⸨X⸩ p :=
  charP_of_injective_algebraMap (algebraMap F F⸨X⸩).injective p

end LaurentSeries
