import LeanBridge.ForMathlib.AlgebraicGeometry.EllipticCurve.SemiGlobalMinimalModel
import TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.ShortWeierstrass
import TauCeti.AlgebraicGeometry.EllipticCurve.VariableChange.Basic

/-!
# Every ideal class of a number field is the obstruction class of an elliptic curve

Let `O` be a Dedekind domain with fraction field `K`, and `𝔭` a height-one prime of `O` not
containing `6`. For suitable `a₄`, `a₆ ∈ O`, chosen by the Chinese remainder theorem, the equation
`y² + xy = x³ + a₄x + a₆` is a semi-global minimal model at `𝔭`
(`WeierstrassCurve.exists_isSharpSemiGlobalMinimalAt_of_six_notMem`):

* its invariant `c₄ = 1 - 48a₄` is a unit at every prime containing `2` or `3`;
* `2c₆ + 3c₄ = 1 - 1728a₆`, so once `a₆` lies in every prime other than `𝔭` containing `c₄`, no
  such prime contains `c₆`, hence none contains both `c₄` and the discriminant, and the equation is
  minimal at every prime other than `𝔭`;
* at `𝔭` it has `v(c₄) = 4` and `v(c₆) ≥ 7`, so its discriminant is nonzero, and the scaling of its
  short form by a uniformiser is integral with a unit `c₄`, so that its obstruction exponent at `𝔭`
  is one (`WeierstrassCurve.obstructionExponentAt_baseChange_eq_one`).

Its global-minimality class is therefore the class of `𝔭`. Every ideal class of a number field
contains infinitely many primes (`NumberField.infinite_setOf_classGroupMk_eq`), hence one not
containing `6`. So every ideal class of a number field is the obstruction class of an elliptic curve
(`WeierstrassCurve.exists_globalMinimalityClass_eq`), and over every number field of class number
greater than one some elliptic curve has no global minimal model
(`WeierstrassCurve.exists_forall_not_isGlobalMinimal_smul`, LMFDB `ec.semi_global_minimal_model`).

## Main results

* `WeierstrassCurve.obstructionExponentAt_baseChange_eq_one`: an integral equation with
  `v(c₄) = 4` and `v(c₆) ≥ 6` at a prime not containing `6` has obstruction exponent one there.
* `WeierstrassCurve.exists_isSharpSemiGlobalMinimalAt_of_six_notMem`: every height-one prime not
  containing `6` is the exceptional prime of a semi-global minimal model of some elliptic curve.
* `WeierstrassCurve.exists_globalMinimalityClass_eq` (LMFDB `ec.global_minimal_model`): every ideal
  class of a number field is the obstruction class of an elliptic curve.
* `WeierstrassCurve.exists_forall_not_isGlobalMinimal_smul` (LMFDB `ec.semi_global_minimal_model`):
  over a number field of class number greater than one, some elliptic curve has no global minimal
  model.

## References

* J. Silverman, *The Arithmetic of Elliptic Curves*, VII.1 and VIII.8.
-/

open Ideal IsDedekindDomain NumberField

namespace Ideal.IsPrime

variable {R : Type*} [CommRing R] {P : Ideal R}

lemma two_pow_mul_three_pow_notMem (hP : P.IsPrime) (h6 : (6 : R) ∉ P) (a b : ℕ) :
    (2 : R) ^ a * 3 ^ b ∉ P := by
  refine fun h ↦ h6 ?_
  rw [show (6 : R) = 2 * 3 by norm_num]
  rcases hP.mem_or_mem h with h | h
  · exact P.mul_mem_right 3 (hP.mem_of_pow_mem _ h)
  · exact P.mul_mem_left 2 (hP.mem_of_pow_mem _ h)

end Ideal.IsPrime

namespace WeierstrassCurve

section Dedekind

variable {O : Type*} [CommRing O] [IsDedekindDomain O] {K : Type*} [Field K] [Algebra O K]
  [IsFractionRing O K] {v₀ : HeightOneSpectrum O}

/-- **An integral equation with `v(c₄) = 4` and `v(c₆) ≥ 6` at a prime not containing `6` has
obstruction exponent one there**: the scaling `x ↦ ϖ²x`, `y ↦ ϖ³y` of its short form by a
uniformiser `ϖ` is integral at the prime with a unit `c₄`, hence minimal there. -/
lemma obstructionExponentAt_baseChange_eq_one (W : WeierstrassCurve O)
    [(W.baseChange K).IsElliptic] (h6 : (6 : O) ∉ v₀.asIdeal)
    (hc₄ : v₀.intValuation W.c₄ = WithZero.exp (-4)) (hc₆ : W.c₆ ∈ v₀.asIdeal ^ 6) :
    obstructionExponentAt O v₀ (W.baseChange K) = 1 := by
  have hv2 : v₀.valuation K 2 = 1 := by
    rw [← map_ofNat (algebraMap O K) 2, HeightOneSpectrum.valuation_of_algebraMap,
      HeightOneSpectrum.intValuation_eq_one_iff]
    simpa using v₀.isPrime.two_pow_mul_three_pow_notMem h6 1 0
  have hv3 : v₀.valuation K 3 = 1 := by
    rw [← map_ofNat (algebraMap O K) 3, HeightOneSpectrum.valuation_of_algebraMap,
      HeightOneSpectrum.intValuation_eq_one_iff]
    simpa using v₀.isPrime.two_pow_mul_three_pow_notMem h6 0 1
  rcases v₀.intValuation_exists_uniformizer with ⟨α, hα⟩
  have hvα : v₀.valuation K (algebraMap O K α) = WithZero.exp (-1) := by
    rw [HeightOneSpectrum.valuation_of_algebraMap, hα]
  have hα₀ : algebraMap O K α ≠ 0 :=
    (v₀.valuation K).ne_zero_iff.mp (hvα.trans_ne WithZero.exp_ne_zero)
  let _ : Invertible (2 : K) :=
    invertibleOfNonzero ((v₀.valuation K).ne_zero_iff.mp (hv2.trans_ne one_ne_zero))
  let _ : Invertible (3 : K) :=
    invertibleOfNonzero ((v₀.valuation K).ne_zero_iff.mp (hv3.trans_ne one_ne_zero))
  let D : VariableChange K := ⟨Units.mk0 _ hα₀, 0, 0, 0⟩ *
    (⟨1, (W.baseChange K).b₂ / 12, (W.baseChange K).a₁ / 2, (W.baseChange K).a₃ / 2⟩)⁻¹
  have hD : D • W.baseChange K = (⟨Units.mk0 _ hα₀, 0, 0, 0⟩ : VariableChange K) •
      ofCInvariants (W.baseChange K).c₄ (W.baseChange K).c₆ := by
    rw [mul_smul, inv_smul_eq_iff.mpr (smul_ofCInvariants (W.baseChange K)).symm]
  rw [ofCInvariants_eq_shortCurve, smul_shortCurve] at hD
  have hvc₄ : v₀.valuation K (W.baseChange K).c₄ = WithZero.exp (-4) := by
    rw [baseChange, map_c₄, HeightOneSpectrum.valuation_of_algebraMap, hc₄]
  have hvc₆ : v₀.valuation K (W.baseChange K).c₆ ≤ WithZero.exp (-6) := by
    rw [baseChange, map_c₆, HeightOneSpectrum.valuation_of_algebraMap]
    exact (v₀.intValuation_le_pow_iff_mem _ 6).mpr hc₆
  have hv48 : v₀.valuation K 48 = 1 := by
    rw [show (48 : K) = 2 ^ 4 * 3 by norm_num, map_mul, map_pow, hv2, hv3, one_pow, one_mul]
  have hv864 : v₀.valuation K 864 = 1 := by
    rw [show (864 : K) = 2 ^ 5 * 3 ^ 3 by norm_num, map_mul, map_pow, map_pow, hv2, hv3, one_pow,
      one_pow, one_mul]
  have hv : (v₀.valuation K).Integers (Localization.AtPrime v₀.asIdeal) :=
    v₀.integers_valuation_of_isLocalizationAtPrime _
  have hint : IsIntegral (Localization.AtPrime v₀.asIdeal) (D • W.baseChange K) := by
    rw [hD]
    refine isIntegral_of_exists_lift _ ⟨0, map_zero _⟩ ⟨0, map_zero _⟩ ⟨0, map_zero _⟩
      (hv.exists_of_le_one ?_) (hv.exists_of_le_one ?_)
    · simp [hvα, hvc₄, hv48, ← WithZero.exp_add]
    · simpa [hvα, hv864, ← WithZero.exp_add] using mul_le_mul_right hvc₆ (WithZero.exp 6)
  have hDu : (D.u : K) = algebraMap O K α := by
    simp [D]
  have hmin : IsMinimal (Localization.AtPrime v₀.asIdeal) (D • W.baseChange K) := by
    refine isMinimal_of_valuation_c₄_eq_one _ _ ?_
    rw [HeightOneSpectrum.valuation_maximalIdeal_localizationAtPrime, variableChange_c₄,
      Units.val_inv_eq_inv_val, hDu]
    simp [hvα, hvc₄, ← WithZero.exp_add]
  have hord : (v₀.valuation K).ord (D.u : K) = 1 := by
    rw [Valuation.ord_eq_iff_valuation_eq_exp_neg _ (by simp), hDu, hvα]
  have h0 : obstructionExponentAt O v₀ (D • W.baseChange K) = 0 :=
    (obstructionExponentAt_eq_zero_iff_isMinimal O v₀ _).mpr hmin
  rw [obstructionExponentAt_smul, hord] at h0
  omega

/-- **Every height-one prime not containing `6` is the exceptional prime of a semi-global minimal
model**: for suitable `a₄`, `a₆ ∈ O`, the equation `y² + xy = x³ + a₄x + a₆` is elliptic, minimal at
every other height-one prime, and has obstruction exponent one at `v₀`. -/
lemma exists_isSharpSemiGlobalMinimalAt_of_six_notMem (h6 : (6 : O) ∉ v₀.asIdeal) :
    ∃ (W : WeierstrassCurve K) (_ : W.IsElliptic), IsSharpSemiGlobalMinimalAt O v₀ W := by
  have : v₀.asIdeal.IsMaximal := v₀.isMaximal
  rcases v₀.intValuation_exists_uniformizer with ⟨α, hα⟩
  rcases IsMaximal.exists_inv_pow v₀.asIdeal (v₀.isPrime.two_pow_mul_three_pow_notMem h6 4 1) 5 with
    ⟨y, i, hi, hyi⟩
  rcases IsMaximal.exists_inv_pow v₀.asIdeal (v₀.isPrime.two_pow_mul_three_pow_notMem h6 5 3) 7 with
    ⟨z, j, hj, hzj⟩
  let a₄ : O := y * (1 - α ^ 4)
  have hc₄ : 1 - 48 * a₄ = α ^ 4 + i * (1 - α ^ 4) := by
    linear_combination (α ^ 4 - 1) * hyi
  have hvc₄ : v₀.intValuation (1 - 48 * a₄) = WithZero.exp (-4) := by
    rw [hc₄, Valuation.map_add_eq_of_lt_left]
    · simp [hα]
    · rw [map_mul, map_pow, hα]
      exact (mul_le_of_le_one_right' (v₀.intValuation_le_one _)).trans_lt
        (((v₀.intValuation_le_pow_iff_mem i 5).mpr hi).trans_lt (by simp))
  have hc₄₀ : 1 - 48 * a₄ ≠ 0 := fun h ↦ WithZero.exp_ne_zero (by rw [← hvc₄, h, map_zero])
  have hS : {q : HeightOneSpectrum O | 1 - 48 * a₄ ∈ q.asIdeal}.Finite :=
    (Ideal.finite_factors (by simpa using hc₄₀)).subset fun q hq ↦ Ideal.dvd_span_singleton.mpr hq
  have hv₀S : v₀ ∈ hS.toFinset :=
    hS.mem_toFinset.mpr ((v₀.intValuation_lt_one_iff_mem _).mp (by simp [hvc₄]))
  classical
  rcases exists_forall_sub_mem_ideal HeightOneSpectrum.asIdeal (fun q ↦ if q = v₀ then 7 else 1)
    (fun q _ ↦ q.prime) (fun _ _ _ _ h ↦ mt HeightOneSpectrum.ext h)
    (fun q : hS.toFinset ↦ if (q : HeightOneSpectrum O) = v₀ then z * (72 * a₄ - 1) else 0) with
    ⟨a₆, ha₆⟩
  have ha₆v₀ : a₆ - z * (72 * a₄ - 1) ∈ v₀.asIdeal ^ 7 := by
    simpa using ha₆ v₀ hv₀S
  have ha₆q (q : HeightOneSpectrum O) (hq : 1 - 48 * a₄ ∈ q.asIdeal) (hqv₀ : q ≠ v₀) :
      a₆ ∈ q.asIdeal := by
    simpa [hqv₀] using ha₆ q (hS.mem_toFinset.mpr hq)
  let W : WeierstrassCurve O := ⟨1, 0, 0, a₄, a₆⟩
  have hWc₄ : W.c₄ = 1 - 48 * a₄ := by
    simp only [c₄, b₂, b₄]
    ring1
  have hWc₆ : W.c₆ = (72 * a₄ - 1) * j - 864 * (a₆ - z * (72 * a₄ - 1)) := by
    simp only [c₆, b₂, b₄, b₆]
    linear_combination (1 - 72 * a₄) * hzj
  have hWc₆v₀ : W.c₆ ∈ v₀.asIdeal ^ 7 := by
    rw [hWc₆]
    exact sub_mem (Ideal.mul_mem_left _ _ hj) (Ideal.mul_mem_left _ _ ha₆v₀)
  have hrel : 2 * W.c₆ + 3 * W.c₄ = 1 - 1728 * a₆ := by
    simp only [c₆, c₄, b₂, b₆]
    ring1
  have hvΔ : v₀.intValuation (W.c₄ ^ 3 - W.c₆ ^ 2) = WithZero.exp (-12) := by
    rw [Valuation.map_sub_eq_of_lt_left, map_pow, hWc₄, hvc₄]
    · simp
    · rw [map_pow, map_pow, hWc₄, hvc₄]
      exact (pow_le_pow_left₀ zero_le ((v₀.intValuation_le_pow_iff_mem _ 7).mpr hWc₆v₀) 2).trans_lt
        (by simp)
  have hΔ : W.Δ ≠ 0 := fun h ↦ WithZero.exp_ne_zero (by
    rw [← hvΔ, ← W.c_relation, h, mul_zero, map_zero])
  have hE : (W.baseChange K).IsElliptic := ⟨isUnit_iff_ne_zero.mpr (by
    rw [baseChange, map_Δ]
    exact (map_ne_zero_iff _ (IsFractionRing.injective O K)).mpr hΔ)⟩
  refine ⟨W.baseChange K, hE, .of_isIntegral_of_isMinimal_of_obstructionExponentAt_eq_one
    inferInstance (fun q hq ↦ isMinimal_baseChange_of_Δ_notMem_or_c₄_notMem W ?_)
    (obstructionExponentAt_baseChange_eq_one W h6 (hWc₄ ▸ hvc₄)
      (Ideal.pow_le_pow_right (by norm_num) hWc₆v₀))⟩
  by_cases hqc : W.c₄ ∈ q.asIdeal
  · refine Or.inl fun hΔq ↦ q.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr ?_)
    have hc₆q : W.c₆ ∈ q.asIdeal := q.isPrime.mem_of_pow_mem 2 (by
      rw [show W.c₆ ^ 2 = W.c₄ ^ 3 - 1728 * W.Δ by linear_combination W.c_relation]
      exact sub_mem (Ideal.pow_mem_of_mem _ hqc 3 (by norm_num)) (Ideal.mul_mem_left _ _ hΔq))
    rw [show (1 : O) = 2 * W.c₆ + 3 * W.c₄ + 1728 * a₆ by linear_combination -hrel]
    exact add_mem (add_mem (Ideal.mul_mem_left _ _ hc₆q) (Ideal.mul_mem_left _ _ hqc))
      (Ideal.mul_mem_left _ _ (ha₆q q (hWc₄ ▸ hqc) hq))
  · exact Or.inr hqc

end Dedekind

section NumberField

variable {K : Type*} [Field K] [NumberField K]

/-- **Every ideal class of a number field is the obstruction class of an elliptic curve** (LMFDB
`ec.global_minimal_model`): the class contains a prime not containing `6`, which is the exceptional
prime of a semi-global minimal model of some elliptic curve. -/
lemma exists_globalMinimalityClass_eq (c : ClassGroup (𝓞 K)) :
    ∃ (E : WeierstrassCurve K) (_ : E.IsElliptic), globalMinimalityClass (𝓞 K) E = c := by
  have hfin : {v : HeightOneSpectrum (𝓞 K) | (6 : 𝓞 K) ∈ v.asIdeal}.Finite :=
    (Ideal.finite_factors (by simp)).subset fun v hv ↦ Ideal.dvd_span_singleton.mpr hv
  rcases ((infinite_setOf_classGroupMk_eq c).sdiff hfin).nonempty with ⟨v₀, hv₀, h6⟩
  rcases exists_isSharpSemiGlobalMinimalAt_of_six_notMem (K := K) h6 with ⟨E, hE, h⟩
  exact ⟨E, hE, h.classGroupMk_eq_globalMinimalityClass.symm.trans hv₀⟩

/-- **Over a number field of class number greater than one, some elliptic curve has no global
minimal model** (LMFDB `ec.semi_global_minimal_model`): the curve whose obstruction class is a
nontrivial ideal class. -/
lemma exists_forall_not_isGlobalMinimal_smul (h : 1 < classNumber K) : ∃ (E : WeierstrassCurve K)
    (_ : E.IsElliptic), ∀ C : VariableChange K, ¬IsGlobalMinimal (𝓞 K) (C • E) := by
  have : Nontrivial (ClassGroup (𝓞 K)) := Fintype.one_lt_card_iff_nontrivial.mp h
  rcases exists_ne (1 : ClassGroup (𝓞 K)) with ⟨c, hc⟩
  rcases exists_globalMinimalityClass_eq c with ⟨E, hE, hEc⟩
  exact ⟨E, hE, fun C hC ↦ hc (hEc ▸ (globalMinimalityClass_eq_one_iff (𝓞 K) E).mpr ⟨C, hC⟩)⟩

end NumberField

end WeierstrassCurve
