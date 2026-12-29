import LeanBridge.ForMathlib.AlgebraicGeometry.EllipticCurve.Isogeny.Class
import LeanBridge.ForMathlib.NumberTheory.UnitEquation.Hyperelliptic
import TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.DiscriminantIdeal
import TauCeti.AlgebraicGeometry.EllipticCurve.ShortWeierstrass
import TauCeti.RingTheory.DedekindDomain.Localization.AtPrime
import TauCeti.RingTheory.DedekindDomain.SInteger.SelmerGroup.NumberField
import TauCeti.RingTheory.DedekindDomain.SelmerGroup

/-!
# Shafarevich's theorem for elliptic curves

Let `K` be a number field and `S` a finite set of primes of `𝓞 K`. **Shafarevich's theorem** states
that only finitely many elliptic curves over `K`, up to isomorphism over `K`, have good reduction at
every prime outside `S`. Good reduction at a prime `v` is read, as in
`WeierstrassCurve.HasEverywhereGoodReduction`, on the minimal equation over the localisation
`Oᵥ = Localization.AtPrime v.asIdeal`.

The proof is Silverman's, with the invariants `c₄` and `c₆` in place of the coefficients of a short
Weierstrass equation, so that the primes above `2` and `3` need no special treatment.
* Locally, a change of variables `C` with scaling factor `u` scales `Δ` by `u⁻¹²` and `c₄` by `u⁻⁴`.
  If `C • W` has good reduction, then `v(Δ) = v(u)¹²`, and if `C • W` is integral, then
  `v(c₄) ≤ v(u)⁴`. So at a prime of good reduction `v(Δ)` is divisible by `12`, and if moreover `Δ`
  is a unit there, then `c₄` is integral there.
* Globally, the class of `Δ` modulo twelfth powers lies in the Selmer group `K(S, 12)`, which is
  finite. After a change of variables, the discriminant is one of finitely many representatives `D`
  of these classes, each a unit outside a finite set `T ⊇ S`. Then `c₄` is a `T`-integer and
  `c₆² = c₄³ - 1728 D`, so Siegel's theorem (`Polynomial.Separable.finite_setOfPred_sq_eq_eval`)
  leaves finitely many pairs `(c₄, c₆)`. In characteristic `0` the pair determines the equation up
  to a change of variables (Tau Ceti's `WeierstrassCurve.smul_ofCInvariants`).

## Main results

* `WeierstrassCurve.valuation_Δ_eq_of_hasGoodReduction_smul`: if `C • W` has good reduction, then
  `v(Δ) = v(u)¹²` for the scaling factor `u` of `C`.
* `WeierstrassCurve.valuation_c₄_le_of_isIntegral_smul`: if `C • W` is integral, then
  `v(c₄) ≤ v(u)⁴`.
* `WeierstrassCurve.valuation_c₄_le_one_of_hasGoodReduction_minimal`: a curve with good reduction
  whose discriminant is a unit has integral `c₄`.
* `WeierstrassCurve.finite_setOfPred_not_hasGoodReduction_minimal`: an elliptic curve over the
  fraction field of a Dedekind domain has good reduction at all but finitely many primes.
* `WeierstrassCurve.IsomorphismClass.finite_setOfPred_hasGoodReduction`: **Shafarevich's theorem**.

## References

* [J. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], IX.6.1.
-/

open IsDedekindDomain HeightOneSpectrum IsDiscreteValuationRing NumberField Polynomial

namespace WeierstrassCurve

variable {R O K : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [CommRing O]
  [IsDedekindDomain O] [Field K] [Algebra R K] [IsFractionRing R K] [Algebra O K]
  [IsFractionRing O K] {W : WeierstrassCurve K} {C : VariableChange K}

/-- **The discriminant of an equation whose transform has good reduction is a twelfth power up to a
unit**: if `C • W` has good reduction over `R`, then `v(Δ) = v(u)¹²` for the scaling factor `u` of
`C`. -/
lemma valuation_Δ_eq_of_hasGoodReduction_smul (h : (C • W).HasGoodReduction R) :
    (maximalIdeal R).valuation K W.Δ = (maximalIdeal R).valuation K C.u ^ 12 := by
  have h₁ : (maximalIdeal R).valuation K (C • W).Δ = 1 := h.goodReduction
  rw [variableChange_Δ, map_mul, map_pow, Units.val_inv_eq_inv_val, map_inv₀, inv_pow,
    inv_mul_eq_one₀ <| pow_ne_zero 12 <| (Valuation.ne_zero_iff _).mpr C.u.ne_zero] at h₁
  exact h₁.symm

variable (C) in
/-- **The `c₄` of an equation whose transform is integral is bounded by the scaling factor**: if
`C • W` is integral over `R`, then `v(c₄) ≤ v(u)⁴` for the scaling factor `u` of `C`. -/
lemma valuation_c₄_le_of_isIntegral_smul [IsIntegral R (C • W)] :
    (maximalIdeal R).valuation K W.c₄ ≤ (maximalIdeal R).valuation K C.u ^ 4 := by
  have h : (maximalIdeal R).valuation K (C • W).c₄ ≤ 1 := by
    simpa [← integralModel_c₄_eq R (C • W)] using valuation_le_one _ _
  rw [variableChange_c₄, map_mul, map_pow, Units.val_inv_eq_inv_val, map_inv₀, inv_pow] at h
  exact (inv_mul_le_one₀ <| pow_pos ((Valuation.pos_iff _).mpr C.u.ne_zero) 4).mp h

/-- **A curve with good reduction whose discriminant is a unit has integral `c₄`.** The minimal
equation `C • W` has a unit discriminant, so the scaling factor `u` of `C` has `v(u)¹² = 1`, hence
`v(u) = 1`, and `v(c₄) ≤ v(u)⁴ = 1`. -/
lemma valuation_c₄_le_one_of_hasGoodReduction_minimal (h : (W.minimal R).HasGoodReduction R)
    (hΔ : (maximalIdeal R).valuation K W.Δ = 1) : (maximalIdeal R).valuation K W.c₄ ≤ 1 := by
  rcases W.exists_smul_eq_minimal R with ⟨C, hC⟩
  rw [← hC] at h
  have : IsMinimal R (C • W) := h.toIsMinimal
  have hu : (maximalIdeal R).valuation K C.u = 1 := (pow_eq_one_iff_of_nonneg zero_le
    (by norm_num)).mp <| (valuation_Δ_eq_of_hasGoodReduction_smul h).symm.trans hΔ
  simpa [hu] using valuation_c₄_le_of_isIntegral_smul (R := R) C

variable (W) in
/-- **An elliptic curve has good reduction at all but finitely many primes**: over the fraction
field of a Dedekind domain `O`, the primes `v` at which the minimal equation over
`Oᵥ = Localization.AtPrime v.asIdeal` has bad reduction are those dividing the minimal discriminant
ideal (Tau Ceti's `WeierstrassCurve.dvd_minimalDiscriminantIdeal_iff`), which is nonzero. -/
lemma finite_setOfPred_not_hasGoodReduction_minimal [W.IsElliptic] : {v : HeightOneSpectrum O |
    ¬(W.minimal (Localization.AtPrime v.asIdeal)).HasGoodReduction
      (Localization.AtPrime v.asIdeal)}.Finite :=
  (Ideal.finite_factors (minimalDiscriminantIdeal_ne_bot O W)).subset fun v hv ↦
    (dvd_minimalDiscriminantIdeal_iff W v).mpr hv

variable [NumberField K] in
/-- **Shafarevich's theorem** (Silverman, IX.6.1): let `K` be a number field and `S` a finite set of
primes of `𝓞 K`. Then only finitely many isomorphism classes of elliptic curves over `K` have good
reduction at every prime `v ∉ S`, that is, a minimal equation over `Localization.AtPrime v.asIdeal`
with good reduction. -/
lemma IsomorphismClass.finite_setOfPred_hasGoodReduction {S : Set (HeightOneSpectrum (𝓞 K))}
    (hS : S.Finite) : {c : IsomorphismClass K | ∃ (E : WeierstrassCurve K) (_ : E.IsElliptic),
      ⟦E⟧ = c ∧ ∀ v ∉ S, (E.minimal (Localization.AtPrime v.asIdeal)).HasGoodReduction
        (Localization.AtPrime v.asIdeal)}.Finite := by
  have hG : (K⟮S,12⟯ : Set (Units.ModPow K 12)).Finite :=
    finite_selmerGroup_of_numberField K S 12 hS
  let r (c : Units.ModPow K 12) : K := (c.out : Kˣ)
  let T : Set (HeightOneSpectrum (𝓞 K)) :=
    S ∪ ⋃ c ∈ (K⟮S,12⟯ : Set (Units.ModPow K 12)), {v | v.valuation K (r c) ≠ 1}
  have hT : T.Finite :=
    hS.union <| hG.biUnion fun c _ ↦ finite_setOfPred_valuation_ne_one (Units.ne_zero _)
  have hP (c : Units.ModPow K 12) :
      {p : K × K | p.1 ∈ T.integer K ∧ p.2 ^ 2 = (X ^ 3 - C (1728 * r c)).eval p.1}.Finite :=
    (separable_X_pow_sub_C (1728 * r c) (by norm_num) <| mul_ne_zero (by norm_num)
      (Units.ne_zero _)).finite_setOfPred_sq_eq_eval (natDegree_X_pow_sub_C _).ge hT
  refine (hG.biUnion fun c _ ↦ (hP c).image fun p ↦
    (⟦ofCInvariants p.1 p.2⟧ : IsomorphismClass K)).subset ?_
  rintro _ ⟨E, _, rfl, hE⟩
  rcases QuotientGroup.mk_out_eq_mul (powMonoidHom 12 : Kˣ →* Kˣ).range E.Δ' with
    ⟨⟨_, w, rfl⟩, hw⟩
  let V : VariableChange K := ⟨w⁻¹, 0, 0, 0⟩
  have hΔ : (V • E).Δ = r E.Δ' := by
    rw [variableChange_Δ, mul_comm]
    simp [V, r, hw]
  have hc : (E.Δ' : Units.ModPow K 12) ∈ K⟮S,12⟯ := mk_mem_selmerGroup_iff.mpr fun v hv ↦ by
    rcases E.exists_smul_eq_minimal (Localization.AtPrime v.asIdeal) with ⟨C, hC⟩
    have h : (C • E).HasGoodReduction (Localization.AtPrime v.asIdeal) := hC ▸ hE v hv
    have h₁ : v.valuation K E.Δ' = v.valuation K C.u ^ 12 := by
      simpa [valuation_maximalIdeal_localizationAtPrime] using
        valuation_Δ_eq_of_hasGoodReduction_smul h
    simpa using dvd_toAdd_valuationOfNeZero v h₁
  refine Set.mem_biUnion hc ⟨((V • E).c₄, (V • E).c₆), ⟨(Set.mem_integer_iff K T).mpr
    fun v hv ↦ ?_, ?_⟩, ?_⟩
  · have hvS : v ∉ S := fun h ↦ hv (Set.mem_union_left _ h)
    have hv₁ : v.valuation K (V • E).Δ = 1 :=
      hΔ ▸ not_not.mp fun h ↦ hv (Set.mem_union_right _ (Set.mem_biUnion hc h))
    simpa [valuation_maximalIdeal_localizationAtPrime] using
      valuation_c₄_le_one_of_hasGoodReduction_minimal
        ((hasGoodReduction_minimal_smul_iff _ V E).mpr (hE v hvS))
        (by rwa [valuation_maximalIdeal_localizationAtPrime])
  · rw [eval_sub, eval_pow, eval_X, eval_C, ← hΔ]
    linear_combination (V • E).c_relation
  · let _ : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
    let _ : Invertible (3 : K) := invertibleOfNonzero three_ne_zero
    exact (mk_eq_mk_iff.mpr ⟨V⁻¹ * ⟨1, (V • E).b₂ / 12, (V • E).a₁ / 2, (V • E).a₃ / 2⟩, by
      rw [mul_smul, smul_ofCInvariants, inv_smul_smul]⟩).symm

end WeierstrassCurve
