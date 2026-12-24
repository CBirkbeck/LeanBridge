import LeanBridge.ForMathlib.NumberTheory.ModularCurve.GammaZeroCurve

/-!
# `ℚ` is the full field of constants of `ℚ(j, j_N)`

Let `F_N` be Tau Ceti's field of modular functions of level `N` with coefficients in `ℚ(ζ_N)`, and
`ℚ(j, j_N)` inside it the function field of `gammaZeroCurve N`, the regular proper curve over `ℚ`
that models `X₀(N)`. This file shows that `ℚ` is algebraically closed in `ℚ(j, j_N)`, in Tau Ceti's
form `IsIntegrallyClosedIn ℚ`: the hypothesis "`k` is the full field of constants" under which Tau
Ceti's genus, Serre duality and canonical bundle of a curve apply.

The proof reads `q`-expansions at the cusp `∞`. Both `j` and `j_N` have rational expansions, so
every element of `ℚ(j, j_N)` does. An element integral over `ℚ` is integral over `ℂ`, hence a
constant function, as `ℂ` is algebraically closed; and a constant with a rational expansion is
rational.

## Main results

* `LeanBridge.ModularFunctionField.modularJ_mem_coeffSubfield_bot`: `j` has a rational expansion.
* `LeanBridge.ModularFunctionField.coe_mem_coeffSubfield_bot`: every element of `ℚ(j, j_N)` has a
  rational expansion.
* `LeanBridge.ModularFunctionField.isIntegrallyClosedIn_gammaZeroFunctionField`: `ℚ` is
  algebraically closed in `ℚ(j, j_N)`.
* `LeanBridge.ModularFunctionField.isIntegrallyClosedIn_functionField_gammaZeroCurve`: `ℚ` is
  algebraically closed in the function field of `gammaZeroCurve N`.
-/

open CongruenceSubgroup Subgroup.CompactifiedQuotient TauCeti TauCeti.RiemannSurface
open scoped IntermediateField

namespace LeanBridge.ModularFunctionField

variable {N : ℕ} [NeZero N]

variable (N) in
/-- **`j` has rational `q`-expansion** at `∞` on `X(N)`. -/
lemma modularJ_mem_coeffSubfield_bot :
    (modularJ N : MeromorphicFunction ((Gamma N).map sl2zToPSL2R).CompactifiedQuotient) ∈
      coeffSubfield (cuspDatumInftyGamma N) ⊥ := by
  rw [modularJ, coe_modularFunctionFieldMapOfLevelOne_apply]
  exact (compactifiedQuotientComap_mem_coeffSubfield_iff _ (by simp)).mpr
    (ModularGroup.jMeromorphicFunction_mem_coeffSubfield ⊥)

/-- **Every element of `ℚ(j, j_N)` has rational `q`-expansion** at `∞` on `X(N)`. -/
lemma coe_mem_coeffSubfield_bot (x : gammaZeroFunctionField N) : ((x : modularFunctionField N) :
    MeromorphicFunction ((Gamma N).map sl2zToPSL2R).CompactifiedQuotient) ∈
      coeffSubfield (cuspDatumInftyGamma N) ⊥ := by
  have hx : (x : modularFunctionField N) ∈ Subfield.closure {modularJ N, modularJN N} := by
    rw [← toSubfield_restrictScalars_gammaZeroFunctionField]
    exact x.2
  have h : Subfield.closure {modularJ N, modularJN N} ≤
      (coeffSubfield (cuspDatumInftyGamma N) ⊥).comap (modularFunctionField N).subtype :=
    Subfield.closure_le.mpr (Set.insert_subset (modularJ_mem_coeffSubfield_bot N)
      (Set.singleton_subset_iff.mpr (scaledJMeromorphicFunctionOfLevel_mem_coeffSubfield_bot N)))
  exact h hx

variable (N) in
/-- **`ℚ` is algebraically closed in `ℚ(j, j_N)`** (LMFDB `modcurve.x0`): an element integral over
`ℚ` is a constant function, and its rational `q`-expansion makes the constant rational. -/
lemma isIntegrallyClosedIn_gammaZeroFunctionField :
    IsIntegrallyClosedIn ℚ (gammaZeroFunctionField N) := by
  refine isIntegrallyClosedIn_iff.mpr ⟨(algebraMap ℚ _).injective, fun {x} hx ↦ ?_⟩
  have : CharZero (MeromorphicFunction ((Gamma N).map sl2zToPSL2R).CompactifiedQuotient) :=
    charZero_of_injective_algebraMap (algebraMap ℂ _).injective
  let ι : gammaZeroFunctionField N →+*
      MeromorphicFunction ((Gamma N).map sl2zToPSL2R).CompactifiedQuotient :=
    (modularFunctionField N).subtype.comp
      ((gammaZeroFunctionField N).restrictScalars ℚ).val.toRingHom
  have hy : IsIntegral ℂ (ι x) := (hx.map ι.toRatAlgHom).tower_top
  have hb : ℂ⟮ι x⟯ = ⊥ := by
    have : FiniteDimensional ℂ ℂ⟮ι x⟯ := IntermediateField.adjoin.finiteDimensional hy
    exact IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic _
  rcases IntermediateField.mem_bot.mp (IntermediateField.adjoin_simple_eq_bot_iff.mp hb) with
    ⟨c, hc⟩
  have hq : c ∈ (⊥ : Subfield ℂ) := (algebraMap_mem_coeffSubfield (D := cuspDatumInftyGamma N)).mp
    (hc ▸ coe_mem_coeffSubfield_bot x)
  rcases RingHom.mem_fieldRange.mp (bot_le (a := (Rat.castHom ℂ).fieldRange) hq) with ⟨q, rfl⟩
  exact ⟨q, ι.injective (by rw [← hc]; simp only [eq_ratCast, map_ratCast])⟩

variable (N) in
/-- **`ℚ` is algebraically closed in the function field of `gammaZeroCurve N`** (LMFDB
`modcurve.x0`), the model over `ℚ` of `X₀(N)`. -/
lemma isIntegrallyClosedIn_functionField_gammaZeroCurve :
    IsIntegrallyClosedIn ℚ (gammaZeroCurve N).toScheme.functionField :=
  (gammaZeroCurveFunctionFieldEquiv N).isIntegrallyClosedIn.mpr
    (isIntegrallyClosedIn_gammaZeroFunctionField N)

end LeanBridge.ModularFunctionField
