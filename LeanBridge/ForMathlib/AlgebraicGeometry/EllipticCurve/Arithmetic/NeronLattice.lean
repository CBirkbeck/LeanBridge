import LeanBridge.ForMathlib.Analysis.SpecialFunctions.Elliptic.Period.InvariantDifferential
import TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.NeronLattice
import TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.RealPeriod
import TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.Semistable

/-!
# The real period and the Faltings height of the Néron lattice

The Néron lattice `Λ_E` of an elliptic curve `E` over `ℚ` is the period lattice of a global minimal
model of `E` (LMFDB `ec.q.period_lattice`): Tau Ceti's `WeierstrassCurve.neronLattice`, the period
lattice of the reduced minimal model, which is the period lattice of every global minimal model
(`WeierstrassCurve.IsGlobalMinimal.neronLattice_eq`). By
`WeierstrassCurve.Projective.range_homologyPeriodHom_invariantDifferential`, it is the lattice of
the periods of the invariant differential of that model.

It has a `ℤ`-basis `⟨x, y i⟩` when `Δ > 0` and `⟨2x, x + y i⟩` when `Δ < 0`, with `x` and `y`
positive. For every such basis, its real period `2x` is the real period `Ω_E` of the Birch and
Swinnerton-Dyer conjecture, Tau Ceti's `WeierstrassCurve.minimalRealPeriod`.

Its covolume `A`, the area of a fundamental period parallelogram, defines the Faltings height
`h(E) = -(1/2) log A` (LMFDB `ec.q.faltings_height`). The stable Faltings height is

`h_stable(E) = (1/12) (log denom(j) - log |Δ|) - (1/2) log A(E)`,

where `j` is the `j`-invariant, `Δ` the discriminant of the equation `E` and `A(E)` the covolume of
its period lattice. Under a change of variables with scaling factor `u`, `Δ` becomes `u⁻¹² Δ` and
`A(E)` becomes `u² A(E)`, so the stable height does not depend on the model. On the reduced minimal
model it differs from the Faltings height by `(1/12) (log denom(j) - log |Δ_min|)`, which vanishes
on a semistable curve, where `denom(j) = |Δ_min|`.

The definitions here take `A` to be the covolume `ZLattice.covolume` of the lattices themselves;
`WeierstrassCurve.faltingsHeight` and `WeierstrassCurve.stableFaltingsHeight` take it to be the
integral `WeierstrassCurve.periodCovolume` instead, which is that covolume
(`WeierstrassCurve.periodCovolume_eq_covolume_periodLattice`), so the two pairs of heights agree.

## Main definitions

* `WeierstrassCurve.latticeFaltingsHeight`: the Faltings height (LMFDB `ec.q.faltings_height`).
* `WeierstrassCurve.latticeStableFaltingsHeight`: the stable Faltings height
  (LMFDB `ec.q.faltings_height`).

## Main results

* `WeierstrassCurve.exists_basis_neronLattice_of_pos`,
  `WeierstrassCurve.exists_basis_neronLattice_of_neg`: the Néron lattice has a `ℤ`-basis
  `⟨x, y i⟩` when `Δ > 0`, and `⟨2x, x + y i⟩` when `Δ < 0`.
* `WeierstrassCurve.minimalRealPeriod_eq_of_basis_of_pos`,
  `WeierstrassCurve.minimalRealPeriod_eq_of_basis_of_neg`: the real period of the Néron lattice is
  `Ω_E`.
* `WeierstrassCurve.latticeFaltingsHeight_variableChange`: the Faltings height is an isomorphism
  invariant.
* `WeierstrassCurve.latticeStableFaltingsHeight_variableChange`: the stable Faltings height does not
  depend on the model.
* `WeierstrassCurve.latticeStableFaltingsHeight_eq_latticeFaltingsHeight_add`: the stable height is
  the Faltings height plus `(1/12) (log denom(j) - log |Δ_min|)`.
* `WeierstrassCurve.IsSemistable.den_j_eq_absNorm_minimalDiscriminantIdeal`: on a semistable curve,
  `denom(j) = |Δ_min|`.
* `WeierstrassCurve.IsSemistable.den_j_eq_abs_Δ`: on a global minimal model of a semistable curve,
  `denom(j) = |Δ|`.
* `WeierstrassCurve.IsSemistable.latticeStableFaltingsHeight_eq`: the two heights agree on a
  semistable curve.

## References

* J. H. Silverman, *The Arithmetic of Elliptic Curves*, 2nd ed., Graduate Texts in Mathematics
  106, Springer, 2009, §VII.1 and §VIII.8.
* G. Faltings, *Endlichkeitssätze für abelsche Varietäten über Zahlkörpern*, Invent. Math. 73
  (1983), 349–366.
-/

open Complex Module Submodule

namespace WeierstrassCurve

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (C : VariableChange ℚ)

/-- **The Néron lattice is rectangular when `Δ > 0`** (LMFDB `ec.q.period_lattice`): the Néron
lattice of an elliptic curve `E` over `ℚ` of positive discriminant has a `ℤ`-basis `⟨x, y i⟩` where
`x` and `y` are positive. -/
lemma exists_basis_neronLattice_of_pos (h : 0 < E.Δ) : ∃ x y : ℝ, 0 < x ∧ 0 < y ∧
    ∃ b : Basis (Fin 2) ℤ E.neronLattice, (b 0 : ℂ) = x ∧ (b 1 : ℂ) = y * I := by
  rcases exists_pos_Δ_reducedMinimalModel_eq_mul E with ⟨c, hc, hΔ⟩
  rw [neronLattice_eq_periodLattice_map_map]
  refine exists_basis_periodLattice_of_pos _ ?_
  rw [map_Δ, hΔ, eq_ratCast]
  exact_mod_cast mul_pos hc h

/-- **The Néron lattice is rhombic when `Δ < 0`** (LMFDB `ec.q.period_lattice`): the Néron lattice
of an elliptic curve `E` over `ℚ` of negative discriminant has a `ℤ`-basis `⟨2x, x + y i⟩` where `x`
and `y` are positive. -/
lemma exists_basis_neronLattice_of_neg (h : E.Δ < 0) : ∃ x y : ℝ, 0 < x ∧ 0 < y ∧
    ∃ b : Basis (Fin 2) ℤ E.neronLattice, (b 0 : ℂ) = 2 * x ∧ (b 1 : ℂ) = x + y * I := by
  rcases exists_pos_Δ_reducedMinimalModel_eq_mul E with ⟨c, hc, hΔ⟩
  rw [neronLattice_eq_periodLattice_map_map]
  refine exists_basis_periodLattice_of_neg _ ?_
  rw [map_Δ, hΔ, eq_ratCast]
  exact_mod_cast mul_neg_of_pos_of_neg hc h

/-- **The real period of the Néron lattice is `Ω_E` when `Δ > 0`** (LMFDB `ec.q.period_lattice`):
if the discriminant of an elliptic curve `E` over `ℚ` is positive, then for every `ℤ`-basis
`⟨x, y i⟩` of its Néron lattice with `x` and `y` positive, `2x` is the real period `Ω_E` of `E`. -/
lemma minimalRealPeriod_eq_of_basis_of_pos (h : 0 < E.Δ) (b : Basis (Fin 2) ℤ E.neronLattice)
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hb₀ : (b 0 : ℂ) = x) (hb₁ : (b 1 : ℂ) = y * I) :
    E.minimalRealPeriod = 2 * x := by
  rcases exists_pos_Δ_reducedMinimalModel_eq_mul E with ⟨c, hc, hΔ⟩
  refine realPeriod_eq_of_basis_of_pos _ ?_
    (b.map (.ofEq _ _ E.neronLattice_eq_periodLattice_map_map)) hx hy hb₀ hb₁
  rw [map_Δ, hΔ, eq_ratCast]
  exact_mod_cast mul_pos hc h

/-- **The real period of the Néron lattice is `Ω_E` when `Δ < 0`** (LMFDB `ec.q.period_lattice`):
if the discriminant of an elliptic curve `E` over `ℚ` is negative, then for every `ℤ`-basis
`⟨2x, x + y i⟩` of its Néron lattice with `x` and `y` positive, `2x` is the real period `Ω_E` of
`E`. -/
lemma minimalRealPeriod_eq_of_basis_of_neg (h : E.Δ < 0) (b : Basis (Fin 2) ℤ E.neronLattice)
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hb₀ : (b 0 : ℂ) = 2 * x) (hb₁ : (b 1 : ℂ) = x + y * I) :
    E.minimalRealPeriod = 2 * x := by
  rcases exists_pos_Δ_reducedMinimalModel_eq_mul E with ⟨c, hc, hΔ⟩
  refine realPeriod_eq_of_basis_of_neg _ ?_
    (b.map (.ofEq _ _ E.neronLattice_eq_periodLattice_map_map)) hx hy hb₀ hb₁
  rw [map_Δ, hΔ, eq_ratCast]
  exact_mod_cast mul_neg_of_pos_of_neg hc h

/-- The **Faltings height** `h(E) = -(1/2) log A` (LMFDB `ec.q.faltings_height`) of an elliptic
curve over `ℚ`, where `A` is the covolume of its Néron lattice, the lattice of periods of the
invariant differential of a global minimal model. -/
noncomputable def latticeFaltingsHeight : ℝ :=
  -Real.log (ZLattice.covolume E.neronLattice) / 2

/-- The **stable Faltings height** `h_stable(E) = (1/12) (log denom(j) - log |Δ|) - (1/2) log A`
(LMFDB `ec.q.faltings_height`) of an elliptic curve over `ℚ`, where `j` is its `j`-invariant, `Δ`
the discriminant of the equation `E` and `A` the covolume of its period lattice, the lattice of
periods of its invariant differential. It does not depend on the equation
(`WeierstrassCurve.latticeStableFaltingsHeight_variableChange`). -/
noncomputable def latticeStableFaltingsHeight : ℝ :=
  (Real.log E.j.den - Real.log |(E.Δ : ℝ)|) / 12 -
    Real.log (ZLattice.covolume (E.map (algebraMap ℚ ℂ)).periodLattice) / 2

/-- **The Faltings height is an isomorphism invariant**, unchanged by a change of variables. -/
@[simp]
lemma latticeFaltingsHeight_variableChange :
    (C • E).latticeFaltingsHeight = E.latticeFaltingsHeight := by
  simp only [latticeFaltingsHeight, VariableChange.neronLattice_smul]

/-- A change of variables with scaling factor `u` multiplies the covolume of the period lattice by
`u²`. -/
lemma covolume_periodLattice_map_variableChange :
    ZLattice.covolume ((C • E).map (algebraMap ℚ ℂ)).periodLattice =
      ((C.u : ℚ) : ℝ) ^ 2 * ZLattice.covolume (E.map (algebraMap ℚ ℂ)).periodLattice := by
  simpa only [map_variableChange, VariableChange.map_u, Units.coe_map, MonoidHom.coe_ofClass,
    eq_ratCast, norm_ratCast, sq_abs] using
    covolume_variableChange_periodLattice (E := E.map (algebraMap ℚ ℂ)) (C.map (algebraMap ℚ ℂ))

/-- **The stable Faltings height does not depend on the model** (LMFDB `ec.q.faltings_height`):
under a change of variables with scaling factor `u`, `log |Δ|` drops by `12 log |u|` and `log A`
grows by `2 log |u|`. -/
@[simp]
lemma latticeStableFaltingsHeight_variableChange :
    (C • E).latticeStableFaltingsHeight = E.latticeStableFaltingsHeight := by
  have hu : ((C.u : ℚ) : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr C.u.ne_zero
  have hΔ : |(E.Δ : ℝ)| ≠ 0 := abs_ne_zero.mpr (Rat.cast_ne_zero.mpr E.isUnit_Δ.ne_zero)
  have hA : ZLattice.covolume (E.map (algebraMap ℚ ℂ)).periodLattice ≠ 0 :=
    (ZLattice.covolume_pos (E.map (algebraMap ℚ ℂ)).periodLattice).ne'
  rw [latticeStableFaltingsHeight, latticeStableFaltingsHeight, variableChange_j, variableChange_Δ,
    covolume_periodLattice_map_variableChange, Rat.cast_mul, Rat.cast_pow, Units.val_inv_eq_inv_val,
    Rat.cast_inv, abs_mul, abs_pow, abs_inv, Real.log_mul (pow_ne_zero 2 hu) hA,
    Real.log_mul (pow_ne_zero 12 (inv_ne_zero (abs_ne_zero.mpr hu))) hΔ, Real.log_pow,
    Real.log_pow, Real.log_inv, Real.log_abs]
  ring1

private lemma j_reducedMinimalModel : (reducedMinimalModel E).j = E.j := by
  rcases exists_smul_eq_reducedMinimalModel E with ⟨D, hD⟩
  simp only [← hD, variableChange_j]

/-- The stable Faltings height of the reduced minimal model of `E` is that of `E`. -/
lemma latticeStableFaltingsHeight_reducedMinimalModel :
    (reducedMinimalModel E).latticeStableFaltingsHeight = E.latticeStableFaltingsHeight := by
  rcases exists_smul_eq_reducedMinimalModel E with ⟨D, hD⟩
  simp only [← hD, latticeStableFaltingsHeight_variableChange]

/-- **The stable Faltings height is the Faltings height plus
`(1/12) (log denom(j) - log |Δ_min|)`** (LMFDB `ec.q.faltings_height`), where `|Δ_min|` is the norm
of the minimal discriminant ideal. -/
lemma latticeStableFaltingsHeight_eq_latticeFaltingsHeight_add : E.latticeStableFaltingsHeight =
    E.latticeFaltingsHeight +
      (Real.log E.j.den - Real.log (Ideal.absNorm (minimalDiscriminantIdeal ℤ E))) / 12 := by
  have hΔ :
      (Ideal.absNorm (minimalDiscriminantIdeal ℤ E) : ℝ) = |((reducedMinimalModel E).Δ : ℝ)| :=
    mod_cast E.absNorm_minimalDiscriminantIdeal
  rw [← E.latticeStableFaltingsHeight_reducedMinimalModel, latticeStableFaltingsHeight,
    latticeFaltingsHeight, hΔ, j_reducedMinimalModel, neronLattice_def]
  ring1

/-- **On a semistable curve, `denom(j) = |Δ_min|`** (LMFDB `ec.q.faltings_height`): the
denominator of the `j`-invariant of a semistable elliptic curve over `ℚ` is the norm of its minimal
discriminant ideal, since on the reduced minimal model `c₄` and `Δ` are coprime. -/
lemma IsSemistable.den_j_eq_absNorm_minimalDiscriminantIdeal (h : IsSemistable ℤ E) :
    E.j.den = Ideal.absNorm (minimalDiscriminantIdeal ℤ E) := by
  rcases exists_smul_eq_reducedMinimalModel E with ⟨D, hD⟩
  have hmin : IsGlobalMinimal ℤ (reducedMinimalModel E) :=
    (isReducedMinimal_reducedMinimalModel E).isGlobalMinimal
  have : IsIntegral ℤ (reducedMinimalModel E) := hmin.isIntegral
  have hW₀ : (integralModel ℤ (reducedMinimalModel E))⁄ℚ = reducedMinimalModel E :=
    baseChange_integralModel_eq ℤ _
  have hΔ₀ : (integralModel ℤ (reducedMinimalModel E)).Δ ≠ 0 := by
    intro h0
    apply (reducedMinimalModel E).isUnit_Δ.ne_zero
    rw [← algebraMap_Δ_of_baseChange_eq hW₀, h0, map_zero]
  have hR : IsSemistable ℤ (reducedMinimalModel E) := by
    simpa only [← hD, isSemistable_smul] using h
  -- At every prime the minimal model has no additive reduction, so `c₄` and `Δ` are coprime.
  have hcop : IsCoprime (integralModel ℤ (reducedMinimalModel E)).c₄
      (integralModel ℤ (reducedMinimalModel E)).Δ := by
    refine isCoprime_of_prime_dvd (fun h0 ↦ hΔ₀ h0.2) fun z hz hc hΔ ↦ ?_
    refine hR (.ofPrime (Ideal.prime_span_singleton_iff.mpr hz)) ?_
    rw [hmin.hasAdditiveReduction_minimal_iff hW₀]
    exact ⟨Ideal.mem_span_singleton.mpr hΔ, Ideal.mem_span_singleton.mpr hc⟩
  have hj : E.j = (((integralModel ℤ (reducedMinimalModel E)).c₄ ^ 3 : ℤ) : ℚ) /
      ((integralModel ℤ (reducedMinimalModel E)).Δ : ℚ) := by
    rw [← j_reducedMinimalModel, j_eq, ← algebraMap_Δ_of_baseChange_eq hW₀,
      ← algebraMap_c₄_of_baseChange_eq hW₀, algebraMap_int_eq, eq_intCast, eq_intCast, Int.cast_pow]
    ring1
  have hnorm : (Ideal.absNorm (minimalDiscriminantIdeal ℤ E) : ℚ) =
      ((integralModel ℤ (reducedMinimalModel E)).Δ.natAbs : ℚ) := by
    rw [E.absNorm_minimalDiscriminantIdeal, ← algebraMap_Δ_of_baseChange_eq hW₀, Nat.cast_natAbs,
      Int.cast_abs, algebraMap_int_eq, eq_intCast]
  rw [hj, ← Rat.divInt_eq_div, Rat.den_divInt, ite_eq_right hΔ₀,
    Int.isCoprime_iff_gcd_eq_one.mp hcop.pow_left.symm, Nat.div_one]
  exact_mod_cast hnorm.symm

variable {E} in
/-- **`denom(j) = |Δ|` on a global minimal model of a semistable curve**
(LMFDB `ec.q.faltings_height`, as corrected): if `E` is a global minimal model of a semistable
elliptic curve over `ℚ`, the denominator of its `j`-invariant is the absolute value of its
discriminant. -/
lemma IsSemistable.den_j_eq_abs_Δ (h : IsSemistable ℤ E) (hE : IsGlobalMinimal ℤ E) :
    (E.j.den : ℚ) = |E.Δ| := by
  have : IsIntegral ℤ E := hE.isIntegral
  rw [h.den_j_eq_absNorm_minimalDiscriminantIdeal, E.absNorm_minimalDiscriminantIdeal,
    (abs_Δ_reducedMinimalModel_eq_iff E).mpr hE]

/-- **The stable and unstable Faltings heights agree on a semistable curve**
(LMFDB `ec.q.faltings_height`), for which `denom(j) = |Δ_min|`. -/
lemma IsSemistable.latticeStableFaltingsHeight_eq (h : IsSemistable ℤ E) :
    E.latticeStableFaltingsHeight = E.latticeFaltingsHeight := by
  rw [latticeStableFaltingsHeight_eq_latticeFaltingsHeight_add,
    h.den_j_eq_absNorm_minimalDiscriminantIdeal, sub_self, zero_div, add_zero]

end WeierstrassCurve
