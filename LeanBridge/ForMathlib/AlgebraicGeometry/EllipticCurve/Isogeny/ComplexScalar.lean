import LeanBridge.ForMathlib.AlgebraicGeometry.EllipticCurve.Isogeny.Basic
import LeanBridge.ForMathlib.AlgebraicGeometry.EllipticCurve.Isogeny.InvariantDifferentialScalar
import LeanBridge.ForMathlib.AlgebraicGeometry.EllipticCurve.Isogeny.YCoordinate
import Mathlib.Analysis.Polynomial.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Velu.Isogeny
import TauCeti.Analysis.SpecialFunctions.Elliptic.Exponential
import TauCeti.Analysis.SpecialFunctions.Elliptic.Period.Lattice
import TauCeti.Analysis.SpecialFunctions.Elliptic.ScalarMap

/-!
# Isogenies of complex elliptic curves and scalars of lattices

A lattice `Λ` in `ℂ` has the elliptic curve `E_Λ : y² = x³ - (g₂ / 4) x - g₃ / 4`, and `z ∈ ℂ` has
the point `P_Λ(z)` on it, which is `(℘(z),℘'(z) / 2)` for `z ∉ Λ` and the point at infinity `O` for
`z ∈ Λ`. A morphism `f : E_Λ → E_Λ'` of elliptic curves (Tau Ceti's `TauCeti.Isogeny.Hom`, an
algebraic notion) scales the invariant differential by a constant `c(f)`
(`WeierstrassCurve.Affine.invariantDifferentialScalar`). This file proves that `f` is multiplication
by `c(f)`, that is, `f(P_Λ(z)) = P_Λ'(c(f) z)`, and that the numbers `c(f)` are exactly the `α ∈ ℂ`
with `α Λ ⊆ Λ'` (Silverman VI.4.1). For arbitrary elliptic curves over `ℂ` the second statement
holds with their period lattices (Tau Ceti's `WeierstrassCurve.periodLattice`). So two complex
elliptic curves are isogenous if and only if a nonzero multiple of one period lattice lies in the
other, and the endomorphism ring of a complex elliptic curve is the ring of multipliers of its
period lattice.

*From morphisms to scalars.* The local parameter `-x / y` at `O` of the point `f(P_Λ(z))` has the
derivative `c(f)` at `z = 0`. Indeed the `x`-coordinate of `f` is a rational function of `x`, the
`y`-coordinate is given by `WeierstrassCurve.Affine.eval_wronskian_xRatFunc_mul`, and `℘(z)` tends
to infinity as `z` tends to `0`, so that only the leading coefficients of these polynomials matter.
And a homomorphism `ℂ → E(ℂ)` is determined by the derivative of its local parameter at `0`: if that
is `1`, the homomorphism is the exponential map (Tau Ceti's
`WeierstrassCurve.Projective.eq_exp_of_hasDerivAt`).

*From scalars to morphisms.* Let `α ≠ 0` satisfy `α Λ ⊆ Λ'`. The quotient of `E_Λ` by the finite
group of the points `P_Λ(z)` with `α z ∈ Λ'`, given by Vélu's formulas, is the elliptic curve of a
lattice `Λ''` up to a change of variables. By the first part the quotient map is multiplication by
some `c ≠ 0`, and `c z ∈ Λ''` if and only if `α z ∈ Λ'`. So `Λ' = (α / c) Λ''`, and the scaling by
`α / c` takes the quotient map to an isogeny `E_Λ → E_Λ'` with the constant `α`.

## Main definitions

* `WeierstrassCurve.endEquivLeftOrderPeriodLattice`: the ring isomorphism `f ↦ c(f)` from the
  endomorphism ring of a complex elliptic curve to the ring of multipliers of its period lattice.

## Main results

* `WeierstrassCurve.Affine.invariantDifferentialScalar_comp` and
  `WeierstrassCurve.Affine.invariantDifferentialScalar_variableChangeIsogeny`: the constants of a
  composition and of a change of variables.
* `PeriodPair.hasDerivAt_localParameter_pointMap`: the derivative of the local parameter along a
  morphism.
* `PeriodPair.pointMap_weierstrassPoint`: a morphism `f` is multiplication by `c(f)`.
* `PeriodPair.exists_invariantDifferentialScalar_ofIsogeny_eq`: every `α ≠ 0` with `α Λ ⊆ Λ'` is the
  constant of an isogeny.
* `PeriodPair.exists_ne_zero_forall_mul_mem_lattice`: two lattices with a common multiplier outside
  `ℤ` map into each other by a nonzero scalar.
* `WeierstrassCurve.exists_invariantDifferentialScalar_eq_iff`: the constants of the morphisms
  between two complex elliptic curves are the scalars between their period lattices.
* `WeierstrassCurve.isIsogenous_iff_exists_mul_mem_periodLattice`: the criterion for two complex
  elliptic curves to be isogenous.
* `WeierstrassCurve.isIsogenous_of_invariantDifferentialScalar_eq`: complex elliptic curves with
  complex multiplication by the same number are isogenous.

## References

* [J. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], VI.4 and VI.5.
-/

open Asymptotics Bornology Filter Function Polynomial TauCeti Isogeny Topology WeierstrassCurve
  Affine Projective

open scoped PeriodPair

namespace WeierstrassCurve.Affine

variable {F : Type*} [Field F] {W W₁ W₂ W₃ : Affine F} [W₁.IsElliptic] [W₂.IsElliptic]
  [W₃.IsElliptic] {C : VariableChange F}

lemma Point.localParameter_toProjective_zero : (0 : W.Point).toProjective.localParameter = 0 :=
  Point.localParameter_zero

lemma Point.localParameter_toProjective_some {x y : F} (h : W.Nonsingular x y) :
    (some x y h).toProjective.localParameter = -(x / y) := by
  simp [Point.fromAffine_some]

/-- **The constant of a composition is the product of the constants**: if `f^*ω₂ = c(f) ω₁` and
`g^*ω₃ = c(g) ω₂`, then `(g ∘ f)^*ω₃ = c(g) c(f) ω₁`. -/
lemma invariantDifferentialScalar_comp (g : Hom W₂ W₃) (f : Hom W₁ W₂) :
    invariantDifferentialScalar (g.comp f) =
      invariantDifferentialScalar g * invariantDifferentialScalar f :=
  invariantDifferentialScalar_eq_iff.mpr <| by
    rw [Hom.pullbackDifferential_comp, LinearMap.comp_apply,
      pullbackDifferential_eq_invariantDifferentialScalar_smul, map_smul,
      pullbackDifferential_eq_invariantDifferentialScalar_smul, smul_smul]

/-- **The constant of a change of variables `(u,r,s,t)` is `u`.** -/
lemma invariantDifferentialScalar_variableChangeIsogeny (h : C • W₁ = W₂) :
    invariantDifferentialScalar (Hom.ofIsogeny (variableChangeIsogeny C h)) = C.u :=
  invariantDifferentialScalar_eq_iff.mpr <| by
    rw [Hom.pullbackDifferential_ofIsogeny,
      pullbackDifferential_variableChangeIsogeny_invariantDifferential]

lemma pointMap_variableChangeIsogeny_eq_zero_iff [DecidableEq F] (h : C • W₁ = W₂) {P : W₁.Point} :
    (Hom.ofIsogeny (variableChangeIsogeny C h)).pointMap P = 0 ↔ P = 0 := by
  refine ⟨fun hP ↦ ?_, fun hP ↦ hP ▸ Hom.pointMap_zero _⟩
  rw [← Hom.id_pointMap P, Hom.id_def, ← variableChangeIsogeny_inv_comp C h <|
    inv_smul_eq_iff.mpr h.symm, ← Hom.ofIsogeny_comp_ofIsogeny, Hom.comp_pointMap, hP,
    Hom.pointMap_zero]

end WeierstrassCurve.Affine

namespace PeriodPair

variable {L L' : PeriodPair} {α : ℂ}

variable (L) in
lemma tendsto_weierstrassP_cobounded : Tendsto ℘[L] (𝓝[≠] 0) (cobounded ℂ) :=
  tendsto_cobounded_of_meromorphicOrderAt_neg <|
    (L.order_weierstrassP 0 <| zero_mem _).trans_lt <| by decide

variable (L) in
lemma eventually_eval_weierstrassP_ne_zero {p : ℂ[X]} (hp : p ≠ 0) :
    ∀ᶠ z in 𝓝[≠] 0, p.eval (℘[L] z) ≠ 0 :=
  L.tendsto_weierstrassP_cobounded <| isBounded_def.mp (finite_setOfPred_isRoot hp).isBounded

lemma tendsto_eval_num_mul_denom_div
    {φ : Isogeny L.weierstrassCurve.toAffine L'.weierstrassCurve.toAffine} {c : ℂ} (hc0 : c ≠ 0)
    (hc : φ.pullbackDifferential L'.weierstrassCurve.toAffine.invariantDifferential =
      c • L.weierstrassCurve.toAffine.invariantDifferential) : Tendsto (fun z ↦
        (φ.xRatFunc.num * φ.xRatFunc.denom).eval (℘[L] z) /
          (X * wronskian φ.xRatFunc.denom φ.xRatFunc.num).eval (℘[L] z)) (𝓝[≠] 0) (𝓝 1) := by
  have hw : wronskian φ.xRatFunc.denom φ.xRatFunc.num ≠ 0 := wronskian_xRatFunc_ne_zero hc hc0
  have hlc : (X * wronskian φ.xRatFunc.denom φ.xRatFunc.num).leadingCoeff =
      (φ.xRatFunc.num * φ.xRatFunc.denom).leadingCoeff := by
    rw [leadingCoeff_mul, leadingCoeff_mul, φ.xRatFunc.monic_denom, leadingCoeff_X,
      leadingCoeff_wronskian_xRatFunc hc hc0 two_ne_zero, mul_one, one_mul]
  have hdeg : (X * wronskian φ.xRatFunc.denom φ.xRatFunc.num).natDegree =
      (φ.xRatFunc.num * φ.xRatFunc.denom).natDegree := by
    rw [natDegree_X_mul hw, natDegree_wronskian_xRatFunc hc hc0 two_ne_zero,
      natDegree_mul (ne_zero_of_natDegree_gt φ.natDegree_denom_lt_natDegree_num_xRatFunc)
        φ.xRatFunc.denom_ne_zero, natDegree_num_xRatFunc_eq_succ_of_eq_smul hc hc0 two_ne_zero]
    ring1
  have h : (φ.xRatFunc.num * φ.xRatFunc.denom).eval ~[cobounded ℂ]
      (X * wronskian φ.xRatFunc.denom φ.xRatFunc.num).eval := by
    refine isEquivalent_cobounded_leading_monomial.trans ?_
    rw [← hlc, ← hdeg]
    exact isEquivalent_cobounded_leading_monomial.symm
  exact (isEquivalent_iff_tendsto_one <| L.eventually_eval_weierstrassP_ne_zero <|
    mul_ne_zero X_ne_zero hw).mp <| h.comp_tendsto L.tendsto_weierstrassP_cobounded

/-- **The local parameter along a morphism**: the local parameter `-x / y` of the image of the point
`(℘(z),℘'(z) / 2)` under a morphism `f : E_Λ → E_Λ'` has the derivative `c(f)` at `z = 0`, where
`c(f)` is the constant by which `f` scales the invariant differential. -/
lemma hasDerivAt_localParameter_pointMap
    (f : Hom L.weierstrassCurve.toAffine L'.weierstrassCurve.toAffine) : HasDerivAt
      (fun z ↦ (f.pointMap (L.weierstrassPoint z)).toProjective.localParameter)
        (invariantDifferentialScalar f) 0 := by
  rcases Hom.eq_zero_or_exists_ofIsogeny f with rfl | ⟨φ, rfl⟩
  · simpa [Point.localParameter_toProjective_zero] using hasDerivAt_const (0 : ℂ) (0 : ℂ)
  have hc : φ.pullbackDifferential L'.weierstrassCurve.toAffine.invariantDifferential =
      invariantDifferentialScalar (Hom.ofIsogeny φ) •
        L.weierstrassCurve.toAffine.invariantDifferential := by
    rw [← Hom.pullbackDifferential_ofIsogeny]
    exact pullbackDifferential_eq_invariantDifferentialScalar_smul _
  have hc0 : invariantDifferentialScalar (Hom.ofIsogeny φ) ≠ 0 :=
    invariantDifferentialScalar_ne_zero <| Hom.ofIsogeny_ne_zero φ
  generalize invariantDifferentialScalar (Hom.ofIsogeny φ) = c at hc hc0 ⊢
  have ht : Tendsto (slope (fun z ↦ (L.weierstrassPoint z).toProjective.localParameter) 0) (𝓝[≠] 0)
      (𝓝 1) := by
    simpa [L.exp_weierstrassCurve] using hasDerivAt_iff_tendsto_slope.mp
      L.weierstrassCurve.toProjective.hasDerivAt_localParameter_exp
  refine hasDerivAt_iff_tendsto_slope.mpr <| Tendsto.congr' ?_ <| by
    simpa using (ht.mul <| tendsto_eval_num_mul_denom_div hc0 hc).const_mul c
  filter_upwards [L.eventually_notMem_lattice 0, L.eventually_derivWeierstrassP_ne_zero <|
    zero_mem _, L.eventually_eval_weierstrassP_ne_zero φ.xRatFunc.denom_ne_zero,
    L.eventually_eval_weierstrassP_ne_zero X_ne_zero,
    L.eventually_eval_weierstrassP_ne_zero <| wronskian_xRatFunc_ne_zero hc hc0]
    with z hz h℘' hD h℘ hw
  rw [eval_X] at h℘
  rw [slope_def_field, slope_def_field, L.weierstrassPoint_zero, Hom.pointMap_zero,
    L.weierstrassPoint_of_notMem hz]
  rcases h : (Hom.ofIsogeny φ).pointMap (.some _ _ <| L.nonsingular_weierstrassP hz) with
    _ | ⟨x, y, _⟩
  · exact absurd ((pointMap_ofIsogeny_some_eq_zero_iff _).mp h) hD
  have hx : x = φ.xRatFunc.num.eval (℘[L] z) / φ.xRatFunc.denom.eval (℘[L] z) := by
    rw [← xCoord_pointMap_ofIsogeny_some (L.nonsingular_weierstrassP hz) hD, h, Point.xCoord_some]
  have hy : (wronskian φ.xRatFunc.denom φ.xRatFunc.num).eval (℘[L] z) * ℘'[L] z =
      2 * c * φ.xRatFunc.denom.eval (℘[L] z) ^ 2 * y := by
    linear_combination (norm := (simp; ring1)) eval_wronskian_xRatFunc_mul hc h
  have hy0 : y ≠ 0 := by
    rintro rfl
    exact mul_ne_zero hw h℘' <| by rw [hy, mul_zero]
  rw [Point.localParameter_toProjective_zero, Point.localParameter_toProjective_zero,
    Point.localParameter_toProjective_some, Point.localParameter_toProjective_some, hx]
  rcases eq_or_ne z 0 with rfl | hz0
  · simp
  field_simp
  linear_combination ℘[L] z * φ.xRatFunc.num.eval (℘[L] z) * hy

/-- **A morphism of complex elliptic curves is multiplication by its constant** (Silverman VI.4.1):
a morphism `f : E_Λ → E_Λ'` that scales the invariant differential by `c(f)` sends the point
`(℘(z),℘'(z) / 2)` of `z ∈ ℂ` to the point of `c(f) z`. -/
lemma pointMap_weierstrassPoint (f : Hom L.weierstrassCurve.toAffine L'.weierstrassCurve.toAffine)
    (z : ℂ) : f.pointMap (L.weierstrassPoint z) =
      L'.weierstrassPoint (invariantDifferentialScalar f * z) := by
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  have hc : invariantDifferentialScalar f ≠ 0 := invariantDifferentialScalar_ne_zero hf
  let e : L'.weierstrassCurve.toAffine.Point ≃+ L'.weierstrassCurve.toProjective.Point :=
    (Point.toAffineAddEquiv L'.weierstrassCurve.toProjective).symm
  let g : ℂ →+ L'.weierstrassCurve.toProjective.Point := e.toAddMonoidHom.comp <|
    f.pointMapHom.comp <| L.weierstrassPointHom.comp <| .mulLeft (invariantDifferentialScalar f)⁻¹
  have hg : HasDerivAt (fun w ↦ (g w).localParameter) 1 0 := by
    have h : HasDerivAt (fun w ↦ (f.pointMap (L.weierstrassPoint w)).toProjective.localParameter)
        (invariantDifferentialScalar f) ((invariantDifferentialScalar f)⁻¹ * 0) := by
      simpa using hasDerivAt_localParameter_pointMap f
    simpa [g, e, hc, comp_def] using h.comp 0 <| hasDerivAt_const_mul _
  refine e.injective ?_
  simpa [g, e, hc, L'.exp_weierstrassCurve] using
    DFunLike.congr_fun (eq_exp_of_hasDerivAt _ hg) (invariantDifferentialScalar f * z)

/-- **A scalar that maps one lattice into another comes from an isogeny** (Silverman VI.4.1): if
`α ≠ 0` and `α Λ ⊆ Λ'`, then some isogeny `E_Λ → E_Λ'` scales the invariant differential by `α`, so
it sends the point of `z ∈ ℂ` to the point of `α z` (`PeriodPair.pointMap_weierstrassPoint`). -/
lemma exists_invariantDifferentialScalar_ofIsogeny_eq (hα : α ≠ 0)
    (h : ∀ z ∈ L.lattice, α * z ∈ L'.lattice) :
    ∃ φ : Isogeny L.weierstrassCurve.toAffine L'.weierstrassCurve.toAffine,
      invariantDifferentialScalar (Hom.ofIsogeny φ) = α := by
  let Φ : AddSubgroup (L.weierstrassCurve.baseChange ℂ).toAffine.Point :=
    (scalarPointHom α h).ker.map (Point.equivBaseChangeSelf L.weierstrassCurve.toAffine)
  have hker : Finite (scalarPointHom α h).ker := Nat.finite_of_card_ne_zero <|
    natCard_ker_scalarPointHom (.mk0 α hα) h ▸ relIndex_lattice_smul_ne_zero (.mk0 α hα) h
  have : Finite Φ := (Set.toFinite _).image _
  rcases (veluCurve L.weierstrassCurve.toAffine Φ).exists_periodPair_variableChange_smul_eq with
    ⟨L'', C, -, hC⟩
  let ψ : Isogeny L.weierstrassCurve.toAffine L''.weierstrassCurve.toAffine :=
    (variableChangeIsogeny C⁻¹ <| inv_smul_eq_iff.mpr hC.symm).comp <|
      veluIsogeny L.weierstrassCurve.toAffine Φ
  let c : ℂ := invariantDifferentialScalar (Hom.ofIsogeny ψ)
  have hc : c ≠ 0 := invariantDifferentialScalar_ne_zero <| Hom.ofIsogeny_ne_zero ψ
  have hψ (z : ℂ) : c * z ∈ L''.lattice ↔ α * z ∈ L'.lattice := by
    rw [← L''.weierstrassPoint_eq_zero_iff, ← pointMap_weierstrassPoint,
      ← Hom.ofIsogeny_comp_ofIsogeny, Hom.comp_pointMap,
      pointMap_variableChangeIsogeny_eq_zero_iff, Hom.pointMap_ofIsogeny_eq_toPointHom,
      ← mem_ker_iff_toPointHom_eq_zero, ker_veluIsogeny,
      ← weierstrassPoint_mem_ker_scalarPointHom_iff]
    exact AddSubgroup.mem_map_iff_mem (Point.equivBaseChangeSelf _).injective
  let u : ℂˣ := .mk0 (α / c) <| div_ne_zero hα hc
  have hu : (u : ℂ) * c = α := div_mul_cancel₀ α hc
  have hL : L'.lattice = (u • L'').lattice := Submodule.ext fun w ↦ by
    rcases mul_left_surjective₀ hα w with ⟨z, rfl⟩
    rw [← hψ, ← L''.mul_mem_lattice_smul_iff u, ← mul_assoc, hu]
  refine ⟨(variableChangeIsogeny _ (weierstrassCurve_eq_smul_of_lattice_eq hL).symm).comp ψ, ?_⟩
  rw [← Hom.ofIsogeny_comp_ofIsogeny, invariantDifferentialScalar_comp,
    invariantDifferentialScalar_variableChangeIsogeny]
  exact hu

/-- **Two lattices with a common multiplier outside `ℤ` map into each other by a scalar**: if
`α ∉ ℤ` satisfies `α Λ ⊆ Λ` and `α Λ' ⊆ Λ'`, then `β Λ ⊆ Λ'` for some `β ≠ 0`. If
`α ω₁ = a ω₁ + b ω₂`, then `b ≠ 0`, and `β = b ω₁' / ω₁` has this property. -/
lemma exists_ne_zero_forall_mul_mem_lattice (hα : α ∉ Set.range ((↑) : ℤ → ℂ))
    (h : α ∈ L.lattice.leftOrder) (h' : α ∈ L'.lattice.leftOrder) :
    ∃ β ≠ 0, ∀ z ∈ L.lattice, β * z ∈ L'.lattice := by
  rcases mem_lattice.mp <| h _ L.ω₁_mem_lattice with ⟨a, b, hab⟩
  have hb : (b : ℂ) ≠ 0 := fun hb ↦ hα ⟨a, mul_right_cancel₀ L.ω₁_ne_zero <| by
    rw [← hab, hb, zero_mul, add_zero]⟩
  refine ⟨b * L'.ω₁ / L.ω₁, div_ne_zero (mul_ne_zero hb L'.ω₁_ne_zero) L.ω₁_ne_zero, fun z hz ↦ ?_⟩
  rcases mem_lattice.mp hz with ⟨m, n, rfl⟩
  have hβ :
      b * L'.ω₁ / L.ω₁ * (m * L.ω₁ + n * L.ω₂) = (b * m - a * n : ℤ) * L'.ω₁ + n * (α * L'.ω₁) := by
    field_simp [L.ω₁_ne_zero]
    push_cast
    linear_combination n * L'.ω₁ * hab
  exact hβ ▸ add_mem (L'.intCast_mul_mem_lattice _ L'.ω₁_mem_lattice)
    (L'.intCast_mul_mem_lattice _ <| h' _ L'.ω₁_mem_lattice)

end PeriodPair

namespace WeierstrassCurve

variable {W₁ W₂ : WeierstrassCurve ℂ} [W₁.IsElliptic] [W₂.IsElliptic]

/-- **The morphisms of complex elliptic curves are the scalars between their period lattices**
(Silverman VI.4.1): for elliptic curves `W₁` and `W₂` over `ℂ` with period lattices `Λ₁` and `Λ₂`, a
complex number `α` is the constant `c(f)` by which some morphism `f : W₁ → W₂` scales the invariant
differential if and only if `α Λ₁ ⊆ Λ₂`. -/
lemma exists_invariantDifferentialScalar_eq_iff {α : ℂ} :
    (∃ f : Hom W₁.toAffine W₂.toAffine, invariantDifferentialScalar f = α) ↔
      ∀ ω ∈ W₁.periodLattice, α * ω ∈ W₂.periodLattice := by
  rcases W₁.exists_periodPair_variableChange_smul_eq with ⟨L₁, C₁, hu₁, h₁⟩
  rcases W₂.exists_periodPair_variableChange_smul_eq with ⟨L₂, C₂, hu₂, h₂⟩
  have h₁' : C₁⁻¹ • W₁ = L₁.weierstrassCurve := inv_smul_eq_iff.mpr h₁.symm
  have h₂' : C₂⁻¹ • W₂ = L₂.weierstrassCurve := inv_smul_eq_iff.mpr h₂.symm
  have hu₁' : C₁⁻¹.u = 1 := inv_eq_one.mpr hu₁
  have hu₂' : C₂⁻¹.u = 1 := inv_eq_one.mpr hu₂
  rw [periodLattice_eq_iff.mpr ⟨C₁, hu₁, h₁⟩, periodLattice_eq_iff.mpr ⟨C₂, hu₂, h₂⟩]
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨f, rfl⟩ ω hω
    have hf : invariantDifferentialScalar ((Hom.ofIsogeny <| variableChangeIsogeny _ h₂').comp <|
        f.comp <| Hom.ofIsogeny <| variableChangeIsogeny _ h₁) = invariantDifferentialScalar f := by
      simp [invariantDifferentialScalar_comp, invariantDifferentialScalar_variableChangeIsogeny,
        hu₁, hu₂']
    rw [← hf, ← L₂.weierstrassPoint_eq_zero_iff, ← PeriodPair.pointMap_weierstrassPoint,
      L₁.weierstrassPoint_of_mem hω, Hom.pointMap_zero]
  · rcases eq_or_ne α 0 with rfl | hα
    · exact ⟨0, invariantDifferentialScalar_zero⟩
    rcases PeriodPair.exists_invariantDifferentialScalar_ofIsogeny_eq hα h with ⟨φ, rfl⟩
    refine ⟨(Hom.ofIsogeny <| variableChangeIsogeny _ h₂).comp <| (Hom.ofIsogeny φ).comp <|
      Hom.ofIsogeny <| variableChangeIsogeny _ h₁', ?_⟩
    simp [-Hom.ofIsogeny_comp_ofIsogeny, invariantDifferentialScalar_comp,
      invariantDifferentialScalar_variableChangeIsogeny, hu₁', hu₂]

/-- **Two complex elliptic curves are isogenous if and only if a nonzero scalar maps the period
lattice of the first into that of the second** (Silverman VI.4.1). -/
lemma isIsogenous_iff_exists_mul_mem_periodLattice :
    W₁.IsIsogenous W₂ ↔ ∃ α ≠ 0, ∀ ω ∈ W₁.periodLattice, α * ω ∈ W₂.periodLattice := by
  refine ⟨fun ⟨φ⟩ ↦ ⟨invariantDifferentialScalar (Hom.ofIsogeny φ),
    invariantDifferentialScalar_ne_zero <| Hom.ofIsogeny_ne_zero φ,
    exists_invariantDifferentialScalar_eq_iff.mp ⟨_, rfl⟩⟩, fun ⟨α, hα, h⟩ ↦ ?_⟩
  rcases exists_invariantDifferentialScalar_eq_iff.mpr h with ⟨f, rfl⟩
  rcases Hom.eq_zero_or_exists_ofIsogeny f with rfl | ⟨φ, -⟩
  · exact absurd invariantDifferentialScalar_zero hα
  · exact ⟨φ⟩

/-- **Complex elliptic curves with complex multiplication by the same number are isogenous**: if
some endomorphism of `W₁` and some endomorphism of `W₂` scale the invariant differentials by the
same `α ∉ ℤ`, then `W₁` and `W₂` are isogenous. -/
lemma isIsogenous_of_invariantDifferentialScalar_eq {f : Hom W₁.toAffine W₁.toAffine}
    {g : Hom W₂.toAffine W₂.toAffine} (hf : invariantDifferentialScalar f ∉ Set.range ((↑) : ℤ → ℂ))
    (h : invariantDifferentialScalar f = invariantDifferentialScalar g) : W₁.IsIsogenous W₂ := by
  rcases W₁.exists_periodPair_lattice_eq_periodLattice with ⟨L₁, h₁⟩
  rcases W₂.exists_periodPair_lattice_eq_periodLattice with ⟨L₂, h₂⟩
  rw [isIsogenous_iff_exists_mul_mem_periodLattice, ← h₁, ← h₂]
  refine PeriodPair.exists_ne_zero_forall_mul_mem_lattice hf ?_ ?_
  · rw [h₁]
    exact exists_invariantDifferentialScalar_eq_iff.mp ⟨f, rfl⟩
  · rw [h, h₂]
    exact exists_invariantDifferentialScalar_eq_iff.mp ⟨g, rfl⟩

variable (W₁) in
/-- **The endomorphism ring of a complex elliptic curve is the ring of multipliers of its period
lattice** (Silverman VI.4.1 and VI.5.3): `f ↦ c(f)` is a ring isomorphism from `End(W)` to
`{α ∈ ℂ | α Λ ⊆ Λ}`, where `Λ` is the period lattice of `W`. -/
noncomputable def endEquivLeftOrderPeriodLattice :
    Hom W₁.toAffine W₁.toAffine ≃+* W₁.periodLattice.leftOrder :=
  .ofBijective ((invariantDifferentialScalarHom W₁.toAffine).codRestrict W₁.periodLattice.leftOrder
    fun f ↦ exists_invariantDifferentialScalar_eq_iff.mp ⟨f, rfl⟩)
    ⟨fun _ _ h ↦ invariantDifferentialScalarHom_injective _ <| Subtype.ext_iff.mp h, fun ⟨_, hα⟩ ↦
      (exists_invariantDifferentialScalar_eq_iff.mpr hα).imp fun _ ↦ Subtype.ext⟩

@[simp]
lemma coe_endEquivLeftOrderPeriodLattice (f : Hom W₁.toAffine W₁.toAffine) :
    (W₁.endEquivLeftOrderPeriodLattice f : ℂ) = invariantDifferentialScalar f :=
  rfl

end WeierstrassCurve
