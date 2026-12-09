import TauCeti.Analysis.Complex.RiemannSurface.Differential.RealForm
import TauCeti.Analysis.SpecialFunctions.Elliptic.Exponential
import TauCeti.Analysis.SpecialFunctions.Elliptic.Period.Integral
import TauCeti.Geometry.Manifold.DeRham.HomologyPeriod

/-!
# The periods of the invariant differential of a complex elliptic curve

Let `E` be an elliptic curve over `ℂ`, given by a Weierstrass equation with coefficients
`a₁, a₂, a₃, a₄, a₆`, and let `ω` be its invariant differential
(`WeierstrassCurve.Projective.invariantDifferential`), the holomorphic `1`-form on `E(ℂ)` which is
`dx / (2y + a₁x + a₃)` wherever the denominator does not vanish
(`WeierstrassCurve.Projective.invariantDifferential_eq_inv_smul_mvfderiv`). The periods of `ω` are
its integrals over the loops of `E(ℂ)`, or over the classes of the first homology group
`H₁(E(ℂ); ℤ)`. This file proves that they form Tau Ceti's period lattice
`WeierstrassCurve.periodLattice` (LMFDB `ec.q.period_lattice`), which is defined instead as the
lattice `Λ` whose Weierstrass curve `y² = x³ - (g₂ / 4) x - g₃ / 4` is carried to `E` by a change
of variables with `u = 1`. The lattice is discrete and has rank `2`.

The proof lifts loops along the exponential map `exp : ℂ → E(ℂ)`, a covering map whose kernel is
the period lattice (`WeierstrassCurve.Projective.isCoveringMap_exp`,
`WeierstrassCurve.Projective.ker_exp`). Since `exp^* ω = dz`, the identity of `ℂ` is a primitive of
the pullback of `ω`, so the integral of `ω` along a path is the difference of the ends of any lift
of the path to `ℂ`. The lift of a loop at `exp z` ends at a point `w` with `exp w = exp z`, so the
integral `w - z` is a period; conversely, a period `λ` is the integral along the image of the
segment from `z` to `z + λ`. The integrals are Tau Ceti's `TauCeti.monodromyIntegral` along
continuous paths, which are the line integrals along `C¹` curves
(`TauCeti.monodromyIntegral_eq_pathIntegral`), and its period homomorphisms on the fundamental
group (`TauCeti.periodHom`) and on `H₁(E(ℂ); ℤ)` (`TauCeti.homologyPeriodHom`).

The exponential map induces Tau Ceti's isomorphism of complex Lie groups `ℂ / Λ ≃ E(ℂ)`
(`WeierstrassCurve.Projective.expQuotientKerDiffeomorph`), which sends the class of `z ∉ Λ` to the
affine point `(x, y)` with `x = ℘(z) - b₂ / 12` and `y = (℘'(z) - a₁ x - a₃) / 2`, for the
Weierstrass function `℘` of `Λ`, as proved below. A change of variables with scaling factor `u`
multiplies the period lattice by `u` (`WeierstrassCurve.variableChange_periodLattice`), so the
lattice depends on the Weierstrass equation: it changes whenever `|u| ≠ 1`.

For an elliptic curve over `ℝ`, the period lattice has a `ℤ`-basis `⟨x, y i⟩` when `Δ > 0`, and a
`ℤ`-basis `⟨2x, x + y i⟩` when `Δ < 0`, with `x` and `y` positive. For every such basis, `2x` is the
real period `Ω` of the curve (`WeierstrassCurve.realPeriod`), defined as an integral that computes
`∫ |ω|` over its real points.

## Main results

* `WeierstrassCurve.Projective.isPrimitiveOn_mpullback_exp_invariantDifferential`: `exp^* ω = dz`,
  read as real forms.
* `WeierstrassCurve.Projective.monodromyIntegral_invariantDifferential_eq_sub`: the integral of `ω`
  along a path is the difference of the ends of a lift of the path to `ℂ`.
* `WeierstrassCurve.Projective.range_monodromyIntegral_invariantDifferential`: the integrals of `ω`
  along the loops at any point form the period lattice.
* `WeierstrassCurve.Projective.range_periodHom_invariantDifferential`: the periods of `ω` on the
  fundamental group at any point form the period lattice.
* `WeierstrassCurve.Projective.range_homologyPeriodHom_invariantDifferential`: the periods of `ω` on
  `H₁(E(ℂ); ℤ)` form the period lattice.
* `WeierstrassCurve.Projective.exists_exp_eq_some_weierstrassP`: the exponential map in terms of the
  Weierstrass `℘`-function.
* `WeierstrassCurve.Projective.exists_expQuotientKerDiffeomorph_mk_eq_some_weierstrassP`: the
  isomorphism of complex Lie groups `ℂ / Λ ≃ E(ℂ)` in terms of the Weierstrass `℘`-function.
* `WeierstrassCurve.finrank_periodLattice`: the period lattice has rank `2`.
* `WeierstrassCurve.variableChange_periodLattice_ne`: the period lattice depends on the equation.
* `WeierstrassCurve.exists_basis_periodLattice_of_pos`,
  `WeierstrassCurve.exists_basis_periodLattice_of_neg`: for an elliptic curve over `ℝ`, the period
  lattice has a `ℤ`-basis `⟨x, y i⟩` when `Δ > 0`, and `⟨2x, x + y i⟩` when `Δ < 0`, with `x` and
  `y` positive.
* `WeierstrassCurve.realPeriod_eq_of_basis_of_pos`,
  `WeierstrassCurve.realPeriod_eq_of_basis_of_neg`: for every such basis, `2x` is the real period.

## References

* J. H. Silverman, *The Arithmetic of Elliptic Curves*, 2nd ed., Graduate Texts in Mathematics
  106, Springer, 2009, §VI.1, §VI.3 and §VI.5.
* J. E. Cremona, *Algorithms for Modular Elliptic Curves*, 2nd ed., Cambridge University Press,
  1997, §3.7.
-/

open Complex Group Module Set Submodule TauCeti RiemannSurface
open scoped ContDiff Manifold ComplexManifold PeriodPair

namespace WeierstrassCurve

variable (W : Projective ℂ) [W.IsElliptic] (E : WeierstrassCurve ℝ) [E.IsElliptic]

namespace Projective

/-- The exponential map `exp : ℂ → E(ℂ)` is differentiable over `ℝ`. -/
lemma mdifferentiable_exp_real : MDifferentiable 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) W.exp := by
  simpa only [modelWithCornersSelf_restrictScalars] using W.mdifferentiable_exp.restrictScalars ℝ

/-- The invariant differential, read as a complex-valued real `1`-form, is smooth. -/
lemma isSmoothForm_toRoughForm_invariantDifferential :
    IsSmoothForm 𝓘(ℝ, ℂ) 1 W.invariantDifferential.toRoughForm :=
  OneForm.isSmoothForm_toRoughForm W.holomorphicAt_invariantDifferential

/-- The invariant differential, read as a complex-valued real `1`-form, is closed. -/
lemma mextDeriv_toRoughForm_invariantDifferential :
    mextDeriv W.invariantDifferential.toRoughForm = 0 :=
  OneForm.mextDeriv_toRoughForm W.holomorphicAt_invariantDifferential

/-- **`exp^* ω = dz` as real forms**: the identity of `ℂ` is a primitive of the pullback along
`exp : ℂ → E(ℂ)` of the invariant differential `ω`, read as a complex-valued real `1`-form. -/
lemma isPrimitiveOn_mpullback_exp_invariantDifferential : IsPrimitiveOn
    (mpullback 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) W.exp W.invariantDifferential.toRoughForm) id univ := by
  refine isPrimitiveOn_univ_of_mextDeriv_eq mdifferentiable_id (funext fun z ↦ ?_)
  ext v
  rw [mextDeriv_ofFunction, ContinuousAlternatingMap.ofSubsingleton_apply_apply, mpullback_apply,
    OneForm.toRoughForm_apply, mvfderiv_eq_fderiv_apply, fderiv_id]
  -- The real derivative of `exp` is its complex derivative, which `ω` inverts.
  exact ((congrArg (W.invariantDifferential (W.exp z))
    ((W.mdifferentiable_exp z).mfderiv_modelWithCornersSelf_restrictScalars_apply ℝ (v 0))).trans
      (W.invariantDifferential_apply_mfderiv_exp z (v 0))).symm

/-- **Integrals of `ω` through lifts to `ℂ`**: if a path `Γ` from `z` to `w` in `ℂ` lifts a path
`γ` of `E(ℂ)` along `exp`, the integral of the invariant differential `ω` along `γ` is `w - z`. -/
lemma monodromyIntegral_invariantDifferential_eq_sub {P Q : W.Point} (γ : Path P Q) {z w : ℂ}
    (Γ : Path z w) (h : ∀ t, W.exp (Γ t) = γ t) :
    monodromyIntegral W.invariantDifferential.toRoughForm γ = w - z := by
  have hP : W.exp z = P := by simpa using h 0
  have hQ : W.exp w = Q := by simpa using h 1
  subst hP hQ
  have hγ : γ = Γ.map W.continuous_exp := Path.ext (funext fun t ↦ (h t).symm)
  rw [hγ, ← monodromyIntegral_mpullback (forall_exists_isPrimitiveOn le_rfl
    W.isSmoothForm_toRoughForm_invariantDifferential W.mextDeriv_toRoughForm_invariantDifferential)
    W.mdifferentiable_exp_real]
  exact W.isPrimitiveOn_mpullback_exp_invariantDifferential.monodromyIntegral_eq_sub
    (fun x ↦ ⟨id, univ, mem_univ x, W.isPrimitiveOn_mpullback_exp_invariantDifferential⟩)
    fun _ ↦ mem_univ _

/-- **The period lattice is the lattice of periods of `ω`** (LMFDB `ec.q.period_lattice`): for
every point `P` of `E(ℂ)`, the integrals of the invariant differential `ω = dx / (2y + a₁x + a₃)`
along the loops at `P` are the elements of the period lattice of `E`. -/
lemma range_monodromyIntegral_invariantDifferential (P : W.Point) : range
    (monodromyIntegral W.invariantDifferential.toRoughForm : Path P P → ℂ) = W.periodLattice := by
  rcases W.exp_surjective P with ⟨z, rfl⟩
  ext w
  refine ⟨?_, fun hw ↦ ?_⟩
  · -- The lift from `z` of a loop at `exp z` ends at `w` with `exp w = exp z`.
    rintro ⟨γ, rfl⟩
    rcases W.isCoveringMap_exp.exists_path_lifts γ.toContinuousMap z (by simp) with ⟨Γ, hΓ, hΓ0⟩
    rw [SetLike.mem_coe, W.monodromyIntegral_invariantDifferential_eq_sub γ
      (⟨Γ, hΓ0, rfl⟩ : Path z (Γ 1)) (congrFun hΓ), ← W.exp_eq_exp_iff]
    simpa using congrFun hΓ 1
  · -- The image of the segment from `z` to `z + w` is a loop at `exp z`.
    have h : W.exp z = W.exp (z + w) := by rw [map_add, W.exp_eq_zero_iff.mpr hw, add_zero]
    exact ⟨((Path.segment z (z + w)).map W.continuous_exp).cast rfl h,
      (W.monodromyIntegral_invariantDifferential_eq_sub _ (.segment z (z + w)) fun _ ↦ rfl).trans
        (add_sub_cancel_left z w)⟩

/-- **The periods of `ω` on the fundamental group** (LMFDB `ec.q.period_lattice`): for every point
`P` of `E(ℂ)`, the period homomorphism `π₁(E(ℂ), P) → ℂ` of the invariant differential `ω` has the
period lattice of `E` as its image. -/
lemma range_periodHom_invariantDifferential (P : W.Point) :
    range (periodHom W.invariantDifferential.toRoughForm P) = W.periodLattice := by
  have h (γ : Path P P) : monodromyIntegral W.invariantDifferential.toRoughForm γ =
      pathClassIntegral W.invariantDifferential.toRoughForm (.mk γ) :=
    monodromyIntegral_eq_pathClassIntegral W.isSmoothForm_toRoughForm_invariantDifferential
      W.mextDeriv_toRoughForm_invariantDifferential γ
  rw [← W.range_monodromyIntegral_invariantDifferential P]
  ext w
  refine ⟨?_, ?_⟩
  · rintro ⟨g, rfl⟩
    induction g using Additive.rec with | ofMul g => ?_
    rcases g with ⟨⟨γ⟩⟩
    exact ⟨γ, h γ⟩
  · rintro ⟨γ, rfl⟩
    exact ⟨.ofMul (.fromPath (.mk γ)), (h γ).symm⟩

/-- **The periods of `ω` on `H₁(E(ℂ); ℤ)`** (LMFDB `ec.q.period_lattice`, `ec.q.faltings_height`):
the integrals of the invariant differential `ω = dx / (2y + a₁x + a₃)` over the classes of the
first singular homology group `H₁(E(ℂ); ℤ)` are the elements of the period lattice of `E`. -/
lemma range_homologyPeriodHom_invariantDifferential :
    range (homologyPeriodHom W.invariantDifferential.toRoughForm) = W.periodLattice := by
  -- `E(ℂ)` is a connected manifold, so it is path connected and the Hurewicz map from the
  -- fundamental group at `0` is onto `H₁(E(ℂ); ℤ)`.
  have : LocallyPathConnectedSpace W.Point := ChartedSpace.locallyPathConnectedSpace ℂ W.Point
  have : PathConnectedSpace W.Point := .of_locallyPathConnectedSpace
  rw [← W.range_periodHom_invariantDifferential 0]
  ext w
  refine ⟨?_, ?_⟩
  · rintro ⟨h, rfl⟩
    rcases (HurewiczOne.hurewiczHomologyAddEquiv (0 : W.Point) (.refl ℤ)).surjective h with
      ⟨a, rfl⟩
    rcases Abelianization.exists_eq_ofMul_of a with ⟨g, rfl⟩
    exact ⟨_, (homologyPeriodHom_hurewiczHomologyAddEquiv g).symm⟩
  · rintro ⟨g, rfl⟩
    induction g using Additive.rec with | ofMul g => ?_
    exact ⟨_, homologyPeriodHom_hurewiczHomologyAddEquiv g⟩

/-- **The exponential map in terms of the Weierstrass `℘`-function**
(LMFDB `ec.q.period_lattice`): if a period pair `L` spans the period lattice `Λ` of `E`, the
exponential map, which induces the isomorphism of complex Lie groups `ℂ / Λ ≃ E(ℂ)`, sends `z ∉ Λ`
to the affine point `(x, y)` with `x = ℘(z) - b₂ / 12` and `y = (℘'(z) - a₁ x - a₃) / 2`, where
`℘` is the Weierstrass function of `Λ`; it sends the periods to the point at infinity
(`WeierstrassCurve.Projective.exp_eq_zero_iff`). -/
lemma exists_exp_eq_some_weierstrassP {L : PeriodPair} (hL : W.periodLattice = L.lattice) {z : ℂ}
    (hz : z ∉ W.periodLattice) : ∃ h, Point.toAffineAddEquiv W (W.exp z) =
      .some (℘[L] z - W.b₂ / 12) ((℘'[L] z - W.a₁ * (℘[L] z - W.b₂ / 12) - W.a₃) / 2) h := by
  rcases periodLattice_eq_iff.mp hL with ⟨C, hu, rfl⟩
  rcases hP : Point.toAffineAddEquiv _ ((C • L.weierstrassCurve).toProjective.exp z) with
    _ | ⟨x, y, h⟩
  · exact absurd ((exp_eq_zero_iff _).mp ((Point.toAffineAddEquiv _).map_eq_zero_iff.mp hP)) hz
  -- The change of variables `C = (1, r, s, t)` carries `(x, y)` to `(℘(z), ℘'(z) / 2)`.
  have h₁ : Point.toAffineAddEquiv _ (Point.addEquivVariableChange L.weierstrassCurve C
      ((C • L.weierstrassCurve).toProjective.exp z)) = L.weierstrassPoint z := by
    rw [addEquivVariableChange_exp, hu, Units.val_one, inv_one, one_mul,
      PeriodPair.exp_weierstrassCurve, Point.toAffineAddEquiv_toProjective]
  rw [Point.toAffineAddEquiv_addEquivVariableChange, hP, L.weierstrassPoint_of_notMem (hL ▸ hz)]
    at h₁
  injection h₁ with h₂ h₃
  rw [hu, Units.val_one] at h₂ h₃
  have hx : ℘[L] z - (C • L.weierstrassCurve).b₂ / 12 = x := by
    rw [variableChange_b₂, hu, inv_one, Units.val_one, b₂, L.weierstrassCurve_a₁,
      L.weierstrassCurve_a₂]
    linear_combination -h₂
  have hy : (℘'[L] z - (C • L.weierstrassCurve).a₁ * x - (C • L.weierstrassCurve).a₃) / 2 = y := by
    rw [variableChange_a₁, variableChange_a₃, hu, inv_one, Units.val_one, L.weierstrassCurve_a₁,
      L.weierstrassCurve_a₃]
    linear_combination -h₃
  rw [hx, hy]
  exact ⟨h, rfl⟩

/-- **The isomorphism `ℂ / Λ ≃ E(ℂ)` in terms of the Weierstrass `℘`-function**
(LMFDB `ec.q.period_lattice`): if a period pair `L` spans the period lattice `Λ` of `E`, the
isomorphism of complex Lie groups `ℂ / Λ ≃ E(ℂ)` induced by `exp`, whose kernel is `Λ`
(`WeierstrassCurve.Projective.ker_exp`), sends the class of `z ∉ Λ` to the affine point `(x, y)`
with `x = ℘(z) - b₂ / 12` and `y = (℘'(z) - a₁ x - a₃) / 2`, where `℘` is the Weierstrass function
of `Λ`. -/
lemma exists_expQuotientKerDiffeomorph_mk_eq_some_weierstrassP (n : ℕ∞ω) {L : PeriodPair}
    (hL : W.periodLattice = L.lattice) {z : ℂ} (hz : z ∉ W.periodLattice) : ∃ h,
    Point.toAffineAddEquiv W (W.expQuotientKerDiffeomorph n z) = .some (℘[L] z - W.b₂ / 12)
      ((℘'[L] z - W.a₁ * (℘[L] z - W.b₂ / 12) - W.a₃) / 2) h := by
  rw [coe_expQuotientKerDiffeomorph, expQuotientKerContinuousAddEquiv_mk]
  exact W.exists_exp_eq_some_weierstrassP hL hz

end Projective

/-- **The period lattice has rank `2`** (LMFDB `ec.q.period_lattice`): it is a discrete subgroup of
`ℂ` spanning `ℂ` over `ℝ`, so it is free of rank `2` over `ℤ`. -/
lemma finrank_periodLattice : finrank ℤ W.periodLattice = 2 :=
  (ZLattice.rank ℝ W.periodLattice).trans finrank_real_complex

/-- **The period lattice depends on the Weierstrass equation** (LMFDB `ec.q.period_lattice`): a
change of variables multiplies the period lattice by its scaling factor `u`
(`WeierstrassCurve.variableChange_periodLattice`), so it changes the lattice when `|u| ≠ 1`, as the
covolume is multiplied by `|u|²`. -/
lemma variableChange_periodLattice_ne (C : VariableChange ℂ) (hC : ‖(C.u : ℂ)‖ ≠ 1) :
    (C • W).periodLattice ≠ W.periodLattice := by
  intro h
  have hA : ZLattice.covolume (C • W).periodLattice = ZLattice.covolume W.periodLattice := by
    congr 1
  rw [covolume_variableChange_periodLattice] at hA
  exact hC ((pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp
    ((mul_eq_right₀ (ZLattice.covolume_pos W.periodLattice).ne').mp hA))

private lemma linearIndependent_ofReal_of_im_ne_zero {x : ℝ} {z : ℂ} (hx : x ≠ 0) (hz : z.im ≠ 0) :
    LinearIndependent ℤ ![(x : ℂ), z] := by
  refine LinearIndependent.pair_iff.mpr fun s t h ↦ ?_
  have ht : t = 0 := by simpa [hz] using congrArg im h
  subst ht
  exact ⟨by simpa [hx] using congrArg re h, rfl⟩

private lemma exists_basis_of_eq_span {Λ : Submodule ℤ ℂ} {a b : ℂ}
    (hab : LinearIndependent ℤ ![a, b]) (hΛ : Λ = span ℤ {a, b}) :
    ∃ B : Basis (Fin 2) ℤ Λ, (B 0 : ℂ) = a ∧ (B 1 : ℂ) = b := by
  subst hΛ
  rw [← Matrix.range_cons_cons_empty a b ![]]
  exact ⟨.span hab, Basis.coe_span_apply hab 0, Basis.coe_span_apply hab 1⟩

/-- **The period lattice is rectangular when `Δ > 0`** (LMFDB `ec.q.period_lattice`): if the
discriminant of an elliptic curve `E` over `ℝ` is positive, its period lattice has a `ℤ`-basis
`⟨x, y i⟩` where `x` and `y` are positive. -/
lemma exists_basis_periodLattice_of_pos (h : 0 < E.Δ) : ∃ x y : ℝ, 0 < x ∧ 0 < y ∧
    ∃ b : Basis (Fin 2) ℤ (E.map (algebraMap ℝ ℂ)).periodLattice, (b 0 : ℂ) = x ∧
      (b 1 : ℂ) = y * I := by
  rcases periodLattice_rectangular_of_pos E h with ⟨y, hy, hΛ⟩
  exact ⟨_, y, E.leastPositiveRealPeriod_pos, hy, exists_basis_of_eq_span
    (linearIndependent_ofReal_of_im_ne_zero E.leastPositiveRealPeriod_pos.ne'
      (by simpa using hy.ne')) hΛ⟩

/-- **The period lattice is rhombic when `Δ < 0`** (LMFDB `ec.q.period_lattice`): if the
discriminant of an elliptic curve `E` over `ℝ` is negative, its period lattice has a `ℤ`-basis
`⟨2x, x + y i⟩` where `x` and `y` are positive. -/
lemma exists_basis_periodLattice_of_neg (h : E.Δ < 0) : ∃ x y : ℝ, 0 < x ∧ 0 < y ∧
    ∃ b : Basis (Fin 2) ℤ (E.map (algebraMap ℝ ℂ)).periodLattice, (b 0 : ℂ) = 2 * x ∧
      (b 1 : ℂ) = x + y * I := by
  rcases periodLattice_rhombic_of_neg E h with ⟨y, hy, hΛ⟩
  rcases exists_basis_of_eq_span (linearIndependent_ofReal_of_im_ne_zero
    E.leastPositiveRealPeriod_pos.ne' (by simpa using hy.ne')) hΛ with ⟨b, hb₀, hb₁⟩
  refine ⟨_, y, half_pos E.leastPositiveRealPeriod_pos, hy, b, ?_, hb₁⟩
  rw [hb₀, ofReal_div, ofReal_ofNat, mul_div_cancel₀ _ two_ne_zero]

private lemma leastPositiveRealPeriod_eq_of_basis {Λ : Submodule ℤ ℂ} (b : Basis (Fin 2) ℤ Λ)
    {x : ℝ} {z : ℂ} (hx : 0 < x) (hz : z.im ≠ 0) (hb₀ : (b 0 : ℂ) = x) (hb₁ : (b 1 : ℂ) = z) :
    Λ.leastPositiveRealPeriod = x := by
  have hxΛ : (x : ℂ) ∈ Λ := hb₀ ▸ (b 0).2
  refine (leastPositiveRealPeriod_le hx hxΛ).antisymm <|
    le_leastPositiveRealPeriod ⟨x, hx, hxΛ⟩ fun r hr hrΛ ↦ ?_
  -- Write `r = m x + n z`: the imaginary parts give `n = 0`, so `r = m x` with `m ≥ 1`.
  have h : (b.repr ⟨r, hrΛ⟩ 0 : ℂ) * x + (b.repr ⟨r, hrΛ⟩ 1 : ℂ) * z = r := by
    simpa only [Fin.sum_univ_two, Submodule.coe_add, Submodule.coe_smul, zsmul_eq_mul, hb₀, hb₁]
      using congrArg Subtype.val (b.sum_repr ⟨r, hrΛ⟩)
  have hn : b.repr ⟨r, hrΛ⟩ 1 = 0 := by simpa [hz] using congrArg im h
  have hm : (b.repr ⟨r, hrΛ⟩ 0 : ℝ) * x = r := by simpa [hn] using congrArg re h
  have hm₀ : (0 : ℝ) < b.repr ⟨r, hrΛ⟩ 0 := by nlinarith
  exact (le_mul_of_one_le_left hx.le (Int.cast_one_le_of_pos (Int.cast_pos.mp hm₀))).trans hm.le

/-- **The real period is `2x` when `Δ > 0`** (LMFDB `ec.q.period_lattice`): if the discriminant of
an elliptic curve `E` over `ℝ` is positive, then for every `ℤ`-basis `⟨x, y i⟩` of its period
lattice with `x` and `y` positive, `2x` is the real period `Ω` of `E`. -/
lemma realPeriod_eq_of_basis_of_pos (h : 0 < E.Δ)
    (b : Basis (Fin 2) ℤ (E.map (algebraMap ℝ ℂ)).periodLattice) {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hb₀ : (b 0 : ℂ) = x) (hb₁ : (b 1 : ℂ) = y * I) : E.realPeriod = 2 * x := by
  rw [realPeriod_eq_realComponentCount_mul_leastPositiveRealPeriod, realComponentCount_of_pos h,
    leastPositiveRealPeriod_eq_of_basis b hx (by simpa using hy.ne') hb₀ hb₁, Nat.cast_ofNat]

/-- **The real period is `2x` when `Δ < 0`** (LMFDB `ec.q.period_lattice`): if the discriminant of
an elliptic curve `E` over `ℝ` is negative, then for every `ℤ`-basis `⟨2x, x + y i⟩` of its period
lattice with `x` and `y` positive, `2x` is the real period `Ω` of `E`. -/
lemma realPeriod_eq_of_basis_of_neg (h : E.Δ < 0)
    (b : Basis (Fin 2) ℤ (E.map (algebraMap ℝ ℂ)).periodLattice) {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hb₀ : (b 0 : ℂ) = 2 * x) (hb₁ : (b 1 : ℂ) = x + y * I) : E.realPeriod = 2 * x := by
  rw [realPeriod_eq_realComponentCount_mul_leastPositiveRealPeriod,
    realComponentCount_of_nonpos h.le, leastPositiveRealPeriod_eq_of_basis b (mul_pos two_pos hx)
      (by simpa using hy.ne') (by rw [hb₀, ofReal_mul, ofReal_ofNat]) hb₁, Nat.cast_one, one_mul]

end WeierstrassCurve
