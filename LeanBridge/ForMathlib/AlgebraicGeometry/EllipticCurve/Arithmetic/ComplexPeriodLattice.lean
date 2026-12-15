import LeanBridge.ForMathlib.AlgebraicGeometry.EllipticCurve.Arithmetic.FaltingsHeight
import LeanBridge.ForMathlib.AlgebraicGeometry.EllipticCurve.Arithmetic.NeronLattice
import TauCeti.Analysis.Complex.Conformal.Area
import TauCeti.Analysis.SpecialFunctions.Elliptic.Period.Parallelogram.Basic

/-!
# The complex period is twice the covolume of the period lattice

Let `W` be an elliptic curve over `ℂ` and `Λ` its period lattice, Tau Ceti's
`WeierstrassCurve.periodLattice`, the lattice of periods of the invariant differential `ω`. This
file proves that the integral `WeierstrassCurve.periodCovolume W = 2 ∫_ℂ dA(x) / |Ψ₂Sq(x)|`, where
`Ψ₂Sq(x) = 4x³ + b₂x² + 2b₄x + b₆` and `dA` is the Lebesgue measure on `ℂ`, is the covolume of `Λ`.
Hence the complex period `Ω = |∫_{E(ℂ)} ω ∧ ω̄|` (LMFDB `ec.period`) is twice that covolume, and
`Ω = 2 Im(w̄₁ w₂)` for every basis `[w₁, w₂]` of `Λ` with `Im(w₂ / w₁) > 0`.

A change of variables with scaling factor `u = 1` takes the Weierstrass curve
`y² = x³ - (g₂/4) x - g₃/4` of `Λ` to `W` and changes neither the integral nor the lattice, so it
suffices to treat that curve. There `Ψ₂Sq(x) = 4x³ - g₂x - g₃`, so `Ψ₂Sq(℘(z)) = ℘'(z)²` off `Λ` by
the differential equation of the Weierstrass function. Let `F` be the half-open period parallelogram
with corner `0`, a fundamental domain of `Λ` whose area is the covolume, and let `H` be the upper
half-plane together with the positive real axis, which contains exactly one of `w` and `-w` for
every `w ≠ 0`. Off the half-periods, a countable set where `℘'` vanishes, `F` is the disjoint union
of the two sheets `F ∩ ℘'⁻¹(H)` and `F ∩ ℘'⁻¹(-H)`. On each sheet `℘` is injective, since
`℘(z) = ℘(w)` forces `z ≡ ±w` modulo `Λ` and `℘'` is odd, and it covers `ℂ` but for countably many
points, since every `x` is `℘(±z)` for some `z`. The holomorphic change of variables
`dA(℘(z)) = |℘'(z)|² dA(z) = |Ψ₂Sq(℘(z))| dA(z)` then gives each sheet the area
`∫_ℂ dA(x) / |Ψ₂Sq(x)|`, and `F` twice that.

The Faltings heights `WeierstrassCurve.faltingsHeight` and `WeierstrassCurve.stableFaltingsHeight`
(LMFDB `ec.q.faltings_height`) take the area `A` to be the integral
`WeierstrassCurve.periodCovolume`, and `WeierstrassCurve.latticeFaltingsHeight` and
`WeierstrassCurve.latticeStableFaltingsHeight` take it to be the covolume of the period lattice; the
two pairs therefore agree.

## Main results

* `PeriodPair.volume_inter_preimage_derivWeierstrassP`: each of the two sheets of `℘` has area
  `∫_ℂ dA(x) / |Ψ₂Sq(x)|`.
* `PeriodPair.volume_periodParallelogram_zero`: the period parallelogram has area
  `2 ∫_ℂ dA(x) / |Ψ₂Sq(x)|`.
* `PeriodPair.periodCovolume_weierstrassCurve`: the covolume of a lattice is the integral
  `WeierstrassCurve.periodCovolume` of its Weierstrass curve.
* `WeierstrassCurve.periodCovolume_eq_covolume_periodLattice`: `WeierstrassCurve.periodCovolume` is
  the covolume of the period lattice.
* `WeierstrassCurve.complexPeriod_eq_two_mul_covolume_periodLattice`: the complex period is twice
  the covolume of the period lattice.
* `WeierstrassCurve.complexPeriod_eq_of_lattice_eq`: `Ω = 2 |Im(ω̄₁ ω₂)|` for a period pair
  `(ω₁, ω₂)` spanning the period lattice.
* `WeierstrassCurve.complexPeriod_eq_of_basis`: `Ω = 2 Im(w̄₁ w₂)` for a basis `[w₁, w₂]` of the
  period lattice with `Im(w₂ / w₁) > 0`.
* `WeierstrassCurve.faltingsHeight_eq_latticeFaltingsHeight` and
  `WeierstrassCurve.stableFaltingsHeight_eq_latticeStableFaltingsHeight`: the two definitions of
  each Faltings height agree.

## References

* J. H. Silverman, *The Arithmetic of Elliptic Curves*, 2nd ed., Graduate Texts in Mathematics 106,
  Springer, 2009, Chapter VI.
-/

open MeasureTheory Module Set

open scoped ComplexConjugate PeriodPair

variable (L : PeriodPair) (W : WeierstrassCurve ℂ) [W.IsElliptic] (E : WeierstrassCurve ℚ)
  [E.IsElliptic]

namespace PeriodPair

/-- Every period parallelogram is measurable. -/
lemma measurableSet_periodParallelogram (a : ℂ) : MeasurableSet (L.periodParallelogram a) :=
  (ZSpan.fundamentalDomain_measurableSet L.basis).preimage (measurable_sub_const a)

/-- On the Weierstrass curve `y² = x³ - (g₂/4) x - g₃/4` of a lattice,
`Ψ₂Sq(x) = 4x³ - g₂x - g₃`. -/
lemma eval_Ψ₂Sq_weierstrassCurve (x : ℂ) :
    L.weierstrassCurve.Ψ₂Sq.eval x = 4 * x ^ 3 - L.g₂ * x - L.g₃ := by
  rw [WeierstrassCurve.eval_Ψ₂Sq_of_isCharNeTwoNF, weierstrassCurve_a₂, weierstrassCurve_a₄,
    weierstrassCurve_a₆]
  ring1

/-- On the Weierstrass curve of a lattice, `Ψ₂Sq(℘(z)) = ℘'(z)²` off the lattice: the differential
equation of the Weierstrass function. -/
lemma eval_Ψ₂Sq_weierstrassP {z : ℂ} (hz : z ∉ L.lattice) :
    L.weierstrassCurve.Ψ₂Sq.eval (℘[L] z) = ℘'[L] z ^ 2 := by
  rw [eval_Ψ₂Sq_weierstrassCurve, L.derivWeierstrassP_sq z hz]

/-- The derivative `℘'` of the Weierstrass function is measurable. -/
lemma measurable_derivWeierstrassP : Measurable ℘'[L] :=
  L.deriv_weierstrassP ▸ measurable_deriv ℘[L]

/-- The derivative `℘'` of the Weierstrass function has countably many zeros: the points `z` with
`2z` in the lattice, its poles included, where it takes the value `0`. -/
lemma countable_preimage_derivWeierstrassP_zero : (℘'[L] ⁻¹' {0}).Countable :=
  (L.countable_lattice.preimage (mul_right_injective₀ two_ne_zero)).mono fun z hz ↦
    (L.derivWeierstrassP_eq_zero_iff z).mp hz

/-- **Each sheet of `℘` has area `∫_ℂ dA(x) / |Ψ₂Sq(x)|`** (LMFDB `ec.period`), for the Weierstrass
curve of the lattice: if a measurable set `Q ⊆ ℂ` contains exactly one of `w` and `-w` for every
`w ≠ 0`, and not `0`, then `℘` maps the points `z` of the period parallelogram with `℘'(z) ∈ Q`
injectively onto `ℂ` but for countably many points, and
`dA(℘(z)) = |℘'(z)|² dA(z) = |Ψ₂Sq(℘(z))| dA(z)` on them. -/
lemma volume_inter_preimage_derivWeierstrassP {Q : Set ℂ} (hQ : MeasurableSet Q)
    (hneg : ∀ w ∈ Q, -w ∉ Q) (hcover : ∀ w ≠ 0, w ∈ Q ∨ -w ∈ Q) :
    volume (L.periodParallelogram 0 ∩ ℘'[L] ⁻¹' Q) = L.weierstrassCurve.complexPeriodLIntegral := by
  have hS : MeasurableSet (L.periodParallelogram 0 ∩ ℘'[L] ⁻¹' Q) :=
    (L.measurableSet_periodParallelogram 0).inter (L.measurable_derivWeierstrassP hQ)
  have h0 : (0 : ℂ) ∉ Q := fun h ↦ hneg 0 h (by rwa [neg_zero])
  have hne {z : ℂ} (hz : z ∈ L.periodParallelogram 0 ∩ ℘'[L] ⁻¹' Q) : ℘'[L] z ≠ 0 :=
    fun h ↦ h0 (h ▸ hz.2)
  have hnot {z : ℂ} (hz : z ∈ L.periodParallelogram 0 ∩ ℘'[L] ⁻¹' Q) : z ∉ L.lattice :=
    fun h ↦ hne hz (L.derivWeierstrassP_coe ⟨z, h⟩)
  have hinj : InjOn ℘[L] (L.periodParallelogram 0 ∩ ℘'[L] ⁻¹' Q) := by
    intro z hz w hw h
    rcases (L.weierstrassP_eq_weierstrassP_iff (hnot hz) (hnot hw)).mp h with h | h
    · exact eq_of_mem_periodParallelogram_of_sub_mem_lattice hz.1 hw.1 h
    · have h' : ℘'[L] z = -℘'[L] w := by
        simpa using L.derivWeierstrassP_add_coe (-w) ⟨z + w, h⟩
      exact (hneg _ hw.2 (h' ▸ hz.2)).elim
  have hone (z : ℂ) (hz : z ∈ L.periodParallelogram 0 ∩ ℘'[L] ⁻¹' Q) :
      ‖deriv ℘[L] z‖ₑ ^ 2 * ‖L.weierstrassCurve.Ψ₂Sq.eval (℘[L] z)‖ₑ⁻¹ = 1 := by
    rw [L.deriv_weierstrassP, L.eval_Ψ₂Sq_weierstrassP (hnot hz), eNorm_pow]
    exact ENNReal.mul_inv_cancel (pow_ne_zero 2 (eNorm_ne_zero.mpr (hne hz)))
      (ENNReal.pow_ne_top eNorm_ne_top)
  have key (y : ℂ) (hy : ℘'[L] y ∈ Q) :
      ℘[L] y ∈ ℘[L] '' (L.periodParallelogram 0 ∩ ℘'[L] ⁻¹' Q) := by
    rcases (L.existsUnique_add_mem_periodParallelogram 0 y).exists with ⟨l, hl⟩
    exact ⟨y + l, ⟨hl, by rwa [mem_preimage, L.derivWeierstrassP_add_coe]⟩,
      L.weierstrassP_add_coe y l⟩
  have himage : ∀ᵐ x, x ∈ ℘[L] '' (L.periodParallelogram 0 ∩ ℘'[L] ⁻¹' Q) := by
    refine ((L.countable_preimage_derivWeierstrassP_zero.image ℘[L]).ae_notMem volume).mono
      fun x hx ↦ ?_
    rcases L.exists_weierstrassP_eq x with ⟨z, -, rfl⟩
    rcases hcover _ fun h ↦ hx ⟨z, h, rfl⟩ with h | h
    · exact key z h
    · rw [← L.weierstrassP_neg]
      exact key (-z) (by rwa [L.derivWeierstrassP_neg])
  rw [WeierstrassCurve.complexPeriodLIntegral, ← setLIntegral_one, ← setLIntegral_congr_fun hS hone,
    ← TauCeti.lintegral_image_eq_lintegral_enorm_deriv_sq_mul
      (fun z hz ↦ (L.hasDerivAt_weierstrassP (hnot hz)).differentiableAt) hS hinj fun x ↦
      ‖L.weierstrassCurve.Ψ₂Sq.eval x‖ₑ⁻¹, Measure.restrict_eq_self_of_ae_mem himage]

/-- **The period parallelogram has area `2 ∫_ℂ dA(x) / |Ψ₂Sq(x)|`** (LMFDB `ec.period`), for the
Weierstrass curve of the lattice: off the countable set where `℘'` vanishes, it is the disjoint
union of the two sheets where `℘'` lies in the upper half-plane together with the positive real
axis, or in its negative. -/
lemma volume_periodParallelogram_zero :
    volume (L.periodParallelogram 0) = 2 * L.weierstrassCurve.complexPeriodLIntegral := by
  let P : Set ℂ := {w | 0 < w.im ∨ w.im = 0 ∧ 0 < w.re}
  have hP : MeasurableSet P := by
    simp only [P, ofPred_or, ofPred_and]
    exact (measurableSet_lt measurable_const Complex.measurable_im).union
      ((measurableSet_eq_fun Complex.measurable_im measurable_const).inter
        (measurableSet_lt measurable_const Complex.measurable_re))
  have hneg (w : ℂ) (hw : w ∈ P) : -w ∉ P := by
    simp only [P, mem_ofPred_eq, Complex.neg_im, Complex.neg_re] at hw ⊢
    grind
  have hcover (w : ℂ) (hw : w ≠ 0) : w ∈ P ∨ -w ∈ P := by
    have h : ¬(w.re = 0 ∧ w.im = 0) := fun h ↦ hw (Complex.ext h.1 h.2)
    simp only [P, mem_ofPred_eq, Complex.neg_im, Complex.neg_re]
    grind
  have hPQ : P ∪ Neg.neg ⁻¹' P = {0}ᶜ := by
    ext w
    refine ⟨?_, hcover w⟩
    rintro (h | h) rfl
    · exact hneg 0 h (by rwa [neg_zero])
    · exact hneg 0 (by rwa [mem_preimage, neg_zero] at h) h
  rw [← measure_sdiff_null (L.countable_preimage_derivWeierstrassP_zero.measure_zero volume),
    Set.sdiff_eq, ← preimage_compl, ← hPQ, preimage_union, inter_union_distrib_left, measure_union,
    L.volume_inter_preimage_derivWeierstrassP hP hneg hcover,
    L.volume_inter_preimage_derivWeierstrassP (hP.preimage measurable_neg) (fun w hw ↦ hneg (-w) hw)
      fun w hw ↦ hcover (-w) (neg_ne_zero.mpr hw), two_mul]
  · exact disjoint_left.mpr fun z hz hz' ↦ hneg _ hz.2 hz'.2
  · exact (L.measurableSet_periodParallelogram 0).inter
      (L.measurable_derivWeierstrassP (hP.preimage measurable_neg))

/-- **The covolume of a lattice is the integral `2 ∫_ℂ dA(x) / |Ψ₂Sq(x)|` of its Weierstrass curve**
(LMFDB `ec.period`), the area of the period parallelogram. -/
lemma periodCovolume_weierstrassCurve :
    L.weierstrassCurve.periodCovolume = ZLattice.covolume L.lattice := by
  rw [L.lattice_eq_span_range_basis, ZLattice.covolume_eq_measure_fundamentalDomain _ _
    (ZSpan.isAddFundamentalDomain _ volume), ← L.periodParallelogram_zero, measureReal_def,
    L.volume_periodParallelogram_zero, ENNReal.toReal_mul, ENNReal.toReal_ofNat,
    WeierstrassCurve.periodCovolume]

end PeriodPair

namespace WeierstrassCurve

/-- **`periodCovolume` is the covolume of the period lattice** (LMFDB `ec.period`,
`ec.q.period_lattice`): for an elliptic curve over `ℂ`, the integral `2 ∫_ℂ dA(x) / |Ψ₂Sq(x)|` is
the covolume of the lattice of periods of the invariant differential, the area of a fundamental
parallelogram. -/
lemma periodCovolume_eq_covolume_periodLattice :
    W.periodCovolume = ZLattice.covolume W.periodLattice := by
  rcases W.exists_periodPair_lattice_eq_periodLattice with ⟨L, hL⟩
  rcases periodLattice_eq_iff.mp hL.symm with ⟨C, hu, rfl⟩
  rw [← hL, periodCovolume_variableChange, hu, Units.val_one, norm_one, one_pow, one_mul,
    L.periodCovolume_weierstrassCurve]

/-- **The complex period is twice the covolume of the period lattice** (LMFDB `ec.period`):
`Ω = |∫_{E(ℂ)} ω ∧ ω̄|` is twice the area of a fundamental parallelogram of the lattice of periods
of `ω`. -/
lemma complexPeriod_eq_two_mul_covolume_periodLattice :
    W.complexPeriod = 2 * ZLattice.covolume W.periodLattice := by
  rw [complexPeriod, periodCovolume_eq_covolume_periodLattice]

variable {L} in
/-- **The complex period in terms of a period pair** (LMFDB `ec.period`): if the period pair
`(ω₁, ω₂)` spans the period lattice, then `Ω = 2 |Im(ω̄₁ ω₂)|`. -/
lemma complexPeriod_eq_of_lattice_eq (hL : L.lattice = W.periodLattice) :
    W.complexPeriod = 2 * |(conj L.ω₁ * L.ω₂).im| := by
  rw [complexPeriod_eq_two_mul_covolume_periodLattice, ← hL, L.covolume_lattice]

/-- **The complex period in terms of a basis of the period lattice** (LMFDB `ec.period`): for every
`ℤ`-basis `[w₁, w₂]` of the period lattice with `Im(w₂ / w₁) > 0`, `Ω = 2 Im(w̄₁ w₂)`, which is
twice the covolume of the period lattice. -/
lemma complexPeriod_eq_of_basis (b : Basis (Fin 2) ℤ W.periodLattice)
    (hb : 0 < ((b 1 : ℂ) / b 0).im) : W.complexPeriod = 2 * (conj (b 0 : ℂ) * b 1).im := by
  rw [Complex.div_im, ← sub_div, div_pos_iff_of_pos_right
    (Complex.normSq_pos.mpr (by simpa using b.ne_zero 0))] at hb
  rw [complexPeriod_eq_two_mul_covolume_periodLattice, ZLattice.covolume_eq_abs_im _ b, abs_of_pos
    (by rw [Complex.mul_im, Complex.conj_re, Complex.conj_im]; linarith)]

/-- **The two definitions of the Faltings height agree** (LMFDB `ec.q.faltings_height`):
`WeierstrassCurve.faltingsHeight`, which takes `A` to be the integral `periodCovolume` of the
reduced minimal model, is `WeierstrassCurve.latticeFaltingsHeight`, which takes it to be the
covolume of the Néron lattice. -/
lemma faltingsHeight_eq_latticeFaltingsHeight : E.faltingsHeight = E.latticeFaltingsHeight := by
  rw [faltingsHeight, latticeFaltingsHeight, baseChange, periodCovolume_eq_covolume_periodLattice,
    neronLattice_def]

/-- **The two definitions of the stable Faltings height agree** (LMFDB `ec.q.faltings_height`):
`WeierstrassCurve.stableFaltingsHeight`, which takes `A` to be the integral `periodCovolume` of the
equation, is `WeierstrassCurve.latticeStableFaltingsHeight`, which takes it to be the covolume of
its period lattice. -/
lemma stableFaltingsHeight_eq_latticeStableFaltingsHeight :
    E.stableFaltingsHeight = E.latticeStableFaltingsHeight := by
  rw [stableFaltingsHeight, latticeStableFaltingsHeight, baseChange,
    periodCovolume_eq_covolume_periodLattice]

end WeierstrassCurve
