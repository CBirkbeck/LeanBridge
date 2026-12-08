import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import TauCeti.Geometry.Manifold.Riemannian.Hyperbolic.UpperHalfSpace.Basic

/-!
# The action of `SL(2, ℂ)` on hyperbolic 3-space

Hyperbolic 3-space `ℋ₃ = {(x, y) ∈ ℂ × ℝ | y > 0}`, with the metric `(dx₁² + dx₂² + dy²) / y²`
where `x = x₁ + i x₂`, is Tau Ceti's upper half-space model `TauCeti.UpperHalfSpace ℂ` (LMFDB
`mf.bianchi.hyperbolic3space`). This file adds the action of `SL(2, ℂ)` on it by the explicit
formula of the LMFDB, the induced action of the Picard group `PSL(2, ℤ[i])`, the hyperbolic volume
and the hyperbolic Laplacian in coordinates, which commutes with the similarities
`(x, y) ↦ (ux + v, |u|y)` and is linear on functions of class `C²`.

## Main definitions

* `HyperbolicThreeSpace`: a name for `TauCeti.UpperHalfSpace ℂ`.
* `HyperbolicThreeSpace.moebius`: the action `(x, y) ↦ γ · (x, y)` of `SL(2, ℂ)` in coordinates.
* The instances `SMul SL(2, ℂ) HyperbolicThreeSpace` and
  `SMul (Matrix.ProjectiveSpecialLinearGroup (Fin 2) GaussianInt) HyperbolicThreeSpace`.
* `HyperbolicThreeSpace.hyperbolicVolume`: the measure `dx₁ dx₂ dy / y³`.
* `HyperbolicThreeSpace.laplacian` (LMFDB `mf.maass.picard.laplacian`).

## Main results

* `HyperbolicThreeSpace.laplacian_comp_affine`: the hyperbolic Laplacian commutes with the
  similarities `(x, y) ↦ (ux + v, |u|y)`.
-/

open Complex Matrix MeasureTheory TauCeti WithLp
open scoped ComplexConjugate MatrixGroups

/-- Hyperbolic 3-space `ℋ₃`, the upper half-space `{(x, y) ∈ ℂ × ℝ | y > 0}` with the metric
`(dx₁² + dx₂² + dy²) / y²`, where `x = x₁ + i x₂`: Tau Ceti's upper half-space model
`TauCeti.UpperHalfSpace ℂ`. -/
abbrev HyperbolicThreeSpace : Type :=
  UpperHalfSpace ℂ

namespace HyperbolicThreeSpace

variable (γ : SL(2, ℂ)) (f : ℂ × ℝ → ℂ) (p : ℂ × ℝ) (z : HyperbolicThreeSpace)

instance : MeasurableSpace HyperbolicThreeSpace :=
  inferInstanceAs <| MeasurableSpace (upperHalfSpaceOpens ℂ)

/-- The coordinates `(x, y) ∈ ℂ × ℝ` of a point `z` of hyperbolic 3-space. -/
noncomputable def coords : ℂ × ℝ :=
  ofLp (z : WithLp 2 (ℂ × ℝ))

lemma coords_injective : Function.Injective coords :=
  fun _ _ h ↦ UpperHalfSpace.ext <| congrArg (toLp 2) h

lemma measurableEmbedding_coords : MeasurableEmbedding coords :=
  (MeasurableEquiv.toLp 2 (ℂ × ℝ)).symm.measurableEmbedding.comp <|
    .subtype_coe (upperHalfSpaceOpens ℂ).isOpen.measurableSet

/-- The denominator `|cx + d|² + |c|² y²` of the action of `γ = (a, b; c, d) ∈ SL(2, ℂ)` at
`p = (x, y)`. -/
noncomputable def moebiusDenom : ℝ :=
  normSq (γ 1 0 * p.1 + γ 1 1) + normSq (γ 1 0) * p.2 ^ 2

/-- The action `γ · (x, y) = (((ax + b) conj(cx + d) + a conj(c) y²) / N, y / N)`, where
`N = |cx + d|² + |c|² y²`, of `γ = (a, b; c, d) ∈ SL(2, ℂ)` on `ℂ × ℝ`, as in the LMFDB
(`mf.bianchi.hyperbolic3space`). On hyperbolic 3-space it is the action `z ↦ (az + b)(cz + d)⁻¹`
of `SL(2, ℂ)` in the quaternions, where `z = x + yj`. -/
noncomputable def moebius : ℂ × ℝ :=
  (((γ 0 0 * p.1 + γ 0 1) * conj (γ 1 0 * p.1 + γ 1 1) + γ 0 0 * conj (γ 1 0) * (p.2 ^ 2 : ℝ)) /
    (moebiusDenom γ p : ℂ), p.2 / moebiusDenom γ p)

variable {p} in
lemma moebiusDenom_pos (hp : 0 < p.2) : 0 < moebiusDenom γ p := by
  rcases eq_or_ne (γ 1 0) 0 with hc | hc
  · have hd : γ 1 1 ≠ 0 := by
      intro hd
      have h : (γ : Matrix (Fin 2) (Fin 2) ℂ).det = 1 := γ.det_coe
      rw [det_fin_two, hc, hd] at h
      simp at h
    simpa [moebiusDenom, hc] using normSq_pos.mpr hd
  · exact add_pos_of_nonneg_of_pos (normSq_nonneg _) (mul_pos (normSq_pos.mpr hc) (by positivity))

noncomputable instance : SMul SL(2, ℂ) HyperbolicThreeSpace where
  smul γ z := .mk (toLp 2 (moebius γ z.coords)) <| div_pos z.height_pos <|
    moebiusDenom_pos γ z.height_pos

lemma coords_smul : (γ • z).coords = moebius γ z.coords :=
  rfl

variable {γ} in
lemma moebius_eq_of_coe_eq_smul {γ' : SL(2, ℂ)} {s : ℂ} (hs : normSq s = 1)
    (h : (γ' : Matrix (Fin 2) (Fin 2) ℂ) = s • (γ : Matrix (Fin 2) (Fin 2) ℂ)) :
    moebius γ' p = moebius γ p := by
  have h' : ∀ i j, γ' i j = s * γ i j := fun i j ↦ by rw [h]; rfl
  have hs' : s * conj s = 1 := by rw [mul_conj, hs, ofReal_one]
  have e : s * γ 1 0 * p.1 + s * γ 1 1 = s * (γ 1 0 * p.1 + γ 1 1) := by ring1
  have hD : moebiusDenom γ' p = moebiusDenom γ p := by
    simp only [moebiusDenom, h', e, normSq_mul, hs, one_mul]
  have hN : (γ' 0 0 * p.1 + γ' 0 1) * conj (γ' 1 0 * p.1 + γ' 1 1) +
      γ' 0 0 * conj (γ' 1 0) * (p.2 ^ 2 : ℝ) = (γ 0 0 * p.1 + γ 0 1) * conj (γ 1 0 * p.1 + γ 1 1) +
      γ 0 0 * conj (γ 1 0) * (p.2 ^ 2 : ℝ) := by
    simp only [h', e, map_mul]
    linear_combination ((γ 0 0 * p.1 + γ 0 1) * conj (γ 1 0 * p.1 + γ 1 1) +
      γ 0 0 * conj (γ 1 0) * (p.2 ^ 2 : ℝ)) * hs'
  rw [moebius, moebius, hN, hD]

/-- `SL(2, ℤ[i])` inside `SL(2, ℂ)`. -/
noncomputable abbrev gaussianIntToSL2C : SL(2, GaussianInt) →* SL(2, ℂ) :=
  SpecialLinearGroup.map GaussianInt.toComplex

variable (a b : SL(2, GaussianInt))

variable {a b} in
private lemma moebius_eq_of_inv_mul_mem_center
    (hab : a⁻¹ * b ∈ Subgroup.center SL(2, GaussianInt)) :
    moebius (gaussianIntToSL2C b) p = moebius (gaussianIntToSL2C a) p := by
  rw [Matrix.SpecialLinearGroup.mem_center_iff] at hab
  rcases hab with ⟨r, hr, hrab⟩
  refine moebius_eq_of_coe_eq_smul p (s := GaussianInt.toComplex r) ?_ ?_
  · have h2 : normSq (GaussianInt.toComplex r) ^ 2 = 1 := by
      rw [← map_pow, ← map_pow, ← Fintype.card_fin 2, hr, map_one, map_one]
    exact (pow_eq_one_iff_of_nonneg (normSq_nonneg _) two_ne_zero).mp h2
  · have hb : (b : Matrix (Fin 2) (Fin 2) GaussianInt) = a * scalar (Fin 2) r := by
      rw [hrab, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel_left]
    ext i j
    fin_cases j <;> simp [hb, mul_comm]

noncomputable instance : SMul (ProjectiveSpecialLinearGroup (Fin 2) GaussianInt)
    HyperbolicThreeSpace where
  smul g z := Quotient.liftOn' g (gaussianIntToSL2C · • z) fun _ _ hab ↦
    coords_injective (moebius_eq_of_inv_mul_mem_center z.coords
      (QuotientGroup.leftRel_apply.mp hab)).symm

lemma mk_smul : (QuotientGroup.mk a : ProjectiveSpecialLinearGroup (Fin 2) GaussianInt) • z =
    gaussianIntToSL2C a • z :=
  rfl

/-- The hyperbolic volume `dx₁ dx₂ dy / y³` on hyperbolic 3-space, where `x = x₁ + i x₂`: the
Lebesgue measure of `ℂ × ℝ`, pulled back along the coordinates (`measurableEmbedding_coords`), with
density `y⁻³`. -/
noncomputable def hyperbolicVolume : Measure HyperbolicThreeSpace :=
  (volume.comap coords).withDensity fun z ↦ ENNReal.ofReal (z.height ^ 3)⁻¹

/-- The second derivative `∂²f/∂v²` of `f : ℂ × ℝ → ℂ` in the direction `v` at `p`. -/
noncomputable def secondDeriv (v : ℂ × ℝ) : ℂ :=
  fderiv ℝ (fun q ↦ fderiv ℝ f q v) p v

/-- The **hyperbolic Laplacian** (LMFDB `mf.maass.picard.laplacian`)
`Δ = y² (∂²/∂x₁² + ∂²/∂x₂² + ∂²/∂y²) - y ∂/∂y` of a function `f(x, y)` on hyperbolic 3-space, where
`x = x₁ + i x₂`: the Laplace–Beltrami operator of the metric `(dx₁² + dx₂² + dy²) / y²`, with the
sign making it negative semi-definite. The function is given on `ℂ × ℝ`; only its values near `p`
matter. -/
noncomputable def laplacian : ℂ :=
  (p.2 ^ 2 : ℝ) * (secondDeriv f p (1, 0) + secondDeriv f p (I, 0) + secondDeriv f p (0, 1)) -
    p.2 * fderiv ℝ f p (0, 1)

variable {f p}

lemma fderiv_fderiv_apply (h : DifferentiableAt ℝ (fderiv ℝ f) p) (v₁ v₂ : ℂ × ℝ) :
    fderiv ℝ (fun q ↦ fderiv ℝ f q v₂) p v₁ = fderiv ℝ (fderiv ℝ f) p v₁ v₂ := by
  rw [fderiv_clm_apply h (differentiableAt_const v₂)]
  simp

/-- **The hyperbolic Laplacian commutes with the similarities** `(x, y) ↦ (ux + v, |u|y)` of
`ℋ₃`, `u ∈ ℂ`: the linear part rotates and scales the `x`-plane and scales `y` by `|u|`, so the
second derivatives along `x₁` and `x₂` are mixed by the rotation (their cross terms cancel) and
scaled by `|u|²`, which the factor `y²` of the Laplacian absorbs. -/
lemma laplacian_comp_affine (u v : ℂ) (hf : ContDiffAt ℝ 2 f (u * p.1 + v, ‖u‖ * p.2)) :
    laplacian (fun q ↦ f (u * q.1 + v, ‖u‖ * q.2)) p = laplacian f (u * p.1 + v, ‖u‖ * p.2) := by
  let L : ℂ × ℝ →L[ℝ] ℂ × ℝ :=
    (u • ContinuousLinearMap.fst ℝ ℂ ℝ).prod (‖u‖ • ContinuousLinearMap.snd ℝ ℂ ℝ)
  have hL (w : ℂ × ℝ) : L w = (u * w.1, ‖u‖ * w.2) :=
    rfl
  have h₁ : L (1, 0) = u.re • ((1 : ℂ), (0 : ℝ)) + u.im • (I, (0 : ℝ)) := by
    refine Prod.ext ?_ (by simp [hL])
    simp [hL]
  have h₂ : L (I, 0) = (-u.im) • ((1 : ℂ), (0 : ℝ)) + u.re • (I, (0 : ℝ)) := by
    refine Prod.ext (Complex.ext ?_ ?_) (by simp [hL]) <;> simp [hL]
  have h₃ : L (0, 1) = ‖u‖ • ((0 : ℂ), (1 : ℝ)) := by
    simp [hL]
  have hA (q : ℂ × ℝ) : HasFDerivAt (fun q : ℂ × ℝ ↦ (u * q.1 + v, ‖u‖ * q.2)) L q :=
    (L.hasFDerivAt.add_const ((v, 0) : ℂ × ℝ)).congr_of_eventuallyEq
      (.of_forall fun q ↦ by simp [hL])
  have hD : DifferentiableAt ℝ (fderiv ℝ f) (u * p.1 + v, ‖u‖ * p.2) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hev (w : ℂ × ℝ) : (fun q ↦ fderiv ℝ (fun q ↦ f (u * q.1 + v, ‖u‖ * q.2)) q w) =ᶠ[nhds p]
      fun q ↦ fderiv ℝ f (u * q.1 + v, ‖u‖ * q.2) (L w) := by
    filter_upwards [(hA p).continuousAt.eventually
      ((hf.eventually (by simp)).mono fun q h ↦ h.differentiableAt (by simp))] with q hq
    rw [fderiv_fun_comp q hq (hA q).differentiableAt, (hA q).fderiv,
      ContinuousLinearMap.comp_apply]
  have hsd (w : ℂ × ℝ) : secondDeriv (fun q ↦ f (u * q.1 + v, ‖u‖ * q.2)) p w =
      fderiv ℝ (fderiv ℝ f) (u * p.1 + v, ‖u‖ * p.2) (L w) (L w) := by
    rw [secondDeriv, (hev w).fderiv_eq, fderiv_fun_comp (g := fun q' ↦ fderiv ℝ f q' (L w)) p
      (hD.clm_apply (differentiableAt_const _)) (hA p).differentiableAt, (hA p).fderiv,
      ContinuousLinearMap.comp_apply, fderiv_fderiv_apply hD]
  have hd : fderiv ℝ (fun q ↦ f (u * q.1 + v, ‖u‖ * q.2)) p (0, 1) =
      ‖u‖ * fderiv ℝ f (u * p.1 + v, ‖u‖ * p.2) (0, 1) := by
    rw [fderiv_fun_comp p (hf.differentiableAt (by norm_num)) (hA p).differentiableAt,
      (hA p).fderiv, ContinuousLinearMap.comp_apply, h₃, map_smul, real_smul]
  have hn : ((‖u‖ : ℝ) : ℂ) ^ 2 = (u.re : ℂ) ^ 2 + (u.im : ℂ) ^ 2 := by
    rw [← ofReal_pow, ← normSq_eq_norm_sq, normSq_apply]
    push_cast
    ring1
  rw [laplacian, laplacian, hsd, hsd, hsd, hd]
  simp only [secondDeriv, fderiv_fderiv_apply hD]
  rw [h₁, h₂, h₃]
  simp only [map_add, map_smul, add_apply, smul_apply, real_smul]
  push_cast
  linear_combination (-((p.2 : ℂ) ^ 2 * (fderiv ℝ (fderiv ℝ f) (u * p.1 + v, ‖u‖ * p.2) (1, 0)
    (1, 0) + fderiv ℝ (fderiv ℝ f) (u * p.1 + v, ‖u‖ * p.2) (I, 0) (I, 0)))) * hn

lemma laplacian_sum {ι : Type*} (s : Finset ι) {G : ι → ℂ × ℝ → ℂ}
    (hG : ∀ i ∈ s, ContDiffAt ℝ 2 (G i) p) :
    laplacian (fun q ↦ ∑ i ∈ s, G i q) p = ∑ i ∈ s, laplacian (G i) p := by
  have hev (w : ℂ × ℝ) : (fun q ↦ fderiv ℝ (fun q' ↦ ∑ i ∈ s, G i q') q w) =ᶠ[nhds p]
      fun q ↦ ∑ i ∈ s, fderiv ℝ (G i) q w := by
    filter_upwards [s.eventually_all.mpr fun i hi ↦ (hG i hi).eventually (by simp)] with q hq
    rw [fderiv_fun_sum fun i hi ↦ (hq i hi).differentiableAt (by simp), sum_apply]
  have hd (i : ι) (hi : i ∈ s) (w : ℂ × ℝ) : DifferentiableAt ℝ (fun q ↦ fderiv ℝ (G i) q w) p :=
    (((hG i hi).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).clm_apply
      (differentiableAt_const w)
  simp only [laplacian, secondDeriv, (hev _).fderiv_eq, fderiv_fun_sum fun i hi ↦ hd i hi _,
    sum_apply, (fderiv_fun_sum fun i hi ↦ ((hG i hi).differentiableAt (by simp))),
    Finset.sum_sub_distrib, Finset.sum_add_distrib, mul_add, Finset.mul_sum]

lemma laplacian_const_mul (c : ℂ) (hf : ContDiffAt ℝ 2 f p) :
    laplacian (fun q ↦ c * f q) p = c * laplacian f p := by
  have hev (w : ℂ × ℝ) :
      (fun q ↦ fderiv ℝ (fun q' ↦ c * f q') q w) =ᶠ[nhds p] fun q ↦ c * fderiv ℝ f q w := by
    filter_upwards [hf.eventually (by simp)] with q hq
    rw [fderiv_const_mul (hq.differentiableAt (by simp)), smul_apply, smul_eq_mul]
  have hd (w : ℂ × ℝ) : DifferentiableAt ℝ (fun q ↦ fderiv ℝ f q w) p :=
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).clm_apply
      (differentiableAt_const w)
  simp only [laplacian, secondDeriv, (hev _).fderiv_eq, fderiv_const_mul (hd _),
    fderiv_const_mul (hf.differentiableAt (by simp)), smul_apply, smul_eq_mul]
  ring1

end HyperbolicThreeSpace
