import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import TauCeti.Analysis.Distribution.TemperateGrowth
import TauCeti.Analysis.MvPolynomial.Jacobian
import TauCeti.Analysis.SpecialFunctions.Gaussian.Harmonic
import TauCeti.RingTheory.MvPolynomial.Harmonic

/-!
# Fourier transforms of harmonic polynomials times Gaussians

Let `E` be a finite-dimensional real inner product space of dimension `n`, with an orthonormal basis
`b` indexed by `ι`, and read a complex polynomial `P` in the variables `ι` as a function on `E`
through the coordinates of `b`. If `P` is harmonic and homogeneous of degree `ν`, then for
`Re c > 0`, with Mathlib's Fourier transform `𝓕f(ξ) = ∫ e^{-2πi⟪x, ξ⟫} f(x) dx`,
`𝓕(P(x) e^{-c‖x‖²})(ξ) = (π/c)^{n/2} (-πi/c)^ν P(ξ) e^{-π²‖ξ‖²/c}`. This is Hecke's identity. At
`c = π` it says that `P(x) e^{-π‖x‖²}` is an eigenfunction of `𝓕` with eigenvalue `(-i)^ν`. Tau Ceti
has the cases of degree `1` (`TauCeti.fourier_inner_mul_cexp_neg_mul_norm_sq`) and of the planar
monomials `z^n` and `conj(z)^n`.

The proof is by induction on `ν`. Write `G(x) = e^{-c‖x‖²}`. By Euler's identity
`(ν + 1) P = ∑ᵢ Xᵢ ∂ᵢP`, and since `ΔP = 0`, the directional derivatives along the basis satisfy
`∑ᵢ ∂_{bᵢ}((∂ᵢP) G) = -2c (ν + 1) P G`. The Fourier transform turns `∂_{bᵢ}` into multiplication by
`2πi ξᵢ`, and the polynomials `∂ᵢP` are harmonic of degree `ν`.

## Main results

* `MvPolynomial.fourier_eval_repr_mul_cexp_neg_mul_norm_sq`: Hecke's identity.
* `MvPolynomial.fourier_eval_repr_mul_cexp_neg_pi_mul_norm_sq`: `P(x) e^{-π‖x‖²}` is an
  eigenfunction of the Fourier transform with eigenvalue `(-i)^ν`.

## References

* E. M. Stein and G. Weiss, *Introduction to Fourier Analysis on Euclidean Spaces*, Princeton
  University Press, 1971, Chapter IV, §3.
* H. Iwaniec, *Topics in Classical Automorphic Forms*, Graduate Studies in Mathematics 17, American
  Mathematical Society, 1997, Chapter 10.
-/

open Complex Function Module

open scoped FourierTransform LineDeriv Real RealInnerProductSpace SchwartzMap

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (b : OrthonormalBasis ι ℝ E) {ν : ℕ} (P : MvPolynomial ι ℂ) {c : ℂ}

namespace MvPolynomial

/-- Partial derivatives of a harmonic polynomial of degree `ν + 1` are harmonic of degree `ν`. -/
lemma pderiv_mem_harmonicSubmodule {R : Type*} [CommSemiring R] {p : MvPolynomial ι R}
    (hp : p ∈ harmonicSubmodule ι R (ν + 1)) (i : ι) : pderiv i p ∈ harmonicSubmodule ι R ν := by
  have h : laplacian (pderiv i p) = pderiv i (laplacian p) := by
    simp only [laplacian_apply, map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [pderiv_comm j i, pderiv_comm j i]
  rw [mem_harmonicSubmodule_iff] at hp ⊢
  exact ⟨by simpa using hp.1.pderiv, by rw [h, hp.2, map_zero]⟩

/-- A polynomial read in the coordinates of an orthonormal basis has temperate growth. -/
lemma hasTemperateGrowth_eval_repr :
    (fun x ↦ eval (fun i ↦ (b.repr x i : ℂ)) P).HasTemperateGrowth := by
  simpa using HasTemperateGrowth.mvPolynomial_eval_basis_repr b.toBasis P

/-- The derivative of a polynomial read in the coordinates of an orthonormal basis. -/
lemma hasFDerivAt_eval_repr (x : E) : HasFDerivAt (fun y ↦ eval (fun i ↦ (b.repr y i : ℂ)) P)
    (∑ i, eval (fun j ↦ (b.repr x j : ℂ)) (pderiv i P) • ofRealCLM.comp (innerSL ℝ (b i))) x := by
  let φ : E →L[ℝ] ι → ℂ := .pi fun i ↦ ofRealCLM.comp (innerSL ℝ (b i))
  have hφ : (fun y ↦ eval (fun i ↦ (b.repr y i : ℂ)) P) = fun y ↦ eval (φ y) P := by
    ext y
    simp [φ, b.repr_apply_apply]
  rw [hφ]
  refine (((P.hasFDerivAt_eval (φ x)).restrictScalars ℝ).comp x φ.hasFDerivAt).congr_fderiv ?_
  ext v
  simp [φ, b.repr_apply_apply]

/-- `P(x) e^{-c‖x‖²}` as a Schwartz function. -/
private noncomputable def evalMulGaussian (hc : 0 < c.re) : 𝓢(E, ℂ) :=
  SchwartzMap.smulLeftCLM ℂ (fun x ↦ eval (fun i ↦ (b.repr x i : ℂ)) P) (SchwartzMap.gaussian hc)

private lemma coe_evalMulGaussian (hc : 0 < c.re) : ⇑(evalMulGaussian b P hc) =
    fun x ↦ eval (fun i ↦ (b.repr x i : ℂ)) P * cexp (-c * ‖x‖ ^ 2) := by
  ext x
  rw [evalMulGaussian, SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_eval_repr b P),
    SchwartzMap.gaussian_apply, smul_eq_mul]

private lemma lineDerivOp_evalMulGaussian (hc : 0 < c.re) (i : ι) :
    ∂_{b i} (evalMulGaussian b P hc) = evalMulGaussian b (pderiv i P) hc +
      (-2 * c) • evalMulGaussian b (X i * P) hc := by
  classical
  ext x
  have hG : DifferentiableAt ℝ (fun y : E ↦ cexp (-c * ‖y‖ ^ 2)) x :=
    SchwartzMap.coe_gaussian (V := E) hc ▸ (SchwartzMap.gaussian hc).differentiableAt
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, coe_evalMulGaussian,
    fderiv_fun_mul (hasFDerivAt_eval_repr b P x).differentiableAt hG,
    (hasFDerivAt_eval_repr b P x).fderiv, add_apply, smul_apply,
    TauCeti.fderiv_cexp_neg_mul_norm_sq]
  simp [coe_evalMulGaussian, b.inner_eq_ite, b.repr_apply_apply, real_inner_comm,
    apply_ite ((↑) : ℝ → ℂ)]
  ring1

variable {P} [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- **Hecke's identity.** If `P` is harmonic and homogeneous of degree `ν`, read in the coordinates
of an orthonormal basis of `E`, then for `Re c > 0` the Fourier transform of `P(x) e^{-c‖x‖²}` is
`(π/c)^{n/2} (-πi/c)^ν P(ξ) e^{-π²‖ξ‖²/c}`, where `n` is the dimension of `E` (LMFDB
`mf.gl2.history.theta`). -/
lemma fourier_eval_repr_mul_cexp_neg_mul_norm_sq (hc : 0 < c.re) (hP : P ∈ harmonicSubmodule ι ℂ ν)
    (ξ : E) : 𝓕 (fun x ↦ eval (fun i ↦ (b.repr x i : ℂ)) P * cexp (-c * ‖x‖ ^ 2)) ξ =
      (π / c) ^ (finrank ℝ E / 2 : ℂ) * (-(π * I) / c) ^ ν * eval (fun i ↦ (b.repr ξ i : ℂ)) P *
        cexp (-π ^ 2 * ‖ξ‖ ^ 2 / c) := by
  induction ν generalizing P ξ with
  | zero =>
    rw [totalDegree_eq_zero_iff_eq_C.mp
      ((totalDegree_zero_iff_isHomogeneous ι).mpr (mem_harmonicSubmodule_iff.mp hP).1)]
    have h : (fun x : E ↦ eval (fun i ↦ (b.repr x i : ℂ)) (C (P.coeff 0)) * cexp (-c * ‖x‖ ^ 2)) =
        ⇑(P.coeff 0 • SchwartzMap.gaussian hc) := by
      ext x
      simp
    rw [h, ← SchwartzMap.fourier_coe, FourierTransform.fourier_smul, smul_apply,
      SchwartzMap.fourier_coe, SchwartzMap.coe_gaussian, fourier_gaussian_innerProductSpace hc]
    simp
    ring1
  | succ ν ih =>
    have hc0 : c ≠ 0 := fun h ↦ by simp [h] at hc
    have hν : (-2 * c * (ν + 1) : ℂ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) hc0) (Nat.cast_add_one_ne_zero ν)
    have hE (z : ι → ℂ) : ∑ i, z i * eval z (pderiv i P) = (ν + 1) * eval z P := by
      simpa using congrArg (eval z) (mem_harmonicSubmodule_iff.mp hP).1.sum_X_mul_pderiv
    have hS : ∑ i, ∂_{b i} (evalMulGaussian b (pderiv i P) hc) =
        (-2 * c * (ν + 1)) • evalMulGaussian b P hc := by
      ext x
      have hΔ : ∑ i, eval (fun j ↦ (b.repr x j : ℂ)) (pderiv i (pderiv i P)) = 0 := by
        rw [← map_sum, ← laplacian_apply, (mem_harmonicSubmodule_iff.mp hP).2, map_zero]
      simp only [lineDerivOp_evalMulGaussian, sum_apply, add_apply, smul_apply, coe_evalMulGaussian,
        smul_eq_mul, eval_mul, eval_X]
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, hΔ, ← Finset.mul_sum, ← Finset.sum_mul, hE]
      ring1
    have hF : 𝓕 (∑ i, ∂_{b i} (evalMulGaussian b (pderiv i P) hc)) ξ =
        𝓕 ((-2 * c * (ν + 1)) • evalMulGaussian b P hc) ξ := by
      rw [hS]
    simp only [FourierTransform.fourier_sum, FourierTransform.fourier_smul, sum_apply, smul_apply,
      SchwartzMap.fourier_lineDerivOp_apply, SchwartzMap.fourier_coe, coe_evalMulGaussian,
      ih (pderiv_mem_harmonicSubmodule hP _), smul_eq_mul] at hF
    rw [pow_succ, ← mul_assoc]
    generalize (π / c) ^ (finrank ℝ E / 2 : ℂ) * (-(π * I) / c) ^ ν = K at hF ⊢
    generalize cexp (-π ^ 2 * ‖ξ‖ ^ 2 / c) = G at hF ⊢
    have hsum : ∑ i, 2 * π * I * (⟪ξ, b i⟫ : ℂ) *
        (K * eval (fun j ↦ (b.repr ξ j : ℂ)) (pderiv i P) * G) =
          2 * π * I * K * G * ((ν + 1) * eval (fun j ↦ (b.repr ξ j : ℂ)) P) := by
      rw [← hE, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [real_inner_comm, ← b.repr_apply_apply]; ring1
    rw [hsum] at hF
    apply mul_left_cancel₀ hν
    rw [← hF]
    field_simp

variable {P} [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- **Harmonic polynomials times `e^{-π‖x‖²}` are eigenfunctions of the Fourier transform** (LMFDB
`mf.gl2.history.theta`). If `P` is harmonic and homogeneous of degree `ν`, then
`𝓕(P(x) e^{-π‖x‖²}) = (-i)^ν P(ξ) e^{-π‖ξ‖²}`. -/
lemma fourier_eval_repr_mul_cexp_neg_pi_mul_norm_sq (hP : P ∈ harmonicSubmodule ι ℂ ν) (ξ : E) :
    𝓕 (fun x ↦ eval (fun i ↦ (b.repr x i : ℂ)) P * cexp (-π * ‖x‖ ^ 2)) ξ =
      (-I) ^ ν * (eval (fun i ↦ (b.repr ξ i : ℂ)) P * cexp (-π * ‖ξ‖ ^ 2)) := by
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have h₁ : -(π * I) / π = -I := by field_simp
  have h₂ : (-π ^ 2 * ‖ξ‖ ^ 2 / π : ℂ) = -π * ‖ξ‖ ^ 2 := by field_simp
  rw [fourier_eval_repr_mul_cexp_neg_mul_norm_sq b (by simpa using Real.pi_pos) hP, div_self hπ,
    one_cpow, h₁, h₂]
  ring1

end MvPolynomial
