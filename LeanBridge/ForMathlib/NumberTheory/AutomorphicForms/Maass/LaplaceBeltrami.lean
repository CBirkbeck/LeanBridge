import TauCeti.Analysis.Complex.UpperHalfPlane.Manifold
import TauCeti.Analysis.Complex.UpperHalfPlane.Riemannian.Basic
import TauCeti.Geometry.Manifold.Riemannian.Hessian.Conformal
import TauCeti.Geometry.Manifold.Riemannian.Hessian.Isometry
import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Maass.UpperHalfPlane

/-!
# The hyperbolic Laplacian is the Laplace–Beltrami operator of the Poincaré metric

The Laplace–Beltrami operator of the hyperbolic upper half-plane `ℍ` (LMFDB
`mf.maass.mwf.laplacian`), with its Poincaré metric `(dx² + dy²) / y²`
(`TauCeti.UpperHalfPlane.poincareRiemannianMetric`), is `Δ = y² (∂²/∂x² + ∂²/∂y²)` for the sign
convention `Δ = div ∘ grad` of `TauCeti.Manifold.laplaceBeltrami`. The knowl writes the operator
with a minus sign in front, the convention of the nonnegative operator `-div ∘ grad`, and notes
that it is sometimes defined without it; both forms are proved here.

The Poincaré metric is the Euclidean metric rescaled by `y⁻²`, so its rescaling by `y²` is the flat
metric `UpperHalfPlane.flatRiemannianMetric`, for which the inclusion `ℍ → ℂ` is a local
Riemannian isometry. In real dimension two the conformal change of the Laplace–Beltrami operator
has no gradient term (`Bundle.ContMDiffRiemannianMetric.laplaceBeltrami_rescale`), so the operator
of the Poincaré metric is `y²` times that of the flat metric, which is Mathlib's Laplacian
`∂²/∂x² + ∂²/∂y²` of `ℂ`.

The operator is real, and acts on complex-valued functions, such as Maass forms, through their real
and imaginary parts: LeanBridge's coordinate formula `UpperHalfPlane.hyperbolicLaplacian` is the
Laplace–Beltrami operator applied componentwise.

## Main definitions

* `UpperHalfPlane.flatRiemannianMetric`: the flat metric on `ℍ`, the Poincaré metric rescaled by
  `y²`.

## Main results

* `UpperHalfPlane.isLocalRiemannianIsometry_coe`: for the flat metric, the inclusion `ℍ → ℂ` is a
  local Riemannian isometry.
* `UpperHalfPlane.laplaceBeltrami_eq_im_sq_mul_laplacian` (LMFDB `mf.maass.mwf.laplacian`): the
  Laplace–Beltrami operator of the Poincaré metric is `y²` times the flat Laplacian.
* `UpperHalfPlane.laplaceBeltrami_eq_im_sq_mul` (LMFDB `mf.maass.mwf.laplacian`):
  `Δ = y² (∂²/∂x² + ∂²/∂y²)`.
* `UpperHalfPlane.neg_laplaceBeltrami_eq_neg_im_sq_mul` (LMFDB `mf.maass.mwf.laplacian`): the
  knowl's form `-Δ = -y² (∂²/∂x² + ∂²/∂y²)`.
* `UpperHalfPlane.hyperbolicLaplacian_eq_laplaceBeltrami` (LMFDB `mf.maass.mwf.laplacian`): the
  hyperbolic Laplacian of a complex-valued function is the Laplace–Beltrami operator of its real
  and imaginary parts.

## References

* J. M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed., Springer GTM 176 (2018), Chapter 3.
* H. Iwaniec, *Spectral Methods of Automorphic Forms*, 2nd ed., Graduate Studies in Mathematics 53,
  AMS (2002), Chapter 1.
-/

open Bundle InnerProductSpace Topology TauCeti Manifold UpperHalfPlane

open scoped ContDiff Laplacian

namespace Complex

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] in
lemma laplacian_eq_fderiv_add_fderiv {f : ℂ → F} {x : ℂ} (hf : ContDiffAt ℝ 2 f x) :
    Δ f x = fderiv ℝ (fun w ↦ fderiv ℝ f w 1) x 1 + fderiv ℝ (fun w ↦ fderiv ℝ f w I) x I := by
  have hD : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  simp [laplacian_eq_iteratedFDeriv_complexPlane, iteratedFDeriv_two_apply,
    fderiv_clm_apply_const_apply hD]

end Complex

namespace UpperHalfPlane

variable {U : ℂ → ℝ} {u : ℍ → ℝ} {z : ℍ}

/-- The **flat metric** on the upper half-plane `ℍ`: the Poincaré metric `(dx² + dy²) / y²`
rescaled by `y²`, that is, the Euclidean inner product of `ℂ` read through the inclusion chart. -/
noncomputable def flatRiemannianMetric :
    ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ (fun z : ℍ ↦ TangentSpace 𝓘(ℝ, ℂ) z) :=
  poincareRiemannianMetric.rescale (fun z ↦ z.im ^ 2) (contMDiff_im.pow 2)
    fun z ↦ pow_pos z.im_pos 2

variable (z) in
lemma flatRiemannianMetric_inner (v w : TangentSpace 𝓘(ℝ, ℂ) z) : flatRiemannianMetric.inner z v w =
    inner ℝ (tangentSpaceCastModel 𝓘(ℝ, ℂ) z v) (tangentSpaceCastModel 𝓘(ℝ, ℂ) z w) := by
  rw [flatRiemannianMetric, ContMDiffRiemannianMetric.rescale_inner, poincareRiemannianMetric_inner,
    mul_div_cancel₀ _ (pow_ne_zero 2 z.im_ne_zero)]

variable (z) in
lemma tangentSpaceCastModel_mfderiv_coe (v : TangentSpace 𝓘(ℝ, ℂ) z) :
    tangentSpaceCastModel 𝓘(ℝ, ℂ) (z : ℂ) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ((↑) : ℍ → ℂ) z v) =
      tangentSpaceCastModel 𝓘(ℝ, ℂ) z v := by
  have hd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ((↑) : ℍ → ℂ) z :=
    contMDiffAt_extChartAt.mdifferentiableAt one_ne_zero
  have h : extChartAt 𝓘(ℝ, ℂ) (z : ℂ) ∘ ((↑) : ℍ → ℂ) ∘ ofComplex =ᶠ[𝓝 (z : ℂ)] id := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds z.im_pos] with w hw
    simp [ofComplex_apply_of_im_pos hw]
  rw [z.tangentSpaceCastModel_mfderiv_apply hd, h.fderiv_eq, fderiv_id,
    ContinuousLinearMap.id_apply]

/-- **The inclusion of the upper half-plane into `ℂ` is a local Riemannian isometry** for the flat
metric `UpperHalfPlane.flatRiemannianMetric` on `ℍ` and the Euclidean metric on `ℂ`. -/
lemma isLocalRiemannianIsometry_coe :
    letI : RiemannianBundle (fun z : ℍ ↦ TangentSpace 𝓘(ℝ, ℂ) z) :=
      ⟨flatRiemannianMetric.toRiemannianMetric⟩
    IsLocalRiemannianIsometry 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ((↑) : ℍ → ℂ) := by
  let _ : RiemannianBundle (fun z : ℍ ↦ TangentSpace 𝓘(ℝ, ℂ) z) :=
    ⟨flatRiemannianMetric.toRiemannianMetric⟩
  refine ⟨fun z ↦ contMDiffAt_extChartAt, fun z ↦ ⟨(tangentSpaceCastModel 𝓘(ℝ, ℂ) z).trans
    (tangentSpaceCastModel 𝓘(ℝ, ℂ) (z : ℂ)).symm, ?_⟩, fun z v w ↦ ?_⟩
  · ext v
    exact (tangentSpaceCastModel 𝓘(ℝ, ℂ) (z : ℂ)).symm_apply_eq.mpr
      (tangentSpaceCastModel_mfderiv_coe z v).symm
  · rw [inner_tangentSpace_vectorSpace, NormedSpace.fromTangentSpace,
      tangentSpaceCastModel_mfderiv_coe, tangentSpaceCastModel_mfderiv_coe,
      ← flatRiemannianMetric_inner]
    rfl

lemma laplaceBeltrami_flat_eq_laplacian (hU : ContDiffAt ℝ 2 U z) :
    letI : RiemannianBundle (fun z : ℍ ↦ TangentSpace 𝓘(ℝ, ℂ) z) :=
      ⟨flatRiemannianMetric.toRiemannianMetric⟩
    laplaceBeltrami 𝓘(ℝ, ℂ) (fun w : ℍ ↦ U w) z = Δ U z := by
  let _ : RiemannianBundle (fun z : ℍ ↦ TangentSpace 𝓘(ℝ, ℂ) z) :=
    ⟨flatRiemannianMetric.toRiemannianMetric⟩
  exact (isLocalRiemannianIsometry_coe.laplaceBeltrami_comp hU.contMDiffAt).trans <|
    laplaceBeltrami_eq_laplacian_of_differentiableAt_gradient
      ((hU.gradient_right (m := 1) (by norm_num)).differentiableAt (by norm_num))

lemma laplaceBeltrami_comp_coe (hU : ContDiffAt ℝ 2 U z) :
    laplaceBeltrami 𝓘(ℝ, ℂ) (fun w : ℍ ↦ U w) z = z.im ^ 2 * Δ U z := by
  have h : Δ U z = (z.im ^ 2)⁻¹ * laplaceBeltrami 𝓘(ℝ, ℂ) (fun w : ℍ ↦ U w) z := by
    refine (laplaceBeltrami_flat_eq_laplacian hU).symm.trans <|
      (poincareRiemannianMetric.laplaceBeltrami_rescale (by simp) (contMDiff_im.pow 2)
        (fun w : ℍ ↦ pow_pos w.im_pos 2) (hU.contMDiffAt.comp z contMDiffAt_extChartAt)).trans ?_
    rw [Complex.finrank_real_complex, Nat.cast_ofNat, sub_self, zero_div, zero_mul, add_zero]
    rfl
  rw [h, mul_inv_cancel_left₀ (pow_ne_zero 2 z.im_ne_zero)]

lemma contDiffAt_comp_ofComplex (hu : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ) 2 u z) :
    ContDiffAt ℝ 2 (u ∘ ofComplex) z := by
  have h : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 2 ofComplex (z : ℂ) := by
    simpa only [modelWithCornersSelf_restrictScalars] using
      (contMDiffAt_ofComplex z.im_pos).restrictScalars ℝ
  exact contMDiffAt_iff_contDiffAt.mp <| (ofComplex_apply z ▸ hu).comp _ h

/-- **The Laplace–Beltrami operator of the hyperbolic upper half-plane** (LMFDB
`mf.maass.mwf.laplacian`): for the Poincaré metric `(dx² + dy²) / y²`, the Laplace–Beltrami operator
`Δ = div ∘ grad` of a function `u` on `ℍ` that is `C²` at `z = x + iy` is `y²` times Mathlib's flat
Laplacian `∂²/∂x² + ∂²/∂y²` of `u`, read on `ℂ` through `ofComplex`. -/
lemma laplaceBeltrami_eq_im_sq_mul_laplacian (hu : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ) 2 u z) :
    laplaceBeltrami 𝓘(ℝ, ℂ) u z = z.im ^ 2 * Δ (u ∘ ofComplex) z := by
  have h : (fun w : ℍ ↦ (u ∘ ofComplex) w) = u := funext fun w ↦ congrArg u (ofComplex_apply w)
  rw [← laplaceBeltrami_comp_coe (contDiffAt_comp_ofComplex hu), h]

/-- **The Laplace–Beltrami operator of the hyperbolic upper half-plane in coordinates** (LMFDB
`mf.maass.mwf.laplacian`): for the Poincaré metric, `Δ = y² (∂²/∂x² + ∂²/∂y²)` on functions on `ℍ`
that are `C²` at `z = x + iy`, with `Δ = div ∘ grad`, the knowl's operator without the minus
sign. -/
lemma laplaceBeltrami_eq_im_sq_mul (hu : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ) 2 u z) :
    laplaceBeltrami 𝓘(ℝ, ℂ) u z = z.im ^ 2 *
        (fderiv ℝ (fun w ↦ fderiv ℝ (u ∘ ofComplex) w 1) z 1 +
          fderiv ℝ (fun w ↦ fderiv ℝ (u ∘ ofComplex) w Complex.I) z Complex.I) := by
  rw [laplaceBeltrami_eq_im_sq_mul_laplacian hu,
    Complex.laplacian_eq_fderiv_add_fderiv (contDiffAt_comp_ofComplex hu)]

/-- **The Laplace–Beltrami operator of the hyperbolic upper half-plane with the knowl's sign**
(LMFDB `mf.maass.mwf.laplacian`): the nonnegative Laplace–Beltrami operator `-div ∘ grad` of the
Poincaré metric is `-y² (∂²/∂x² + ∂²/∂y²)` on functions on `ℍ` that are `C²` at `z = x + iy`. -/
lemma neg_laplaceBeltrami_eq_neg_im_sq_mul (hu : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ) 2 u z) :
    -laplaceBeltrami 𝓘(ℝ, ℂ) u z = -z.im ^ 2 *
        (fderiv ℝ (fun w ↦ fderiv ℝ (u ∘ ofComplex) w 1) z 1 +
          fderiv ℝ (fun w ↦ fderiv ℝ (u ∘ ofComplex) w Complex.I) z Complex.I) := by
  rw [laplaceBeltrami_eq_im_sq_mul hu, neg_mul]

/-- **The hyperbolic Laplacian is the Laplace–Beltrami operator of the Poincaré metric** (LMFDB
`mf.maass.mwf.laplacian`): for a complex-valued function `f` that is `C²` at a point `z` of `ℍ`, the
coordinate formula `y² (∂²/∂x² + ∂²/∂y²) f` of `UpperHalfPlane.hyperbolicLaplacian` is the
Laplace–Beltrami operator `Δ = div ∘ grad` of the Poincaré metric applied to the real and imaginary
parts of `f`. -/
lemma hyperbolicLaplacian_eq_laplaceBeltrami {f : ℂ → ℂ} (hf : ContDiffAt ℝ 2 f z) :
    hyperbolicLaplacian f z = laplaceBeltrami 𝓘(ℝ, ℂ) (fun w : ℍ ↦ (f w).re) z +
      laplaceBeltrami 𝓘(ℝ, ℂ) (fun w : ℍ ↦ (f w).im) z * Complex.I := by
  have hre : ContDiffAt ℝ 2 (fun w ↦ (f w).re) z := Complex.reCLM.contDiff.contDiffAt.comp _ hf
  have him : ContDiffAt ℝ 2 (fun w ↦ (f w).im) z := Complex.imCLM.contDiff.contDiffAt.comp _ hf
  have hΔre : Δ (fun w ↦ (f w).re) z = (Δ f z).re := hf.laplacian_CLM_comp_left (l := Complex.reCLM)
  have hΔim : Δ (fun w ↦ (f w).im) z = (Δ f z).im := hf.laplacian_CLM_comp_left (l := Complex.imCLM)
  rw [laplaceBeltrami_comp_coe hre, laplaceBeltrami_comp_coe him, hΔre, hΔim, hyperbolicLaplacian,
    ← Complex.laplacian_eq_fderiv_add_fderiv hf]
  apply Complex.ext <;> simp <;> ring1

end UpperHalfPlane
