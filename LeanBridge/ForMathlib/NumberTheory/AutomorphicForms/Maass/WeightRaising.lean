import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Maass.HolomorphicSlashConvention
import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Maass.WeightSpace
import LeanBridge.ForMathlib.NumberTheory.ModularForms.Multiplier.DerivativeLaw
import LeanBridge.ForMathlib.NumberTheory.ModularForms.Multiplier.PoincareSpanCuspForm

/-!
# Maass forms from cusp forms, and two Maass forms whose sum is not one

Let `f` be a cusp form of weight `k ≥ 0` and multiplier system `v` on a subgroup `𝒢` of finite index
in `SL(2, ℤ)`. Two Maass forms with the multiplier `v` on `𝒢` come from it, both with the eigenvalue
`(k/2)(1 - k/2)`:

* `y^(k/2) f`, of weight `k`;
* `y^(k/2 + 1) (f' + k f / (2iy))`, of weight `k + 2`: the raising of the first one, which is given
  by the Maass–Shimura derivative (`ModularForm.maassShimura`). It is bounded, hence
  square-integrable, by Cauchy's estimate for `f'(z)` on the disc of radius `y/2` around `z`.

So if `g` is a cusp form of weight `k + 2` with the same multiplier, then `y^(k/2 + 1) g` and the
raising of `y^(k/2) f` are Maass forms of the same weight and multiplier on the same group with
different eigenvalues, and their sum is not a Maass form. The LMFDB's sentence that the "modular
forms of the same weight and multiplier system that are defined over the same group form a
`ℂ`-vector space" (LMFDB `mf`) therefore fails for Maass forms already for `SL(2, ℤ)` with the
trivial multiplier. The first weight that this construction gives is `18`, from `f = Δ E₄` of weight
`16` and `g = Δ E₆` of weight `18`.

## Main results

* `UpperHalfPlane.isMaassFormOfWeight_of_norm_le`: on a subgroup of finite index in `SL(2, ℤ)`, the
  square-integrability of a Maass form follows if it is bounded.
* `UpperHalfPlane.isMaassFormOfWeight_im_rpow_mul`: `y^(k/2) f` is a Maass form of weight `k` for
  every cusp form `f` of weight `k`.
* `UpperHalfPlane.isMaassFormOfWeight_im_rpow_mul_maassShimura`: its raising is a Maass form of
  weight `k + 2` with the same eigenvalue.
* `UpperHalfPlane.maassShimura_ne_zero`: the raising is not `0` if `f ≠ 0` and `k ≠ 0`.
* `UpperHalfPlane.submodule_coe_ne_iUnion_maassSpaceOfWeight` (LMFDB `mf`): if `SL(2, ℤ)` has
  nonzero cusp forms of weights `k > 0` and `k + 2`, then its Maass forms of weight `k + 2` do not
  form a vector space.
* `UpperHalfPlane.submodule_coe_ne_iUnion_maassSpaceOfWeight_eighteen` (LMFDB `mf`): the Maass forms
  of weight `18` on `SL(2, ℤ)` do not form a vector space.
-/

open Matrix hiding zpow_neg

open MeasureTheory Metric ModularForm SpecialLinearGroup

open scoped ContDiff Manifold MatrixGroups

namespace UpperHalfPlane

variable {𝒢 : Subgroup (GL (Fin 2) ℝ)} {k : ℤ} {v : 𝒢 →* Circle} {μ : 𝒢 → Circle} {f : ℍ → ℂ}
  {g : ℂ → ℂ} {eigenvalue w : ℂ} {C t : ℝ}

/-- **Bounded solutions are Maass forms**: let `𝒢` be a subgroup of finite index in `SL(2, ℤ)`. A
smooth function on `ℍ` that satisfies the transformation law of weight `t ∈ ℝ` and multiplier `μ` on
`𝒢`, and the equation `(Δ_t + λ) g = 0`, is a Maass form if it is bounded: it is square-integrable,
since `𝒢 \ ℍ` has finite volume. -/
lemma isMaassFormOfWeight_of_norm_le [𝒢.IsArithmetic] (h𝒢 : 𝒢 ≤ 𝒮ℒ)
    (hg : ContDiffOn ℝ ∞ g {z | 0 < z.im}) (hC : ∀ z : ℍ, ‖g z‖ ≤ C)
    (hμ : ∀ (γ : 𝒢) (z : ℍ), maassSlash t g γ z = μ γ * g z)
    (h : ∀ z : ℂ, 0 < z.im → maassLaplacian t g z + eigenvalue * g z = 0) :
    IsMaassFormOfWeight 𝒢 t g eigenvalue μ := by
  refine ⟨hg, ?_, hμ, h⟩
  rw [← Subgroup.map_comap_eq_self h𝒢]
  refine ⟨_, isFundamentalDomain_map_mk_iff.mpr <|
    ModularGroup.isFundamentalDomain_iUnion_out_inv_smul_fdo_withCenter _,
    Measure.integrableOn_of_bounded (M := C ^ 2)
      (ModularGroup.volume_iUnion_out_inv_smul_fdo_lt_top _).ne
      ((continuous_comp_coe hg).norm.pow 2).aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)⟩
  rw [norm_pow, norm_norm]
  exact pow_le_pow_left₀ (norm_nonneg _) (hC z) 2

lemma maassSlash_im_rpow_mul_of_slash_eq (h𝒢 : 𝒢 ≤ 𝒮ℒ) (ht : (k : ℝ) = t) (γ : 𝒢) (z : ℍ)
    (hf : f ∣[k] (γ : GL (Fin 2) ℝ) = (v γ : ℂ) • f) :
    maassSlash t (fun u ↦ ((u.im ^ (t / 2) : ℝ) : ℂ) * f (ofComplex u)) γ z =
      v γ * (((z : ℂ).im ^ (t / 2) : ℝ) * f (ofComplex z)) := by
  rcases ht with rfl
  rcases γ with ⟨_, hγ⟩
  rcases h𝒢 hγ with ⟨δ, rfl⟩
  refine maassSlash_im_rpow_mul ?_
  have h1 : (f ∣[k] mapGL ℝ δ) z = v ⟨_, hγ⟩ * f z := congrFun hf z
  rw [slash_apply_of_det_eq_one (by simp), zpow_neg, ← div_eq_mul_inv,
    div_eq_iff (zpow_ne_zero _ (denom_ne_zero _ z)), mul_right_comm] at h1
  rw [ofComplex_apply, ofComplex_apply, Complex.ofReal_intCast, Complex.cpow_intCast]
  exact h1

/-- **Cusp forms as Maass forms**: if `f` is a cusp form of weight `k ∈ ℤ` and multiplier system `v`
on a subgroup `𝒢` of finite index in `SL(2, ℤ)`, then `y^(k/2) f` is a Maass form of weight `k`,
multiplier `v` and eigenvalue `(k/2)(1 - k/2)` on `𝒢`. Cuspidality enters through the bound
`|f(z)| ≤ C y^(-k/2)`, which is Mathlib's `CuspFormClass.exists_bound` for the trivial
multiplier. -/
lemma isMaassFormOfWeight_im_rpow_mul [𝒢.IsArithmetic] [𝒢.HasDetOne] (h𝒢 : 𝒢 ≤ 𝒮ℒ)
    (hf : f ∈ multiplierSpace k v) (hC : ∀ z : ℍ, ‖f z‖ ≤ C / z.im ^ (k / 2 : ℝ)) :
    IsMaassFormOfWeight 𝒢 k (fun u ↦ ((u.im ^ (k / 2 : ℝ) : ℝ) : ℂ) * f (ofComplex u))
      (k / 2 * (1 - k / 2)) v := by
  have hF : DifferentiableOn ℂ (f ∘ ofComplex) {z | 0 < z.im} := mdifferentiable_iff.mp hf.1
  refine isMaassFormOfWeight_of_norm_le (C := C) h𝒢 (contDiffOn_im_rpow_mul _ hF) (fun z ↦ ?_)
    (fun γ z ↦ maassSlash_im_rpow_mul_of_slash_eq h𝒢 rfl γ z (hf.2.1 γ)) fun z hz ↦ ?_
  · rw [ofComplex_apply, norm_mul, Complex.norm_real, coe_im,
      Real.norm_of_nonneg (Real.rpow_nonneg z.im_pos.le _), mul_comm]
    exact (le_div_iff₀ (Real.rpow_pos_of_pos z.im_pos _)).mp (hC z)
  · refine (congrArg (· + _) (maassLaplacian_im_rpow_mul (k : ℝ) hF hz)).trans ?_
    rw [Function.comp_apply, Complex.ofReal_intCast]
    ring1

lemma norm_derivOfComplex_le (hf : MDiff f) (ht : 0 ≤ t) (hC : ∀ z : ℍ, ‖f z‖ ≤ C / z.im ^ t)
    (z : ℍ) : ‖derivOfComplex f z‖ ≤ C / (z.im / 2) ^ (t + 1) := by
  have hz : 0 < z.im / 2 := half_pos z.im_pos
  have hC0 : 0 ≤ C := by
    simpa [div_mul_cancel₀ _ (Real.rpow_pos_of_pos z.im_pos t).ne'] using
      mul_nonneg ((norm_nonneg _).trans (hC z)) (Real.rpow_nonneg z.im_pos.le t)
  have him {u : ℂ} (hu : u ∈ closedBall (z : ℂ) (z.im / 2)) : z.im / 2 ≤ u.im := by
    have h1 : |(u - z).im| ≤ z.im / 2 :=
      (Complex.abs_im_le_norm _).trans (mem_closedBall_iff_norm.mp hu)
    rw [Complex.sub_im, coe_im, abs_le] at h1
    linarith
  rw [Real.rpow_add_one hz.ne', ← div_div]
  refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hz
    ((mdifferentiable_iff.mp hf).diffContOnCl_ball fun u hu ↦ hz.trans_le (him hu)) fun u hu ↦ ?_
  have hu1 : z.im / 2 ≤ u.im := him (sphere_subset_closedBall hu)
  rw [Function.comp_apply, ofComplex_apply_of_im_pos (hz.trans_le hu1)]
  exact (hC _).trans <| div_le_div_of_nonneg_left hC0 (Real.rpow_pos_of_pos hz _) <|
    Real.rpow_le_rpow hz.le hu1 ht

lemma im_rpow_mul_maassShimura (hw : 0 < w.im) : ((w.im ^ (t + 1) : ℝ) : ℂ) *
    maassShimura k f (ofComplex w) = ((w.im ^ (t + 1) : ℝ) : ℂ) * deriv (f ∘ ofComplex) w +
      ((w.im ^ t : ℝ) : ℂ) * (k / (2 * Complex.I) * (f ∘ ofComplex) w) := by
  have hy : (w.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hw.ne'
  have h : (⟨w, hw⟩ : ℍ).im = w.im := rfl
  rw [maassShimura, derivOfComplex, ofComplex_apply_of_im_pos hw, Real.rpow_add_one hw.ne',
    Function.comp_apply, ofComplex_apply_of_im_pos hw, h]
  push_cast
  field_simp

/-- **The raising of a cusp form is a Maass form**: if `f` is a cusp form of weight `k ≥ 0` and
multiplier system `v` on a subgroup `𝒢` of finite index in `SL(2, ℤ)`, then
`y^(k/2 + 1) (f' + k f / (2iy))` is a Maass form of weight `k + 2` and multiplier `v` on `𝒢`. It has
the eigenvalue `(k/2)(1 - k/2)` of `y^(k/2) f`, not that of the cusp forms of weight `k + 2`. -/
lemma isMaassFormOfWeight_im_rpow_mul_maassShimura [𝒢.IsArithmetic] [𝒢.HasDetOne] (h𝒢 : 𝒢 ≤ 𝒮ℒ)
    (hf : f ∈ multiplierSpace k v) (hk : 0 ≤ k) (hC : ∀ z : ℍ, ‖f z‖ ≤ C / z.im ^ (k / 2 : ℝ)) :
    IsMaassFormOfWeight 𝒢 (k + 2)
      (fun u ↦ ((u.im ^ (k / 2 + 1 : ℝ) : ℝ) : ℂ) * maassShimura k f (ofComplex u))
      (k / 2 * (1 - k / 2)) v := by
  have hF : DifferentiableOn ℂ (f ∘ ofComplex) {z | 0 < z.im} := mdifferentiable_iff.mp hf.1
  have hF1 : DifferentiableOn ℂ (deriv (f ∘ ofComplex)) {z | 0 < z.im} :=
    hF.deriv isOpen_upperHalfPlaneSet
  have hF2 : DifferentiableOn ℂ (fun u ↦ k / (2 * Complex.I) * (f ∘ ofComplex) u) {z | 0 < z.im} :=
    hF.const_mul _
  have hk0 : (0 : ℝ) ≤ k / 2 := by positivity
  have hk1 : ((k : ℝ) + 2) / 2 = k / 2 + 1 := by ring1
  refine isMaassFormOfWeight_of_norm_le (C := C * 2 ^ ((k : ℝ) / 2 + 1) + k / 2 * C) h𝒢
    (((contDiffOn_im_rpow_mul _ hF1).add (contDiffOn_im_rpow_mul _ hF2)).congr fun u hu ↦
      im_rpow_mul_maassShimura hu) (fun z ↦ ?_) (fun γ z ↦ hk1 ▸
        maassSlash_im_rpow_mul_of_slash_eq h𝒢 (by simp) γ z (maassShimura_slash γ hf)) fun z hz ↦ ?_
  · have hy (s : ℝ) : 0 < z.im ^ s := Real.rpow_pos_of_pos z.im_pos s
    have hk2 : ‖(k : ℂ) / (2 * Complex.I)‖ = k / 2 := by simp [hk]
    rw [im_rpow_mul_maassShimura z.im_pos]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul, Complex.norm_real, coe_im, Real.norm_of_nonneg (hy _).le, mul_comm,
        ← le_div_iff₀ (hy _)]
      refine (norm_derivOfComplex_le hf.1 hk0 hC z).trans_eq ?_
      rw [Real.div_rpow z.im_pos.le zero_le_two, div_div_eq_mul_div]
    · rw [norm_mul, Complex.norm_real, coe_im, Real.norm_of_nonneg (hy _).le, Function.comp_apply,
        ofComplex_apply, norm_mul, mul_left_comm, hk2, mul_comm (z.im ^ _)]
      exact mul_le_mul_of_nonneg_left ((le_div_iff₀ (hy _)).mp (hC z)) hk0
  · have ho : {z : ℂ | 0 < z.im} ∈ nhds z := isOpen_upperHalfPlaneSet.mem_nhds hz
    have h1 : maassLaplacian k (fun u ↦ ((u.im ^ (k / 2 : ℝ) : ℝ) : ℂ) *
        (k / (2 * Complex.I) * (f ∘ ofComplex) u)) z = (k : ℝ) / 2 * ((k : ℝ) / 2 - 1) *
          (((z.im ^ (k / 2 : ℝ) : ℝ) : ℂ) * (k / (2 * Complex.I) * (f ∘ ofComplex) z)) :=
      maassLaplacian_im_rpow_mul (k : ℝ) hF2 hz
    rw [maassLaplacian_congr <| Filter.eventuallyEq_of_mem ho fun u hu ↦
      im_rpow_mul_maassShimura hu, im_rpow_mul_maassShimura hz,
      maassLaplacian_add (contDiffAt_two_of_contDiffOn (contDiffOn_im_rpow_mul _ hF1) hz)
        (contDiffAt_two_of_contDiffOn (contDiffOn_im_rpow_mul _ hF2) hz), ← hk1,
      maassLaplacian_im_rpow_mul _ hF1 hz]
    rw [maassLaplacian, fderiv_im_rpow_mul_one _ (hF2.differentiableAt ho) hz,
      deriv_const_mul _ (hF.differentiableAt ho)] at h1 ⊢
    rw [hk1, Real.rpow_add_one hz.ne']
    push_cast at h1 ⊢
    linear_combination h1 - k * ((z.im ^ (k / 2 : ℝ) : ℝ) : ℂ) * z.im * deriv (f ∘ ofComplex) z *
      mul_inv_cancel₀ Complex.I_ne_zero

/-- **The Maass–Shimura derivative of a nonzero holomorphic function is not zero**, in weight
`k ≠ 0`: if `f' = -k f / (2iy)`, then `f / y` is holomorphic as well as `f`, so `f = 0` by the
Cauchy–Riemann equations. -/
lemma maassShimura_ne_zero (hf : MDiff f) (hk : k ≠ 0) (hf0 : f ≠ 0) : maassShimura k f ≠ 0 := by
  refine fun h ↦ hf0 <| funext fun z ↦ ?_
  have hF : DifferentiableOn ℂ (f ∘ ofComplex) {z | 0 < z.im} := mdifferentiable_iff.mp hf
  have ho : {z : ℂ | 0 < z.im} ∈ nhds (z : ℂ) := isOpen_upperHalfPlaneSet.mem_nhds z.im_pos
  have hG : (fun u ↦ ((u.im ^ (-1 : ℝ) : ℝ) : ℂ) * (f ∘ ofComplex) u) =ᶠ[nhds (z : ℂ)]
      fun u ↦ -(2 * Complex.I / k) * deriv (f ∘ ofComplex) u := by
    filter_upwards [ho] with u hu
    have h1 : maassShimura k f ⟨u, hu⟩ = 0 := congrFun h _
    have h2 : (⟨u, hu⟩ : ℍ).im = u.im := rfl
    have h3 : (u.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu.ne'
    have h4 : (k : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hk
    rw [maassShimura, derivOfComplex, h2] at h1
    rw [Function.comp_apply, ofComplex_apply_of_im_pos hu, Real.rpow_neg_one, Complex.ofReal_inv]
    field_simp at h1 ⊢
    linear_combination h1
  have hG1 : DifferentiableAt ℂ (fun u ↦ ((u.im ^ (-1 : ℝ) : ℝ) : ℂ) * (f ∘ ofComplex) u) z :=
    (((hF.deriv isOpen_upperHalfPlaneSet).differentiableAt ho).const_mul _).congr_of_eventuallyEq hG
  have h1 : fderiv ℝ (fun u ↦ ((u.im ^ (-1 : ℝ) : ℝ) : ℂ) * (f ∘ ofComplex) u) z Complex.I =
      Complex.I * fderiv ℝ (fun u ↦ ((u.im ^ (-1 : ℝ) : ℝ) : ℂ) * (f ∘ ofComplex) u) z 1 := by
    rw [hG1.fderiv_restrictScalars ℝ, ContinuousLinearMap.coe_restrictScalars', ← smul_eq_mul,
      ← map_smul, smul_eq_mul, mul_one]
  rw [fderiv_im_rpow_mul_I _ (hF.differentiableAt ho) z.im_pos,
    fderiv_im_rpow_mul_one _ (hF.differentiableAt ho) z.im_pos] at h1
  have h2 : (((z : ℂ).im ^ (-1 - 1 : ℝ) : ℝ) : ℂ) * (f ∘ ofComplex) z = 0 := by
    push_cast at h1
    linear_combination -h1
  simpa [(Real.rpow_pos_of_pos z.im_pos _).ne'] using h2

lemma im_rpow_mul_ne_zero (hf : f ≠ 0) :
    (fun z : ℍ ↦ (((z : ℂ).im ^ t : ℝ) : ℂ) * f (ofComplex z)) ≠ 0 := by
  rcases Function.ne_iff.mp hf with ⟨z, hz⟩
  refine Function.ne_iff.mpr ⟨z, ?_⟩
  rw [ofComplex_apply]
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos z.im_pos t).ne') hz

/-- **The Maass forms of one weight and multiplier on one group need not form a vector space**
(LMFDB `mf`): if `SL(2, ℤ)` has nonzero cusp forms `F` of weight `k > 0` and `G` of weight `k + 2`,
then no subspace `V` of the functions on `ℍ` consists of the Maass forms of weight `k + 2` and
trivial multiplier on `SL(2, ℤ)` of all eigenvalues. The sum of `y^(k/2 + 1) G`, with eigenvalue
`-(k/2)(k/2 + 1)`, and of the raising of `y^(k/2) F`, with eigenvalue `-(k/2)(k/2 - 1)`, is not a
Maass form. -/
lemma submodule_coe_ne_iUnion_maassSpaceOfWeight {F : CuspForm 𝒮ℒ k} {G : CuspForm 𝒮ℒ (k + 2)}
    (V : Submodule ℂ (ℍ → ℂ)) (hk : 0 < k) (hF : F ≠ 0) (hG : G ≠ 0) :
    (V : Set (ℍ → ℂ)) ≠ ⋃ a, (maassSpaceOfWeight 𝒮ℒ (k + 2) 1 a : Set (ℍ → ℂ)) := by
  intro hV
  have hF1 : ⇑F ∈ multiplierSpace k (1 : 𝒮ℒ →* Circle) :=
    (mem_multiplierCuspSpace_one_iff.mpr ⟨F, rfl⟩).1
  have hG1 : ⇑G ∈ multiplierSpace (k + 2) (1 : 𝒮ℒ →* Circle) :=
    (mem_multiplierCuspSpace_one_iff.mpr ⟨G, rfl⟩).1
  rcases CuspFormClass.exists_bound F with ⟨C, hC⟩
  rcases CuspFormClass.exists_bound G with ⟨C', hC'⟩
  have hF2 : (fun z : ℍ ↦ (((z : ℂ).im ^ (k / 2 + 1 : ℝ) : ℝ) : ℂ) *
      maassShimura k F (ofComplex z)) ∈ maassSpaceOfWeight 𝒮ℒ (k + 2) 1 (k / 2 * (1 - k / 2)) :=
    comp_coe_mem_maassSpaceOfWeight_iff.mpr <|
      isMaassFormOfWeight_im_rpow_mul_maassShimura le_rfl hF1 hk.le hC
  have hG2 : (fun z : ℍ ↦ (((z : ℂ).im ^ ((k + 2) / 2 : ℝ) : ℝ) : ℂ) * G (ofComplex z)) ∈
      maassSpaceOfWeight 𝒮ℒ (k + 2) 1 ((k + 2) / 2 * (1 - (k + 2) / 2)) :=
    comp_coe_mem_maassSpaceOfWeight_iff.mpr <| by
      simpa using isMaassFormOfWeight_im_rpow_mul le_rfl hG1 hC'
  rcases Set.mem_iUnion.mp <| hV.subset <| V.add_mem (hV.superset <| Set.mem_iUnion_of_mem _ hF2)
    (hV.superset <| Set.mem_iUnion_of_mem _ hG2) with ⟨c, hc⟩
  refine add_notMem_maassSpaceOfWeight c hF2 hG2 (im_rpow_mul_ne_zero <|
    maassShimura_ne_zero hF1.1 hk.ne' <| DFunLike.coe_injective.ne hF)
      (im_rpow_mul_ne_zero <| DFunLike.coe_injective.ne hG) (fun h ↦ ?_) hc
  exact hk.ne' (Int.cast_eq_zero.mp (by linear_combination h : (k : ℂ) = 0))

/-- **The Maass forms of weight `18` on `SL(2, ℤ)` do not form a vector space** (LMFDB `mf`), for
the trivial multiplier and all eigenvalues together: the raising of `y⁸ Δ E₄` and `y⁹ Δ E₆` are two
of them, with eigenvalues `-56` and `-72`, and their sum is not a Maass form. -/
lemma submodule_coe_ne_iUnion_maassSpaceOfWeight_eighteen (V : Submodule ℂ (ℍ → ℂ)) :
    (V : Set (ℍ → ℂ)) ≠ ⋃ a, (maassSpaceOfWeight 𝒮ℒ 18 1 a : Set (ℍ → ℂ)) := by
  have h : ((16 : ℤ) : ℝ) + 2 = 18 := by norm_num
  rw [← h]
  exact submodule_coe_ne_iUnion_maassSpaceOfWeight V (by norm_num)
    ((LinearEquiv.map_ne_zero_iff CuspForm.discriminantEquiv.symm).mpr <|
      EisensteinSeries.E_ne_zero (by norm_num : 3 ≤ 4) ⟨2, rfl⟩)
    ((LinearEquiv.map_ne_zero_iff CuspForm.discriminantEquiv.symm).mpr <|
      EisensteinSeries.E_ne_zero (by norm_num : 3 ≤ 6) ⟨3, rfl⟩)

end UpperHalfPlane
