import LeanBridge.ForMathlib.Algebra.Module.ZLattice.Voronoi
import Mathlib.MeasureTheory.Group.GeometryOfNumbers

/-!
# Voronoi's deformation of a lattice

Let `L` be a lattice of full rank in a finite-dimensional real inner product space `E`, with
minimal vectors `S` (`ZLattice.minimalVectors`), and `H ≠ 0` a self-adjoint map with `⟪H x, x⟫ = 0`
for `x ∈ S` and `tr H ≤ 0`. Voronoi deforms `L` along `H`: the lattices `g_t L`, with `g_t` the
square root `√(1 + t H)` of `1 + t H` (`ZLattice.deformation`), have
`‖g_t y‖² = ‖y‖² + t ⟪H y, y⟫`, so the vectors of `S` keep their length. As `t` grows, `1 + t H`
degenerates, since `H` has a negative eigenvalue, and Minkowski's convex body theorem then forces
vectors of `L` below the minimum. At the first `t` where a vector `y ∉ S` reaches the minimum,
`g_t L` has the same minimum as `L`, the minimal vectors `g_t S` and the new minimal vector `g_t y`,
with `⟪H y, y⟫ < 0`, and `det (1 + t H) ≤ exp (t tr H) ≤ 1`. This is the step of Voronoi's
deformation of a lattice into a perfect one (`ZLattice.exists_isPerfect_map`).

## Main definitions

* `ZLattice.deformation`: the map `√(1 + t H)`, diagonal in an orthonormal eigenbasis of `H`.

## Main results

* `ZLattice.repr_deformation`, `ZLattice.det_deformation`: the coordinates and the determinant of
  `ZLattice.deformation`.
* `ZLattice.inner_apply_self_eq_sum`, `ZLattice.mul_norm_sq_le_inner_apply_self`: the quadratic
  form `⟪H y, y⟫` in the eigenbasis of `H`, and its lower bound by the least eigenvalue.
* `ZLattice.norm_deformation_sq`: `‖g_t y‖² = ‖y‖² + t ⟪H y, y⟫` while `1 + t H` is positive
  semidefinite.
* `ZLattice.exists_ne_zero_norm_lt_of_abs_det_lt`: Minkowski's convex body theorem for linear maps
  of small determinant.
* `ZLattice.exists_deformation`: Voronoi's deformation step.
* `ZLattice.ncard_minimalVectors_le_ncard_map`: a linear automorphism sending the minimal vectors
  of `L` to minimal vectors of its image does not lower their number.

## References

* G. Voronoi, *Nouvelles applications des paramètres continus à la théorie des formes
  quadratiques. Premier mémoire*, J. reine angew. Math. 133 (1908).
* J. Martinet, *Perfect lattices in Euclidean spaces*, Springer (2003), §3.4.
-/

open Module MeasureTheory Set Matrix

open scoped InnerProductSpace

namespace ZLattice

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {L : Submodule ℤ E} {H : E →L[ℝ] E} (hH : IsSelfAdjoint H) {t : ℝ}

/-- A linear automorphism `g` sending the minimal vectors of `L` to minimal vectors of `g L` does
not lower their number (LMFDB `lattice.kissing`). -/
lemma ncard_minimalVectors_le_ncard_map {g : E ≃L[ℝ] E}
    (hg : MapsTo g (minimalVectors L) (minimalVectors (L.map (g.toLinearMap.restrictScalars ℤ)))) :
    (minimalVectors L).ncard ≤ (minimalVectors (L.map (g.toLinearMap.restrictScalars ℤ))).ncard :=
  ncard_le_ncard_of_injOn g hg g.injective.injOn finite_minimalVectors

variable (t) in
/-- The **Voronoi deformation** along a self-adjoint map `H` (LMFDB `lattice.perfect`): the map
whose matrix, in an orthonormal basis of eigenvectors of `H` with eigenvalues `μᵢ`, is diagonal
with entries `√(1 + t μᵢ)`. When `1 + t H` is positive, it is a square root of `1 + t H`:
`‖g y‖² = ‖y‖² + t ⟪H y, y⟫` (`ZLattice.norm_deformation_sq`). -/
noncomputable def deformation : E →ₗ[ℝ] E :=
  toLin (hH.isSymmetric.eigenvectorBasis rfl).toBasis (hH.isSymmetric.eigenvectorBasis rfl).toBasis
    (diagonal fun i ↦ √(1 + t * hH.isSymmetric.eigenvalues rfl i))

/-- The coordinates of `ZLattice.deformation` in the eigenbasis of `H`. -/
lemma repr_deformation (y : E) (i : Fin (finrank ℝ E)) : (hH.isSymmetric.eigenvectorBasis rfl).repr
    (deformation hH t y) i = √(1 + t * hH.isSymmetric.eigenvalues rfl i) *
      (hH.isSymmetric.eigenvectorBasis rfl).repr y i := by
  rw [deformation, toLin_apply, ← OrthonormalBasis.coe_toBasis_repr_apply, Basis.repr_sum_self,
    mulVec_diagonal, OrthonormalBasis.coe_toBasis_repr_apply]

/-- The quadratic form `⟪H y, y⟫` of a self-adjoint map `H` in its eigenbasis. -/
lemma inner_apply_self_eq_sum (y : E) : ⟪H y, y⟫_ℝ = ∑ i, hH.isSymmetric.eigenvalues rfl i *
    (hH.isSymmetric.eigenvectorBasis rfl).repr y i ^ 2 := by
  rw [← (hH.isSymmetric.eigenvectorBasis rfl).repr.inner_map_map, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [← ContinuousLinearMap.coe_coe, hH.isSymmetric.eigenvectorBasis_apply_self_apply]
  simp only [RCLike.inner_apply, conj_trivial, RCLike.ofReal_real_eq_id, id_eq]
  ring1

/-- **The Voronoi deformation is a square root of `1 + t H`**: `‖g y‖² = ‖y‖² + t ⟪H y, y⟫` when
`1 + t H` is positive semidefinite. -/
lemma norm_deformation_sq (ht : ∀ i, 0 ≤ 1 + t * hH.isSymmetric.eigenvalues rfl i) (y : E) :
    ‖deformation hH t y‖ ^ 2 = ‖y‖ ^ 2 + t * ⟪H y, y⟫_ℝ := by
  rw [← (hH.isSymmetric.eigenvectorBasis rfl).repr.norm_map, EuclideanSpace.real_norm_sq_eq,
    ← (hH.isSymmetric.eigenvectorBasis rfl).repr.norm_map y, EuclideanSpace.real_norm_sq_eq,
    inner_apply_self_eq_sum hH, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [repr_deformation, mul_pow, Real.sq_sqrt (ht i)]
  ring1

/-- The determinant of the Voronoi deformation is `∏ᵢ √(1 + t μᵢ)`. -/
lemma det_deformation :
    LinearMap.det (deformation hH t) = ∏ i, √(1 + t * hH.isSymmetric.eigenvalues rfl i) := by
  rw [deformation, LinearMap.det_toLin, det_diagonal]

/-- The quadratic form of a self-adjoint map `H` is at least its least eigenvalue times `‖y‖²`. -/
lemma mul_norm_sq_le_inner_apply_self {j : Fin (finrank ℝ E)}
    (hj : ∀ i, hH.isSymmetric.eigenvalues rfl j ≤ hH.isSymmetric.eigenvalues rfl i) (y : E) :
    hH.isSymmetric.eigenvalues rfl j * ‖y‖ ^ 2 ≤ ⟪H y, y⟫_ℝ := by
  rw [inner_apply_self_eq_sum hH, ← (hH.isSymmetric.eigenvectorBasis rfl).repr.norm_map,
    EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hj i) (sq_nonneg _)

variable [DiscreteTopology L] [IsZLattice ℝ L] in
/-- **Minkowski's convex body theorem for small determinants**: for every `r > 0` there is `ε > 0`
such that every linear map `f` with `0 < |det f| < ε` shrinks some nonzero vector of `L` below
`r`, as the ellipsoid `f⁻¹(B(0, r))`, of volume `vol B(0, r) / |det f|`, is large. -/
lemma exists_ne_zero_norm_lt_of_abs_det_lt {r : ℝ} (hr : 0 < r) : ∃ ε > 0, ∀ f : E →ₗ[ℝ] E,
    LinearMap.det f ≠ 0 → |LinearMap.det f| < ε → ∃ y ∈ L, y ≠ 0 ∧ ‖f y‖ < r := by
  borelize E
  let b : Basis (Free.ChooseBasisIndex ℤ L) ℝ E := (Free.chooseBasis ℤ L).ofZLatticeBasis ℝ L
  have hfund : IsAddFundamentalDomain (Submodule.span ℤ (range b)).toAddSubgroup
      (ZSpan.fundamentalDomain b) volume :=
    ZSpan.isAddFundamentalDomain' b volume
  have : Countable (Submodule.span ℤ (range b)).toAddSubgroup :=
    inferInstanceAs (Countable (Submodule.span ℤ (range b)))
  have hF : volume (ZSpan.fundamentalDomain b) ≠ ⊤ :=
    (ZSpan.fundamentalDomain_isBounded b).measure_lt_top.ne
  have hc : 0 < volume.real (ZSpan.fundamentalDomain b) :=
    ENNReal.toReal_pos (ZSpan.measure_fundamentalDomain_ne_zero b) hF
  have hv : 0 < volume.real (Metric.ball (0 : E) r) :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 hr).ne' measure_ball_lt_top.ne
  refine ⟨volume.real (Metric.ball (0 : E) r) /
    (volume.real (ZSpan.fundamentalDomain b) * 2 ^ finrank ℝ E), by positivity, fun f hf hfε ↦ ?_⟩
  have hdet : 0 < |LinearMap.det f| := abs_pos.mpr hf
  have hlt : volume (ZSpan.fundamentalDomain b) * 2 ^ finrank ℝ E <
      volume (f ⁻¹' Metric.ball (0 : E) r) := by
    rw [Measure.addHaar_preimage_linearMap volume hf, ← ofReal_measureReal hF,
      ← ofReal_measureReal measure_ball_lt_top.ne, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_pow
      zero_le_two, ← ENNReal.ofReal_mul hc.le, ← ENNReal.ofReal_mul (abs_nonneg _),
      ENNReal.ofReal_lt_ofReal_iff (by positivity), abs_inv, inv_mul_eq_div, lt_div_iff₀ hdet]
    rwa [lt_div_iff₀ (by positivity), mul_comm] at hfε
  rcases exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure hfund
    (fun _ _ ↦ by rwa [mem_preimage, map_neg, mem_ball_zero_iff, norm_neg, ← mem_ball_zero_iff])
    ((convex_ball 0 r).linear_preimage f) hlt with ⟨⟨y, hy⟩, hy0, hyr⟩
  rw [Submodule.mem_toAddSubgroup, Basis.ofZLatticeBasis_span] at hy
  exact ⟨y, hy, fun h ↦ hy0 (Subtype.ext h), mem_ball_zero_iff.mp hyr⟩

variable [DiscreteTopology L] [IsZLattice ℝ L] in
/-- **Voronoi's deformation step** (LMFDB `lattice.perfect`, `lattice.kissing`): let `H ≠ 0` be a
self-adjoint map with `⟪H x, x⟫ = 0` at the minimal vectors `x` of `L` and `tr H ≤ 0`. For some `t`,
the lattice `g L`, `g = √(1 + t H)` (`ZLattice.deformation`), has the same minimum as `L`, the
images of the minimal vectors of `L` are minimal vectors of `g L`, and so is `g y` for some `y ∈ L`
with `⟪H y, y⟫ < 0`; moreover `0 < det g ≤ 1`. As `t` grows, `1 + t H` degenerates (`H` has a
negative eigenvalue), so Minkowski's theorem forces vectors of `L` below the minimum; `t` is the
first time that a vector outside the minimal vectors reaches it, and
`det (1 + t H) ≤ exp (t tr H) ≤ 1`. -/
lemma exists_deformation (hH0 : H ≠ 0) (hS : ∀ x ∈ minimalVectors L, ⟪H x, x⟫_ℝ = 0)
    (htr : LinearMap.trace ℝ E H ≤ 0) : ∃ t, ∃ y ∈ L, ⟪H y, y⟫_ℝ < 0 ∧
      minimum (L.map ((deformation hH t).restrictScalars ℤ)) = minimum L ∧
      MapsTo (deformation hH t) (minimalVectors L)
        (minimalVectors (L.map ((deformation hH t).restrictScalars ℤ))) ∧
      deformation hH t y ∈ minimalVectors (L.map ((deformation hH t).restrictScalars ℤ)) ∧
      0 < LinearMap.det (deformation hH t) ∧ LinearMap.det (deformation hH t) ≤ 1 := by
  have : Nontrivial E := by
    rcases DFunLike.ne_iff.mp hH0 with ⟨x, hx⟩
    exact nontrivial_of_ne x 0 fun h ↦ hx (by simp [h])
  have hL : L ≠ ⊥ := ne_bot_of_isZLattice
  have hm : 0 < minimum L := minimum_pos hL
  have hSne : (minimalVectors L).Nonempty := nonempty_minimalVectors hL
  have hne : (Finset.univ : Finset (Fin (finrank ℝ E))).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, finrank_pos⟩⟩
  rcases Finset.univ.exists_min_image (hH.isSymmetric.eigenvalues rfl) hne with ⟨j, -, hj⟩
  have hj' (i : Fin (finrank ℝ E)) :
      hH.isSymmetric.eigenvalues rfl j ≤ hH.isSymmetric.eigenvalues rfl i :=
    hj i (Finset.mem_univ i)
  have hsum : ∑ i, hH.isSymmetric.eigenvalues rfl i ≤ 0 := by
    rwa [hH.isSymmetric.trace_eq_sum_eigenvalues rfl] at htr
  have hμj : hH.isSymmetric.eigenvalues rfl j < 0 := by
    by_contra! h
    rcases ContinuousLinearMap.exists_eigenvalues_ne_zero hH hH0 with ⟨i, hi⟩
    exact hi ((Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ h.trans (hj' i)).mp
      (hsum.antisymm (Finset.sum_nonneg fun i _ ↦ h.trans (hj' i))) i (Finset.mem_univ i))
  have htc : 0 < -(hH.isSymmetric.eigenvalues rfl j)⁻¹ := neg_pos.mpr (inv_lt_zero.mpr hμj)
  have hpos {t : ℝ} (ht : 0 ≤ t) (htc : t < -(hH.isSymmetric.eigenvalues rfl j)⁻¹)
      (i : Fin (finrank ℝ E)) : 0 < 1 + t * hH.isSymmetric.eigenvalues rfl i := by
    have h1 : -(hH.isSymmetric.eigenvalues rfl j)⁻¹ * hH.isSymmetric.eigenvalues rfl j <
        t * hH.isSymmetric.eigenvalues rfl j :=
      mul_lt_mul_of_neg_right htc hμj
    rw [neg_mul, inv_mul_cancel₀ hμj.ne] at h1
    nlinarith [mul_le_mul_of_nonneg_left (hj' i) ht]
  have hdpos {t : ℝ} (ht : 0 ≤ t) (htc : t < -(hH.isSymmetric.eigenvalues rfl j)⁻¹) :
      0 < LinearMap.det (deformation hH t) := by
    rw [det_deformation]
    exact Finset.prod_pos fun i _ ↦ Real.sqrt_pos.mpr (hpos ht htc i)
  rcases exists_ne_zero_norm_lt_of_abs_det_lt (L := L) hm with ⟨ε, hε, hmink⟩
  have hzero :
      ∏ i, √(1 + -(hH.isSymmetric.eigenvalues rfl j)⁻¹ * hH.isSymmetric.eigenvalues rfl i) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ j) (by
      rw [neg_mul, inv_mul_cancel₀ hμj.ne, add_neg_cancel, Real.sqrt_zero])
  have hcont : Continuous fun t : ℝ ↦ ∏ i, √(1 + t * hH.isSymmetric.eigenvalues rfl i) :=
    continuous_finsetProd _ fun _ _ ↦
      (continuous_const.add (continuous_id.mul continuous_const)).sqrt
  rcases (((hcont.tendsto _).mono_left nhdsWithin_le_nhds).eventually
    (gt_mem_nhds (hzero.trans_lt hε))).and (Ioo_mem_nhdsLT htc) |>.exists with
    ⟨t₁, ht₁ε, ht₁0, ht₁c⟩
  rcases hmink _ (hdpos ht₁0.le ht₁c).ne'
    (by rwa [abs_of_pos (hdpos ht₁0.le ht₁c), det_deformation]) with ⟨y₀, hy₀, hy₀0, hy₀m⟩
  have hsq₁ (y : E) : ‖deformation hH t₁ y‖ ^ 2 = ‖y‖ ^ 2 + t₁ * ⟪H y, y⟫_ℝ :=
    norm_deformation_sq hH (fun i ↦ (hpos ht₁0.le ht₁c i).le) y
  have hlt (y : E) (hy : y ∈ L) (hy0 : y ≠ 0) (hyS : y ∉ minimalVectors L) : minimum L < ‖y‖ :=
    (minimum_le_norm hy hy0).lt_of_ne fun h ↦ hyS ⟨hy, hy0, h.symm⟩
  let C : Set E := {y | y ∈ L ∧ y ≠ 0 ∧ y ∉ minimalVectors L ∧ ‖deformation hH t₁ y‖ ≤ minimum L}
  have hC (y : E) (hy : y ∈ C) : ‖deformation hH t₁ y‖ ^ 2 ≤ minimum L ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hy.2.2.2 2
  have hneg (y : E) (hy : y ∈ C) : ⟪H y, y⟫_ℝ < 0 := by
    by_contra! h
    nlinarith [hsq₁ y, hC y hy, mul_nonneg ht₁0.le h, hlt y hy.1 hy.2.1 hy.2.2.1]
  have hCfin : C.Finite := by
    have hc : 0 < 1 + t₁ * hH.isSymmetric.eigenvalues rfl j := hpos ht₁0.le ht₁c j
    refine (finite_inter_closedBall
      (√(minimum L ^ 2 / (1 + t₁ * hH.isSymmetric.eigenvalues rfl j)))).subset fun y hy ↦
        ⟨mem_closedBall_zero_iff.mpr ((abs_norm y).symm.trans_le (Real.abs_le_sqrt ?_)), hy.1⟩
    rw [le_div_iff₀ hc]
    nlinarith [hsq₁ y, hC y hy,
      mul_le_mul_of_nonneg_left (mul_norm_sq_le_inner_apply_self hH hj' y) ht₁0.le]
  have hy₀C : y₀ ∈ C := by
    refine ⟨hy₀, hy₀0, fun hS₀ ↦ ?_, hy₀m.le⟩
    have h1 : ‖deformation hH t₁ y₀‖ ^ 2 = ‖y₀‖ ^ 2 + t₁ * ⟪H y₀, y₀⟫_ℝ := hsq₁ y₀
    rw [hS y₀ hS₀, mul_zero, add_zero, hS₀.2.2] at h1
    nlinarith [pow_lt_pow_left₀ hy₀m (norm_nonneg _) two_ne_zero]
  rcases C.exists_min_image (fun y ↦ (‖y‖ ^ 2 - minimum L ^ 2) / -⟪H y, y⟫_ℝ) hCfin ⟨y₀, hy₀C⟩
    with ⟨y, hyC, hymin⟩
  have hHy : 0 < -⟪H y, y⟫_ℝ := neg_pos.mpr (hneg y hyC)
  have hmy : minimum L < ‖y‖ := hlt y hyC.1 hyC.2.1 hyC.2.2.1
  set τ : ℝ := (‖y‖ ^ 2 - minimum L ^ 2) / -⟪H y, y⟫_ℝ with hτ
  have hτH : τ * -⟪H y, y⟫_ℝ = ‖y‖ ^ 2 - minimum L ^ 2 := div_mul_cancel₀ _ hHy.ne'
  have hτ0 : 0 < τ := div_pos (by nlinarith) hHy
  have hτ1 : τ ≤ t₁ := by
    rw [hτ, div_le_iff₀ hHy]
    nlinarith [hsq₁ y, hC y hyC]
  have hτc : τ < -(hH.isSymmetric.eigenvalues rfl j)⁻¹ := hτ1.trans_lt ht₁c
  have hsq (z : E) : ‖deformation hH τ z‖ ^ 2 = ‖z‖ ^ 2 + τ * ⟪H z, z⟫_ℝ :=
    norm_deformation_sq hH (fun i ↦ (hpos hτ0.le hτc i).le) z
  have hlow (z : E) (hz : z ∈ L) (hz0 : z ≠ 0) : minimum L ^ 2 ≤ ‖z‖ ^ 2 + τ * ⟪H z, z⟫_ℝ := by
    by_cases hzS : z ∈ minimalVectors L
    · rw [hS z hzS, mul_zero, add_zero, hzS.2.2]
    have hmz : minimum L < ‖z‖ := hlt z hz hz0 hzS
    rcases le_or_gt 0 ⟪H z, z⟫_ℝ with h | h
    · nlinarith [mul_nonneg hτ0.le h]
    by_cases hzC : ‖deformation hH t₁ z‖ ≤ minimum L
    · have h1 : τ ≤ (‖z‖ ^ 2 - minimum L ^ 2) / -⟪H z, z⟫_ℝ := hymin z ⟨hz, hz0, hzS, hzC⟩
      have h2 : (‖z‖ ^ 2 - minimum L ^ 2) / -⟪H z, z⟫_ℝ * -⟪H z, z⟫_ℝ = ‖z‖ ^ 2 - minimum L ^ 2 :=
        div_mul_cancel₀ _ (neg_pos.mpr h).ne'
      nlinarith [mul_le_mul_of_nonneg_right h1 (neg_pos.mpr h).le]
    · nlinarith [hsq₁ z, pow_lt_pow_left₀ (not_le.mp hzC) hm.le two_ne_zero,
        mul_le_mul_of_nonpos_right hτ1 h.le]
  have hnorm (z : E) (hz : z ∈ L) (hz0 : z ≠ 0) : minimum L ≤ ‖deformation hH τ z‖ :=
    (sq_le_sq₀ hm.le (norm_nonneg _)).mp ((hlow z hz hz0).trans_eq (hsq z).symm)
  have hSg (x : E) (hx : x ∈ minimalVectors L) : ‖deformation hH τ x‖ = minimum L := by
    refine (pow_left_inj₀ (norm_nonneg _) hm.le two_ne_zero).mp ?_
    rw [hsq, hS x hx, mul_zero, add_zero, hx.2.2]
  have hgy : ‖deformation hH τ y‖ = minimum L :=
    (pow_left_inj₀ (norm_nonneg _) hm.le two_ne_zero).mp ((hsq y).trans (by linarith))
  have hmin : minimum (L.map ((deformation hH τ).restrictScalars ℤ)) = minimum L := by
    refine le_antisymm ?_ ?_
    · rcases hSne with ⟨x, hx⟩
      exact (minimum_le_norm (Submodule.mem_map_of_mem hx.1)
        (norm_ne_zero_iff.mp ((hSg x hx).trans_ne hm.ne'))).trans_eq (hSg x hx)
    · rcases L.ne_bot_iff.mp hL with ⟨x, hx, hx0⟩
      refine le_csInf ⟨_, deformation hH τ x, ⟨Submodule.mem_map_of_mem hx, norm_ne_zero_iff.mp
        (hm.trans_le (hnorm x hx hx0)).ne'⟩, rfl⟩ ?_
      rintro _ ⟨_, ⟨⟨z, hz, rfl⟩, hz0⟩, rfl⟩
      exact hnorm z hz fun h ↦ hz0 (by simp [h])
  have hdet : LinearMap.det (deformation hH τ) ≤ 1 := by
    refine (sq_le_one_iff₀ (hdpos hτ0.le hτc).le).mp ?_
    rw [det_deformation, ← Finset.prod_pow]
    refine (Finset.prod_le_prod₀ (g := fun i ↦ Real.exp (τ * hH.isSymmetric.eigenvalues rfl i))
      (fun _ _ ↦ sq_nonneg _) fun i _ ↦ ?_).trans ?_
    · rw [Real.sq_sqrt (hpos hτ0.le hτc i).le]
      linarith [Real.add_one_le_exp (τ * hH.isSymmetric.eigenvalues rfl i)]
    · rw [← Real.exp_sum, ← Finset.mul_sum, Real.exp_le_one_iff]
      exact mul_nonpos_of_nonneg_of_nonpos hτ0.le hsum
  have hmem (x : E) (hx : x ∈ L) (hgx : ‖deformation hH τ x‖ = minimum L) :
      deformation hH τ x ∈ minimalVectors (L.map ((deformation hH τ).restrictScalars ℤ)) :=
    ⟨Submodule.mem_map_of_mem hx, norm_ne_zero_iff.mp (hgx.trans_ne hm.ne'), hgx.trans hmin.symm⟩
  exact ⟨τ, y, hyC.1, hneg y hyC, hmin, fun x hx ↦ hmem x hx.1 (hSg x hx), hmem y hyC.1 hgy,
    hdpos hτ0.le hτc, hdet⟩

end ZLattice
