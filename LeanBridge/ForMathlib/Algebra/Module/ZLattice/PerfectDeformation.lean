import LeanBridge.ForMathlib.Algebra.Module.ZLattice.VoronoiDeformation

/-!
# Deforming a lattice into a perfect one

A lattice `L` of full rank in `ℝⁿ` is perfect (LMFDB `lattice.perfect`, `ZLattice.IsPerfect`) when
the matrices `x xᵀ` of its minimal vectors `x` span the symmetric matrices. Voronoi deforms every
lattice into a perfect one without shortening its minimal vectors: if `L` is not perfect, a linear
form vanishing at the `x xᵀ` but not on all symmetric matrices is `A ↦ tr (H A)` for a self-adjoint
`H ≠ 0` with `⟪H x, x⟫ = 0` at the minimal vectors, and `ZLattice.exists_deformation` gives a
lattice `g L`, `|det g| ≤ 1`, with the same minimum, whose minimal vectors include the `g x` and a
new vector `g y` with `⟪H y, y⟫ < 0`, so that the span of the matrices `x xᵀ` grows. After at most
`n²` steps the lattice is perfect. Its packing density is at least that of `L`, and it has at least
as many minimal vectors.

## Main results

* `ZLattice.finrank_span_vecMulVec_lt`: the span of the matrices `x xᵀ` grows under a linear
  automorphism that adds a new vector outside it.
* `ZLattice.exists_finrank_span_lt`: one step of the deformation of a lattice which is not perfect.
* `ZLattice.exists_isPerfect_map`: every lattice of full rank in `ℝⁿ` has a perfect image `g L`,
  `|det g| ≤ 1`, with the same minimum, the minimal vectors of `L` going to minimal vectors of
  `g L`.
* `ZLattice.packingDensity_le_packingDensity_map`: such a deformation does not lower the packing
  density.

## References

* G. Voronoi, *Nouvelles applications des paramètres continus à la théorie des formes
  quadratiques. Premier mémoire*, J. reine angew. Math. 133 (1908).
* J. Martinet, *Perfect lattices in Euclidean spaces*, Springer (2003), §3.4.
-/

open Module MeasureTheory Set Matrix Submodule

open scoped InnerProductSpace

namespace ZLattice

variable {ι : Type*} [Fintype ι] {L : Submodule ℤ (EuclideanSpace ℝ ι)} [DiscreteTopology L]
  [IsZLattice ℝ L]

/-- The matrices `x xᵀ` of the images of a set of vectors under a linear automorphism span a space
of larger dimension than those of the set, if one of them lies outside. -/
lemma finrank_span_vecMulVec_lt (g : EuclideanSpace ℝ ι ≃ₗ[ℝ] EuclideanSpace ℝ ι)
    {s t : Set (EuclideanSpace ℝ ι)} (hst : MapsTo g s t) {y : EuclideanSpace ℝ ι}
    (hy : vecMulVec y.ofLp y.ofLp ∉ span ℝ ((fun x ↦ vecMulVec x.ofLp x.ofLp) '' s))
    (hgy : g y ∈ t) : finrank ℝ (span ℝ ((fun x ↦ vecMulVec x.ofLp x.ofLp) '' s)) <
      finrank ℝ (span ℝ ((fun x ↦ vecMulVec x.ofLp x.ofLp) '' t)) := by
  classical
  let P : Matrix ι ι ℝ := (toLpLin 2 2).symm g.toLinearMap
  let Q : Matrix ι ι ℝ := (toLpLin 2 2).symm g.symm.toLinearMap
  have hP : toLpLin 2 2 P = g.toLinearMap := LinearEquiv.apply_symm_apply _ _
  have hQP : Q * P = 1 := by
    rw [← toLpLin_symm_comp (q := 2), LinearEquiv.symm_comp, toLpLin_symm_id]
  let T : Matrix ι ι ℝ →ₗ[ℝ] Matrix ι ι ℝ := (LinearMap.mulLeft ℝ P) ∘ₗ LinearMap.mulRight ℝ Pᵀ
  have hT (x : EuclideanSpace ℝ ι) :
      T (vecMulVec x.ofLp x.ofLp) = vecMulVec (g x).ofLp (g x).ofLp := by
    rw [← LinearEquiv.coe_toLinearMap g, ← hP, toLpLin_apply, WithLp.ofLp_toLp,
      LinearMap.comp_apply, LinearMap.mulRight_apply, LinearMap.mulLeft_apply, vecMulVec_mul,
      mul_vecMulVec, vecMul_transpose]
  have hTQ (X : Matrix ι ι ℝ) : Q * T X * Qᵀ = X := by
    rw [LinearMap.comp_apply, LinearMap.mulRight_apply, LinearMap.mulLeft_apply, ← mul_assoc,
      ← mul_assoc, hQP, one_mul, mul_assoc, ← transpose_mul, hQP, transpose_one, mul_one]
  have hTinj : Function.Injective T := fun X _ hXY ↦ by rw [← hTQ X, hXY, hTQ]
  have hle : (span ℝ ((fun x ↦ vecMulVec x.ofLp x.ofLp) '' s)).map T ≤
      span ℝ ((fun x ↦ vecMulVec x.ofLp x.ofLp) '' t) := by
    rw [map_span, span_le]
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    rw [hT]
    exact subset_span ⟨g x, hst hx, rfl⟩
  have hlt : (span ℝ ((fun x ↦ vecMulVec x.ofLp x.ofLp) '' s)).map T <
      span ℝ ((fun x ↦ vecMulVec x.ofLp x.ofLp) '' t) := by
    refine hle.lt_of_ne fun h ↦ hy ?_
    have hTy :
        T (vecMulVec y.ofLp y.ofLp) ∈ (span ℝ ((fun x ↦ vecMulVec x.ofLp x.ofLp) '' s)).map T := by
      rw [h, hT]
      exact subset_span ⟨g y, hgy, rfl⟩
    rcases mem_map.mp hTy with ⟨_, _, hXy⟩
    rwa [← hTinj hXy]
  rw [(equivMapOfInjective T hTinj _).finrank_eq]
  exact finrank_lt_finrank_of_lt hlt

/-- **Voronoi's deformation of a lattice which is not perfect** (LMFDB `lattice.perfect`): if `L`
is not perfect, some linear automorphism `g` with `|det g| ≤ 1` keeps the minimum, sends the
minimal vectors of `L` to minimal vectors of `g L`, and enlarges the span of the matrices `x xᵀ` of
the minimal vectors. A linear form vanishing at the `x xᵀ` but not on all symmetric matrices, of
sign making its value at `1` nonpositive, is `A ↦ tr (H A)` for a self-adjoint `H ≠ 0` with
`⟪H x, x⟫ = 0` at the minimal vectors and `tr H ≤ 0`, so `ZLattice.exists_deformation` applies, and
the new minimal vector `g y` has `⟪H y, y⟫ < 0`. -/
lemma exists_finrank_span_lt (h : ¬IsPerfect L) : ∃ g : EuclideanSpace ℝ ι ≃L[ℝ] EuclideanSpace ℝ ι,
    minimum (L.map (g.toLinearMap.restrictScalars ℤ)) = minimum L ∧
    MapsTo g (minimalVectors L) (minimalVectors (L.map (g.toLinearMap.restrictScalars ℤ))) ∧
    |LinearMap.det g.toLinearMap| ≤ 1 ∧
    finrank ℝ (span ℝ ((fun x ↦ vecMulVec x.ofLp x.ofLp) '' minimalVectors L)) <
      finrank ℝ (span ℝ ((fun x ↦ vecMulVec x.ofLp x.ofLp) ''
        minimalVectors (L.map (g.toLinearMap.restrictScalars ℤ)))) := by
  classical
  rcases not_forall₂.mp h with ⟨A, hA, hAS⟩
  rcases exists_le_ker_of_notMem hAS with ⟨f₀, hf₀A, hf₀⟩
  have hsign : ∃ f : Matrix ι ι ℝ →ₗ[ℝ] ℝ, f A ≠ 0 ∧
      span ℝ ((fun x ↦ vecMulVec x.ofLp x.ofLp) '' minimalVectors L) ≤ LinearMap.ker f ∧
      f 1 ≤ 0 := by
    rcases le_total (f₀ 1) 0 with h1 | h1
    · exact ⟨f₀, hf₀A, hf₀, h1⟩
    refine ⟨-f₀, by rwa [LinearMap.neg_apply, neg_ne_zero], fun _ hv ↦ ?_, by
      rwa [LinearMap.neg_apply, neg_nonpos]⟩
    rw [LinearMap.mem_ker, LinearMap.neg_apply, LinearMap.mem_ker.mp (hf₀ hv), neg_zero]
  rcases hsign with ⟨f, hfA, hf, _⟩
  rcases exists_deformation (isSelfAdjoint_toEuclideanCLM_dualSymmMatrix f)
    (toEuclideanCLM_dualSymmMatrix_ne_zero hA hfA) (fun x hx ↦ by rw
      [inner_toEuclideanCLM_dualSymmMatrix, LinearMap.mem_ker.mp (hf (subset_span ⟨x, hx, rfl⟩))])
    (by rwa [trace_toEuclideanCLM_dualSymmMatrix]) with ⟨_, _, -, hy, hmin, hS, hgy, hdet0, hdet1⟩
  let g : EuclideanSpace ℝ ι ≃L[ℝ] EuclideanSpace ℝ ι :=
    (LinearMap.equivOfDetNeZero _ hdet0.ne').toContinuousLinearEquiv
  refine ⟨g, hmin, hS, (abs_of_pos hdet0).trans_le hdet1,
    finrank_span_vecMulVec_lt g.toLinearEquiv hS (fun hyS ↦ ?_) hgy⟩
  rw [inner_toEuclideanCLM_dualSymmMatrix, LinearMap.mem_ker.mp (hf hyS)] at hy
  exact hy.false

/-- **Every lattice deforms into a perfect one** (LMFDB `lattice.perfect`, `lattice.kissing`,
Voronoi): a lattice `L` of full rank in `ℝⁿ` has a perfect image `g L` under a linear automorphism
`g` with `|det g| ≤ 1`, with the same minimum, the minimal vectors of `L` going to minimal vectors
of `g L`. Iterate `ZLattice.exists_finrank_span_lt`, which enlarges the span of the matrices `x xᵀ`
of the minimal vectors. -/
lemma exists_isPerfect_map : ∃ g : EuclideanSpace ℝ ι ≃L[ℝ] EuclideanSpace ℝ ι,
    IsPerfect (L.map (g.toLinearMap.restrictScalars ℤ)) ∧
    minimum (L.map (g.toLinearMap.restrictScalars ℤ)) = minimum L ∧
    MapsTo g (minimalVectors L) (minimalVectors (L.map (g.toLinearMap.restrictScalars ℤ))) ∧
    |LinearMap.det g.toLinearMap| ≤ 1 := by
  induction hk : finrank ℝ (Matrix ι ι ℝ) -
      finrank ℝ (span ℝ ((fun x ↦ vecMulVec x.ofLp x.ofLp) '' minimalVectors L))
      using Nat.strong_induction_on generalizing L with
  | _ k ih =>
  have hid : L.map ((ContinuousLinearEquiv.refl ℝ _).toLinearMap.restrictScalars ℤ) = L := L.map_id
  by_cases hP : IsPerfect L
  · exact ⟨.refl ℝ _, by rwa [hid], by rw [hid], by rw [hid]; exact mapsTo_id _,
      (congrArg abs LinearMap.det_id).trans_le abs_one.le⟩
  rcases exists_finrank_span_lt hP with ⟨g, hmin, hS, hdet, _⟩
  have hM : L.map (g.toLinearMap.restrictScalars ℤ) = ZLattice.comap ℝ L g.symm.toLinearMap :=
    L.map_equiv_eq_comap_symm (g.toLinearEquiv.restrictScalars ℤ)
  have : DiscreteTopology (L.map (g.toLinearMap.restrictScalars ℤ)) := by
    rw [hM]
    infer_instance
  have : IsZLattice ℝ (L.map (g.toLinearMap.restrictScalars ℤ)) := ⟨by
    rw [hM]
    exact IsZLattice.span_top⟩
  have hle : finrank ℝ (span ℝ ((fun x ↦ vecMulVec x.ofLp x.ofLp) ''
      minimalVectors (L.map (g.toLinearMap.restrictScalars ℤ)))) ≤ finrank ℝ (Matrix ι ι ℝ) :=
    Submodule.finrank_le _
  have hk' : finrank ℝ (Matrix ι ι ℝ) - finrank ℝ (span ℝ ((fun x ↦ vecMulVec x.ofLp x.ofLp) ''
      minimalVectors (L.map (g.toLinearMap.restrictScalars ℤ)))) < k := by
    omega
  rcases ih _ hk' (L := L.map (g.toLinearMap.restrictScalars ℤ)) rfl with
    ⟨g', hP', hmin', hS', hdet'⟩
  have hmap : L.map ((g.trans g').toLinearMap.restrictScalars ℤ) =
      (L.map (g.toLinearMap.restrictScalars ℤ)).map (g'.toLinearMap.restrictScalars ℤ) :=
    L.map_comp (g.toLinearMap.restrictScalars ℤ) (g'.toLinearMap.restrictScalars ℤ)
  have hdetc : LinearMap.det (g.trans g').toLinearMap =
      LinearMap.det g'.toLinearMap * LinearMap.det g.toLinearMap :=
    LinearMap.det_comp _ _
  refine ⟨g.trans g', by rwa [hmap], by rw [hmap, hmin', hmin], by rw [hmap]; exact hS'.comp hS, ?_⟩
  rw [hdetc, abs_mul]
  exact (mul_le_mul hdet' hdet (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)

/-- **Voronoi's deformation does not lower the packing density** (LMFDB `lattice.density`): a linear
automorphism `g` with `|det g| ≤ 1` keeping the minimum of `L` does not lower its packing density,
as the covolume of `g L` is `|det g|` times that of `L`. -/
lemma packingDensity_le_packingDensity_map {g : EuclideanSpace ℝ ι ≃L[ℝ] EuclideanSpace ℝ ι}
    (hmin : minimum (L.map (g.toLinearMap.restrictScalars ℤ)) = minimum L)
    (hdet : |LinearMap.det g.toLinearMap| ≤ 1) :
    packingDensity L ≤ packingDensity (L.map (g.toLinearMap.restrictScalars ℤ)) := by
  have hM : L.map (g.toLinearMap.restrictScalars ℤ) = ZLattice.comap ℝ L g.symm.toLinearMap :=
    L.map_equiv_eq_comap_symm (g.toLinearEquiv.restrictScalars ℤ)
  have : DiscreteTopology (L.map (g.toLinearMap.restrictScalars ℤ)) := by
    rw [hM]
    infer_instance
  have : IsZLattice ℝ (L.map (g.toLinearMap.restrictScalars ℤ)) := ⟨by
    rw [hM]
    exact IsZLattice.span_top⟩
  have hcov : covolume (L.map (g.toLinearMap.restrictScalars ℤ)) =
      |LinearMap.det g.toLinearMap| * covolume L :=
    covolume_eq_abs_det_mul rfl
  have hdet0 : 0 < |LinearMap.det g.toLinearMap| :=
    abs_pos.mpr (LinearEquiv.isUnit_det' g.toLinearEquiv).ne_zero
  rw [packingDensity, packingDensity, hmin, hcov]
  exact div_le_div_of_nonneg_left measureReal_nonneg (mul_pos hdet0 (covolume_pos L volume))
    (mul_le_of_le_one_left (covolume_pos L volume).le hdet)

end ZLattice
