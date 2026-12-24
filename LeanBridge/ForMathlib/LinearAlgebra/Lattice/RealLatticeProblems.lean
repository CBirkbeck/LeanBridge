import LeanBridge.ForMathlib.Algebra.Module.ZLattice.PerfectDeformation
import LeanBridge.ForMathlib.Algebra.Module.ZLattice.PerfectFinite
import LeanBridge.ForMathlib.LinearAlgebra.Lattice.KissingNumberValues
import LeanBridge.ForMathlib.LinearAlgebra.Lattice.LatticePackingValues
import LeanBridge.ForMathlib.LinearAlgebra.Lattice.RealLattice
import TauCeti.LinearAlgebra.IntegralLattice.PosDef.Gram

/-!
# The lattice problems over all lattices of `ℝⁿ`

As in the LMFDB, the lattice kissing number problem (LMFDB `lattice.kissing`) and the lattice
packing problem (LMFDB `lattice.density`) of `TauCeti.IntegralLattice.latticeKissingNumber` and
`TauCeti.IntegralLattice.latticePackingDensity` are stated over the positive definite integral
lattices of rank `n`. Classically they are problems over all lattices of full rank in `ℝⁿ`:
`EuclideanSpace.latticeKissingNumber n` is the largest number of minimal vectors of such a lattice,
and `EuclideanSpace.latticePackingDensity n` its largest packing density. The two agree (Voronoi).
A lattice of `ℝⁿ` deforms into a perfect one with the same minimum, at least as many minimal vectors
and at least the same packing density (`ZLattice.exists_isPerfect_map`); a perfect lattice is
arithmetic (`ZLattice.IsPerfect.isArithmetic`), and an arithmetic lattice is the image of a positive
definite integral lattice of rank `n` under a map carrying its integral form to a multiple of the
inner product (`LeanBridge.IntegralLattice.exists_range_eq_of_isArithmetic`), with the same kissing
number and density. Conversely, a positive definite integral lattice of rank `n` has such a
realization in `ℝⁿ`. Since the perfect lattices of `ℝⁿ` fall into finitely many similarity classes,
both suprema over `ℝⁿ` are attained by perfect lattices.

## Main definitions

* `EuclideanSpace.latticeKissingNumber` (LMFDB `lattice.kissing`): the lattice kissing number of
  `ℝⁿ`.
* `EuclideanSpace.latticePackingDensity` (LMFDB `lattice.density`): the lattice packing density of
  `ℝⁿ`.

## Main results

* `LeanBridge.IntegralLattice.injective_of_mul_inner_eq`,
  `LeanBridge.IntegralLattice.norm_eq_sqrt_iff`, `LeanBridge.IntegralLattice.minimum_range`,
  `LeanBridge.IntegralLattice.minimalVectors_range_eq_image`,
  `LeanBridge.IntegralLattice.ncard_minimalVectors_range` and
  `LeanBridge.IntegralLattice.density_eq_packingDensity_range`: a map carrying the integral form of
  a positive definite lattice to `c > 0` times the inner product is injective, and its image has
  minimum `√(min L / c)`, the images of the minimal vectors as minimal vectors, the kissing number
  of the lattice and, of full rank in `ℝⁿ`, its density as packing density.
* `LeanBridge.IntegralLattice.exists_range_eq_of_isArithmetic`: an arithmetic lattice of `ℝⁿ` is
  such an image of a positive definite integral lattice of rank `n`.
* `LeanBridge.IntegralLattice.kissingNumber_le_euclideanSpace_latticeKissingNumber`,
  `LeanBridge.IntegralLattice.ofReal_density_le_euclideanSpace_latticePackingDensity`,
  `LeanBridge.IntegralLattice.ncard_minimalVectors_le_latticeKissingNumber` and
  `LeanBridge.IntegralLattice.ofReal_packingDensity_le_latticePackingDensity`: the four inequalities
  between the problems over `ℝⁿ` and over the integral lattices of rank `n`.
* `EuclideanSpace.latticeKissingNumber_eq` (LMFDB `lattice.kissing`): the lattice kissing number of
  `ℝⁿ` is that of the integral lattices of rank `n`.
* `EuclideanSpace.latticePackingDensity_eq` (LMFDB `lattice.density`): for `n ≥ 1`, the lattice
  packing density of `ℝⁿ` is that of the integral lattices of rank `n`.
* `EuclideanSpace.exists_isPerfect_ncard_minimalVectors_eq_latticeKissingNumber` (LMFDB
  `lattice.kissing`): the lattice kissing number of `ℝⁿ` is attained by a perfect lattice.
* `EuclideanSpace.exists_isPerfect_ofReal_packingDensity_eq_latticePackingDensity` (LMFDB
  `lattice.density`): the lattice packing density of `ℝⁿ` is attained by a perfect lattice, so a
  densest lattice of `ℝⁿ` exists.
* `EuclideanSpace.latticeKissingNumber_one`, `EuclideanSpace.latticeKissingNumber_two`,
  `EuclideanSpace.latticeKissingNumber_eight` and `EuclideanSpace.latticeKissingNumber_twentyFour`:
  the lattice kissing numbers `2`, `6`, `240` and `196560` of `ℝ`, `ℝ²`, `ℝ⁸` and `ℝ²⁴`.
* `EuclideanSpace.latticePackingDensity_one` and `EuclideanSpace.latticePackingDensity_two`: the
  lattice packing densities `1` and `π / (2√3)` of `ℝ` and `ℝ²`.

## Implementation notes

The packing densities are compared for `n ≥ 1` only: the zero lattice, the only lattice of `ℝ⁰`,
has minimum `0`, so `ZLattice.packingDensity` gives it the volume of an empty ball.

## References

* G. Voronoi, *Nouvelles applications des paramètres continus à la théorie des formes
  quadratiques. Premier mémoire*, J. reine angew. Math. 133 (1908).
* J. Martinet, *Perfect lattices in Euclidean spaces*, Springer (2003), §3.4.
-/

open LeanBridge MeasureTheory Module Set TauCeti IntegralLattice

open scoped ENNReal InnerProductSpace TensorProduct

variable {V : Type*} [AddCommGroup V] [Module ℚ V] {L : IntegralLattice V} {E : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] {φ : L →ₗ[ℤ] E} {c : ℝ} {ι : Type*} [Fintype ι]
  {Λ : Submodule ℤ (EuclideanSpace ℝ ι)} [DiscreteTopology Λ] [IsZLattice ℝ Λ] (n : ℕ)

namespace EuclideanSpace

/-- The **lattice kissing number** of `ℝⁿ` (LMFDB `lattice.kissing`): the largest number of minimal
vectors of a lattice of full rank in `ℝⁿ`, a supremum in `ℕ∞`. It is the lattice kissing number of
the integral lattices of rank `n` (`EuclideanSpace.latticeKissingNumber_eq`). -/
noncomputable def latticeKissingNumber : ℕ∞ :=
  ⨆ (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin n))) (_ : DiscreteTopology Λ) (_ : IsZLattice ℝ Λ),
    ((ZLattice.minimalVectors Λ).ncard : ℕ∞)

/-- The **lattice packing density** of `ℝⁿ` (LMFDB `lattice.density`): the largest packing density
of a lattice of full rank in `ℝⁿ`, a supremum in `ℝ≥0∞`. For `n ≥ 1` it is the lattice packing
density of the integral lattices of rank `n` (`EuclideanSpace.latticePackingDensity_eq`). -/
noncomputable def latticePackingDensity : ℝ≥0∞ :=
  ⨆ (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin n))) (_ : DiscreteTopology Λ) (_ : IsZLattice ℝ Λ),
    ENNReal.ofReal (ZLattice.packingDensity Λ)

end EuclideanSpace

namespace LeanBridge.IntegralLattice

/-- A map carrying the integral form of a positive definite lattice to a multiple of the inner
product is injective. -/
lemma injective_of_mul_inner_eq (hL : L.IsPosDef)
    (hφ : ∀ x y, c * ⟪φ x, φ y⟫_ℝ = L.integralForm x y) : Function.Injective φ := by
  refine (injective_iff_map_eq_zero φ).mpr fun x hx ↦ by_contra fun hx0 ↦ ?_
  have h : c * ⟪φ x, φ x⟫_ℝ = L.integralForm x x := hφ x x
  rw [hx, inner_zero_left, mul_zero, ← integralNorm_apply] at h
  exact (hL.posDef_integralNorm x hx0).ne' (by exact_mod_cast h.symm)

/-- The vectors of a positive definite lattice `L` of norm `min L` are those whose image has norm
`√(min L / c)`, under a map carrying the integral form to `c > 0` times the inner product. -/
lemma norm_eq_sqrt_iff (hc : 0 < c) (hφ : ∀ x y, c * ⟪φ x, φ y⟫_ℝ = L.integralForm x y) (x : L) :
    ‖φ x‖ = √(L.minimum / c) ↔ L.integralNorm x = L.minimum := by
  rw [eq_comm, Real.sqrt_eq_iff_eq_sq (div_nonneg (Nat.cast_nonneg _) hc.le) (norm_nonneg _),
    div_eq_iff hc.ne', mul_comm, ← real_inner_self_eq_norm_sq, hφ, integralNorm_apply, eq_comm,
    ← Int.cast_natCast, Int.cast_inj]

/-- **The minimum of a realization of a positive definite lattice** (LMFDB `lattice.kissing`): if
`φ` carries the integral form of `L` to `c > 0` times the inner product, the lattice `φ(L)` has
minimum `√(min L / c)`. -/
lemma minimum_range (hL : L.IsPosDef) (hc : 0 < c)
    (hφ : ∀ x y, c * ⟪φ x, φ y⟫_ℝ = L.integralForm x y) :
    ZLattice.minimum (LinearMap.range φ) = √(L.minimum / c) := by
  rcases subsingleton_or_nontrivial L with _ | _
  · have h : (LinearMap.range φ : Set E) \ {0} = ∅ := by
      refine eq_empty_of_forall_notMem fun v hv ↦ hv.2 ?_
      rcases LinearMap.mem_range.mp hv.1 with ⟨x, rfl⟩
      rw [Subsingleton.elim x 0, map_zero, mem_singleton_iff]
    rw [ZLattice.minimum, h, image_empty, Real.sInf_empty, minimum_eq_zero_of_subsingleton,
      Nat.cast_zero, zero_div, Real.sqrt_zero]
  rcases hL.isPosSemidef.exists_ne_zero_integralNorm_eq_minimum with ⟨x₀, hx₀, hx₀m⟩
  refine IsLeast.csInf_eq ⟨⟨φ x₀, ⟨LinearMap.mem_range_self φ x₀, fun h ↦
    hx₀ (injective_of_mul_inner_eq hL hφ (h.trans (map_zero φ).symm))⟩,
      (norm_eq_sqrt_iff hc hφ x₀).mpr hx₀m⟩, ?_⟩
  rintro _ ⟨_, ⟨hv, hv0⟩, rfl⟩
  rcases LinearMap.mem_range.mp hv with ⟨x, rfl⟩
  have hx0 : x ≠ 0 := fun hx ↦ hv0 (by rw [hx, map_zero, mem_singleton_iff])
  refine (Real.sqrt_le_sqrt ?_).trans_eq (Real.sqrt_sq (norm_nonneg _))
  rw [div_le_iff₀ hc, mul_comm, ← real_inner_self_eq_norm_sq, hφ, ← integralNorm_apply]
  exact_mod_cast hL.isPosSemidef.minimum_le_integralNorm hx0

/-- **The minimal vectors of a realization of a positive definite lattice** (LMFDB
`lattice.kissing`): if `φ` carries the integral form of `L` to `c > 0` times the inner product, the
minimal vectors of the lattice `φ(L)` are the images of the nonzero vectors of norm `min L`. -/
lemma minimalVectors_range_eq_image (hL : L.IsPosDef) (hc : 0 < c)
    (hφ : ∀ x y, c * ⟪φ x, φ y⟫_ℝ = L.integralForm x y) :
    ZLattice.minimalVectors (LinearMap.range φ) = φ '' (L.vectorsOfNorm L.minimum \ {0}) := by
  have hφ0 (x : L) (hx : x ≠ 0) : φ x ≠ 0 := fun h ↦
    hx (injective_of_mul_inner_eq hL hφ (h.trans (map_zero φ).symm))
  ext v
  constructor
  · rintro ⟨hv, hv0, hvm⟩
    rcases LinearMap.mem_range.mp hv with ⟨x, rfl⟩
    refine ⟨x, ⟨(mem_vectorsOfNorm_natCast L).mpr ((norm_eq_sqrt_iff hc hφ x).mp
      (hvm.trans (minimum_range hL hc hφ))), fun hx ↦ hv0 ?_⟩, rfl⟩
    rw [mem_singleton_iff.mp hx, map_zero]
  · rintro ⟨x, ⟨hx, hx0⟩, rfl⟩
    exact ⟨LinearMap.mem_range_self φ x, hφ0 x hx0, ((norm_eq_sqrt_iff hc hφ x).mpr
      ((mem_vectorsOfNorm_natCast L).mp hx)).trans (minimum_range hL hc hφ).symm⟩

/-- **A realization of a positive definite lattice has as many minimal vectors as its kissing
number** (LMFDB `lattice.kissing`), for a map carrying the integral form to `c > 0` times the inner
product. -/
lemma ncard_minimalVectors_range (hL : L.IsPosDef) (hc : 0 < c)
    (hφ : ∀ x y, c * ⟪φ x, φ y⟫_ℝ = L.integralForm x y) :
    (ZLattice.minimalVectors (LinearMap.range φ)).ncard = L.kissingNumber := by
  rw [minimalVectors_range_eq_image hL hc hφ,
    ncard_image_of_injective _ (injective_of_mul_inner_eq hL hφ), kissingNumber_def]

variable [Nontrivial L] in
/-- **The density of a positive definite lattice is the packing density of a realization** (LMFDB
`lattice.density`), for a map `ψ` to `ℝⁿ` carrying the integral form to `c > 0` times the inner
product, with image of full rank. -/
lemma density_eq_packingDensity_range (hL : L.IsPosDef) (hc : 0 < c)
    {ψ : L →ₗ[ℤ] EuclideanSpace ℝ ι} (hψ : ∀ x y, c * ⟪ψ x, ψ y⟫_ℝ = L.integralForm x y)
    [DiscreteTopology (LinearMap.range ψ)] [IsZLattice ℝ (LinearMap.range ψ)] :
    L.density = ZLattice.packingDensity (LinearMap.range ψ) := by
  let s : EuclideanSpace ℝ ι ≃ₗ[ℝ] EuclideanSpace ℝ ι :=
    LinearEquiv.smulOfNeZero ℝ _ (√c) (Real.sqrt_ne_zero'.mpr hc)
  have hs (v w : EuclideanSpace ℝ ι) : ⟪s v, s w⟫_ℝ = c * ⟪v, w⟫_ℝ := by
    rw [LinearEquiv.smulOfNeZero_apply, LinearEquiv.smulOfNeZero_apply, real_inner_smul_left,
      real_inner_smul_right, ← mul_assoc, Real.mul_self_sqrt hc.le]
  let ψ' : L →ₗ[ℤ] EuclideanSpace ℝ ι := (s.restrictScalars ℤ).toLinearMap ∘ₗ ψ
  have hψ' (x y : L) : ⟪ψ' x, ψ' y⟫_ℝ = L.integralForm x y := (hs (ψ x) (ψ y)).trans (hψ x y)
  have hspan : Submodule.span ℝ (range ψ') = ⊤ := by
    have h : range ψ' = s '' (LinearMap.range ψ : Set (EuclideanSpace ℝ ι)) := by
      rw [LinearMap.coe_range]
      exact range_comp (⇑s) (⇑ψ)
    rw [h, ← LinearEquiv.coe_toLinearMap, Submodule.span_image, IsZLattice.span_top,
      Submodule.map_top, LinearEquiv.range]
  have : DiscreteTopology (LinearMap.range ψ') := discreteTopology_range hψ'
  have : IsZLattice ℝ (LinearMap.range ψ') := ⟨by rwa [LinearMap.coe_range]⟩
  rw [← ZLattice.packingDensity_eq_of_map_eq hc hs (LinearMap.range_comp _ _).symm,
    ZLattice.packingDensity, minimum_range hL one_pos fun _ _ ↦ by rw [one_mul, hψ'], div_one,
    density_eq_volume_div_covolume hL hψ' hspan, packingRadius, measureReal_def]

/-- **An arithmetic lattice is a realization of an integral lattice** (LMFDB `lattice.arithmetic`):
if `c ⟪x, y⟫ ∈ ℤ` on a lattice `Λ` of full rank in `ℝⁿ`, `c > 0`, then `Λ` is the image of a
positive definite integral lattice `K` of rank `n` (the rational model
`LinearMap.BilinForm.ratModel` of `Λ` with the form `c ⟪x, y⟫`) under a map carrying the integral
form of `K` to `c` times the inner product. -/
lemma exists_range_eq_of_isArithmetic (hΛ : ZLattice.IsArithmetic Λ) :
    ∃ (K : IntegralLattice (ℚ ⊗[ℤ] Λ)) (φ : K →ₗ[ℤ] EuclideanSpace ℝ ι) (c : ℝ), 0 < c ∧
      K.IsPosDef ∧ finrank ℤ K = Fintype.card ι ∧ (∀ x y, c * ⟪φ x, φ y⟫_ℝ = K.integralForm x y) ∧
      LinearMap.range φ = Λ := by
  rcases hΛ with ⟨c, hc, hcΛ⟩
  let B : LinearMap.BilinForm ℝ (EuclideanSpace ℝ ι) := c • innerₗ (EuclideanSpace ℝ ι)
  have hBapp (x y : EuclideanSpace ℝ ι) : B x y = c * ⟪x, y⟫_ℝ := rfl
  have hB : B.IsSymm := ⟨fun _ _ ↦ by rw [hBapp, hBapp, real_inner_comm]⟩
  have hBΛ : B.IsIntegralLattice Λ := hcΛ
  let K : IntegralLattice (ℚ ⊗[ℤ] Λ) := B.ratModel hB hBΛ (ZLattice.FG ℝ Λ)
  let e : (B.integralForm Λ hBΛ).IsometryEquiv K.integralForm :=
    B.ratModelIsometry hB hBΛ (ZLattice.FG ℝ Λ)
  let φ : K →ₗ[ℤ] EuclideanSpace ℝ ι := Λ.subtype ∘ₗ e.symm.toLinearEquiv.toLinearMap
  have hφ (x y : K) : c * ⟪φ x, φ y⟫_ℝ = K.integralForm x y := by
    rw [← e.symm.map_app y x, B.intCast_integralForm]
    rfl
  refine ⟨K, φ, c, hc, (isPosDef_iff_posDef_integralNorm _).mpr fun x hx ↦ ?_, ?_, hφ, ?_⟩
  · have hφx : φ x ≠ 0 := by
      rw [LinearMap.comp_apply, Submodule.subtype_apply, ne_eq, ZeroMemClass.coe_eq_zero]
      exact e.symm.toLinearEquiv.map_ne_zero_iff.mpr hx
    have h : (0 : ℝ) < K.integralNorm x := by
      rw [integralNorm_apply, ← hφ, real_inner_self_eq_norm_sq]
      exact mul_pos hc (pow_pos (norm_pos_iff.mpr hφx) 2)
    exact_mod_cast h
  · rw [← e.toLinearEquiv.finrank_eq, ZLattice.rank ℝ, finrank_euclideanSpace]
  · rw [LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range _), Submodule.range_subtype]

/-- **The kissing number of a positive definite lattice of rank `n` is at most the lattice kissing
number of `ℝⁿ`** (LMFDB `lattice.kissing`): a realization in `ℝⁿ` is a lattice of full rank with as
many minimal vectors. -/
lemma kissingNumber_le_euclideanSpace_latticeKissingNumber (hL : L.IsPosDef) :
    (L.kissingNumber : ℕ∞) ≤ EuclideanSpace.latticeKissingNumber (finrank ℤ L) := by
  rcases hL.exists_realization with ⟨ψ, hψ, _⟩
  have : DiscreteTopology (LinearMap.range ψ) := discreteTopology_range hψ
  have : IsZLattice ℝ (LinearMap.range ψ) := ⟨by rwa [LinearMap.coe_range]⟩
  rw [← ncard_minimalVectors_range hL one_pos fun _ _ ↦ by rw [one_mul, hψ]]
  exact le_iSup₂_of_le (LinearMap.range ψ) ‹_› (le_iSup_of_le ‹_› le_rfl)

variable [Nontrivial L] in
/-- **The density of a positive definite lattice of rank `n` is at most the lattice packing density
of `ℝⁿ`** (LMFDB `lattice.density`): a realization in `ℝⁿ` is a lattice of full rank with the same
packing density. -/
lemma ofReal_density_le_euclideanSpace_latticePackingDensity (hL : L.IsPosDef) :
    ENNReal.ofReal L.density ≤ EuclideanSpace.latticePackingDensity (finrank ℤ L) := by
  rcases hL.exists_realization with ⟨ψ, hψ, _⟩
  have : DiscreteTopology (LinearMap.range ψ) := discreteTopology_range hψ
  have : IsZLattice ℝ (LinearMap.range ψ) := ⟨by rwa [LinearMap.coe_range]⟩
  rw [density_eq_packingDensity_range hL one_pos fun _ _ ↦ by rw [one_mul, hψ]]
  exact le_iSup₂_of_le (LinearMap.range ψ) ‹_› (le_iSup_of_le ‹_› le_rfl)

/-- **A lattice of `ℝⁿ` has at most as many minimal vectors as the lattice kissing number of the
integral lattices of rank `n`** (LMFDB `lattice.kissing`, Voronoi): deform it into a perfect lattice
without losing minimal vectors (`ZLattice.exists_isPerfect_map`), which is arithmetic
(`ZLattice.IsPerfect.isArithmetic`), hence a realization of an integral lattice
(`LeanBridge.IntegralLattice.exists_range_eq_of_isArithmetic`). -/
lemma ncard_minimalVectors_le_latticeKissingNumber :
    ((ZLattice.minimalVectors Λ).ncard : ℕ∞) ≤ latticeKissingNumber (Fintype.card ι) := by
  rcases ZLattice.exists_isPerfect_map (L := Λ) with ⟨g, hP, -, hS, -⟩
  have : DiscreteTopology (Λ.map (g.toLinearMap.restrictScalars ℤ)) := hP.discreteTopology
  have : IsZLattice ℝ (Λ.map (g.toLinearMap.restrictScalars ℤ)) := hP.isZLattice
  rcases exists_range_eq_of_isArithmetic hP.isArithmetic with ⟨_, _, _, hc, hK, hrank, hφ, hrange⟩
  refine (Nat.cast_le.mpr ((ZLattice.ncard_minimalVectors_le_ncard_map hS).trans_eq ?_)).trans
    ((kissingNumber_le_latticeKissingNumber hK).trans_eq (by rw [hrank]))
  exact (congrArg (fun M ↦ (ZLattice.minimalVectors M).ncard) hrange.symm).trans
    (ncard_minimalVectors_range hK hc hφ)

/-- **A lattice of `ℝⁿ` has packing density at most the lattice packing density of the integral
lattices of rank `n`** (LMFDB `lattice.density`, Voronoi): deform it into a perfect lattice without
lowering its packing density (`ZLattice.exists_isPerfect_map`,
`ZLattice.packingDensity_le_packingDensity_map`), a realization of an integral lattice. In `ℝ⁰`
the packing density is `0`. -/
lemma ofReal_packingDensity_le_latticePackingDensity :
    ENNReal.ofReal (ZLattice.packingDensity Λ) ≤ latticePackingDensity (Fintype.card ι) := by
  rcases isEmpty_or_nonempty ι with _ | _
  · have h : (Λ : Set (EuclideanSpace ℝ ι)) \ {0} = ∅ :=
      eq_empty_of_forall_notMem fun v hv ↦ hv.2 (Subsingleton.elim v 0)
    rw [ZLattice.packingDensity, ZLattice.minimum, h, image_empty, Real.sInf_empty, zero_div,
      Metric.ball_zero, measureReal_empty, zero_div, ENNReal.ofReal_zero]
    exact zero_le
  rcases ZLattice.exists_isPerfect_map (L := Λ) with ⟨g, hP, hmin, -, hdet⟩
  have : DiscreteTopology (Λ.map (g.toLinearMap.restrictScalars ℤ)) := hP.discreteTopology
  have : IsZLattice ℝ (Λ.map (g.toLinearMap.restrictScalars ℤ)) := hP.isZLattice
  rcases exists_range_eq_of_isArithmetic hP.isArithmetic with ⟨K, φ, _, hc, hK, hrank, hφ, hrange⟩
  have : Nontrivial K := nontrivial_of_finrank_pos (hrank ▸ Fintype.card_pos)
  have : DiscreteTopology (LinearMap.range φ) := by
    rw [hrange]
    infer_instance
  have : IsZLattice ℝ (LinearMap.range φ) := ⟨by rw [hrange]; exact IsZLattice.span_top⟩
  refine (ENNReal.ofReal_le_ofReal ((ZLattice.packingDensity_le_packingDensity_map hmin
    hdet).trans_eq ?_)).trans ((density_le_latticePackingDensity hK).trans_eq (by rw [hrank]))
  rw [density_eq_packingDensity_range hK hc hφ, hrange]

end LeanBridge.IntegralLattice

namespace EuclideanSpace

/-- **The lattice kissing number problem in `ℝⁿ` is the integral one** (LMFDB `lattice.kissing`,
Voronoi): the largest number of minimal vectors of a lattice of full rank in `ℝⁿ` is the largest
kissing number of a positive definite integral lattice of rank `n`. -/
lemma latticeKissingNumber_eq :
    latticeKissingNumber n = IntegralLattice.latticeKissingNumber n := by
  refine le_antisymm (iSup₂_le fun Λ _ ↦ iSup_le fun _ ↦ ?_) (iSup₂_le fun L hL ↦ ?_)
  · exact (IntegralLattice.ncard_minimalVectors_le_latticeKissingNumber (Λ := Λ)).trans_eq
      (by rw [Fintype.card_fin])
  · exact (IntegralLattice.kissingNumber_le_euclideanSpace_latticeKissingNumber hL).trans_eq
      (by rw [L.finrank_carrier, finrank_fin_fun])

/-- **The lattice packing problem in `ℝⁿ` is the integral one** (LMFDB `lattice.density`, Voronoi):
for `n ≥ 1`, the largest packing density of a lattice of full rank in `ℝⁿ` is the largest density of
a positive definite integral lattice of rank `n`. -/
lemma latticePackingDensity_eq [NeZero n] :
    latticePackingDensity n = IntegralLattice.latticePackingDensity n := by
  refine le_antisymm (iSup₂_le fun Λ _ ↦ iSup_le fun _ ↦ ?_) (iSup₂_le fun L hL ↦ ?_)
  · exact (IntegralLattice.ofReal_packingDensity_le_latticePackingDensity (Λ := Λ)).trans_eq
      (by rw [Fintype.card_fin])
  · have hn : finrank ℤ L = n := by rw [L.finrank_carrier, finrank_fin_fun]
    have : Nontrivial L := nontrivial_of_finrank_pos (hn ▸ Nat.pos_of_ne_zero (NeZero.ne n))
    exact (IntegralLattice.ofReal_density_le_euclideanSpace_latticePackingDensity hL).trans_eq
      (by rw [hn])

/-- **The lattice kissing number of `ℝⁿ` is attained by a perfect lattice** (LMFDB
`lattice.kissing`, Voronoi): a lattice deforms into a perfect one without losing minimal vectors
(`ZLattice.exists_isPerfect_map`), the number of minimal vectors is a similarity invariant, and
finitely many perfect lattices represent all perfect lattices up to similarity
(`ZLattice.exists_finite_forall_isPerfect_exists_isSimilarLattice`). -/
lemma exists_isPerfect_ncard_minimalVectors_eq_latticeKissingNumber :
    ∃ Λ : Submodule ℤ (EuclideanSpace ℝ (Fin n)), ZLattice.IsPerfect Λ ∧
      ((ZLattice.minimalVectors Λ).ncard : ℕ∞) = latticeKissingNumber n := by
  rcases ZLattice.exists_finite_forall_isPerfect_exists_isSimilarLattice (ι := Fin n) with
    ⟨T, hT, hTP, hTS⟩
  have hle (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [DiscreteTopology Λ] [IsZLattice ℝ Λ] :
      ∃ M ∈ T, (ZLattice.minimalVectors Λ).ncard ≤ (ZLattice.minimalVectors M).ncard := by
    rcases ZLattice.exists_isPerfect_map (L := Λ) with ⟨g, hP, -, hS, -⟩
    rcases hTS _ hP with ⟨M, hM, hsim⟩
    have : DiscreteTopology (Λ.map (g.toLinearMap.restrictScalars ℤ)) := hP.discreteTopology
    have : IsZLattice ℝ (Λ.map (g.toLinearMap.restrictScalars ℤ)) := hP.isZLattice
    have : DiscreteTopology M := (hTP M hM).discreteTopology
    have : IsZLattice ℝ M := (hTP M hM).isZLattice
    rcases hsim.exists_linearEquiv with ⟨ψ, _, hk, hψ, hψM⟩
    refine ⟨M, hM, (ZLattice.ncard_minimalVectors_le_ncard_map hS).trans_eq ?_⟩
    rw [ZLattice.minimalVectors_eq_image hk hψ hψM, ncard_image_of_injective _ ψ.injective]
  rcases hle (Submodule.span ℤ (range (EuclideanSpace.basisFun (Fin n) ℝ).toBasis)) with
    ⟨M, hM, -⟩
  rcases hT.toFinset.exists_max_image (fun M ↦ (ZLattice.minimalVectors M).ncard)
    ⟨M, hT.mem_toFinset.mpr hM⟩ with ⟨M₀, hM₀, hmax⟩
  rw [hT.mem_toFinset] at hM₀
  have : DiscreteTopology M₀ := (hTP M₀ hM₀).discreteTopology
  have : IsZLattice ℝ M₀ := (hTP M₀ hM₀).isZLattice
  refine ⟨M₀, hTP M₀ hM₀, le_antisymm (le_iSup₂_of_le M₀ ‹_› (le_iSup_of_le ‹_› le_rfl))
    (iSup₂_le fun Λ _ ↦ iSup_le fun _ ↦ ?_)⟩
  rcases hle Λ with ⟨M, hM, hΛM⟩
  exact Nat.cast_le.mpr (hΛM.trans (hmax M (hT.mem_toFinset.mpr hM)))

/-- **The lattice packing density of `ℝⁿ` is attained by a perfect lattice** (LMFDB
`lattice.density`, Voronoi): a densest lattice of `ℝⁿ` exists. A lattice deforms into a perfect
one without lowering its packing density (`ZLattice.exists_isPerfect_map`,
`ZLattice.packingDensity_le_packingDensity_map`), the packing density is a similarity invariant,
and finitely many perfect lattices represent all perfect lattices up to similarity
(`ZLattice.exists_finite_forall_isPerfect_exists_isSimilarLattice`). -/
lemma exists_isPerfect_ofReal_packingDensity_eq_latticePackingDensity :
    ∃ Λ : Submodule ℤ (EuclideanSpace ℝ (Fin n)), ZLattice.IsPerfect Λ ∧
      ENNReal.ofReal (ZLattice.packingDensity Λ) = latticePackingDensity n := by
  rcases ZLattice.exists_finite_forall_isPerfect_exists_isSimilarLattice (ι := Fin n) with
    ⟨T, hT, hTP, hTS⟩
  have hle (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [DiscreteTopology Λ] [IsZLattice ℝ Λ] :
      ∃ M ∈ T, ZLattice.packingDensity Λ ≤ ZLattice.packingDensity M := by
    rcases ZLattice.exists_isPerfect_map (L := Λ) with ⟨g, hP, hmin, -, hdet⟩
    rcases hTS _ hP with ⟨M, hM, hsim⟩
    have : DiscreteTopology (Λ.map (g.toLinearMap.restrictScalars ℤ)) := hP.discreteTopology
    have : IsZLattice ℝ (Λ.map (g.toLinearMap.restrictScalars ℤ)) := hP.isZLattice
    have : DiscreteTopology M := (hTP M hM).discreteTopology
    have : IsZLattice ℝ M := (hTP M hM).isZLattice
    exact ⟨M, hM,
      (ZLattice.packingDensity_le_packingDensity_map hmin hdet).trans_eq hsim.packingDensity_eq⟩
  rcases hle (Submodule.span ℤ (range (EuclideanSpace.basisFun (Fin n) ℝ).toBasis)) with
    ⟨M, hM, -⟩
  rcases hT.toFinset.exists_max_image ZLattice.packingDensity ⟨M, hT.mem_toFinset.mpr hM⟩ with
    ⟨M₀, hM₀, hmax⟩
  rw [hT.mem_toFinset] at hM₀
  have : DiscreteTopology M₀ := (hTP M₀ hM₀).discreteTopology
  have : IsZLattice ℝ M₀ := (hTP M₀ hM₀).isZLattice
  refine ⟨M₀, hTP M₀ hM₀, le_antisymm (le_iSup₂_of_le M₀ ‹_› (le_iSup_of_le ‹_› le_rfl))
    (iSup₂_le fun Λ _ ↦ iSup_le fun _ ↦ ?_)⟩
  rcases hle Λ with ⟨M, hM, hΛM⟩
  exact ENNReal.ofReal_le_ofReal (hΛM.trans (hmax M (hT.mem_toFinset.mpr hM)))

/-- **The lattice kissing number of `ℝ` is `2`** (LMFDB `lattice.kissing`). -/
lemma latticeKissingNumber_one : latticeKissingNumber 1 = 2 :=
  (latticeKissingNumber_eq 1).trans IntegralLattice.latticeKissingNumber_one

/-- **The lattice kissing number of `ℝ²` is `6`** (LMFDB `lattice.kissing`). -/
lemma latticeKissingNumber_two : latticeKissingNumber 2 = 6 :=
  (latticeKissingNumber_eq 2).trans IntegralLattice.latticeKissingNumber_two

/-- **The lattice kissing number of `ℝ⁸` is `240`** (LMFDB `lattice.kissing`). -/
lemma latticeKissingNumber_eight : latticeKissingNumber 8 = 240 :=
  (latticeKissingNumber_eq 8).trans IntegralLattice.latticeKissingNumber_eight

/-- **The lattice kissing number of `ℝ²⁴` is `196560`** (LMFDB `lattice.kissing`). -/
lemma latticeKissingNumber_twentyFour : latticeKissingNumber 24 = 196560 :=
  (latticeKissingNumber_eq 24).trans IntegralLattice.latticeKissingNumber_twentyFour

/-- **The lattice packing density of `ℝ` is `1`** (LMFDB `lattice.density`). -/
lemma latticePackingDensity_one : latticePackingDensity 1 = 1 :=
  (latticePackingDensity_eq 1).trans IntegralLattice.latticePackingDensity_one

/-- **The lattice packing density of `ℝ²` is `π / (2√3)`** (LMFDB `lattice.density`), attained by
the hexagonal lattice. -/
lemma latticePackingDensity_two : latticePackingDensity 2 = ENNReal.ofReal (Real.pi / (2 * √3)) :=
  (latticePackingDensity_eq 2).trans IntegralLattice.latticePackingDensity_two

end EuclideanSpace
