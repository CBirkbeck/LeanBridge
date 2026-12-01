import LeanBridge.ForMathlib.Algebra.Module.ZLattice.PerfectArithmetic
import LeanBridge.ForMathlib.Analysis.InnerProductSpace.SelfAdjointDetBounds
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Eutactic lattices are determined by their minimal vectors, and arithmetic when strongly eutactic

A lattice `L` in a real inner product space `E` is eutactic (LMFDB `lattice.eutactic`,
`ZLattice.IsEutactic`) if `⟪v, v⟫ = ∑ₓ cₓ ⟪v, x⟫²` for every `v ∈ E`, with positive coefficients
`cₓ` indexed by the minimal vectors `x` of `L`, and strongly eutactic if the coefficients are
equal.

* **Lattices.** The minimal vectors of a eutactic `ℤ`-submodule `L` span `E`, so `L` has a minimal
  vector when `E ≠ 0`, hence a positive minimum, so it is discrete; it spans `E`. So it is a
  lattice of full rank, and the sublattice spanned by its minimal vectors has finite index: it is
  well-rounded (LMFDB `lattice.well_rounded`).
* **Determination by the minimal vectors.** Let `g` be a linear bijection carrying the minimal
  vectors of a eutactic lattice `L` onto those of a eutactic lattice `M`, so that it multiplies
  their norms by `k = min(M) / min(L)`. In an orthonormal basis `eᵢ` of eigenvectors of `gᵀ g`,
  with eigenvalues `μᵢ > 0`, the eutaxy of `L` at `eᵢ` and that of `M` at `g eᵢ` give
  `∑ₓ cₓ ⟪eᵢ, x⟫² = 1` and `∑ₓ dₓ ⟪eᵢ, x⟫² = μᵢ⁻¹`. Weighting `‖g x‖² = ∑ᵢ μᵢ ⟪eᵢ, x⟫²` and
  `‖g x‖² = k² ‖x‖²` by `cₓ` and by `dₓ` and summing gives `∑ᵢ μᵢ = k² n` and `k² ∑ᵢ μᵢ⁻¹ = n`,
  so `∑ᵢ (μᵢ - k²)² / μᵢ = 0`. Hence every `μᵢ` is `k²`: `g` is a similitude of ratio `k`, and `L`
  and `M` are similar. The positivity of the coefficients is not used.
* **Arithmeticity.** Polarising `⟪v, v⟫ = c ∑ₓ ⟪v, x⟫²` gives `v = c ∑ₓ ⟪v, x⟫ x`. In a `ℤ`-basis
  of `L`, with Gram matrix `G`, this reads `c G N = 1`, where `N = ∑ₓ aₓ aₓᵀ` for the coordinate
  vectors `aₓ ∈ ℤⁿ` of the minimal vectors. So `det N ≠ 0`, and `c det(N) G = adj(N)` is an integral
  matrix: the inner products of `L`, multiplied by `|c det N|`, are integers.

## Main results

* `LinearMap.inner_map_map_eq_of_forall_inner_self_eq`: an injective linear map carrying a finite
  family satisfying `⟪v, v⟫ = ∑ₓ cₓ ⟪v, x⟫²` to one satisfying the same identity, and multiplying
  the norms of its vectors by `k`, is a similitude of ratio `k`.
* `ZLattice.IsEutactic.discreteTopology` and `ZLattice.IsEutactic.isZLattice`: a eutactic
  `ℤ`-submodule is a lattice of full rank.
* `ZLattice.IsEutactic.relIndex_span_minimalVectors_ne_zero` (LMFDB `lattice.eutactic`): a eutactic
  lattice is well-rounded.
* `ZLattice.IsEutactic.isSimilarLattice_of_image_eq` (LMFDB `lattice.eutactic`): a eutactic lattice
  is determined up to similarity by its minimal vectors among the eutactic lattices.
* `ZLattice.IsStronglyEutactic.isArithmetic` (LMFDB `lattice.eutactic`): a strongly eutactic
  lattice is arithmetic.
* `ZLattice.IsStronglyEutactic.exists_isIntegralLattice_isSimilarLattice` (LMFDB
  `lattice.eutactic`, `lattice.arithmetic`): a strongly eutactic lattice is similar to an integral
  lattice.

## References

* A. Ash, *On eutactic forms*, Canad. J. Math. 29 (1977), 1040–1054.
* J. Martinet, *Perfect Lattices in Euclidean Spaces*, Springer, 2003, Chapter 3.
* B. Venkov, *Réseaux et designs sphériques*, Réseaux euclidiens, designs sphériques et formes
  modulaires, Monogr. Enseign. Math. 37 (2001), 10–86.
-/

open Module

open scoped InnerProductSpace

open LinearMap (BilinForm)

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup F]
  [InnerProductSpace ℝ F] {L : Submodule ℤ E} {M : Submodule ℤ F}

namespace LinearMap

/-- **A linear map carrying one eutactic configuration to another and scaling its vectors by `k` is
a similitude of ratio `k`**: if `s` is a finite subset of `E` and `g : E → F` an injective linear
map with `⟪v, v⟫ = ∑ₓ cₓ ⟪v, x⟫²` for `v ∈ E`, `⟪w, w⟫ = ∑ₓ dₓ ⟪w, g x⟫²` for `w ∈ F` (sums over
`x ∈ s`) and `‖g x‖ = k ‖x‖` for `x ∈ s`, then `⟪g v, g w⟫ = k² ⟪v, w⟫`. The coefficients need not
be positive. -/
lemma inner_map_map_eq_of_forall_inner_self_eq [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {g : E →ₗ[ℝ] F} (hg : Function.Injective g) {s : Finset E} {c d : E → ℝ} {k : ℝ}
    (hc : ∀ v, ⟪v, v⟫_ℝ = ∑ x ∈ s, c x * ⟪v, x⟫_ℝ ^ 2)
    (hd : ∀ w, ⟪w, w⟫_ℝ = ∑ x ∈ s, d x * ⟪w, g x⟫_ℝ ^ 2) (hs : ∀ x ∈ s, ‖g x‖ = k * ‖x‖) (v w : E) :
    ⟪g v, g w⟫_ℝ = k ^ 2 * ⟪v, w⟫_ℝ := by
  have hP : (adjoint g ∘ₗ g).IsSymmetric := isSymmetric_adjoint_comp_self g
  let e : OrthonormalBasis (Fin (finrank ℝ E)) ℝ E := hP.eigenvectorBasis rfl
  let μ : Fin (finrank ℝ E) → ℝ := hP.eigenvalues rfl
  have hPe (i : Fin (finrank ℝ E)) : adjoint g (g (e i)) = μ i • e i :=
    hP.apply_eigenvectorBasis rfl i
  have hge (u : E) (i : Fin (finrank ℝ E)) : ⟪g u, g (e i)⟫_ℝ = μ i * ⟪e i, u⟫_ℝ := by
    rw [← adjoint_inner_right, hPe, real_inner_smul_right, real_inner_comm]
  have hee (i : Fin (finrank ℝ E)) : ⟪e i, e i⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, e.orthonormal.1 i, one_pow]
  have hgee (i : Fin (finrank ℝ E)) : ⟪g (e i), g (e i)⟫_ℝ = μ i := by
    rw [hge, hee, mul_one]
  have hμ (i : Fin (finrank ℝ E)) : 0 < μ i :=
    hgee i ▸ real_inner_self_pos.mpr ((map_ne_zero_iff g hg).mpr (e.orthonormal.ne_zero i))
  have hspec (u u' : E) : ⟪g u, g u'⟫_ℝ = ∑ i, μ i * (⟪e i, u⟫_ℝ * ⟪e i, u'⟫_ℝ) := by
    rw [← adjoint_inner_right, ← e.sum_inner_mul_inner u]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [adjoint_inner_right, real_inner_comm (g u'), hge, real_inner_comm (e i) u]
    ring1
  have hgnorm (u : E) : ‖g u‖ ^ 2 = ∑ i, μ i * ⟪e i, u⟫_ℝ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, hspec]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [sq]
  have hcol (f : E → ℝ) :
      ∑ i, μ i * ∑ x ∈ s, f x * ⟪e i, x⟫_ℝ ^ 2 = k ^ 2 * ∑ i, ∑ x ∈ s, f x * ⟪e i, x⟫_ℝ ^ 2 := by
    have hl : ∑ i, μ i * ∑ x ∈ s, f x * ⟪e i, x⟫_ℝ ^ 2 = ∑ x ∈ s, f x * ‖g x‖ ^ 2 := by
      simp only [hgnorm, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring1
    have hr : ∑ i, ∑ x ∈ s, f x * ⟪e i, x⟫_ℝ ^ 2 = ∑ x ∈ s, f x * ‖x‖ ^ 2 := by
      simp only [← e.sum_sq_inner_right, Finset.mul_sum]
      rw [Finset.sum_comm]
    rw [hl, hr, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [hs x hx]
    ring1
  have hc1 (i : Fin (finrank ℝ E)) : ∑ x ∈ s, c x * ⟪e i, x⟫_ℝ ^ 2 = 1 :=
    (hc (e i)).symm.trans (hee i)
  have hd1 (i : Fin (finrank ℝ E)) : ∑ x ∈ s, d x * ⟪e i, x⟫_ℝ ^ 2 = (μ i)⁻¹ := by
    have h : μ i = μ i ^ 2 * ∑ x ∈ s, d x * ⟪e i, x⟫_ℝ ^ 2 := by
      refine (hgee i).symm.trans ((hd (g (e i))).trans ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [real_inner_comm (g x), hge]
      ring1
    exact eq_inv_of_mul_eq_one_left (mul_left_cancel₀ (hμ i).ne' (by linear_combination -h))
  have hA : ∑ i, μ i = k ^ 2 * ∑ _i : Fin (finrank ℝ E), (1 : ℝ) := by
    simpa only [hc1, mul_one] using hcol c
  have hB : ∑ _i : Fin (finrank ℝ E), (1 : ℝ) = k ^ 2 * ∑ i, (μ i)⁻¹ := by
    simpa only [hd1, mul_inv_cancel₀ (hμ _).ne'] using hcol d
  have hsum : ∑ i, (μ i - k ^ 2) ^ 2 / μ i = 0 := by
    have hterm (i : Fin (finrank ℝ E)) :
        (μ i - k ^ 2) ^ 2 / μ i = μ i - 2 * k ^ 2 * 1 + k ^ 2 * (k ^ 2 * (μ i)⁻¹) := by
      have hμ0 : μ i ≠ 0 := (hμ i).ne'
      field_simp
      ring1
    rw [Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, hA, ← hB]
    ring1
  have hμk (i : Fin (finrank ℝ E)) : μ i = k ^ 2 := by
    have h : (μ i - k ^ 2) ^ 2 / μ i = 0 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
      div_nonneg (sq_nonneg (μ j - k ^ 2)) (hμ j).le).mp hsum i (Finset.mem_univ i)
    rw [div_eq_zero_iff, sq_eq_zero_iff, sub_eq_zero] at h
    exact h.resolve_right (hμ i).ne'
  rw [hspec, ← e.sum_inner_mul_inner v w, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [hμk, real_inner_comm (e i) v]

end LinearMap

namespace ZLattice

lemma IsEutactic.nonempty_minimalVectors [Nontrivial E] (h : IsEutactic L) :
    (minimalVectors L).Nonempty := by
  by_contra hS
  rcases h with ⟨c, -, h⟩
  rcases exists_ne (0 : E) with ⟨v, hv⟩
  have h0 : ⟪v, v⟫_ℝ = 0 := by
    rw [h v, Set.not_nonempty_iff_eq_empty.mp hS, finsum_mem_empty]
  exact hv (inner_self_eq_zero.mp h0)

/-- **A eutactic `ℤ`-submodule is discrete**: it has a minimal vector when `E ≠ 0`, hence a
positive minimum. -/
lemma IsEutactic.discreteTopology (h : IsEutactic L) : DiscreteTopology L := by
  rcases subsingleton_or_nontrivial E with _ | _
  · infer_instance
  · exact discreteTopology_of_minimum_pos
      (minimum_pos_of_mem_minimalVectors h.nonempty_minimalVectors.some_mem)

variable [FiniteDimensional ℝ E]

/-- **A eutactic `ℤ`-submodule has full rank**: its minimal vectors span `E`. -/
lemma IsEutactic.isZLattice [DiscreteTopology L] (h : IsEutactic L) : IsZLattice ℝ L :=
  ⟨eq_top_iff.mpr <| h.span_minimalVectors ▸ Submodule.span_mono fun _ hx ↦ hx.1⟩

/-- **A eutactic lattice is well-rounded** (LMFDB `lattice.eutactic`, `lattice.well_rounded`): the
sublattice spanned by the minimal vectors of a eutactic lattice `L` has finite index in `L`. -/
lemma IsEutactic.relIndex_span_minimalVectors_ne_zero (h : IsEutactic L) :
    (Submodule.span ℤ (minimalVectors L)).toAddSubgroup.relIndex L.toAddSubgroup ≠ 0 := by
  have hd : DiscreteTopology L := h.discreteTopology
  have hz : IsZLattice ℝ L := h.isZLattice
  exact ZLattice.relIndex_span_minimalVectors_ne_zero h.span_minimalVectors

/-- **A eutactic lattice is determined up to similarity by its minimal vectors** (LMFDB
`lattice.eutactic`): if `L` and `M` are eutactic, and a linear bijection `ψ` carries `L` onto `M`
and the minimal vectors of `L` onto those of `M`, then `L` and `M` are similar; `ψ` is a similitude
of ratio `min(M) / min(L)` (`LinearMap.inner_map_map_eq_of_forall_inner_self_eq`). -/
lemma IsEutactic.isSimilarLattice_of_image_eq (hL : IsEutactic L) (hM : IsEutactic M)
    (ψ : E ≃ₗ[ℝ] F) (hLM : L.map (ψ.restrictScalars ℤ).toLinearMap = M)
    (hS : ψ '' minimalVectors L = minimalVectors M) :
    BilinForm.IsSimilarLattice (innerₗ E) L (innerₗ F) M := by
  rcases subsingleton_or_nontrivial E with _ | _
  · refine BilinForm.isSimilarLattice_of_map_eq ψ one_pos (fun v w ↦ ?_) hLM
    rw [Subsingleton.elim v 0, map_zero, inner_zero_left, inner_zero_left, mul_zero]
  have hF : FiniteDimensional ℝ F := ψ.finiteDimensional
  have hfin : (minimalVectors L).Finite := finite_minimalVectors
  have hψS (x : E) (hx : x ∈ minimalVectors L) : ψ x ∈ minimalVectors M :=
    hS ▸ Set.mem_image_of_mem ψ hx
  rcases hL.nonempty_minimalVectors with ⟨x₀, hx₀⟩
  have hm : 0 < minimum L := minimum_pos_of_mem_minimalVectors hx₀
  have hm' : 0 < minimum M := minimum_pos_of_mem_minimalVectors (hψS x₀ hx₀)
  rcases hL with ⟨c, -, hc⟩
  rcases hM with ⟨d, -, hd⟩
  refine BilinForm.isSimilarLattice_of_map_eq ψ (pow_pos (div_pos hm' hm) 2)
    (LinearMap.inner_map_map_eq_of_forall_inner_self_eq (d := fun x ↦ d (ψ x)) ψ.injective
      (fun v ↦ (hc v).trans (finsum_mem_eq_finite_toFinset_sum _ hfin)) (fun w ↦ ?_)
      fun x hx ↦ ?_) hLM
  · rw [hd w, ← hS, finsum_mem_image ψ.injective.injOn, finsum_mem_eq_finite_toFinset_sum _ hfin]
    rfl
  · have hxS : x ∈ minimalVectors L := hfin.mem_toFinset.mp hx
    rw [LinearEquiv.coe_coe, (hψS x hxS).2.2, hxS.2.2, div_mul_cancel₀ _ hm.ne']

/-- **A strongly eutactic lattice is arithmetic** (LMFDB `lattice.eutactic`, `lattice.arithmetic`):
for some real `r > 0`, the inner products of the vectors of a strongly eutactic lattice `L`,
multiplied by `r`, are integers. If `⟪v, v⟫ = c ∑ₓ ⟪v, x⟫²`, the Gram matrix `G` of a `ℤ`-basis of
`L` satisfies `c G N = 1`, with `N = ∑ₓ aₓ aₓᵀ` for the integral coordinate vectors `aₓ` of the
minimal vectors, so `c det(N) G` is the integral matrix `adj(N)`, and `r = |c det N|` works. -/
lemma IsStronglyEutactic.isArithmetic (h : IsStronglyEutactic L) : IsArithmetic L := by
  classical
  have hd : DiscreteTopology L := h.isEutactic.discreteTopology
  have hz : IsZLattice ℝ L := h.isEutactic.isZLattice
  rcases h with ⟨c, hc, h⟩
  have hfin : (minimalVectors L).Finite := finite_minimalVectors
  let b : Basis (Free.ChooseBasisIndex ℤ L) ℤ L := Free.chooseBasis ℤ L
  let e : Basis (Free.ChooseBasisIndex ℤ L) ℝ E := b.ofZLatticeBasis ℝ L
  have hpol (u v : E) : ⟪u, v⟫_ℝ = ∑ x ∈ hfin.toFinset, c * (⟪u, x⟫_ℝ * ⟪v, x⟫_ℝ) :=
    real_inner_eq_sum_of_forall_inner_self_eq (fun v ↦ by
      rw [h v, finsum_mem_eq_finite_toFinset_sum _ hfin, Finset.mul_sum]) u v
  have hframe (v : E) : v = ∑ x ∈ hfin.toFinset, (c * ⟪v, x⟫_ℝ) • x := by
    refine ext_inner_left ℝ fun u ↦ ?_
    rw [hpol u v, inner_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [real_inner_smul_right]
    ring1
  have hint (x : E) (hx : x ∈ L) (i : Free.ChooseBasisIndex ℤ L) : e.repr x i = b.repr ⟨x, hx⟩ i :=
    b.ofZLatticeBasis_repr_apply ℝ L ⟨x, hx⟩ i
  let G : Matrix (Free.ChooseBasisIndex ℤ L) (Free.ChooseBasisIndex ℤ L) ℝ :=
    .of fun i j ↦ ⟪e i, e j⟫_ℝ
  let N : Matrix (Free.ChooseBasisIndex ℤ L) (Free.ChooseBasisIndex ℤ L) ℝ :=
    .of fun j k ↦ ∑ x ∈ hfin.toFinset, e.repr x j * e.repr x k
  have hinner (i : Free.ChooseBasisIndex ℤ L) (x : E) : ⟪e i, x⟫_ℝ = ∑ j, e.repr x j * G i j := by
    conv_lhs => rw [← e.sum_repr x]
    rw [inner_sum]
    exact Finset.sum_congr rfl fun j _ ↦ real_inner_smul_right _ _ _
  have hGN : (c • G) * N = 1 := by
    ext i k
    have h1 : e.repr (e i) k = ∑ x ∈ hfin.toFinset, c * ⟪e i, x⟫_ℝ * e.repr x k := by
      conv_lhs => rw [hframe (e i)]
      rw [map_sum, Finsupp.finsetSum_apply]
      exact Finset.sum_congr rfl fun x _ ↦ by rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
    rw [e.repr_self, Finsupp.single_apply] at h1
    rw [Matrix.mul_apply, Matrix.one_apply, h1]
    simp only [Matrix.smul_apply, N, Matrix.of_apply, hinner i, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring1
  have hdet : N.det ≠ 0 := Matrix.det_ne_zero_of_left_inverse hGN
  have hNZ (j k : Free.ChooseBasisIndex ℤ L) : N j k ∈ (Int.castRingHom ℝ).range := by
    refine Subring.sum_mem _ fun x hx ↦ ?_
    have hxL : x ∈ L := (hfin.mem_toFinset.mp hx).1
    exact Subring.mul_mem _ ⟨_, (hint x hxL j).symm⟩ ⟨_, (hint x hxL k).symm⟩
  choose Z hZ using hNZ
  have hNmap : N = (Int.castRingHom ℝ).mapMatrix (Matrix.of Z) :=
    Matrix.ext fun j k ↦ (hZ j k).symm
  have hadj : (c * N.det) • G = (Int.castRingHom ℝ).mapMatrix (Matrix.of Z).adjugate := by
    rw [RingHom.map_adjugate, ← hNmap, ← one_mul N.adjugate, ← hGN, Matrix.mul_assoc,
      Matrix.mul_adjugate, Matrix.mul_smul, Matrix.mul_one, smul_smul, mul_comm]
  have hGZ (i j : Free.ChooseBasisIndex ℤ L) :
      c * N.det * ⟪e i, e j⟫_ℝ = ((Matrix.of Z).adjugate i j : ℝ) :=
    congrFun₂ hadj i j
  have hcoord (x y : E) : ⟪x, y⟫_ℝ = ∑ i, ∑ j, e.repr x i * e.repr y j * ⟪e i, e j⟫_ℝ := by
    conv_lhs => rw [← e.sum_repr x, ← e.sum_repr y]
    rw [sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [real_inner_smul_left, real_inner_smul_right]
    ring1
  have harith (x : E) (hx : x ∈ L) (y : E) (hy : y ∈ L) : ∃ n : ℤ, c * N.det * ⟪x, y⟫_ℝ = n := by
    refine ⟨∑ i, ∑ j, b.repr ⟨x, hx⟩ i * b.repr ⟨y, hy⟩ j * (Matrix.of Z).adjugate i j, ?_⟩
    rw [hcoord, Finset.mul_sum]
    push_cast
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← hGZ, hint x hx, hint y hy]
    ring1
  refine ⟨|c * N.det|, abs_pos.mpr (mul_ne_zero hc.ne' hdet), fun x hx y hy ↦ ?_⟩
  rcases harith x hx y hy with ⟨n, hn⟩
  rcases abs_choice (c * N.det) with h' | h'
  · exact ⟨n, by rw [h', hn]⟩
  · exact ⟨-n, by rw [h', neg_mul, hn, Int.cast_neg]⟩

/-- **A strongly eutactic lattice is similar to an integral lattice** (LMFDB `lattice.eutactic`,
`lattice.arithmetic`, `lattice.similarity`): a strongly eutactic lattice `L` of `E` is similar to a
lattice `K` of `E`, finitely generated and discrete, whose inner products are integers. -/
lemma IsStronglyEutactic.exists_isIntegralLattice_isSimilarLattice (h : IsStronglyEutactic L) :
    ∃ K : Submodule ℤ E, K.FG ∧ DiscreteTopology K ∧ BilinForm.IsIntegralLattice (innerₗ E) K ∧
      BilinForm.IsSimilarLattice (innerₗ E) L (innerₗ E) K := by
  have hd : DiscreteTopology L := h.isEutactic.discreteTopology
  have hz : IsZLattice ℝ L := h.isEutactic.isZLattice
  exact (BilinForm.isArithmeticLattice_iff (ZLattice.FG ℝ L)).mp h.isArithmetic

end ZLattice
