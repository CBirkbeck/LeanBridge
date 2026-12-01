import LeanBridge.ForMathlib.Algebra.Module.ZLattice.EutacticArithmetic
import LeanBridge.ForMathlib.Algebra.Module.ZLattice.PerfectFinite

/-!
# Ash's finiteness theorem for eutactic lattices

There are only finitely many similarity classes of eutactic lattices of `ℝⁿ` (LMFDB
`lattice.eutactic`), for every `n`.

Voronoi's proof of the finiteness of the similarity classes of perfect lattices
(`ZLattice.finite_quotient_perfectSimilaritySetoid`) uses only two properties of perfect lattices:
their minimal vectors span `ℝⁿ`, and a linear bijection carrying such a lattice `L` onto another one
`L'` and the minimal vectors of `L` onto those of `L'` is a similitude. Eutactic lattices have both:
they are well-rounded, and a eutactic lattice is determined up to similarity by its minimal vectors
among the eutactic lattices (`ZLattice.IsEutactic.isSimilarLattice_of_image_eq`). So the same
argument applies. Choose a basis `b` of `ℝⁿ` consisting of minimal vectors of `L`; the coordinate
vectors in `b` of the minimal vectors of `L`, and of the vectors of `L` with coordinates in
`[0, 1)`, lie in the finite set `ZLattice.coordBox` of dimension `n`, and they determine `L` and
its minimal vectors in the basis `b`. Two eutactic lattices with the same two sets of coordinate
vectors are carried onto each other, with their minimal vectors, by the linear map taking one basis
to the other, so they are similar. Hence there are at most as many similarity classes as pairs of
subsets of that finite set. No volume, Hermite constant or critical point of the Hermite function
is needed.

## Main definitions

* `ZLattice.eutacticSimilaritySetoid`: similarity, as an equivalence relation on the eutactic
  lattices of `ℝⁿ`.

## Main results

* `ZLattice.finite_quotient_eutacticSimilaritySetoid` (LMFDB `lattice.eutactic`): Ash's finiteness
  theorem.

## References

* A. Ash, *On eutactic forms*, Canad. J. Math. 29 (1977), 1040–1054.
* J. Martinet, *Perfect Lattices in Euclidean Spaces*, Springer, 2003.
-/

open Module

open LinearMap (BilinForm)

namespace ZLattice

variable {ι : Type*} [Fintype ι] {L L' : Submodule ℤ (EuclideanSpace ℝ ι)}

lemma exists_basis_mem_minimalVectors (h : Submodule.span ℝ (minimalVectors L) = ⊤) :
    ∃ b : Basis ι ℝ (EuclideanSpace ℝ ι), ∀ i, b i ∈ minimalVectors L := by
  rcases exists_linearIndependent ℝ (minimalVectors L) with ⟨T, hT, hspan, hli⟩
  let b₀ : Basis T ℝ (EuclideanSpace ℝ ι) := Basis.mk hli (by rw [Subtype.range_coe, hspan, h])
  refine ⟨b₀.reindex (b₀.indexEquiv (PiLp.basisFun 2 ℝ ι)), fun i ↦ ?_⟩
  rw [Basis.reindex_apply, Basis.coe_mk]
  exact hT (Subtype.coe_prop _)

lemma IsEutactic.isSimilarLattice_of_coord_eq (h : IsEutactic L) (h' : IsEutactic L')
    {b b' : Basis ι ℝ (EuclideanSpace ℝ ι)} (hb : ∀ i, b i ∈ minimalVectors L)
    (hb' : ∀ i, b' i ∈ minimalVectors L')
    (hA : b.equivFun '' (L : Set (EuclideanSpace ℝ ι)) ∩ coordBox ι =
      b'.equivFun '' (L' : Set (EuclideanSpace ℝ ι)) ∩ coordBox ι)
    (hB : b.equivFun '' minimalVectors L = b'.equivFun '' minimalVectors L') :
    BilinForm.IsSimilarLattice (innerₗ (EuclideanSpace ℝ ι)) L (innerₗ (EuclideanSpace ℝ ι))
      L' := by
  have himg {A A' : Set (EuclideanSpace ℝ ι)} (hAA' : b.equivFun '' A = b'.equivFun '' A') :
      b.equivFun.trans b'.equivFun.symm '' A = A' :=
    (Set.image_comp b'.equivFun.symm b.equivFun A).trans
      ((congrArg (b'.equivFun.symm '' ·) hAA').trans (b'.equivFun.toEquiv.symm_image_image A'))
  refine h.isSimilarLattice_of_image_eq h' (b.equivFun.trans b'.equivFun.symm)
    (SetLike.coe_injective <| (Submodule.map_coe _ L).trans (himg (Set.ext fun t ↦ ?_))) (himg hB)
  rw [mem_image_equivFun_iff b hb, mem_image_equivFun_iff b' hb', hA]

variable (ι) in
/-- **Similarity of eutactic lattices**: the equivalence relation of similarity (LMFDB
`lattice.similarity`, `LinearMap.BilinForm.IsSimilarLattice`) on the eutactic lattices of `ℝⁿ`
(LMFDB `lattice.eutactic`). Its classes are the similarity classes of eutactic lattices of
dimension `n`. -/
def eutacticSimilaritySetoid : Setoid {L : Submodule ℤ (EuclideanSpace ℝ ι) // IsEutactic L} where
  r L M := BilinForm.IsSimilarLattice (innerₗ (EuclideanSpace ℝ ι)) L.1
    (innerₗ (EuclideanSpace ℝ ι)) M.1
  iseqv := ⟨fun L ↦ BilinForm.isSimilarLattice_refl _ L.1, fun h ↦ h.symm, fun h h' ↦ h.trans h'⟩

/-- **Ash's finiteness theorem** (LMFDB `lattice.eutactic`): there are only finitely many
similarity classes of eutactic lattices of `ℝⁿ`, for every `n`. -/
lemma finite_quotient_eutacticSimilaritySetoid :
    Finite (Quotient (eutacticSimilaritySetoid ι)) := by
  choose b hb using fun L : {L : Submodule ℤ (EuclideanSpace ℝ ι) // IsEutactic L} ↦
    exists_basis_mem_minimalVectors L.2.span_minimalVectors
  let T : Set (Set (ι → ℝ) × Set (ι → ℝ)) := 𝒫 coordBox ι ×ˢ 𝒫 coordBox ι
  have hT : Finite T := (finite_coordBox.powerset.prod finite_coordBox.powerset).to_subtype
  refine Finite.of_injective (β := T) (fun q ↦ ⟨((b q.out).equivFun ''
      (q.out.1 : Set (EuclideanSpace ℝ ι)) ∩ coordBox ι,
      (b q.out).equivFun '' minimalVectors q.out.1), Set.inter_subset_right, ?_⟩)
    fun q q' hqq' ↦ ?_
  · rintro _ ⟨z, hz, rfl⟩
    exact equivFun_mem_coordBox _ (hb _) hz.1 fun i ↦
      abs_repr_le_coordBound _ (hb _) hz.1 hz.2.2.le i
  · exact Quotient.out_equiv_out.mp <| q.out.2.isSimilarLattice_of_coord_eq q'.out.2 (hb _) (hb _)
      (congrArg (fun p ↦ p.1.1) hqq') (congrArg (fun p ↦ p.1.2) hqq')

end ZLattice
