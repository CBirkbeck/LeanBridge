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
is needed. Both theorems are cases of `ZLattice.finite_quotient_similaritySetoid`.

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
def eutacticSimilaritySetoid : Setoid {L : Submodule ℤ (EuclideanSpace ℝ ι) // IsEutactic L} :=
  similaritySetoid ι fun L ↦ IsEutactic L

/-- **Ash's finiteness theorem** (LMFDB `lattice.eutactic`): there are only finitely many
similarity classes of eutactic lattices of `ℝⁿ`, for every `n`. -/
lemma finite_quotient_eutacticSimilaritySetoid : Finite (Quotient (eutacticSimilaritySetoid ι)) :=
  finite_quotient_similaritySetoid (fun _ h ↦ h.span_minimalVectors) fun h h' ↦
    h.isSimilarLattice_of_coord_eq h'

end ZLattice
