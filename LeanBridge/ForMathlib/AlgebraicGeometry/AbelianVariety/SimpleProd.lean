import LeanBridge.ForMathlib.AlgebraicGeometry.AbelianVariety.IsogenyClass
import LeanBridge.ForMathlib.AlgebraicGeometry.AbelianVariety.Simple

/-!
# Simple abelian varieties and products of two abelian varieties

An abelian variety `A` over a field `K` decomposes (LMFDB `g2c.decomposition`) if it is isogenous to
a product `B × C` of two abelian varieties of lower positive dimension, and a nonzero abelian
variety that does not decompose is simple. LeanBridge's simple abelian varieties,
`LeanBridge.AbelianVariety.IsSimple` (LMFDB `ag.simple`, `av.simple`), are instead the nonzero ones
that are isogenous in neither direction to a product of any finite number of abelian varieties of
lower dimension. Products of two abelian varieties are enough: if `A` is nonzero, a product
`B₁ × ⋯ × Bₙ` of dimension `dim A` whose factors have lower dimension is isomorphic to a product of
two abelian varieties of lower positive dimension. Drop the factors of dimension zero before the
first factor `Bᵢ` of positive dimension, and take `Bᵢ × (Bᵢ₊₁ × ⋯ × Bₙ)`.

So over every field an abelian variety is simple exactly when it is nonzero and isogenous in neither
direction to a product of two abelian varieties of lower positive dimension. Over a field of
characteristic zero, being isogenous is symmetric
(`TauCeti.AlgebraicGeometry.AbelianVariety.IsIsogenous.symm`), so the isogenies from `A` are enough:
`A` is simple exactly when it is nonzero and does not decompose. Over a field of characteristic
`p > 0`, this last form needs the symmetry of being isogenous, which is not proved for the isogenies
of degree divisible by `p`.

## Main definitions

* `LeanBridge.AbelianVariety.prodIsoOfIsZero`: the isomorphism `D × B ≅ B` for a zero abelian
  variety `D`.

## Main results

* `LeanBridge.AbelianVariety.exists_iso_prod_of_dim_listProd_eq` (LMFDB `g2c.decomposition`): if `A`
  is nonzero, a product of abelian varieties of lower dimension that has the dimension of `A` is
  isomorphic to a product of two abelian varieties of lower positive dimension.
* `LeanBridge.AbelianVariety.isSimple_iff_forall_prod` (LMFDB `ag.simple`, `av.simple`,
  `g2c.decomposition`): over every field, an abelian variety is simple exactly when it is nonzero
  and isogenous in neither direction to a product of two abelian varieties of lower positive
  dimension.
* `LeanBridge.AbelianVariety.isSimple_iff_forall_not_isIsogenous_prod` (LMFDB `g2c.decomposition`):
  over a field of characteristic zero, an abelian variety is simple exactly when it is nonzero and
  does not decompose.
-/

open CategoryTheory TauCeti AlgebraicGeometry AbelianVariety

universe u

namespace LeanBridge.AbelianVariety

variable {K : Type u} [Field K] {A B D : AbelianVariety K} {l : List (AbelianVariety K)}

variable (B) in
/-- The isomorphism `D × B ≅ B` for a zero abelian variety `D`, equivalently one of dimension zero,
given by the second projection. -/
noncomputable def prodIsoOfIsZero (hD : Limits.IsZero D) : D.prod B ≅ B where
  hom := prod.snd D B
  inv := prod.lift (hD.from_ B) (𝟙 B)
  hom_inv_id := prod.hom_ext (hD.eq_of_tgt _ _) (by simp)

/-- **If `A` is nonzero, a product of abelian varieties of lower dimension that has the dimension of
`A` is isomorphic to a product `B × C` of two abelian varieties of lower positive dimension** (LMFDB
`g2c.decomposition`): `B` is its first factor of positive dimension, the factors before it having
dimension zero, and `C` is the product of the factors after `B`. -/
lemma exists_iso_prod_of_dim_listProd_eq (hA : ¬Limits.IsZero A) (hl : ∀ B ∈ l, B.dim < A.dim)
    (hd : (listProd K l).dim = A.dim) : ∃ B C : AbelianVariety K,
    Nonempty (listProd K l ≅ B.prod C) ∧ 0 < B.dim ∧ B.dim < A.dim ∧ 0 < C.dim ∧ C.dim < A.dim := by
  induction l with
  | nil => exact (hA <| (isZero_iff_dim_eq_zero A).mpr <| hd.symm.trans <| dim_trivial K).elim
  | cons B l ih =>
    rcases List.forall_mem_cons.mp hl with ⟨hB, hl⟩
    rw [listProd_cons, dim_prod] at hd
    rcases eq_or_ne B.dim 0 with h0 | h0
    · rcases ih hl (by rwa [h0, zero_add] at hd) with ⟨B', C, ⟨e⟩, h⟩
      exact ⟨B', C, ⟨prodIsoOfIsZero _ ((isZero_iff_dim_eq_zero B).mpr h0) ≪≫ e⟩, h⟩
    · refine ⟨B, listProd K l, ⟨.refl _⟩, ?_⟩
      simp only [← finrank_tangentSpace_eq_dim] at hd hB h0 ⊢
      norm_cast at hd hB h0 ⊢
      omega

/-- **An abelian variety is simple exactly when it is nonzero and isogenous in neither direction to
a product of two abelian varieties of lower positive dimension** (LMFDB `ag.simple`, `av.simple`,
`g2c.decomposition`), over every field. A product of abelian varieties of lower dimension that is
isogenous to `A`, in either direction, has the dimension of `A`, and it is isomorphic to such a
product of two once its factors of dimension zero before the first one of positive dimension are
dropped. -/
lemma isSimple_iff_forall_prod : IsSimple A ↔ ¬Limits.IsZero A ∧ ∀ B C : AbelianVariety K,
    0 < B.dim → B.dim < A.dim → 0 < C.dim → C.dim < A.dim → ¬IsIsogenous A (B.prod C) ∧
    ¬IsIsogenous (B.prod C) A := by
  refine ⟨fun hA ↦ ⟨hA.1, fun B C _ hB _ hC ↦ (hA.2 [B, C] <| by simp [hB, hC]).imp
    (isIsogenous_congr (.refl A) (prodIsoListProd B C)).not.mpr
    (isIsogenous_congr (prodIsoListProd B C) (.refl A)).not.mpr⟩,
    fun ⟨hA, h⟩ ↦ ⟨hA, fun _ hl ↦ ⟨fun ⟨_, hf⟩ ↦ ?_, fun ⟨_, hg⟩ ↦ ?_⟩⟩⟩
  · rcases exists_iso_prod_of_dim_listProd_eq hA hl hf.dim_eq.symm with ⟨B, C, ⟨e⟩, h₁, h₂, h₃, h₄⟩
    exact (h B C h₁ h₂ h₃ h₄).1 <| (isIsogenous_congr (.refl A) e).mp hf.isIsogenous
  · rcases exists_iso_prod_of_dim_listProd_eq hA hl hg.dim_eq with ⟨B, C, ⟨e⟩, h₁, h₂, h₃, h₄⟩
    exact (h B C h₁ h₂ h₃ h₄).2 <| (isIsogenous_congr e (.refl A)).mp hg.isIsogenous

variable [CharZero K] in
/-- **An abelian variety over a field of characteristic zero is simple exactly when it is nonzero
and does not decompose** (LMFDB `g2c.decomposition`): when it is not isogenous to a product of two
abelian varieties of lower positive dimension. Being isogenous is symmetric there
(`TauCeti.AlgebraicGeometry.AbelianVariety.IsIsogenous.symm`), so an isogeny from such a product to
`A` gives one from `A` to it. -/
lemma isSimple_iff_forall_not_isIsogenous_prod : IsSimple A ↔ ¬Limits.IsZero A ∧
    ∀ B C : AbelianVariety K, 0 < B.dim → B.dim < A.dim → 0 < C.dim → C.dim < A.dim →
    ¬IsIsogenous A (B.prod C) :=
  isSimple_iff_forall_prod.trans <| by simp [isIsogenous_comm]

end LeanBridge.AbelianVariety
