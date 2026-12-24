import LeanBridge.ForMathlib.AlgebraicGeometry.AbelianVariety.Isogenous
import TauCeti.AlgebraicGeometry.AbelianVariety.DimensionZero
import TauCeti.AlgebraicGeometry.AbelianVariety.Product
import TauCeti.AlgebraicGeometry.Morphisms.LocallyQuasiFinite
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Simple abelian varieties

An abelian variety is simple if it is nonzero and not isogenous to a product of abelian varieties
of lower dimension, and geometrically simple if it stays simple over an algebraic closure of its
base field.

The products are those of all finite lists of abelian varieties of lower dimension, and, as in LMFDB
`av.isogeny`, two abelian varieties are isogenous if there is an isogeny between them, so simplicity
excludes isogenies in both directions. In particular there is no isogeny from a simple abelian
variety to a product of two abelian varieties of lower dimension. Every abelian variety of dimension
one, such as the abelian variety `WeierstrassCurve.toAbelianVariety` of an elliptic curve, is simple
and geometrically simple.

## Main definitions

* `TauCeti.AlgebraicGeometry.AbelianVariety.listProd`: the product `B₁ × (B₂ × ⋯ × (Bₙ × 0))` of a
  list of abelian varieties.
* `LeanBridge.AbelianVariety.IsSimple` (LMFDB `ag.simple`, `av.simple`).
* `TauCeti.AlgebraicGeometry.AbelianVariety.IsGeometricallySimple` (LMFDB `ag.geom_simple`,
  `av.geometrically_simple`).

## Main results

* `LeanBridge.AbelianVariety.not_isSimple_trivial`: the trivial abelian variety is not simple.
* `LeanBridge.AbelianVariety.isSimple_congr` and
  `TauCeti.AlgebraicGeometry.AbelianVariety.isGeometricallySimple_congr`: simplicity and geometric
  simplicity only depend on the isomorphism class of the abelian variety.
* `LeanBridge.AbelianVariety.IsSimple.not_isIsogenous_prod`: there is no isogeny from a simple
  abelian variety to a product of two abelian varieties of lower dimension.
* `LeanBridge.AbelianVariety.isSimple_of_dim_eq_one` and
  `TauCeti.AlgebraicGeometry.AbelianVariety.isGeometricallySimple_of_dim_eq_one`: an abelian variety
  of dimension one is simple and geometrically simple.

## Implementation notes

`IsSimple` is the LMFDB's notion, in the namespace `LeanBridge.AbelianVariety`, apart from Tau
Ceti's `TauCeti.AlgebraicGeometry.AbelianVariety.IsSimple` (no abelian subvariety other than `0`
and `A`): the two agree through Poincaré's complete reducibility, which is not formalised.
-/

open CategoryTheory Limits AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry.AbelianVariety

variable {K : Type u} [Field K] {A B C : AbelianVariety K} (l : List (AbelianVariety K))

variable (K) in
/-- The **product** `B₁ × (B₂ × ⋯ × (Bₙ × 0))` of a list `[B₁, …, Bₙ]` of abelian varieties over
`K`, the trivial abelian variety for the empty list. -/
noncomputable def listProd : List (AbelianVariety K) → AbelianVariety K
  | [] => trivial K
  | B :: l => B.prod (listProd l)

@[simp]
lemma listProd_nil : listProd K [] = trivial K :=
  rfl

@[simp]
lemma listProd_cons : listProd K (B :: l) = B.prod (listProd K l) :=
  rfl

lemma dim_listProd : (listProd K l).dim = (l.map dim).sum := by
  induction l with
  | nil => exact dim_trivial K
  | cons B l ih => simp [ih]

variable (B C) in
/-- The product `B × C` of two abelian varieties is isomorphic to the product `B × (C × 0)` of the
list `[B, C]`. -/
noncomputable def prodIsoListProd : B.prod C ≅ listProd K [B, C] where
  hom := prod.lift (prod.fst B C) (prod.lift (prod.snd B C) (toTrivial _))
  inv := prod.lift (prod.fst _ _) (prod.snd _ _ ≫ prod.fst _ _)
  hom_inv_id := prod.hom_ext (by simp) (by simp [← Category.assoc])
  inv_hom_id := prod.hom_ext (by simp) <| prod.hom_ext (by simp) ((isTerminalTrivial K).hom_ext _ _)

lemma IsIsogeny.dim_le {f : A ⟶ B} (hf : IsIsogeny f) : A.dim ≤ B.dim :=
  have : IsFinite (Hom.toSchemeHom f) := hf.isFinite
  (Hom.toSchemeHom f).topologicalKrullDim_le

lemma dim_baseChange (L : Type u) [Field L] [Algebra K L] : (A.baseChange L).dim = A.dim :=
  (A.baseChange_dim L).trans <| topologicalKrullDim_pullback_Spec_map_of_field A.toOver.hom

end TauCeti.AlgebraicGeometry.AbelianVariety

open TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.AbelianVariety

namespace LeanBridge.AbelianVariety

variable {K : Type u} [Field K] {A B C : AbelianVariety K}

variable (A) in
/-- An abelian variety `A` over `K` is **simple** (LMFDB `ag.simple`, `av.simple`) if it is nonzero
and not isogenous to a product of abelian varieties of lower dimension: for every list `[B₁, …, Bₙ]`
of abelian varieties of dimension less than that of `A`, there is no isogeny from `A` to their
product `B₁ × ⋯ × Bₙ` (`listProd`), and none from their product to `A`.

Two abelian varieties are isogenous if there is an isogeny between them (LMFDB `av.isogeny`), so
both directions are excluded. The symmetry of being isogenous, proved only over a field of
characteristic zero (`IsIsogenous.symm`), would make either one enough. -/
def IsSimple : Prop :=
  ¬IsZero A ∧ ∀ l : List (AbelianVariety K), (∀ B ∈ l, B.dim < A.dim) →
    ¬IsIsogenous A (listProd K l) ∧ ¬IsIsogenous (listProd K l) A

lemma IsSimple.not_isZero (hA : IsSimple A) : ¬IsZero A :=
  hA.1

/-- The trivial abelian variety is not simple. -/
lemma not_isSimple_trivial : ¬IsSimple (trivial K) :=
  fun h ↦ h.not_isZero (isZeroTrivial K)

lemma IsSimple.of_iso (e : A ≅ B) (hA : IsSimple A) : IsSimple B :=
  ⟨fun hB ↦ hA.1 (hB.of_iso e), fun l hl ↦ (hA.2 l fun D hD ↦ dim_eq_of_iso e ▸ hl D hD).imp
    (isIsogenous_congr e (.refl _)).not.mp (isIsogenous_congr (.refl _) e).not.mp⟩

/-- Simplicity only depends on the isomorphism class of the abelian variety. -/
lemma isSimple_congr (e : A ≅ B) : IsSimple A ↔ IsSimple B :=
  ⟨.of_iso e, .of_iso e.symm⟩

/-- **There is no isogeny from a simple abelian variety to a product of two abelian varieties of
lower dimension.** -/
lemma IsSimple.not_isIsogenous_prod (hA : IsSimple A) (hB : B.dim < A.dim) (hC : C.dim < A.dim) :
    ¬IsIsogenous A (B.prod C) :=
  (isIsogenous_congr (.refl A) (prodIsoListProd B C)).not.mpr (hA.2 [B, C] <| by simp [hB, hC]).1

/-- **An abelian variety of dimension one is simple**, for instance the abelian variety of an
elliptic curve. A product of abelian varieties of dimension zero has dimension zero, so it is a
single point: an isogeny to it would lower the dimension, and an isogeny from it would not be
surjective. -/
lemma isSimple_of_dim_eq_one (hA : A.dim = 1) : IsSimple A := by
  refine ⟨fun h ↦ zero_ne_one <| ((isZero_iff_dim_eq_zero A).mp h).symm.trans hA, fun l hl ↦ ?_⟩
  have hP : (listProd K l).dim = 0 := by
    refine (dim_listProd l).trans <| List.sum_eq_zero <| List.forall_mem_map.mpr fun D hD ↦ ?_
    have hD1 : D.dim < 1 := hA ▸ hl D hD
    rw [← finrank_tangentSpace_eq_dim] at hD1 ⊢
    exact_mod_cast Nat.lt_one_iff.mp (mod_cast hD1)
  refine ⟨fun ⟨_, hf⟩ ↦ zero_lt_one.not_ge (hA ▸ hP ▸ hf.dim_le), fun ⟨_, hg⟩ ↦ ?_⟩
  have : Subsingleton (listProd K l).toScheme := topologicalKrullDim_eq_zero_iff_subsingleton.mp hP
  have : Subsingleton A.toScheme := hg.surjective.surj.subsingleton
  exact zero_ne_one <| (topologicalKrullDim_eq_zero_iff_subsingleton.mpr this).symm.trans hA

end LeanBridge.AbelianVariety

open LeanBridge AbelianVariety

namespace TauCeti.AlgebraicGeometry.AbelianVariety

variable {K : Type u} [Field K] {A B : AbelianVariety K}

variable (A) in
/-- An abelian variety `A` over `K` is **geometrically simple** (LMFDB `ag.geom_simple`,
`av.geometrically_simple`), or absolutely simple, if its base change to the algebraic closure of `K`
is simple. -/
def IsGeometricallySimple : Prop :=
  IsSimple (A.baseChange (AlgebraicClosure K))

lemma IsGeometricallySimple.of_iso (e : A ≅ B) (h : A.IsGeometricallySimple) :
    B.IsGeometricallySimple :=
  IsSimple.of_iso ((baseChangeFunctor (AlgebraicClosure K)).mapIso e) h

/-- Geometric simplicity only depends on the isomorphism class of the abelian variety. -/
lemma isGeometricallySimple_congr (e : A ≅ B) : A.IsGeometricallySimple ↔ B.IsGeometricallySimple :=
  ⟨.of_iso e, .of_iso e.symm⟩

/-- **An abelian variety of dimension one is geometrically simple**, for instance the abelian
variety of an elliptic curve: its base change to the algebraic closure has dimension one too. -/
lemma isGeometricallySimple_of_dim_eq_one (hA : A.dim = 1) : A.IsGeometricallySimple :=
  isSimple_of_dim_eq_one <| (dim_baseChange _).trans hA

end TauCeti.AlgebraicGeometry.AbelianVariety
