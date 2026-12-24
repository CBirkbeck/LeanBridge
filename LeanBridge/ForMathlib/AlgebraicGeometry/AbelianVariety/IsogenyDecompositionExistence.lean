import LeanBridge.ForMathlib.AlgebraicGeometry.AbelianVariety.IsogenyClass
import LeanBridge.ForMathlib.AlgebraicGeometry.AbelianVariety.IsogenyDecomposition

/-!
# Existence of isogeny decompositions

Over a field of characteristic zero, every abelian variety is isogenous to a product of simple
abelian varieties, its isogeny factors (LMFDB `av.decomposition`). Simple is the LMFDB's notion
`LeanBridge.AbelianVariety.IsSimple`: nonzero and not isogenous to a product of abelian varieties of
lower dimension. The proof needs neither polarisations nor Poincaré's complete reducibility theorem.
By induction on the dimension, an abelian variety `A` without an isogeny decomposition is nonzero,
since the trivial abelian variety has the empty one. It is isogenous in neither direction to a
product of abelian varieties of lower dimension, since such a product has an isogeny decomposition,
the concatenation of those of its factors. So `A` is simple, and `[A]` is an isogeny decomposition
of `A` after all.

Characteristic zero is used only through the symmetry of being isogenous
(`TauCeti.AlgebraicGeometry.AbelianVariety.IsIsogenous.symm`), which turns an isogeny from a product
to `A` into one from `A` to the product: over any field over which being isogenous is symmetric,
every abelian variety has an isogeny decomposition. Over a field of characteristic `p > 0` this
symmetry is not proved for the isogenies of degree divisible by `p`. Nor is the uniqueness of the
isogeny factors up to isogeny and order, which needs Poincaré's theorem.

Over every field, the product of two isogenies is an isogeny, because finite surjective morphisms of
schemes are stable under base change and composition. So products of isogenous abelian varieties are
isogenous, and the concatenation of isogeny decompositions of two abelian varieties is an isogeny
decomposition of their product. In particular, for an abelian variety `E` of dimension one, such as
an elliptic curve, `[E, E]` is an isogeny decomposition of `E × E` with two isogenous factors:
isogeny factors come with multiplicities.

## Main definitions

* `LeanBridge.AbelianVariety.prodMap`: the product `f × g : B × C ⟶ B' × C'` of two homomorphisms.
* `LeanBridge.AbelianVariety.prodTrivialIso`, `LeanBridge.AbelianVariety.trivialProdIso` and
  `LeanBridge.AbelianVariety.prodAssocIso`: the unit and associativity isomorphisms of products of
  abelian varieties.

## Main results

* `LeanBridge.AbelianVariety.isIsogeny_prodMap` (LMFDB `g2c.decomposition`): the product of two
  isogenies is an isogeny.
* `LeanBridge.AbelianVariety.isIsogenous_prod` (LMFDB `av.decomposition`, `g2c.decomposition`):
  products of isogenous abelian varieties are isogenous.
* `LeanBridge.AbelianVariety.isIsogenous_prod_self` (LMFDB `g2c.decomposition`): if `A` is isogenous
  to `B × C` and `C` to `B`, then `A` is isogenous to `B × B`.
* `LeanBridge.AbelianVariety.isIsogenyDecomposition_prod_append` (LMFDB `av.decomposition`): the
  concatenation of isogeny decompositions of `B` and `C` is an isogeny decomposition of `B × C`.
* `LeanBridge.AbelianVariety.isIsogenyDecomposition_prod` (LMFDB `av.decomposition`): `[B, C]` is an
  isogeny decomposition of `B × C` for simple `B` and `C`.
* `LeanBridge.AbelianVariety.exists_isIsogenyDecomposition_of_symmetric` (LMFDB `av.decomposition`):
  if being isogenous is symmetric over `K`, then every abelian variety over `K` has an isogeny
  decomposition.
* `LeanBridge.AbelianVariety.exists_isIsogenyDecomposition` (LMFDB `av.decomposition`): every
  abelian variety over a field of characteristic zero has an isogeny decomposition.
-/

open CategoryTheory TauCeti AlgebraicGeometry AbelianVariety

universe u

namespace LeanBridge.AbelianVariety

variable {K : Type u} [Field K] {A B B' C C' D : AbelianVariety K} {f : B ⟶ B'} {g : C ⟶ C'}
  {l₁ l₂ : List (AbelianVariety K)}

variable (f g) in
/-- The **product** `f × g : B × C ⟶ B' × C'` of two homomorphisms of abelian varieties, the pairing
of `B × C ⟶ B ⟶ B'` and `B × C ⟶ C ⟶ C'`. -/
noncomputable def prodMap : B.prod C ⟶ B'.prod C' :=
  prod.lift (prod.fst B C ≫ f) (prod.snd B C ≫ g)

variable (B) in
/-- The isomorphism `B × 0 ≅ B` of the product with the trivial abelian variety, given by the first
projection. -/
noncomputable def prodTrivialIso : B.prod (trivial K) ≅ B where
  hom := prod.fst _ _
  inv := prod.lift (𝟙 B) (toTrivial B)
  hom_inv_id := prod.hom_ext (by simp) ((isTerminalTrivial K).hom_ext _ _)

variable (B) in
/-- The isomorphism `0 × B ≅ B` of the product with the trivial abelian variety, given by the second
projection. -/
noncomputable def trivialProdIso : (trivial K).prod B ≅ B where
  hom := prod.snd _ _
  inv := prod.lift (toTrivial B) (𝟙 B)
  hom_inv_id := prod.hom_ext ((isTerminalTrivial K).hom_ext _ _) (by simp)

variable (B C D) in
/-- The associativity isomorphism `(B × C) × D ≅ B × (C × D)` of products of abelian varieties. -/
noncomputable def prodAssocIso : (B.prod C).prod D ≅ B.prod (C.prod D) where
  hom := prod.lift (prod.fst _ _ ≫ prod.fst _ _) (prod.lift (prod.fst _ _ ≫ prod.snd _ _)
    (prod.snd _ _))
  inv := prod.lift (prod.lift (prod.fst _ _) (prod.snd _ _ ≫ prod.fst _ _))
    (prod.snd _ _ ≫ prod.snd _ _)
  hom_inv_id := by ext <;> simp [← Category.assoc]
  inv_hom_id := by ext <;> simp [← Category.assoc]

/-- **The product of two isogenies is an isogeny** (LMFDB `g2c.decomposition`), over every field:
the morphism of schemes underlying `f × g` is the morphism of fibre products over `Spec K` induced
by those of `f` and `g`, and finite surjective morphisms of schemes are stable under base change and
composition. -/
lemma isIsogeny_prodMap (hf : IsIsogeny f) (hg : IsIsogeny g) : IsIsogeny (prodMap f g) :=
  have : (@IsFinite ⊓ @Surjective : MorphismProperty Scheme).IsStableUnderBaseChange := .inf
  have : (@IsFinite ⊓ @Surjective : MorphismProperty Scheme).IsMultiplicative := .inf
  MorphismProperty.pullbackMap (P := @IsFinite ⊓ @Surjective) hf hg (Hom.toOverHom f).w.symm
    (Hom.toOverHom g).w.symm

/-- **Products of isogenous abelian varieties are isogenous** (LMFDB `av.decomposition`,
`g2c.decomposition`), over every field: if `B` is isogenous to `B'` and `C` to `C'`, then `B × C` is
isogenous to `B' × C'`, through the product of the two isogenies. -/
lemma isIsogenous_prod (hB : IsIsogenous B B') (hC : IsIsogenous C C') :
    IsIsogenous (B.prod C) (B'.prod C') :=
  hB.elim fun _ hf ↦ hC.elim fun _ hg ↦ (isIsogeny_prodMap hf hg).isIsogenous

/-- **If `A` is isogenous to `B × C` and `C` to `B`, then `A` is isogenous to `B × B`** (LMFDB
`g2c.decomposition`), over every field. Over a field of characteristic zero, being isogenous is
symmetric (`TauCeti.AlgebraicGeometry.AbelianVariety.IsIsogenous.symm`), so it is enough there that
`B` and `C` are isogenous in either direction. -/
lemma isIsogenous_prod_self (hA : IsIsogenous A (B.prod C)) (hC : IsIsogenous C B) :
    IsIsogenous A (B.prod B) :=
  hA.trans <| isIsogenous_prod (.refl B) hC

variable (l₁ l₂) in
lemma isIsogenous_listProd_append :
    IsIsogenous ((listProd K l₁).prod (listProd K l₂)) (listProd K (l₁ ++ l₂)) := by
  induction l₁ with
  | nil => exact .of_iso (trivialProdIso _)
  | cons B l₁ ih => exact .trans (.of_iso (prodAssocIso _ _ _)) (isIsogenous_prod (.refl B) ih)

lemma isIsogenyDecomposition_singleton (hA : IsSimple A) : A.IsIsogenyDecomposition [A] :=
  ⟨List.forall_mem_singleton.mpr hA, .of_iso (prodTrivialIso A).symm⟩

/-- **The concatenation of isogeny decompositions of `B` and `C` is an isogeny decomposition of
`B × C`** (LMFDB `av.decomposition`), over every field: `B × C` is isogenous to the product of the
two products of factors, which is isomorphic to the product of the concatenated list. -/
lemma isIsogenyDecomposition_prod_append (hB : B.IsIsogenyDecomposition l₁)
    (hC : C.IsIsogenyDecomposition l₂) : (B.prod C).IsIsogenyDecomposition (l₁ ++ l₂) :=
  ⟨List.forall_mem_append.mpr ⟨hB.1, hC.1⟩, (isIsogenous_prod hB.2 hC.2).trans <|
    isIsogenous_listProd_append l₁ l₂⟩

/-- **`[B, C]` is an isogeny decomposition of `B × C` for simple `B` and `C`** (LMFDB
`av.decomposition`), over every field. For `B = C`, for instance an elliptic curve, the two isogeny
factors of `B × B` are isogenous: isogeny factors come with multiplicities. -/
lemma isIsogenyDecomposition_prod (hB : IsSimple B) (hC : IsSimple C) :
    (B.prod C).IsIsogenyDecomposition [B, C] :=
  ⟨by simp [hB, hC], .of_iso (prodIsoListProd B C)⟩

lemma exists_isIsogenyDecomposition_listProd (h : ∀ B ∈ l₁, ∃ l, B.IsIsogenyDecomposition l) :
    ∃ l, (listProd K l₁).IsIsogenyDecomposition l := by
  induction l₁ with
  | nil => exact ⟨[], isIsogenyDecomposition_trivial_nil⟩
  | cons B l₁ ih =>
    rcases List.forall_mem_cons.mp h with ⟨⟨l, hl⟩, h⟩
    rcases ih h with ⟨l', hl'⟩
    exact ⟨l ++ l', isIsogenyDecomposition_prod_append hl hl'⟩

variable (A) in
/-- **Every abelian variety has an isogeny decomposition over a field over which being isogenous is
symmetric** (LMFDB `av.decomposition`). By induction on the dimension: an abelian variety without
one is nonzero, and for every list of abelian varieties of lower dimension, which have isogeny
decompositions, it is isogenous to their product in neither direction, so it is simple, and then it
is its own isogeny decomposition. -/
lemma exists_isIsogenyDecomposition_of_symmetric
    (hK : ∀ B C : AbelianVariety K, IsIsogenous B C → IsIsogenous C B) :
    ∃ l, A.IsIsogenyDecomposition l := by
  induction A using (InvImage.wf dim wellFounded_lt).induction with | _ A ih =>
  by_contra hA
  refine hA ⟨[A], isIsogenyDecomposition_singleton ⟨fun h0 ↦ hA ?_, fun l hl ↦ ?_⟩⟩
  · exact ⟨[], List.forall_mem_nil _, .of_iso (h0.iso (isZeroTrivial K))⟩
  · have h : ¬IsIsogenous A (listProd K l) := fun h ↦ hA <|
      (exists_isIsogenyDecomposition_listProd fun B hB ↦ ih B (hl B hB)).imp fun _ hL ↦
        ⟨hL.1, h.trans hL.2⟩
    exact ⟨h, h ∘ hK _ _⟩

variable (A) [CharZero K] in
/-- **Every abelian variety over a field of characteristic zero has an isogeny decomposition**
(LMFDB `av.decomposition`): it is isogenous to a product `B₁ × ⋯ × Bₙ` of simple abelian varieties,
since being isogenous is symmetric in characteristic zero
(`TauCeti.AlgebraicGeometry.AbelianVariety.IsIsogenous.symm`). Its uniqueness up to isogeny and
order, Poincaré's complete reducibility theorem, is not formalised. -/
lemma exists_isIsogenyDecomposition : ∃ l, A.IsIsogenyDecomposition l :=
  exists_isIsogenyDecomposition_of_symmetric A fun _ _ ↦ IsIsogenous.symm

end LeanBridge.AbelianVariety
