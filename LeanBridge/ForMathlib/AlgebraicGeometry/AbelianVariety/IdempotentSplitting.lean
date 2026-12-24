import LeanBridge.ForMathlib.AlgebraicGeometry.AbelianVariety.Simple
import TauCeti.AlgebraicGeometry.AbelianVariety.Hom.Torsion
import TauCeti.AlgebraicGeometry.AbelianVariety.Isogeny.Criteria
import TauCeti.AlgebraicGeometry.AbelianVariety.Isogeny.TangentSpace

/-!
# A nontrivial idempotent of the endomorphism algebra splits an abelian variety

Let `A` be an abelian variety over a field `K`, and `a` an endomorphism of `A` with `a² = N a` for
an integer `N` that is nonzero in `K`. Then `A` is isogenous, in both directions, to the product of
the images of `a` and `b = N − a`: the homomorphism `A ⟶ im a × im b` onto the two images and the
sum `im a × im b ⟶ A` of their inclusions compose, both ways, to multiplication by `N`, an isogeny.
Indeed `a b = b a = 0` and `b² = N b`, so that `a` and `b` act on `im a` as `N` and `0`, and on
`im b` as `0` and `N`: a homomorphism onto its image can be cancelled on the left (it is faithfully
flat), and the inclusion of the image on the right (it is a closed immersion).

Over a field of characteristic zero, an idempotent `e` of the rational endomorphism algebra
`End0 A = ℚ ⊗ End(A)` other than `0` and `1` has an integral multiple `a = N e` with `N ≠ 0`, an
endomorphism with `a² = N a`, and neither `a` nor `N − a` is zero. So `A` is isogenous to a product
of two abelian varieties of positive dimension, hence of lower dimension, and `A` is not simple in
the sense of LMFDB `ag.simple` (`LeanBridge.AbelianVariety.IsSimple`). This does not need Poincaré's
complete reducibility. For an abelian surface whose endomorphism algebra is a product of two nonzero
algebras or a matrix algebra of size at least two, such as `ℚ × ℚ` and `M₂(ℚ)` in LMFDB
`g2c.end_alg` or the last five cases of LMFDB `g2c.geom_end_alg` over an algebraic closure, both
factors have dimension one. In characteristic `p > 0` the argument needs multiplication by `p` to be
an isogeny, a consequence of the theorem of the cube: for the injectivity of `End(A) → End0 A`, and
for multiplication by `N` when `p` divides `N`.

Tau Ceti writes the group of homomorphisms `A ⟶ B` multiplicatively: `1` is the zero homomorphism,
`f * g` the sum, `f / g` the difference, and `mulBy A N` multiplication by `N`.

## Main definitions

* `LeanBridge.AbelianVariety.toImageProd`: the homomorphism `A ⟶ im f × im g` onto the images of two
  homomorphisms `f g : A ⟶ B`.
* `LeanBridge.AbelianVariety.fromImageProd`: the homomorphism `im f × im g ⟶ B`, the sum of the
  inclusions of the images.

## Main results

* `LeanBridge.AbelianVariety.toImageProd_comp_fromImageProd`: the composite `A ⟶ im f × im g ⟶ B` is
  `f + g`.
* `LeanBridge.AbelianVariety.fromImageProd_comp_toImageProd`: if `a² = N a`, the composite
  `im a × im (N − a) ⟶ A ⟶ im a × im (N − a)` is multiplication by `N`.
* `LeanBridge.AbelianVariety.isIsogeny_toImageProd` and
  `LeanBridge.AbelianVariety.isIsogeny_fromImageProd`: if moreover `N` is nonzero in `K`, both
  homomorphisms are isogenies.
* `LeanBridge.AbelianVariety.exists_isIsogenous_prod_of_isIdempotentElem`: in characteristic zero,
  an idempotent of `End0 A` other than `0` and `1` makes `A` isogenous to a product of two abelian
  varieties of positive dimension.
* `LeanBridge.AbelianVariety.not_isSimple_of_isIdempotentElem` (LMFDB `g2c.end_alg`): then `A` is
  not simple.
* `LeanBridge.AbelianVariety.not_isGeometricallySimple_of_isIdempotentElem` (LMFDB
  `g2c.geom_end_alg`): an idempotent of the geometric endomorphism algebra other than `0` and `1`
  makes `A` not geometrically simple.
* `LeanBridge.AbelianVariety.exists_isIsogenous_prod_of_isIdempotentElem_of_dim_eq_two`: for an
  abelian surface, both factors have dimension one.
* `LeanBridge.AbelianVariety.exists_isIsogenous_prod_of_algEquiv_prod` and
  `LeanBridge.AbelianVariety.exists_isIsogenous_prod_of_algEquiv_matrix` (LMFDB `g2c.end_alg`,
  `g2c.geom_end_alg`): an abelian surface whose endomorphism algebra is a product of two nonzero
  algebras, or a matrix algebra of size at least two, is isogenous to a product of two abelian
  varieties of dimension one.

## References

* J. S. Milne, *Abelian Varieties*, Chapter I, §10.
-/

open Algebra CategoryTheory TauCeti AlgebraicGeometry AbelianVariety

open scoped Hom

namespace LeanBridge.AbelianVariety

variable {K : Type*} [Field K] {A B C : AbelianVariety K} {f g : A ⟶ B} {a b : A ⟶ A} {N : ℤ}
  {e : End0 A} {R S n : Type*} [Semiring R] [Algebra ℚ R] [Nontrivial R] [Semiring S] [Algebra ℚ S]
  [Nontrivial S] [Fintype n] [DecidableEq n] [Nontrivial n]

variable (f g) in
/-- The homomorphism `A ⟶ im f × im g` onto the images of two homomorphisms `f g : A ⟶ B` of abelian
varieties. -/
noncomputable def toImageProd : A ⟶ (image f).prod (image g) :=
  prod.lift (toImage f) (toImage g)

variable (f g) in
/-- The homomorphism `im f × im g ⟶ B` of two homomorphisms `f g : A ⟶ B` of abelian varieties, the
sum `(x, y) ↦ x + y` of the inclusions of the images of `f` and `g`, written as a product since Tau
Ceti writes the group of homomorphisms multiplicatively. -/
noncomputable def fromImageProd : (image f).prod (image g) ⟶ B :=
  prod.fst _ _ ≫ imageι f * prod.snd _ _ ≫ imageι g

variable (f g) in
/-- **The composite `A ⟶ im f × im g ⟶ B` is `f + g`**, written `f * g` in Tau Ceti's notation. -/
lemma toImageProd_comp_fromImageProd : toImageProd f g ≫ fromImageProd f g = f * g := by
  simp [toImageProd, fromImageProd, ← Category.assoc]

private lemma eq_of_toImage_comp_comp_imageι {u v : image f ⟶ image g}
    (h : toImage f ≫ u ≫ imageι g = toImage f ≫ v ≫ imageι g) : u = v := by
  have : Epi (Hom.toSchemeHom (toImage f)) := Flat.epi_of_flat_of_surjective _
  ext1
  rw [← cancel_epi (Hom.toSchemeHom (toImage f)), ← cancel_mono (Hom.toSchemeHom (imageι g))]
  simpa using congrArg Hom.toSchemeHom h

private lemma imageι_comp_toImage {u : image b ⟶ image a} (h : b ≫ a = toImage b ≫ u ≫ imageι a) :
    imageι b ≫ toImage a = u :=
  eq_of_toImage_comp_comp_imageι <| by rw [Category.assoc, toImage_imageι_assoc, toImage_imageι, h]

private lemma comp_div_self (ha : a ≫ a = a ≫ mulBy A N) : a ≫ (mulBy A N / a) = 1 := by
  rw [Hom.comp_div, ha, div_self']

private lemma div_self_comp (ha : a ≫ a = a ≫ mulBy A N) : (mulBy A N / a) ≫ a = 1 := by
  rw [Hom.div_comp, mulBy_comp, ha, div_self']

private lemma div_comp_div (ha : a ≫ a = a ≫ mulBy A N) :
    (mulBy A N / a) ≫ (mulBy A N / a) = (mulBy A N / a) ≫ mulBy A N := by
  rw [Hom.comp_div, div_self_comp ha, div_one]

/-- **The composite `im a × im (N − a) ⟶ A ⟶ im a × im (N − a)` is multiplication by `N`** when
`a² = N a`: `a` and `N − a` act on the image of `a` as `N` and `0`, and on the image of `N − a` as
`0` and `N`. Tau Ceti writes `N − a` as `mulBy A N / a`. -/
lemma fromImageProd_comp_toImageProd (ha : a ≫ a = a ≫ mulBy A N) :
    fromImageProd a (mulBy A N / a) ≫ toImageProd a (mulBy A N / a) = mulBy _ N := by
  have h₁ : imageι a ≫ toImage a = mulBy _ N :=
    imageι_comp_toImage <| by rw [mulBy_comp, toImage_imageι_assoc, ha]
  have h₂ : imageι (mulBy A N / a) ≫ toImage a = 1 :=
    imageι_comp_toImage <| by rw [Hom.one_comp, Hom.comp_one, div_self_comp ha]
  have h₃ : imageι a ≫ toImage (mulBy A N / a) = 1 :=
    imageι_comp_toImage <| by rw [Hom.one_comp, Hom.comp_one, comp_div_self ha]
  have h₄ : imageι (mulBy A N / a) ≫ toImage (mulBy A N / a) = mulBy _ N :=
    imageι_comp_toImage <| by rw [mulBy_comp, toImage_imageι_assoc, div_comp_div ha]
  refine prod.hom_ext ?_ ?_
  · simp [fromImageProd, toImageProd, h₁, h₂, mulBy_comp]
  · simp [fromImageProd, toImageProd, h₃, h₄, mulBy_comp]

private lemma isIsogeny_of_isIsogeny_comp {q : B ⟶ A} (h₁ : IsIsogeny (f ≫ q))
    (h₂ : IsIsogeny (q ≫ f)) : IsIsogeny f :=
  have : Surjective (Hom.toSchemeHom f ≫ Hom.toSchemeHom q) :=
    Hom.toSchemeHom_comp f q ▸ h₁.surjective
  have : Surjective (Hom.toSchemeHom q) := .of_comp (Hom.toSchemeHom f) _
  ((isIsogeny_comp_iff q f (dim_le_of_surjective q)).mp h₂).2

private lemma isIsogeny_toImageProd_comp_fromImageProd (hN : (N : K) ≠ 0) :
    IsIsogeny (toImageProd a (mulBy A N / a) ≫ fromImageProd a (mulBy A N / a)) := by
  rw [toImageProd_comp_fromImageProd, mul_div_cancel]
  exact isIsogeny_mulBy_of_ne_zero A hN

private lemma isIsogeny_fromImageProd_comp_toImageProd (ha : a ≫ a = a ≫ mulBy A N)
    (hN : (N : K) ≠ 0) :
    IsIsogeny (fromImageProd a (mulBy A N / a) ≫ toImageProd a (mulBy A N / a)) := by
  rw [fromImageProd_comp_toImageProd ha]
  exact isIsogeny_mulBy_of_ne_zero _ hN

/-- **`A` is isogenous to `im a × im (N − a)`** when `a² = N a` with `N` nonzero in `K`, by the
homomorphism onto the two images: its composites with the sum of the inclusions, in both orders, are
multiplication by `N`, an isogeny. -/
lemma isIsogeny_toImageProd (ha : a ≫ a = a ≫ mulBy A N) (hN : (N : K) ≠ 0) :
    IsIsogeny (toImageProd a (mulBy A N / a)) :=
  isIsogeny_of_isIsogeny_comp (isIsogeny_toImageProd_comp_fromImageProd hN)
    (isIsogeny_fromImageProd_comp_toImageProd ha hN)

/-- **`im a × im (N − a)` is isogenous to `A`** when `a² = N a` with `N` nonzero in `K`, by the sum
of the inclusions of the two images: its composites with the homomorphism onto them, in both orders,
are multiplication by `N`, an isogeny. -/
lemma isIsogeny_fromImageProd (ha : a ≫ a = a ≫ mulBy A N) (hN : (N : K) ≠ 0) :
    IsIsogeny (fromImageProd a (mulBy A N / a)) :=
  isIsogeny_of_isIsogeny_comp (isIsogeny_fromImageProd_comp_toImageProd ha hN)
    (isIsogeny_toImageProd_comp_fromImageProd hN)

private lemma dim_image_ne_zero (hf : f ≠ 1) : (image f).dim ≠ 0 := by
  refine fun h ↦ hf ?_
  rw [← toImage_imageι f, ((isZero_iff_dim_eq_zero _).mpr h).eq_of_tgt (toImage f) 1, Hom.one_comp]

variable [CharZero K] in
private lemma comp_self_eq_comp_mulBy (he : IsIdempotentElem e)
    (ha : (1 : ℚ) ⊗ₜ[ℤ] End.ofHom a = N • e) : a ≫ a = a ≫ mulBy A N := by
  rw [← TensorProduct.includeRight_apply] at ha
  refine CoefficientHom.ofHom_injective ((CoefficientHom.endEquiv ℚ A).injective ?_)
  simp [End.ofHom_comp, map_mul, ha, he.eq]

private lemma ne_one_of_one_tmul_eq_zsmul (hN : N ≠ 0) (h0 : e ≠ 0)
    (ha : (1 : ℚ) ⊗ₜ[ℤ] End.ofHom a = N • e) : a ≠ 1 := by
  rintro rfl
  rw [← End.toHom_zero, End.ofHom_toHom, TensorProduct.tmul_zero, ← Int.cast_smul_eq_zsmul ℚ,
    eq_comm, smul_eq_zero] at ha
  exact h0 <| ha.resolve_left <| Int.cast_ne_zero.mpr hN

private lemma div_ne_one_of_one_tmul_eq_zsmul (hN : N ≠ 0) (h1 : e ≠ 1)
    (ha : (1 : ℚ) ⊗ₜ[ℤ] End.ofHom a = N • e) : mulBy A N / a ≠ 1 := by
  refine fun h ↦ h1 ?_
  rw [← div_eq_one.mp h, End.ofHom_mulBy, ← TensorProduct.intCast_def', ← zsmul_one,
    ← Int.cast_smul_eq_zsmul ℚ, ← Int.cast_smul_eq_zsmul ℚ] at ha
  exact (smul_right_injective _ (Int.cast_ne_zero.mpr hN) ha).symm

variable [CharZero K] in
/-- **An idempotent of the endomorphism algebra other than `0` and `1` splits the abelian variety**,
over a field of characteristic zero: `A` is isogenous to a product of two abelian varieties of
positive dimension, the images of `a` and `N − a` for an endomorphism `a = N e` with `N ≠ 0`. -/
lemma exists_isIsogenous_prod_of_isIdempotentElem (he : IsIdempotentElem e) (h0 : e ≠ 0)
    (h1 : e ≠ 1) : ∃ B C : AbelianVariety K, B.dim ≠ 0 ∧ C.dim ≠ 0 ∧ IsIsogenous A (B.prod C) := by
  rcases ((CoefficientHom.endEquiv ℚ A).symm e).exists_zsmul_eq_ofHom with ⟨_, _, hN, ha⟩
  rw [← CoefficientHom.one_tmul_ofHom_eq_zsmul_iff] at ha
  exact ⟨_, _, dim_image_ne_zero (ne_one_of_one_tmul_eq_zsmul hN h0 ha),
    dim_image_ne_zero (div_ne_one_of_one_tmul_eq_zsmul hN h1 ha),
    (isIsogeny_toImageProd (comp_self_eq_comp_mulBy he ha) (Int.cast_ne_zero.mpr hN)).isIsogenous⟩

private lemma dim_lt_of_dim_eq_add (h : A.dim = B.dim + C.dim) (hC : C.dim ≠ 0) :
    B.dim < A.dim := by
  simp only [← finrank_tangentSpace_eq_dim] at h hC ⊢
  norm_cast at h hC ⊢
  omega

variable [CharZero K] in
/-- **An abelian variety with an idempotent of its endomorphism algebra other than `0` and `1` is
not simple** (LMFDB `g2c.end_alg`), over a field of characteristic zero: it is isogenous to a
product of two abelian varieties of lower dimension. -/
lemma not_isSimple_of_isIdempotentElem (he : IsIdempotentElem e) (h0 : e ≠ 0) (h1 : e ≠ 1) :
    ¬IsSimple A := by
  rcases exists_isIsogenous_prod_of_isIdempotentElem he h0 h1 with ⟨B, C, hB, hC, _, hf⟩
  have hd : A.dim = B.dim + C.dim := hf.dim_eq.trans (dim_prod B C)
  exact fun hA ↦ hA.not_isIsogenous_prod (dim_lt_of_dim_eq_add hd hC)
    (dim_lt_of_dim_eq_add (hd.trans (add_comm _ _)) hB) hf.isIsogenous

variable [CharZero K] in
/-- **An abelian variety with an idempotent of its geometric endomorphism algebra other than `0` and
`1` is not geometrically simple** (LMFDB `g2c.geom_end_alg`), in characteristic zero. -/
lemma not_isGeometricallySimple_of_isIdempotentElem {x : End0 (A.baseChange (AlgebraicClosure K))}
    (hx : IsIdempotentElem x) (h0 : x ≠ 0) (h1 : x ≠ 1) : ¬A.IsGeometricallySimple :=
  not_isSimple_of_isIdempotentElem hx h0 h1

private lemma dim_eq_one_of_dim_eq_add (h2 : A.dim = 2) (h : A.dim = B.dim + C.dim) (hB : B.dim ≠ 0)
    (hC : C.dim ≠ 0) : B.dim = 1 := by
  simp only [← finrank_tangentSpace_eq_dim] at h2 h hB hC ⊢
  norm_cast at h2 h hB hC ⊢
  omega

variable [CharZero K] in
/-- **An abelian surface with an idempotent of its endomorphism algebra other than `0` and `1` is
isogenous to a product of two abelian varieties of dimension one**, over a field of characteristic
zero. -/
lemma exists_isIsogenous_prod_of_isIdempotentElem_of_dim_eq_two (h2 : A.dim = 2)
    (he : IsIdempotentElem e) (h0 : e ≠ 0) (h1 : e ≠ 1) :
    ∃ B C : AbelianVariety K, B.dim = 1 ∧ C.dim = 1 ∧ IsIsogenous A (B.prod C) := by
  rcases exists_isIsogenous_prod_of_isIdempotentElem he h0 h1 with ⟨B, C, hB, hC, _, hf⟩
  have hd : A.dim = B.dim + C.dim := hf.dim_eq.trans (dim_prod B C)
  exact ⟨B, C, dim_eq_one_of_dim_eq_add h2 hd hB hC,
    dim_eq_one_of_dim_eq_add h2 (hd.trans (add_comm _ _)) hC hB, hf.isIsogenous⟩

variable [CharZero K] in
/-- **An abelian surface whose endomorphism algebra is a product of two nonzero algebras is
isogenous to a product of two abelian varieties of dimension one** (LMFDB `g2c.end_alg`, case 4
`ℚ × ℚ`; `g2c.geom_end_alg` over an algebraic closure, cases 5 to 7), over a field of characteristic
zero, by the idempotent `(1, 0)`. -/
lemma exists_isIsogenous_prod_of_algEquiv_prod (h2 : A.dim = 2) (φ : End0 A ≃ₐ[ℚ] R × S) :
    ∃ B C : AbelianVariety K, B.dim = 1 ∧ C.dim = 1 ∧ IsIsogenous A (B.prod C) :=
  exists_isIsogenous_prod_of_isIdempotentElem_of_dim_eq_two h2 (e := φ.symm (1, 0))
    (.map (by simp [IsIdempotentElem]) φ.symm) (by simp) fun h ↦ by simpa using congrArg φ h

variable [CharZero K] in
/-- **An abelian surface whose endomorphism algebra is a matrix algebra of size at least two is
isogenous to a product of two abelian varieties of dimension one** (LMFDB `g2c.end_alg`, case 5
`M₂(ℚ)`; `g2c.geom_end_alg` over an algebraic closure, cases 8 and 9), over a field of
characteristic zero, by the idempotent matrix unit `Eᵢᵢ`. -/
lemma exists_isIsogenous_prod_of_algEquiv_matrix (h2 : A.dim = 2) (φ : End0 A ≃ₐ[ℚ] Matrix n n R) :
    ∃ B C : AbelianVariety K, B.dim = 1 ∧ C.dim = 1 ∧ IsIsogenous A (B.prod C) := by
  rcases exists_pair_ne n with ⟨i, j, hij⟩
  exact exists_isIsogenous_prod_of_isIdempotentElem_of_dim_eq_two h2
    (e := φ.symm (Matrix.single i i 1)) (.map (by simp [IsIdempotentElem]) φ.symm)
    (fun h ↦ by simpa using congrFun (congrFun (congrArg φ h) i) i)
    fun h ↦ by simpa [hij] using congrFun (congrFun (congrArg φ h) j) j

end LeanBridge.AbelianVariety
