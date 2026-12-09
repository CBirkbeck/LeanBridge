import TauCeti.AlgebraicGeometry.AbelianVariety.Image
import TauCeti.AlgebraicGeometry.AbelianVariety.Isogeny.Dimension
import TauCeti.AlgebraicGeometry.AbelianVariety.Product

/-!
# Multiplication by an integer invertible in the base field is an isogeny

Let `A` be an abelian variety over a field `K` and `n` an integer. Multiplication by `n` on `A`,
`A.mulBy n` (Tau Ceti's `TauCeti.AlgebraicGeometry.AbelianVariety.mulBy`), is an isogeny when `n`
is invertible in `K`, so for every `n ≠ 0` when `K` has characteristic zero.

The proof goes through the tangent space `T₀A` of `A` at the identity. Taking the differential at
the identity turns the pointwise group law on the homomorphisms `A ⟶ B` into addition. The
differential of the identity element of `A ⟶ B` is zero, since that element factors through the
trivial abelian variety, whose tangent space is zero (the instance
`Subsingleton (trivial K).TangentSpace`). The differential of a product `f * g`, the composite of
`(f, g) : A ⟶ B × B` with the group law of `B`, is the sum of the differentials of `f` and `g`: the
differentials of the two projections identify `T₀(B × B)` with `T₀B × T₀B`, as the first space has
twice the dimension of `T₀B`. Hence the differential of `[n]` is multiplication by `n`, which is
injective when `n` is invertible in `K`.

Then `[n]` factors as a surjection onto its image followed by a closed immersion. The differential
of the first factor is injective, so the image has dimension at least that of `A`. A proper closed
subscheme of the irreducible scheme `A` has smaller dimension, so the image is all of `A`, and `[n]`
is surjective. A surjective endomorphism of an abelian variety is an isogeny (Tau Ceti's
`TauCeti.AlgebraicGeometry.AbelianVariety.isIsogeny_of_surjective_of_dim_eq`).

When the characteristic `p` of `K` divides `n`, the differential of `[n]` is zero, and that `[n]` is
an isogeny then needs the theorem of the cube, which is not formalised. Neither is the degree
`n ^ (2 * dim A)` of `[n]`, nor its étaleness when `n` is invertible in `K`.

## Main results

* `TauCeti.AlgebraicGeometry.AbelianVariety.tangentSpaceMap_mul`: the differential at the
  identity of the pointwise product of two homomorphisms is the sum of their differentials.
* `TauCeti.AlgebraicGeometry.AbelianVariety.tangentSpaceMap_mulBy`: the differential of `[n]` is
  multiplication by `n`.
* `TauCeti.AlgebraicGeometry.AbelianVariety.surjective_mulBy`: `[n]` is surjective when `n` is
  invertible in `K`.
* `TauCeti.AlgebraicGeometry.AbelianVariety.isIsogeny_mulBy` (LMFDB `av.isogeny`): `[n]` is an
  isogeny when `n` is invertible in `K`.
* `TauCeti.AlgebraicGeometry.AbelianVariety.isIsogeny_mulBy_of_ne_zero` (LMFDB `av.isogeny`): in
  characteristic zero, `[n]` is an isogeny for every `n ≠ 0`.

## References

* J. S. Milne, *Abelian Varieties*, Chapter I, Theorem 7.2.
-/

open CategoryTheory AlgebraicGeometry Module

namespace TauCeti.AlgebraicGeometry.AbelianVariety

open scoped Hom

universe u

variable {K : Type u} [Field K] {A B : AbelianVariety K} (f g : A ⟶ B) {n : ℤ}

instance : Subsingleton (trivial K).TangentSpace :=
  finrank_zero_iff.mp <| mod_cast (trivial K).finrank_tangentSpace_eq_dim.trans (dim_trivial K)

lemma tangentSpaceMap_one : tangentSpaceMap (1 : A ⟶ B) = 0 := by
  rw [← toTrivial_comp_fromTrivial, tangentSpaceMap_comp,
    Subsingleton.elim (tangentSpaceMap B.fromTrivial) 0, LinearMap.zero_comp]

lemma tangentSpaceMap_fst_mul_snd : tangentSpaceMap (prod.fst B B * prod.snd B B) =
    tangentSpaceMap (prod.fst B B) + tangentSpaceMap (prod.snd B B) := by
  let Ψ : B.TangentSpace × B.TangentSpace →ₗ[K] (B.prod B).TangentSpace :=
    (tangentSpaceMap (prod.lift (𝟙 B) 1)).coprod (tangentSpaceMap (prod.lift 1 (𝟙 B)))
  have h (f : B.prod B ⟶ B) (v w : B.TangentSpace) : tangentSpaceMap f (Ψ (v, w)) =
      tangentSpaceMap (prod.lift (𝟙 B) 1 ≫ f) v + tangentSpaceMap (prod.lift 1 (𝟙 B) ≫ f) w := by
    rw [LinearMap.coprod_apply, map_add, tangentSpaceMap_comp, tangentSpaceMap_comp,
      LinearMap.comp_apply, LinearMap.comp_apply]
  have h₁ (v w : B.TangentSpace) : tangentSpaceMap (prod.fst B B) (Ψ (v, w)) = v := by
    rw [h, prod.lift_fst, prod.lift_fst, tangentSpaceMap_id, tangentSpaceMap_one,
      LinearMap.id_apply, LinearMap.zero_apply, add_zero]
  have h₂ (v w : B.TangentSpace) : tangentSpaceMap (prod.snd B B) (Ψ (v, w)) = w := by
    rw [h, prod.lift_snd, prod.lift_snd, tangentSpaceMap_one, tangentSpaceMap_id,
      LinearMap.zero_apply, LinearMap.id_apply, zero_add]
  have hr : finrank K (B.TangentSpace × B.TangentSpace) = finrank K (B.prod B).TangentSpace := by
    have h' : (finrank K (B.prod B).TangentSpace : WithBot ℕ∞) = finrank K B.TangentSpace +
        finrank K B.TangentSpace := by
      rw [finrank_tangentSpace_eq_dim, dim_prod, finrank_tangentSpace_eq_dim]
    rw [finrank_prod]
    exact_mod_cast h'.symm
  have hΨ : Function.Surjective Ψ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hr).mp fun x y hxy ↦
      Prod.ext ((h₁ x.1 x.2).symm.trans <| (congrArg _ hxy).trans (h₁ y.1 y.2))
        ((h₂ x.1 x.2).symm.trans <| (congrArg _ hxy).trans (h₂ y.1 y.2))
  refine LinearMap.ext fun x ↦ ?_
  rcases hΨ x with ⟨⟨v, w⟩, rfl⟩
  rw [LinearMap.add_apply, h₁, h₂, h, Hom.comp_mul, Hom.comp_mul, prod.lift_fst, prod.lift_snd,
    prod.lift_fst, prod.lift_snd, mul_one, one_mul, tangentSpaceMap_id, LinearMap.id_apply,
    LinearMap.id_apply]

/-- **The differential of a pointwise product is the sum of the differentials**: for homomorphisms
`f g : A ⟶ B` of abelian varieties, the differential at the identity of their pointwise product
`f * g` is the sum of the differentials of `f` and `g`. -/
lemma tangentSpaceMap_mul : tangentSpaceMap (f * g) = tangentSpaceMap f + tangentSpaceMap g := by
  have h : f * g = prod.lift f g ≫ (prod.fst B B * prod.snd B B) := by
    rw [Hom.comp_mul, prod.lift_fst, prod.lift_snd]
  rw [h, tangentSpaceMap_comp, tangentSpaceMap_fst_mul_snd, LinearMap.add_comp,
    ← tangentSpaceMap_comp, ← tangentSpaceMap_comp, prod.lift_fst, prod.lift_snd]

lemma tangentSpaceMap_pow (m : ℕ) : tangentSpaceMap (f ^ m) = m • tangentSpaceMap f := by
  induction m with
  | zero => rw [pow_zero, tangentSpaceMap_one, zero_smul]
  | succ m ih => rw [pow_succ, tangentSpaceMap_mul, ih, succ_nsmul]

lemma tangentSpaceMap_inv : tangentSpaceMap f⁻¹ = -tangentSpaceMap f :=
  eq_neg_of_add_eq_zero_left <| by rw [← tangentSpaceMap_mul, inv_mul_cancel, tangentSpaceMap_one]

variable (n) in
lemma tangentSpaceMap_zpow : tangentSpaceMap (f ^ n) = n • tangentSpaceMap f := by
  cases n with
  | ofNat m => rw [Int.ofNat_eq_natCast, zpow_natCast, tangentSpaceMap_pow, natCast_zsmul]
  | negSucc m => rw [zpow_negSucc, tangentSpaceMap_inv, tangentSpaceMap_pow, negSucc_zsmul]

variable (A n) in
/-- **The differential of multiplication by `n` is multiplication by `n`**: the differential at the
identity of `[n] : A ⟶ A` is multiplication by the image of `n` in `K` on the tangent space. -/
lemma tangentSpaceMap_mulBy : tangentSpaceMap (A.mulBy n) = (n : K) • LinearMap.id := by
  rw [mulBy_eq_zpow, tangentSpaceMap_zpow, tangentSpaceMap_id, Int.cast_smul_eq_zsmul]

variable (A) in
/-- **Multiplication by an integer invertible in `K` is surjective**: if the image of `n` in `K` is
nonzero, then `[n] : A ⟶ A` is a surjective morphism of schemes. Its differential is injective, so
its image, a closed abelian subvariety of `A`, has the dimension of `A`, hence is `A`. -/
lemma surjective_mulBy (hn : (n : K) ≠ 0) : Surjective (Hom.toSchemeHom (A.mulBy n)) := by
  have hv (v : A.TangentSpace) : tangentSpaceMap (imageι (A.mulBy n))
      (tangentSpaceMap (toImage (A.mulBy n)) v) = (n : K) • v := by
    rw [← LinearMap.comp_apply, ← tangentSpaceMap_comp, toImage_imageι, tangentSpaceMap_mulBy,
      LinearMap.smul_apply, LinearMap.id_apply]
  have hi : Function.Injective (tangentSpaceMap (toImage (A.mulBy n))) := fun v w h ↦
    smul_right_injective A.TangentSpace hn <| (hv v).symm.trans <| (congrArg _ h).trans (hv w)
  have hle : A.dim ≤ (image (A.mulBy n)).dim := by
    rw [← finrank_tangentSpace_eq_dim, ← finrank_tangentSpace_eq_dim]
    exact_mod_cast LinearMap.finrank_le_finrank_of_injective hi
  have hs : Function.Surjective (Hom.toSchemeHom (imageι (A.mulBy n))) := by
    by_contra h
    have he : Topology.IsClosedEmbedding (Hom.toSchemeHom (imageι (A.mulBy n))) :=
      (Hom.toSchemeHom (imageι (A.mulBy n))).isClosedEmbedding
    refine (he.isInducing.topologicalKrullDim_lt (fun hd ↦ h ?_) ?_).not_ge hle
    · exact Set.range_eq_univ.mp <| he.isClosed_range.closure_eq.symm.trans hd.closure_eq
    · rw [← dim_def, ← finrank_tangentSpace_eq_dim]
      exact fun ht ↦ ENat.natCast_ne_top _ (WithBot.coe_injective ht)
  have : Surjective (Hom.toSchemeHom (imageι (A.mulBy n))) := ⟨hs⟩
  rw [← toImage_imageι (A.mulBy n), Hom.toSchemeHom_comp]
  infer_instance

variable (A) in
/-- **Multiplication by an integer invertible in `K` is an isogeny** (LMFDB `av.isogeny`): if the
image of `n` in `K` is nonzero, then `[n] : A ⟶ A` is finite and surjective. -/
lemma isIsogeny_mulBy (hn : (n : K) ≠ 0) : IsIsogeny (A.mulBy n) :=
  have : Surjective (Hom.toSchemeHom (A.mulBy n)) := A.surjective_mulBy hn
  isIsogeny_of_surjective_of_dim_eq _ rfl

variable (A) [CharZero K] in
/-- **In characteristic zero, multiplication by a nonzero integer is an isogeny** (LMFDB
`av.isogeny`). -/
lemma isIsogeny_mulBy_of_ne_zero (hn : n ≠ 0) : IsIsogeny (A.mulBy n) :=
  A.isIsogeny_mulBy <| Int.cast_ne_zero.mpr hn

end TauCeti.AlgebraicGeometry.AbelianVariety
