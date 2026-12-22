import LeanBridge.ForMathlib.AlgebraicGeometry.AbelianVariety.Isogenous
import LeanBridge.ForMathlib.AlgebraicGeometry.EllipticCurve.Isogeny.Basic
import TauCeti.AlgebraicGeometry.AbelianVariety.Hom.Degree
import TauCeti.AlgebraicGeometry.AbelianVariety.Hom.Rigidity
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.ProjModel.Degree
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.AbelianVariety

/-!
# Isogenies of elliptic curves as isogenies of abelian varieties

An isogeny of elliptic curves is a special case of an isogeny of abelian varieties (LMFDB
`ec.isogeny`, `av.isogeny`). An elliptic curve `W` over a field `K` is an abelian variety
`WeierstrassCurve.toAbelianVariety` of dimension one, on the projective model of `W`. This file
proves that the isogenies `W₁ → W₂` of elliptic curves are exactly the isogenies of abelian
varieties `W₁.toAbelianVariety ⟶ W₂.toAbelianVariety`, over every field and with the same degrees.

An isogeny `φ : W₁ → W₂` extends to a dominant morphism of the projective models over `K` that sends
the point at infinity to the point at infinity, `TauCeti.Isogeny.toProjModelHom`. By rigidity such a
morphism is a homomorphism of abelian varieties. It is dominant and proper, so surjective, and a
surjective homomorphism of abelian varieties of the same dimension is an isogeny. Conversely, an
isogeny of abelian varieties is surjective and sends zero to zero, so it comes from a unique isogeny
of elliptic curves.

## Main definitions

* `TauCeti.Isogeny.toAbelianVarietyHom` (LMFDB `ec.isogeny`): the homomorphism of abelian varieties
  induced by an isogeny of elliptic curves.
* `TauCeti.Isogeny.equivAbelianVarietyHom` (LMFDB `ec.isogeny`): the isogenies of two elliptic
  curves are the isogenies of their abelian varieties.

## Main results

* `TauCeti.Isogeny.toSchemeHom_toAbelianVarietyHom`: the homomorphism of abelian varieties of an
  isogeny is, as a morphism of schemes, the morphism of projective models of the isogeny.
* `TauCeti.Isogeny.isIsogeny_toAbelianVarietyHom`: it is an isogeny of abelian varieties.
* `TauCeti.Isogeny.deg_toAbelianVarietyHom`: it has the same degree as the isogeny.
* `WeierstrassCurve.isIsogenous_toAbelianVariety_iff`: two elliptic curves are isogenous exactly
  when their abelian varieties are.

## References

* [J. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], II.2, III.4.
* J. S. Milne, *Abelian Varieties*, Chapter I, §1, §7.
-/

open CategoryTheory Over TauCeti Isogeny AlgebraicGeometry AbelianVariety WeierstrassCurve MonObj

universe u

variable {K : Type u} [Field K] {W W₁ W₂ W₃ : WeierstrassCurve K} [W.IsElliptic] [W₁.IsElliptic]
  [W₂.IsElliptic] [W₃.IsElliptic] (φ : Isogeny W₁.toAffine W₂.toAffine)
  (ψ : Isogeny W₂.toAffine W₃.toAffine) {f : W₁.toAbelianVariety ⟶ W₂.toAbelianVariety}

namespace TauCeti.Isogeny

lemma toProjModelHom_comp_projModelOver :
    φ.toProjModelHom.hom ≫ W₂.projModelOver = W₁.projModelOver := by
  rw [← over_projModel, ← over_projModel, comp_over]

/-- The morphism of projective models `TauCeti.Isogeny.toProjModelHom` induced by an isogeny, as a
morphism over `Spec K`. -/
noncomputable def toProjModelOverHom : Over.mk W₁.projModelOver ⟶ Over.mk W₂.projModelOver :=
  Over.homMk φ.toProjModelHom.hom φ.toProjModelHom_comp_projModelOver

@[simp]
lemma toProjModelOverHom_left : φ.toProjModelOverHom.left = φ.toProjModelHom.hom :=
  rfl

@[reassoc]
lemma one_comp_toProjModelOverHom : η ≫ φ.toProjModelOverHom = η :=
  OverMorphism.ext <| by
    rw [Over.comp_left, one_projModelOver_left, one_projModelOver_left]
    exact φ.projModelZero_comp_toProjModelHom

/-- The **homomorphism of abelian varieties** (LMFDB `ec.isogeny`) induced by an isogeny
`φ : W₁ → W₂` of elliptic curves: the morphism of projective models of `φ`
(`toSchemeHom_toAbelianVarietyHom`), which is a homomorphism by rigidity, since it sends the point
at infinity to the point at infinity. -/
noncomputable def toAbelianVarietyHom : W₁.toAbelianVariety ⟶ W₂.toAbelianVariety :=
  (Hom.equivPointed _ _).symm ⟨eqToHom W₁.toAbelianVariety_toOver ≫ φ.toProjModelOverHom ≫
    eqToHom W₂.toAbelianVariety_toOver.symm, by
      rw [← Category.assoc, toAbelianVariety_one, one_comp_toProjModelOverHom_assoc,
        ← toAbelianVariety_one, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]⟩

/-- **The homomorphism of abelian varieties of an isogeny is its morphism of projective models**, up
to the equality of the scheme underlying `W.toAbelianVariety` with the projective model of `W`. -/
lemma toSchemeHom_toAbelianVarietyHom : Hom.toSchemeHom φ.toAbelianVarietyHom =
    eqToHom W₁.toAbelianVariety_toScheme ≫ φ.toProjModelHom.hom ≫
      eqToHom W₂.toAbelianVariety_toScheme.symm := by
  rw [toAbelianVarietyHom, Hom.toSchemeHom, Hom.toOverHom_equivPointed_symm_apply, Over.comp_left,
    Over.comp_left, Over.eqToHom_left, Over.eqToHom_left, toProjModelOverHom_left]

variable (W) in
@[simp]
lemma toAbelianVarietyHom_id : (id W.toAffine).toAbelianVarietyHom = 𝟙 W.toAbelianVariety :=
  AbelianVariety.Hom.ext <| by simp [toSchemeHom_toAbelianVarietyHom]

@[simp]
lemma toAbelianVarietyHom_comp :
    (ψ.comp φ).toAbelianVarietyHom = φ.toAbelianVarietyHom ≫ ψ.toAbelianVarietyHom :=
  AbelianVariety.Hom.ext <| by simp [toSchemeHom_toAbelianVarietyHom]

/-- **An isogeny of elliptic curves is an isogeny of abelian varieties** (LMFDB `ec.isogeny`): it is
dominant and proper, so surjective, and both sides have dimension one. -/
lemma isIsogeny_toAbelianVarietyHom : IsIsogeny φ.toAbelianVarietyHom := by
  have : IsDominant (Hom.toSchemeHom φ.toAbelianVarietyHom) := by
    rw [toSchemeHom_toAbelianVarietyHom]
    infer_instance
  have : Surjective (Hom.toSchemeHom φ.toAbelianVarietyHom) :=
    surjective_of_isDominant_of_isClosed_range _ (Hom.toSchemeHom _).isClosedMap.isClosed_range
  exact isIsogeny_of_surjective_of_dim_eq _ <| by rw [dim_toAbelianVariety, dim_toAbelianVariety]

/-- **The degree of an isogeny of elliptic curves is its degree as an isogeny of abelian
varieties**. -/
lemma deg_toAbelianVarietyHom : deg φ.toAbelianVarietyHom = φ.degree := by
  have hφ : IsIsogeny φ.toAbelianVarietyHom := φ.isIsogeny_toAbelianVarietyHom
  have : Surjective (Hom.toSchemeHom φ.toAbelianVarietyHom) := hφ.surjective
  have key {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y] (hX : X = W₁.projModel)
      (hY : Y = W₂.projModel) (g : X ⟶ Y) [IsDominant g]
      (hg : g = eqToHom hX ≫ φ.toProjModelHom.hom ≫ eqToHom hY.symm) :
      Module.finrank g.functionFieldMap.hom.fieldRange X.functionField = φ.degree := by
    subst hX hY
    rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id] at hg
    subst hg
    exact φ.finrank_fieldRange_functionFieldMap_toProjModelHom
  rw [deg_eq_finrank_fieldRange_functionFieldMap hφ]
  exact key W₁.toAbelianVariety_toScheme W₂.toAbelianVariety_toScheme _
    φ.toSchemeHom_toAbelianVarietyHom

lemma toAbelianVarietyHom_injective :
    Function.Injective (toAbelianVarietyHom (W₁ := W₁) (W₂ := W₂)) := fun φ χ h ↦ by
  have hφχ : Hom.toSchemeHom φ.toAbelianVarietyHom = Hom.toSchemeHom χ.toAbelianVarietyHom :=
    congrArg _ h
  rw [toSchemeHom_toAbelianVarietyHom, toSchemeHom_toAbelianVarietyHom, cancel_epi, cancel_mono]
    at hφχ
  exact equivProjModelHom.injective <| Subtype.ext <| RegularProperCurveCat.hom_ext hφχ

lemma exists_toAbelianVarietyHom_eq (hf : IsIsogeny f) :
    ∃ φ : Isogeny W₁.toAffine W₂.toAffine, φ.toAbelianVarietyHom = f := by
  let g : Over.mk W₁.projModelOver ⟶ Over.mk W₂.projModelOver :=
    eqToHom W₁.toAbelianVariety_toOver.symm ≫ Hom.toOverHom f ≫ eqToHom W₂.toAbelianVariety_toOver
  let h : W₁.projModel ⟶ W₂.projModel := eqToHom W₁.toAbelianVariety_toScheme.symm ≫
    Hom.toSchemeHom f ≫ eqToHom W₂.toAbelianVariety_toScheme
  have hg : g.left = h := by
    rw [Over.comp_left, Over.comp_left, Over.eqToHom_left, Over.eqToHom_left]
  have : Surjective (Hom.toSchemeHom f) := hf.surjective
  have : h.IsOver (Spec (.of K)) := ⟨by
    rw [over_projModel, over_projModel, ← hg]
    exact Over.w g⟩
  have h0 : W₁.projModelZero ≫ h = W₂.projModelZero := by
    rw [← hg, ← one_projModelOver_left, ← one_projModelOver_left, ← Over.comp_left,
      IsMonHom.one_hom]
  refine ⟨equivProjModelHom.symm ⟨⟨h⟩, h0⟩, AbelianVariety.Hom.ext ?_⟩
  rw [toSchemeHom_toAbelianVarietyHom, ← coe_equivProjModelHom_apply, Equiv.apply_symm_apply]
  simp [h]

/-- **Isogenies of elliptic curves are isogenies of abelian varieties** (LMFDB `ec.isogeny`): the
isogenies `W₁ → W₂` of two elliptic curves over a field `K` correspond to the isogenies
`W₁.toAbelianVariety ⟶ W₂.toAbelianVariety` of their abelian varieties, an isogeny `φ` to its
morphism of projective models `toAbelianVarietyHom φ`. -/
noncomputable def equivAbelianVarietyHom : Isogeny W₁.toAffine W₂.toAffine ≃
    {f : W₁.toAbelianVariety ⟶ W₂.toAbelianVariety // IsIsogeny f} :=
  .ofBijective (fun φ ↦ ⟨φ.toAbelianVarietyHom, φ.isIsogeny_toAbelianVarietyHom⟩)
    ⟨fun _ _ h ↦ toAbelianVarietyHom_injective <| Subtype.mk.inj h, fun f ↦
      (exists_toAbelianVarietyHom_eq f.2).imp fun _ ↦ Subtype.ext⟩

@[simp]
lemma coe_equivAbelianVarietyHom_apply :
    (equivAbelianVarietyHom φ : W₁.toAbelianVariety ⟶ W₂.toAbelianVariety) =
      φ.toAbelianVarietyHom :=
  rfl

end TauCeti.Isogeny

/-- **Two elliptic curves over a field are isogenous exactly when their abelian varieties are**
(LMFDB `ec.isogeny`, `av.isogeny`). -/
lemma WeierstrassCurve.isIsogenous_toAbelianVariety_iff :
    AbelianVariety.IsIsogenous W₁.toAbelianVariety W₂.toAbelianVariety ↔ W₁.IsIsogenous W₂ :=
  ⟨fun ⟨_, hf⟩ ↦ (exists_toAbelianVarietyHom_eq hf).nonempty, fun ⟨φ⟩ ↦
    φ.isIsogeny_toAbelianVarietyHom.isIsogenous⟩
