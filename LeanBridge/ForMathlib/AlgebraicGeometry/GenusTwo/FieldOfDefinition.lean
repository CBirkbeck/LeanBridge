import LeanBridge.ForMathlib.AlgebraicGeometry.GenusTwo.ProjModelBaseChange
import LeanBridge.ForMathlib.AlgebraicGeometry.GenusTwo.SmoothModelDiscriminant
import LeanBridge.ForMathlib.AlgebraicGeometry.Variety.FieldOfDefinition
import Mathlib.AlgebraicGeometry.Morphisms.FlatDescent
import TauCeti.AlgebraicGeometry.Curves.Genus.BaseChange
import TauCeti.AlgebraicGeometry.Geometrically.Descent
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.PureRelativeDimension

/-!
# Fields of definition of genus two curves

Let `X` be a smooth proper geometrically integral curve of genus two over a field `K`, of any
characteristic, and let `k₀ ⊆ K` be a subfield. If `X` is the base change to `K` of a variety `X₀`
over `k₀`, then `X₀` is again a smooth proper curve of genus two, since these properties descend
along `Spec K ⟶ Spec k₀` and the genus is invariant under base change. So `X₀` is the weighted
projective model of a Weierstrass equation over `k₀`
(`AlgebraicGeometry.Scheme.exists_hyperellipticEquation_iso_projModel`), and `X` is the model of the
same equation over `K` (`HyperellipticEquation.isPullback_projModelBaseChange`). Hence `k₀` is a
field of definition of `X` (LMFDB `ag.minimal_field`) exactly when `X` is isomorphic over `K` to the
model of an equation with coefficients in `k₀`.

When `2` is invertible in `K`, the models of two equations with nonzero discriminant are isomorphic
over `K` exactly when a change of variables relates the equations. So the genus 2 curve of an
equation is defined over `k₀` exactly when some change of variables over `K` turns the equation into
one with coefficients in `k₀`. If moreover `K` is separably closed, then only the binary sextic form
`F(x, z)` of the simplified equation `y² = F(x, 1)` matters, up to scalars and up to linear
substitutions of `(x, z)`.

## Main results

* `HyperellipticEquation.geometricallyIntegral_projModel` and
  `HyperellipticEquation.finrank_cohomology_projModel` (LMFDB `ag.minimal_field`): the weighted
  projective model of an equation of genus `g` with nonzero discriminant is geometrically integral,
  of genus `g`.
* `HyperellipticEquation.exists_iso_projModel_iff_exists_changeOfVariables`: two equations have
  isomorphic models exactly when a change of variables relates them.
* `AlgebraicGeometry.Scheme.mem_fieldsOfDefinition_iff_exists_iso_projModel` (LMFDB
  `ag.minimal_field`): `k₀` is a field of definition of a curve of genus two exactly when the curve
  is the model of an equation over `k₀`.
* `GenusTwoCurve.mem_fieldsOfDefinition_projModel_iff` (LMFDB `ag.minimal_field`): the same
  criterion in terms of changes of variables.
* `GenusTwoCurve.mem_fieldsOfDefinition_projModel_iff_exists_map_eq` (LMFDB `ag.minimal_field`): the
  same criterion over a separably closed field, in terms of the binary sextic form.
-/

open CategoryTheory Limits TauCeti AlgebraicGeometry Scheme Polynomial HyperellipticEquation

universe u

variable {g : ℕ} {K : Type u} [Field K] {k₀ : Subfield K} {E E' : HyperellipticEquation g K}
  {X : Scheme.{u}} [X.Over (Spec (.of K))]

namespace HyperellipticEquation

variable [Invertible (2 : K)] in
/-- **The weighted projective model of an equation with nonzero discriminant is geometrically
integral**: over every field extension of `K` it is the model of an equation with nonzero
discriminant. -/
lemma geometricallyIntegral_projModel (hE : E.discriminant ≠ 0) :
    GeometricallyIntegral (E.projModel ↘ Spec (.of K)) := by
  refine ⟨fun F _ b Z p q H ↦ ?_⟩
  rcases Spec.map_surjective b with ⟨φ, rfl⟩
  let _ : Algebra K F := φ.hom.toAlgebra
  let _ : Invertible (2 : F) := (Invertible.map (algebraMap K F) 2).copy 2 (map_ofNat _ 2).symm
  have hF : (E.map (algebraMap K F)).discriminant ≠ 0 := by
    simpa [discriminant_map] using hE
  have : Fact (Irreducible (E.map (algebraMap K F)).equationPolynomial) :=
    ⟨irreducible_equationPolynomial hF⟩
  exact .of_isIso ((E.isPullback_projModelBaseChange F).isoIsPullback _ _ H).hom

variable [Invertible (2 : K)] in
/-- **The weighted projective model of an equation of genus `g` with nonzero discriminant has genus
`g`** (LMFDB `ag.minimal_field`), where the genus of a curve `X` is `dim_K H¹(X, 𝒪_X)`. -/
lemma finrank_cohomology_projModel (hE : E.discriminant ≠ 0) :
    Module.finrank K (Modules.Cohomology (InvertibleSheaf.trivial E.projModel).obj 1) = g := by
  have : Fact (Irreducible E.equationPolynomial) := ⟨irreducible_equationPolynomial hE⟩
  have : SmoothOfRelativeDimension 1 (E.projModel ↘ Spec (.of K)) :=
    E.smoothOfRelativeDimension_projModel hE
  have : GeometricallyIntegral (E.projModel ↘ Spec (.of K)) := geometricallyIntegral_projModel hE
  rw [← genus_functionField_eq_finrank_cohomology]
  exact (genus_eq_of_ringEquiv (.refl K) E.projModelFunctionFieldAlgEquiv.toRingEquiv
    E.projModelFunctionFieldAlgEquiv.commutes).symm.trans (genus_functionField hE)

variable [Invertible (2 : K)] in
/-- **Two equations have isomorphic models exactly when a change of variables relates them**: the
weighted projective models of two Weierstrass equations of genus `g ≥ 2` with nonzero discriminant
are isomorphic over `K` if and only if one equation is obtained from the other by a change of
variables `x = (aX + b) / (cX + d)`, `y = (eY + t(X)) / (cX + d)^(g + 1)` with `ad - bc ≠ 0` and
`e ≠ 0`. -/
lemma exists_iso_projModel_iff_exists_changeOfVariables (hg : 2 ≤ g) (hE : E.discriminant ≠ 0)
    (hE' : E'.discriminant ≠ 0) : (∃ i : E.projModel ≅ E'.projModel, i.hom.IsOver (Spec (.of K))) ↔
      ∃ (a b c d e : K) (t : K[X]) (ht : t.natDegree ≤ g + 1), a * d - b * c ≠ 0 ∧ e ≠ 0 ∧ E' =
        E.changeOfVariables a b c d e t ht := by
  have : Fact (Irreducible E.equationPolynomial) := ⟨irreducible_equationPolynomial hE⟩
  have : Fact (Irreducible E'.equationPolynomial) := ⟨irreducible_equationPolynomial hE'⟩
  have : SmoothOfRelativeDimension 1 (E.projModel ↘ Spec (.of K)) :=
    E.smoothOfRelativeDimension_projModel hE
  have : SmoothOfRelativeDimension 1 (E'.projModel ↘ Spec (.of K)) :=
    E'.smoothOfRelativeDimension_projModel hE'
  rw [← nonempty_algEquiv_iff_exists_changeOfVariables hg hE hE']
  refine ⟨fun ⟨i, _⟩ ↦ ?_, fun ⟨τ⟩ ↦ ⟨E.projModel.isoProjModel E' <|
    τ.symm.trans E.projModelFunctionFieldAlgEquiv.symm, inferInstance⟩⟩
  let τ : E.projModel.functionField ≃ₐ[K] E'.projModel.functionField :=
    .ofCommutes i.inv.functionFieldEquiv (i.inv.functionFieldMap_algebraMap K)
  exact ⟨(E.projModelFunctionFieldAlgEquiv.symm.trans τ).trans E'.projModelFunctionFieldAlgEquiv⟩

end HyperellipticEquation

namespace AlgebraicGeometry.Scheme

/-- The fields of definition in terms of pullback squares. -/
private lemma mem_fieldsOfDefinition_iff_exists_isPullback : k₀ ∈ X.fieldsOfDefinition K ↔
    ∃ (X₀ : Scheme.{u}) (_ : X₀.Over (Spec (.of k₀))) (π : X ⟶ X₀), X₀.IsVarietyOver k₀ ∧
      IsPullback π (X ↘ Spec (.of K)) (X₀ ↘ Spec (.of k₀))
        (Spec.map (CommRingCat.ofHom (algebraMap k₀ K))) := by
  refine ⟨fun ⟨X₀, hX₀, ⟨i⟩⟩ ↦ ⟨X₀.left, inferInstance, i.inv.left ≫ pullback.fst _ _, hX₀, ?_⟩,
    fun ⟨X₀, _, π, hX₀, H⟩ ↦ ⟨X₀.asOver _, hX₀,
      ⟨Over.isoMk H.isoPullback.symm H.isoPullback_inv_snd⟩⟩⟩
  exact (IsPullback.of_hasPullback X₀.hom _).of_iso' ((Over.forget _).mapIso i.symm) (Iso.refl _)
    (Iso.refl _) (Iso.refl _) (Category.comp_id _).symm
    ((Over.w i.inv).trans (Category.comp_id _).symm)
    ((Category.id_comp _).trans (Category.comp_id _).symm)
    ((Category.id_comp _).trans (Category.comp_id _).symm)

/-- **The fields of definition of a curve of genus two** (LMFDB `ag.minimal_field`), over every
field `K`, in every characteristic: a subfield `k₀ ⊆ K` is a field of definition of a smooth proper
geometrically integral curve `X` of genus two over `K` if and only if `X` is isomorphic over `K` to
the weighted projective model of a Weierstrass equation `y² + h(x)y = f(x)` with coefficients in
`k₀` and nonzero discriminant. The genus is `dim_K H¹(X, 𝒪_X)`. -/
lemma mem_fieldsOfDefinition_iff_exists_iso_projModel [IsProper (X ↘ Spec (.of K))]
    [SmoothOfRelativeDimension 1 (X ↘ Spec (.of K))] [GeometricallyIntegral (X ↘ Spec (.of K))]
    (hg : Module.finrank K (Modules.Cohomology (InvertibleSheaf.trivial X).obj 1) = 2) :
    k₀ ∈ X.fieldsOfDefinition K ↔ ∃ E₀ : HyperellipticEquation 2 k₀, E₀.toModel.Δ ≠ 0 ∧
      ∃ i : X ≅ (E₀.map (algebraMap k₀ K)).projModel, i.hom.IsOver (Spec (.of K)) := by
  have hs : (@Surjective ⊓ @Flat ⊓ @QuasiCompact : MorphismProperty Scheme.{u})
      (Spec.map (CommRingCat.ofHom (algebraMap k₀ K))) :=
    ⟨⟨⟨fun _ ↦ ⟨IsLocalRing.closedPoint K, Subsingleton.elim _ _⟩⟩, inferInstance⟩, inferInstance⟩
  rw [mem_fieldsOfDefinition_iff_exists_isPullback]
  refine ⟨fun ⟨X₀, _, π, _, H⟩ ↦ ?_, fun ⟨E₀, _, i, _⟩ ↦ ?_⟩
  · have : SmoothOfRelativeDimension 1 (X₀ ↘ Spec (.of k₀)) :=
      MorphismProperty.of_isPullback_of_descendsAlong H.flip hs ‹_›
    have : UniversallyClosed (X₀ ↘ Spec (.of k₀)) :=
      MorphismProperty.of_isPullback_of_descendsAlong H.flip hs inferInstance
    have : IsProper (X₀ ↘ Spec (.of k₀)) := {}
    have : IsIntegral X₀ := IsVarietyOver.isIntegral k₀
    rcases X₀.exists_hyperellipticEquation_iso_projModel <|
      (finrank_cohomology_one_trivial_eq_of_isPullback_of_smooth H).symm.trans hg with
      ⟨E₀, i, hE₀, _⟩
    have H' : IsPullback (π ≫ i.hom) (X ↘ Spec (.of K)) (E₀.projModel ↘ Spec (.of k₀))
        (Spec.map (CommRingCat.ofHom (algebraMap k₀ K)) ≫ 𝟙 _) :=
      H.paste_horiz (.of_horiz_isIso ⟨by simp⟩)
    rw [Category.comp_id] at H'
    exact ⟨E₀, hE₀, H'.isoIsPullback _ _ (E₀.isPullback_projModelBaseChange K),
      ⟨H'.isoIsPullback_hom_snd ..⟩⟩
  · have H : IsPullback (i.hom ≫ E₀.projModelBaseChange K) (X ↘ Spec (.of K))
        (E₀.projModel ↘ Spec (.of k₀)) (𝟙 _ ≫ Spec.map (CommRingCat.ofHom (algebraMap k₀ K))) :=
      .paste_horiz (.of_horiz_isIso ⟨by simp⟩) (E₀.isPullback_projModelBaseChange K)
    rw [Category.id_comp] at H
    have : GeometricallyIntegral (E₀.projModel ↘ Spec (.of k₀)) :=
      MorphismProperty.of_isPullback_of_descendsAlong H.flip hs.1.1 ‹_›
    exact ⟨E₀.projModel, inferInstance, _, {}, H⟩

end AlgebraicGeometry.Scheme

namespace GenusTwoCurve

variable [Invertible (2 : K)] in
/-- **The fields of definition of a genus 2 curve in terms of its equation** (LMFDB
`ag.minimal_field`): the curve `y² + h(x)y = f(x)` over `K` is defined over a subfield `k₀ ⊆ K` if
and only if a change of variables `x = (aX + b) / (cX + d)`, `y = (eY + t(X)) / (cX + d)³` over `K`,
with `ad - bc ≠ 0` and `e ≠ 0`, turns its equation into one with coefficients in `k₀`. -/
lemma mem_fieldsOfDefinition_projModel_iff (C : GenusTwoCurve K) :
    k₀ ∈ C.projModel.fieldsOfDefinition K ↔ ∃ (E₀ : HyperellipticEquation 2 k₀) (a b c d e : K)
      (t : K[X]) (ht : t.natDegree ≤ 3), a * d - b * c ≠ 0 ∧ e ≠ 0 ∧ E₀.map (algebraMap k₀ K) =
        C.changeOfVariables a b c d e t ht := by
  have hC : C.discriminant ≠ 0 := C.discriminant_ne_zero
  have : SmoothOfRelativeDimension 1 (C.projModel ↘ Spec (.of K)) :=
    C.smoothOfRelativeDimension_projModel hC
  have : GeometricallyIntegral (C.projModel ↘ Spec (.of K)) := geometricallyIntegral_projModel hC
  rw [mem_fieldsOfDefinition_iff_exists_iso_projModel (finrank_cohomology_projModel hC)]
  refine exists_congr fun E₀ ↦ ?_
  rw [← map_ne_zero (algebraMap k₀ K), ← E₀.toModel.map_Δ, ← toModel_map, Δ_toModel]
  refine ⟨fun ⟨hE₀, h⟩ ↦ (exists_iso_projModel_iff_exists_changeOfVariables le_rfl hC hE₀).mp h,
    fun h ↦ ?_⟩
  have hE₀ : (E₀.map (algebraMap k₀ K)).discriminant ≠ 0 := by
    rcases h with ⟨a, b, c, d, e, t, ht, hdet, he, h⟩
    rw [h, discriminant_changeOfVariables _ _ _ _ _ _ _ he]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (inv_ne_zero he)) (pow_ne_zero _ hdet)) hC
  exact ⟨hE₀, (exists_iso_projModel_iff_exists_changeOfVariables le_rfl hC hE₀).mpr h⟩

variable [Invertible (2 : K)] in
/-- **The fields of definition of a genus 2 curve over a separably closed field in terms of its
sextic form** (LMFDB `ag.minimal_field`): let `F(x, z)` be the binary form of degree six with
`F(x, 1) = 4f(x) + h(x)²`. The curve `y² + h(x)y = f(x)` over `K` is defined over a subfield
`k₀ ⊆ K` if and only if `F(aX + b, cX + d)` is a nonzero multiple of a polynomial with coefficients
in `k₀`, for some `a, b, c, d ∈ K` with `ad - bc ≠ 0`. A square root in `K` absorbs the scalar. -/
lemma mem_fieldsOfDefinition_projModel_iff_exists_map_eq [IsSepClosed K] (C : GenusTwoCurve K) :
    k₀ ∈ C.projModel.fieldsOfDefinition K ↔ ∃ (p : k₀[X]) (a b c d r : K), a * d - b * c ≠ 0 ∧
      r ≠ 0 ∧ Polynomial.C r * p.map (algebraMap k₀ K) =
        C.simplifiedPolynomial.binaryComp 6 a b c d := by
  rw [C.mem_fieldsOfDefinition_projModel_iff]
  refine ⟨fun ⟨E₀, a, b, c, d, e, t, ht, hdet, he, h⟩ ↦ ⟨E₀.simplifiedPolynomial, a, b, c, d,
    e ^ 2, hdet, pow_ne_zero 2 he, ?_⟩, fun ⟨p, a, b, c, d, r, hdet, hr, h⟩ ↦ ?_⟩
  · rw [← simplifiedPolynomial_map, h, simplifiedPolynomial_changeOfVariables, ← mul_assoc,
      ← Polynomial.C_mul, ← mul_pow, mul_inv_cancel₀ he, one_pow, Polynomial.C_1, one_mul]
  have : NeZero (2 : K) := ⟨Invertible.ne_zero 2⟩
  have h4 : (4 : K) ≠ 0 := isUnit_four.ne_zero
  rcases IsSepClosed.exists_pow_nat_eq (r / 4) 2 with ⟨e, he⟩
  have he' : e ≠ 0 := (pow_ne_zero_iff two_ne_zero).mp (he.trans_ne (div_ne_zero hr h4))
  have ht : (Polynomial.C (-⅟2) * C.h.binaryComp 3 a b c d).natDegree ≤ 3 :=
    (natDegree_C_mul_le _ _).trans (natDegree_binaryComp_le _)
  have hp : p.natDegree ≤ 6 := by
    rw [← natDegree_map (algebraMap k₀ K), ← natDegree_C_mul hr, h]
    exact natDegree_binaryComp_le _
  have hh : (C.changeOfVariables a b c d e _ ht).h = 0 := by
    simp [changeOfVariables, ← Polynomial.C_mul, ← mul_assoc]
  have hf : Polynomial.C 4 * (C.changeOfVariables a b c d e _ ht).f =
      Polynomial.C 4 * p.map (algebraMap k₀ K) := by
    have hs : (C.changeOfVariables a b c d e _ ht).simplifiedPolynomial =
        Polynomial.C (e⁻¹ ^ 2) * C.simplifiedPolynomial.binaryComp 6 a b c d :=
      C.simplifiedPolynomial_changeOfVariables a b c d e _ ht
    rw [simplifiedPolynomial, hh, ← h, ← mul_assoc, ← Polynomial.C_mul, inv_pow, he, inv_div,
      div_mul_cancel₀ _ hr, zero_pow two_ne_zero, add_zero] at hs
    exact hs
  refine ⟨⟨0, p, natDegree_zero.trans_le (Nat.zero_le _), hp⟩, a, b, c, d, e, _, ht, hdet, he', ?_⟩
  ext1
  · rw [hh, map_h, Polynomial.map_zero]
  · exact (mul_left_cancel₀ (C_ne_zero.mpr h4) hf).symm

end GenusTwoCurve
