import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.Basic

/-!
# Elliptic schemes

An elliptic scheme over a scheme `S` (LMFDB `ec.scheme`, with the recorded fix that adds the
section) is a smooth proper morphism `π : X ⟶ S` together with a section `zero : S ⟶ X`, whose
fibres are elliptic curves with origin given by `zero`.

Here the fibre of `π` at a point `s` of `S` is Mathlib's scheme-theoretic fibre `π.fiber s`, a
scheme over the spectrum of the residue field `κ(s)`, and `zero` gives the `κ(s)`-point
`π.fiberSection hπ s` of it, a section of `π.fiberToSpecResidueField s`. An elliptic curve over a
field `k` with origin `o` is taken in Weierstrass form: a scheme over `Spec k` isomorphic over
`Spec k` to Tau Ceti's projective Weierstrass model `WeierstrassCurve.projModel W` of an elliptic
Weierstrass curve `W` over `k`, by an isomorphism carrying `o` to the zero section `[0 : 1 : 0]`.
This is `AlgebraicGeometry.IsWeierstrassEllipticCurve`, stated over any commutative ring. Over a
field it is equivalent to LMFDB `ec`'s definition, a smooth projective curve of genus one with a
rational point (`AlgebraicGeometry.Scheme.isEllipticCurve_iff_isWeierstrassEllipticCurve`, in
`LeanBridge.ForMathlib.AlgebraicGeometry.EllipticCurve.WeierstrassModel`).

The definition is literal: it asks nothing of `π` beyond the knowl's text. Tau Ceti's
`TauCeti.AlgebraicGeometry.EllipticCurveGeom` imposes instead a Zariski-local Weierstrass atlas
compatible with the section, and its elliptic curves are elliptic schemes in this sense. That
every elliptic scheme has such an atlas (Katz–Mazur 2.2, through relative Riemann–Roch) is not
proved here.

## Main definitions

* `AlgebraicGeometry.Scheme.Hom.fiberSection`: the point of the fibre of `π` at `s` given by a
  section of `π`.
* `AlgebraicGeometry.IsWeierstrassEllipticCurve p o`: a scheme over `Spec R` with a point `o` is
  isomorphic over `Spec R` to the projective model of an elliptic Weierstrass curve over `R`, with
  `o` going to `[0 : 1 : 0]`.
* `AlgebraicGeometry.IsEllipticScheme π zero` (LMFDB `ec.scheme`): an elliptic scheme.

## Main results

* `AlgebraicGeometry.IsWeierstrassEllipticCurve.isEllipticScheme`: a Weierstrass elliptic curve
  over a commutative ring `R` is an elliptic scheme over `Spec R`.
* `AlgebraicGeometry.IsEllipticScheme.of_isPullback`: elliptic schemes are stable under base
  change.
* `AlgebraicGeometry.IsEllipticScheme.of_iso`: elliptic schemes are stable under isomorphism over
  `S`.
* `AlgebraicGeometry.isEllipticScheme_iff_isWeierstrassEllipticCurve`: over a field `K`, an
  elliptic scheme is exactly an elliptic curve over `K` with its origin.
* `WeierstrassCurve.isEllipticScheme_projModelOver`: the projective model of an elliptic
  Weierstrass curve over any commutative ring `R`, with its zero section, is an elliptic scheme
  over `Spec R`.
* `TauCeti.AlgebraicGeometry.EllipticCurveGeom.isEllipticScheme`: Tau Ceti's elliptic curves over
  a scheme are elliptic schemes.

## References

* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, 2.1 and 2.2.
-/

open CategoryTheory Limits AlgebraicGeometry Scheme

universe u

variable {R R' : CommRingCat.{u}} {S T X X' Y Y' : Scheme.{u}} {p : Y ⟶ Spec R} {o : Spec R ⟶ Y}
  {p' : Y' ⟶ Spec R'} {o' : Spec R' ⟶ Y'} {a : Y' ⟶ Y} {b : Spec R' ⟶ Spec R} {π : X ⟶ S}
  {zero : S ⟶ X} (hπ : zero ≫ π = 𝟙 S) (s : S) {fst : X' ⟶ X} {snd : X' ⟶ T} {g : T ⟶ S}
  {zero' : T ⟶ X'} (t : T) (W : WeierstrassCurve R) [W.IsElliptic]

namespace AlgebraicGeometry.Scheme.Hom

variable (π) in
/-- The point of the fibre of `π` at `s` given by a section `zero` of `π`: the `κ(s)`-point of
`π.fiber s` lying over the point `zero(s)` of `X`, a section of `π.fiberToSpecResidueField s`. -/
noncomputable def fiberSection : Spec (S.residueField s) ⟶ π.fiber s :=
  pullback.lift (S.fromSpecResidueField s ≫ zero) (𝟙 _) (by simp [hπ])

@[reassoc (attr := simp)]
lemma fiberSection_fiberι : π.fiberSection hπ s ≫ π.fiberι s = S.fromSpecResidueField s ≫ zero :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
lemma fiberSection_fiberToSpecResidueField :
    π.fiberSection hπ s ≫ π.fiberToSpecResidueField s = 𝟙 _ :=
  pullback.lift_snd _ _ _

lemma fiberSection_pullback_map (hp : IsPullback fst snd π g) (hz : zero' ≫ fst = g ≫ zero)
    (hz' : zero' ≫ snd = 𝟙 T) : snd.fiberSection hz' t ≫
    pullback.map _ _ _ _ fst (Spec.map (g.residueFieldMap t)) g hp.w.symm (by simp) =
    Spec.map (g.residueFieldMap t) ≫ π.fiberSection hπ (g t) :=
  pullback.hom_ext (by simp [fiberSection, fiber, hz]) (by simp [fiberSection, fiber])

end AlgebraicGeometry.Scheme.Hom

namespace AlgebraicGeometry

variable (p o) in
/-- A scheme `Y` over `Spec R`, by `p`, with a point `o` is a **Weierstrass elliptic curve** over
the commutative ring `R` when it is isomorphic over `Spec R` to the projective Weierstrass model
`W.projModel` of an elliptic Weierstrass curve `W` over `R` (Tau Ceti's
`WeierstrassCurve.projModel`), by an isomorphism carrying `o` to the zero section `[0 : 1 : 0]`.
Over a field `k`, this is an elliptic curve over `k` with origin `o` (LMFDB `ec`), by
`AlgebraicGeometry.Scheme.isEllipticCurve_iff_isWeierstrassEllipticCurve`. Over other rings it asks
for a global Weierstrass model, which an elliptic curve over `Spec R` (Tau Ceti's
`TauCeti.AlgebraicGeometry.EllipticCurveGeom`) need only have Zariski-locally; `IsEllipticScheme`
uses it only over residue fields. -/
def IsWeierstrassEllipticCurve : Prop :=
  ∃ (W : WeierstrassCurve R) (_ : W.IsElliptic) (φ : Y ≅ W.projModel), φ.hom ≫ W.projModelOver = p ∧
    o ≫ φ.hom = W.projModelZero

lemma IsWeierstrassEllipticCurve.comp_eq_id (h : IsWeierstrassEllipticCurve p o) : o ≫ p = 𝟙 _ := by
  rcases h with ⟨W, -, φ, rfl, hφ⟩
  exact (reassoc_of% hφ) W.projModelOver |>.trans W.projModelZero_projModelOver

lemma IsWeierstrassEllipticCurve.of_isPullback (h : IsWeierstrassEllipticCurve p o)
    (hp : IsPullback a p' p b) (ho : o' ≫ a = b ≫ o) (ho' : o' ≫ p' = 𝟙 _) :
    IsWeierstrassEllipticCurve p' o' := by
  rcases h with ⟨W, _, φ, rfl, hφ⟩
  rcases Spec.map_surjective b with ⟨f, rfl⟩
  have hp' : IsPullback (a ≫ φ.hom) p' W.projModelOver (Spec.map f) :=
    hp.of_iso (.refl _) φ (.refl _) (.refl _) (by simp) (by simp) (by simp) (by simp)
  refine ⟨_, inferInstance, hp'.isoIsPullback _ _ (W.isPullback_projModelBaseChange f.hom),
    hp'.isoIsPullback_hom_snd _ _ _, (W.isPullback_projModelBaseChange f.hom).hom_ext ?_ ?_⟩
  · simp [reassoc_of% ho, hφ]
  · simp only [Category.assoc, WeierstrassCurve.projModelZero_projModelOver]
    exact o' ≫= hp'.isoIsPullback_hom_snd _ _ _ |>.trans ho'

variable [IsIso b] in
lemma IsWeierstrassEllipticCurve.of_isPullback_of_isIso (h : IsWeierstrassEllipticCurve p' o')
    (hp : IsPullback a p' p b) (ho : o' ≫ a = b ≫ o) : IsWeierstrassEllipticCurve p o := by
  have : IsIso a := hp.isIso_fst_of_isIso
  refine h.of_isPullback (a := inv a) (b := inv b) (.of_horiz_isIso ⟨?_⟩) ?_ ?_
  · rw [IsIso.eq_comp_inv, Category.assoc, ← hp.w, IsIso.inv_hom_id_assoc]
  · rw [IsIso.comp_inv_eq, Category.assoc, ho, IsIso.inv_hom_id_assoc]
  · rw [← cancel_epi b, ← reassoc_of% ho, hp.w, reassoc_of% h.comp_eq_id, Category.comp_id]

lemma IsWeierstrassEllipticCurve.isWeierstrassEllipticCurve_fiber
    (h : IsWeierstrassEllipticCurve p o) (x : Spec R) :
    IsWeierstrassEllipticCurve (p.fiberToSpecResidueField x) (p.fiberSection h.comp_eq_id x) :=
  h.of_isPullback (.of_hasPullback _ _) (p.fiberSection_fiberι _ x)
    (p.fiberSection_fiberToSpecResidueField _ x)

lemma isWeierstrassEllipticCurve_fiber_of_isPullback (hp : IsPullback fst snd π g)
    (hz : zero' ≫ fst = g ≫ zero) (hz' : zero' ≫ snd = 𝟙 T)
    (h : IsWeierstrassEllipticCurve (π.fiberToSpecResidueField (g t)) (π.fiberSection hπ (g t))) :
    IsWeierstrassEllipticCurve (snd.fiberToSpecResidueField t) (snd.fiberSection hz' t) :=
  h.of_isPullback (isPullback_fiberToSpecResidueField_of_isPullback hp t)
    (π.fiberSection_pullback_map hπ t hp hz hz') (snd.fiberSection_fiberToSpecResidueField hz' t)

variable [IsIso (g.residueFieldMap t)] in
lemma isWeierstrassEllipticCurve_fiber_of_isPullback_of_isIso (hp : IsPullback fst snd π g)
    (hz : zero' ≫ fst = g ≫ zero) (hz' : zero' ≫ snd = 𝟙 T)
    (h : IsWeierstrassEllipticCurve (snd.fiberToSpecResidueField t) (snd.fiberSection hz' t)) :
    IsWeierstrassEllipticCurve (π.fiberToSpecResidueField (g t)) (π.fiberSection hπ (g t)) :=
  h.of_isPullback_of_isIso (isPullback_fiberToSpecResidueField_of_isPullback hp t)
    (π.fiberSection_pullback_map hπ t hp hz hz')

variable (π zero) in
/-- An **elliptic scheme** over a scheme `S` (LMFDB `ec.scheme`, with the recorded fix that adds the
section): a smooth proper morphism `π : X ⟶ S` together with a section `zero : S ⟶ X`, whose fibres
are elliptic curves with origin given by `zero`. For every point `s` of `S`, the fibre
`π.fiber s`, a scheme over `Spec κ(s)`, with the point `π.fiberSection zero_comp s` given by
`zero`, is a Weierstrass elliptic curve over the residue field `κ(s)`: it is isomorphic over
`Spec κ(s)` to the projective Weierstrass model of an elliptic Weierstrass curve over `κ(s)`, by an
isomorphism carrying the point given by `zero` to `[0 : 1 : 0]`. -/
structure IsEllipticScheme : Prop where
  /-- The morphism is smooth. -/
  smooth : Smooth π
  /-- The morphism is proper. -/
  isProper : IsProper π
  /-- `zero` is a section of `π`. -/
  zero_comp : zero ≫ π = 𝟙 S
  /-- Every fibre is an elliptic curve over the residue field, with origin given by `zero`. -/
  isWeierstrassEllipticCurve_fiber :
    ∀ s : S, IsWeierstrassEllipticCurve (π.fiberToSpecResidueField s) (π.fiberSection zero_comp s)

/-- **A Weierstrass elliptic curve is an elliptic scheme.** A scheme over `Spec R` isomorphic over
`Spec R` to the projective model of an elliptic Weierstrass curve `W` over the commutative ring `R`,
by an isomorphism carrying `o` to `[0 : 1 : 0]`, is an elliptic scheme over `Spec R` with section
`o`: its fibre at a point `x` is the projective model of the reduction of `W` to `κ(x)`. -/
lemma IsWeierstrassEllipticCurve.isEllipticScheme (h : IsWeierstrassEllipticCurve p o) :
    IsEllipticScheme p o where
  smooth := by
    rcases h with ⟨W, _, φ, rfl, -⟩
    infer_instance
  isProper := by
    rcases h with ⟨W, -, φ, rfl, -⟩
    infer_instance
  zero_comp := h.comp_eq_id
  isWeierstrassEllipticCurve_fiber := h.isWeierstrassEllipticCurve_fiber

/-- **Elliptic schemes are stable under base change.** If `π : X ⟶ S` with the section `zero` is an
elliptic scheme and `X'` over `T` is its base change along `g : T ⟶ S`, then `X'` over `T`, with the
section `zero'` over `zero`, is an elliptic scheme. -/
lemma IsEllipticScheme.of_isPullback (h : IsEllipticScheme π zero) (hp : IsPullback fst snd π g)
    (hz : zero' ≫ fst = g ≫ zero) (hz' : zero' ≫ snd = 𝟙 T) : IsEllipticScheme snd zero' where
  smooth := MorphismProperty.of_isPullback hp h.smooth
  isProper := MorphismProperty.of_isPullback hp h.isProper
  zero_comp := hz'
  isWeierstrassEllipticCurve_fiber t := isWeierstrassEllipticCurve_fiber_of_isPullback h.zero_comp t
    hp hz hz' (h.isWeierstrassEllipticCurve_fiber (g t))

/-- **Elliptic schemes are stable under isomorphism over `S`.** If `i : X ≅ X'` is an isomorphism
over `S`, from `X` over `S` by `i.hom ≫ π'` to `X'` over `S` by `π'`, and `X` with the section
`zero` is an elliptic scheme, then `X'` with the section `zero ≫ i.hom` is an elliptic scheme. -/
lemma IsEllipticScheme.of_iso (i : X ≅ X') {π' : X' ⟶ S} (h : IsEllipticScheme (i.hom ≫ π') zero) :
    IsEllipticScheme π' (zero ≫ i.hom) :=
  h.of_isPullback (fst := i.inv) (g := 𝟙 S) (.of_horiz_isIso ⟨by simp⟩) (by simp)
    ((Category.assoc _ _ _).trans h.zero_comp)

/-- **Over a field, an elliptic scheme is an elliptic curve with its origin.** A scheme `Y` over the
spectrum of a field `K`, with a point `e`, is an elliptic scheme over `Spec K` exactly when it is
isomorphic over `Spec K` to the projective Weierstrass model of an elliptic Weierstrass curve over
`K`, by an isomorphism carrying `e` to `[0 : 1 : 0]`. -/
lemma isEllipticScheme_iff_isWeierstrassEllipticCurve {K : Type u} [Field K] {f : Y ⟶ Spec (.of K)}
    {e : Spec (.of K) ⟶ Y} : IsEllipticScheme f e ↔ IsWeierstrassEllipticCurve f e := by
  refine ⟨fun h ↦ ?_, IsWeierstrassEllipticCurve.isEllipticScheme⟩
  rcases (inferInstance : Nonempty (Spec (.of K))) with ⟨x⟩
  have : x.asIdeal.IsPrime := x.isPrime
  have : IsIso ((Spec (.of K)).fromSpecResidueField x) := by
    rw [← Spec.map_residueFieldIso_inv_eq_fromSpecResidueField]
    have : IsIso (CommRingCat.ofHom (algebraMap K x.asIdeal.ResidueField)) :=
      (Ideal.algEquivResidueFieldOfField _).toRingEquiv.toCommRingCatIso.isIso_hom
    infer_instance
  exact (h.isWeierstrassEllipticCurve_fiber x).of_isPullback_of_isIso (.of_hasPullback _ _)
    (f.fiberSection_fiberι _ x)

end AlgebraicGeometry

namespace WeierstrassCurve

lemma isWeierstrassEllipticCurve_projModelOver :
    IsWeierstrassEllipticCurve W.projModelOver W.projModelZero :=
  ⟨W, inferInstance, .refl _, by simp, by simp⟩

/-- **The projective model of an elliptic Weierstrass curve is an elliptic scheme.** For an elliptic
Weierstrass curve `W` over any commutative ring `R`, the projective Weierstrass model `W.projModel`
over `Spec R`, with the zero section `[0 : 1 : 0]`, is an elliptic scheme. -/
lemma isEllipticScheme_projModelOver : IsEllipticScheme W.projModelOver W.projModelZero :=
  W.isWeierstrassEllipticCurve_projModelOver.isEllipticScheme

end WeierstrassCurve

namespace TauCeti.AlgebraicGeometry.EllipticCurveGeom

/-- **An elliptic curve over a scheme in Tau Ceti's sense is an elliptic scheme.** The structure
morphism of `E : EllipticCurveGeom S`, with its zero section, is an elliptic scheme over `S`: the
fibre at a point in the image of a chart of the Weierstrass atlas is the fibre of the projective
model of the equation of the chart. -/
lemma isEllipticScheme (E : EllipticCurveGeom S) : IsEllipticScheme E.structureMap E.zero where
  smooth := SmoothOfRelativeDimension.smooth 1 _
  isProper := inferInstance
  zero_comp := E.zero_comp
  isWeierstrassEllipticCurve_fiber s := by
    rcases E.localModel with ⟨A⟩
    rcases A.covers s with ⟨i, x, rfl⟩
    have hx : ((A.chart i).baseIso.inv ≫ (A.chart i).baseMap) ((A.chart i).baseIso.hom x) =
        (A.chart i).baseMap x := by
      rw [← Hom.comp_apply, Iso.hom_inv_id_assoc]
    rw [← hx]
    exact isWeierstrassEllipticCurve_fiber_of_isPullback_of_isIso E.zero_comp _
      (A.chart i).isPullback_modelIso_inv_toTotal (A.chart i).projModelZero_modelIso_inv_toTotal
      (A.chart i).equation.projModelZero_projModelOver
      ((A.chart i).equation.isEllipticScheme_projModelOver.isWeierstrassEllipticCurve_fiber _)

end TauCeti.AlgebraicGeometry.EllipticCurveGeom
