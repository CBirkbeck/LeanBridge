import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.BaseChange.Degree
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.BaseChange.Separability
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Dual.Separability
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.RelativeFrobenius.Factorisation
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.RelativeFrobenius.Naturality
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.RelativeFrobenius.Point
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.VariableChange

/-!
# Isogenies of elliptic curves

LMFDB isogeny vocabulary (`ec.isogeny`) on top of Tau Ceti's isogenies `TauCeti.Isogeny`. A Tau
Ceti isogeny `W₁ → W₂` of Weierstrass curves over a field `K` is a nonconstant morphism defined
over `K` sending the point at infinity of `W₁` to that of `W₂`, given by its pullback of functions.
Its degree is `TauCeti.Isogeny.degree`, its dual `TauCeti.Isogeny.dual`, and isogenies compose by
`TauCeti.Isogeny.comp`.

## Main definitions

* `WeierstrassCurve.IsIsogenous` (LMFDB `ec.isogeny`): there is an isogeny between two curves.
* `WeierstrassCurve.isogenySetoid` (LMFDB `ec.isogeny`): isogeny as an equivalence relation on the
  elliptic curves over `K`, whose classes are the isogeny classes.
* `TauCeti.Isogeny.geometricKer` (LMFDB `ec.isogeny`): the kernel of an isogeny, as a group of
  points over an algebraic closure of `K`.
* `TauCeti.Isogeny.IsCyclic` (LMFDB `ec.isogeny`): an isogeny with cyclic kernel.

## Main results

* `WeierstrassCurve.IsIsogenous.symm`: isogeny is symmetric on elliptic curves, through the dual
  isogeny.
* `TauCeti.Isogeny.isCyclic_comp_iff_of_comp_eq_id` and
  `TauCeti.Isogeny.comp_isCyclic_iff_of_comp_eq_id`: composing with an isomorphism after or before
  an isogeny does not change whether it is cyclic.
* `TauCeti.Isogeny.card_geometricKer_eq_separableDegree`: the kernel of an isogeny has as many
  points as its separable degree.
* `TauCeti.Isogeny.card_geometricKer`: the kernel of a separable isogeny, such as any isogeny over a
  field of characteristic zero, has as many points as its degree.
* `TauCeti.Isogeny.isSeparable_of_coprime_degree`: an isogeny of degree coprime to the
  characteristic of `K` is separable.
* `TauCeti.Isogeny.isCyclic_of_prime_degree`: an isogeny of prime degree is cyclic.

## References

* [J. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], II.2.12, III.4.10, III.6.1.
-/

open TauCeti WeierstrassCurve Affine

open scoped Classical

namespace WeierstrassCurve

variable {K : Type*} [Field K] {W W₁ W₂ W₃ : WeierstrassCurve K} (C : VariableChange K)

variable (W₁ W₂) in
/-- Two Weierstrass curves `W₁` and `W₂` over a field `K` are **isogenous** (LMFDB `ec.isogeny`)
if there is an isogeny `W₁ → W₂` over `K`: a nonconstant morphism defined over `K` sending the
point at infinity of `W₁` to that of `W₂` (`TauCeti.Isogeny`). -/
def IsIsogenous : Prop :=
  Nonempty (Isogeny W₁.toAffine W₂.toAffine)

variable (W) in
@[refl]
lemma IsIsogenous.refl : W.IsIsogenous W :=
  ⟨Isogeny.id W.toAffine⟩

@[trans]
lemma IsIsogenous.trans (h₁₂ : W₁.IsIsogenous W₂) (h₂₃ : W₂.IsIsogenous W₃) : W₁.IsIsogenous W₃ :=
  h₁₂.elim fun φ ↦ h₂₃.elim fun ψ ↦ ⟨ψ.comp φ⟩

variable (W) in
lemma isIsogenous_smul_self : W.IsIsogenous (C • W) :=
  ⟨Isogeny.variableChangeIsogeny C rfl⟩

variable (W) in
lemma smul_isIsogenous_self : (C • W).IsIsogenous W :=
  ⟨Isogeny.variableChangeIsogeny C⁻¹ (inv_smul_smul C W)⟩

lemma smul_isIsogenous_iff : (C • W₁).IsIsogenous W₂ ↔ W₁.IsIsogenous W₂ :=
  ⟨(isIsogenous_smul_self W₁ C).trans, (smul_isIsogenous_self W₁ C).trans⟩

lemma isIsogenous_smul_iff : W₁.IsIsogenous (C • W₂) ↔ W₁.IsIsogenous W₂ :=
  ⟨fun h ↦ h.trans (smul_isIsogenous_self W₂ C), fun h ↦ h.trans (isIsogenous_smul_self W₂ C)⟩

variable [W₁.IsElliptic] [W₂.IsElliptic] in
/-- **Isogeny is symmetric** on elliptic curves: the dual of an isogeny `W₁ → W₂` is an isogeny
`W₂ → W₁`. -/
lemma IsIsogenous.symm (h : W₁.IsIsogenous W₂) : W₂.IsIsogenous W₁ :=
  h.map Isogeny.dual

variable [W₁.IsElliptic] [W₂.IsElliptic] in
lemma isIsogenous_comm : W₁.IsIsogenous W₂ ↔ W₂.IsIsogenous W₁ :=
  ⟨IsIsogenous.symm, IsIsogenous.symm⟩

variable (K) in
/-- **Isogeny** (LMFDB `ec.isogeny`) as an equivalence relation on the elliptic curves over `K`.
Its equivalence classes are the isogeny classes. -/
def isogenySetoid : Setoid {W : WeierstrassCurve K // W.IsElliptic} where
  r W₁ W₂ := W₁.1.IsIsogenous W₂.1
  iseqv := ⟨fun W ↦ .refl W.1, fun {W₁ W₂} h ↦ by
    have : W₁.1.IsElliptic := W₁.2
    have : W₂.1.IsElliptic := W₂.2
    exact h.symm, IsIsogenous.trans⟩

lemma isogenySetoid_r {V₁ V₂ : {W : WeierstrassCurve K // W.IsElliptic}} :
    isogenySetoid K V₁ V₂ ↔ V₁.1.IsIsogenous V₂.1 :=
  Iff.rfl

end WeierstrassCurve

namespace TauCeti.Isogeny

variable {K : Type*} [Field K] {W₀ W₁ W₂ W₃ : WeierstrassCurve.Affine K} [W₀.IsElliptic]
  [W₁.IsElliptic] [W₂.IsElliptic] [W₃.IsElliptic] (φ : Isogeny W₁ W₂) {ψ : Isogeny W₂ W₃}
  {ψ' : Isogeny W₃ W₂}

/-- The **kernel** (LMFDB `ec.isogeny`) of an isogeny `φ : W₁ → W₂` over `K`: the subgroup of the
points of `W₁` over an algebraic closure `K̄` of `K` that `φ` sends to the point at infinity of
`W₂`. It is finite, and it has `deg φ` points if `φ` is separable (`card_geometricKer`), as every
isogeny is over a field of characteristic zero.

This is the kernel of the group homomorphism `W₁(K̄) → W₂(K̄)` induced by `φ`, as in the LMFDB. Tau
Ceti's `TauCeti.Isogeny.ker` is a different subgroup, of the points defined over `K` only. In
characteristic `p`, the group of points does not see the inseparable part of `φ`: it has as many
points as the separable degree of `φ` (`card_geometricKer_eq_separableDegree`), not `deg φ`. -/
noncomputable def geometricKer : AddSubgroup (W₁.map (algebraMap K (AlgebraicClosure K))).Point :=
  (Hom.ofIsogeny (φ.map (algebraMap K (AlgebraicClosure K)))).pointMapHom.ker

/-- An isogeny `φ` over `K` is **cyclic** (LMFDB `ec.isogeny`) if its kernel, the group of points
over an algebraic closure of `K` that `φ` sends to the point at infinity (`geometricKer`), is
cyclic. -/
def IsCyclic : Prop :=
  IsAddCyclic φ.geometricKer

instance : Finite φ.geometricKer :=
  (Hom.finite_setOf_pointMap_eq (Hom.ofIsogeny_ne_zero _) 0).to_subtype

variable (W₁) in
@[simp]
lemma geometricKer_id : (id W₁).geometricKer = ⊥ := by
  ext P
  simp [geometricKer, ← Hom.id_def]

variable (W₁) in
lemma isCyclic_id : (id W₁).IsCyclic := by
  rw [IsCyclic, geometricKer_id]
  exact Bot.isAddCyclic

lemma leftInverse_pointMap_map (hψ : ψ'.comp ψ = id W₂) : Function.LeftInverse
    (Hom.ofIsogeny (ψ'.map (algebraMap K (AlgebraicClosure K)))).pointMap
    (Hom.ofIsogeny (ψ.map (algebraMap K (AlgebraicClosure K)))).pointMap := fun P ↦ by
  rw [← Hom.comp_pointMap, Hom.ofIsogeny_comp_ofIsogeny, ← comp_map, hψ, id_map, ← Hom.id_def,
    Hom.id_pointMap]

lemma geometricKer_comp_of_comp_eq_id (hψ : ψ'.comp ψ = id W₂) :
    (ψ.comp φ).geometricKer = φ.geometricKer := by
  ext P
  simp only [geometricKer, AddMonoidHom.mem_ker, Hom.pointMapHom_apply, comp_map,
    ← Hom.ofIsogeny_comp_ofIsogeny, Hom.comp_pointMap]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, Hom.pointMap_zero]⟩
  rw [← leftInverse_pointMap_map hψ ((Hom.ofIsogeny _).pointMap P), h, Hom.pointMap_zero]

/-- **Composing with an isomorphism after an isogeny keeps it cyclic**, the kernel being the
same. -/
lemma isCyclic_comp_iff_of_comp_eq_id (hψ : ψ'.comp ψ = id W₂) :
    (ψ.comp φ).IsCyclic ↔ φ.IsCyclic := by
  rw [IsCyclic, IsCyclic, geometricKer_comp_of_comp_eq_id φ hψ]

/-- **Composing with an isomorphism before an isogeny keeps it cyclic**, the isomorphism carrying
one kernel onto the other. -/
lemma comp_isCyclic_iff_of_comp_eq_id {α : Isogeny W₀ W₁} {α' : Isogeny W₁ W₀}
    (hα : α'.comp α = id W₀) (hα' : α.comp α' = id W₁) : (φ.comp α).IsCyclic ↔ φ.IsCyclic := by
  let e : (W₀.map (algebraMap K (AlgebraicClosure K))).Point ≃+
      (W₁.map (algebraMap K (AlgebraicClosure K))).Point :=
    { toFun := (Hom.ofIsogeny (α.map (algebraMap K (AlgebraicClosure K)))).pointMap
      invFun := (Hom.ofIsogeny (α'.map (algebraMap K (AlgebraicClosure K)))).pointMap
      left_inv := leftInverse_pointMap_map hα
      right_inv := leftInverse_pointMap_map hα'
      map_add' := Hom.pointMap_add _ }
  have h : φ.geometricKer = (φ.comp α).geometricKer.map e.toAddMonoidHom := by
    ext Q
    rw [AddSubgroup.mem_map_equiv]
    simp [geometricKer, ← Hom.ofIsogeny_comp_ofIsogeny, e, leftInverse_pointMap_map hα' Q]
  rw [IsCyclic, IsCyclic, h]
  exact (e.addSubgroupMap _).isAddCyclic

lemma separableDegree_map {L : Type*} [Field L] (f : K →+* L) :
    (φ.map f).separableDegree = φ.separableDegree := by
  let p : ℕ := ringExpChar K
  have : ExpChar L p := expChar_of_injective_ringHom f.injective p
  have hcast {V₁ V₂ V : WeierstrassCurve.Affine L} (e : V₂ = V) (χ : Isogeny V₁ V₂)
      (χ' : Isogeny V₁ V) (h : e ▸ χ = χ') : χ.separableDegree = χ'.separableDegree := by
    subst e h
    rfl
  rcases exists_isSeparable_comp_iterateRelativeFrobeniusIsogeny_eq p φ with ⟨r, χ, _, hχ⟩
  have : Algebra.IsSeparable (χ.map f).fieldPullback.fieldRange
      ((W₁.map (iterateFrobenius K p r)).map f).FunctionField := isSeparable_map χ f
  rw [← degree_eq_separableDegree_of_comp_iterateRelativeFrobeniusIsogeny_eq hχ, ← hχ, comp_map,
    separableDegree_comp, separableDegree_eq_degree_of_isSeparable, degree_map,
    hcast _ _ _ (iterateRelativeFrobeniusIsogeny_map p W₁ r f),
    separableDegree_eq_one_of_isPurelyInseparable (iterateRelativeFrobeniusIsogeny p _ r), mul_one]

lemma card_ker_pointMapHom_eq_separableDegree [IsAlgClosed K] :
    Nat.card (Hom.ofIsogeny φ).pointMapHom.ker = φ.separableDegree := by
  let p : ℕ := ringExpChar K
  rcases exists_isSeparable_comp_iterateRelativeFrobeniusIsogeny_eq p φ with ⟨r, χ, _, hχ⟩
  have hF : Function.Injective
      (Hom.ofIsogeny (iterateRelativeFrobeniusIsogeny p W₁ r)).pointMapHom := fun P Q h ↦
    Point.mapAlong_injective _ (iterateFrobenius K p r).injective <| by simpa using h
  rw [← degree_eq_separableDegree_of_comp_iterateRelativeFrobeniusIsogeny_eq hχ, ← hχ,
    ← Hom.ofIsogeny_comp_ofIsogeny, Hom.comp_pointMapHom, ← AddMonoidHom.comap_ker,
    ← AddSubgroup.card_map_of_injective hF, AddSubgroup.map_comap_eq_self_of_surjective <|
      Hom.pointMap_surjective <| Hom.ofIsogeny_ne_zero _, card_ker_pointMapHom_ofIsogeny]

/-- **The kernel of an isogeny has as many points as its separable degree** (Silverman III.4.10):
`φ = χ ∘ Fʳ` for a separable isogeny `χ` of degree `deg_s φ` and the `r`-fold relative Frobenius
`Fʳ`, which is bijective on the points over an algebraic closure. -/
lemma card_geometricKer_eq_separableDegree : Nat.card φ.geometricKer = φ.separableDegree := by
  rw [geometricKer, card_ker_pointMapHom_eq_separableDegree, separableDegree_map]

/-- **The kernel of a separable isogeny `φ` has `deg φ` points** (LMFDB `ec.isogeny`, Silverman
III.4.10). Every isogeny over a field of characteristic zero is separable. -/
lemma card_geometricKer [Algebra.IsSeparable φ.fieldPullback.fieldRange W₁.FunctionField] :
    Nat.card φ.geometricKer = φ.degree := by
  rw [card_geometricKer_eq_separableDegree, separableDegree_eq_degree_of_isSeparable]

/-- **An isogeny of degree coprime to the characteristic is separable** (LMFDB `ec.isogeny`): after
composition with its dual it is multiplication by its degree, which is not zero in `K`. -/
lemma isSeparable_of_coprime_degree (p : ℕ) [CharP K p] (h : φ.degree.Coprime p) :
    Algebra.IsSeparable φ.fieldPullback.fieldRange W₁.FunctionField :=
  (φ.isSeparable_dual_and_self_iff.mpr <| (CharP.cast_eq_zero_iff K p _).not.mpr fun hp ↦
    CharP.char_ne_one K p <| h.symm.eq_one_of_dvd hp).2

/-- **An isogeny of prime degree is cyclic**: the number of points in its kernel is its separable
degree, which divides its degree. -/
lemma isCyclic_of_prime_degree (hφ : φ.degree.Prime) : φ.IsCyclic :=
  have : Fact φ.degree.Prime := ⟨hφ⟩
  isAddCyclic_of_card_dvd_prime <| φ.card_geometricKer_eq_separableDegree ▸
    Dvd.intro _ φ.separableDegree_mul_inseparableDegree

end TauCeti.Isogeny
