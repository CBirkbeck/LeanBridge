import Mathlib.AlgebraicGeometry.Limits
import TauCeti.Algebra.AlgebraicGroup.ConstantGroup.Scheme
import TauCeti.Algebra.AlgebraicGroup.RootsOfUnity.Scheme
import TauCeti.AlgebraicGeometry.FiniteEtale.EtaleLocallySplit
import TauCeti.CategoryTheory.Monoidal.Cartesian.Bilinear

/-!
# Symplectic isomorphisms of finite étale group schemes

LMFDB `alg.symplectic_isomorphism` defines symplectic structures on free `ℤ/Nℤ`-modules `M` of rank
two, as isomorphisms `⋀²M ≃ μ_N` or equivalently nondegenerate alternating pairings
`M × M → μ_N`, and symplectic isomorphisms between them (`LinearEquiv.IsSymplectic`,
`rootsOfUnity.exteriorSquareEquivPairing`, and for Galois modules `LinearEquiv.IsGaloisSymplectic`).
It adds that the same definition makes sense when `M` is replaced by a finite étale group scheme
that is `(ℤ/Nℤ)²` étale locally. This file gives that definition, through nondegenerate alternating
pairings (the exterior square of a group scheme is not needed):

* `μ_N` over a scheme `S` is the base change to `S` of Tau Ceti's group scheme `μ_N` over `Spec ℤ`
  (`TauCeti.RootsOfUnityGroup.groupScheme`);
* a group scheme `G` over `S` is `(ℤ/Nℤ)²` étale locally if every point of `S` lies in the image of
  an étale morphism `Spec A → S` over which `G` becomes the constant group scheme `(ℤ/Nℤ)²` (Tau
  Ceti's `TauCeti.ConstantGroup.groupScheme`);
* a symplectic structure on `G` is a morphism `e : G ×_S G ⟶ μ_N` that is bilinear and alternating
  (Tau Ceti's `TauCeti.CategoryTheory.IsBilinear` and `TauCeti.CategoryTheory.IsAlternating`,
  conditions on the `T`-valued points for every `T` over `S`) and nondegenerate at the geometric
  points `Spec Ω → S` of `S`, `Ω` algebraically closed;
* a symplectic isomorphism from `(G, e)` to `(G', e')` is an isomorphism of group schemes
  `φ : G ≅ G'` with `e' (φ x, φ y) = e (x, y)`.

For every `N ≥ 1`, the constant group scheme `(ℤ/Nℤ)²` over an affine scheme is finite étale and
`(ℤ/Nℤ)²` étale locally. For `N = 1`, the trivial group scheme over any `S`, with the trivial
pairing, is a finite étale group scheme that is `(ℤ/1ℤ)²` étale locally with a symplectic structure,
and the identity is a symplectic isomorphism.

## Main definitions

* `AlgebraicGeometry.Scheme.rootsOfUnityGroupScheme`: the group scheme `μ_N` over `S`.
* `AlgebraicGeometry.Scheme.IsEtaleLocallyZModSq` (LMFDB `alg.symplectic_isomorphism`): a group
  scheme that is `(ℤ/Nℤ)²` étale locally.
* `AlgebraicGeometry.Scheme.IsSymplecticPairing` (LMFDB `alg.symplectic_isomorphism`): a
  symplectic structure, a nondegenerate alternating pairing `G ×_S G ⟶ μ_N`.
* `AlgebraicGeometry.Scheme.IsSymplecticIso` (LMFDB `alg.symplectic_isomorphism`): a symplectic
  isomorphism of group schemes.

## Main results

* `AlgebraicGeometry.Scheme.isSymplecticIso_iff`: an isomorphism is symplectic if and only if
  `e' (φ x, φ y) = e (x, y)` for all `T`-valued points `x` and `y`.
* `AlgebraicGeometry.Scheme.isEtaleLocallyZModSq_constantGroupScheme`: the constant group scheme
  `(ℤ/Nℤ)²` is `(ℤ/Nℤ)²` étale locally.
* `AlgebraicGeometry.Scheme.isEtaleLocallyZModSq_trivial`: the trivial group scheme is `(ℤ/1ℤ)²`
  étale locally.
* `AlgebraicGeometry.Scheme.isSymplecticPairing_trivial`: the trivial pairing is a symplectic
  structure on the trivial group scheme, with values in `μ_1`.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj TauCeti
  CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme

variable {S : Scheme.{u}} (N : ℕ)

variable (S) in
/-- The group scheme `μ_N` of `N`-th roots of unity over a scheme `S`: the base change to `S` of
Tau Ceti's group scheme `μ_N` over `Spec ℤ` (`TauCeti.RootsOfUnityGroup.groupScheme`). -/
noncomputable def rootsOfUnityGroupScheme : Grp (Over S) :=
  (Over.pullback (specULiftZIsTerminal.from S)).mapGrp.obj
    (RootsOfUnityGroup.groupScheme (ULift.{u} ℤ) N)

variable [NeZero N] in
/-- A group scheme `G` over `S` is **`(ℤ/Nℤ)²` étale locally** (LMFDB `alg.symplectic_isomorphism`)
if every point of `S` lies in the image of an étale morphism `g : Spec A → S` such that the base
change of `G` along `g` is isomorphic, as a group scheme over `Spec A`, to the constant group
scheme `(ℤ/Nℤ)²` (Tau Ceti's `TauCeti.ConstantGroup.groupScheme`). -/
def IsEtaleLocallyZModSq (G : Grp (Over S)) : Prop :=
  ∀ s : S, ∃ (A : Type u) (_ : CommRing A) (g : Spec (.of A) ⟶ S), Etale g ∧ s ∈ Set.range g ∧
    Nonempty ((Over.pullback g).mapGrp.obj G ≅
      ConstantGroup.groupScheme A (ULift.{u} (Multiplicative (ZMod N × ZMod N))))

variable {N} {G G' : Grp (Over S)} (e : G.X ⊗ G.X ⟶ (rootsOfUnityGroupScheme S N).X)
  (e' : G'.X ⊗ G'.X ⟶ (rootsOfUnityGroupScheme S N).X)

/-- A **symplectic structure** (LMFDB `alg.symplectic_isomorphism`) on a group scheme `G` over `S`,
such as a finite étale group scheme that is `(ℤ/Nℤ)²` étale locally: a morphism
`e : G ×_S G ⟶ μ_N` that is bilinear and alternating (Tau Ceti's
`TauCeti.CategoryTheory.IsBilinear` and `TauCeti.CategoryTheory.IsAlternating`) and nondegenerate
at every geometric point `t : Spec Ω → S`, `Ω` algebraically closed: if `e (x, y) = 1` for all the
`Ω`-points `y` of `G` over `t`, then `x = 1`, and symmetrically. -/
structure IsSymplecticPairing : Prop where
  /-- The pairing is bilinear. -/
  isBilinear : IsBilinear e
  /-- The pairing is alternating. -/
  isAlternating : IsAlternating e
  /-- The pairing is left nondegenerate at every geometric point. -/
  eq_one_of_forall_left (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (t : Spec (.of Ω) ⟶ S)
    (x : Over.mk t ⟶ G.X) : (∀ y : Over.mk t ⟶ G.X, lift x y ≫ e = 1) → x = 1
  /-- The pairing is right nondegenerate at every geometric point. -/
  eq_one_of_forall_right (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (t : Spec (.of Ω) ⟶ S)
    (y : Over.mk t ⟶ G.X) : (∀ x : Over.mk t ⟶ G.X, lift x y ≫ e = 1) → y = 1

/-- An isomorphism `φ : G ≅ G'` of group schemes over `S` with symplectic structures
`e : G ×_S G ⟶ μ_N` and `e' : G' ×_S G' ⟶ μ_N` is a **symplectic isomorphism**
(LMFDB `alg.symplectic_isomorphism`) if `e' (φ x, φ y) = e (x, y)`, that is `(φ × φ) ≫ e' = e`: the
isomorphism it induces between the symplectic structures is the identity of `μ_N`
(`AlgebraicGeometry.Scheme.isSymplecticIso_iff`). -/
def IsSymplecticIso (φ : G ≅ G') : Prop :=
  (φ.hom.hom.hom ⊗ₘ φ.hom.hom.hom) ≫ e' = e

variable {e e'} in
/-- **An isomorphism is symplectic exactly when it preserves the pairings**:
`e' (φ x, φ y) = e (x, y)` for all `T`-valued points `x` and `y` of `G`, for every `T` over `S`. -/
lemma isSymplecticIso_iff {φ : G ≅ G'} : IsSymplecticIso e e' φ ↔ ∀ ⦃T : Over S⦄ (x y : T ⟶ G.X),
    lift (x ≫ φ.hom.hom.hom) (y ≫ φ.hom.hom.hom) ≫ e' = lift x y ≫ e := by
  refine ⟨fun h T x y ↦ by rw [← h, lift_map_assoc], fun h ↦ ?_⟩
  simpa [IsSymplecticIso] using h (fst G.X G.X) (snd G.X G.X)

lemma isSymplecticIso_refl : IsSymplecticIso e e (Iso.refl G) := by
  simp [IsSymplecticIso]

/-- The constant group scheme over `Spec A` of a trivial group is terminal: its structure morphism
`Spec (Γ → A) → Spec A` is an isomorphism. -/
noncomputable def isTerminalConstantGroupScheme (A : Type u) [CommRing A] (Γ : Type u) [Group Γ]
    [Subsingleton Γ] : IsTerminal (ConstantGroup.groupScheme A Γ).X :=
  letI _ : Unique Γ := uniqueOfSubsingleton 1
  letI e : ConstantGroup.coordinateRing A Γ ≃ₐ[A] A :=
    (ConstantGroup.functionAlgEquiv A Γ).trans (AlgEquiv.funUnique A Γ A)
  haveI he : ⇑(algebraMap A (ConstantGroup.coordinateRing A Γ)) = e.symm :=
    congrArg DFunLike.coe (Subsingleton.elim (Algebra.ofId A _) e.symm.toAlgHom)
  haveI : IsIso (CommRingCat.ofHom (algebraMap A (ConstantGroup.coordinateRing A Γ))) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr (he ▸ e.symm.bijective)
  haveI : IsIso (ConstantGroup.groupScheme A Γ).X.hom := by
    rw [ConstantGroup.groupScheme_X_hom]
    infer_instance
  Over.mkIdTerminal.ofIso (Over.isoMk (asIso (ConstantGroup.groupScheme A Γ).X.hom).symm (by simp))

variable (N) in
/-- **The constant group scheme `(ℤ/Nℤ)²` over `Spec A` is `(ℤ/Nℤ)²` étale locally**, through the
identity of `Spec A`; it is finite étale (Tau Ceti's `TauCeti.ConstantGroup.isFinite_groupScheme`
and `TauCeti.ConstantGroup.etale_groupScheme`). -/
lemma isEtaleLocallyZModSq_constantGroupScheme (A : Type u) [CommRing A] [NeZero N] :
    IsEtaleLocallyZModSq N
      (ConstantGroup.groupScheme A (ULift.{u} (Multiplicative (ZMod N × ZMod N)))) :=
  fun s ↦ ⟨A, inferInstance, 𝟙 _, inferInstance, ⟨s, rfl⟩,
    ⟨(Functor.mapGrpNatIso Over.pullbackId).app _ ≪≫ Functor.mapGrpIdIso.app _⟩⟩

variable (S)

instance : IsFinite (Grp.trivial (Over S)).X.hom :=
  inferInstanceAs (IsFinite (𝟙 S))

instance : Etale (Grp.trivial (Over S)).X.hom :=
  inferInstanceAs (Etale (𝟙 S))

/-- **The trivial group scheme over `S` is `(ℤ/1ℤ)²` étale locally**: over every affine open of
`S`, it is the constant group scheme of the trivial group `(ℤ/1ℤ)²`. -/
lemma isEtaleLocallyZModSq_trivial : IsEtaleLocallyZModSq 1 (Grp.trivial (Over S)) := by
  intro s
  rcases Hom.exists_split_etaleLocally (𝟙 S) s with ⟨A, g, hg, a, rfl, -⟩
  let h₁ : IsTerminal ((Over.pullback g).mapGrp.obj (Grp.trivial (Over S))).X :=
    IsTerminal.isTerminalObj (Over.pullback g) _ isTerminalTensorUnit
  let h₂ :
      IsTerminal (ConstantGroup.groupScheme A (ULift.{u} (Multiplicative (ZMod 1 × ZMod 1)))).X :=
    isTerminalConstantGroupScheme A _
  exact ⟨A, inferInstance, g, hg, ⟨a, rfl⟩,
    ⟨Grp.mkIso (h₁.uniqueUpToIso h₂) (h₂.hom_ext _ _) (h₂.hom_ext _ _)⟩⟩

/-- **The trivial pairing is a symplectic structure on the trivial group scheme**, with values in
`μ_1`: it is bilinear and alternating, and the trivial group scheme has no nontrivial points. -/
lemma isSymplecticPairing_trivial : IsSymplecticPairing (N := 1) (G := Grp.trivial (Over S)) 1 where
  isBilinear := ⟨fun _ _ _ ↦ by simp, fun _ _ _ ↦ by simp⟩
  isAlternating _ _ := MonObj.comp_one _
  eq_one_of_forall_left _ _ _ _ x _ := toUnit_unique x 1
  eq_one_of_forall_right _ _ _ _ y _ := toUnit_unique y 1

end AlgebraicGeometry.Scheme
