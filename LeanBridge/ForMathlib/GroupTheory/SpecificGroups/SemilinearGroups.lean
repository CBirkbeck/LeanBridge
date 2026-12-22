import LeanBridge.ForMathlib.GroupTheory.SpecificGroups.UnitaryCenter
import LeanBridge.ForMathlib.LinearAlgebra.AffineSpace.AffineSemilinear

/-!
# Unitary and symplectic groups twisted by field automorphisms

The automorphisms of a field act entrywise on invertible matrices
(`Matrix.GeneralLinearGroup.entrywiseAut`), and this action preserves the unitary and the symplectic
groups: an automorphism of `𝔽_{q²}` commutes with the conjugation `x ↦ x ^ q`, and the matrix `J` of
the standard alternating form has entries `0` and `±1`. As for `ΓL` and `ΣL`
(`Matrix.GeneralSemilinearGroup`, `Matrix.SpecialSemilinearGroup`), the semidirect products
`ΓU(n, q) = GU(n, q) ⋊ Aut(𝔽_{q²})` and `ΣSp(2m, F) = Sp(2m, F) ⋊ Aut(F/K)` are the semilinear
unitary and symplectic groups, and `PΓU(n, q)` and `PΣSp(2m, F)` are their quotients by the image of
the centre of `GU(n, q)` and of `Sp(2m, F)`, the scalar matrices they contain
(`Matrix.center_generalUnitaryGroup` for `GU(n, q)`). The affine group
`AΣSp(2m, F) = ASp(2m, F) ⋊ Aut(F/K)` restricts the action of `Aut(F/K)` on the affine group by
conjugation (`AffineEquiv.conjAlgEquivHom`), which preserves `ASp(2m, F)`.

These are the LMFDB's `PΓU(n, q)`, `PΣSp(n, q)` and `AΣSp(n, q)` (LMFDB `group.lie_type`), read as
semilinear groups as in the recorded correction of the knowl, which calls the first two automorphism
groups and the third the affine special symplectic group. For `F = 𝔽_q`, that is `GaloisField p r`
with `r ≠ 0` and `q = p ^ r`, and `K = ZMod p`, every field automorphism of `F` fixes `K`, so
`Aut(F/K)` is the group of field automorphisms of `𝔽_q`, cyclic of order `r`; as in the LMFDB, the
first argument of `ΣSp` and `AΣSp` is the dimension `2m`, here the cardinality of `l ⊕ l`.

## Main definitions

* `Matrix.generalUnitaryEntrywiseAut`, `Matrix.symplecticEntrywiseAut`: the entrywise actions on
  `GU(n, q)` and `Sp(2m, F)`.
* `Matrix.GeneralUnitarySemilinearGroup`: `ΓU(n, q)`.
* `Matrix.ProjectiveGeneralUnitarySemilinearGroup` (LMFDB `group.lie_type`): `PΓU(n, q)`.
* `Matrix.SymplecticSemilinearGroup`: `ΣSp(2m, F)`.
* `Matrix.ProjectiveSymplecticSemilinearGroup` (LMFDB `group.lie_type`): `PΣSp(2m, F)`.
* `AffineEquiv.AffineSymplecticSemilinearGroup` (LMFDB `group.lie_type`): `AΣSp(2m, F)`.

## Main results

* `SemidirectProduct.natCard_quotient_map_inl`: the order of `(N ⋊ G) ⧸ H` for a subgroup `H` of `N`
  is `|N ⧸ H| |G|`.
* `Matrix.natCard_projectiveGeneralUnitarySemilinearGroup`: `|PΓU(n, q)| = 2 r |PGU(n, q)|`.
* `Matrix.natCard_projectiveSymplecticSemilinearGroup`: `|PΣSp(2m, q)| = r |PSp(2m, q)|`.
* `AffineEquiv.conjAlgEquiv_mem_affineSymplecticGroup`: the action of `Aut(F/K)` on the affine group
  preserves `ASp(2m, F)`.
* `AffineEquiv.natCard_affineSymplecticSemilinearGroup`: `|AΣSp(2m, q)| = r |ASp(2m, q)|`.
-/

open TauCeti

open SemidirectProduct (inl)

namespace SemidirectProduct

/-- The quotient of `N ⋊ G` by the image of a subgroup `H` of a finite group `N` has order
`|N ⧸ H| |G|`. -/
lemma natCard_quotient_map_inl {N G : Type*} [Group N] [Group G] {φ : G →* MulAut N} [Finite N]
    (H : Subgroup N) : Nat.card ((N ⋊[φ] G) ⧸ H.map inl) = Nat.card (N ⧸ H) * Nat.card G := by
  have h : Nat.card (N ⋊[φ] G) =
      Nat.card ((N ⋊[φ] G) ⧸ H.map inl) * Nat.card (H.map (inl : N →* N ⋊[φ] G)) :=
    Subgroup.card_eq_card_quotient_mul_card_subgroup _
  rw [card, Subgroup.card_map_of_injective inl_injective,
    H.card_eq_card_quotient_mul_card_subgroup] at h
  exact Nat.eq_of_mul_eq_mul_right Nat.card_pos (h.symm.trans (by ring1))

end SemidirectProduct

private lemma natCard_algEquiv_galoisField {p r : ℕ} [Fact p.Prime] (hr : r ≠ 0) :
    Nat.card (GaloisField p r ≃ₐ[ZMod p] GaloisField p r) = r :=
  (IsGalois.card_aut_eq_finrank _ _).trans (GaloisField.finrank p hr)

variable (n p r : ℕ) [Fact p.Prime] (l K F : Type*) [Fintype l] [DecidableEq l] [CommSemiring K]
  [CommRing F] [Algebra K F]

namespace Matrix

/-- The entrywise action `τ • M = (τ (M i j))` of the automorphisms of `𝔽_{q²}` on `GU(n, q)`,
`q = p ^ r`: an automorphism `τ` commutes with the conjugation `x ↦ x ^ q`. -/
noncomputable def generalUnitaryEntrywiseAut :
    (GaloisField p (2 * r) ≃ₐ[ZMod p] GaloisField p (2 * r)) →*
      MulAut (generalUnitaryGroup n p r) :=
  GeneralLinearGroup.entrywiseAut.restrictMulAut _ fun τ g hg ↦ by
    rw [mem_sesquiUnitaryGroup_iff] at hg ⊢
    rw [← map_inv, GeneralLinearGroup.coe_entrywiseAut, GeneralLinearGroup.coe_entrywiseAut, ← hg,
      transpose_map, Matrix.map_map, Matrix.map_map]
    congr 2
    ext x
    simp [iterateFrobenius_def]

lemma coe_generalUnitaryEntrywiseAut (τ : GaloisField p (2 * r) ≃ₐ[ZMod p] GaloisField p (2 * r))
    (g : generalUnitaryGroup n p r) : (generalUnitaryEntrywiseAut n p r τ g).1.1 = g.1.1.map τ :=
  rfl

/-- The **general unitary semilinear group** `ΓU(n, q) = GU(n, q) ⋊ Aut(𝔽_{q²})`, `q = p ^ r`, the
automorphisms of `𝔽_{q²}` acting entrywise. -/
noncomputable abbrev GeneralUnitarySemilinearGroup : Type :=
  generalUnitaryGroup n p r ⋊[generalUnitaryEntrywiseAut n p r]
    (GaloisField p (2 * r) ≃ₐ[ZMod p] GaloisField p (2 * r))

/-- The **projective general unitary semilinear group** `PΓU(n, q)` (LMFDB `group.lie_type`, with
the recorded correction: a semilinear group, not the automorphism group of `PGU(n, q)`),
`q = p ^ r`: the quotient of `ΓU(n, q)` by the image of the centre of `GU(n, q)`, which for `r ≠ 0`
is the subgroup of scalar matrices of `GU(n, q)` (`Matrix.center_generalUnitaryGroup`). -/
noncomputable abbrev ProjectiveGeneralUnitarySemilinearGroup : Type :=
  GeneralUnitarySemilinearGroup n p r ⧸ (Subgroup.center (generalUnitaryGroup n p r)).map inl

/-- **`|PΓU(n, q)| = 2 r |PGU(n, q)|`** (LMFDB `group.lie_type`), for `q = p ^ r` with `r ≠ 0`:
`𝔽_{q²}` has `2 r` automorphisms. -/
lemma natCard_projectiveGeneralUnitarySemilinearGroup (hr : r ≠ 0) :
    Nat.card (ProjectiveGeneralUnitarySemilinearGroup n p r) =
      2 * r * Nat.card (projectiveGeneralUnitaryGroup n p r) := by
  rw [SemidirectProduct.natCard_quotient_map_inl, natCard_algEquiv_galoisField (by omega),
    Nat.card_congr (projectiveGeneralUnitaryGroupEquiv n hr).toEquiv, mul_comm]

/-- The entrywise action `τ • M = (τ (M i j))` of the automorphisms of `F` over `K` on the
symplectic group `Sp(2m, F)`, `m` the cardinality of `l`, as Tau Ceti's subgroup
`TauCeti.GLSymplectic l F` of `GL_{2m}(F)`. -/
def symplecticEntrywiseAut : (F ≃ₐ[K] F) →* MulAut (GLSymplectic l F) :=
  GeneralLinearGroup.entrywiseAut.restrictMulAut _ fun τ g hg ↦ by
    rw [GLSymplectic.mem_iff_mem_symplecticGroup, GeneralLinearGroup.coe_entrywiseAut]
    exact SymplecticGroup.map_mem hg τ

lemma coe_symplecticEntrywiseAut (τ : F ≃ₐ[K] F) (g : GLSymplectic l F) :
    (symplecticEntrywiseAut l K F τ g).1.1 = g.1.1.map τ :=
  rfl

/-- The **symplectic semilinear group** `ΣSp(2m, F) = Sp(2m, F) ⋊ Aut(F/K)`, `m` the cardinality of
`l`, the automorphisms of `F` over `K` acting entrywise. For `K = ZMod p` and `F = GaloisField p r`
with `r ≠ 0`, it is `ΣSp(2m, q)` with `q = p ^ r`. -/
abbrev SymplecticSemilinearGroup : Type _ :=
  GLSymplectic l F ⋊[symplecticEntrywiseAut l K F] (F ≃ₐ[K] F)

/-- The **projective symplectic semilinear group** `PΣSp(2m, F)` (LMFDB `group.lie_type`, with the
recorded correction: a semilinear group, not the automorphism group of `PSp(2m, F)`): the quotient
of `ΣSp(2m, F)` by the image of the centre of `Sp(2m, F)`, its scalar matrices `c` with `c² = 1`
(`±1` over a field). For `K = ZMod p` and `F = GaloisField p r` with `r ≠ 0`, it is `PΣSp(2m, q)`
with `q = p ^ r`. -/
abbrev ProjectiveSymplecticSemilinearGroup : Type _ :=
  SymplecticSemilinearGroup l K F ⧸ (Subgroup.center (GLSymplectic l F)).map inl

variable {p r} in
/-- **`|PΣSp(2m, q)| = r |PSp(2m, q)|`** (LMFDB `group.lie_type`), for `q = p ^ r` with `r ≠ 0`,
`PSp(2m, q)` being the quotient of `Sp(2m, q)` by its centre. -/
lemma natCard_projectiveSymplecticSemilinearGroup (hr : r ≠ 0) :
    Nat.card (ProjectiveSymplecticSemilinearGroup l (ZMod p) (GaloisField p r)) =
      r * Nat.card (GLSymplectic l (GaloisField p r) ⧸
        Subgroup.center (GLSymplectic l (GaloisField p r))) := by
  rw [SemidirectProduct.natCard_quotient_map_inl, natCard_algEquiv_galoisField hr, mul_comm]

end Matrix

namespace AffineEquiv

variable {l K F} in
/-- **The action of `Aut(F/K)` on `AGL(F^{2m})` preserves `ASp(2m, F)`**: the linear part of the
conjugate of `x ↦ M x + v` is `σ(M)`, symplectic with `M`. -/
lemma conjAlgEquiv_mem_affineSymplecticGroup (σ : F ≃ₐ[K] F) {f : (l ⊕ l → F) ≃ᵃ[F] (l ⊕ l → F)}
    (hf : f ∈ affineSymplecticGroup l F) : f.conjAlgEquiv σ ∈ affineSymplecticGroup l F := by
  rw [affineSymplecticGroup, Subgroup.mem_comap, linearMatrixHom_conjAlgEquiv]
  exact (Matrix.symplecticEntrywiseAut l K F σ ⟨_, hf⟩).2

/-- The **affine symplectic semilinear group** `AΣSp(2m, F) = ASp(2m, F) ⋊ Aut(F/K)` (LMFDB
`group.lie_type`, with the recorded correction: `ASp(2m, F)` extended by the automorphisms of the
field, which the knowl calls the affine special symplectic group), `m` the cardinality of `l`: the
automorphisms of `F` over `K` act by conjugation with their coordinatewise action, which preserves
`ASp(2m, F)`. For `K = ZMod p` and `F = GaloisField p r` with `r ≠ 0`, it is `AΣSp(2m, q)` with
`q = p ^ r`. -/
abbrev AffineSymplecticSemilinearGroup : Type _ :=
  affineSymplecticGroup l F ⋊[(conjAlgEquivHom (l ⊕ l) K F).restrictMulAut _
    fun σ _ ↦ conjAlgEquiv_mem_affineSymplecticGroup σ] (F ≃ₐ[K] F)

variable {p r} in
/-- **`|AΣSp(2m, q)| = r |ASp(2m, q)|`** (LMFDB `group.lie_type`), for `q = p ^ r` with `r ≠ 0`. -/
lemma natCard_affineSymplecticSemilinearGroup (hr : r ≠ 0) :
    Nat.card (AffineSymplecticSemilinearGroup l (ZMod p) (GaloisField p r)) =
      r * Nat.card (affineSymplecticGroup l (GaloisField p r)) := by
  rw [SemidirectProduct.card, natCard_algEquiv_galoisField hr, mul_comm]

end AffineEquiv
