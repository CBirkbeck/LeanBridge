import LeanBridge.ForMathlib.AlgebraicGeometry.AbelianVariety.SimpleEndAlgebra
import TauCeti.AlgebraicGeometry.AbelianVariety.Image
import TauCeti.AlgebraicGeometry.AbelianVariety.Isogeny.Dimension
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.AbelianVariety

/-!
# The endomorphism algebra of an abelian variety of dimension one

Let `A` and `B` be abelian varieties of dimension one over a field `K`. A nonzero homomorphism
`A ⟶ B` is surjective, since its image is an abelian subvariety of `B` of dimension one, hence all
of `B`; so it is an isogeny. In particular, `A` and `B` are isogenous as soon as there is a nonzero
homomorphism between them, and a nonzero endomorphism of `A` becomes invertible with rational
coefficients. Every nonzero element of the rational endomorphism algebra `End0 A = ℚ ⊗ End(A)` is
a nonzero rational multiple of such an endomorphism, hence a unit, over any field. So `End0 A` is a
division algebra once it is nonzero, as it is in characteristic zero
(`TauCeti.AlgebraicGeometry.AbelianVariety.nontrivial_end0`).

Over `ℚ`, the dimension of `End0 A` divides that of `A` (Ribet's argument,
`LeanBridge.finrank_end0_dvd`), so `End0 A` is `ℚ`, and the endomorphism algebra of a power `Aⁿ` is
the matrix algebra `Mₙ(ℚ)`. For the square of an elliptic curve over `ℚ` this is the last case
`M₂(ℚ)` of LMFDB `g2c.end_alg`.

## Main results

* `LeanBridge.isIsogeny_of_ne_one_of_dim_eq_one` (LMFDB `g2c.end_alg`): a nonzero homomorphism
  between abelian varieties of dimension one is an isogeny.
* `LeanBridge.isUnit_of_ne_zero_of_dim_eq_one` (LMFDB `g2c.end_alg`): every nonzero element of the
  endomorphism algebra of an abelian variety of dimension one is a unit.
* `LeanBridge.nonempty_end0_algEquiv_rat_of_dim_eq_one`: the endomorphism algebra of an abelian
  variety of dimension one over `ℚ` is `ℚ`.
* `LeanBridge.nonempty_end0_pi_algEquiv_matrix_of_dim_eq_one` (LMFDB `g2c.end_alg`): the
  endomorphism algebra of a power `Aⁿ` of an abelian variety of dimension one over `ℚ` is `Mₙ(ℚ)`.
* `LeanBridge.nonempty_end0_pi_toAbelianVariety_algEquiv_matrix` (LMFDB `g2c.end_alg`): the
  endomorphism algebra of a power `Eⁿ` of an elliptic curve `E` over `ℚ` is `Mₙ(ℚ)`.

## References

* J. S. Milne, *Abelian Varieties*, Chapter I, §10.
-/

open CategoryTheory TauCeti AlgebraicGeometry AbelianVariety

open scoped Hom

namespace LeanBridge

variable {K : Type*} [Field K] {A B : AbelianVariety K} {E : AbelianVariety ℚ} {ι : Type*}
  [Fintype ι] [DecidableEq ι]

/-- **A nonzero homomorphism between abelian varieties of dimension one is an isogeny**, over any
field (LMFDB `g2c.end_alg`): its image is an abelian subvariety of dimension one of `B`, hence all
of `B`. Tau Ceti writes the group of homomorphisms multiplicatively, so `f ≠ 1` says that `f` is not
the zero homomorphism. In particular, abelian varieties of dimension one that are not isogenous have
no nonzero homomorphism between them. -/
lemma isIsogeny_of_ne_one_of_dim_eq_one (hA : A.dim = 1) (hB : B.dim = 1) {f : A ⟶ B} (hf : f ≠ 1) :
    IsIsogeny f := by
  have hsub {D : AbelianVariety K} (i : D ⟶ B) (hi : IsClosedImmersion (Hom.toSchemeHom i)) :
      D.dim = 0 ∨ IsIso i := by
    refine (lt_or_ge D.dim B.dim).imp (fun h ↦ ?_) fun h ↦ ?_
    · rw [hB, ← finrank_tangentSpace_eq_dim] at h
      rw [← finrank_tangentSpace_eq_dim]
      exact_mod_cast Nat.lt_one_iff.mp (mod_cast h)
    · have : Surjective (Hom.toSchemeHom i) := (isIsogeny_of_isFinite i h).surjective
      have : IsIso (Hom.toSchemeHom i) := isIso_of_isClosedImmersion_of_surjective _
      exact isIso_of_isIso_toSchemeHom i
  have : Surjective (Hom.toSchemeHom f) := surjective_of_ne_one_of_dim_eq_zero_or_isIso f hf hsub
  exact isIsogeny_of_surjective_of_dim_eq f (hA.trans hB.symm)

/-- **A nonzero element of the endomorphism algebra of an abelian variety of dimension one is a
unit**, over any field (LMFDB `g2c.end_alg`): `End0 A` is a division algebra once it is nonzero. The
element is a nonzero rational multiple of a nonzero endomorphism, which is an isogeny. -/
lemma isUnit_of_ne_zero_of_dim_eq_one (h1 : A.dim = 1) {x : End0 A} (hx : x ≠ 0) : IsUnit x := by
  rcases ((CoefficientHom.endEquiv ℚ A).symm x).exists_zsmul_eq_ofHom with ⟨n, g, hn, hg⟩
  have hg1 : g ≠ 1 := by
    rintro rfl
    rw [CoefficientHom.ofHom_one, ← Int.cast_smul_eq_zsmul ℚ, smul_eq_zero, Int.cast_eq_zero,
      LinearEquiv.map_eq_zero_iff] at hg
    exact hg.elim hn hx
  have hu : IsUnit (CoefficientHom.endEquiv ℚ A (CoefficientHom.ofHom ℚ g)) := by
    rw [CoefficientHom.endEquiv_ofHom]
    exact (isIsogeny_of_ne_one_of_dim_eq_one h1 h1 hg1).isUnit_includeRight_end0
  rw [← hg, map_zsmul, LinearEquiv.apply_symm_apply, ← Int.cast_smul_eq_zsmul ℚ] at hu
  exact ((Int.cast_ne_zero.mpr hn).isUnit.map (algebraMap ℚ (End0 A))).mul_left_iff.mp
    (Algebra.smul_def (n : ℚ) x ▸ hu)

/-- **The endomorphism algebra of an abelian variety of dimension one over `ℚ` is `ℚ`.** -/
lemma nonempty_end0_algEquiv_rat_of_dim_eq_one (h1 : E.dim = 1) : Nonempty (End0 E ≃ₐ[ℚ] ℚ) :=
  nonempty_end0_algEquiv_rat (fun _ ↦ isUnit_of_ne_zero_of_dim_eq_one h1) h1

/-- **The endomorphism algebra of a power of an abelian variety of dimension one over `ℚ` is a
matrix algebra over `ℚ`** (LMFDB `g2c.end_alg`): `End0 (Eⁿ) ≃ₐ[ℚ] Mₙ(ℚ)`, the last case `M₂(ℚ)` of
the knowl for the square. -/
lemma nonempty_end0_pi_algEquiv_matrix_of_dim_eq_one (h1 : E.dim = 1) :
    Nonempty (End0 (∏ᶜ fun _ : ι ↦ E) ≃ₐ[ℚ] Matrix ι ι ℚ) :=
  nonempty_end0_pi_algEquiv_matrix (fun _ ↦ isUnit_of_ne_zero_of_dim_eq_one h1) h1

/-- **The endomorphism algebra of a power of an elliptic curve over `ℚ` is a matrix algebra over
`ℚ`** (LMFDB `g2c.end_alg`): for an elliptic curve `W` over `ℚ`, `End0 (Eⁿ) ≃ₐ[ℚ] Mₙ(ℚ)` for the
abelian variety `E` of `W`, so that the square `E × E` is in the last case `M₂(ℚ)` of the knowl. -/
lemma nonempty_end0_pi_toAbelianVariety_algEquiv_matrix (W : WeierstrassCurve ℚ) [W.IsElliptic] :
    Nonempty (End0 (∏ᶜ fun _ : ι ↦ W.toAbelianVariety) ≃ₐ[ℚ] Matrix ι ι ℚ) :=
  nonempty_end0_pi_algEquiv_matrix_of_dim_eq_one W.dim_toAbelianVariety

end LeanBridge
