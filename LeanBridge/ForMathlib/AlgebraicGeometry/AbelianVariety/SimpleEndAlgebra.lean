import TauCeti.AlgebraicGeometry.AbelianVariety.End.Matrix
import TauCeti.AlgebraicGeometry.AbelianVariety.End.TangentSpace
import TauCeti.AlgebraicGeometry.AbelianVariety.Isogeny.Coefficient
import Mathlib.Algebra.QuadraticAlgebra.Rat

/-!
# The endomorphism algebra of a simple abelian surface over `ℚ`

Let `A` be an abelian variety over `ℚ` whose rational endomorphism algebra `End0 A = ℚ ⊗ End(A)`
(LMFDB `g2c.end_alg`) is a division algebra, as it is when `A` is simple. The differential at the
identity makes the tangent space `T₀A`, a `ℚ`-vector space of dimension `dim A`, a module over
`End0 A`, so `End0 A` has finite dimension over `ℚ`, dividing `dim A` (Ribet's argument, as in
`TauCeti.AlgebraicGeometry.AbelianVariety.finrank_dvd_finrank_tangentSpace`). In dimension one
`End0 A` is `ℚ`, and the endomorphism algebra of a power `Aⁿ` is then `Mₙ(ℚ)`: for the square of an
elliptic curve this is the last case `M₂(ℚ)` of the knowl. For an abelian surface, `End0 A` has
dimension `1` or `2` over `ℚ`, and a division algebra of dimension `2` over `ℚ` is a quadratic field
`ℚ(√d)`, `QuadraticAlgebra ℚ d 0` for a squarefree integer `d ≠ 1`: so `End0 A` is `ℚ`, a real
quadratic field (`d > 1`) or an imaginary quadratic field (`d < 0`), the first three cases of the
knowl.

The hypothesis is that every nonzero element of `End0 A` is a unit. It holds in dimension one
(`LeanBridge.isUnit_of_ne_zero_of_dim_eq_one`). Tau Ceti proves it for its simple abelian varieties,
the nonzero ones without proper nonzero abelian subvarieties
(`TauCeti.AlgebraicGeometry.AbelianVariety.IsSimple.isUnit_of_ne_zero`), but that module cannot be
imported together with LeanBridge's simplicity (LMFDB `ag.simple`), a declaration of the same name.
For LeanBridge's simplicity, not being isogenous to a product of abelian varieties of lower
dimension, it would follow from Poincaré's complete reducibility, which no tree has; conversely, in
characteristic zero, it makes `A` simple in LeanBridge's sense when `End0 A` is nonzero
(`LeanBridge.isSimple_of_isUnit_of_ne_zero`).

## Main results

* `LeanBridge.exists_squarefree_algEquiv_quadraticAlgebra`: a division algebra of dimension `2`
  over `ℚ` is isomorphic to `ℚ(√d)` for a squarefree integer `d ≠ 1`.
* `LeanBridge.finrank_end0_dvd` (LMFDB `g2c.end_alg`): the dimension of a division algebra `End0 A`
  over `ℚ` divides the dimension of `A`.
* `LeanBridge.finiteDimensional_end0`: such an `End0 A` has finite dimension over `ℚ`.
* `LeanBridge.nonempty_end0_algEquiv_rat`: if `A` has dimension one, `End0 A` is `ℚ`.
* `LeanBridge.nonempty_end0_pi_algEquiv_matrix` (LMFDB `g2c.end_alg`): if `A` has dimension one,
  `End0 (Aⁿ)` is `Mₙ(ℚ)`.
* `LeanBridge.end0_trichotomy` (LMFDB `g2c.end_alg`): if `A` is an abelian surface, `End0 A` is
  `ℚ`, a real quadratic field or an imaginary quadratic field.

## References

* K. A. Ribet, *Abelian varieties over `ℚ` and modular forms*, Algebra and Topology 1992
  (Taejon), §2.
-/

open Module TauCeti AlgebraicGeometry AbelianVariety QuadraticAlgebra

namespace LeanBridge

variable {D : Type*} [Ring D] [Algebra ℚ D] {A : AbelianVariety ℚ} {n : ℕ}

/-- **A division algebra of dimension `2` over `ℚ` is a quadratic field**: it is isomorphic to
`ℚ(√d) = QuadraticAlgebra ℚ d 0` for a squarefree integer `d ≠ 1`. -/
lemma exists_squarefree_algEquiv_quadraticAlgebra (hD : ∀ x : D, x ≠ 0 → IsUnit x)
    (h2 : finrank ℚ D = 2) :
    ∃ d : ℤ, Squarefree d ∧ d ≠ 1 ∧ Nonempty (D ≃ₐ[ℚ] QuadraticAlgebra ℚ d 0) := by
  have : FiniteDimensional ℚ D := .of_finrank_pos (by omega)
  have : Nontrivial D := nontrivial_of_finrank_pos (R := ℚ) (by omega)
  have hs : ¬Function.Surjective (algebraMap ℚ D) := fun h ↦ by
    have h1 : finrank ℚ D = 1 :=
      Algebra.finrank_eq_one_iff_bijective_algebraMap.mpr ⟨(algebraMap ℚ D).injective, h⟩
    omega
  rcases not_forall.mp hs with ⟨x, hx⟩
  have hli : LinearIndependent ℚ ![1, x] := (LinearIndependent.pair_iff' one_ne_zero).mpr fun q hq ↦
    hx ⟨q, (Algebra.algebraMap_eq_smul_one q).trans hq⟩
  let b : Basis (Fin 2) ℚ D := basisOfLinearIndependentOfCardEqFinrank hli (by simp [h2])
  have hx2 : ∃ p q : ℚ, x * x = p • 1 + q • x :=
    ⟨b.repr (x * x) 0, b.repr (x * x) 1, by simpa [b] using (b.sum_repr (x * x)).symm⟩
  rcases hx2 with ⟨p, q, hx2⟩
  let g : QuadraticAlgebra ℚ p q →ₐ[ℚ] D := lift ⟨x, hx2⟩
  have hinj : Function.Injective g := (lift_injective_iff hx2).mpr hli
  let e : QuadraticAlgebra ℚ p q ≃ₐ[ℚ] D := .ofBijective g ⟨hinj,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := g.toLinearMap)
      ((finrank_eq_two p q).trans h2.symm)).mp hinj⟩
  have hfield : IsField (QuadraticAlgebra ℚ p q) := ⟨⟨0, 1, zero_ne_one⟩, mul_comm, fun {z} hz ↦ by
    simpa using ((hD (e z) (by simpa using hz)).map e.symm).exists_right_inv⟩
  have hsq : ¬IsSquare (discr p q) := isField_iff_not_isSquare_discr.mp hfield
  rcases Rat.exists_squarefree_algEquiv fun h ↦ hsq (h ▸ IsSquare.zero) with ⟨d, hd, ⟨f⟩⟩
  refine ⟨d, hd, fun h1 ↦ isField_iff_not_isSquare_discr.mp (f.symm.toMulEquiv.isField hfield)
    ⟨2, ?_⟩, ⟨e.symm.trans f⟩⟩
  norm_num [h1, discr_def]

/-- **The dimension of the endomorphism algebra divides the dimension** (Ribet; LMFDB
`g2c.end_alg`): if `End0 A` is a division algebra, its dimension over `ℚ` divides the dimension of
the abelian variety `A`. -/
lemma finrank_end0_dvd (hA : ∀ x : End0 A, x ≠ 0 → IsUnit x) (hn : A.dim = n) :
    finrank ℚ (End0 A) ∣ n := by
  rcases eq_or_ne n 0 with rfl | h0
  · exact dvd_zero _
  have : Nontrivial (End0 A) := nontrivial_end0 <| hn.trans_ne <| Nat.cast_ne_zero.mpr h0
  let _ : DivisionRing (End0 A) := .ofIsUnitOrEqZero fun x ↦ or_iff_not_imp_right.mpr (hA x)
  rw [← Nat.cast_injective ((finrank_tangentSpace_eq_dim A).trans hn)]
  exact (End.tangentSpaceAlgHom A).finrank_dvd_finrank

/-- **The endomorphism algebra is finite-dimensional** (Ribet): if `End0 A` is a division algebra
and `A` is nonzero, then `End0 A` has finite dimension over `ℚ`. -/
lemma finiteDimensional_end0 (hA : ∀ x : End0 A, x ≠ 0 → IsUnit x) (h0 : A.dim ≠ 0) :
    FiniteDimensional ℚ (End0 A) := by
  have h : (finrank ℚ A.TangentSpace : WithBot ℕ∞) = A.dim := finrank_tangentSpace_eq_dim A
  have hpos : 0 < finrank ℚ A.TangentSpace :=
    Nat.pos_of_ne_zero fun h' ↦ h0 <| by rw [← h, h', Nat.cast_zero]
  exact .of_finrank_pos <| Nat.pos_of_dvd_of_pos (finrank_end0_dvd hA h.symm) hpos

/-- **The endomorphism algebra of an abelian variety of dimension one over `ℚ` is `ℚ`**, once it is
a division algebra, as it always is (`LeanBridge.isUnit_of_ne_zero_of_dim_eq_one`). -/
lemma nonempty_end0_algEquiv_rat (hA : ∀ x : End0 A, x ≠ 0 → IsUnit x) (h1 : A.dim = 1) :
    Nonempty (End0 A ≃ₐ[ℚ] ℚ) :=
  ⟨(AlgEquiv.ofBijective (Algebra.ofId ℚ (End0 A)) <|
    (Algebra.finrank_eq_one_iff_bijective_algebraMap (E := End0 A)).mp <| Nat.dvd_one.mp <|
      finrank_end0_dvd hA <| h1.trans Nat.cast_one.symm).symm⟩

/-- **The endomorphism algebra of a power of an abelian variety of dimension one over `ℚ` is a
matrix algebra over `ℚ`**, once `End0 A` is a division algebra, as it always is
(`LeanBridge.isUnit_of_ne_zero_of_dim_eq_one`). For the square of an elliptic curve over `ℚ` this is
the last case `M₂(ℚ)` of LMFDB `g2c.end_alg`
(`LeanBridge.nonempty_end0_pi_toAbelianVariety_algEquiv_matrix`). -/
lemma nonempty_end0_pi_algEquiv_matrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hA : ∀ x : End0 A, x ≠ 0 → IsUnit x) (h1 : A.dim = 1) :
    Nonempty (End0 (∏ᶜ fun _ : ι ↦ A) ≃ₐ[ℚ] Matrix ι ι ℚ) :=
  (nonempty_end0_algEquiv_rat hA h1).map fun e ↦ (end0PiAlgEquivMatrix A ι).trans
    (e.mapMatrix (α := End0 A))

/-- **The endomorphism algebra of an abelian surface over `ℚ` that is a division algebra** (LMFDB
`g2c.end_alg`, the first three cases) is `ℚ`, a real quadratic field `ℚ(√d)` with `d > 1`, or an
imaginary quadratic field `ℚ(√d)` with `d < 0`, for a squarefree integer `d`. -/
lemma end0_trichotomy (hA : ∀ x : End0 A, x ≠ 0 → IsUnit x) (h2 : A.dim = 2) :
    Nonempty (End0 A ≃ₐ[ℚ] ℚ) ∨
      (∃ d : ℤ, 1 < d ∧ Squarefree d ∧ Nonempty (End0 A ≃ₐ[ℚ] QuadraticAlgebra ℚ d 0)) ∨
      ∃ d : ℤ, d < 0 ∧ Squarefree d ∧ Nonempty (End0 A ≃ₐ[ℚ] QuadraticAlgebra ℚ d 0) := by
  rcases (Nat.dvd_prime Nat.prime_two).mp (finrank_end0_dvd hA h2) with h | h
  · exact .inl ⟨(AlgEquiv.ofBijective (Algebra.ofId ℚ (End0 A))
      ((Algebra.finrank_eq_one_iff_bijective_algebraMap (E := End0 A)).mp h)).symm⟩
  have hq : ∃ d : ℤ, Squarefree d ∧ d ≠ 1 ∧ Nonempty (End0 A ≃ₐ[ℚ] QuadraticAlgebra ℚ d 0) :=
    exists_squarefree_algEquiv_quadraticAlgebra (D := End0 A) hA h
  rcases hq with ⟨d, hd, hd1, he⟩
  rcases hd1.lt_or_gt with hd' | hd'
  · exact .inr <| .inr ⟨d, (Int.le_of_lt_add_one hd').lt_of_ne hd.ne_zero, hd, he⟩
  · exact .inr <| .inl ⟨d, hd', hd, he⟩

end LeanBridge
