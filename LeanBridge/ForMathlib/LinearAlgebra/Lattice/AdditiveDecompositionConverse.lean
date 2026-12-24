import LeanBridge.ForMathlib.LinearAlgebra.Lattice.AdditiveDecomposition
import LeanBridge.ForMathlib.LinearAlgebra.Lattice.RootLatticeDynkin
import TauCeti.LinearAlgebra.IntegralLattice.RankOne.Basic

/-!
# The converse for additively indecomposable lattices

An additively indecomposable lattice (LMFDB `lattice.additively_indecomposable`) is orthogonally
indecomposable (`TauCeti.IntegralLattice.IsAdditivelyIndecomposable.isOrthogonallyIndecomposable`).
The converse fails in general, but holds for unimodular lattices.

The root lattice `A₂` (`TauCeti.IntegralLattice.typeARootLattice 2`), positive definite of
determinant `3`, is indecomposable, as its Dynkin diagram is connected
(`TauCeti.DynkinType.isOrthogonallyIndecomposable_rootLattice`). But its Gram matrix `(2,-1;-1,2)`
in the basis of simple roots is the sum of the Gram matrices `(1,-1;-1,1)` and `(1,0;0,1)` of two
nonzero positive semidefinite integral forms.

Let `L` be a unimodular positive definite lattice with form `B`, and `B = B₁ + B₂` with `B₁` and
`B₂` symmetric, integral and positive semidefinite. By unimodularity `B₁ x y = B (f x) y` for an
endomorphism `f` of `L`, which is self-adjoint with `0 ≤ B (f x) x ≤ B x x`. Over `ℝ` its
eigenvalues could lie anywhere in `[0, 1]`, but as `f` is integral it is idempotent, by an argument
without eigenvalues: `h = f - f²` is self-adjoint with `16 * B (h x) (h x) ≤ B x x`, and a
self-adjoint endomorphism of a positive definite integral lattice that shortens every nonzero vector
is zero, since for a shortest `x` with `h x ≠ 0` the shorter vector `h x` would have `h (h x) ≠ 0`.
So `L = f(L) ⊕ ker f` is an orthogonal decomposition, and if `L` is indecomposable then `f = 0` or
`f = 1`, that is `B₁ = 0` or `B₂ = 0`.

In particular the unimodular lattices `ℤ` (`TauCeti.IntegralLattice.rankOne 1`, indecomposable as
every lattice of rank one) and `E₈` (`TauCeti.IntegralLattice.typeE₈RootLattice`, indecomposable as
its Dynkin diagram is connected) are additively indecomposable. The lattices `E₆` and `E₇`, which
are not unimodular, are additively indecomposable by
`LeanBridge.ForMathlib.LinearAlgebra.Lattice.AdditiveDecompositionDual`. By the theorem of Mordell
and Ko, proved in `LeanBridge.ForMathlib.LinearAlgebra.Lattice.AdditiveDecompositionClassification`,
these four are the only additively indecomposable lattices of rank at most `8`.

## Main results

* `LinearMap.BilinForm.eq_zero_of_isSelfAdjoint_of_lt`: a self-adjoint endomorphism of a positive
  definite `ℤ`-valued form that shortens every nonzero vector is zero.
* `LinearMap.BilinForm.isIdempotentElem_of_isSelfAdjoint_of_nonneg_of_le`: a self-adjoint
  endomorphism `f` of a positive definite `ℤ`-valued form with `0 ≤ f ≤ 1` is idempotent.
* `TauCeti.IntegralLattice.IsOrthogonallyIndecomposable.isAdditivelyIndecomposable_of_isUnimodular`
  (LMFDB `lattice.additively_indecomposable`): every positive definite unimodular indecomposable
  lattice is additively indecomposable.
* `TauCeti.IntegralLattice.IsUnimodular.isAdditivelyIndecomposable_iff` (LMFDB
  `lattice.additively_indecomposable`): a positive definite unimodular lattice is additively
  indecomposable exactly when it is indecomposable.
* `LeanBridge.IntegralLattice.isOrthogonallyIndecomposable_typeARootLattice_two` and
  `LeanBridge.IntegralLattice.not_isAdditivelyIndecomposable_typeARootLattice_two` (LMFDB
  `lattice.additively_indecomposable`): the root lattice `A₂` is indecomposable, but not additively
  indecomposable.
* `LeanBridge.IntegralLattice.isOrthogonallyIndecomposable_of_finrank_eq_one`: a lattice of rank one
  is indecomposable.
* `LeanBridge.IntegralLattice.isOrthogonallyIndecomposable_typeE₈RootLattice`: the lattice `E₈` is
  indecomposable.
* `LeanBridge.IntegralLattice.isAdditivelyIndecomposable_rankOne_one` and
  `LeanBridge.IntegralLattice.isAdditivelyIndecomposable_typeE₈RootLattice` (LMFDB
  `lattice.additively_indecomposable`): the lattices `ℤ` and `E₈` are additively indecomposable.
-/

open LinearMap Module TauCeti DynkinType IntegralLattice

open LinearMap (BilinForm)

variable {M V : Type*} [AddCommGroup M] [AddCommGroup V] [Module ℚ V] {B : BilinForm ℤ M}
  {f : End ℤ M} {L : IntegralLattice V}

namespace LinearMap.BilinForm

/-- **A self-adjoint endomorphism of a positive definite `ℤ`-valued form that shortens every nonzero
vector is zero**: for a shortest `x` with `f x ≠ 0`, the shorter vector `f x` has `f (f x) ≠ 0`,
since `B (f (f x)) x = B (f x) (f x) > 0`. -/
lemma eq_zero_of_isSelfAdjoint_of_lt (hB : B.toQuadraticMap.PosDef) (hf : B.IsSelfAdjoint f)
    (hlt : ∀ x, x ≠ 0 → B (f x) (f x) < B x x) : f = 0 := by
  have key (n : ℕ) : ∀ x, B x x < n → f x = 0 := by
    induction n with
    | zero => exact fun x hx ↦ absurd hx (hB.nonneg x).not_gt
    | succ n ih =>
      intro x hx
      by_contra hne
      have hx0 : x ≠ 0 := by
        rintro rfl
        exact hne (map_zero f)
      have h : B (f (f x)) x = B (f x) (f x) := hf (f x) x
      rw [ih (f x) ((hlt x hx0).trans_le (by omega)), map_zero, LinearMap.zero_apply] at h
      exact (hB (f x) hne).ne h
  ext x
  exact key ((B x x).toNat + 1) x (by omega)

/-- **A self-adjoint endomorphism `f` of a positive definite `ℤ`-valued form with `0 ≤ f ≤ 1` is
idempotent**, that is, an orthogonal projection. With `h = f - f²` and `g = 1 - 2f`,
`B x x = 16 * B (h x) (h x) + B (g x) (g x) + 4 * B (h (g x)) (g x)`, and `B (h y) y ≥ 0` as
`h = (1 - f) f (1 - f) + f (1 - f) f`, so `h` shortens every nonzero vector, and is zero. -/
lemma isIdempotentElem_of_isSelfAdjoint_of_nonneg_of_le (hB : B.toQuadraticMap.PosDef)
    (hf : B.IsSelfAdjoint f) (h₀ : ∀ x, 0 ≤ B (f x) x) (h₁ : ∀ x, B (f x) x ≤ B x x) :
    IsIdempotentElem f := by
  have hf' (x y : M) : B x (f y) = B (f x) y := (hf x y).symm
  have hg : B.IsSelfAdjoint ⇑(f - f * f) := hf.sub (hf.mul hf)
  have hlt (x : M) (hx : x ≠ 0) : B ((f - f * f) x) ((f - f * f) x) < B x x := by
    let y : M := x - f x - f x
    have e₀ : 0 < B x x := hB x hx
    have e₁ : 0 ≤ B y y := hB.nonneg y
    have e₂ : 0 ≤ B (f (y - f y)) (y - f y) := h₀ (y - f y)
    have e₃ : B (f (f y)) (f y) ≤ B (f y) (f y) := h₁ (f y)
    simp [y, hf'] at e₁ e₂ e₃ ⊢
    linarith
  exact (sub_eq_zero.mp (eq_zero_of_isSelfAdjoint_of_lt hB hg hlt)).symm

end LinearMap.BilinForm

namespace TauCeti.IntegralLattice

/-- **Every positive definite unimodular indecomposable lattice is additively indecomposable**
(LMFDB `lattice.additively_indecomposable`). If `B = B₁ + B₂` on a unimodular positive definite
lattice `L`, with `B₁` and `B₂` symmetric, integral and positive semidefinite, then
`B₁ x y = B (f x) y` for an endomorphism `f` of `L`, which is self-adjoint with `0 ≤ f ≤ 1`, hence
idempotent; so `L = f(L) ⊕ ker f` is an orthogonal decomposition, and `B₁ = 0` if `f(L) = 0`,
`B₂ = 0` if `ker f = 0`. -/
lemma IsOrthogonallyIndecomposable.isAdditivelyIndecomposable_of_isUnimodular
    (h : L.IsOrthogonallyIndecomposable) (hL : L.IsPosDef) (hU : L.IsUnimodular) :
    L.IsAdditivelyIndecomposable := by
  refine ⟨hL, h.1, fun B₁ B₂ h₁ _ hB₁ hB₂ hsum ↦ ?_⟩
  have hU' : L.integralForm.IsPerfPair := hU.isPerfPair_integralForm
  let f : End ℤ L := L.integralForm.toPerfPair.symm.toLinearMap ∘ₗ B₁
  have hf (x y : L) : L.integralForm (f x) y = B₁ x y :=
    congrArg (· y) (L.integralForm.apply_symm_toPerfPair_self (B₁ x))
  have hsa : L.integralForm.IsSelfAdjoint f := fun x y ↦ by
    rw [hf, L.isSymm_integralForm.eq x, hf, h₁.eq]
  have hB (x : L) : L.integralForm x x = B₁ x x + B₂ x x := (congrArg (· x x) hsum).symm
  have hidem : IsIdempotentElem f :=
    BilinForm.isIdempotentElem_of_isSelfAdjoint_of_nonneg_of_le
      hL.posDef_toQuadraticMap_integralForm hsa (fun x ↦ (hf x x).symm ▸ hB₁ x)
      fun x ↦ by linarith [hf x x, hB x, hB₂ x]
  refine (L.isOrthogonallyIndecomposable_iff.mp h).2 _ _ (IsIdempotentElem.isCompl hidem) ?_
    |>.imp (fun h0 ↦ ?_) fun h0 ↦ ?_
  · rintro _ ⟨x, rfl⟩ y hy
    rw [hsa, mem_ker.mp hy, map_zero]
  · ext x y
    simp [← hf, range_eq_bot.mp h0]
  · ext x y
    simp [eq_sub_of_add_eq' hsum, ← hf, ker_eq_bot.mp h0 (congrArg (· x) hidem)]

/-- **A positive definite unimodular lattice is additively indecomposable exactly when it is
indecomposable** (LMFDB `lattice.additively_indecomposable`). -/
lemma IsUnimodular.isAdditivelyIndecomposable_iff (hU : L.IsUnimodular) (hL : L.IsPosDef) :
    L.IsAdditivelyIndecomposable ↔ L.IsOrthogonallyIndecomposable :=
  ⟨(·.isOrthogonallyIndecomposable), (·.isAdditivelyIndecomposable_of_isUnimodular hL hU)⟩

end TauCeti.IntegralLattice

namespace LeanBridge.IntegralLattice

private lemma integralForm_typeASimpleRootBasis (n : ℕ) (i j : Fin n) :
    (typeARootLattice n).integralForm (typeASimpleRootBasis n i) (typeASimpleRootBasis n j) =
      CartanMatrix.A n i j := by
  rw [← gramMatrix_apply, gramMatrix_typeASimpleRootBasis]

/-- **The root lattice `A₂` is (orthogonally) indecomposable** (LMFDB
`lattice.additively_indecomposable`), as its Dynkin diagram is connected. -/
lemma isOrthogonallyIndecomposable_typeARootLattice_two :
    (typeARootLattice 2).IsOrthogonallyIndecomposable :=
  rootLattice_A 2 (isSimplyLaced_A 2) ▸ (A 2).isOrthogonallyIndecomposable_rootLattice _ (by simp)

/-- **The root lattice `A₂` is not additively indecomposable** (LMFDB
`lattice.additively_indecomposable`), so the converse of
`TauCeti.IntegralLattice.IsAdditivelyIndecomposable.isOrthogonallyIndecomposable` fails: in the
basis of simple roots its Gram matrix `(2,-1;-1,2)` is the sum of the Gram matrices `(1,-1;-1,1)`
and `(1,0;0,1)` of the nonzero positive semidefinite forms `(x₀ - x₁) (y₀ - y₁)` and
`x₀ y₀ + x₁ y₁`. -/
lemma not_isAdditivelyIndecomposable_typeARootLattice_two :
    ¬(typeARootLattice 2).IsAdditivelyIndecomposable := by
  let b : Basis (Fin 2) ℤ (typeARootLattice 2) := typeASimpleRootBasis 2
  let c : Dual ℤ (typeARootLattice 2) := b.coord 0 - b.coord 1
  let B₁ : BilinForm ℤ (typeARootLattice 2) := c.smulRight c
  let B₂ : BilinForm ℤ (typeARootLattice 2) :=
    (b.coord 0).smulRight (b.coord 0) + (b.coord 1).smulRight (b.coord 1)
  have hB₁ (x : typeARootLattice 2) : 0 ≤ B₁ x x := by
    simpa [B₁] using mul_self_nonneg (c x)
  have hB₂ (x : typeARootLattice 2) : 0 ≤ B₂ x x := by
    simpa [B₂] using add_nonneg (mul_self_nonneg (b.coord 0 x)) (mul_self_nonneg (b.coord 1 x))
  have hB : B₁ + B₂ = (typeARootLattice 2).integralForm := BilinForm.ext_basis b fun i j ↦ by
    fin_cases i <;> fin_cases j <;>
      simp [B₁, B₂, c, b, integralForm_typeASimpleRootBasis, CartanMatrix.A]
  intro h
  rcases h.2.2 B₁ B₂ ⟨fun x y ↦ by simp [B₁, mul_comm]⟩ ⟨fun x y ↦ by simp [B₂, mul_comm]⟩ hB₁ hB₂
    hB with h0 | h0
  · simpa [B₁, c] using congrArg (· (b 0) (b 0)) h0
  · simpa [B₂] using congrArg (· (b 0) (b 0)) h0

/-- **A lattice of rank one is (orthogonally) indecomposable**: of two complementary submodules of
`L`, whose ranks add up to one, one has rank zero, so it is zero. -/
lemma isOrthogonallyIndecomposable_of_finrank_eq_one (h : finrank ℤ L = 1) :
    L.IsOrthogonallyIndecomposable := by
  refine L.isOrthogonallyIndecomposable_iff.mpr
    ⟨nontrivial_of_finrank_eq_succ h, fun S T hST _ ↦ ?_⟩
  have hrank : finrank ℤ S + finrank ℤ T = 1 := by
    rw [← h, ← finrank_prod, (Submodule.prodEquivOfIsCompl S T hST).finrank_eq]
  rcases Nat.add_eq_one_iff.mp hrank with ⟨h0, -⟩ | ⟨-, h0⟩
  · exact Or.inl (Submodule.finrank_eq_zero.mp h0)
  · exact Or.inr (Submodule.finrank_eq_zero.mp h0)

/-- **The lattice `E₈` is (orthogonally) indecomposable**, as its Dynkin diagram is connected. -/
lemma isOrthogonallyIndecomposable_typeE₈RootLattice :
    typeE₈RootLattice.IsOrthogonallyIndecomposable :=
  rootLattice_E8 isSimplyLaced_E8 ▸ E8.isOrthogonallyIndecomposable_rootLattice _ valid_E8

/-- **The lattice `ℤ` is additively indecomposable** (LMFDB `lattice.additively_indecomposable`):
`TauCeti.IntegralLattice.rankOne 1` is positive definite, unimodular and, of rank one,
indecomposable. -/
lemma isAdditivelyIndecomposable_rankOne_one : (rankOne 1).IsAdditivelyIndecomposable :=
  isOrthogonallyIndecomposable_of_finrank_eq_one (finrank_rankOne 1)
    |>.isAdditivelyIndecomposable_of_isUnimodular (isPosDef_rankOne one_pos)
      ((isUnimodular_rankOne_iff 1).mpr isUnit_one)

/-- **The lattice `E₈` is additively indecomposable** (LMFDB `lattice.additively_indecomposable`):
it is positive definite, unimodular and indecomposable. -/
lemma isAdditivelyIndecomposable_typeE₈RootLattice : typeE₈RootLattice.IsAdditivelyIndecomposable :=
  isOrthogonallyIndecomposable_typeE₈RootLattice.isAdditivelyIndecomposable_of_isUnimodular
    isPosDef_typeE₈RootLattice isUnimodular_typeE₈RootLattice

end LeanBridge.IntegralLattice
