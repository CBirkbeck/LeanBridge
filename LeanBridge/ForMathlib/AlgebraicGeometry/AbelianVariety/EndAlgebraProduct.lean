import LeanBridge.ForMathlib.AlgebraicGeometry.AbelianVariety.EndAlgebraDimensionOne
import LeanBridge.ForMathlib.AlgebraicGeometry.AbelianVariety.IsogenyDecompositionExistence
import LeanBridge.ForMathlib.AlgebraicGeometry.AbelianVariety.SimpleProd
import TauCeti.CategoryTheory.Linear.Conj

/-!
# The endomorphism algebra of a product of two abelian varieties

An isogeny `A ⟶ B` of abelian varieties becomes an isomorphism with rational coefficients
(`TauCeti.AlgebraicGeometry.AbelianVariety.IsIsogeny.isIso_coefficientFunctor_map`), so conjugation
by it (`CategoryTheory.Iso.conjAlgEquiv`) identifies the rational endomorphism algebras
`End0 A = ℚ ⊗ End(A)` and `End0 B`: isogenous abelian varieties have isomorphic endomorphism
algebras, over every field.

For abelian varieties `B` and `C`, an endomorphism of `B × C` is a matrix of four homomorphisms
`B ⟶ B`, `C ⟶ B`, `B ⟶ C` and `C ⟶ C`, through the inclusions `x ↦ (x, 0)` and `y ↦ (0, y)` and the
projections. If every homomorphism `B ⟶ C` and `C ⟶ B` is zero, only the diagonal remains, and
`End0 (B × C) ≅ End0 B × End0 C`. For `C = B` the matrix has its entries in `End B`, and
`End0 (B × B) ≅ M₂(End0 B)`, through Tau Ceti's description of the endomorphisms of a power
(`TauCeti.AlgebraicGeometry.AbelianVariety.end0PiAlgEquivMatrix`).

For abelian varieties `E₁` and `E₂` of dimension one, such as elliptic curves, a nonzero
homomorphism between them is an isogeny (`LeanBridge.isIsogeny_of_ne_one_of_dim_eq_one`). So if an
abelian variety `A` is isogenous to `E₁ × E₂`, then `End0 A ≅ End0 E₁ × End0 E₂` when `E₁` and `E₂`
are not isogenous in either direction, and `End0 A ≅ M₂(End0 E₁)` when `E₂` is isogenous to `E₁`.
Over `ℚ`, where `End0 Eᵢ = ℚ`, these are the last two cases `ℚ × ℚ` and `M₂(ℚ)` of LMFDB
`g2c.end_alg`, and which of them occurs depends exactly on whether `E₁` and `E₂` are isogenous,
since `ℚ × ℚ` is commutative and `M₂(ℚ)` is not. An abelian surface over `ℚ` that is not simple is
isogenous to such a product (`LeanBridge.AbelianVariety.isSimple_iff_forall_not_isIsogenous_prod`),
so it is in one of these two cases. Over an algebraic closure they give the shape of the last five
cases of LMFDB `g2c.geom_end_alg`.

Tau Ceti writes the group of homomorphisms `A ⟶ B` multiplicatively: `1` is the zero homomorphism
and `f * g` the sum.

## Main definitions

* `LeanBridge.AbelianVariety.end0AlgEquivOfIsIsogeny` and
  `LeanBridge.AbelianVariety.end0AlgEquivOfIsIsogenous` (LMFDB `g2c.end_alg`, `g2c.geom_end_alg`):
  isogenous abelian varieties have isomorphic endomorphism algebras.
* `LeanBridge.AbelianVariety.prodInl` and `LeanBridge.AbelianVariety.prodInr`: the inclusions
  `B ⟶ B × C` and `C ⟶ B × C`.
* `LeanBridge.AbelianVariety.endProdRingEquiv` and `LeanBridge.AbelianVariety.end0ProdAlgEquiv` (the
  latter for LMFDB `g2c.end_alg`, `g2c.geom_end_alg`): the endomorphism ring and algebra of `B × C`
  are the products of those of `B` and `C` without nonzero homomorphisms between them.
* `LeanBridge.AbelianVariety.prodIsoPiFinTwo`: the isomorphism `B × B ≅ ∏ᶜ fun _ : Fin 2 ↦ B`.
* `LeanBridge.AbelianVariety.end0ProdSelfAlgEquivMatrix` (LMFDB `g2c.end_alg`, `g2c.geom_end_alg`):
  `End0 (B × B) ≅ M₂(End0 B)`.
* `LeanBridge.AbelianVariety.end0AlgEquivProdOfIsIsogenous` (LMFDB `g2c.end_alg`,
  `g2c.geom_end_alg`): `End0 A ≅ End0 B × End0 C` if `A` is isogenous to `B × C` for `B` and `C` of
  dimension one that are not isogenous in either direction.
* `LeanBridge.AbelianVariety.end0AlgEquivMatrixOfIsIsogenous` (LMFDB `g2c.end_alg`,
  `g2c.geom_end_alg`): `End0 A ≅ M₂(End0 B)` if `A` is isogenous to `B × C` and `C` to `B`.

## Main results

* `LeanBridge.AbelianVariety.fst_comp_prodInl_mul_snd_comp_prodInr`: the identity of `B × C` is
  `(x, y) ↦ (x, 0) + (0, y)`.
* `LeanBridge.AbelianVariety.eq_one_of_not_isIsogenous`: every homomorphism `B ⟶ C` of abelian
  varieties of dimension one is zero if `B` is not isogenous to `C`.
* `LeanBridge.AbelianVariety.nonempty_algEquiv_matrix_iff_isIsogenous` (LMFDB `g2c.end_alg`): over
  `ℚ`, if `S` is isogenous to `E₁ × E₂` for `E₁` and `E₂` of dimension one, then `End0 S ≅ M₂(ℚ)`
  exactly when `E₁` and `E₂` are isogenous.
* `LeanBridge.AbelianVariety.nonempty_algEquiv_prod_iff_not_isIsogenous` (LMFDB `g2c.end_alg`): and
  `End0 S ≅ ℚ × ℚ` exactly when they are not.
* `LeanBridge.AbelianVariety.nonempty_algEquiv_prod_or_matrix` (LMFDB `g2c.end_alg`): so `End0 S` is
  `ℚ × ℚ` or `M₂(ℚ)`.
* `LeanBridge.AbelianVariety.nonempty_algEquiv_prod_or_matrix_of_not_isSimple` (LMFDB
  `g2c.end_alg`): the endomorphism algebra of an abelian surface over `ℚ` that is not simple is
  `ℚ × ℚ` or `M₂(ℚ)`.

## References

* J. S. Milne, *Abelian Varieties*, Chapter I, §10.
-/

open CategoryTheory Limits TauCeti AlgebraicGeometry AbelianVariety

open scoped Hom

namespace LeanBridge.AbelianVariety

variable {K : Type*} [Field K] {A B C : AbelianVariety K} {S E₁ E₂ : AbelianVariety ℚ}

/-- **An isogeny identifies the endomorphism algebras** (LMFDB `g2c.end_alg`, `g2c.geom_end_alg`),
over every field: an isogeny `f : A ⟶ B` becomes an isomorphism with rational coefficients, and
conjugation by it is an isomorphism of `ℚ`-algebras `End0 A ≃ₐ[ℚ] End0 B`. -/
noncomputable def end0AlgEquivOfIsIsogeny {f : A ⟶ B} (hf : IsIsogeny f) : End0 A ≃ₐ[ℚ] End0 B :=
  haveI : IsIso ((coefficientFunctor ℚ).map f) := hf.isIso_coefficientFunctor_map ℚ
  (WithCoefficients.endAlgEquiv _).symm.trans <|
    ((asIso ((coefficientFunctor ℚ).map f)).conjAlgEquiv ℚ).trans (WithCoefficients.endAlgEquiv _)

/-- **Isogenous abelian varieties have isomorphic endomorphism algebras** (LMFDB `g2c.end_alg`,
`g2c.geom_end_alg`), over every field. -/
noncomputable def end0AlgEquivOfIsIsogenous (h : IsIsogenous A B) : End0 A ≃ₐ[ℚ] End0 B :=
  end0AlgEquivOfIsIsogeny h.choose_spec

variable (B C) in
/-- The inclusion `B ⟶ B × C`, `x ↦ (x, 0)`. -/
noncomputable def prodInl : B ⟶ B.prod C :=
  prod.lift (𝟙 B) 1

variable (B C) in
/-- The inclusion `C ⟶ B × C`, `y ↦ (0, y)`. -/
noncomputable def prodInr : C ⟶ B.prod C :=
  prod.lift 1 (𝟙 C)

@[reassoc (attr := simp)]
lemma prodInl_fst : prodInl B C ≫ prod.fst B C = 𝟙 B :=
  prod.lift_fst _ _

@[reassoc (attr := simp)]
lemma prodInl_snd : prodInl B C ≫ prod.snd B C = 1 :=
  prod.lift_snd _ _

@[reassoc (attr := simp)]
lemma prodInr_fst : prodInr B C ≫ prod.fst B C = 1 :=
  prod.lift_fst _ _

@[reassoc (attr := simp)]
lemma prodInr_snd : prodInr B C ≫ prod.snd B C = 𝟙 C :=
  prod.lift_snd _ _

/-- The identity of `B × C` is `(x, y) ↦ (x, 0) + (0, y)`, written multiplicatively. -/
lemma fst_comp_prodInl_mul_snd_comp_prodInr :
    prod.fst B C ≫ prodInl B C * prod.snd B C ≫ prodInr B C = 𝟙 _ :=
  prod.hom_ext (by simp) (by simp)

private lemma fst_comp_prodInl_comp_mul {D : AbelianVariety K} (g : B.prod C ⟶ D) :
    prod.fst B C ≫ prodInl B C ≫ g * prod.snd B C ≫ prodInr B C ≫ g = g := by
  rw [← Category.assoc, ← Category.assoc, ← Hom.mul_comp, fst_comp_prodInl_mul_snd_comp_prodInr,
    Category.id_comp]

private lemma fst_comp_prodInl_comp (hCB : ∀ f : C ⟶ B, f = 1) (g : B.prod C ⟶ B) :
    prod.fst B C ≫ prodInl B C ≫ g = g := by
  simpa [hCB (prodInr B C ≫ g)] using fst_comp_prodInl_comp_mul g

private lemma snd_comp_prodInr_comp (hBC : ∀ f : B ⟶ C, f = 1) (g : B.prod C ⟶ C) :
    prod.snd B C ≫ prodInr B C ≫ g = g := by
  simpa [hBC (prodInl B C ≫ g)] using fst_comp_prodInl_comp_mul g

/-- **The endomorphism ring of `B × C` is the product of those of `B` and `C`** when every
homomorphism `B ⟶ C` and `C ⟶ B` is zero: an endomorphism of `B × C` is then the product of its two
diagonal components. -/
noncomputable def endProdRingEquiv (hBC : ∀ f : B ⟶ C, f = 1) (hCB : ∀ f : C ⟶ B, f = 1) :
    (B.prod C).End ≃+* B.End × C.End where
  toFun α := (End.ofHom (prodInl B C ≫ α.toHom ≫ prod.fst B C),
    End.ofHom (prodInr B C ≫ α.toHom ≫ prod.snd B C))
  invFun x := End.ofHom (prod.lift (prod.fst B C ≫ x.1.toHom) (prod.snd B C ≫ x.2.toHom))
  left_inv α := End.toHom_injective <| prod.hom_ext
    (by simpa using fst_comp_prodInl_comp hCB (α.toHom ≫ prod.fst B C))
    (by simpa using snd_comp_prodInr_comp hBC (α.toHom ≫ prod.snd B C))
  right_inv _ := by
    ext <;> simp
  map_mul' α β := by
    ext : 1
    · refine End.toHom_injective ?_
      simpa using congrArg (fun g ↦ prodInl B C ≫ β.toHom ≫ g)
        (fst_comp_prodInl_comp hCB (α.toHom ≫ prod.fst B C)).symm
    · refine End.toHom_injective ?_
      simpa using congrArg (fun g ↦ prodInr B C ≫ β.toHom ≫ g)
        (snd_comp_prodInr_comp hBC (α.toHom ≫ prod.snd B C)).symm
  map_add' _ _ := by
    ext : 1 <;> refine End.toHom_injective ?_ <;> simp

/-- **The endomorphism algebra of `B × C` is the product of those of `B` and `C`** (LMFDB
`g2c.end_alg`, `g2c.geom_end_alg`) when every homomorphism `B ⟶ C` and `C ⟶ B` is zero, by
`endProdRingEquiv` tensored with `ℚ`. -/
noncomputable def end0ProdAlgEquiv (hBC : ∀ f : B ⟶ C, f = 1) (hCB : ∀ f : C ⟶ B, f = 1) :
    End0 (B.prod C) ≃ₐ[ℚ] End0 B × End0 C :=
  (Algebra.TensorProduct.congr .refl (endProdRingEquiv hBC hCB).toIntAlgEquiv).trans
    (Algebra.TensorProduct.prodRight ℤ ℚ ℚ _ _)

variable (B) in
/-- The isomorphism `B × B ≅ ∏ᶜ fun _ : Fin 2 ↦ B` between the product of `B` with itself and the
categorical power of `B` indexed by `Fin 2`. -/
noncomputable def prodIsoPiFinTwo : B.prod B ≅ ∏ᶜ fun _ : Fin 2 ↦ B where
  hom := Pi.lift ![prod.fst B B, prod.snd B B]
  inv := prod.lift (Pi.π _ 0) (Pi.π _ 1)
  hom_inv_id := prod.hom_ext (by simp) (by simp)
  inv_hom_id := Pi.hom_ext _ _ fun i ↦ by fin_cases i <;> simp

variable (B) in
/-- **The endomorphism algebra of `B × B` is the algebra of `2 × 2` matrices over that of `B`**
(LMFDB `g2c.end_alg`, `g2c.geom_end_alg`), over every field: `End0 (B × B) ≃ₐ[ℚ] M₂(End0 B)`,
through the categorical square of `B` and Tau Ceti's `end0PiAlgEquivMatrix`. -/
noncomputable def end0ProdSelfAlgEquivMatrix :
    End0 (B.prod B) ≃ₐ[ℚ] Matrix (Fin 2) (Fin 2) (End0 B) :=
  (end0AlgEquivOfIsIsogeny (isIsogeny_of_isIso (prodIsoPiFinTwo B).hom)).trans
    (end0PiAlgEquivMatrix B (Fin 2))

/-- Every homomorphism `B ⟶ C` of abelian varieties of dimension one is zero if `B` is not isogenous
to `C`, since a nonzero one is an isogeny. -/
lemma eq_one_of_not_isIsogenous (hB : B.dim = 1) (hC : C.dim = 1) (h : ¬IsIsogenous B C)
    (f : B ⟶ C) : f = 1 :=
  not_ne_iff.mp fun hf ↦ h (isIsogeny_of_ne_one_of_dim_eq_one hB hC hf).isIsogenous

/-- **The endomorphism algebra of an abelian variety isogenous to a product of two non-isogenous
abelian varieties of dimension one** (LMFDB `g2c.end_alg`, `g2c.geom_end_alg`), over every field: if
`A` is isogenous to `B × C` for abelian varieties `B` and `C` of dimension one, such as elliptic
curves, that are not isogenous in either direction, then `End0 A ≃ₐ[ℚ] End0 B × End0 C`. -/
noncomputable def end0AlgEquivProdOfIsIsogenous (hA : IsIsogenous A (B.prod C)) (hB : B.dim = 1)
    (hC : C.dim = 1) (hBC : ¬IsIsogenous B C) (hCB : ¬IsIsogenous C B) :
    End0 A ≃ₐ[ℚ] End0 B × End0 C :=
  (end0AlgEquivOfIsIsogenous hA).trans <|
    end0ProdAlgEquiv (eq_one_of_not_isIsogenous hB hC hBC) (eq_one_of_not_isIsogenous hC hB hCB)

/-- **The endomorphism algebra of an abelian variety isogenous to a product of two isogenous abelian
varieties** (LMFDB `g2c.end_alg`, `g2c.geom_end_alg`), over every field: if `A` is isogenous to
`B × C` and `C` to `B`, then `End0 A ≃ₐ[ℚ] M₂(End0 B)`. -/
noncomputable def end0AlgEquivMatrixOfIsIsogenous (hA : IsIsogenous A (B.prod C))
    (hCB : IsIsogenous C B) : End0 A ≃ₐ[ℚ] Matrix (Fin 2) (Fin 2) (End0 B) :=
  (end0AlgEquivOfIsIsogenous (isIsogenous_prod_self hA hCB)).trans (end0ProdSelfAlgEquivMatrix B)

private noncomputable def algEquivProdOfNotIsIsogenous (hS : IsIsogenous S (E₁.prod E₂))
    (h₁ : E₁.dim = 1) (h₂ : E₂.dim = 1) (h : ¬IsIsogenous E₁ E₂) : End0 S ≃ₐ[ℚ] ℚ × ℚ :=
  (end0AlgEquivProdOfIsIsogenous hS h₁ h₂ h (h ∘ .symm)).trans
    ((end0AlgEquivRatOfDimEqOne h₁).prodCongr (S := End0 E₁) (T := End0 E₂)
      (end0AlgEquivRatOfDimEqOne h₂))

private noncomputable def algEquivMatrixOfIsIsogenous (hS : IsIsogenous S (E₁.prod E₂))
    (h₁ : E₁.dim = 1) (h : IsIsogenous E₁ E₂) : End0 S ≃ₐ[ℚ] Matrix (Fin 2) (Fin 2) ℚ :=
  (end0AlgEquivMatrixOfIsIsogenous hS h.symm).trans
    ((end0AlgEquivRatOfDimEqOne h₁).mapMatrix (α := End0 E₁))

private lemma not_nonempty_algEquiv_prod_matrix :
    ¬Nonempty ((ℚ × ℚ) ≃ₐ[ℚ] Matrix (Fin 2) (Fin 2) ℚ) := by
  rintro ⟨φ⟩
  have h (x y : Matrix (Fin 2) (Fin 2) ℚ) : x * y = y * x :=
    φ.symm.injective <| by rw [map_mul, map_mul, mul_comm]
  simpa using congrFun (congrFun (h (Matrix.single 0 1 1) (Matrix.single 1 0 1)) 0) 0

/-- **Case 5 of LMFDB `g2c.end_alg` occurs exactly when the two factors are isogenous**: over `ℚ`,
if `S` is isogenous to `E₁ × E₂` for abelian varieties `E₁` and `E₂` of dimension one, such as
elliptic curves, then `End0 S ≃ₐ[ℚ] M₂(ℚ)` if and only if `E₁` and `E₂` are isogenous. -/
lemma nonempty_algEquiv_matrix_iff_isIsogenous (hS : IsIsogenous S (E₁.prod E₂)) (h₁ : E₁.dim = 1)
    (h₂ : E₂.dim = 1) : Nonempty (End0 S ≃ₐ[ℚ] Matrix (Fin 2) (Fin 2) ℚ) ↔ IsIsogenous E₁ E₂ :=
  ⟨fun ⟨φ⟩ ↦ not_not.mp fun h ↦ not_nonempty_algEquiv_prod_matrix
    ⟨(algEquivProdOfNotIsIsogenous hS h₁ h₂ h).symm.trans φ⟩, fun h ↦
    ⟨algEquivMatrixOfIsIsogenous hS h₁ h⟩⟩

/-- **Case 4 of LMFDB `g2c.end_alg` occurs exactly when the two factors are not isogenous**: over
`ℚ`, if `S` is isogenous to `E₁ × E₂` for abelian varieties `E₁` and `E₂` of dimension one, such as
elliptic curves, then `End0 S ≃ₐ[ℚ] ℚ × ℚ` if and only if `E₁` and `E₂` are not isogenous. -/
lemma nonempty_algEquiv_prod_iff_not_isIsogenous (hS : IsIsogenous S (E₁.prod E₂)) (h₁ : E₁.dim = 1)
    (h₂ : E₂.dim = 1) : Nonempty (End0 S ≃ₐ[ℚ] ℚ × ℚ) ↔ ¬IsIsogenous E₁ E₂ :=
  ⟨fun ⟨φ⟩ h ↦ not_nonempty_algEquiv_prod_matrix
    ⟨φ.symm.trans (algEquivMatrixOfIsIsogenous hS h₁ h)⟩, fun h ↦
    ⟨algEquivProdOfNotIsIsogenous hS h₁ h₂ h⟩⟩

/-- **An abelian surface over `ℚ` isogenous to a product of two abelian varieties of dimension one
is in case 4 or 5 of LMFDB `g2c.end_alg`**: if `S` is isogenous to `E₁ × E₂` for abelian varieties
`E₁` and `E₂` of dimension one, such as elliptic curves, then `End0 S` is `ℚ × ℚ` or `M₂(ℚ)`. -/
lemma nonempty_algEquiv_prod_or_matrix (hS : IsIsogenous S (E₁.prod E₂)) (h₁ : E₁.dim = 1)
    (h₂ : E₂.dim = 1) :
    Nonempty (End0 S ≃ₐ[ℚ] ℚ × ℚ) ∨ Nonempty (End0 S ≃ₐ[ℚ] Matrix (Fin 2) (Fin 2) ℚ) :=
  (em (IsIsogenous E₁ E₂)).symm.imp (nonempty_algEquiv_prod_iff_not_isIsogenous hS h₁ h₂).mpr
    (nonempty_algEquiv_matrix_iff_isIsogenous hS h₁ h₂).mpr

/-- **An abelian surface over `ℚ` that is not simple is in case 4 or 5 of LMFDB `g2c.end_alg`**: its
endomorphism algebra is `ℚ × ℚ` or `M₂(ℚ)`, since it is isogenous to a product of two abelian
varieties of dimension one. -/
lemma nonempty_algEquiv_prod_or_matrix_of_not_isSimple (hS : S.dim = 2) (h : ¬IsSimple S) :
    Nonempty (End0 S ≃ₐ[ℚ] ℚ × ℚ) ∨ Nonempty (End0 S ≃ₐ[ℚ] Matrix (Fin 2) (Fin 2) ℚ) := by
  have h1 (D : AbelianVariety ℚ) (h₀ : 0 < D.dim) (h₂ : D.dim < 2) : D.dim = 1 := by
    rw [← finrank_tangentSpace_eq_dim] at h₀ h₂ ⊢
    norm_cast at h₀ h₂ ⊢
    omega
  have h0 : ¬IsZero S := fun hz ↦ by simp [(isZero_iff_dim_eq_zero S).mp hz] at hS
  simp only [isSimple_iff_forall_not_isIsogenous_prod, h0, not_false_eq_true, true_and, hS,
    not_forall, not_not] at h
  rcases h with ⟨B, C, hB0, hB, hC0, hC, hSBC⟩
  exact nonempty_algEquiv_prod_or_matrix hSBC (h1 B hB0 hB) (h1 C hC0 hC)

end LeanBridge.AbelianVariety
