import LeanBridge.ForMathlib.LinearAlgebra.Lattice.OrthogonalDecompositionExistence
import TauCeti.LinearAlgebra.BilinearForm.Indecomposable
import TauCeti.LinearAlgebra.IntegralLattice.PosDef.Finite
import TauCeti.LinearAlgebra.IntegralLattice.Signature
import TauCeti.LinearAlgebra.IntegralLattice.StandardCoordinates

/-!
# Uniqueness of the decomposition of a definite lattice into indecomposable summands

Every integral lattice is an orthogonal sum of (orthogonally) indecomposable lattices (LMFDB
`lattice.orthogonal_decomposition`), by
`TauCeti.IntegralLattice.exists_isOrthogonalDecomposition_isOrthogonallyIndecomposable`. For a
definite lattice this decomposition is unique up to the order of the summands: this is Eichler's
theorem, which Tau Ceti proves as `LinearMap.BilinForm.eq_orthComponents_iff` for a reflexive
positive definite `ℤ`-valued form, with its own notion `LinearMap.BilinForm.IsOrthIndecomposable` of
an indecomposable submodule. That notion agrees with LeanBridge's for anisotropic forms, so the
summands of an orthogonal decomposition of a positive definite lattice into indecomposable summands
are Tau Ceti's orthogonal components, and two such decompositions differ only by the order of their
summands, which are then equal, hence isometric. Negating the form gives the same for negative
definite lattices.

For an indefinite lattice the decomposition need not be unique. On the odd unimodular lattice
`U ⊕ ⟨1⟩` of signature `(2, 1)`, with basis `e, f` of the hyperbolic plane `U` (Gram matrix
`!![0, 1; 1, 0]`) and `g` of `⟨1⟩`, the vectors `e - f + g`, `e + g` and `g - f` are pairwise
orthogonal of norms `-1`, `1` and `1` and form a basis, so `U ⊕ ⟨1⟩ = ⟨-1⟩ ⊕ ⟨1⟩ ⊕ ⟨1⟩`. The
hyperbolic plane is indecomposable: a splitting into two summands, both of rank one and even since
`U` is, would make `B(e, f) = 1` even. So this lattice, which is nondegenerate with `n₊ ≥ n₋` as
the LMFDB's lattices are (LMFDB `lattice.definition`), has decompositions into two and into three
indecomposable summands.

## Main definitions

* `TauCeti.IntegralLattice.hyperbolicSumOne`: the lattice `U ⊕ ⟨1⟩` on `ℚ³`.
* `TauCeti.IntegralLattice.hyperbolicSumOneBasis`: its basis `e, f, g`.
* `TauCeti.IntegralLattice.hyperbolicSumOneSplit₂`: its decomposition `U ⊕ ⟨1⟩`.
* `TauCeti.IntegralLattice.hyperbolicSumOneSplit₃`: its decomposition `⟨-1⟩ ⊕ ⟨1⟩ ⊕ ⟨1⟩`.

## Main results

* `LinearMap.BilinForm.isOrthogonallyIndecomposable_restrict_iff_isOrthIndecomposable`: for an
  anisotropic reflexive form, LeanBridge's indecomposable submodules are Tau Ceti's.
* `LinearMap.BilinForm.isOrthogonallyIndecomposable_restrict_span_singleton`: a form on a module of
  rank one is indecomposable.
* `TauCeti.IntegralLattice.IsOrthogonalDecomposition.range_eq_orthComponents` (LMFDB
  `lattice.orthogonal_decomposition`): the summands of an orthogonal decomposition of a positive
  definite lattice into indecomposable summands are its orthogonal components.
* `TauCeti.IntegralLattice.IsOrthogonalDecomposition.range_eq_range` and
  `TauCeti.IntegralLattice.IsOrthogonalDecomposition.exists_equiv_eq` (LMFDB
  `lattice.orthogonal_decomposition`): two decompositions of a definite lattice into indecomposable
  summands have the same summands, up to their order.
* `TauCeti.IntegralLattice.isOrthogonalDecomposition_span_image_preimage`: a basis split into
  mutually orthogonal blocks spans an orthogonal decomposition.
* `TauCeti.IntegralLattice.signature_hyperbolicSumOne`,
  `TauCeti.IntegralLattice.isIndefinite_hyperbolicSumOne`,
  `TauCeti.IntegralLattice.isOrthogonalDecomposition_hyperbolicSumOneSplit₂`,
  `TauCeti.IntegralLattice.isOrthogonallyIndecomposable_hyperbolicSumOneSplit₂`,
  `TauCeti.IntegralLattice.isOrthogonalDecomposition_hyperbolicSumOneSplit₃`,
  `TauCeti.IntegralLattice.isOrthogonallyIndecomposable_hyperbolicSumOneSplit₃` and
  `TauCeti.IntegralLattice.not_exists_equiv_isometry_hyperbolicSumOne` (LMFDB
  `lattice.orthogonal_decomposition`): the indefinite lattice `U ⊕ ⟨1⟩` of signature `(2, 1)` has
  decompositions into two and into three indecomposable summands, so its decomposition is not
  unique up to order and isometry of the summands.

## References

* M. Eichler, *Note zur Theorie der Kristallgitter*, Math. Ann. 125 (1952), 51–55.
* J. Milnor and D. Husemoller, *Symmetric Bilinear Forms*, Chapter II, Theorem 6.4.
-/

open Module

open LinearMap (BilinForm BilinMap)

namespace LinearMap.BilinForm

variable {M : Type*} [AddCommGroup M] {B : BilinForm ℤ M} {N : Submodule ℤ M}

variable (N) in
lemma orthogonal_neg : (-B).orthogonal N = B.orthogonal N := by
  ext x
  simp

lemma isOrthIndecomposable_neg : (-B).IsOrthIndecomposable N ↔ B.IsOrthIndecomposable N := by
  simp only [isOrthIndecomposable_iff, orthogonal_neg]

variable (N) in
/-- **LeanBridge's and Tau Ceti's indecomposable submodules agree** for an anisotropic reflexive
form: the restriction of `B` to `N` is indecomposable (`N` is nonzero and is not the direct sum of
two nonzero submodules orthogonal to each other) exactly when `N` is
`LinearMap.BilinForm.IsOrthIndecomposable` (`N` is nonzero and is not the sum of two nonzero
submodules of `M` orthogonal to each other). -/
lemma isOrthogonallyIndecomposable_restrict_iff_isOrthIndecomposable (hB : B.IsRefl)
    (hB' : B.toQuadraticMap.Anisotropic) :
    (B.restrict N).IsOrthogonallyIndecomposable ↔ B.IsOrthIndecomposable N := by
  refine ⟨fun h ↦ ⟨Submodule.nontrivial_iff_ne_bot.mp h.1, fun P Q hPQ hsup ↦ ?_⟩,
    fun h ↦ ⟨Submodule.nontrivial_iff_ne_bot.mpr h.1, fun P Q hPQ ho ↦ ?_⟩⟩
  · have hP : (P.comap N.subtype).map N.subtype = P := by
      rw [Submodule.map_comap_subtype, inf_eq_right.mpr (hsup ▸ le_sup_left)]
    have hQ : (Q.comap N.subtype).map N.subtype = Q := by
      rw [Submodule.map_comap_subtype, inf_eq_right.mpr (hsup ▸ le_sup_right)]
    have hc : IsCompl (P.comap N.subtype) (Q.comap N.subtype) := by
      refine ⟨disjoint_iff.mpr <| eq_bot_iff.mpr fun x hx ↦ ?_, codisjoint_iff.mpr ?_⟩
      · have hx' : B x x = 0 := mem_orthogonal_iff.mp (hPQ (Submodule.mem_comap.mp hx.1)) x
          (Submodule.mem_comap.mp hx.2)
        exact (Submodule.mem_bot ℤ).mpr <| Submodule.coe_eq_zero.mp <| hB' x hx'
      · refine Submodule.map_injective_of_injective N.injective_subtype ?_
        rw [Submodule.map_sup, hP, hQ, hsup, Submodule.map_top, Submodule.range_subtype]
    refine (h.2 _ _ hc fun x hx y hy ↦ hB _ _ <| mem_orthogonal_iff.mp
      (hPQ (Submodule.mem_comap.mp hx)) y (Submodule.mem_comap.mp hy)).imp (fun h' ↦ ?_) fun h' ↦ ?_
    · rw [← hP, h', Submodule.map_bot]
    · rw [← hQ, h', Submodule.map_bot]
  · refine (h.2 (P.map N.subtype) (Q.map N.subtype) ?_ ?_).imp (fun h' ↦ ?_) fun h' ↦ ?_
    · rintro _ ⟨x, hx, rfl⟩
      exact mem_orthogonal_iff.mpr fun _ ⟨y, hy, hy'⟩ ↦ hy' ▸ hB _ _ (ho x hx y hy)
    · rw [← Submodule.map_sup, hPQ.sup_eq_top, Submodule.map_top, Submodule.range_subtype]
    · exact Submodule.map_injective_of_injective N.injective_subtype
        (h'.trans (Submodule.map_bot _).symm)
    · exact Submodule.map_injective_of_injective N.injective_subtype
        (h'.trans (Submodule.map_bot _).symm)

/-- **A form on a module of rank one is indecomposable**: for a nonzero vector `x` of a
torsion-free `ℤ`-module, the restriction of any form to `ℤ x` is indecomposable, since two nonzero
submodules of `ℤ x` meet. -/
lemma isOrthogonallyIndecomposable_restrict_span_singleton [Module.IsTorsionFree ℤ M] {x : M}
    (hx : x ≠ 0) : (B.restrict (ℤ ∙ x)).IsOrthogonallyIndecomposable := by
  refine ⟨Submodule.nontrivial_iff_ne_bot.mpr (Submodule.span_singleton_eq_bot.not.mpr hx),
    fun P Q hPQ _ ↦ ?_⟩
  by_contra! h
  rcases (Submodule.ne_bot_iff P).mp h.1 with ⟨p, hp, hp0⟩
  rcases (Submodule.ne_bot_iff Q).mp h.2 with ⟨q, hq, hq0⟩
  rcases Submodule.mem_span_singleton.mp p.2 with ⟨a, ha⟩
  rcases Submodule.mem_span_singleton.mp q.2 with ⟨c, hc⟩
  have hpq : c • p = a • q := Subtype.ext <| by
    rw [Submodule.coe_smul, Submodule.coe_smul, ← ha, ← hc, smul_smul, smul_smul, mul_comm]
  have h0 : c • p = 0 := Submodule.disjoint_def.mp hPQ.disjoint _ (P.smul_mem c hp)
    (by rw [hpq]; exact Q.smul_mem a hq)
  rcases smul_eq_zero.mp h0 with hc0 | hp0'
  · exact hq0 (Subtype.ext (by rw [← hc, hc0, zero_smul, Submodule.coe_zero]))
  · exact hp0 hp0'

end LinearMap.BilinForm

namespace TauCeti.IntegralLattice

variable {V : Type*} [AddCommGroup V] [Module ℚ V] {L : IntegralLattice V} {r s : ℕ}
  {S : Fin r → Submodule ℤ L} {T : Fin s → Submodule ℤ L}

private lemma anisotropic_integralForm (hL : L.IsPosDef ∨ L.IsNegDef) :
    L.integralForm.toQuadraticMap.Anisotropic := by
  intro x hx
  by_contra hx0
  have h0 : L.form x x = 0 := by
    rw [← L.integralForm_cast, ← BilinMap.toQuadraticMap_apply, hx, Int.cast_zero]
  rcases hL with h | h
  · exact (L.isPosDef_iff.mp h x (Submodule.coe_eq_zero.not.mpr hx0)).ne' h0
  · exact (L.isNegDef_iff.mp h x (Submodule.coe_eq_zero.not.mpr hx0)).ne h0

private lemma posDef_neg_integralForm (hL : L.IsNegDef) :
    (-L.integralForm).toQuadraticMap.PosDef := by
  intro x hx
  have h : L.form x x < 0 := L.isNegDef_iff.mp hL x (Submodule.coe_eq_zero.not.mpr hx)
  rw [← L.integralForm_cast] at h
  rw [BilinMap.toQuadraticMap_apply, LinearMap.neg_apply, LinearMap.neg_apply, neg_pos]
  exact_mod_cast h

private lemma forall_mem_range_isOrthIndecomposable (hL : L.IsPosDef ∨ L.IsNegDef)
    (hS' : ∀ i, (L.restrict (S i)).IsOrthogonallyIndecomposable) :
    ∀ N ∈ Set.range S, L.integralForm.IsOrthIndecomposable N := by
  rintro _ ⟨i, rfl⟩
  exact (BilinForm.isOrthogonallyIndecomposable_restrict_iff_isOrthIndecomposable _
    L.isSymm_integralForm.isRefl (anisotropic_integralForm hL)).mp
      ((L.isOrthogonallyIndecomposable_restrict_iff _).mp (hS' i))

private lemma IsOrthogonalDecomposition.pairwise_le_orthogonal
    (hS : L.IsOrthogonalDecomposition S) :
    (Set.range S).Pairwise fun N N' ↦ N ≤ L.integralForm.orthogonal N' := by
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hij x hx
  exact BilinForm.mem_orthogonal_iff.mpr fun y hy ↦
    hS.2 (fun h ↦ hij (congrArg S h.symm)) y hy x hx

private lemma IsOrthogonalDecomposition.sSup_range_eq_top (hS : L.IsOrthogonalDecomposition S) :
    sSup (Set.range S) = ⊤ :=
  sSup_range.trans hS.1.submodule_iSup_eq_top

private lemma ne_bot_of_isOrthogonallyIndecomposable_restrict {N : Submodule ℤ L}
    (hN : (L.restrict N).IsOrthogonallyIndecomposable) : N ≠ ⊥ :=
  Submodule.nontrivial_iff_ne_bot.mp ((L.isOrthogonallyIndecomposable_restrict_iff N).mp hN).1

/-- **Eichler's theorem for orthogonal decompositions** (LMFDB `lattice.orthogonal_decomposition`):
the summands of an orthogonal decomposition of a positive definite lattice `L` into indecomposable
summands are the orthogonal components of the integral form of `L`
(`LinearMap.BilinForm.orthComponents`). -/
lemma IsOrthogonalDecomposition.range_eq_orthComponents (hL : L.IsPosDef)
    (hS : L.IsOrthogonalDecomposition S)
    (hS' : ∀ i, (L.restrict (S i)).IsOrthogonallyIndecomposable) :
    Set.range S = L.integralForm.orthComponents :=
  (BilinForm.eq_orthComponents_iff L.isSymm_integralForm.isRefl hL.posDef_integralNorm).mpr
    ⟨forall_mem_range_isOrthIndecomposable (Or.inl hL) hS', hS.pairwise_le_orthogonal,
      hS.sSup_range_eq_top⟩

/-- **The decomposition of a definite lattice into indecomposable summands is unique** (LMFDB
`lattice.orthogonal_decomposition`; Eichler's theorem): two orthogonal decompositions of a positive
or negative definite lattice into indecomposable summands have the same set of summands. -/
lemma IsOrthogonalDecomposition.range_eq_range (hL : L.IsPosDef ∨ L.IsNegDef)
    (hS : L.IsOrthogonalDecomposition S)
    (hS' : ∀ i, (L.restrict (S i)).IsOrthogonallyIndecomposable)
    (hT : L.IsOrthogonalDecomposition T)
    (hT' : ∀ j, (L.restrict (T j)).IsOrthogonallyIndecomposable) :
    Set.range S = Set.range T := by
  rcases hL with h | h
  · exact (hS.range_eq_orthComponents h hS').trans (hT.range_eq_orthComponents h hT').symm
  · have hneg {n : ℕ} {F : Fin n → Submodule ℤ L} (hF : L.IsOrthogonalDecomposition F)
        (hF' : ∀ i, (L.restrict (F i)).IsOrthogonallyIndecomposable) :
        Set.range F = (-L.integralForm).orthComponents := by
      refine (BilinForm.eq_orthComponents_iff L.isSymm_integralForm.isRefl.neg
        (posDef_neg_integralForm h)).mpr ⟨fun N hN ↦ ?_, ?_, hF.sSup_range_eq_top⟩
      · exact BilinForm.isOrthIndecomposable_neg.mpr
          (forall_mem_range_isOrthIndecomposable (Or.inr h) hF' N hN)
      · simpa only [BilinForm.orthogonal_neg] using hF.pairwise_le_orthogonal
    exact (hneg hS hS').trans (hneg hT hT').symm

/-- **The decomposition of a definite lattice into indecomposable summands is unique up to the order
of the summands** (LMFDB `lattice.orthogonal_decomposition`; Eichler's theorem): for two orthogonal
decompositions `L = S₁ ⊕ ⋯ ⊕ S_r = T₁ ⊕ ⋯ ⊕ T_s` of a positive or negative definite lattice into
indecomposable summands there is a bijection `σ` with `T_{σ i} = S_i`; in particular `r = s` and the
summands correspond isometrically. -/
lemma IsOrthogonalDecomposition.exists_equiv_eq (hL : L.IsPosDef ∨ L.IsNegDef)
    (hS : L.IsOrthogonalDecomposition S)
    (hS' : ∀ i, (L.restrict (S i)).IsOrthogonallyIndecomposable)
    (hT : L.IsOrthogonalDecomposition T)
    (hT' : ∀ j, (L.restrict (T j)).IsOrthogonallyIndecomposable) :
    ∃ σ : Fin r ≃ Fin s, ∀ i, T (σ i) = S i := by
  have hSinj : Function.Injective S := hS.1.submodule_iSupIndep.injective fun i ↦
    ne_bot_of_isOrthogonallyIndecomposable_restrict (hS' i)
  have hTinj : Function.Injective T := hT.1.submodule_iSupIndep.injective fun j ↦
    ne_bot_of_isOrthogonallyIndecomposable_restrict (hT' j)
  exact ⟨(Equiv.ofInjective S hSinj).trans <|
    (Set.equivOfEq (hS.range_eq_range hL hS' hT hT')).trans (Equiv.ofInjective T hTinj).symm,
    fun i ↦ Equiv.apply_ofInjective_symm hTinj _⟩

/-- **A basis split into mutually orthogonal blocks spans an orthogonal decomposition**: if the
vectors `c i` and `c j` of a basis `c` of `L` are orthogonal whenever `f i ≠ f j`, for a map
`f : ι → Fin r`, then the spans of the blocks `c (f⁻¹ {k})` form an orthogonal decomposition of
`L`. -/
lemma isOrthogonalDecomposition_span_image_preimage {ι : Type*} (c : Basis ι ℤ L) (f : ι → Fin r)
    (hc : ∀ i j, f i ≠ f j → L.integralForm (c i) (c j) = 0) :
    L.IsOrthogonalDecomposition fun k ↦ Submodule.span ℤ (c '' (f ⁻¹' {k})) := by
  have hrange (k : Fin r) :
      Set.range (c.reindex (Equiv.sigmaFiberEquiv f).symm ∘ Sigma.mk k) = c '' (f ⁻¹' {k}) := by
    ext x
    simp
  have hG : L.gramMatrix (c.reindex (Equiv.sigmaFiberEquiv f).symm) = Matrix.blockDiagonal'
      fun k ↦ Matrix.of fun (x y : {i // f i = k}) ↦ L.integralForm (c x) (c y) := by
    ext ⟨k, x⟩ ⟨l, y⟩
    rcases eq_or_ne k l with rfl | hkl
    · rw [gramMatrix_apply, Matrix.blockDiagonal'_apply_eq]
      simp
    · rw [gramMatrix_apply, Matrix.blockDiagonal'_apply_ne _ _ _ hkl]
      simpa using hc x y (x.2.trans_ne (hkl.trans_eq y.2.symm))
  simpa only [hrange] using isOrthogonalDecomposition_of_gramMatrix_eq_blockDiagonal' _ _ hG

/-! ### An indefinite lattice with decompositions into two and into three summands -/

private def hyperbolicSumOneMatrix : Matrix (Fin 3) (Fin 3) ℤ := !![0, 1, 0; 1, 0, 0; 0, 0, 1]

private lemma hyperbolicSumOneMatrix_isSymm : hyperbolicSumOneMatrix.IsSymm :=
  .ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl

/-- The odd unimodular lattice `U ⊕ ⟨1⟩` of signature `(2, 1)` on `ℚ³`: the standard lattice with
the Gram matrix `!![0, 1, 0; 1, 0, 0; 0, 0, 1]`, the orthogonal sum of the hyperbolic plane `U` and
of `⟨1⟩`. -/
noncomputable def hyperbolicSumOne : IntegralLattice (Fin 3 → ℚ) :=
  ofGramMatrix (Pi.basisFun ℚ (Fin 3)) hyperbolicSumOneMatrix hyperbolicSumOneMatrix_isSymm

/-- The standard basis `e, f, g` of `U ⊕ ⟨1⟩`, with the Gram matrix of `hyperbolicSumOne`. -/
noncomputable def hyperbolicSumOneBasis : Basis (Fin 3) ℤ hyperbolicSumOne :=
  ofGramMatrix.basis (Pi.basisFun ℚ (Fin 3)) hyperbolicSumOneMatrix hyperbolicSumOneMatrix_isSymm

local notation "𝔟" => hyperbolicSumOneBasis

private lemma integralForm_hyperbolicSumOneBasis (i j : Fin 3) :
    hyperbolicSumOne.integralForm (𝔟 i) (𝔟 j) = hyperbolicSumOneMatrix i j :=
  integralForm_ofGramMatrix_apply (Pi.basisFun ℚ (Fin 3)) hyperbolicSumOneMatrix
    hyperbolicSumOneMatrix_isSymm i j

/-- The decomposition `U ⊕ ⟨1⟩` of `hyperbolicSumOne`: the span `U` of `e` and `f`, and the span
of `g`. -/
noncomputable def hyperbolicSumOneSplit₂ : Fin 2 → Submodule ℤ hyperbolicSumOne :=
  ![Submodule.span ℤ {𝔟 0, 𝔟 1}, ℤ ∙ 𝔟 2]

/-- The decomposition `⟨-1⟩ ⊕ ⟨1⟩ ⊕ ⟨1⟩` of `hyperbolicSumOne`: the spans of `e - f + g`, `e + g`
and `g - f`. -/
noncomputable def hyperbolicSumOneSplit₃ : Fin 3 → Submodule ℤ hyperbolicSumOne :=
  fun i ↦ ℤ ∙ ![𝔟 0 - 𝔟 1 + 𝔟 2, 𝔟 0 + 𝔟 2, 𝔟 2 - 𝔟 1] i

private noncomputable def hyperbolicSumOneDiagonalBasis : Basis (Fin 3) ℤ hyperbolicSumOne :=
  (𝔟).map <| LinearEquiv.ofLinearMap ((𝔟).constr ℤ ![𝔟 0 - 𝔟 1 + 𝔟 2, 𝔟 0 + 𝔟 2, 𝔟 2 - 𝔟 1])
    ((𝔟).constr ℤ ![𝔟 0 - 𝔟 2, 𝔟 1 - 𝔟 0, 𝔟 1 - 𝔟 0 + 𝔟 2])
    ((𝔟).ext fun i ↦ by
      fin_cases i <;> simp [-Basis.constr_apply_fintype]
      abel)
    ((𝔟).ext fun i ↦ by
      fin_cases i <;> simp [-Basis.constr_apply_fintype]
      abel)

private lemma hyperbolicSumOneDiagonalBasis_apply (i : Fin 3) :
    hyperbolicSumOneDiagonalBasis i = ![𝔟 0 - 𝔟 1 + 𝔟 2, 𝔟 0 + 𝔟 2, 𝔟 2 - 𝔟 1] i := by
  simp [hyperbolicSumOneDiagonalBasis]

/-- **`U ⊕ ⟨1⟩` has signature `(2, 1)`** (LMFDB `lattice.orthogonal_decomposition`): the vectors
`e + g` and `g - f` are orthogonal of norm `1` and `e - f + g` has norm `-1`, in a space of
dimension `3`. So `U ⊕ ⟨1⟩` is nondegenerate, with `n₊ ≥ n₋` as the LMFDB's lattices are (LMFDB
`lattice.definition`). -/
lemma signature_hyperbolicSumOne : hyperbolicSumOne.signature = (2, 0, 1) := by
  have hform (x y : Fin 3 → ℚ) :
      hyperbolicSumOne.form x y = x 0 * y 1 + x 1 * y 0 + x 2 * y 2 := by
    rw [hyperbolicSumOne, form_ofGramMatrix_basisFun_apply]
    simp [hyperbolicSumOneMatrix, Fin.sum_univ_three]
  have hpos : 2 ≤ hyperbolicSumOne.sigPos :=
    (BilinForm.card_le_sigPos_toQuadraticMap_of_iIsOrtho _ (v := ![![1, 0, 1], ![0, -1, 1]])
      (BilinForm.iIsOrtho_def.mpr fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all)
      fun i ↦ by fin_cases i <;> simp [hform]).trans_eq' (Fintype.card_fin 2).symm
  have hneg : 1 ≤ hyperbolicSumOne.sigNeg :=
    (BilinForm.card_le_sigNeg_toQuadraticMap_of_iIsOrtho _ (v := ![![1, -1, 1]])
      (BilinForm.iIsOrtho_def.mpr fun i j hij ↦ (hij (Subsingleton.elim i j)).elim)
      fun i ↦ by fin_cases i; simp [hform]).trans_eq' (Fintype.card_fin 1).symm
  have hsum : hyperbolicSumOne.sigPos + hyperbolicSumOne.sigNull + hyperbolicSumOne.sigNeg = 3 :=
    hyperbolicSumOne.signature_sum_eq_finrank.trans (finrank_fin_fun ℚ)
  simp only [Prod.mk.injEq]
  omega

/-- **`U ⊕ ⟨1⟩` is indefinite** (LMFDB `lattice.orthogonal_decomposition`), of signature
`(2, 1)`. -/
lemma isIndefinite_hyperbolicSumOne : hyperbolicSumOne.IsIndefinite := by
  have h : hyperbolicSumOne.signature = (2, 0, 1) := signature_hyperbolicSumOne
  simp only [Prod.mk.injEq] at h
  exact ⟨by omega, by omega⟩

/-- **`U ⊕ ⟨1⟩` is an orthogonal decomposition** (LMFDB `lattice.orthogonal_decomposition`). -/
lemma isOrthogonalDecomposition_hyperbolicSumOneSplit₂ :
    hyperbolicSumOne.IsOrthogonalDecomposition hyperbolicSumOneSplit₂ := by
  have h : hyperbolicSumOne.IsOrthogonalDecomposition fun k ↦
      Submodule.span ℤ (𝔟 '' ((![0, 0, 1] : Fin 3 → Fin 2) ⁻¹' {k})) :=
    isOrthogonalDecomposition_span_image_preimage 𝔟 _ fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;>
        simp_all [integralForm_hyperbolicSumOneBasis, hyperbolicSumOneMatrix]
  have h0 : (![0, 0, 1] : Fin 3 → Fin 2) ⁻¹' {0} = {0, 1} := by
    ext i
    fin_cases i <;> simp
  have h1 : (![0, 0, 1] : Fin 3 → Fin 2) ⁻¹' {1} = {2} := by
    ext i
    fin_cases i <;> simp
  convert h using 1
  funext k
  fin_cases k
  · simp [hyperbolicSumOneSplit₂, h0]
  · simp [hyperbolicSumOneSplit₂, h1]

/-- **`⟨-1⟩ ⊕ ⟨1⟩ ⊕ ⟨1⟩` is an orthogonal decomposition of `U ⊕ ⟨1⟩`** (LMFDB
`lattice.orthogonal_decomposition`): `e - f + g`, `e + g` and `g - f` are pairwise orthogonal and
form a basis. -/
lemma isOrthogonalDecomposition_hyperbolicSumOneSplit₃ :
    hyperbolicSumOne.IsOrthogonalDecomposition hyperbolicSumOneSplit₃ := by
  have h : hyperbolicSumOne.IsOrthogonalDecomposition fun k ↦
      Submodule.span ℤ (hyperbolicSumOneDiagonalBasis '' ((id : Fin 3 → Fin 3) ⁻¹' {k})) :=
    isOrthogonalDecomposition_span_image_preimage _ _ fun i j hij ↦ by
      rw [hyperbolicSumOneDiagonalBasis_apply, hyperbolicSumOneDiagonalBasis_apply]
      fin_cases i <;> fin_cases j <;>
        simp_all [integralForm_hyperbolicSumOneBasis, hyperbolicSumOneMatrix]
  convert h using 1
  funext k
  simp [hyperbolicSumOneSplit₃, hyperbolicSumOneDiagonalBasis_apply]

private lemma even_integralForm_of_mem_span_pair {x : hyperbolicSumOne}
    (hx : x ∈ Submodule.span ℤ {𝔟 0, 𝔟 1}) : Even (hyperbolicSumOne.integralForm x x) := by
  rcases Submodule.mem_span_pair.mp hx with ⟨a, c, rfl⟩
  refine ⟨a * c, ?_⟩
  simp [integralForm_hyperbolicSumOneBasis, hyperbolicSumOneMatrix]
  ring1

-- A splitting `U = P ⊕ Q` into nonzero orthogonal summands would have summands of rank one, on
-- which the form takes only even values since `U` is even; then `B(e, f) = 1` would be even.
private lemma isOrthogonallyIndecomposable_hyperbolicPlane :
    (hyperbolicSumOne.restrict (Submodule.span ℤ {𝔟 0, 𝔟 1})).IsOrthogonallyIndecomposable := by
  have hli : LinearIndependent ℤ ![𝔟 0, 𝔟 1] := LinearIndependent.pair_iff.mpr fun a c hac ↦ by
    have hg : ∀ i, (![a, c, 0] : Fin 3 → ℤ) i = 0 :=
      Fintype.linearIndependent_iff.mp (𝔟).linearIndependent _
        (by simpa [Fin.sum_univ_three] using hac)
    exact ⟨hg 0, hg 1⟩
  have hspan : Submodule.span ℤ (Set.range ![𝔟 0, 𝔟 1]) = Submodule.span ℤ {𝔟 0, 𝔟 1} := by
    rw [Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, Set.union_empty,
      Set.singleton_union]
  have hU : finrank ℤ (Submodule.span ℤ {𝔟 0, 𝔟 1}) = 2 := by
    rw [← hspan, finrank_span_eq_card hli, Fintype.card_fin]
  set U : Submodule ℤ hyperbolicSumOne := Submodule.span ℤ {𝔟 0, 𝔟 1}
  have he : 𝔟 0 ∈ U := Submodule.subset_span (by simp)
  have hf : 𝔟 1 ∈ U := Submodule.subset_span (by simp)
  rw [isOrthogonallyIndecomposable_restrict_iff]
  refine ⟨Submodule.nontrivial_iff_ne_bot.mpr ((Submodule.ne_bot_iff U).mpr ⟨_, he, (𝔟).ne_zero 0⟩),
    fun P Q hPQ ho ↦ ?_⟩
  by_contra! h
  have hrank : finrank ℤ P + finrank ℤ Q = 2 := by
    rw [← finrank_prod, (Submodule.prodEquivOfIsCompl P Q hPQ).finrank_eq, hU]
  have hP : 0 < finrank ℤ P := finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr h.1)
  have hQ : 0 < finrank ℤ Q := finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr h.2)
  have heven (N : Submodule ℤ U) (hN : finrank ℤ N = 1) (u v : N) :
      Even (hyperbolicSumOne.integralForm.restrict U u v) := by
    let b : Basis (Fin 1) ℤ N := finBasisOfFinrankEq ℤ N hN
    rw [← b.sum_repr u, ← b.sum_repr v]
    simp only [Fin.sum_univ_one, Submodule.coe_smul, map_smul]
    exact ((even_integralForm_of_mem_span_pair (b 0 : U).2).mul_left _).mul_left _
  have hmem (x : U) : x ∈ P ⊔ Q := by
    rw [hPQ.sup_eq_top]
    exact Submodule.mem_top
  rcases Submodule.mem_sup.mp (hmem ⟨_, he⟩) with ⟨p, hp, q, hq, hpq⟩
  rcases Submodule.mem_sup.mp (hmem ⟨_, hf⟩) with ⟨p', hp', q', hq', hpq'⟩
  have hB : hyperbolicSumOne.integralForm.restrict U (p + q) (p' + q') = 1 := by
    rw [hpq, hpq']
    simp [integralForm_hyperbolicSumOneBasis, hyperbolicSumOneMatrix]
  have hqp : hyperbolicSumOne.integralForm.restrict U q p' = 0 :=
    ((hyperbolicSumOne.isSymm_integralForm.restrict U).eq q p').trans (ho p' hp' q hq)
  simp only [map_add, LinearMap.add_apply, ho p hp q' hq', hqp, add_zero, zero_add] at hB
  have h2 : Even (hyperbolicSumOne.integralForm.restrict U p p' +
      hyperbolicSumOne.integralForm.restrict U q q') :=
    (heven P (by omega) ⟨p, hp⟩ ⟨p', hp'⟩).add (heven Q (by omega) ⟨q, hq⟩ ⟨q', hq'⟩)
  rw [hB] at h2
  exact Int.not_even_one h2

/-- **The summands of `U ⊕ ⟨1⟩` are indecomposable** (LMFDB `lattice.orthogonal_decomposition`):
the hyperbolic plane `U` is, and `⟨1⟩` has rank one. -/
lemma isOrthogonallyIndecomposable_hyperbolicSumOneSplit₂ (i : Fin 2) :
    (hyperbolicSumOne.restrict (hyperbolicSumOneSplit₂ i)).IsOrthogonallyIndecomposable := by
  fin_cases i
  · exact isOrthogonallyIndecomposable_hyperbolicPlane
  · exact (isOrthogonallyIndecomposable_restrict_iff _ _).mpr
      (BilinForm.isOrthogonallyIndecomposable_restrict_span_singleton ((𝔟).ne_zero 2))

/-- **The summands of `⟨-1⟩ ⊕ ⟨1⟩ ⊕ ⟨1⟩` are indecomposable** (LMFDB
`lattice.orthogonal_decomposition`): they have rank one. -/
lemma isOrthogonallyIndecomposable_hyperbolicSumOneSplit₃ (i : Fin 3) :
    (hyperbolicSumOne.restrict (hyperbolicSumOneSplit₃ i)).IsOrthogonallyIndecomposable :=
  (isOrthogonallyIndecomposable_restrict_iff _ _).mpr
    (BilinForm.isOrthogonallyIndecomposable_restrict_span_singleton
      (hyperbolicSumOneDiagonalBasis_apply i ▸ hyperbolicSumOneDiagonalBasis.ne_zero i))

/-- **The decomposition of an indefinite lattice into indecomposable summands is not unique**
(LMFDB `lattice.orthogonal_decomposition`): the decompositions `U ⊕ ⟨1⟩` and
`⟨-1⟩ ⊕ ⟨1⟩ ⊕ ⟨1⟩` of the indefinite lattice `hyperbolicSumOne` into indecomposable summands do
not correspond under any bijection of their summands, let alone one matching isometric summands:
they have two and three summands. -/
lemma not_exists_equiv_isometry_hyperbolicSumOne : ¬∃ σ : Fin 2 ≃ Fin 3, ∀ i,
    Nonempty (Isometry (hyperbolicSumOne.restrict (hyperbolicSumOneSplit₂ i))
      (hyperbolicSumOne.restrict (hyperbolicSumOneSplit₃ (σ i)))) := by
  rintro ⟨σ, -⟩
  simpa using Fintype.card_congr σ

end TauCeti.IntegralLattice
