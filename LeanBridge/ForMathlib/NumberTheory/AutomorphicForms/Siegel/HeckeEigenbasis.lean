import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Siegel.FiniteDimensional
import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Siegel.HeckeCuspForms
import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Siegel.HeckeFactorization
import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Siegel.ParamodularDecomposition
import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Siegel.PeterssonHecke
import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Siegel.RhoKJHighestWeight
import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Siegel.SatakeHeckeProduct
import TauCeti.Analysis.InnerProductSpace.Spectral.Commuting

/-!
# Hecke eigenbases of the Siegel cusp forms of degree 2

Let `S_ρ(Sp(4, ℤ))` be the space of Siegel cusp forms of degree `2` and weight `ρ` on `Sp(4, ℤ)`,
for a holomorphic weight `ρ` with an admissible positive definite Hermitian form `b`, such as
`ρ_{k,j} = det^k ⊗ Sym^j` or `det^k`. This file proves that it has a basis of Hecke eigenforms that
is orthogonal for the Petersson product, and that so does every subspace that the Hecke operators
in question preserve.

* The Hecke operators commute, since the Hecke algebra of `Sp(2g, ℤ)` is commutative, in every
  degree `g`.
* They are self-adjoint: the adjoint of the double coset of `α` is that of `r(α) α⁻¹`, and every
  double coset of `Sp(4, ℤ)` has a diagonal representative, which is symmetric, so that it is its
  own adjoint (`SiegelUpperHalfSpace.heckeAdjointCoset_mk_of_transpose_eq`).
* `S_ρ(Sp(4, ℤ))` is finite-dimensional, and the Petersson product is definite on it. So the
  spectral theorem for commuting self-adjoint operators applies.

## Main definitions

* `SiegelUpperHalfSpace.peterssonCore`: the Petersson inner product on a space of cusp forms.

## Main results

* `SiegelUpperHalfSpace.commute_heckeOperator`: the Hecke operators of `Sp(2g, ℤ)` commute.
* `SiegelUpperHalfSpace.heckeAdjointCoset_eq_self`: every double coset of `Sp(4, ℤ)` is its own
  adjoint.
* `SiegelUpperHalfSpace.heckeOperator_mem_cuspForms`: the Hecke operators of `Sp(4, ℤ)` preserve
  cusp forms.
* `SiegelUpperHalfSpace.peterssonProduct_heckeOperator_left`: they are self-adjoint.
* `SiegelUpperHalfSpace.exists_basis_heckeOperator_eq_smul`: a space of cusp forms that a family of
  Hecke operators preserves has an orthogonal basis of common eigenvectors.
* `SiegelUpperHalfSpace.exists_basis_isHeckeEigenform`: `S_ρ(Sp(4, ℤ))` has an orthogonal basis of
  Hecke eigenforms, with `SiegelUpperHalfSpace.exists_basis_isHeckeEigenform_rhoKJ` for `ρ_{k,j}`
  and `SiegelUpperHalfSpace.exists_basis_isHeckeEigenform_detPowerRep` for `det^k`.

## References

* A. N. Andrianov, *Quadratic forms and Hecke operators*, Grundlehren 286 (1987), Chapter 4.
-/

open DoubleCoset MeasureTheory Module SymplecticGroup

open scoped ComplexConjugate ComplexOrder

namespace SiegelUpperHalfSpace

local notation "Γ₂" => heckeGamma (Fin 2)

variable {n : ℕ} [NeZero n] {V : Type*} [AddCommGroup V] [Module ℂ V]
  {ρ : Representation ℂ (GL (Fin 2) ℂ) V} {b : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ}
  {E : Submodule ℂ (SiegelUpperHalfSpace (Fin 2) → V)} {ι : Type*}
  {D : ι → HeckeCoset (heckeMonoid (Fin 2)) Γ₂ Γ₂} {k : ℤ}

/-- **The Hecke operators of `Sp(2g, ℤ)` commute** (LMFDB `mf.siegel.hecke_operator`), in every
degree `g ≥ 1` and weight `σ`, since the Hecke algebra of `Sp(2g, ℤ)` is commutative and acts on the
functions invariant under `Sp(2g, ℤ)`. -/
lemma commute_heckeOperator (σ : Representation ℂ (GL (Fin n) ℂ) V)
    (T T' : HeckeCoset (heckeMonoid (Fin n)) (heckeGamma (Fin n)) (heckeGamma (Fin n))) :
    Commute (heckeOperator σ T) (heckeOperator σ T') := by
  have h (T : HeckeCoset (heckeMonoid (Fin n)) (heckeGamma (Fin n)) (heckeGamma (Fin n))) :
      heckeOperator σ T = heckeAlgebraAction σ (HeckeCosetModule.single ℂ T 1) := by
    rw [heckeAlgebraAction_single, one_smul]
  rw [h, h, commute_iff_eq, ← heckeAlgebraActionOf_mul, ← heckeAlgebraActionOf_mul, mul_comm]

/-- **Every double coset of `Sp(4, ℤ)` is its own adjoint** (LMFDB `mf.siegel.hecke_operator`): the
double coset of `α` contains a diagonal matrix, which is symmetric, and so that of `r(α) α⁻¹`. -/
lemma heckeAdjointCoset_eq_self (T : HeckeCoset (heckeMonoid (Fin 2)) Γ₂ Γ₂) :
    heckeAdjointCoset T = T := by
  induction T using HeckeCoset.induction with
  | h x =>
    rcases exists_hasMultiplier x.2 with ⟨r, hr⟩
    rcases hr.exists_diagonal with ⟨y, d, hd, hxy⟩
    have hy : y ∈ heckeMonoid (Fin 2) := (hr.of_mem_doubleCoset
      ((doubleCoset_eq_of_mem hxy).ge (mem_doubleCoset_self _ _ _))).mem_heckeMonoid
    rw [HeckeCoset.mk_eq_mk_of_mem (g₂ := ⟨y, hy⟩) hxy]
    exact heckeAdjointCoset_mk_of_transpose_eq _ (by rw [hd, Matrix.diagonal_transpose])

lemma cuspForms_le_slashInvariants : cuspForms ρ (integral (Fin 2)) 1 ≤ slashInvariants ρ :=
  fun _ hF ↦ ((mem_modularForms_iff_slashInvariants _ _).mp hF.1).2

variable [FiniteDimensional ℂ V] in
/-- **The Hecke operators of `Sp(4, ℤ)` preserve cusp forms** (LMFDB `mf.siegel.hecke_operator`),
for every Hecke pair `(Sp(4, ℤ), Δ)` with `Δ ≤ GSp(4, ℚ)⁺`, such as the semigroup of the integral
similitudes whose multiplier is a power of `p`, and every holomorphic weight `ρ`. -/
lemma heckeOperator_mem_cuspForms (hρ : IsHolomorphicRep ρ) {Δ : Submonoid (GL (Fin 2 ⊕ Fin 2) ℚ)}
    [Fact (Δ ≤ gspPlusGL (Fin 2))] [IsHeckeTriple Δ Γ₂ Γ₂] (T : HeckeCoset Δ Γ₂ Γ₂)
    {F : slashInvariantsOf ρ Δ Γ₂} (hF : F.val ∈ cuspForms ρ (integral (Fin 2)) 1) :
    (heckeOperator ρ T F).val ∈ cuspForms ρ (integral (Fin 2)) 1 := by
  have h {Γ : Subgroup (GL (Fin 2 ⊕ Fin 2) ℚ)} [IsHeckeTriple Δ Γ Γ]
      (hΓ : heckeGammaOf (integral (Fin 2)) = Γ) (T : HeckeCoset Δ Γ Γ)
      (F : slashInvariantsOf ρ Δ Γ) (hF : F.val ∈ cuspForms ρ (integral (Fin 2)) 1) :
      (heckeOperator ρ T F).val ∈ cuspForms ρ (integral (Fin 2)) 1 := by
    subst hΓ
    have : Fact (SymplecticGroup.IsArithmetic (integral (Fin 2))) :=
      ⟨isArithmetic_integral (Fin 2)⟩
    rw [← siegelCuspFormsFin_eq_cuspForms] at hF ⊢
    exact heckeOperator_mem_siegelCuspFormsFin hρ T hF
  exact h (heckeGammaOf_integral _) T F hF

variable [FiniteDimensional ℂ V] in
/-- **The Hecke operators of `Sp(4, ℤ)` are self-adjoint for the Petersson product** (LMFDB
`mf.siegel.hecke_operator`): `⟨F ∣ T, G⟩ = ⟨F, G ∣ T⟩` for every double coset `T`, every Siegel
modular form `F` and every cusp form `G` of a holomorphic weight `ρ`, and every admissible form. -/
lemma peterssonProduct_heckeOperator_left (hρ : IsHolomorphicRep ρ) (hb : IsModerateForm ρ b)
    (hadm : IsAdmissibleForm ρ b) (T : HeckeCoset (heckeMonoid (Fin 2)) Γ₂ Γ₂)
    {F G : slashInvariants ρ} (hF : F.val ∈ modularForms ρ (integral (Fin 2)) 1)
    (hG : G.val ∈ cuspForms ρ (integral (Fin 2)) 1) :
    peterssonProduct (integral (Fin 2)) ρ b (heckeOperator ρ T F).val G.val =
      peterssonProduct (integral (Fin 2)) ρ b F.val (heckeOperator ρ T G).val := by
  conv_rhs => rw [← heckeAdjointCoset_eq_self T]
  exact setIntegral_peterssonIntegrand_heckeOperator
    (fun β _ hf ↦ hf.gspSlash_of_isHolomorphicRep β hρ) hb hadm T hF hG
    (isFundamentalDomain_fundamentalDomain (isArithmetic_integral (Fin 2)))

variable [FiniteDimensional ℂ V] in
/-- **The Petersson inner product** on a space `E` of cusp forms on `Sp(4, ℤ)`, for an admissible
positive definite Hermitian form: `inner F G = ⟨G, F⟩`, which is conjugate linear in `F`, as in
Mathlib. -/
noncomputable abbrev peterssonCore (hb : IsModerateForm ρ b) (hadm : IsAdmissibleForm ρ b)
    (hsymm : ∀ v w, conj (b v w) = b w v) (hpos : ∀ v, v ≠ 0 → 0 < b v v)
    (hE : E ≤ cuspForms ρ (integral (Fin 2)) 1) : InnerProductSpace.Core ℂ E where
  inner F G := peterssonProduct (integral (Fin 2)) ρ b G F
  conj_inner_symm F G := conj_peterssonProduct _ hadm hsymm
  re_inner_nonneg F := by
    rw [peterssonProduct, ← integral_re ((isPeterssonDefinite_cuspForms hb hadm hpos).integrableOn
      _ _ (hE F.2) (hE F.2))]
    refine integral_nonneg fun τ ↦ ?_
    by_cases h : F.val τ = 0
    · simp [peterssonIntegrand_apply, h]
    · exact (Complex.nonneg_iff.mp (peterssonForm_pos b hadm hpos τ h).le).1
  add_left F F' G := (peterssonRight fun g hg ↦ (isPeterssonDefinite_cuspForms hb hadm
    hpos).integrableOn _ g (hE G.2) hg).map_add ⟨_, hE F.2⟩ ⟨_, hE F'.2⟩
  smul_left F G c := (peterssonRight fun g hg ↦ (isPeterssonDefinite_cuspForms hb hadm
    hpos).integrableOn _ g (hE G.2) hg).map_smulₛₗ c ⟨_, hE F.2⟩
  definite F h :=
    Subtype.ext <| (isPeterssonDefinite_cuspForms hb hadm hpos).eq_zero _ (hE F.2) h

variable [FiniteDimensional ℂ V] in
/-- **A Hecke-stable space of cusp forms has an orthogonal basis of eigenforms** (LMFDB
`mf.siegel.hecke_operator`): if a family of Hecke operators of `Sp(4, ℤ)` preserves a space `E` of
cusp forms on `Sp(4, ℤ)`, of a holomorphic weight `ρ` with an admissible positive definite Hermitian
form, then `E` has a basis of common eigenvectors that is orthogonal for the Petersson product. -/
lemma exists_basis_heckeOperator_eq_smul (hρ : IsHolomorphicRep ρ) (hb : IsModerateForm ρ b)
    (hadm : IsAdmissibleForm ρ b) (hsymm : ∀ v w, conj (b v w) = b w v)
    (hpos : ∀ v, v ≠ 0 → 0 < b v v) (hE : E ≤ cuspForms ρ (integral (Fin 2)) 1)
    (hD : ∀ i F (hF : F ∈ E),
      (heckeOperator ρ (D i) ⟨F, cuspForms_le_slashInvariants (hE hF)⟩).val ∈ E) :
    ∃ v : Basis (Fin (finrank ℂ E)) ℂ E,
      (∀ i j, ∃ c : ℂ, heckeOperator ρ (D i) ⟨v j, cuspForms_le_slashInvariants (hE (v j).2)⟩ =
        c • ⟨v j, cuspForms_le_slashInvariants (hE (v j).2)⟩) ∧
          Pairwise fun i j ↦ peterssonProduct (integral (Fin 2)) ρ b (v i) (v j) = 0 := by
  have : FiniteDimensional ℂ (modularForms ρ (integral (Fin 2)) 1) :=
    finiteDimensional_modularForms (Fintype.card_fin 2).ge hρ (isArithmetic_integral (Fin 2))
  have : FiniteDimensional ℂ E :=
    Submodule.finiteDimensional_of_le (hE.trans (cuspForms_le_modularForms _ _ _))
  let core : InnerProductSpace.Core ℂ E := peterssonCore hb hadm hsymm hpos hE
  let _ : NormedAddCommGroup E := core.toNormedAddCommGroup
  let _ : InnerProductSpace ℂ E := InnerProductSpace.ofCore core.toCore
  let L : E →ₗ[ℂ] slashInvariants ρ := Submodule.inclusion (hE.trans cuspForms_le_slashInvariants)
  let T (i : ι) : E →ₗ[ℂ] E := ((slashInvariants ρ).subtype ∘ₗ heckeOperator ρ (D i) ∘ₗ
    L).codRestrict E fun F ↦ hD i F F.2
  have hT (i : ι) : (T i).IsSymmetric := fun F G ↦ (peterssonProduct_heckeOperator_left hρ hb hadm
    (D i) (F := L G) (G := L F) (cuspForms_le_modularForms _ _ _ (hE G.2)) (hE F.2)).symm
  have hC (i j : ι) : Commute (T i) (T j) := LinearMap.ext fun F ↦ Subtype.ext
    (congrArg Subtype.val (LinearMap.congr_fun (commute_heckeOperator ρ (D i) (D j)).eq (L F)) :)
  rcases LinearMap.IsSymmetric.exists_orthonormalBasis_apply_eq_smul_of_pairwise_commute hT
    (fun i j _ ↦ hC i j) (Fintype.card_fin _) with ⟨v, c, hv⟩
  refine ⟨v.toBasis, ?_, ?_⟩ <;> simp only [v.coe_toBasis]
  · exact fun i j ↦ ⟨c i j, Subtype.ext (congrArg Subtype.val (hv i j) :)⟩
  · exact fun i j hij ↦ v.orthonormal.2 hij.symm

variable [FiniteDimensional ℂ V] in
/-- **The Siegel cusp forms on `Sp(4, ℤ)` have an orthogonal basis of Hecke eigenforms** (LMFDB
`mf.siegel.hecke_operator`), for every holomorphic weight `ρ` with an admissible positive definite
Hermitian form. -/
lemma exists_basis_isHeckeEigenform (hρ : IsHolomorphicRep ρ) (hb : IsModerateForm ρ b)
    (hadm : IsAdmissibleForm ρ b) (hsymm : ∀ v w, conj (b v w) = b w v)
    (hpos : ∀ v, v ≠ 0 → 0 < b v v) :
    ∃ v : Basis (Fin (finrank ℂ (cuspForms ρ (integral (Fin 2)) 1))) ℂ
      (cuspForms ρ (integral (Fin 2)) 1),
        (∀ i, IsHeckeEigenform ρ ⟨v i, cuspForms_le_slashInvariants (v i).2⟩) ∧
          Pairwise fun i j ↦ peterssonProduct (integral (Fin 2)) ρ b (v i) (v j) = 0 := by
  rcases exists_basis_heckeOperator_eq_smul (D := id) hρ hb hadm hsymm hpos le_rfl fun T F hF ↦
    heckeOperator_mem_cuspForms hρ T hF with ⟨v, hv, ho⟩
  exact ⟨v, fun i ↦ ⟨(v i).2.1.1, fun h ↦ v.ne_zero i (Subtype.ext (congrArg Subtype.val h :)),
    fun T ↦ hv T i⟩, ho⟩

variable (k) in
/-- **`S_{k,j}(Sp(4, ℤ))` has an orthogonal basis of Hecke eigenforms** (LMFDB
`mf.siegel.hecke_operator`), for the Petersson product of the weight `ρ_{k,j} = det^k ⊗ Sym^j`. -/
lemma exists_basis_isHeckeEigenform_rhoKJ (j : ℕ) :
    ∃ v : Basis (Fin (finrank ℂ (cuspFormsKJ k j (integral (Fin 2))))) ℂ
      (cuspFormsKJ k j (integral (Fin 2))),
        (∀ i, IsHeckeEigenform (rhoKJ k j) ⟨v i, cuspForms_le_slashInvariants (v i).2⟩) ∧
          Pairwise fun i j' ↦ peterssonProduct (integral (Fin 2)) (rhoKJ k j) (symHermitianForm j)
            (v i) (v j') = 0 :=
  exists_basis_isHeckeEigenform (isHolomorphicRep_of_isRationalRep (isRationalRep_rhoKJ k j))
    (isModerateForm_rhoKJ k (symHermitianForm j)) (isAdmissibleForm_symHermitianForm k)
    conj_symHermitianForm fun _ ↦ symHermitianForm_pos

private lemma conj_flip_innerₛₗ (v w : ℂ) : conj ((innerₛₗ ℂ).flip v w) = (innerₛₗ ℂ).flip w v := by
  simp [mul_comm]

private lemma flip_innerₛₗ_pos (v : ℂ) (hv : v ≠ 0) : 0 < (innerₛₗ ℂ).flip v v := by
  rw [LinearMap.flip_apply, innerₛₗ_apply_apply, RCLike.inner_apply, Complex.mul_conj,
    Complex.zero_lt_real]
  exact Complex.normSq_pos.mpr hv

/-- **A Hecke-stable space of cusp forms of weight `k` on `Sp(4, ℤ)` has an orthogonal basis of
eigenforms** (LMFDB `mf.siegel.hecke_operator`), for the Petersson product of `v w̄`. -/
lemma exists_basis_heckeOperator_detPowerRep_eq_smul
    {M : Submodule ℂ (SiegelUpperHalfSpace (Fin 2) → ℂ)}
    (hM : M ≤ cuspForms (TauCeti.detPowerRep ℂ 2 k) (integral (Fin 2)) 1) (hD : ∀ i F (hF : F ∈ M),
      (heckeOperator (TauCeti.detPowerRep ℂ 2 k) (D i)
        ⟨F, cuspForms_le_slashInvariants (hM hF)⟩).val ∈ M) : ∃ v : Basis (Fin (finrank ℂ M)) ℂ M,
    (∀ i j, ∃ c : ℂ, heckeOperator (TauCeti.detPowerRep ℂ 2 k) (D i)
      ⟨v j, cuspForms_le_slashInvariants (hM (v j).2)⟩ =
        c • ⟨v j, cuspForms_le_slashInvariants (hM (v j).2)⟩) ∧
      Pairwise fun i j ↦ peterssonProduct (integral (Fin 2)) (TauCeti.detPowerRep ℂ 2 k)
        (innerₛₗ ℂ).flip (v i) (v j) = 0 :=
  exists_basis_heckeOperator_eq_smul
    (isHolomorphicRep_of_isRationalRep (TauCeti.isRationalRep_detPowerRep k))
    isModerateForm_detPowerRep (isAdmissibleForm_detPowerRep k) conj_flip_innerₛₗ flip_innerₛₗ_pos
    hM hD

variable (k) in
/-- **`S_k(Sp(4, ℤ))` has an orthogonal basis of Hecke eigenforms** (LMFDB
`mf.siegel.hecke_operator`), for the Petersson product of `v w̄`. -/
lemma exists_basis_isHeckeEigenform_detPowerRep :
    ∃ v : Basis (Fin (finrank ℂ (cuspForms (TauCeti.detPowerRep ℂ 2 k) (integral (Fin 2)) 1))) ℂ
      (cuspForms (TauCeti.detPowerRep ℂ 2 k) (integral (Fin 2)) 1),
        (∀ i, IsHeckeEigenform (TauCeti.detPowerRep ℂ 2 k)
          ⟨v i, cuspForms_le_slashInvariants (v i).2⟩) ∧
            Pairwise fun i j ↦ peterssonProduct (integral (Fin 2)) (TauCeti.detPowerRep ℂ 2 k)
              (innerₛₗ ℂ).flip (v i) (v j) = 0 :=
  exists_basis_isHeckeEigenform
    (isHolomorphicRep_of_isRationalRep (TauCeti.isRationalRep_detPowerRep k))
    isModerateForm_detPowerRep (isAdmissibleForm_detPowerRep k) conj_flip_innerₛₗ flip_innerₛₗ_pos

end SiegelUpperHalfSpace
