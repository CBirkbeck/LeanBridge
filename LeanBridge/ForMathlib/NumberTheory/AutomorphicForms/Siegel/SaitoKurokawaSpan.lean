import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Siegel.MaassSpaceHecke
import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Siegel.SaitoKurokawaExistence
import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Siegel.SatakeEigenform

/-!
# The Saito–Kurokawa lifts span the cuspidal Maass space

The cuspidal Maass space of weight `k + 1` (`SiegelUpperHalfSpace.cuspidalMaassSpace`) consists of
the Maass lifts of the Jacobi cusp forms of weight `k + 1` and index `1`. This file proves that the
Saito–Kurokawa lifts of the normalised Hecke eigenforms `f ∈ S_{2k}(SL(2, ℤ))` are exactly the
eigenforms of the Hecke operators `T(p)`, for all primes `p`, in this space, and that they span it:
this is `SiegelUpperHalfSpace.SaitoKurokawaSpanTheorem`, the last sentence of the LMFDB knowl
`mf.siegel.lift.saito_kurokawa` for cusp forms.

* The `T(p)` preserve the cuspidal Maass space
  (`SiegelUpperHalfSpace.heckeOperator_Tp_mem_cuspidalMaassSpace`), commute and are self-adjoint for
  the Petersson product, so that it has an orthogonal basis of common eigenvectors
  (`SiegelUpperHalfSpace.exists_basis_heckeOperator_detPowerRep_eq_smul`).
* A common eigenvector in the cuspidal Maass space is a Saito–Kurokawa lift of exactly one `f`
  (`SiegelUpperHalfSpace.existsUnique_isSaitoKurokawaLift`).

So some `f` has a Saito–Kurokawa lift if there is a nonzero Jacobi cusp form of weight `k + 1` and
index `1`. That every `f` with `k` odd has one, and that its lifts are the multiples of one form, is
not proved here: this is the theorem of Kohnen, with Eichler and Zagier, by which
`S_{2k}(SL(2, ℤ))` and `J_{k+1,1}^cusp` are isomorphic as Hecke modules.

## Main results

* `SiegelUpperHalfSpace.existsUnique_isSaitoKurokawaLift_of_mem_cuspidalMaassSpace`,
  `SiegelUpperHalfSpace.exists_isSaitoKurokawaLift_iff`: the Saito–Kurokawa lifts are the
  eigenforms of the `T(p)` in the cuspidal Maass space.
* `SiegelUpperHalfSpace.exists_basis_isSaitoKurokawaLift`: the cuspidal Maass space has an
  orthogonal basis of Saito–Kurokawa lifts.
* `SiegelUpperHalfSpace.span_setOfPred_isSaitoKurokawaLift`,
  `SiegelUpperHalfSpace.saitoKurokawaSpanTheorem`: the Saito–Kurokawa lifts span the cuspidal Maass
  space.
* `SiegelUpperHalfSpace.existsUnique_isSaitoKurokawaLift_of_fourierJacobiCoeff_ne_zero`: a cusp form
  that spans `S_{k+1}(Sp(4, ℤ))` is a Saito–Kurokawa lift if its first Fourier–Jacobi coefficient is
  not zero.
* `SiegelUpperHalfSpace.exists_isSaitoKurokawaLift`: a nonzero Jacobi cusp form of weight `k + 1`
  and index `1` gives a Saito–Kurokawa lift.

## References

* M. Eichler and D. Zagier, *The theory of Jacobi forms*, Birkhäuser, 1985, §6.
* W. Kohnen, *Modular forms of half-integral weight on `Γ₀(4)`*, Math. Ann. 248 (1980), 249–266.
-/

open HeckeRing GL2 ModularForm Module TauCeti UpperHalfPlane

namespace SiegelUpperHalfSpace

local notation "Γ₂" => heckeGamma (Fin 2)

variable {k : ℤ} {φ : ℍ × ℂ → ℂ} {F : SiegelUpperHalfSpace (Fin 2) → ℂ}

/-- **A Hecke eigenform in the cuspidal Maass space is a Saito–Kurokawa lift** (LMFDB
`mf.siegel.lift.saito_kurokawa`): if `F ≠ 0` in the cuspidal Maass space of weight `k + 1` is an
eigenform of the Hecke operator `T(p)` of `Sp(4, ℤ)` for every prime `p`, then `F` is a
Saito–Kurokawa lift of exactly one normalised Hecke eigenform `f ∈ S_{2k}(SL(2, ℤ))`. -/
lemma existsUnique_isSaitoKurokawaLift_of_mem_cuspidalMaassSpace
    (hF : F ∈ slashInvariants (TauCeti.detPowerRep ℂ 2 (k + 1)))
    (h : F ∈ cuspidalMaassSpace (k + 1)) (h₀ : F ≠ 0) (hp : ∀ (p : ℕ) [Fact p.Prime], ∃ a : ℂ,
      (heckeOperator (TauCeti.detPowerRep ℂ 2 (k + 1)) (heckeCosetDiag p 0 0 1)
        ⟨F, fun γ hγ ↦ hF γ hγ⟩).val = a • F) :
    ∃! f : Newform 1 (2 * k), IsSaitoKurokawaLift k f F := by
  rcases h with ⟨φ, hφ, rfl⟩
  exact existsUnique_isSaitoKurokawaLift hφ (fun h ↦ h₀ (h ▸ maassLift_zero)) fun p _ ↦
    (hp p).imp fun a ha ↦ Subtype.ext ha

/-- **The Saito–Kurokawa lifts are the Hecke eigenforms in the cuspidal Maass space** (LMFDB
`mf.siegel.lift.saito_kurokawa`): `F` is a Saito–Kurokawa lift of some normalised Hecke eigenform
`f ∈ S_{2k}(SL(2, ℤ))` if and only if `F ≠ 0` is the Maass lift of a Jacobi cusp form of weight
`k + 1` and index `1` and an eigenform of the Hecke operator `T(p)` for every prime `p`. -/
lemma exists_isSaitoKurokawaLift_iff (hF : F ∈ slashInvariants (TauCeti.detPowerRep ℂ 2 (k + 1))) :
    (∃ f : Newform 1 (2 * k), IsSaitoKurokawaLift k f F) ↔ F ∈ cuspidalMaassSpace (k + 1) ∧ F ≠ 0 ∧
      ∀ (p : ℕ) [Fact p.Prime], ∃ a : ℂ, (heckeOperator (TauCeti.detPowerRep ℂ 2 (k + 1))
        (heckeCosetDiag p 0 0 1) ⟨F, fun γ hγ ↦ hF γ hγ⟩).val = a • F :=
  ⟨fun ⟨_, h⟩ ↦ ⟨h.mem_maassLift_image, h.ne_zero, fun _ _ ↦
    ⟨_, congrArg Subtype.val (h.heckeOperator_Tp fun γ hγ ↦ hF γ hγ)⟩⟩, fun ⟨h, h₀, hp⟩ ↦
      (existsUnique_isSaitoKurokawaLift_of_mem_cuspidalMaassSpace hF h h₀ hp).exists⟩

variable (k) in
/-- **The cuspidal Maass space has an orthogonal basis of Saito–Kurokawa lifts** (LMFDB
`mf.siegel.lift.saito_kurokawa`), for the Petersson product of `v w̄`: the Hecke operators `T(p)`
preserve it, commute and are self-adjoint, and a common eigenvector is a Saito–Kurokawa lift. -/
lemma exists_basis_isSaitoKurokawaLift :
    ∃ v : Basis (Fin (finrank ℂ (cuspidalMaassSpace (k + 1)))) ℂ (cuspidalMaassSpace (k + 1)),
      (∀ i, ∃ f : Newform 1 (2 * k), IsSaitoKurokawaLift k f (v i)) ∧
        Pairwise fun i j ↦ peterssonProduct (SymplecticGroup.integral (Fin 2))
          (TauCeti.detPowerRep ℂ 2 (k + 1)) (innerₛₗ ℂ).flip (v i) (v j) = 0 := by
  let D (p : {p : ℕ // Fact p.Prime}) : HeckeCoset (heckeMonoid (Fin 2)) Γ₂ Γ₂ :=
    have : Fact p.val.Prime := p.2
    .mk _ _ ⟨(heckeCosetDiag p.val 0 0 1).out,
      heckeMonoidAt_le_heckeMonoid p (heckeCosetDiag p.val 0 0 1).out.2⟩
  have hD (p : {p : ℕ // Fact p.Prime}) (F : SiegelUpperHalfSpace (Fin 2) → ℂ)
      (hF : F ∈ cuspidalMaassSpace (k + 1)) :
      (heckeOperator (TauCeti.detPowerRep ℂ 2 (k + 1)) (D p) ⟨F, cuspForms_le_slashInvariants
        (cuspidalMaassSpace_le_cuspForms hF)⟩).val ∈ cuspidalMaassSpace (k + 1) := by
    have : Fact p.val.Prime := p.2
    rw [← heckeOperator_heckeMonoidAt_eq]
    exact heckeOperator_Tp_mem_cuspidalMaassSpace _ hF
  rcases exists_basis_heckeOperator_detPowerRep_eq_smul cuspidalMaassSpace_le_cuspForms hD with
    ⟨v, hv, ho⟩
  refine ⟨v, fun i ↦ (existsUnique_isSaitoKurokawaLift_of_mem_cuspidalMaassSpace
    (cuspForms_le_slashInvariants (cuspidalMaassSpace_le_cuspForms (v i).2)) (v i).2
      (fun h ↦ v.ne_zero i (Subtype.ext h)) fun p hp ↦ ?_).exists, ho⟩
  rcases hv ⟨p, hp⟩ i with ⟨a, ha⟩
  exact ⟨a, (heckeOperator_heckeMonoidAt_eq _ _ _).trans (congrArg Subtype.val ha)⟩

/-- **The Saito–Kurokawa lifts span the cuspidal Maass space** (LMFDB
`mf.siegel.lift.saito_kurokawa`), the span being that of the Saito–Kurokawa lifts of all normalised
Hecke eigenforms in `S_{2k}(SL(2, ℤ))`. -/
lemma span_setOfPred_isSaitoKurokawaLift :
    Submodule.span ℂ {F | ∃ f : Newform 1 (2 * k), IsSaitoKurokawaLift k f F} =
      cuspidalMaassSpace (k + 1) := by
  refine le_antisymm (Submodule.span_le.mpr ?_) fun F hF ↦ ?_
  · rintro F ⟨f, hf⟩
    exact hf.mem_maassLift_image
  · rcases exists_basis_isSaitoKurokawaLift k with ⟨v, hv, -⟩
    have h : ∑ i, v.repr ⟨F, hF⟩ i • (v i).val = F := by
      simpa only [map_sum, map_smul, Submodule.subtype_apply] using
        congrArg (cuspidalMaassSpace (k + 1)).subtype (v.sum_repr ⟨F, hF⟩)
    exact h ▸ Submodule.sum_smul_mem _ _ fun i _ ↦ Submodule.subset_span (hv i)

/-- **The Saito–Kurokawa lifts span the same space as the Maass lifts of Jacobi cusp forms** (LMFDB
`mf.siegel.lift.saito_kurokawa`): the statement `SiegelUpperHalfSpace.SaitoKurokawaSpanTheorem`. The
knowl says "all Maass lifts", which is false as written: these include the Maass lift of the Jacobi
Eisenstein series, which is not a cusp form. -/
lemma saitoKurokawaSpanTheorem : SaitoKurokawaSpanTheorem :=
  fun k ↦ span_setOfPred_isSaitoKurokawaLift.trans (cuspidalMaassSpace (k + 1)).span_eq.symm

/-- **A cusp form that spans `S_{k+1}(Sp(4, ℤ))` is a Saito–Kurokawa lift** (LMFDB
`mf.siegel.lift.saito_kurokawa`) if its first Fourier–Jacobi coefficient `φ₁` is not zero: the Maass
lift of `φ₁` is a nonzero multiple of `F`, and `F` is an eigenform of the Hecke operators, which
preserve cusp forms. -/
lemma existsUnique_isSaitoKurokawaLift_of_fourierJacobiCoeff_ne_zero
    (hF : F ∈ cuspForms (TauCeti.detPowerRep ℂ 2 (k + 1)) (SymplecticGroup.integral (Fin 2)) 1)
    (h : cuspForms (TauCeti.detPowerRep ℂ 2 (k + 1)) (SymplecticGroup.integral (Fin 2)) 1 ≤
      Submodule.span ℂ {F}) (h₁ : fourierJacobiCoeff F 1 ≠ 0) :
    ∃! f : Newform 1 (2 * k), IsSaitoKurokawaLift k f F := by
  have hφ : fourierJacobiCoeff F 1 ∈ jacobiCuspFormSpace (k + 1) 1 :=
    fourierJacobiCoeff_mem_jacobiCuspFormSpace hF
  rcases Submodule.mem_span_singleton.mp (h (cuspidalMaassSpace_le_cuspForms ⟨_, hφ, rfl⟩)) with
    ⟨c, hc⟩
  have h₀ : c • F ≠ 0 := hc.trans_ne (maassLift_ne_zero hφ h₁)
  refine existsUnique_isSaitoKurokawaLift_of_mem_cuspidalMaassSpace
    (cuspForms_le_slashInvariants hF) ?_ (right_ne_zero_of_smul h₀) fun p _ ↦ ?_
  · exact (Submodule.smul_mem_iff _ (left_ne_zero_of_smul h₀)).mp (hc ▸ ⟨_, hφ, rfl⟩)
  · exact (Submodule.mem_span_singleton.mp (h (heckeOperator_mem_cuspForms
      (isHolomorphicRep_of_isRationalRep (TauCeti.isRationalRep_detPowerRep (k + 1)))
        (heckeCosetDiag p 0 0 1) (F := ⟨F, _⟩) hF))).imp fun a ha ↦ ha.symm

/-- **A nonzero Jacobi cusp form gives a Saito–Kurokawa lift** (LMFDB
`mf.siegel.lift.saito_kurokawa`): if `J_{k+1,1}^cusp ≠ 0`, then some normalised Hecke eigenform
`f ∈ S_{2k}(SL(2, ℤ))` has a Saito–Kurokawa lift. If `S_{2k}(SL(2, ℤ))` has only one normalised
Hecke eigenform, this is it. -/
lemma exists_isSaitoKurokawaLift (hφ : φ ∈ jacobiCuspFormSpace (k + 1) 1) (h₀ : φ ≠ 0) :
    ∃ f : Newform 1 (2 * k), ∃ F, IsSaitoKurokawaLift k f F := by
  rcases exists_basis_isSaitoKurokawaLift k with ⟨v, hv, -⟩
  have : Nontrivial (cuspidalMaassSpace (k + 1)) :=
    ⟨⟨_, φ, hφ, rfl⟩, 0, fun h ↦ maassLift_ne_zero hφ h₀ (congrArg Subtype.val h)⟩
  rcases v.index_nonempty with ⟨i⟩
  exact (hv i).imp fun f hf ↦ ⟨_, hf⟩

end SiegelUpperHalfSpace
