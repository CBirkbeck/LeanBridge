import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Jacobi.ShimuraCorrespondence
import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Siegel.HeckeEigenbasis

/-!
# The Maass lift of a Hecke eigenform is a Saito–Kurokawa lift

Let `φ ≠ 0` be a Jacobi cusp form of weight `k + 1` and index `1`, and suppose that its Maass lift
`F = Vφ`, a Siegel cusp form of degree `2` and weight `k + 1`, is an eigenform of the Hecke operator
`T(p)` for every prime `p`. This file proves that `F` is a Saito–Kurokawa lift
(`SiegelUpperHalfSpace.IsSaitoKurokawaLift`) of exactly one normalised Hecke eigenform
`f ∈ S_{2k}(SL(2, ℤ))`, with `a_p(f) = λ_p - p^k - p^{k-1}` for the eigenvalue `λ_p` of `T(p)` on
`F`. This is the converse of `SiegelUpperHalfSpace.heckeOperator_Tp_maassLift`, by which every
Saito–Kurokawa lift is an eigenform of the `T(p)`.

* The eigenvalues of `F` are read on the coefficients of `φ`
  (`SiegelUpperHalfSpace.jacobiHeckeCoeff_eq_of_heckeOperator_Tp`).
* The eigenform `f` is found through the Shimura lift of the cusp form of weight `k + 1/2` attached
  to `φ` (`ModularForm.exists_newform_coeff_prime_eq`).
* Kohnen's condition on `φ` and `f`, that the `D`-th Shimura lift of `φ` is `c(|D|) f`, follows from
  the equality of the eigenvalues (`ModularForm.jacobiShimuraCoeff_eq_of_jacobiHeckeCoeff`).

That every `f` with `k` odd has a Saito–Kurokawa lift is not proved here.

## Main results

* `SiegelUpperHalfSpace.IsSaitoKurokawaLift.heckeOperator_Tp`: a Saito–Kurokawa lift of `f` is an
  eigenform of `T(p)` with the eigenvalue `a_p(f) + p^{k-1} + p^k`.
* `SiegelUpperHalfSpace.IsSaitoKurokawaLift.coeff_prime_eq`: the `a_p(f)` from the eigenvalues.
* `SiegelUpperHalfSpace.IsSaitoKurokawaLift.newform_unique`: a Siegel modular form is a
  Saito–Kurokawa lift of at most one `f`.
* `SiegelUpperHalfSpace.existsUnique_isSaitoKurokawaLift`: the Maass lift of a nonzero Jacobi cusp
  form is a Saito–Kurokawa lift of exactly one `f` if it is an eigenform of every `T(p)`.
* `SiegelUpperHalfSpace.existsUnique_isSaitoKurokawaLift_of_cuspForms_le_span`: the Maass lift of a
  nonzero Jacobi cusp form is a Saito–Kurokawa lift if it spans the space of cusp forms.

## References

* M. Eichler and D. Zagier, *The theory of Jacobi forms*, Birkhäuser, 1985, §6.
* W. Kohnen, *Modular forms of half-integral weight on `Γ₀(4)`*, Math. Ann. 248 (1980), 249–266.
-/

open HeckeRing GL2 ModularForm TauCeti UpperHalfPlane

namespace SiegelUpperHalfSpace

local notation "Γ₂" => heckeGamma (Fin 2)

variable {k : ℤ} {φ : ℍ × ℂ → ℂ} {F : SiegelUpperHalfSpace (Fin 2) → ℂ} {f g : Newform 1 (2 * k)}

/-- **The Hecke operators at `p` act on the Maass lifts**: the Maass lift of `φ ∈ J_{k,1}` is
invariant of weight `k` under `Sp(4, ℤ)`, by the theorem of Maass. -/
lemma maassLift_mem_slashInvariantsOf (p : ℕ) (hφ : φ ∈ jacobiFormSpace k 1) :
    maassLift k φ ∈ slashInvariantsOf (TauCeti.detPowerRep ℂ 2 k) (heckeMonoidAt (Fin 2) p) Γ₂ :=
  fun γ hγ ↦ ((mem_modularForms_iff_slashInvariants _ _).mp
    (maassLiftTheorem.mem_modularForms k φ hφ)).2 γ hγ

/-- **A Saito–Kurokawa lift is not zero.** -/
lemma IsSaitoKurokawaLift.ne_zero (h : IsSaitoKurokawaLift k f F) : F ≠ 0 := by
  rcases h with ⟨φ, hφ, h₀, -, rfl⟩
  exact maassLift_ne_zero hφ h₀

/-- **A Saito–Kurokawa lift is an eigenform of `T(p)`** (LMFDB `mf.siegel.lift.saito_kurokawa`):
`F ∣ T(p) = (a_p(f) + p^{k-1} + p^k) F` for a Saito–Kurokawa lift `F` of `f`. -/
lemma IsSaitoKurokawaLift.heckeOperator_Tp {p : ℕ} [Fact p.Prime] (h : IsSaitoKurokawaLift k f F)
    (hF : F ∈ slashInvariantsOf (TauCeti.detPowerRep ℂ 2 (k + 1)) (heckeMonoidAt (Fin 2) p) Γ₂) :
    heckeOperator (TauCeti.detPowerRep ℂ 2 (k + 1)) (heckeCosetDiag p 0 0 1) ⟨F, hF⟩ =
      ((qExpansion 1 f.toCuspForm).coeff p + (p : ℂ) ^ (k - 1) + (p : ℂ) ^ k) • ⟨F, hF⟩ := by
  rcases h with ⟨φ, hφ, -, hK, rfl⟩
  exact heckeOperator_Tp_maassLift hφ hK hF

/-- **The eigenvalues of `f` from those of a Saito–Kurokawa lift** (LMFDB
`mf.siegel.lift.saito_kurokawa`): if `F` is a Saito–Kurokawa lift of `f` and `F ∣ T(p) = a F`, then
`a_p(f) = a - p^k - p^{k-1}`. -/
lemma IsSaitoKurokawaLift.coeff_prime_eq {p : ℕ} [Fact p.Prime] (h : IsSaitoKurokawaLift k f F)
    {hF : F ∈ slashInvariantsOf (TauCeti.detPowerRep ℂ 2 (k + 1)) (heckeMonoidAt (Fin 2) p) Γ₂}
    {a : ℂ} (ha : heckeOperator (TauCeti.detPowerRep ℂ 2 (k + 1)) (heckeCosetDiag p 0 0 1) ⟨F, hF⟩ =
      a • ⟨F, hF⟩) : (qExpansion 1 f.toCuspForm).coeff p = a - (p : ℂ) ^ k - (p : ℂ) ^ (k - 1) := by
  have hF₀ : (⟨F, hF⟩ : slashInvariantsOf (TauCeti.detPowerRep ℂ 2 (k + 1))
      (heckeMonoidAt (Fin 2) p) Γ₂) ≠ 0 := fun h₀ ↦ h.ne_zero (congrArg Subtype.val h₀)
  linear_combination smul_left_injective ℂ hF₀ ((h.heckeOperator_Tp hF).symm.trans ha)

/-- **A Siegel modular form is a Saito–Kurokawa lift of at most one eigenform** (LMFDB
`mf.siegel.lift.saito_kurokawa`): the eigenvalues of `F` determine the `a_p(f)`, and the `a_p(f)`
determine `f`, by multiplicity one. -/
lemma IsSaitoKurokawaLift.newform_unique (hf : IsSaitoKurokawaLift k f F)
    (hg : IsSaitoKurokawaLift k g F) : f = g := by
  refine Newform.eq_of_forall_prime_eigenvalue_eq (Subsingleton.elim _ _) fun p hp hp₁ ↦ ?_
  have : Fact p.Prime := ⟨hp⟩
  have h : (qExpansion 1 f.toCuspForm).coeff p = (qExpansion 1 g.toCuspForm).coeff p := by
    linear_combination
      hf.coeff_prime_eq (p := p) (hg.heckeOperator_Tp fun γ hγ ↦ hf.mem_slashInvariants γ hγ)
  rwa [← f.qExpansion_coeff_eq_eigenvalue ⟨p, hp.pos⟩ hp₁,
    ← g.qExpansion_coeff_eq_eigenvalue ⟨p, hp.pos⟩ hp₁]

/-- **The Maass lift of a Hecke eigenform is a Saito–Kurokawa lift** (LMFDB
`mf.siegel.lift.saito_kurokawa`; Eichler and Zagier, §6, Kohnen): if `φ ≠ 0` in `J_{k+1,1}^cusp` and
the Maass lift `Vφ` is an eigenform of the Hecke operator `T(p)` of `Sp(4, ℤ)` for every prime `p`,
then `Vφ` is a Saito–Kurokawa lift of exactly one normalised Hecke eigenform
`f ∈ S_{2k}(SL(2, ℤ))`. Its coefficients are `a_p(f) = λ_p - p^k - p^{k-1}` for the eigenvalues
`λ_p` of the `T(p)`, by `SiegelUpperHalfSpace.IsSaitoKurokawaLift.coeff_prime_eq`. -/
lemma existsUnique_isSaitoKurokawaLift (hφ : φ ∈ jacobiCuspFormSpace (k + 1) 1) (h₀ : φ ≠ 0)
    (h : ∀ (p : ℕ) [Fact p.Prime], ∃ a : ℂ,
      heckeOperator (TauCeti.detPowerRep ℂ 2 (k + 1)) (heckeCosetDiag p 0 0 1)
        ⟨_, maassLift_mem_slashInvariantsOf p hφ.1⟩ =
          a • ⟨_, maassLift_mem_slashInvariantsOf p hφ.1⟩) :
    ∃! f : Newform 1 (2 * k), IsSaitoKurokawaLift k f (maassLift (k + 1) φ) := by
  have h' (p : ℕ) : ∃ c : ℂ, ∀ [Fact p.Prime] (N : ℕ), 0 < N → (N % 4 = 0 ∨ N % 4 = 3) →
      jacobiHeckeCoeff p k φ N = c * jacobiDiscrCoeff φ N := by
    by_cases hp : p.Prime
    · have : Fact p.Prime := ⟨hp⟩
      rcases h p with ⟨a, ha⟩
      exact ⟨_, fun N hN hN₄ ↦ jacobiHeckeCoeff_eq_of_heckeOperator_Tp hφ ha hN hN₄⟩
    · exact ⟨0, fun {hp'} ↦ absurd hp'.out hp⟩
  choose e he using h'
  rcases exists_newform_coeff_prime_eq hφ h₀ (fun p _ N hN hN₄ ↦ he p N hN hN₄) with ⟨f, hf⟩
  have hF : IsSaitoKurokawaLift k f (maassLift (k + 1) φ) :=
    ⟨φ, hφ, h₀, fun D hD hD₀ n hn ↦ jacobiShimuraCoeff_eq_of_jacobiHeckeCoeff
      (fun p hp N hN hN₄ ↦ by rw [hf p hp.out, he p N hN hN₄]) hD hD₀ hn, rfl⟩
  exact ⟨f, hF, fun g hg ↦ hg.newform_unique hF⟩

/-- **A Maass lift that spans `S_{k+1}(Sp(4, ℤ))` is a Saito–Kurokawa lift** (LMFDB
`mf.siegel.lift.saito_kurokawa`): if `φ ≠ 0` in `J_{k+1,1}^cusp` and every Siegel cusp form of
weight `k + 1` on `Sp(4, ℤ)` is a multiple of `Vφ`, then `Vφ` is an eigenform of the Hecke
operators, which preserve cusp forms, and so a Saito–Kurokawa lift of exactly one normalised Hecke
eigenform `f ∈ S_{2k}(SL(2, ℤ))`. -/
lemma existsUnique_isSaitoKurokawaLift_of_cuspForms_le_span (hφ : φ ∈ jacobiCuspFormSpace (k + 1) 1)
    (h₀ : φ ≠ 0) (h : cuspForms (TauCeti.detPowerRep ℂ 2 (k + 1)) (SymplecticGroup.integral (Fin 2))
      1 ≤ Submodule.span ℂ {maassLift (k + 1) φ}) :
    ∃! f : Newform 1 (2 * k), IsSaitoKurokawaLift k f (maassLift (k + 1) φ) := by
  refine existsUnique_isSaitoKurokawaLift hφ h₀ fun p _ ↦ ?_
  rcases Submodule.mem_span_singleton.mp (h (heckeOperator_mem_cuspForms
    (isHolomorphicRep_of_isRationalRep (TauCeti.isRationalRep_detPowerRep (k + 1)))
    (heckeCosetDiag p 0 0 1) (F := ⟨_, maassLift_mem_slashInvariantsOf p hφ.1⟩)
    (maassLiftTheorem.mem_cuspForms (k + 1) φ hφ))) with ⟨a, ha⟩
  exact ⟨a, Subtype.ext ha.symm⟩

end SiegelUpperHalfSpace
