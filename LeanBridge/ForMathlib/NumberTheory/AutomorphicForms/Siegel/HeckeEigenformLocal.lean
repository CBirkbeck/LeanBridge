import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Siegel.HeckeFactorization
import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Siegel.SatakeEigenform

/-!
# Hecke eigenforms of `Sp(2g, ℤ)`, prime by prime

Let `F` be an `Sp(2g, ℤ)`-invariant function of weight `ρ` on the Siegel upper half-space `ℋ_g`. A
double coset `ΓxΓ` of `Γ = Sp(2g, ℤ)` in the semigroup `S = GSp(2g, ℚ)⁺ ∩ M(2g, ℤ)` is the product
of double cosets whose multipliers are powers of different primes, and the Hecke operator of a
product of double cosets with coprime multipliers is the product of their Hecke operators. So `F` is
an eigenvector of all Hecke operators as soon as it is an eigenvector of those of the local Hecke
algebras `𝓗_p`. With Satake's theorem, the Hecke eigenforms are the holomorphic functions `F` that
have Satake parameters at every prime.

## Main results

* `SiegelUpperHalfSpace.heckeOperator_mk_mul_of_coprime`: Hecke operators of coprime multipliers.
* `SiegelUpperHalfSpace.exists_heckeOperator_eq_smul_of_forall_prime`: an eigenvector of the local
  Hecke algebras is an eigenvector of every Hecke operator.
* `SiegelUpperHalfSpace.isHeckeEigenform_iff_forall_isSatakeParameter`: a holomorphic
  `Sp(2g, ℤ)`-invariant function is a Hecke eigenform if and only if it has Satake parameters at
  every prime.

## References

* A. N. Andrianov, *Quadratic forms and Hecke operators*, Grundlehren 286 (1987), §3.3.
-/

open HeckeCosetModule

variable {n : ℕ} [NeZero n] {V : Type*} [AddCommGroup V] [Module ℂ V]
  {ρ : Representation ℂ (GL (Fin n) ℂ) V} {F : SiegelUpperHalfSpace (Fin n) → V}

namespace SiegelUpperHalfSpace

local notation "Γₙ" => heckeGamma (Fin n)

/-- **Hecke operators of coprime multipliers** (LMFDB `mf.siegel.hecke_operator`): if `α` and `β` in
`S = GSp(2g, ℚ)⁺ ∩ M(2g, ℤ)` have coprime multipliers, then `F ∣ ΓαβΓ = (F ∣ ΓαΓ) ∣ ΓβΓ`. -/
lemma heckeOperator_mk_mul_of_coprime {α β : heckeMonoid (Fin n)} {r s : ℕ}
    (hα : HasMultiplier α.val r) (hβ : HasMultiplier β.val s) (h : r.Coprime s) :
    heckeOperator ρ (.mk Γₙ Γₙ (α * β)) =
      heckeOperator ρ (.mk Γₙ Γₙ β) * heckeOperator ρ (.mk Γₙ Γₙ α) := by
  have h₁ (T : HeckeCoset (heckeMonoid (Fin n)) Γₙ Γₙ) :
      heckeOperator ρ T = heckeAlgebraAction ρ (single ℂ T 1) := by
    rw [heckeAlgebraAction_single, one_smul]
  rw [h₁, h₁, h₁, ← single_mul_single_of_coprime ℂ hα hβ h, heckeAlgebraActionOf_mul]

/-- **An eigenvector of the local Hecke algebras is an eigenvector of every Hecke operator** (LMFDB
`mf.siegel.hecke_operator`): if an `Sp(2g, ℤ)`-invariant function `F` is an eigenvector of the
double cosets of `𝓗_p` for every prime `p`, then it is one of every double coset `ΓxΓ`, `x ∈ S`, by
the factorisation of `ΓxΓ` into double cosets whose multipliers are prime powers. -/
lemma exists_heckeOperator_eq_smul_of_forall_prime (hF : F ∈ slashInvariants ρ)
    (h : ∀ (p : ℕ) [Fact p.Prime] (D : HeckeCoset (heckeMonoidAt (Fin n) p) Γₙ Γₙ), ∃ c : ℂ,
      heckeOperator ρ D ⟨F, fun γ hγ ↦ hF γ hγ⟩ = c • ⟨F, fun γ hγ ↦ hF γ hγ⟩)
    (T : HeckeCoset (heckeMonoid (Fin n)) Γₙ Γₙ) :
    ∃ c : ℂ, heckeOperator ρ T ⟨F, hF⟩ = c • ⟨F, hF⟩ := by
  have hr (r : ℕ) : ∀ x : heckeMonoid (Fin n), HasMultiplier x.val r → ∃ c : ℂ,
      heckeOperator ρ (.mk Γₙ Γₙ x) ⟨F, hF⟩ = c • ⟨F, hF⟩ := by
    induction r using Nat.recOnPrimeCoprime with
    | zero => exact fun _ hx ↦ absurd hx.pos (lt_irrefl 0)
    | prime_pow p k hp =>
      intro x hx
      have : Fact p.Prime := ⟨hp⟩
      let y : heckeMonoidAt (Fin n) p := ⟨x, (mem_heckeMonoidAt_iff hp).mpr ⟨k, hx⟩⟩
      let D : HeckeCoset (heckeMonoidAt (Fin n) p) Γₙ Γₙ := .mk Γₙ Γₙ y
      have hD : HeckeCoset.mk Γₙ Γₙ (⟨D.out, heckeMonoidAt_le_heckeMonoid p D.out.2⟩ :
          heckeMonoid (Fin n)) = .mk Γₙ Γₙ x :=
        HeckeCoset.mk_eq_mk_of_mem (HeckeCoset.rep_mk_mem_doubleCoset y)
      refine (h p D).imp fun c hc ↦ Subtype.ext ?_
      rw [← hD, ← heckeOperator_heckeMonoidAt_eq p hF D, hc]
      rfl
    | coprime a b _ _ hab ha hb =>
      intro x hx
      rcases hx.exists_mul_eq hab with ⟨y, z, hy, hz, hyz⟩
      rcases ha ⟨y, hy.mem_heckeMonoid⟩ hy with ⟨c, hc⟩
      rcases hb ⟨z, hz.mem_heckeMonoid⟩ hz with ⟨d, hd⟩
      have hx' : (⟨y, hy.mem_heckeMonoid⟩ * ⟨z, hz.mem_heckeMonoid⟩ : heckeMonoid (Fin n)) = x :=
        Subtype.ext hyz
      refine ⟨c * d, ?_⟩
      rw [← hx', heckeOperator_mk_mul_of_coprime hy hz hab, mul_apply_eq_comp, hc, map_smul, hd,
        smul_smul]
  induction T using HeckeCoset.induction with
  | h x => exact (exists_hasMultiplier x.2).elim fun r hx ↦ hr r x hx

/-- **The Hecke eigenforms of `Sp(2g, ℤ)` are the holomorphic functions with Satake parameters at
every prime** (LMFDB `mf.siegel.lift`, through the Euler factors): Satake parameters at `p` exist
for the eigenvectors of the local Hecke algebra `𝓗_p`, by Satake's theorem, and an eigenvector of
all `𝓗_p` is an eigenvector of every Hecke operator. -/
lemma isHeckeEigenform_iff_forall_isSatakeParameter (hF : F ∈ slashInvariants ρ) :
    IsHeckeEigenform ρ (⟨F, hF⟩ : slashInvariants ρ) ↔ IsHolomorphic F ∧ ∀ (p : ℕ) [Fact p.Prime],
      ∃ α₀ α, IsSatakeParameter p ρ F α₀ α := by
  refine ⟨fun h ↦ ⟨h.1, fun p _ ↦ ?_⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₁, fun h ↦ ?_, fun T ↦ ?_⟩⟩
  · have h' : IsHeckeEigenform ρ (⟨F, fun γ hγ ↦ hF γ hγ⟩ :
        slashInvariantsOf ρ (heckeMonoidAt (Fin n) p) Γₙ) :=
      ⟨h.1, fun h₀ ↦ h.2.1 (Subtype.ext (congrArg Subtype.val h₀ :)), fun D ↦
        ⟨h.eigenvalue _, Subtype.ext ((heckeOperator_heckeMonoidAt_eq p hF D).trans
          (congrArg Subtype.val (h.heckeOperator_eq _)))⟩⟩
    exact h'.exists_satakeParameter p
  · rcases h₂ 2 with ⟨-, -, -, h₀, -⟩
    exact h₀ (congrArg Subtype.val h :)
  · refine exists_heckeOperator_eq_smul_of_forall_prime hF (fun p _ D ↦ ?_) T
    rcases h₂ p with ⟨α₀, α, _, -, hα⟩
    exact ⟨satakeMap p α₀ α (single ℂ D 1), Subtype.ext (hα D)⟩

end SiegelUpperHalfSpace
