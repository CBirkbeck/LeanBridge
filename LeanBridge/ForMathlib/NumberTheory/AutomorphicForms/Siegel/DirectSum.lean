import LeanBridge.ForMathlib.Analysis.Matrix.UnitaryIdentity
import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Siegel.ScalarValued
import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Siegel.SlashHolomorphy
import LeanBridge.ForMathlib.RepresentationTheory.HighestWeightTheorem
import TauCeti.RepresentationTheory.Compact.Semisimple
import TauCeti.RepresentationTheory.Rep.DirectSum.AsModule
import TauCeti.Topology.Algebra.UnitaryGroup

/-!
# Siegel modular forms of a direct sum of weights, and the reduction to irreducible weights

The space `M_ρ(Γ, ψ)` of Siegel modular forms is functorial in its weight `ρ`, a representation of
`GL(g, ℂ)`: an intertwining map `T : ρ → σ` sends `f` to `T ∘ f`. So isomorphic weights have
isomorphic spaces of modular forms, and `M_{ρ ⊕ σ}(Γ, ψ) ≅ M_ρ(Γ, ψ) ⊕ M_σ(Γ, ψ)`. The same holds
for every finite direct sum.

A holomorphic finite-dimensional representation `ρ` of `GL(g, ℂ)` is completely reducible, by Weyl's
unitary trick. A matrix coefficient `A ↦ φ(ρ(A) v)` that vanishes on the unitary group `U(g)`
vanishes everywhere, by the identity theorem for the unitary group
(`DifferentiableOn.eqOn_of_forall_unitary`). So a subspace invariant under `U(g)` is invariant under
`GL(g, ℂ)`, and the restriction of `ρ` to the compact group `U(g)` is completely reducible by Haar
averaging (Tau Ceti's `Representation.isSemisimpleRepresentation_of_continuous`). Therefore
`M_ρ(Γ, ψ)` is the direct sum of the spaces `M_σ(Γ, ψ)` of finitely many irreducible weights `σ`.

An irreducible rational weight is determined by its highest weight. If this is `(k, …, k)`, the
weight is `det^k`, which is one-dimensional, and `M_ρ(Γ)` is isomorphic to the space `M_k(Γ)` of
scalar-valued Siegel modular forms.

## Main definitions

* `SiegelUpperHalfSpace.modularFormsMap`: the map `f ↦ T ∘ f` of an intertwining map `T` of weights.
* `SiegelUpperHalfSpace.modularFormsCongr`: the isomorphism of the spaces of isomorphic weights.
* `SiegelUpperHalfSpace.modularFormsProdEquiv` (LMFDB `mf.siegel`): the isomorphism
  `M_{ρ ⊕ σ}(Γ, ψ) ≅ M_ρ(Γ, ψ) ⊕ M_σ(Γ, ψ)`.
* `SiegelUpperHalfSpace.modularFormsDirectSumEquiv`: the isomorphism for a finite direct sum of
  weights.

## Main results

* `Representation.exists_equiv_directSum_isIrreducible`: a finite-dimensional semisimple
  representation is a finite direct sum of irreducible subrepresentations.
* `SiegelUpperHalfSpace.IsHolomorphicRep.toRepresentation`: the subrepresentations of a holomorphic
  representation are holomorphic.
* `SiegelUpperHalfSpace.IsHolomorphicRep.apply_eq_of_forall_unitary`: a matrix coefficient of a
  holomorphic representation is determined, as a holomorphic function, by its values on `U(g)`.
* `SiegelUpperHalfSpace.IsHolomorphicRep.isSemisimpleRepresentation`: holomorphic finite-dimensional
  representations of `GL(g, ℂ)` are semisimple.
* `SiegelUpperHalfSpace.exists_linearEquiv_pi_modularForms` (LMFDB `mf.siegel`): the reduction to
  irreducible weights.
* `Representation.nonempty_equiv_detPowerRep_iff`: an irreducible rational representation is
  isomorphic to `det^k` exactly when its highest weight is `(k, …, k)`.
* `Representation.finrank_eq_one_of_highestWeight_eq`: the irreducible rational representations of
  highest weight `(k, …, k)` are one-dimensional.
* `SiegelUpperHalfSpace.nonempty_linearEquiv_scalarModularForms` (LMFDB `mf.siegel`): the Siegel
  modular forms whose weight has highest weight `(k, …, k)` are the scalar-valued ones of weight
  `k`.

## References

* G. van der Geer, *Siegel modular forms and their applications*, in *The 1-2-3 of Modular Forms*,
  Universitext, Springer, 2008.
* H. Weyl, *The Classical Groups*, Princeton University Press, 1939, Chapter VIII, §11.
-/

open DirectSum Matrix Module Representation TauCeti

open scoped MonoidAlgebra

/-- **Complete reducibility as a direct sum**: a finite-dimensional semisimple representation is
isomorphic to the direct sum of finitely many of its irreducible subrepresentations. -/
lemma Representation.exists_equiv_directSum_isIrreducible {k G V : Type*} [Field k] [Group G]
    [AddCommGroup V] [Module k V] [FiniteDimensional k V] (ρ : Representation k G V)
    [ρ.IsSemisimpleRepresentation] : ∃ (m : ℕ) (σ : Fin m → Subrepresentation ρ),
      (∀ i, (σ i).toRepresentation.IsIrreducible) ∧
        Nonempty (ρ.Equiv (directSum fun i ↦ (σ i).toRepresentation)) := by
  have : IsSemisimpleModule k[G] ρ.asModule :=
    ρ.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule.mp ‹_›
  rcases IsSemisimpleModule.exists_linearEquiv_fin_dfinsupp k[G] ρ.asModule with ⟨m, S, e, hS⟩
  refine ⟨m, fun i ↦ .ofSubmodule' (S i), fun i ↦ isIrreducible_toRepresentation_of_isAtom <|
    Subrepresentation.isSimpleModule_asSubmodule_iff.mp (hS i),
      ⟨Representation.equivOfAsModuleLinearEquiv <| e ≪≫ₗ DFinsupp.mapRange.linearEquiv (fun i ↦
        (Subrepresentation.ofSubmodule' (S i)).asModuleEquivAsSubmodule.symm) ≪≫ₗ
          (directSumAsModuleEquiv _).symm⟩⟩

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

namespace SiegelUpperHalfSpace

variable {l : Type*} [Fintype l] [DecidableEq l] {ρ : Representation ℂ (GL l ℂ) V}
    {σ : Representation ℂ (GL l ℂ) W} (Γ : Subgroup (symplecticGroup l ℚ)) (ψ : Γ →* ℂˣ)
    (φ : Dual ℂ V) (v : V)

/-! ### Functoriality in the weight -/

/-- **Siegel modular forms are functorial in their weight**: the linear map `f ↦ T ∘ f` from
`M_ρ(Γ, ψ)` to `M_σ(Γ, ψ)`, for an intertwining map `T : ρ → σ`. -/
noncomputable def modularFormsMap (T : ρ.IntertwiningMap σ) :
    modularForms ρ Γ ψ →ₗ[ℂ] modularForms σ Γ ψ where
  toFun f := ⟨T ∘ f, fun φ ↦ f.2.1 (φ ∘ₗ T.toLinearMap), fun _ _ ↦ by
    simp [f.2.2, T.isIntertwining]⟩
  map_add' f g := by
    ext
    simp
  map_smul' c f := by
    ext
    simp

/-- **Isomorphic weights have isomorphic spaces of Siegel modular forms**: the linear equivalence
`f ↦ e ∘ f` from `M_ρ(Γ, ψ)` to `M_σ(Γ, ψ)`, for an isomorphism `e : ρ ≅ σ`. -/
noncomputable def modularFormsCongr (e : ρ.Equiv σ) :
    modularForms ρ Γ ψ ≃ₗ[ℂ] modularForms σ Γ ψ where
  __ := modularFormsMap Γ ψ e.toIntertwiningMap
  invFun := modularFormsMap Γ ψ e.symm.toIntertwiningMap
  left_inv f := Subtype.ext <| funext fun τ ↦ e.symm_apply_apply (f.1 τ)
  right_inv f := Subtype.ext <| funext fun τ ↦ e.apply_symm_apply (f.1 τ)

variable (ρ σ) in
/-- **Siegel modular forms of a direct sum of two weights** (LMFDB `mf.siegel`): the isomorphism
`M_{ρ ⊕ σ}(Γ, ψ) ≅ M_ρ(Γ, ψ) ⊕ M_σ(Γ, ψ)` that sends `f` to the pair of its components. -/
noncomputable def modularFormsProdEquiv :
    modularForms (ρ.prod σ) Γ ψ ≃ₗ[ℂ] modularForms ρ Γ ψ × modularForms σ Γ ψ where
  __ := (modularFormsMap Γ ψ (.fst ℂ ρ σ)).prod (modularFormsMap Γ ψ (.snd ℂ ρ σ))
  invFun f := modularFormsMap Γ ψ (.inl ℂ ρ σ) f.1 + modularFormsMap Γ ψ (.inr ℂ ρ σ) f.2
  left_inv f := Subtype.ext <| funext fun τ ↦ Prod.fst_add_snd (f.1 τ)
  right_inv f := by
    ext τ
    · exact add_zero (f.1.1 τ)
    · exact zero_add (f.2.1 τ)

/-- **Siegel modular forms of a finite direct sum of weights**: the isomorphism
`M_{⨁ πᵢ}(Γ, ψ) ≅ ⨁ M_{πᵢ}(Γ, ψ)` that sends `f` to the family of its components. -/
noncomputable def modularFormsDirectSumEquiv {ι : Type*} [Fintype ι] [DecidableEq ι] {U : ι → Type*}
    [∀ i, AddCommGroup (U i)] [∀ i, Module ℂ (U i)] (π : ∀ i, Representation ℂ (GL l ℂ) (U i)) :
    modularForms (directSum π) Γ ψ ≃ₗ[ℂ] ∀ i, modularForms (π i) Γ ψ where
  __ := LinearMap.pi fun i ↦ modularFormsMap Γ ψ
    ⟨component ℂ ι U i, fun _ ↦ LinearMap.ext fun _ ↦ rfl⟩
  invFun f := ∑ i, modularFormsMap Γ ψ (.lof π i) (f i)
  left_inv f := by
    ext τ i
    simp [modularFormsMap, ← apply_eq_component, ← single_eq_lof]
  right_inv f := by
    ext i τ
    simp [modularFormsMap, ← apply_eq_component, ← single_eq_lof]

/-! ### Complete reducibility of holomorphic representations -/

/-- **Subrepresentations of holomorphic representations are holomorphic**: a linear form on an
invariant subspace extends to the whole space. -/
lemma IsHolomorphicRep.toRepresentation (h : IsHolomorphicRep ρ) (S : Subrepresentation ρ) :
    IsHolomorphicRep S.toRepresentation := by
  intro φ v
  rcases φ.exists_extend with ⟨φ, rfl⟩
  exact h φ v

private lemma exists_differentiableOn (h : IsHolomorphicRep ρ) : ∃ F : (l → l → ℂ) → ℂ,
    DifferentiableOn ℂ F {A | (of A).det ≠ 0} ∧ ∀ g : GL l ℂ, F g.val = φ (ρ g v) :=
  ⟨_, h φ v, fun g ↦ (dite_eq_right g.det_ne_zero).trans <|
    congrArg (fun A ↦ φ (ρ A v)) (Units.ext rfl)⟩

lemma IsHolomorphicRep.continuous_dual_apply_toUnits (h : IsHolomorphicRep ρ) :
    Continuous fun u : unitaryGroup l ℂ ↦ φ (ρ (Unitary.toUnits u) v) := by
  rcases exists_differentiableOn φ v h with ⟨F, hF, hF'⟩
  have hu : Continuous fun u : unitaryGroup l ℂ ↦ (fun i j ↦ u.val i j : l → l → ℂ) :=
    continuous_subtypeVal
  exact (hF.continuousOn.comp_continuous hu fun u ↦ (UnitaryGroup.det_isUnit u).ne_zero).congr
    fun u ↦ hF' (Unitary.toUnits u)

variable {φ v} in
/-- **The unitary group determines holomorphic matrix coefficients**: let `ρ` be a holomorphic
representation of `GL(g, ℂ)` and `G` a holomorphic function on the invertible matrices. If
`φ(ρ(u) v) = G(u)` for every unitary `u`, then `φ(ρ(A) v) = G(A)` for every `A ∈ GL(g, ℂ)`. -/
lemma IsHolomorphicRep.apply_eq_of_forall_unitary (h : IsHolomorphicRep ρ) {G : (l → l → ℂ) → ℂ}
    (hG : DifferentiableOn ℂ G {A | (of A).det ≠ 0})
    (hφ : ∀ u : unitaryGroup l ℂ, φ (ρ (Unitary.toUnits u) v) = G u.val) (g : GL l ℂ) :
    φ (ρ g v) = G g.val := by
  rcases exists_differentiableOn φ v h with ⟨F, hF, hF'⟩
  exact (hF' g).symm.trans <| hF.eqOn_of_forall_unitary hG
    (fun u ↦ (hF' (Unitary.toUnits u)).trans (hφ u)) g.det_ne_zero

/-- **Weyl's unitary trick**: a holomorphic finite-dimensional representation of `GL(g, ℂ)` is
completely reducible. Its invariant subspaces are those of its restriction to the compact group
`U(g)`, which is completely reducible. -/
lemma IsHolomorphicRep.isSemisimpleRepresentation [FiniteDimensional ℂ V] (h : IsHolomorphicRep ρ) :
    ρ.IsSemisimpleRepresentation := by
  let e : Subrepresentation (ρ.comp (Unitary.toUnits : unitaryGroup l ℂ →* GL l ℂ)) ≃o
      Subrepresentation ρ :=
    { toFun S := ⟨S.toSubmodule, fun g _ hv ↦ by
        by_contra hgv
        rcases S.toSubmodule.exists_le_ker_of_notMem hgv with ⟨φ, hφ, hS⟩
        exact hφ <| h.apply_eq_of_forall_unitary (differentiableOn_const 0)
          (fun u ↦ hS (S.apply_mem_toSubmodule u hv)) g⟩
      invFun S := S.res Unitary.toUnits
      left_inv _ := rfl
      right_inv _ := rfl
      map_rel_iff' := .rfl }
  exact e.complementedLattice_iff.mp <|
    isSemisimpleRepresentation_of_continuous _ h.continuous_dual_apply_toUnits

/-! ### The reduction to irreducible weights -/

/-- **Siegel modular forms reduce to irreducible weights** (LMFDB `mf.siegel`): for a holomorphic
finite-dimensional representation `ρ` of `GL(g, ℂ)` there are finitely many irreducible holomorphic
subrepresentations `Sᵢ` such that `ρ` is isomorphic to `⨁ Sᵢ`, and then `M_ρ(Γ, ψ)` is isomorphic to
`⨁ M_{Sᵢ}(Γ, ψ)`. Like every holomorphic finite-dimensional representation, the `Sᵢ` are rational
(`SiegelUpperHalfSpace.IsHolomorphicRep.isRationalRep`). -/
lemma exists_linearEquiv_pi_modularForms [FiniteDimensional ℂ V] (h : IsHolomorphicRep ρ) :
    ∃ (m : ℕ) (S : Fin m → Subrepresentation ρ),
      (∀ i, (S i).toRepresentation.IsIrreducible ∧ IsHolomorphicRep (S i).toRepresentation) ∧
        Nonempty (ρ.Equiv (directSum fun i ↦ (S i).toRepresentation)) ∧
          Nonempty (modularForms ρ Γ ψ ≃ₗ[ℂ] ∀ i, modularForms (S i).toRepresentation Γ ψ) := by
  have : ρ.IsSemisimpleRepresentation := h.isSemisimpleRepresentation
  rcases ρ.exists_equiv_directSum_isIrreducible with ⟨m, S, hS, ⟨e⟩⟩
  exact ⟨m, S, fun i ↦ ⟨hS i, h.toRepresentation (S i)⟩, ⟨e⟩,
    ⟨(modularFormsCongr Γ ψ e).trans (modularFormsDirectSumEquiv Γ ψ _)⟩⟩

end SiegelUpperHalfSpace

/-! ### The weights of highest weight `(k, …, k)` -/

variable {n : ℕ} {ρ : Representation ℂ (GL (Fin n) ℂ) V} [ρ.IsIrreducible] {k : ℤ}

/-- **The representation of highest weight `(k, …, k)` is `det^k`**: an irreducible rational
representation of `GL(n, ℂ)` is isomorphic to `det^k` exactly when its highest weight is
`(k, …, k)`. -/
lemma Representation.nonempty_equiv_detPowerRep_iff (h : IsRationalRep ρ) :
    Nonempty (ρ.Equiv (detPowerRep ℂ n k)) ↔ ρ.highestWeight = fun _ ↦ k := by
  refine ⟨fun ⟨e⟩ ↦ (highestWeight_eq_of_equiv e).trans (highestWeight_detPowerRep k), fun hk ↦ ?_⟩
  have : (detPowerRep ℂ n k).IsIrreducible := isIrreducible_of_finrank_eq_one _ (finrank_self ℂ)
  let μ : DominantWeight n := ⟨fun _ ↦ k, antitone_const⟩
  rcases (nonempty_equiv_rationalWeylRep_iff_eq_highestWeight μ h).mpr hk.symm with ⟨e⟩
  rcases (nonempty_equiv_rationalWeylRep_iff_eq_highestWeight μ (isRationalRep_detPowerRep k)).mpr
    (highestWeight_detPowerRep k).symm with ⟨e'⟩
  exact ⟨e.trans e'.symm⟩

/-- **An irreducible rational representation of highest weight `(k, …, k)` is one-dimensional.** -/
lemma Representation.finrank_eq_one_of_highestWeight_eq (h : IsRationalRep ρ)
    (hk : ρ.highestWeight = fun _ ↦ k) : finrank ℂ V = 1 := by
  rcases (nonempty_equiv_detPowerRep_iff h).mpr hk with ⟨e⟩
  exact e.toLinearEquiv.finrank_eq.trans (finrank_self ℂ)

/-- **Siegel modular forms of highest weight `(k, …, k)` are scalar-valued** (LMFDB `mf.siegel`): if
the irreducible rational representation `ρ` of `GL(g, ℂ)` has highest weight `(k, …, k)`, then
`M_ρ(Γ)` is isomorphic to the space `M_k(Γ)` of scalar-valued Siegel modular forms, since `ρ` is
isomorphic to `det^k`. -/
lemma SiegelUpperHalfSpace.nonempty_linearEquiv_scalarModularForms
    (Γ : Subgroup (symplecticGroup (Fin n) ℚ)) (h : IsRationalRep ρ)
    (hk : ρ.highestWeight = fun _ ↦ k) :
    Nonempty (modularForms ρ Γ 1 ≃ₗ[ℂ] scalarModularForms k Γ) :=
  ((nonempty_equiv_detPowerRep_iff h).mpr hk).map (modularFormsCongr Γ 1)
