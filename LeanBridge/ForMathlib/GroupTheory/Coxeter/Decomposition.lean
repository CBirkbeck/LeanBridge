import TauCeti.GroupTheory.Coxeter.Product
import TauCeti.GroupTheory.Coxeter.Restriction
import LeanBridge.ForMathlib.GroupTheory.Coxeter.CoxeterGraph

/-!
# Finite Coxeter groups and their irreducible factors

A finite Coxeter group (LMFDB `group.coxeter`) is a finite group with a presentation
`⟨s₁, …, sₙ | (sᵢ sⱼ) ^ mᵢⱼ = 1⟩`, where `mᵢᵢ = 1` and `mᵢⱼ = mⱼᵢ ≥ 2` for `i ≠ j`. Mathlib's
`IsCoxeterGroup W` allows any number of generators and the entry `0` of a `CoxeterMatrix`, read as
`mᵢⱼ = ∞`. Neither occurs when `W` is finite: the generators are distinct, and `sᵢ sⱼ` has order
`mᵢⱼ` (Tau Ceti), so that no entry is `∞`. Hence, for a finite group `W`, `IsCoxeterGroup W` is the
knowl's notion.

LeanBridge's Coxeter graph `CoxeterMatrix.coxeterGraph` is Tau Ceti's `CoxeterMatrix.graph`. When
the Coxeter graph has finitely many connected components, the Coxeter group is the direct product of
the Coxeter groups of the restrictions of its matrix to the components: Tau Ceti's
`CoxeterSystem.piParabolicMulEquiv` splits it as the product of the standard parabolic subgroups of
the components, and `CoxeterSystem.parabolicHom_injective` identifies each of them with the Coxeter
group of the restricted matrix, whose graph is connected. So every finite Coxeter group is a direct
product of finite irreducible Coxeter groups.

## Main definitions

* `CoxeterSystem.restrictMulEquivParabolic`: the Coxeter group of the restriction of `M` to a set of
  indices is the standard parabolic subgroup of that set.
* `CoxeterSystem.piRestrictMulEquiv` (LMFDB `group.coxeter`): a Coxeter group is the product of the
  Coxeter groups of the connected components of its Coxeter graph.

## Main results

* `CoxeterMatrix.coxeterGraph_eq_graph`: LeanBridge's Coxeter graph is Tau Ceti's.
* `isCoxeterGroup_iff_of_finite` (LMFDB `group.coxeter`): the finite Coxeter groups are the finite
  groups with a presentation by finitely many generators and finite Coxeter exponents.
* `IsCoxeterGroup.exists_mulEquiv_pi` (LMFDB `group.coxeter`): every finite Coxeter group is a
  direct product of finite irreducible Coxeter groups.

## References

* N. Bourbaki, *Lie Groups and Lie Algebras, Chapters 4--6*, Chapter IV, §1, no. 9.
* J. E. Humphreys, *Reflection Groups and Coxeter Groups*, §2.2 and §6.4.
-/

universe u

variable {B : Type*} {W : Type u} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

namespace CoxeterMatrix

variable (M) in
/-- LeanBridge's Coxeter graph (LMFDB `group.coxeter`) is Tau Ceti's `CoxeterMatrix.graph`: both
join two distinct indices `i` and `j` exactly when `M i j ≠ 2`. -/
lemma coxeterGraph_eq_graph : M.coxeterGraph = M.graph :=
  rfl

/-- The restriction of a Coxeter matrix to a connected component of its Coxeter graph is
irreducible. -/
lemma isIrreducible_restrict_supp (K : M.graph.ConnectedComponent) :
    (M.restrict K.supp).IsIrreducible :=
  M.connected_graph_restrict_supp K

end CoxeterMatrix

instance (K : M.graph.ConnectedComponent) : IsIrreducibleCoxeterGroup (M.restrict K.supp).Group :=
  ⟨⟨K.supp, M.restrict K.supp, ⟨(M.restrict K.supp).toCoxeterSystem⟩,
    M.isIrreducible_restrict_supp K⟩⟩

namespace CoxeterSystem

/-- The Coxeter group of the restriction of `M` to a set `J` of indices is the standard parabolic
subgroup of `J`, through the homomorphism sending each generator to the simple reflection of the
same index. -/
noncomputable def restrictMulEquivParabolic (J : Set B) : (M.restrict J).Group ≃* cs.parabolic J :=
  (MonoidHom.ofInjective (parabolicHom_injective (cs' := cs) (M.restrict J).toCoxeterSystem
    (M.restrict_apply J))).trans <| .subgroupCongr <|
      (range_parabolicHom (cs' := cs) (M.restrict J).toCoxeterSystem (M.restrict_apply J)).trans <|
        congrArg cs.parabolic Subtype.range_coe

/-- `CoxeterSystem.restrictMulEquivParabolic` sends each generator to the simple reflection of the
same index. -/
@[simp]
lemma restrictMulEquivParabolic_simple (J : Set B) (i : J) :
    (cs.restrictMulEquivParabolic J ((M.restrict J).simple i) : W) = cs.simple i :=
  parabolicHom_simple (M.restrict J).toCoxeterSystem (M.restrict_apply J) i

/-- **A Coxeter group is the direct product of the Coxeter groups of the connected components of
its Coxeter graph** (LMFDB `group.coxeter`), when they are finitely many: the restriction of the
Coxeter matrix to each component is irreducible. -/
noncomputable def piRestrictMulEquiv [Finite M.graph.ConnectedComponent] :
    (∀ K : M.graph.ConnectedComponent, (M.restrict K.supp).Group) ≃* W :=
  letI : Fintype M.graph.ConnectedComponent := .ofFinite _
  (MulEquiv.piCongrRight fun K ↦ cs.restrictMulEquivParabolic K.supp).trans <|
    cs.piParabolicMulEquiv _ fun _ _ ↦ M.eq_two_of_connectedComponentMk_ne

end CoxeterSystem

/-- **The finite Coxeter groups are the knowl's** (LMFDB `group.coxeter`): a finite group is a
Coxeter group exactly when it has a Coxeter presentation with finitely many generators `s₁, …, sₙ`
and finite exponents, that is `mᵢᵢ = 1` and `mᵢⱼ = mⱼᵢ ≥ 2` for `i ≠ j`. The exponents of a finite
Coxeter group are finite since `mᵢⱼ` is the order of `sᵢ sⱼ`. -/
lemma isCoxeterGroup_iff_of_finite [Finite W] : IsCoxeterGroup W ↔ ∃ n, ∃ M : CoxeterMatrix (Fin n),
    (∀ i j, M i j ≠ 0) ∧ Nonempty (CoxeterSystem M W) := by
  refine ⟨fun ⟨B, M, ⟨cs⟩⟩ ↦ ?_, fun ⟨n, M, _, ⟨cs⟩⟩ ↦ ⟨_, _, ⟨cs.reindex Equiv.ulift.symm⟩⟩⟩
  have hB : Finite B := .of_injective _ cs.simple_injective
  exact ⟨Nat.card B, M.reindex (Finite.equivFin B),
    fun _ _ ↦ (cs.orderOf_simple_mul_simple _ _).symm.trans_ne (orderOf_pos _).ne', ⟨cs.reindex _⟩⟩

variable (W) in
/-- **Every finite Coxeter group is a direct product of finite irreducible Coxeter groups** (LMFDB
`group.coxeter`): the Coxeter groups of the connected components of its Coxeter graph. -/
lemma IsCoxeterGroup.exists_mulEquiv_pi [IsCoxeterGroup W] [Finite W] : ∃ (ι : Type u)
    (_ : Finite ι) (G : ι → Type u) (_ : ∀ k, Group (G k)), (∀ k, IsIrreducibleCoxeterGroup (G k)) ∧
      (∀ k, Finite (G k)) ∧ Nonempty ((∀ k, G k) ≃* W) := by
  rcases IsCoxeterGroup.nonempty_system (W := W) with ⟨B, M, ⟨cs⟩⟩
  have hB : Finite B := .of_injective _ cs.simple_injective
  exact ⟨M.graph.ConnectedComponent, inferInstance, fun K ↦ (M.restrict K.supp).Group,
    inferInstance, inferInstance,
    fun K ↦ .of_equiv _ (cs.restrictMulEquivParabolic K.supp).symm.toEquiv, ⟨cs.piRestrictMulEquiv⟩⟩
