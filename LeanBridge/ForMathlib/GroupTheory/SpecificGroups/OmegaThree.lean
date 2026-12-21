import LeanBridge.ForMathlib.GroupTheory.SpecificGroups.OmegaGroupSimple
import LeanBridge.ForMathlib.GroupTheory.SpecificGroups.OrthogonalOrder
import LeanBridge.ForMathlib.GroupTheory.SpecificGroups.SpecialLinearAdjoint
import Mathlib.LinearAlgebra.Projectivization.PSL.PSL2
import TauCeti.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup.Solvable
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Card
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Perfect

/-!
# `Ω(3, q) ≅ PSL(2, q)` for odd `q`, and the simplicity of `PΩ(3, q)`

Let `F = 𝔽_q`, `q` odd. The group `SL(2, q)` acts by conjugation on the trace-zero matrices
`!![z, x; y, -z]`, preserving `-det !![z, x; y, -z] = z² + x y`, the parabolic form
`QuadraticForm.parabolicForm F 1`, with kernel the centre `{±1}` of `SL(2, q)`
(`QuadraticForm.ker_specialLinearToOrthogonal`). Its image has determinant one and trivial spinor
norm, as the values of both square to `1` while the transvections, which generate `SL(2, q)`, are
squares (`Matrix.SpecialLinearGroup.map_eq_one_of_forall_sq_eq_one`): it lies in `Ω(3, q)`
(`QuadraticForm.chevalleyB F 1`). Counting gives
`|Ω(3, q)| = |SO(3, q)| / 2 = |O(3, q)| / 4 = q (q² - 1) / 2 = |SL(2, q)| / 2 = |PSL(2, q)|`
(`QuadraticForm.natCard_orthogonalGroup_parabolicForm`, `QuadraticForm.index_chevalleyB`), so the
injective map `PSL(2, q) → Ω(3, q)` is an isomorphism.

The only scalar of `Ω(3, q)` is `1`, as a scalar `a` of `SO(3, q)` has `a² = a³ = 1`. As `PSL(2, q)`
is simple for `q ≥ 4` (Mathlib's `Matrix.ProjectiveSpecialLinearGroup.rank_two_simple`), so is
`Ω(3, q)` for `q ≥ 5`, and its centre is then trivial by Grün's lemma, `SL(2, q)` being perfect (Tau
Ceti's `Matrix.SpecialLinearGroup.commutator_eq_top_of_four_le_natCard`). Hence `PΩ(3, q) = Ω(3, q)`
is simple for odd `q ≥ 5`, both as the knowl's quotient by the centre and as LeanBridge's
`QuadraticForm.projectiveOmegaGroup`, the quotient by the scalars. With
`QuadraticForm.isSimpleGroup_projectiveOmegaGroup_parabolicForm`, the case `n ≥ 5`, this makes
`PΩ(n, q)` simple for every odd `n ≥ 3` and odd `q` other than `(n, q) = (3, 3)` (LMFDB
`group.lie_type`). For `q = 3`, `Ω(3, 3) ≅ PSL(2, 3)` is solvable, by Tau Ceti, and of order `12`,
so neither it nor `PΩ(3, 3)`, in either sense, is simple: a simple solvable group is cyclic of prime
order, and a group whose quotient by its centre is cyclic is commutative.

## Main definitions

* `QuadraticForm.specialLinearToChevalleyB`: the homomorphism `SL(2, q) → Ω(3, q)`, for odd `q`.
* `QuadraticForm.projectiveSpecialLinearGroupEquivChevalleyB` (LMFDB `group.lie_type`):
  `PSL(2, q) ≃* Ω(3, q)`, for odd `q`.

## Main results

* `QuadraticForm.natCard_chevalleyB_one_mul_two`, `QuadraticForm.natCard_chevalleyB_one`:
  `|Ω(3, q)| = q (q² - 1) / 2 = |PSL(2, q)|` for odd `q`.
* `QuadraticForm.isSimpleGroup_chevalleyB_one`, `QuadraticForm.center_chevalleyB_one`: `Ω(3, q)` is
  simple, with trivial centre, for odd `q ≥ 5`.
* `QuadraticForm.isSimpleGroup_quotient_center_chevalleyB_one`,
  `QuadraticForm.isSimpleGroup_projectiveOmegaGroup_parabolicForm_one` (LMFDB `group.lie_type`):
  `PΩ(3, q)` is simple for odd `q ≥ 5`.
* `QuadraticForm.isSolvable_chevalleyB_one`, `QuadraticForm.not_isSimpleGroup_chevalleyB_one`:
  `Ω(3, 3)` is solvable and not simple.
* `QuadraticForm.not_isSimpleGroup_quotient_center_chevalleyB_one`,
  `QuadraticForm.not_isSimpleGroup_projectiveOmegaGroup_parabolicForm_one` (LMFDB `group.lie_type`):
  `PΩ(3, 3)` is not simple.
* `QuadraticForm.isSimpleGroup_projectiveOmegaGroup_parabolicForm_of_ne_zero` (LMFDB
  `group.lie_type`): `PΩ(n, q)` is simple for odd `n ≥ 3` and odd `q`, `(n, q) ≠ (3, 3)`.

## References

* D. E. Taylor, *The Geometry of the Classical Groups* (1992), Chapter 11.
-/

open Group TauCeti Matrix QuadraticMap

open scoped MatrixGroups

variable (F : Type*) [Field F] [Invertible (2 : F)]

namespace QuadraticForm

/-- The homomorphism **`SL(2, q) → Ω(3, q)`** for odd `q` (over every field in which `2` is
invertible): the action of `SL(2, q)` by conjugation on the trace-zero matrices `!![z, x; y, -z]`,
which preserves `-det !![z, x; y, -z] = z² + x y`, and has trivial spinor norm, as the square
classes square to `1` while the transvections, which generate `SL(2, q)`, are squares. -/
noncomputable def specialLinearToChevalleyB : SL(2, F) →* chevalleyB F 1 :=
  (specialLinearToSpecialOrthogonal F).codRestrict _ <|
    SpecialLinearGroup.map_eq_one_of_forall_sq_eq_one
      ((CliffordAlgebra.spinorNorm (parabolicForm F 1) (nondegenerate_parabolicForm F 1)).comp
        (specialLinearToSpecialOrthogonal F)) fun _ ↦ quotient_square_sq_eq_one _

/-- The kernel of `SL(2, q) → Ω(3, q)` is the centre `{±1}` of `SL(2, q)`. -/
lemma ker_specialLinearToChevalleyB :
    (specialLinearToChevalleyB F).ker = Subgroup.center SL(2, F) := by
  rw [← ker_specialLinearToOrthogonal F, ← MonoidHom.ker_comp_of_injective _
      ((specialOrthogonalGroup (parabolicForm F 1)).subtype.comp (chevalleyB F 1).subtype)
        (Subtype.val_injective.comp Subtype.val_injective),
    ← MonoidHom.ker_comp_of_injective _ (orthogonalGroup (parabolicForm F 1)).subtype
      Subtype.val_injective]
  rfl

variable [Finite F] in
/-- **`|Ω(3, q)| = q (q² - 1) / 2`** for odd `q`: `Ω(3, q)` has index `2` in `SO(3, q)`, which has
index `2` in `O(3, q)`, of order `2 q (q² - 1)`. -/
lemma natCard_chevalleyB_one_mul_two :
    Nat.card (chevalleyB F 1) * 2 = Nat.card F * (Nat.card F ^ 2 - 1) := by
  have hO :
      Nat.card (orthogonalGroup (parabolicForm F 1)) = 2 * (Nat.card F * (Nat.card F ^ 2 - 1)) := by
    zify
    simpa [mul_assoc] using natCard_orthogonalGroup_parabolicForm F 1
  have hSO : Nat.card (specialOrthogonalGroup (parabolicForm F 1)) * 2 =
      Nat.card (orthogonalGroup (parabolicForm F 1)) :=
    natCard_specialOrthogonalGroup_mul_two (nondegenerate_parabolicForm F 1)
  have hΩ :
      Nat.card (chevalleyB F 1) * 2 = Nat.card (specialOrthogonalGroup (parabolicForm F 1)) := by
    rw [← index_chevalleyB F one_ne_zero]
    exact Subgroup.card_mul_index _
  omega

variable [Finite F] in
/-- **`|Ω(3, q)| = |PSL(2, q)|`** for odd `q`: both are `q (q² - 1) / 2`, as the centre `{±1}` has
index `|PSL(2, q)|` in `SL(2, q)`, of order `q (q² - 1)`. -/
lemma natCard_chevalleyB_one : Nat.card (chevalleyB F 1) = Nat.card PSL(2, F) := by
  have hSL : Nat.card SL(2, F) = Nat.card PSL(2, F) * 2 := by
    rw [Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.center SL(2, F)),
      SpecialLinearGroup.card_center_eq_two_of_neZero]
  linarith [natCard_SL_fin_two F, natCard_chevalleyB_one_mul_two F]

variable [Finite F] in
/-- **`Ω(3, q) ≅ PSL(2, q)`** (LMFDB `group.lie_type`) for odd `q`: the action of `SL(2, q)` by
conjugation on the trace-zero matrices `!![z, x; y, -z]` maps `SL(2, q)` onto `Ω(3, q)` (for the
form `-det !![z, x; y, -z] = z² + x y`), with kernel its centre `{±1}`. -/
noncomputable def projectiveSpecialLinearGroupEquivChevalleyB : PSL(2, F) ≃* chevalleyB F 1 :=
  haveI : Finite (chevalleyB F 1) :=
    Nat.finite_of_card_ne_zero <| (natCard_chevalleyB_one F).trans_ne Nat.card_pos.ne'
  MulEquiv.ofBijective ((QuotientGroup.kerLift (specialLinearToChevalleyB F)).comp
    (QuotientGroup.quotientMulEquivOfEq (ker_specialLinearToChevalleyB F).symm).toMonoidHom) <|
      (Nat.bijective_iff_injective_and_card _).mpr
        ⟨(QuotientGroup.kerLift_injective _).comp (MulEquiv.injective _),
          (natCard_chevalleyB_one F).symm⟩

/-- **`Ω(3, q)` is simple** for odd `q ≥ 5`, being isomorphic to `PSL(2, q)`. -/
lemma isSimpleGroup_chevalleyB_one (hF : 4 ≤ Nat.card F) : IsSimpleGroup (chevalleyB F 1) :=
  have : Finite F := Nat.finite_of_card_ne_zero (by omega)
  (projectiveSpecialLinearGroupEquivChevalleyB F).isSimpleGroup_congr.mp
    (ProjectiveSpecialLinearGroup.rank_two_simple hF)

/-- **The centre of `Ω(3, q)` is trivial** for odd `q ≥ 5`: by Grün's lemma, the centre of
`PSL(2, q)`, the quotient of the perfect group `SL(2, q)` by its centre, is trivial. -/
lemma center_chevalleyB_one (hF : 4 ≤ Nat.card F) : Subgroup.center (chevalleyB F 1) = ⊥ := by
  have : Finite F := Nat.finite_of_card_ne_zero (by omega)
  have : IsPerfect SL(2, F) := ⟨SpecialLinearGroup.commutator_eq_top_of_four_le_natCard hF⟩
  rw [← Subgroup.map_center_eq (projectiveSpecialLinearGroupEquivChevalleyB F),
    IsPerfect.center_quotient_center_eq_bot, Subgroup.map_bot]

/-- **`Ω(3, q)` modulo its centre is simple** (LMFDB `group.lie_type`) for odd `q ≥ 5`: the case
`m = 1`, which `QuadraticForm.isSimpleGroup_quotient_center_chevalleyB` leaves out. -/
lemma isSimpleGroup_quotient_center_chevalleyB_one (hF : 4 ≤ Nat.card F) :
    IsSimpleGroup (chevalleyB F 1 ⧸ Subgroup.center (chevalleyB F 1)) :=
  ((QuotientGroup.quotientMulEquivOfEq (center_chevalleyB_one F hF)).trans
    QuotientGroup.quotientBot).isSimpleGroup_congr.mpr (isSimpleGroup_chevalleyB_one F hF)

/-- The only scalar of `Ω(3, F)` is `1`, as a scalar `a` of `SO(3, F)` has `a² = a³ = 1`. -/
lemma scalarSubgroup_subgroupOf_chevalleyB_one_eq_bot : ((LinearEquiv.scalarSubgroup F _).subgroupOf
    (specialOrthogonalGroup (parabolicForm F 1))).subgroupOf (chevalleyB F 1) = ⊥ := by
  have hQ : parabolicForm F 1 ≠ 0 := fun h ↦ one_ne_zero (α := F) <| by
    simpa [parabolicForm] using DFunLike.congr_fun h ((1, 0) : F × (Fin 1 → F × F))
  refine (Subgroup.eq_bot_iff_forall _).mpr fun x hx ↦ ?_
  rw [Subgroup.mem_subgroupOf, Subgroup.mem_subgroupOf] at hx
  rcases hx with ⟨a, ha⟩
  have h3 : Module.finrank F (F × (Fin 1 → F × F)) = 3 := by
    simp [Module.finrank_pi_fintype]
  have h' : (a : F) ^ 2 = 1 ∧ (a : F) ^ 3 = 1 :=
    h3 ▸ (toModuleAut_mem_specialOrthogonalGroup_iff hQ a).mp (ha ▸ x.1.2)
  have ha₁ : a = 1 := Units.val_eq_one.mp <| by
    linear_combination h'.2 - (a : F) * h'.1
  rw [ha₁, map_one] at ha
  exact Subtype.ext (Subtype.ext ha.symm)

/-- **`PΩ(3, q)` is simple** (LMFDB `group.lie_type`) for odd `q ≥ 5`: `Ω(3, q)` has no scalars
other than `1`. This is the case `m = 1`, which
`QuadraticForm.isSimpleGroup_projectiveOmegaGroup_parabolicForm` leaves out. -/
lemma isSimpleGroup_projectiveOmegaGroup_parabolicForm_one (hF : 4 ≤ Nat.card F) :
    IsSimpleGroup (projectiveOmegaGroup (parabolicForm F 1) (nondegenerate_parabolicForm F 1)) :=
  ((QuotientGroup.quotientMulEquivOfEq (scalarSubgroup_subgroupOf_chevalleyB_one_eq_bot F)).trans
    QuotientGroup.quotientBot).isSimpleGroup_congr.mpr (isSimpleGroup_chevalleyB_one F hF)

/-- **`Ω(3, 3)` is solvable**, being isomorphic to `PSL(2, 3)`. -/
lemma isSolvable_chevalleyB_one (hF : Nat.card F = 3) : Group.IsSolvable (chevalleyB F 1) :=
  have : Finite F := Nat.finite_of_card_ne_zero (by omega)
  have : Group.IsSolvable PSL(2, F) :=
    ProjectiveSpecialLinearGroup.isSolvable_fin_two_of_natCard_le_three F hF.le
  isSolvable_of_surjective (f := (projectiveSpecialLinearGroupEquivChevalleyB F).toMonoidHom)
    (projectiveSpecialLinearGroupEquivChevalleyB F).surjective

/-- **`Ω(3, 3)` is not simple**: it is solvable, so it would be a commutative simple group, of prime
order, whereas its order is `12`. -/
lemma not_isSimpleGroup_chevalleyB_one (hF : Nat.card F = 3) : ¬IsSimpleGroup (chevalleyB F 1) := by
  intro h
  have : Finite F := Nat.finite_of_card_ne_zero (by omega)
  have : IsMulCommutative (chevalleyB F 1) := isMulCommutative_iff.mpr <|
    IsSimpleGroup.comm_iff_isSolvable.mpr (isSolvable_chevalleyB_one F hF)
  have hΩ : Nat.card (chevalleyB F 1) * 2 = 24 := by
    simpa [hF] using natCard_chevalleyB_one_mul_two F
  have hp : (Nat.card (chevalleyB F 1)).Prime := is_simple_iff_prime_card.mp h
  rw [show Nat.card (chevalleyB F 1) = 12 by omega] at hp
  norm_num at hp

/-- **`Ω(3, 3)` modulo its centre is not simple** (LMFDB `group.lie_type`): `Ω(3, 3)` is solvable,
so a simple quotient by its centre would be cyclic, of prime order, and a group with a cyclic
quotient by its centre is commutative, with trivial quotient. -/
lemma not_isSimpleGroup_quotient_center_chevalleyB_one (hF : Nat.card F = 3) :
    ¬IsSimpleGroup (chevalleyB F 1 ⧸ Subgroup.center (chevalleyB F 1)) := by
  intro h
  have : Group.IsSolvable (chevalleyB F 1) := isSolvable_chevalleyB_one F hF
  have : IsMulCommutative (chevalleyB F 1 ⧸ Subgroup.center (chevalleyB F 1)) :=
    isMulCommutative_iff.mpr (IsSimpleGroup.comm_iff_isSolvable.mpr inferInstance)
  have hp : Fact (Nat.card (chevalleyB F 1 ⧸ Subgroup.center (chevalleyB F 1))).Prime :=
    ⟨is_simple_iff_prime_card.mp h⟩
  have : IsCyclic (chevalleyB F 1 ⧸ Subgroup.center (chevalleyB F 1)) := isCyclic_of_prime_card rfl
  have : IsMulCommutative (chevalleyB F 1) := isMulCommutative_of_isCyclic_quotient_center_self _
  have hZ : Subgroup.center (chevalleyB F 1) = ⊤ := Subgroup.center_eq_top
  exact Nat.not_prime_one (Subgroup.index_eq_one.mpr hZ ▸ hp.out)

/-- **`PΩ(3, 3)` is not simple** (LMFDB `group.lie_type`): it is `Ω(3, 3)`, which has no scalars
other than `1`. This is the exception `(n, q) = (3, 3)` of
`QuadraticForm.isSimpleGroup_projectiveOmegaGroup_parabolicForm_of_ne_zero`. -/
lemma not_isSimpleGroup_projectiveOmegaGroup_parabolicForm_one (hF : Nat.card F = 3) :
    ¬IsSimpleGroup (projectiveOmegaGroup (parabolicForm F 1) (nondegenerate_parabolicForm F 1)) :=
  mt ((QuotientGroup.quotientMulEquivOfEq (scalarSubgroup_subgroupOf_chevalleyB_one_eq_bot F)).trans
    QuotientGroup.quotientBot).isSimpleGroup_congr.mp (not_isSimpleGroup_chevalleyB_one F hF)

variable [Finite F] in
/-- **`PΩ(2m + 1, q)` is simple** (LMFDB `group.lie_type`) for odd `q` and `m ≥ 1`, unless
`(2m + 1, q) = (3, 3)`: this is `QuadraticForm.isSimpleGroup_projectiveOmegaGroup_parabolicForm_one`
for `m = 1`, where `q ≥ 5`, and `QuadraticForm.isSimpleGroup_projectiveOmegaGroup_parabolicForm` for
`m ≥ 2`. -/
lemma isSimpleGroup_projectiveOmegaGroup_parabolicForm_of_ne_zero {m : ℕ} (hm : m ≠ 0)
    (hmq : (m, Nat.card F) ≠ (1, 3)) :
    IsSimpleGroup (projectiveOmegaGroup (parabolicForm F m) (nondegenerate_parabolicForm F m)) := by
  rcases m with _ | _ | m
  · contradiction
  · let _ : Fintype F := Fintype.ofFinite F
    have h1 : 1 < Nat.card F := Finite.one_lt_card
    have h2 : Nat.card F ≠ 2 := fun h ↦ Invertible.ne_zero (2 : F) <| by
      rw [← Nat.cast_ofNat, ← h, Nat.card_eq_fintype_card, Nat.cast_card_eq_zero]
    have h3 : Nat.card F ≠ 3 := fun h ↦ hmq (Prod.ext rfl h)
    exact isSimpleGroup_projectiveOmegaGroup_parabolicForm_one F (by omega)
  · exact isSimpleGroup_projectiveOmegaGroup_parabolicForm F (by omega)

end QuadraticForm
