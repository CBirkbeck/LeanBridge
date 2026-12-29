import LeanBridge.ForMathlib.NumberTheory.ModularCurve.GassmannClass
import TauCeti.Algebra.GroupAction.CosetRepresentation
import TauCeti.RepresentationTheory.CharacterTable.FixedPointCount

/-!
# Gassmann equivalence of subgroups of finite index

Two subgroups `H₁` and `H₂` of a finite group `G` are Gassmann equivalent (LMFDB
`group.gassmann_equivalence`, `Subgroup.IsGassmannEquivalent`) if `|C ∩ H₁| = |C ∩ H₂|` for every
conjugacy class `C` of `G`. The knowl gives an equivalent condition, that the permutation modules
`ℚ[H₁\G]` and `ℚ[H₂\G]` are isomorphic as `ℚ[G]`-modules, which also applies to subgroups of finite
index of an infinite group. We define it through the permutation representations `ℚ[G ⧸ H]` of `G`
on the left cosets (`Subgroup.IsRepGassmannEquivalent`).

Over a field of characteristic zero, permutation representations of any group on finite sets are
classified by their fixed-point counts (Tau Ceti), so for subgroups of finite index the condition
says that every `g : G` fixes as many cosets of `H₁` as of `H₂`. For a finite group it is Gassmann
equivalence. If a normal subgroup `N` of finite index lies in `H₁` and in `H₂`, such as the normal
core of `H₁ ⊓ H₂`, then `G` acts on each coset space through the finite group `G ⧸ N`, which acts on
the cosets of the image of `H` as `G` does on those of `H`. So the condition is Gassmann equivalence
of the images of `H₁` and `H₂` in `G ⧸ N`: the extension is the finite notion in a finite quotient.

For subgroups of finite index, the knowl's right cosets give the same notion: the bijection
`H x ↦ x⁻¹ H` turns the right action of `g` on `H \ G` into the left action of `g⁻¹` on `G ⧸ H`,
which fixes the same cosets as `g`. The knowl's ordering of the Gassmann classes, by the vectors
`(|C₁ ∩ H|, …, |Cₙ ∩ H|)` for an ordering `C₁, …, Cₙ` of the conjugacy classes, compared
lexicographically, is a linear order, since these vectors are equal exactly for Gassmann equivalent
subgroups. The knowl's last sentence, that Gassmann equivalent subgroups of the Galois group of a
finite Galois extension of `ℚ` have arithmetically equivalent fixed fields, is one half of Perlis's
theorem, `NumberField.dedekindZeta_fixedField_eq_of_isGassmannEquivalent`.

## Main definitions

* `Subgroup.IsRepGassmannEquivalent` (LMFDB `group.gassmann_equivalence`): the permutation modules
  `ℚ[G ⧸ H₁]` and `ℚ[G ⧸ H₂]` are isomorphic.
* The instance `MulAction Gᵐᵒᵖ (Quotient (QuotientGroup.rightRel H))`: the right action of `G` on
  the right cosets `H \ G`.
* `Subgroup.gassmannVector`: the vector `(|C₁ ∩ H|, …, |Cₙ ∩ H|)`, in the lexicographic order.
* `Subgroup.gassmannSetoid` and `Subgroup.gassmannClassLinearOrder`: the Gassmann classes, and their
  lexicographic order.

## Main results

* `Subgroup.isRepGassmannEquivalent_equivalence`: it is an equivalence relation.
* `Subgroup.IsRepGassmannEquivalent.index_eq`: equivalent subgroups have the same index.
* `Subgroup.isRepGassmannEquivalent_iff_forall_natCard_fixedBy_eq`: for subgroups of finite index,
  every element fixes as many cosets of `H₁` as of `H₂`.
* `Subgroup.isRepGassmannEquivalent_iff_isGassmannEquivalent`: for a finite group it is Gassmann
  equivalence.
* `Subgroup.isRepGassmannEquivalent_iff_isGassmannEquivalent_map`,
  `Subgroup.isRepGassmannEquivalent_iff_isGassmannEquivalent_map_mk'` and
  `Subgroup.isRepGassmannEquivalent_iff_isGassmannEquivalent_map_normalCore`: it is Gassmann
  equivalence in a finite quotient whose kernel lies in `H₁ ⊓ H₂`.
* `Subgroup.isRepGassmannEquivalent_iff_nonempty_equiv_ofMulAction_rightRel`: for subgroups of
  finite index, it is the knowl's condition `ℚ[H₁\G] ≅ ℚ[H₂\G]` on the right cosets.
* `Subgroup.isGassmannEquivalent_iff_nonempty_equiv_ofMulAction_rightRel`: the knowl's equivalent
  condition, `ℚ[H₁\G] ≅ ℚ[H₂\G]`, for a finite group.
* `Subgroup.isGassmannEquivalent_iff_gassmannVector_eq`: Gassmann equivalent subgroups are those
  with the same Gassmann vector.

## References

* F. Gassmann, *Bemerkungen zur vorstehenden Arbeit von Hurwitz*, Math. Z. **25** (1926), 665–675.
* A. V. Sutherland, *Stronger arithmetic equivalence*, Discrete Anal. **2021**:23, Proposition 2.6.
-/

open MulAction QuotientGroup Representation TauCeti

namespace Subgroup

variable {G Q : Type*} [Group G] [Group Q] {n : ℕ} (e : Fin n ≃ ConjClasses G)
  {H H₁ H₂ : Subgroup G} {f : G →* Q}

variable (H₁ H₂) in
/-- Two subgroups `H₁` and `H₂` of a group `G` are **Gassmann equivalent** (LMFDB
`group.gassmann_equivalence`) if the permutation representations `ℚ[G ⧸ H₁]` and `ℚ[G ⧸ H₂]` of `G`
are equivalent. The LMFDB uses it for subgroups of finite index; for a finite group `G` it is
`Subgroup.IsGassmannEquivalent`. -/
def IsRepGassmannEquivalent : Prop :=
  Nonempty ((ofMulAction ℚ G (G ⧸ H₁)).Equiv (ofMulAction ℚ G (G ⧸ H₂)))

/-- **Gassmann equivalence of permutation modules is an equivalence relation.** -/
lemma isRepGassmannEquivalent_equivalence : Equivalence (IsRepGassmannEquivalent (G := G)) :=
  ⟨fun _ ↦ ⟨.refl _⟩, fun ⟨φ⟩ ↦ ⟨φ.symm⟩, fun ⟨φ⟩ ⟨ψ⟩ ↦ ⟨φ.trans ψ⟩⟩

/-- **Gassmann equivalent subgroups have the same index**: isomorphic permutation modules have the
same dimension, the number of cosets. -/
lemma IsRepGassmannEquivalent.index_eq (h : H₁.IsRepGassmannEquivalent H₂) :
    H₁.index = H₂.index := by
  rcases h with ⟨φ⟩
  have hr : Module.rank ℚ (G ⧸ H₁ →₀ ℚ) = Module.rank ℚ (G ⧸ H₂ →₀ ℚ) :=
    ((MonoidAlgebra.coeffLinearEquiv ℚ).symm ≪≫ₗ φ.toLinearEquiv ≪≫ₗ
      MonoidAlgebra.coeffLinearEquiv ℚ).rank_eq
  rw [rank_finsupp_self, rank_finsupp_self, Cardinal.lift_uzero, Cardinal.lift_uzero] at hr
  exact Nat.card_congr (Cardinal.eq.mp hr).some

variable [H₁.FiniteIndex] [H₂.FiniteIndex] in
/-- **Gassmann equivalence is equality of fixed-coset counts.** Subgroups `H₁` and `H₂` of finite
index in a group `G` have isomorphic permutation modules `ℚ[G ⧸ H₁]` and `ℚ[G ⧸ H₂]` exactly when
every `g : G` fixes as many cosets of `H₁` as of `H₂`. -/
lemma isRepGassmannEquivalent_iff_forall_natCard_fixedBy_eq : H₁.IsRepGassmannEquivalent H₂ ↔
    ∀ g : G, Nat.card (fixedBy (G ⧸ H₁) g) = Nat.card (fixedBy (G ⧸ H₂) g) :=
  nonempty_equiv_ofMulAction_iff_forall_natCard_fixedBy_eq ℚ

variable [Finite G] in
/-- **For a finite group this is Gassmann equivalence** (LMFDB `group.gassmann_equivalence`): the
permutation modules `ℚ[G ⧸ H₁]` and `ℚ[G ⧸ H₂]` are isomorphic exactly when `|C ∩ H₁| = |C ∩ H₂|`
for every conjugacy class `C` of `G`. -/
lemma isRepGassmannEquivalent_iff_isGassmannEquivalent :
    H₁.IsRepGassmannEquivalent H₂ ↔ H₁.IsGassmannEquivalent H₂ :=
  (almostConjugate_iff_nonempty_equiv_ofMulAction ℚ H₁ H₂).symm

lemma natCard_fixedBy_map (hf : Function.Surjective f) (hH : f.ker ≤ H) (g : G) :
    Nat.card (fixedBy (G ⧸ H) g) = Nat.card (fixedBy (Q ⧸ H.map f) (f g)) := by
  let ψ : G ⧸ H ≃ Q ⧸ H.map f := QuotientGroup.congrOfSurjectiveOfKerLe f hf hH rfl
  have hψ (x : G ⧸ H) : ψ (g • x) = f g • ψ x := induction_on x fun a ↦ by simp [ψ]
  refine Nat.card_congr (ψ.subtypeEquiv fun x ↦ ?_)
  rw [mem_fixedBy, mem_fixedBy, ← hψ, ψ.apply_eq_iff_eq]

variable [Finite Q] in
/-- **Gassmann equivalence through a finite quotient.** If a surjective homomorphism `f : G → Q`
onto a finite group has its kernel in `H₁` and in `H₂`, then `ℚ[G ⧸ H₁]` and `ℚ[G ⧸ H₂]` are
isomorphic exactly when the images of `H₁` and `H₂` are Gassmann equivalent in `Q`. -/
lemma isRepGassmannEquivalent_iff_isGassmannEquivalent_map (hf : Function.Surjective f)
    (h₁ : f.ker ≤ H₁) (h₂ : f.ker ≤ H₂) :
    H₁.IsRepGassmannEquivalent H₂ ↔ (H₁.map f).IsGassmannEquivalent (H₂.map f) := by
  have : Finite (G ⧸ H₁) := .of_equiv _ (QuotientGroup.congrOfSurjectiveOfKerLe f hf h₁ rfl).symm
  have : Finite (G ⧸ H₂) := .of_equiv _ (QuotientGroup.congrOfSurjectiveOfKerLe f hf h₂ rfl).symm
  refine (nonempty_equiv_ofMulAction_iff_forall_natCard_fixedBy_eq ℚ).trans <|
    .trans ?_ almostConjugate_iff_forall_natCard_fixedBy_eq.symm
  rw [hf.forall]
  simp only [natCard_fixedBy_map hf h₁, natCard_fixedBy_map hf h₂]

/-- **Gassmann equivalence in a finite quotient** (LMFDB `group.gassmann_equivalence`): if a normal
subgroup `N` of finite index lies in `H₁` and in `H₂`, then `ℚ[G ⧸ H₁]` and `ℚ[G ⧸ H₂]` are
isomorphic exactly when the images of `H₁` and `H₂` in the finite group `G ⧸ N` are Gassmann
equivalent. -/
lemma isRepGassmannEquivalent_iff_isGassmannEquivalent_map_mk' {N : Subgroup G} [N.Normal]
    [N.FiniteIndex] (h₁ : N ≤ H₁) (h₂ : N ≤ H₂) :
    H₁.IsRepGassmannEquivalent H₂ ↔ (H₁.map (mk' N)).IsGassmannEquivalent (H₂.map (mk' N)) :=
  isRepGassmannEquivalent_iff_isGassmannEquivalent_map (mk'_surjective N)
    ((ker_mk' N).trans_le h₁) ((ker_mk' N).trans_le h₂)

variable [H₁.FiniteIndex] [H₂.FiniteIndex] in
/-- **Gassmann equivalence in the quotient by the normal core** (LMFDB
`group.gassmann_equivalence`): subgroups `H₁` and `H₂` of finite index have isomorphic permutation
modules exactly when their images in the finite group `G ⧸ N`, for `N` the normal core of `H₁ ⊓ H₂`,
are Gassmann equivalent. -/
lemma isRepGassmannEquivalent_iff_isGassmannEquivalent_map_normalCore :
    H₁.IsRepGassmannEquivalent H₂ ↔ (H₁.map (mk' (H₁ ⊓ H₂).normalCore)).IsGassmannEquivalent
      (H₂.map (mk' (H₁ ⊓ H₂).normalCore)) :=
  isRepGassmannEquivalent_iff_isGassmannEquivalent_map_mk' ((normalCore_le _).trans inf_le_left)
    ((normalCore_le _).trans inf_le_right)

@[nolint defsWithUnderscore]
instance : MulAction Gᵐᵒᵖ (Quotient (rightRel H)) :=
  .compHom _
    { toFun g := H.rightCosetPerm g.unop
      map_one' := H.rightCosetPerm_one
      map_mul' g₁ g₂ := H.rightCosetPerm_mul g₁.unop g₂.unop }

lemma natCard_fixedBy_rightRel (g : G) :
    Nat.card (fixedBy (Quotient (rightRel H)) (MulOpposite.op g)) = Nat.card (fixedBy (G ⧸ H) g) :=
  Nat.card_congr <| (quotientRightRelEquivQuotientLeftRel H).subtypeEquiv fun q ↦ by
    rw [← fixedBy_inv _ g, mem_fixedBy, mem_fixedBy,
      ← quotientRightRelEquivQuotientLeftRel_rightCosetPerm, Equiv.apply_eq_iff_eq]
    rfl

variable [H₁.FiniteIndex] [H₂.FiniteIndex] in
/-- **The right cosets give the same notion** (LMFDB `group.gassmann_equivalence`): subgroups `H₁`
and `H₂` of finite index have isomorphic permutation modules `ℚ[G ⧸ H₁]` and `ℚ[G ⧸ H₂]` exactly
when the permutation modules `ℚ[H₁\G]` and `ℚ[H₂\G]` on the right cosets, which are right
`ℚ[G]`-modules or representations of `Gᵐᵒᵖ`, are isomorphic. The bijection `H x ↦ x⁻¹ H` turns the
right action of `g` into the left action of `g⁻¹`, which fixes the same cosets as `g`. -/
lemma isRepGassmannEquivalent_iff_nonempty_equiv_ofMulAction_rightRel :
    H₁.IsRepGassmannEquivalent H₂ ↔ Nonempty ((ofMulAction ℚ Gᵐᵒᵖ (Quotient (rightRel H₁))).Equiv
      (ofMulAction ℚ Gᵐᵒᵖ (Quotient (rightRel H₂)))) := by
  have : Finite (Quotient (rightRel H₁)) :=
    .of_equiv _ (quotientRightRelEquivQuotientLeftRel H₁).symm
  have : Finite (Quotient (rightRel H₂)) :=
    .of_equiv _ (quotientRightRelEquivQuotientLeftRel H₂).symm
  rw [isRepGassmannEquivalent_iff_forall_natCard_fixedBy_eq,
    nonempty_equiv_ofMulAction_iff_forall_natCard_fixedBy_eq ℚ, MulOpposite.op_surjective.forall]
  simp only [natCard_fixedBy_rightRel]

variable [Finite G] in
/-- **Gassmann equivalence through permutation modules** (LMFDB `group.gassmann_equivalence`):
subgroups `H₁` and `H₂` of a finite group `G` are Gassmann equivalent exactly when the permutation
modules `ℚ[H₁\G]` and `ℚ[H₂\G]` are isomorphic as `ℚ[G]`-modules. -/
lemma isGassmannEquivalent_iff_nonempty_equiv_ofMulAction_rightRel : H₁.IsGassmannEquivalent H₂ ↔
    Nonempty ((ofMulAction ℚ Gᵐᵒᵖ (Quotient (rightRel H₁))).Equiv
      (ofMulAction ℚ Gᵐᵒᵖ (Quotient (rightRel H₂)))) :=
  isRepGassmannEquivalent_iff_isGassmannEquivalent.symm.trans
    isRepGassmannEquivalent_iff_nonempty_equiv_ofMulAction_rightRel

variable (H) in
/-- The **Gassmann vector** of a subgroup `H` (LMFDB `group.gassmann_equivalence`) for an ordering
`e` of the conjugacy classes `C₁, …, Cₙ` of `G`: the vector `(|C₁ ∩ H|, …, |Cₙ ∩ H|)` of
intersection counts, compared lexicographically. -/
noncomputable def gassmannVector : Lex (Fin n → ℕ) :=
  toLex fun i ↦ Nat.card ↥((e i).carrier ∩ H)

/-- **Gassmann equivalent subgroups are those with the same Gassmann vector.** -/
lemma isGassmannEquivalent_iff_gassmannVector_eq :
    H₁.IsGassmannEquivalent H₂ ↔ gassmannVector e H₁ = gassmannVector e H₂ :=
  (toLex_inj.trans <| funext_iff.trans <| e.forall_congr fun _ ↦ .rfl).symm

variable (G) in
/-- Gassmann equivalence as a setoid on the subgroups of `G`, whose classes are the Gassmann
classes. -/
def gassmannSetoid : Setoid (Subgroup G) :=
  ⟨IsGassmannEquivalent, AlmostConjugate.equivalence⟩

/-- The **lexicographic order on the Gassmann classes** (LMFDB `group.gassmann_equivalence`): an
ordering `e` of the conjugacy classes of `G` orders the Gassmann classes of subgroups of `G` by
their Gassmann vectors, compared lexicographically. It is a linear order, since the Gassmann vector
of a class is well defined and determines the class. -/
noncomputable abbrev gassmannClassLinearOrder : LinearOrder (Quotient (gassmannSetoid G)) :=
  LinearOrder.lift' (Quotient.lift (gassmannVector e) fun _ _ ↦
    (isGassmannEquivalent_iff_gassmannVector_eq e).mp) fun c₁ c₂ ↦ Quotient.inductionOn₂ c₁ c₂
      fun _ _ h ↦ Quotient.sound <| (isGassmannEquivalent_iff_gassmannVector_eq e).mpr h

lemma gassmannClassLinearOrder_le_iff :
    (gassmannClassLinearOrder e).le (Quotient.mk _ H₁) (Quotient.mk _ H₂) ↔
      gassmannVector e H₁ ≤ gassmannVector e H₂ :=
  Iff.rfl

end Subgroup
