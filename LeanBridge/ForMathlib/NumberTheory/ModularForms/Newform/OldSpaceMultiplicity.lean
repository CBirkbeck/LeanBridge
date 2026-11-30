import TauCeti.Algebra.DirectSum.Internal
import TauCeti.NumberTheory.ModularForms.Newforms.DirectSum
import TauCeti.NumberTheory.ModularForms.Newforms.Nebentypus

/-!
# The old subspace of `S_k(N, χ)` and its decomposition with multiplicities

Let `χ` be a Dirichlet character modulo `N`, read on units as Tau Ceti does, and `S_k(N, χ)` the
space of cusp forms of weight `k`, level `Γ₁(N)` and nebentypus `χ` (Tau Ceti's
`TauCeti.cuspFormCharSpace`). Its **old subspace** `S_k^old(N, χ)` is
`TauCeti.cuspFormsOld N k ⊓ TauCeti.cuspFormCharSpace k χ`, the forms of nebentypus `χ` in the
span of the forms of lower level raised to level `N` (LMFDB `cmf.oldspace`).

For `cond(χ) ∣ M ∣ N`, the character `χ_M` modulo `M` induced by the primitive character that
induces `χ` (`HeckeRing.GL2.OldSpace.inducedChar`) is the unique character modulo `M` that induces
`χ` (`HeckeRing.GL2.OldSpace.comp_unitsMap_eq_iff`). For each divisor `d` of `N / M`, the map
`ι_d : S_k(M, χ_M) → S_k(N, χ)`, `f ↦ f(dτ)`, is injective (`HeckeRing.GL2.OldSpace.levelRaise`),
so its image is isomorphic to `S_k(M, χ_M)`. Tau Ceti proves that `S_k(N, χ)` is the internal
direct sum of the images `ι_d(S_k^new(M, χ_M))`
(`TauCeti.isInternal_comap_map_levelRaiseₗ_cuspFormsNew_inf_cuspFormCharSpace`, through strong
multiplicity one across levels). This file deduces the knowl's form of the decomposition,
`S_k(N, χ) ≃ ⨁_{cond(χ) ∣ M ∣ N} S_k^new(M, χ_M)^{⊕ m_M}`, where `m_M` is the number of divisors
of `N / M`. The summands are indexed by the pairs `(M, d)` with `d * M ∣ N` and `cond(χ) ∣ M`, and
there are `m_M` of them for each `M` (`HeckeRing.GL2.OldSpace.card_index_fst_eq`). Restricted to
the proper divisors `M` of `N`, the sum is `S_k^old(N, χ)`: the summand with `M = N` is the new
subspace `S_k^new(N, χ)`, which meets the old subspace only in `0`.

## Main definitions

* `HeckeRing.GL2.OldSpace.Index`: the pairs `(M, d)` of positive integers with `d * M ∣ N` and
  `cond(χ) ∣ M`, and `HeckeRing.GL2.OldSpace.OldIndex`, those with `M ≠ N`.
* `HeckeRing.GL2.OldSpace.inducedChar`: the character `χ_M`.
* `HeckeRing.GL2.OldSpace.levelRaise`: the map `ι_d : S_k(M, χ_M) → S_k(N, χ)`, and
  `HeckeRing.GL2.OldSpace.levelRaiseEquivRange`, the isomorphism of `S_k(M, χ_M)` with its image.
* `HeckeRing.GL2.OldSpace.cuspFormCharSpaceEquiv` (LMFDB `cmf.oldspace`): the isomorphism
  `S_k(N, χ) ≃ ⨁_{(M, d)} S_k^new(M, χ_M)`.
* `HeckeRing.GL2.OldSpace.oldSpaceEquiv` (LMFDB `cmf.oldspace`): the isomorphism
  `S_k^old(N, χ) ≃ ⨁_{(M, d), M ≠ N} S_k^new(M, χ_M)`.

## Main results

* `HeckeRing.GL2.OldSpace.comp_unitsMap_eq_iff`: `χ_M` is the unique character modulo `M` that
  induces `χ`.
* `HeckeRing.GL2.OldSpace.levelRaise_apply`, `HeckeRing.GL2.OldSpace.levelRaise_injective`:
  `ι_d(f)(τ) = f(dτ)`, and `ι_d` is injective.
* `HeckeRing.GL2.OldSpace.cuspFormCharSpaceEquiv_symm_lof`: the isomorphism is the sum of the maps
  `ι_d`.
* `HeckeRing.GL2.OldSpace.card_index_fst_eq`, `HeckeRing.GL2.OldSpace.card_oldIndex_fst_eq`: for
  each `M`, the summand `S_k^new(M, χ_M)` occurs `m_M` times.
* `HeckeRing.GL2.OldSpace.iSup_map_levelRaiseₗ_eq_cuspFormsOld_inf`,
  `HeckeRing.GL2.OldSpace.isInternal_oldSpace`: `S_k^old(N, χ)` is the internal direct sum of the
  images `ι_d(S_k^new(M, χ_M))` with `M ≠ N`.

## References

* [F. Diamond and J. Shurman, *A first course in modular forms*][diamondshurman2005],
  Theorem 5.8.3.
-/

open UpperHalfPlane CongruenceSubgroup Matrix SpecialLinearGroup TauCeti DirichletCharacter

open scoped DirectSum

namespace HeckeRing.GL2.OldSpace

variable {N M : ℕ} (k : ℤ) {χ : (ZMod N)ˣ →* ℂˣ}

variable (χ) in
/-- The pairs `(M, d)` of positive integers with `d * M ∣ N` and `cond(χ) ∣ M`, which index the
summands `ι_d(S_k^new(M, χ_M))` of the decomposition of `S_k(N, χ)` (LMFDB `cmf.oldspace`). -/
abbrev Index : Type :=
  {p : ℕ+ × ℕ+ // (p.2 : ℕ) * p.1 ∣ N ∧ conductor (MulChar.ofUnitHom χ) ∣ p.1}

variable (χ) in
/-- The pairs `(M, d)` of `HeckeRing.GL2.OldSpace.Index` with `M ≠ N`, which index the summands of
the decomposition of `S_k^old(N, χ)` (LMFDB `cmf.oldspace`). -/
abbrev OldIndex : Type :=
  {p : Index χ // (p.1.1 : ℕ) ≠ N}

variable (p : Index χ) {S : Submodule ℂ (CuspForm ((Gamma1 N).map (mapGL ℝ)) k)} {ι : Type*}
  [DecidableEq ι] (j : ι → Index χ)

/-- The character `χ_M` modulo `M` induced by the primitive character that induces `χ`, for
`cond(χ) ∣ M` (LMFDB `cmf.oldspace`), read on units. -/
noncomputable abbrev inducedChar (hc : conductor (MulChar.ofUnitHom χ) ∣ M) : (ZMod M)ˣ →* ℂˣ :=
  (changeLevel hc (primitiveCharacter (MulChar.ofUnitHom χ))).toUnitHom

lemma inducedChar_comp_unitsMap (hM : M ∣ N) (hc : conductor (MulChar.ofUnitHom χ) ∣ M) :
    (inducedChar hc).comp (ZMod.unitsMap hM) = χ :=
  changeLevel_primitiveCharacter_toUnitHom_comp_unitsMap hM hc

lemma levelRaise_mem_cuspFormCharSpace {f : CuspForm ((Gamma1 p.1.1).map (mapGL ℝ)) k}
    (hf : f ∈ cuspFormCharSpace k (inducedChar p.2.2)) : CuspForm.levelRaise p.1.2
    (Gamma1_map_le_conjAct_scaleGL_of_dvd p.2.1) f ∈ cuspFormCharSpace k χ :=
  (congrArg (_ ∈ cuspFormCharSpace k ·) (inducedChar_comp_unitsMap _ p.2.2)).mp
    (CuspForm.levelRaise_mem_cuspFormCharSpace_of_dvd p.2.1 _ hf)

/-- The map **`ι_d : S_k(M, χ_M) → S_k(N, χ)`**, `f ↦ f(dτ)`, for a pair `(M, d)` with `d * M ∣ N`
and `cond(χ) ∣ M` (LMFDB `cmf.oldspace`): Tau Ceti's level-raising map
`TauCeti.CuspForm.levelRaise`, which carries the nebentypus `χ_M` to `χ`. -/
noncomputable def levelRaise :
    cuspFormCharSpace k (inducedChar p.2.2) →ₗ[ℂ] cuspFormCharSpace k χ :=
  ((CuspForm.levelRaiseₗ p.1.2 (Gamma1_map_le_conjAct_scaleGL_of_dvd p.2.1)).domRestrict
    _).codRestrict _ fun f ↦ levelRaise_mem_cuspFormCharSpace k p f.2

/-- **`ι_d(f)(τ) = f(dτ)`** (LMFDB `cmf.oldspace`), where `scaleGL d • τ = dτ`
(`TauCeti.coe_scaleGL_smul`). -/
lemma levelRaise_apply (f : cuspFormCharSpace k (inducedChar p.2.2)) (τ : ℍ) :
    (levelRaise k p f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k) τ =
      (f : CuspForm ((Gamma1 p.1.1).map (mapGL ℝ)) k) (scaleGL p.1.2 • τ) :=
  CuspForm.levelRaise_apply _ _ τ

/-- **`ι_d` is injective** (LMFDB `cmf.oldspace`). -/
lemma levelRaise_injective : Function.Injective (levelRaise k p) :=
  fun _ _ h ↦ Subtype.ext <| CuspForm.levelRaiseₗ_injective _ (congrArg Subtype.val h)

/-- **The image of `ι_d` is isomorphic to `S_k(M, χ_M)`** (LMFDB `cmf.oldspace`). -/
noncomputable def levelRaiseEquivRange :
    cuspFormCharSpace k (inducedChar p.2.2) ≃ₗ[ℂ] LinearMap.range (levelRaise k p) :=
  LinearEquiv.ofInjective _ (levelRaise_injective k p)

variable (χ) in
/-- The image `ι_d(S_k^new(M, χ_M))` in `S_k(Γ₁(N))`, Tau Ceti's summand of the decomposition. -/
noncomputable abbrev summand : Submodule ℂ (CuspForm ((Gamma1 N).map (mapGL ℝ)) k) :=
  (cuspFormsNew p.1.1 k ⊓ cuspFormCharSpace k (inducedChar p.2.2)).map
    (CuspForm.levelRaiseₗ p.1.2 (Gamma1_map_le_conjAct_scaleGL_of_dvd p.2.1))

lemma summand_le_cuspFormCharSpace : summand k χ p ≤ cuspFormCharSpace k χ := by
  rintro _ ⟨f, hf, rfl⟩
  exact levelRaise_mem_cuspFormCharSpace k p hf.2

/-- The summand `S_k^new(M, χ_M)` is isomorphic to its image by `ι_d`, read in a submodule `S`
containing that image. -/
noncomputable def summandEquiv (hp : summand k χ p ≤ S) :
    ↥(cuspFormsNew p.1.1 k ⊓ cuspFormCharSpace k (inducedChar p.2.2)) ≃ₗ[ℂ]
      (summand k χ p).comap S.subtype :=
  (Submodule.equivMapOfInjective _ (CuspForm.levelRaiseₗ_injective _) _).trans
    (Submodule.comapSubtypeEquivOfLe hp).symm

variable (hS : ∀ i, summand k χ (j i) ≤ S)
  (h : DirectSum.IsInternal fun i ↦ (summand k χ (j i)).comap S.subtype)

/-- The isomorphism of a submodule `S` of `S_k(Γ₁(N))` with the direct sum of the spaces
`S_k^new(M, χ_M)` over a family of pairs `(M, d)`, when `S` is the internal direct sum of their
images `ι_d(S_k^new(M, χ_M))`. -/
noncomputable def equivOfIsInternal :
    S ≃ₗ[ℂ] ⨁ i, ↥(cuspFormsNew (j i).1.1 k ⊓ cuspFormCharSpace k (inducedChar (j i).2.2)) :=
  ((DirectSum.congrLinearEquiv fun i ↦ summandEquiv k (j i) (hS i)).trans
    (LinearEquiv.ofBijective (DirectSum.coeLinearMap fun i ↦ (summand k χ (j i)).comap S.subtype)
      h)).symm

lemma coe_equivOfIsInternal_symm_lof (i : ι)
    (f : ↥(cuspFormsNew (j i).1.1 k ⊓ cuspFormCharSpace k (inducedChar (j i).2.2))) :
    ((equivOfIsInternal k j hS h).symm (DirectSum.lof ℂ _ _ i f) :
      CuspForm ((Gamma1 N).map (mapGL ℝ)) k) =
        CuspForm.levelRaise (j i).1.2 (Gamma1_map_le_conjAct_scaleGL_of_dvd (j i).2.1) f := by
  rw [equivOfIsInternal, LinearEquiv.symm_symm, LinearEquiv.trans_apply,
    DirectSum.coe_congrLinearEquiv, DirectSum.lmap_lof]
  exact congrArg Subtype.val (DirectSum.coeLinearMap_lof _ i _)

variable [NeZero N]

/-- **`χ_M` is the unique character modulo `M` that induces `χ`** (LMFDB `cmf.oldspace`): for
`cond(χ) ∣ M ∣ N`, a character `ψ` modulo `M` induces `χ` exactly when it is `χ_M`. -/
lemma comp_unitsMap_eq_iff (hM : M ∣ N) (hc : conductor (MulChar.ofUnitHom χ) ∣ M)
    {ψ : (ZMod M)ˣ →* ℂˣ} : ψ.comp (ZMod.unitsMap hM) = χ ↔ ψ = inducedChar hc :=
  ⟨fun h ↦ eq_changeLevel_primitiveCharacter_toUnitHom_of_comp_unitsMap_eq hM h hc,
    fun h ↦ h ▸ inducedChar_comp_unitsMap hM hc⟩

lemma summand_le_cuspFormsOld_inf (q : OldIndex χ) :
    summand k χ q.1 ≤ cuspFormsOld N k ⊓ cuspFormCharSpace k χ := by
  rintro _ ⟨f, hf, rfl⟩
  exact levelRaise_mem_cuspFormsOld_inf_cuspFormCharSpace q.1.2.1 q.2
    (inducedChar_comp_unitsMap _ q.1.2.2).symm hf.2

lemma summand_le_cuspFormsNew (hp : (p.1.1 : ℕ) = N) : summand k χ p ≤ cuspFormsNew N k := by
  rcases p with ⟨⟨M, d⟩, hdM, _⟩
  dsimp only at hp hdM
  subst hp
  have hd : (d : ℕ) = 1 :=
    Nat.dvd_one.mp (Nat.dvd_of_mul_dvd_mul_right M.pos (by rwa [one_mul]))
  rcases PNat.coe_eq_one_iff.mp hd with rfl
  rintro _ ⟨f, hf, rfl⟩
  dsimp only at hf ⊢
  simp only [CuspForm.levelRaiseₗ_apply, PNat.one_coe, CuspForm.levelRaise_one_self]
  exact hf.1

variable (χ) in
/-- **The decomposition `S_k(N, χ) ≃ ⨁_{cond(χ) ∣ M ∣ N} S_k^new(M, χ_M)^{⊕ m_M}`** (LMFDB
`cmf.oldspace`; Diamond–Shurman, Theorem 5.8.3): the summands are indexed by the pairs `(M, d)`
with `d * M ∣ N` and `cond(χ) ∣ M`, `S_k^new(M, χ_M)` occurring once for each divisor `d` of
`N / M` (`card_index_fst_eq`), and the inverse isomorphism is the sum of the maps `ι_d`
(`cuspFormCharSpaceEquiv_symm_lof`). -/
noncomputable def cuspFormCharSpaceEquiv : cuspFormCharSpace k χ ≃ₗ[ℂ]
    ⨁ p : Index χ, ↥(cuspFormsNew p.1.1 k ⊓ cuspFormCharSpace k (inducedChar p.2.2)) :=
  equivOfIsInternal k id (summand_le_cuspFormCharSpace k)
    (isInternal_comap_map_levelRaiseₗ_cuspFormsNew_inf_cuspFormCharSpace N k χ)

/-- **The decomposition of `S_k(N, χ)` is the sum of the maps `ι_d`** (LMFDB `cmf.oldspace`): the
inverse isomorphism maps a newform `f` of `S_k^new(M, χ_M)` in the summand `(M, d)` to `ι_d(f)`. -/
lemma cuspFormCharSpaceEquiv_symm_lof
    (f : ↥(cuspFormsNew p.1.1 k ⊓ cuspFormCharSpace k (inducedChar p.2.2))) :
    (cuspFormCharSpaceEquiv k χ).symm (DirectSum.lof ℂ _ _ p f) = levelRaise k p ⟨f, f.2.2⟩ :=
  Subtype.ext <| coe_equivOfIsInternal_symm_lof k id (summand_le_cuspFormCharSpace k)
    (isInternal_comap_map_levelRaiseₗ_cuspFormsNew_inf_cuspFormCharSpace N k χ) p f

/-- **`S_k^new(M, χ_M)` occurs `m_M` times in the decomposition of `S_k(N, χ)`** (LMFDB
`cmf.oldspace`), `m_M` being the number of divisors of `N / M`, for `cond(χ) ∣ M ∣ N`. -/
lemma card_index_fst_eq (hM : M ∣ N) (hc : conductor (MulChar.ofUnitHom χ) ∣ M) :
    Nat.card {p : Index χ // (p.1.1 : ℕ) = M} = (N / M).divisors.card :=
  have hM₀ : 0 < M := Nat.pos_of_dvd_of_pos hM (NeZero.pos N)
  (Nat.card_congr (
    { toFun := fun p ↦ ⟨p.1.1.2, Nat.mem_divisors.mpr ⟨Nat.dvd_div_of_mul_dvd
        ((dvd_of_eq (by rw [mul_comm, p.2])).trans p.1.2.1),
        (Nat.div_pos (Nat.le_of_dvd (NeZero.pos N) hM) hM₀).ne'⟩⟩
      invFun := fun d ↦ ⟨⟨(⟨M, hM₀⟩, ⟨d, Nat.pos_of_mem_divisors d.2⟩),
        (dvd_of_eq (mul_comm _ _)).trans (Nat.mul_dvd_of_dvd_div hM (Nat.mem_divisors.mp d.2).1),
        hc⟩, rfl⟩
      left_inv := fun p ↦ Subtype.ext <| Subtype.ext <| Prod.ext (PNat.eq p.2.symm) (PNat.eq rfl)
      right_inv := fun _ ↦ rfl } : {p : Index χ // (p.1.1 : ℕ) = M} ≃ (N / M).divisors)).trans
    (Nat.card_eq_finsetCard _)

/-- **`S_k^new(M, χ_M)` occurs `m_M` times in the decomposition of `S_k^old(N, χ)`** (LMFDB
`cmf.oldspace`), for each proper divisor `M` of `N` with `cond(χ) ∣ M`. -/
lemma card_oldIndex_fst_eq (hM : M ∣ N) (hMN : M ≠ N) (hc : conductor (MulChar.ofUnitHom χ) ∣ M) :
    Nat.card {p : OldIndex χ // (p.1.1.1 : ℕ) = M} = (N / M).divisors.card := by
  rw [← card_index_fst_eq hM hc]
  exact Nat.card_congr ((Equiv.subtypeSubtypeEquivSubtypeInter
    (fun p : Index χ ↦ (p.1.1 : ℕ) ≠ N) (fun p ↦ (p.1.1 : ℕ) = M)).trans
      (Equiv.subtypeEquivRight fun _ ↦ and_iff_right_of_imp fun h ↦ h ▸ hMN))

variable (χ) in
/-- **`S_k^old(N, χ)` is spanned by the images `ι_d(S_k^new(M, χ_M))` with `M ≠ N`** (LMFDB
`cmf.oldspace`). -/
lemma iSup_map_levelRaiseₗ_eq_cuspFormsOld_inf :
    ⨆ p : OldIndex χ, summand k χ p.1 = cuspFormsOld N k ⊓ cuspFormCharSpace k χ := by
  have hW : ⨆ p : OldIndex χ, summand k χ p.1 ≤ cuspFormsOld N k ⊓ cuspFormCharSpace k χ :=
    iSup_le (summand_le_cuspFormsOld_inf k)
  refine le_antisymm hW ?_
  have hle : cuspFormCharSpace k χ ≤ (⨆ p : OldIndex χ, summand k χ p.1) ⊔ cuspFormsNew N k := by
    rw [← iSup_map_levelRaiseₗ_cuspFormsNew_inf_cuspFormCharSpace N k χ]
    refine iSup_le fun p ↦ ?_
    by_cases hp : (p.1.1 : ℕ) = N
    · exact le_sup_of_le_right (summand_le_cuspFormsNew k p hp)
    · exact le_sup_of_le_left (le_iSup_of_le ⟨p, hp⟩ le_rfl)
  have hdisj : cuspFormsNew N k ⊓ (cuspFormsOld N k ⊓ cuspFormCharSpace k χ) = ⊥ :=
    eq_bot_iff.mpr ((inf_le_inf_left _ inf_le_left).trans
      (disjoint_cuspFormsOld_cuspFormsNew N k).symm.le_bot)
  exact (le_inf (inf_le_right.trans hle) le_rfl).trans <| by
    rw [sup_inf_assoc_of_le _ hW, hdisj, sup_bot_eq]

variable (χ) in
/-- **`S_k^old(N, χ)` is the internal direct sum of the images `ι_d(S_k^new(M, χ_M))` with
`M ≠ N`** (LMFDB `cmf.oldspace`): the decomposition of `S_k(N, χ)` restricted to the proper
divisors `M` of `N`. -/
lemma isInternal_oldSpace : DirectSum.IsInternal fun p : OldIndex χ ↦
    (summand k χ p.1).comap (cuspFormsOld N k ⊓ cuspFormCharSpace k χ).subtype :=
  DirectSum.isInternal_submodule_comap_subtype
    ((iSupIndep_map_levelRaiseₗ_cuspFormsNew_inf_cuspFormCharSpace N k χ).comp
      Subtype.val_injective)
    (iSup_map_levelRaiseₗ_eq_cuspFormsOld_inf k χ)

variable (χ) in
/-- **The decomposition of `S_k^old(N, χ)`** (LMFDB `cmf.oldspace`): the isomorphism
`S_k^old(N, χ) ≃ ⨁ S_k^new(M, χ_M)` over the pairs `(M, d)` with `M ≠ N`, `S_k^new(M, χ_M)`
occurring once for each divisor `d` of `N / M` (`card_oldIndex_fst_eq`). -/
noncomputable def oldSpaceEquiv : ↥(cuspFormsOld N k ⊓ cuspFormCharSpace k χ) ≃ₗ[ℂ]
    ⨁ p : OldIndex χ, ↥(cuspFormsNew p.1.1.1 k ⊓ cuspFormCharSpace k (inducedChar p.1.2.2)) :=
  equivOfIsInternal k Subtype.val (summand_le_cuspFormsOld_inf k) (isInternal_oldSpace k χ)

end HeckeRing.GL2.OldSpace
