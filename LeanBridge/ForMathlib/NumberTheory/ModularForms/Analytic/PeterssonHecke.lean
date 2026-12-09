import LeanBridge.ForMathlib.MeasureTheory.Group.FundamentalDomainUnfolding
import LeanBridge.ForMathlib.NumberTheory.ModularForms.Analytic.Petersson
import TauCeti.NumberTheory.ModularForms.HeckeSlash.Diamond

/-!
# The Hecke operators are adjoint on a modular form and a cusp form

For `n` coprime to `N`, let `Tₙ` be the double coset operator of `diag(1, n)` on the forms of
weight `k` on `Γ₁(N)` (`HeckeRing.GL2.heckeTNat`, the classical Hecke operator when `n` is
squarefree). Tau Ceti proves that the Petersson adjoint of `Tₙ` on the cusp forms is `⟨n⟩⁻¹ Tₙ`
(`HeckeRing.GL2.peterssonInnerCosets_heckeTCuspNat_left`), from the adjointness of the double
coset operators on cusp forms (`CuspForm.peterssonInnerCosets_trace_translate`). This file proves
the relation `⟪Tₙ f, g⟫ = ⟪f, ⟨n⟩⁻¹ Tₙ g⟫` when `f` is any modular form and `g` a cusp form, the
case that the Eisenstein series need; the Petersson product of `f` and `g` converges in every
weight because `g` is cuspidal. The proof is the same: unfold the trace that defines `[Γ₁ α Γ₂] f`
to an integral over a fundamental domain of `Γ₂ ∩ α⁻¹ Γ₁ α`, move the slash by `α` to the other
side as the slash by its adjugate `α^ι`, and fold back the trace that defines `[Γ₂ α^ι Γ₁] g`.

## Main results

* `ModularForm.peterssonInner_trace_left`: the Petersson integral of the trace to `Γ` of a form
  for `Γ ∩ 𝒢` against a form for `Γ`, over a fundamental domain of `Γ`, is the integral of the
  form itself over a fundamental domain of `Γ ∩ 𝒢`.
* `ModularForm.peterssonInner_trace_translate`: for `det α > 0`, the double coset operator
  `[Γ₁ α Γ₂]` on modular forms is adjoint to `[Γ₂ α^ι Γ₁]` on cusp forms.
* `ModularForm.peterssonScalarProduct_heckeTNat`: for `n` coprime to `N`, a modular form `f` and a
  cusp form `g` of weight `k` on `Γ₁(N)` satisfy `⟪Tₙ f, g⟫ = ⟪f, ⟨n⟩⁻¹ Tₙ g⟫`.

## References

* [F. Diamond and J. Shurman, *A first course in modular forms*][diamondshurman2005],
  Section 5.5.
-/

open MeasureTheory Matrix SpecialLinearGroup UpperHalfPlane ModularGroup CongruenceSubgroup TauCeti
  HeckeRing GLn GL2

open scoped MatrixGroups ModularForm Pointwise

namespace ModularForm

variable {k : ℤ}

/-- **The trace is adjoint to the restriction**: for a subgroup `𝒢` of `GL₂(ℝ)` of finite index
relative to the image of `Γ`, and `Γ' = Γ ∩ 𝒢` containing `-1` when `Γ` does, the Petersson
integral of the trace to `Γ` of a form `h` invariant under `𝒢` against a form `g` invariant under
`Γ`, over a fundamental domain of `Γ`, is the integral of `h` against `g` over a fundamental domain
of `Γ'`, when the latter converges. Tau Ceti's `CuspForm.peterssonInnerCosets_trace_left` is the
case of two cusp forms. -/
lemma peterssonInner_trace_left {𝒢 : Subgroup (GL (Fin 2) ℝ)} {Γ Γ' : Subgroup SL(2, ℤ)}
    [𝒢.IsFiniteRelIndex (Γ.map (mapGL ℝ))] (hΓ' : Γ'.map (mapGL ℝ) = 𝒢 ⊓ Γ.map (mapGL ℝ))
    (hneg : (-1 : SL(2, ℤ)) ∈ Γ → (-1 : SL(2, ℤ)) ∈ Γ') {F F' : Type*} [FunLike F ℍ ℂ]
    [FunLike F' ℍ ℂ] [SlashInvariantFormClass F 𝒢 k]
    [SlashInvariantFormClass F' (Γ.map (mapGL ℝ)) k] (h : F) (g : F')
    (hint : IntegrableOn (petersson k ⇑h ⇑g) (⋃ q : SL(2, ℤ) ⧸ Γ'.withCenter, q.out⁻¹ • fdo)) :
    peterssonInner k (⋃ q : SL(2, ℤ) ⧸ Γ.withCenter, q.out⁻¹ • fdo)
      ⇑(SlashInvariantForm.trace (Γ.map (mapGL ℝ)) h) ⇑g =
        peterssonInner k (⋃ q : SL(2, ℤ) ⧸ Γ'.withCenter, q.out⁻¹ • fdo) ⇑h ⇑g := by
  have : Countable PSL(2, ℤ) :=
    inferInstanceAs (Countable (Quotient (QuotientGroup.leftRel (Subgroup.center SL(2, ℤ)))))
  have hinj : Function.Injective (mapGL ℝ : SL(2, ℤ) →* GL (Fin 2) ℝ) := mapGL_injective
  have hle : Γ' ≤ Γ := (Subgroup.map_le_map_iff_of_injective hinj).mp (hΓ'.trans_le inf_le_right)
  let e : Γ ≃* Γ.map (mapGL ℝ) := Subgroup.equivMapOfInjective Γ (mapGL ℝ) hinj
  have he (y : Γ.map (mapGL ℝ)) : mapGL ℝ ((e.symm y : Γ) : SL(2, ℤ)) = y := by
    rw [← Subgroup.coe_equivMapOfInjective_apply Γ (mapGL ℝ) hinj, MulEquiv.apply_symm_apply]
  have key (y : Γ.map (mapGL ℝ)) : ((e.symm y : Γ) : SL(2, ℤ)) ∈ Γ' ↔ (y : GL (Fin 2) ℝ) ∈ 𝒢 := by
    rw [← Subgroup.mem_map_iff_mem hinj, hΓ', Subgroup.mem_inf, he]
    exact and_iff_left y.property
  let π : Γ →* Γ.map (QuotientGroup.mk' (Subgroup.center SL(2, ℤ))) :=
    (QuotientGroup.mk' (Subgroup.center SL(2, ℤ))).subgroupMap Γ
  have key' (x : Γ) : (π x : PSL(2, ℤ)) ∈ Γ'.map (QuotientGroup.mk' (Subgroup.center SL(2, ℤ))) ↔
      (x : SL(2, ℤ)) ∈ Γ' := by
    refine ⟨fun hx ↦ ?_, fun hx ↦ Subgroup.mem_map_of_mem _ hx⟩
    have hx' : (x : SL(2, ℤ)) ∈ Γ ⊓ Γ'.withCenter := by
      rw [Subgroup.withCenter_def, ← QuotientGroup.ker_mk' (Subgroup.center SL(2, ℤ)),
        ← Subgroup.comap_map_eq]
      exact ⟨x.2, hx⟩
    rwa [Subgroup.inf_withCenter_eq_of_le hle hneg] at hx'
  let : Fintype (Γ.map (mapGL ℝ) ⧸ 𝒢.subgroupOf (Γ.map (mapGL ℝ))) := Fintype.ofFinite _
  have hr : Function.Bijective fun q : Γ.map (mapGL ℝ) ⧸ 𝒢.subgroupOf (Γ.map (mapGL ℝ)) ↦
      (QuotientGroup.mk (π (e.symm q.out))⁻¹⁻¹ :
        Γ.map (QuotientGroup.mk' (Subgroup.center SL(2, ℤ))) ⧸
          (Γ'.map (QuotientGroup.mk' (Subgroup.center SL(2, ℤ)))).subgroupOf
            (Γ.map (QuotientGroup.mk' (Subgroup.center SL(2, ℤ))))) := by
    simp only [inv_inv]
    refine ⟨fun q₁ q₂ hq ↦ ?_, fun z ↦ ?_⟩
    · rw [QuotientGroup.eq, ← map_inv, ← map_mul, Subgroup.mem_subgroupOf, key', ← map_inv,
        ← map_mul, key] at hq
      rw [← QuotientGroup.out_eq' q₁, ← QuotientGroup.out_eq' q₂]
      exact QuotientGroup.eq.mpr hq
    have hπ : Function.Surjective π := MonoidHom.subgroupMap_surjective _ _
    rcases QuotientGroup.mk_surjective z with ⟨x, rfl⟩
    rcases hπ x with ⟨y, rfl⟩
    refine ⟨QuotientGroup.mk (e y), QuotientGroup.eq.mpr ?_⟩
    have hy : (QuotientGroup.mk (e y) : Γ.map (mapGL ℝ) ⧸ 𝒢.subgroupOf (Γ.map (mapGL ℝ))).out⁻¹ *
        e y ∈ 𝒢.subgroupOf (Γ.map (mapGL ℝ)) :=
      QuotientGroup.eq.mp (QuotientGroup.out_eq' _)
    rw [Subgroup.mem_subgroupOf, ← key, map_mul, map_inv, MulEquiv.symm_apply_apply] at hy
    rwa [← map_inv, ← map_mul, Subgroup.mem_subgroupOf, key']
  have hF : IsFundamentalDomain ((Γ'.map (QuotientGroup.mk' (Subgroup.center SL(2, ℤ)))).subgroupOf
      (Γ.map (QuotientGroup.mk' (Subgroup.center SL(2, ℤ)))))
      (⋃ q : SL(2, ℤ) ⧸ Γ'.withCenter, q.out⁻¹ • fdo) := by
    refine isFundamentalDomain_subgroupOf_iff.2 ?_
    rw [inf_of_le_left (Subgroup.map_mono hle)]
    exact isFundamentalDomain_iUnion_out_inv_smul_fdo_withCenter Γ'
  have hφ (x : (Γ'.map (QuotientGroup.mk' (Subgroup.center SL(2, ℤ)))).subgroupOf
      (Γ.map (QuotientGroup.mk' (Subgroup.center SL(2, ℤ))))) (τ : ℍ) :
      petersson k ⇑h ⇑g (x • τ) = petersson k ⇑h ⇑g τ := by
    rcases Subgroup.mem_subgroupOf.mp x.2 with ⟨γ, hγ, hγx⟩
    rw [Subgroup.smul_def, Subgroup.smul_def, ← hγx, QuotientGroup.mk'_apply, pslMk_smul,
      ← petersson_slash_SL, SlashInvariantFormClass.SL_slash_eq g γ (hle hγ), ModularForm.SL_slash,
      SlashInvariantFormClass.slash_action_eq h _ (hΓ' ▸ Subgroup.mem_map_of_mem _ hγ).1]
  have hq (q : Γ.map (mapGL ℝ) ⧸ 𝒢.subgroupOf (Γ.map (mapGL ℝ))) (τ : ℍ) :
      petersson k ⇑h ⇑g ((π (e.symm q.out))⁻¹ • τ) =
        petersson k (SlashInvariantForm.quotientFunc h q) ⇑g τ := by
    have he' : (((e.symm q.out : Γ) : SL(2, ℤ)) : GL (Fin 2) ℝ) = q.out := he q.out
    conv_rhs => rw [← Quotient.out_eq q, SlashInvariantForm.quotientFunc_mk, ← he', ← map_inv,
      ← map_inv, ← ModularForm.SL_slash,
      ← SlashInvariantFormClass.SL_slash_eq g _ (Γ.inv_mem (e.symm q.out).2), petersson_slash_SL]
    rw [← map_inv, Subgroup.smul_def, MonoidHom.subgroupMap_apply_coe, QuotientGroup.mk'_apply,
      pslMk_smul]
    rfl
  rw [peterssonInner_def, peterssonInner_def,
    ← (isFundamentalDomain_iUnion_out_inv_smul_fdo_withCenter Γ).setIntegral_tsum_smul_eq hF hr hφ
      hint]
  congr 1
  funext τ
  rw [tsum_fintype, SlashInvariantForm.coe_trace, Finset.sum_congr rfl fun q _ ↦ hq q τ]
  simp only [petersson, Finset.sum_apply, map_sum, Finset.sum_mul]

/-- **The double coset operators are adjoint**: for finite-index subgroups `Γ₁` and `Γ₂` of
`SL₂(ℤ)` that both contain `-1` or both do not, and `α ∈ GL₂(ℝ)` with `det α > 0`, the double
coset operator `[Γ₁ α Γ₂]`, the trace to `Γ₂` of the slash by `α`, satisfies
`⟪[Γ₁ α Γ₂] f, g⟫_{Γ₂} = ⟪f, [Γ₂ α^ι Γ₁] g⟫_{Γ₁}` for a modular form `f` for `Γ₁` and a cusp
form `g` for `Γ₂`, where `α^ι` is the adjugate of `α`. Both sides converge because `g` is
cuspidal. Tau Ceti's `CuspForm.peterssonInnerCosets_trace_translate` is the case where `f` is a
cusp form too. -/
lemma peterssonInner_trace_translate {Γ₁ Γ₂ : Subgroup SL(2, ℤ)} [Γ₁.FiniteIndex] [Γ₂.FiniteIndex]
    {α : GL (Fin 2) ℝ} (hα : 0 < (α : Matrix (Fin 2) (Fin 2) ℝ).det)
    [(ConjAct.toConjAct α⁻¹ • Γ₁.map (mapGL ℝ)).IsFiniteRelIndex (Γ₂.map (mapGL ℝ))]
    [(ConjAct.toConjAct α.adjugate⁻¹ • Γ₂.map (mapGL ℝ)).IsFiniteRelIndex (Γ₁.map (mapGL ℝ))]
    (hneg : (-1 : SL(2, ℤ)) ∈ Γ₁ ↔ (-1 : SL(2, ℤ)) ∈ Γ₂) (f : ModularForm (Γ₁.map (mapGL ℝ)) k)
    (g : CuspForm (Γ₂.map (mapGL ℝ)) k) :
    peterssonInner k (⋃ q : SL(2, ℤ) ⧸ Γ₂.withCenter, q.out⁻¹ • fdo)
      ⇑(SlashInvariantForm.trace (Γ₂.map (mapGL ℝ)) (SlashInvariantForm.translate f α)) ⇑g =
        peterssonInner k (⋃ q : SL(2, ℤ) ⧸ Γ₁.withCenter, q.out⁻¹ • fdo) ⇑f
          ⇑(SlashInvariantForm.trace (Γ₁.map (mapGL ℝ))
            (SlashInvariantForm.translate g α.adjugate)) := by
  set 𝒢₁ : Subgroup (GL (Fin 2) ℝ) := ConjAct.toConjAct α⁻¹ • Γ₁.map (mapGL ℝ)
  set 𝒢₂ : Subgroup (GL (Fin 2) ℝ) := ConjAct.toConjAct α.adjugate⁻¹ • Γ₂.map (mapGL ℝ)
  have h₁ : (Γ₂ ⊓ 𝒢₁.comap (mapGL ℝ)).map (mapGL ℝ) = 𝒢₁ ⊓ Γ₂.map (mapGL ℝ) := by
    rw [Subgroup.map_inf_comap, inf_comm]
  have h₂ : (Γ₁ ⊓ 𝒢₂.comap (mapGL ℝ)).map (mapGL ℝ) = 𝒢₂ ⊓ Γ₁.map (mapGL ℝ) := by
    rw [Subgroup.map_inf_comap, inf_comm]
  have : (Γ₂ ⊓ 𝒢₁.comap (mapGL ℝ)).FiniteIndex := Subgroup.finiteIndex_inf_comap Γ₂ 𝒢₁ (mapGL ℝ)
  have : (Γ₁ ⊓ 𝒢₂.comap (mapGL ℝ)).FiniteIndex := Subgroup.finiteIndex_inf_comap Γ₁ 𝒢₂ (mapGL ℝ)
  have hneg₀ (a : GL (Fin 2) ℝ) {Γ Γ' : Subgroup SL(2, ℤ)} (h : (-1 : SL(2, ℤ)) ∈ Γ)
      (h' : (-1 : SL(2, ℤ)) ∈ Γ') :
      (-1 : SL(2, ℤ)) ∈ Γ ⊓ (ConjAct.toConjAct a • Γ'.map (mapGL ℝ)).comap (mapGL ℝ) := by
    refine Subgroup.mem_inf.mpr ⟨h, ?_⟩
    rw [Subgroup.mem_comap, mapGL_neg_one,
      Subgroup.mem_conjAct_smul_iff_of_commute (Commute.neg_one_right a)]
    exact ⟨-1, h', mapGL_neg_one⟩
  have hconj : ConjAct.toConjAct α⁻¹ • (Γ₁ ⊓ 𝒢₂.comap (mapGL ℝ)).map (mapGL ℝ) =
      (Γ₂ ⊓ 𝒢₁.comap (mapGL ℝ)).map (mapGL ℝ) := by
    have hmul :
        α⁻¹ * α.adjugate⁻¹ = GeneralLinearGroup.scalar (Fin 2) (GeneralLinearGroup.det α)⁻¹ := by
      rw [GeneralLinearGroup.adjugate_eq_scalar_mul_inv, map_inv]
      group
    have hc : GeneralLinearGroup.scalar (Fin 2) (GeneralLinearGroup.det α)⁻¹ ∈
        Subgroup.center (GL (Fin 2) ℝ) :=
      GeneralLinearGroup.mem_center_iff_val_mem_range_scalar.mpr ⟨_, rfl⟩
    rw [Subgroup.map_inf_comap, Subgroup.map_inf_comap, Subgroup.smul_inf, ← mul_smul, ← map_mul,
      hmul, Subgroup.conjAct_pointwise_smul_eq_self (Subgroup.center_le_normalizer _ hc),
      inf_comm (Γ₂.map (mapGL ℝ)), inf_comm]
  have hC : peterssonInner k (⋃ q : SL(2, ℤ) ⧸ (Γ₂ ⊓ 𝒢₁.comap (mapGL ℝ)).withCenter, q.out⁻¹ • fdo)
      (⇑f ∣[k] α) ⇑g = peterssonInner k
        (⋃ q : SL(2, ℤ) ⧸ (Γ₁ ⊓ 𝒢₂.comap (mapGL ℝ)).withCenter, q.out⁻¹ • fdo) ⇑f
          (⇑g ∣[k] α.adjugate) := by
    rw [peterssonInner_slash_left_adjugate k hα]
    exact peterssonInner_eq_of_isFundamentalDomain k
      (ModularForm.restrict (h₂.trans_le inf_le_right) f)
      (CuspForm.restrict (h₂.trans_le inf_le_left) (CuspForm.translate g α.adjugate))
      (isFundamentalDomain_smul_of_inv_conjAct_eq hconj
        (isFundamentalDomain_iUnion_out_inv_smul_fdo_withCenter _))
      (isFundamentalDomain_iUnion_out_inv_smul_fdo_withCenter _)
  have hint₁ : IntegrableOn (petersson k ⇑(SlashInvariantForm.translate f α) ⇑g)
      (⋃ q : SL(2, ℤ) ⧸ (Γ₂ ⊓ 𝒢₁.comap (mapGL ℝ)).withCenter, q.out⁻¹ • fdo) :=
    integrableOn_finite_iUnion.mpr fun q ↦ (integrableOn_petersson_sl_smul_fd_right k _
      (ModularForm.restrict (h₁.trans_le inf_le_left) (ModularForm.translate f α))
      (CuspForm.restrict (h₁.trans_le inf_le_right) g) _).mono_set (Set.smul_set_mono fdo_subset_fd)
  have hint₂ : IntegrableOn (petersson k ⇑(SlashInvariantForm.translate g α.adjugate) ⇑f)
      (⋃ q : SL(2, ℤ) ⧸ (Γ₁ ⊓ 𝒢₂.comap (mapGL ℝ)).withCenter, q.out⁻¹ • fdo) :=
    integrableOn_finite_iUnion.mpr fun q ↦ (integrableOn_petersson_sl_smul_fd_left k _
      (CuspForm.restrict (h₂.trans_le inf_le_left) (CuspForm.translate g α.adjugate))
      (ModularForm.restrict (h₂.trans_le inf_le_right) f) _).mono_set
        (Set.smul_set_mono fdo_subset_fd)
  rw [peterssonInner_trace_left h₁ (fun h ↦ hneg₀ _ h (hneg.mpr h)) _ g hint₁,
    SlashInvariantForm.coe_translate, hC,
    ← peterssonInner_conj_symm k (⋃ q : SL(2, ℤ) ⧸ Γ₁.withCenter, q.out⁻¹ • fdo),
    peterssonInner_trace_left h₂ (fun h ↦ hneg₀ _ h (hneg.mp h)) _ f hint₂,
    SlashInvariantForm.coe_translate, peterssonInner_conj_symm]

/-- **The adjoint of `Tₙ`**: for `n` coprime to `N`, a modular form `f` and a cusp form `g` of
weight `k` on `Γ₁(N)` satisfy `⟪Tₙ f, g⟫ = ⟪f, ⟨n⟩⁻¹ Tₙ g⟫` for the Petersson scalar product (LMFDB
`cmf.petersson_scalar_product`), which converges in every weight because `g` is cuspidal. Here
`Tₙ` is the double coset operator of `diag(1, n)`, the classical Hecke operator when `n` is
squarefree. Tau Ceti's `HeckeRing.GL2.peterssonInnerCosets_heckeTCuspNat_left` is the case where
`f` is a cusp form too. -/
lemma peterssonScalarProduct_heckeTNat {N n : ℕ} [NeZero N] [NeZero n] (hn : n.Coprime N)
    (f : ModularForm ((Gamma1 N).map (mapGL ℝ)) k) (g : CuspForm ((Gamma1 N).map (mapGL ℝ)) k) :
    peterssonScalarProduct (heckeTNat k n f) g = peterssonScalarProduct f
      (diamondOpCusp k (ZMod.unitOfCoprime n hn)⁻¹ (heckeTCuspNat k n g)) := by
  have hδ : natDiagGL 2 ![1, n] ∈ DoubleCoset.doubleCoset ((diagCosetGamma1 N n).out : GL (Fin 2) ℚ)
      ((Gamma1 N).map (mapGL ℚ)) ((Gamma1 N).map (mapGL ℚ)) := by
    rw [doubleCoset_out_diagCosetGamma1_eq_doubleCoset_natDiagGL]
    exact DoubleCoset.mem_doubleCoset_self _ _ _
  have : Finite (DoubleCoset.DecompQuotient ((Gamma1 N).map (mapGL ℚ)) ((Gamma1 N).map (mapGL ℚ))
      (natDiagGL 2 ![1, n])⁻¹) :=
    finite_decompQuotient_inv_of_mem_doubleCoset hδ
  have : (ConjAct.toConjAct (GeneralLinearGroup.map (algebraMap ℚ ℝ) (natDiagGL 2 ![1, n]))⁻¹ •
      (Gamma1 N).map (mapGL ℝ)).IsFiniteRelIndex ((Gamma1 N).map (mapGL ℝ)) := by
    rw [← Subgroup.map_mapGL (S := ℚ) (Gamma1 N)]
    exact isFiniteRelIndex_ratCast_conj
  have : (ConjAct.toConjAct
      (GeneralLinearGroup.map (algebraMap ℚ ℝ) (natDiagGL 2 ![1, n])).adjugate⁻¹ •
        (Gamma1 N).map (mapGL ℝ)).IsFiniteRelIndex ((Gamma1 N).map (mapGL ℝ)) :=
    isFiniteRelIndex_adjugate_natDiagGL hn
  have hdet : 0 < ((GeneralLinearGroup.map (algebraMap ℚ ℝ) (natDiagGL 2 ![1, n]) :
      GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ).det := by
    have h : GeneralLinearGroup.map (algebraMap ℚ ℝ) (natDiagGL 2 ![1, n]) ∈ GLPos (Fin 2) ℝ :=
      (GeneralLinearGroup.map_mem_glpos_iff (f := algebraMap ℚ ℝ)
        Rat.cast_strictMono.monotone).mpr (posDetInt_le_glpos 2 (natDiagGL_mem_posDetInt 2 ![1, n]))
    rwa [mem_glpos] at h
  have hf : ⇑(heckeTNat k n f) = ⇑(SlashInvariantForm.trace ((Gamma1 N).map (mapGL ℝ))
      (SlashInvariantForm.translate f
        (GeneralLinearGroup.map (algebraMap ℚ ℝ) (natDiagGL 2 ![1, n])))) := by
    rw [coe_heckeTNat]
    exact heckeSlashSum_eq_coe_trace_translate k (diagCosetGamma1 N n) hδ
      (Subgroup.map_mapGL (Gamma1 N)) (Subgroup.map_mapGL (Gamma1 N)) f
  rw [peterssonScalarProduct, peterssonScalarProduct, hf, ModularFormClass.coe_modularForm,
    ModularFormClass.coe_modularForm, ← peterssonInner_conj_symm,
    peterssonInner_trace_translate hdet Iff.rfl, peterssonInner_conj_symm,
    ← trace_translate_adjugate_natDiagGL_eq_diamondOpCusp_heckeTCuspNat k hn g]
  rfl

end ModularForm
