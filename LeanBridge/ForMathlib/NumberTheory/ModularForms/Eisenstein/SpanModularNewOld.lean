import LeanBridge.ForMathlib.NumberTheory.ModularForms.Eisenstein.SpanNewOld

/-!
# The old and new subspaces of `M_k(N, χ)`, and the Petersson complement of the cusp forms

The old subspace `M_k^old(N, χ)` of the space `M_k(N, χ)` of modular forms of weight `k ≥ 1`, level
`N` and character `χ` is the span of the images of the maps `M_k(M, χ_M) → M_k(N, χ)`,
`f(z) ↦ f(d z)`, for the proper divisors `M` of `N`, the characters `χ_M` modulo `M` inducing `χ`
and the divisors `d` of `N / M` (LMFDB `cmf.subspaces`; LeanBridge's `ModularForm.modFormsOld`).
With the Eisenstein subspace `E_k(N, χ)` read as the span of the Eisenstein series
(`ModularForm.eisensteinSpan`, as LMFDB `cmf.subspaces` describes it), this file proves the
decompositions of the LMFDB's knowl `cmf.new_subspaces`:

* `M_k^old(N, χ) = E_k^old(N, χ) ⊕ S_k^old(N, χ)`: write each form of a lower level `M` as an
  Eisenstein form plus a cusp form (`M_k(M, χ_M) = E_k(M, χ_M) ⊕ S_k(M, χ_M)`) and raise both;
* `M_k^new(N, χ) = E_k^new(N, χ) ⊕ S_k^new(N, χ)`, the new cusp forms being Tau Ceti's
  `TauCeti.cuspFormsNew`, the Petersson-orthogonal complement of the old ones;
* `M_k(N, χ) = M_k^old(N, χ) ⊕ M_k^new(N, χ)`, from `M_k(N, χ) = E_k(N, χ) ⊕ S_k(N, χ)`,
  `E_k(N, χ) = E_k^new(N, χ) ⊕ E_k^old(N, χ)` (`Eisenstein/SpanNewOld.lean`) and Tau Ceti's
  `S_k(N, χ) = S_k^old(N, χ) ⊕ S_k^new(N, χ)`.

It also shows that the old parts of `E_k(N, χ)` and `S_k(N, χ)` are their intersections with
`M_k^old(N, χ)`, as the LMFDB's knowl `cmf.subspaces` implies.

The LMFDB's knowl `cmf.eisenstein_form` defines the Eisenstein subspace as the Petersson-orthogonal
complement of the cusp forms, LeanBridge's `ModularForm.eisensteinFormCharSpace`. Both are
complements of `S_k(N, χ)` in `M_k(N, χ)`, so the projection along the cusp forms is an isomorphism
between them (`eisensteinSpanEquivPetersson`), and they are equal exactly when every Eisenstein
series is Petersson-orthogonal to the cusp forms
(`comap_eisensteinSpan_eq_eisensteinFormCharSpace_iff`). That orthogonality is proved in every
weight `k ≥ 1` (`ModularForm.charIndexSeries_mem_eisensteinFormSubmodule_of_ne_zero`,
`Eisenstein/HeckeOrthogonal.lean`), so the two subspaces are equal
(`ModularForm.comap_eisensteinSpan_eq_eisensteinFormCharSpace_of_ne_zero`); in weight at least `3`
this is also proved by unfolding (`ModularForm.comap_eisensteinSpan_eq_eisensteinFormCharSpace`).

## Main definitions

* `ModularForm.cuspFormsOldCharSpace`, `ModularForm.cuspFormsNewCharSpace` (LMFDB `cmf.newspace`):
  the old and new cusp forms `S_k^old(N, χ)` and `S_k^new(N, χ)`, inside `M_k(Γ₁(N))`.
* `ModularForm.modFormsNew` (LMFDB `cmf.new_subspaces`): the new subspace
  `M_k^new(N, χ) = E_k^new(N, χ) ⊕ S_k^new(N, χ)`.
* `ModularForm.eisensteinSpanEquivPetersson`: the projection along the cusp forms from the span of
  the Eisenstein series onto the Petersson-orthogonal complement of the cusp forms.

## Main results

* `ModularForm.eisensteinSpanOld_sup_cuspFormsOldCharSpace` and
  `ModularForm.disjoint_eisensteinSpanOld_cuspFormsOldCharSpace` (LMFDB `cmf.new_subspaces`):
  `M_k^old(N, χ) = E_k^old(N, χ) ⊕ S_k^old(N, χ)`.
* `ModularForm.eisensteinSpan_inf_modFormsOld` (LMFDB `cmf.subspaces`):
  `E_k(N, χ) ∩ M_k^old(N, χ) = E_k^old(N, χ)`.
* `ModularForm.map_cuspFormCharSpace_inf_modFormsOld` (LMFDB `cmf.subspaces`):
  `S_k(N, χ) ∩ M_k^old(N, χ) = S_k^old(N, χ)`.
* `ModularForm.disjoint_eisensteinSpanNew_cuspFormsNewCharSpace` (LMFDB `cmf.new_subspaces`): the
  sum `E_k^new(N, χ) + S_k^new(N, χ)` is direct.
* `ModularForm.modFormsOld_sup_modFormsNew` and `ModularForm.disjoint_modFormsOld_modFormsNew`
  (LMFDB `cmf.new_subspaces`): `M_k(N, χ) = M_k^old(N, χ) ⊕ M_k^new(N, χ)`.
* `ModularForm.comap_eisensteinSpan_eq_eisensteinFormCharSpace_iff`: the span of the Eisenstein
  series is the Petersson-orthogonal complement of the cusp forms if and only if the series are
  Petersson-orthogonal to the cusp forms.
* `ModularForm.sub_eisensteinSpanEquivPetersson_mem`: an Eisenstein form and its projection onto the
  Petersson complement differ by a cusp form.

## References

* [F. Diamond and J. Shurman, *A first course in modular forms*][diamondshurman2005],
  Sections 4.5–4.8 and 5.6.
-/

open Matrix SpecialLinearGroup UpperHalfPlane CongruenceSubgroup TauCeti EisensteinSeries

open scoped MatrixGroups ModularForm

namespace ModularForm

variable {N k : ℕ} [NeZero N] (χ : (ZMod N)ˣ →* ℂˣ)

variable (k) in
/-- The **old cusp forms** `S_k^old(N, χ)` (LMFDB `cmf.newspace`) of weight `k`, level `N` and
character `χ`, Tau Ceti's old cusp forms `TauCeti.cuspFormsOld` of character `χ`, as a subspace of
`M_k(Γ₁(N))`. They span the images of the maps `S_k(M, χ_M) → S_k(N, χ)`, `f(z) ↦ f(d z)`, for the
proper divisors `M` of `N` (`TauCeti.cuspFormsOld_inf_cuspFormCharSpace_eq_iSup`). -/
noncomputable def cuspFormsOldCharSpace : Submodule ℂ (ModularForm ((Gamma1 N).map (mapGL ℝ)) k) :=
  (cuspFormsOld N k ⊓ cuspFormCharSpace k χ).map CuspForm.toModularFormₗ

variable (k) in
/-- The **new cusp forms** `S_k^new(N, χ)` (LMFDB `cmf.newspace`) of weight `k`, level `N` and
character `χ`, Tau Ceti's new cusp forms `TauCeti.cuspFormsNew` of character `χ`, the
Petersson-orthogonal complement of the old ones in `S_k(N, χ)`
(`TauCeti.cuspFormsNew_inf_cuspFormCharSpace`), as a subspace of `M_k(Γ₁(N))`. -/
noncomputable def cuspFormsNewCharSpace : Submodule ℂ (ModularForm ((Gamma1 N).map (mapGL ℝ)) k) :=
  (cuspFormsNew N k ⊓ cuspFormCharSpace k χ).map CuspForm.toModularFormₗ

lemma cuspFormsOldCharSpace_le :
    cuspFormsOldCharSpace k χ ≤ (cuspFormCharSpace k χ).map CuspForm.toModularFormₗ :=
  Submodule.map_mono inf_le_right

lemma cuspFormsNewCharSpace_le :
    cuspFormsNewCharSpace k χ ≤ (cuspFormCharSpace k χ).map CuspForm.toModularFormₗ :=
  Submodule.map_mono inf_le_right

lemma eisensteinSpanOld_le_modFormsOld : eisensteinSpanOld k χ ≤ modFormsOld k χ :=
  iSup_mono fun M ↦ iSup_mono fun _ ↦ iSup_mono fun h ↦ iSup_mono fun _ ↦ iSup_mono fun _ ↦
    have : NeZero M := NeZero.of_dvd (dvd_of_mul_left_dvd h.1)
    Submodule.map_mono (eisensteinSpan_le_modFormCharSpace _)

lemma modFormsOld_le_sup (hk : k ≠ 0) :
    modFormsOld k χ ≤ eisensteinSpanOld k χ ⊔ cuspFormsOldCharSpace k χ := by
  refine iSup_le fun M ↦ iSup_le fun d ↦ iSup_le fun h ↦ iSup_le fun ψ ↦ iSup_le fun hχ ↦ ?_
  have : NeZero d := NeZero.of_dvd (dvd_of_mul_right_dvd h.1)
  have : NeZero M := NeZero.of_dvd (dvd_of_mul_left_dvd h.1)
  rintro _ ⟨f, hf, rfl⟩
  rw [← eisensteinSpan_sup_map_cuspFormCharSpace ψ hk] at hf
  rcases Submodule.mem_sup.mp hf with ⟨e, he, _, ⟨c, hc, rfl⟩, rfl⟩
  subst hχ
  rw [map_add, ModularForm.levelRaiseₗ_apply, ModularForm.levelRaiseₗ_apply]
  refine Submodule.add_mem_sup (levelRaise_mem_eisensteinSpanOld h.1 h.2 he)
    ⟨_, levelRaise_mem_cuspFormsOld_inf_cuspFormCharSpace h.1 h.2 rfl hc, ?_⟩
  ext z
  simp

/-- **The old subspace is the sum of the old Eisenstein forms and the old cusp forms**
(LMFDB `cmf.new_subspaces`): in every weight `k ≥ 1`,
`M_k^old(N, χ) = E_k^old(N, χ) + S_k^old(N, χ)`, with `M_k^old(N, χ)` the span of the raised forms
of lower level (LMFDB `cmf.subspaces`). -/
lemma eisensteinSpanOld_sup_cuspFormsOldCharSpace (hk : k ≠ 0) :
    eisensteinSpanOld k χ ⊔ cuspFormsOldCharSpace k χ = modFormsOld k χ :=
  (sup_le (eisensteinSpanOld_le_modFormsOld χ) (map_cuspFormsOld_inf_le_modFormsOld k χ)).antisymm
    (modFormsOld_le_sup χ hk)

/-- **The old Eisenstein forms and the old cusp forms meet only in `0`**, in every weight
`k ≥ 1`. -/
lemma disjoint_eisensteinSpanOld_cuspFormsOldCharSpace (hk : k ≠ 0) :
    Disjoint (eisensteinSpanOld k χ) (cuspFormsOldCharSpace k χ) :=
  (disjoint_eisensteinSpan_map_cuspFormCharSpace χ hk).mono
    (eisensteinSpanOld_le_eisensteinSpan χ) (cuspFormsOldCharSpace_le χ)

/-- **The old Eisenstein forms are the Eisenstein forms that are old** (LMFDB `cmf.subspaces`): in
every weight `k ≥ 1`, `E_k(N, χ) ∩ M_k^old(N, χ) = E_k^old(N, χ)`. -/
lemma eisensteinSpan_inf_modFormsOld (hk : k ≠ 0) :
    eisensteinSpan k χ ⊓ modFormsOld k χ = eisensteinSpanOld k χ := by
  refine le_antisymm (fun f ⟨hfE, hfold⟩ ↦ ?_)
    (le_inf (eisensteinSpanOld_le_eisensteinSpan χ) (eisensteinSpanOld_le_modFormsOld χ))
  rw [← eisensteinSpanOld_sup_cuspFormsOldCharSpace χ hk] at hfold
  rcases Submodule.mem_sup.mp hfold with ⟨e, he, s, hs, rfl⟩
  have hs0 : s = 0 := Submodule.disjoint_def.mp (disjoint_eisensteinSpan_map_cuspFormCharSpace χ hk)
    s (by simpa using sub_mem hfE (eisensteinSpanOld_le_eisensteinSpan χ he))
    (cuspFormsOldCharSpace_le χ hs)
  rwa [hs0, add_zero]

/-- **The old cusp forms are the cusp forms that are old** (LMFDB `cmf.subspaces`): in every weight
`k ≥ 1`, `S_k(N, χ) ∩ M_k^old(N, χ) = S_k^old(N, χ)`. -/
lemma map_cuspFormCharSpace_inf_modFormsOld (hk : k ≠ 0) : (cuspFormCharSpace k χ).map
    CuspForm.toModularFormₗ ⊓ modFormsOld k χ = cuspFormsOldCharSpace k χ := by
  refine le_antisymm (fun f ⟨hfS, hfold⟩ ↦ ?_)
    (le_inf (cuspFormsOldCharSpace_le χ) (map_cuspFormsOld_inf_le_modFormsOld k χ))
  rw [← eisensteinSpanOld_sup_cuspFormsOldCharSpace χ hk] at hfold
  rcases Submodule.mem_sup.mp hfold with ⟨e, he, s, hs, rfl⟩
  have he0 : e = 0 := Submodule.disjoint_def.mp (disjoint_eisensteinSpan_map_cuspFormCharSpace χ hk)
    e (eisensteinSpanOld_le_eisensteinSpan χ he)
    (by simpa using sub_mem hfS (cuspFormsOldCharSpace_le χ hs))
  rwa [he0, zero_add]

variable (k) in
/-- The **new subspace** `M_k^new(N, χ)` (LMFDB `cmf.new_subspaces`) of weight `k ≥ 1`, level `N`
and character `χ`: `E_k^new(N, χ) ⊕ S_k^new(N, χ)`, the sum of the new Eisenstein subspace
(`eisensteinSpanNew`, spanned by the new Eisenstein series) and of the new cusp forms
(`cuspFormsNewCharSpace`). The sum is direct (`disjoint_eisensteinSpanNew_cuspFormsNewCharSpace`),
and `M_k(N, χ)` is the direct sum of `M_k^old(N, χ)` and `M_k^new(N, χ)`
(`modFormsOld_sup_modFormsNew`, `disjoint_modFormsOld_modFormsNew`). -/
noncomputable def modFormsNew : Submodule ℂ (ModularForm ((Gamma1 N).map (mapGL ℝ)) k) :=
  eisensteinSpanNew k χ ⊔ cuspFormsNewCharSpace k χ

/-- **The new subspace is a direct sum** (LMFDB `cmf.new_subspaces`): in every weight `k ≥ 1`, the
new Eisenstein forms and the new cusp forms meet only in `0`. -/
lemma disjoint_eisensteinSpanNew_cuspFormsNewCharSpace (hk : k ≠ 0) :
    Disjoint (eisensteinSpanNew k χ) (cuspFormsNewCharSpace k χ) :=
  (disjoint_eisensteinSpan_map_cuspFormCharSpace χ hk).mono
    (eisensteinSpanNew_le_eisensteinSpan χ) (cuspFormsNewCharSpace_le χ)

/-- **The old and new subspaces span `M_k(N, χ)`** (LMFDB `cmf.new_subspaces`): in every weight
`k ≥ 1`, `M_k(N, χ) = M_k^old(N, χ) + M_k^new(N, χ)`. -/
lemma modFormsOld_sup_modFormsNew (hk : k ≠ 0) :
    modFormsOld k χ ⊔ modFormsNew k χ = modFormCharSpace k χ := by
  rw [← eisensteinSpanOld_sup_cuspFormsOldCharSpace χ hk, modFormsNew, sup_sup_sup_comm,
    sup_comm (eisensteinSpanOld k χ), eisensteinSpanNew_sup_eisensteinSpanOld,
    cuspFormsOldCharSpace, cuspFormsNewCharSpace, ← Submodule.map_sup,
    sup_cuspFormsOld_cuspFormsNew_inf_cuspFormCharSpace,
    eisensteinSpan_sup_map_cuspFormCharSpace χ hk]

/-- **The old and new subspaces meet only in `0`** (LMFDB `cmf.new_subspaces`): in every weight
`k ≥ 1`, the sum `M_k(N, χ) = M_k^old(N, χ) + M_k^new(N, χ)` is direct. -/
lemma disjoint_modFormsOld_modFormsNew (hk : k ≠ 0) :
    Disjoint (modFormsOld k χ) (modFormsNew k χ) := by
  rw [← eisensteinSpanOld_sup_cuspFormsOldCharSpace χ hk, modFormsNew, Submodule.disjoint_def]
  intro f h₁ h₂
  rcases Submodule.mem_sup.mp h₁ with ⟨e₁, he₁, s₁, hs₁, rfl⟩
  rcases Submodule.mem_sup.mp h₂ with ⟨e₂, he₂, s₂, hs₂, h⟩
  have hes : e₁ - e₂ = s₂ - s₁ := by
    linear_combination (norm := module) -h
  have he : e₁ - e₂ = 0 := Submodule.disjoint_def.mp
    (disjoint_eisensteinSpan_map_cuspFormCharSpace χ hk) _ (sub_mem
      (eisensteinSpanOld_le_eisensteinSpan χ he₁) (eisensteinSpanNew_le_eisensteinSpan χ he₂))
    (hes ▸ sub_mem (cuspFormsNewCharSpace_le χ hs₂) (cuspFormsOldCharSpace_le χ hs₁))
  rw [sub_eq_zero] at he
  subst he
  have hs : s₁ = s₂ := (add_left_cancel h).symm
  subst hs
  rw [Submodule.disjoint_def.mp (disjoint_eisensteinSpanNew_eisensteinSpanOld χ) e₁ he₂ he₁,
    Submodule.disjoint_def.mp (Submodule.disjoint_map CuspForm.toModularFormₗ_injective
      (disjoint_cuspFormsOld_cuspFormsNew_inf_cuspFormCharSpace N k χ)) s₁ hs₁ hs₂, add_zero]

/-- **The span of the Eisenstein series is the Petersson complement of the cusp forms exactly when
the series are orthogonal to the cusp forms**: in every weight `k ≥ 1`, the Eisenstein subspace
`E_k(N, χ)` spanned by the Eisenstein series (LMFDB `cmf.subspaces`) is the Petersson-orthogonal
complement of the cusp forms in `M_k(N, χ)` (LMFDB `cmf.eisenstein_form`, LeanBridge's
`ModularForm.eisensteinFormCharSpace`) if and only if every Eisenstein series of character `χ` is
Petersson-orthogonal to every cusp form on `Γ₁(N)`. -/
lemma comap_eisensteinSpan_eq_eisensteinFormCharSpace_iff (hk : k ≠ 0) : (eisensteinSpan k χ).comap
    (modFormCharSpace k χ).subtype = eisensteinFormCharSpace k χ ↔ ∀ a : CharIndex N k,
    a.nebentypus = χ → ∀ g : CuspForm ((Gamma1 N).map (mapGL ℝ)) k, peterssonScalarProduct
    (charIndexSeries a) g = 0 := by
  refine ⟨fun h a ha g ↦ ?_, fun h ↦ ?_⟩
  · have hmem : (⟨charIndexSeries a, ha ▸ charIndexSeries_mem_modFormCharSpace a⟩ :
        modFormCharSpace k χ) ∈ eisensteinFormCharSpace k χ := by
      rw [← h]
      exact Submodule.subset_span ⟨a, ha, rfl⟩
    exact mem_eisensteinFormSubmodule_iff.mp hmem g
  have hle :
      (eisensteinSpan k χ).comap (modFormCharSpace k χ).subtype ≤ eisensteinFormCharSpace k χ := by
    refine Submodule.comap_mono (Submodule.span_le.mpr ?_)
    rintro _ ⟨a, ha, rfl⟩
    exact mem_eisensteinFormSubmodule_iff.mpr (h a ha)
  exact (isCompl_comap_eisensteinSpan χ hk).left_unique_of_le
    (isCompl_eisensteinFormCharSpace_range_cuspToModFormCharSpace χ) hle

/-- The **projection of the Eisenstein subspace onto the Petersson complement**: the span
`E_k(N, χ)` of the Eisenstein series (LMFDB `cmf.subspaces`) and the Petersson-orthogonal complement
of the cusp forms (LMFDB `cmf.eisenstein_form`, LeanBridge's `ModularForm.eisensteinFormCharSpace`)
are both complements of `S_k(N, χ)` in `M_k(N, χ)` for `k ≥ 1`, and the projection along
`S_k(N, χ)` is an isomorphism from the first onto the second: each form and its image differ by a
cusp form (`sub_eisensteinSpanEquivPetersson_mem`). The two are in fact equal
(`ModularForm.comap_eisensteinSpan_eq_eisensteinFormCharSpace_of_ne_zero`) and the projection is the
identity. -/
noncomputable def eisensteinSpanEquivPetersson (hk : k ≠ 0) :
    (eisensteinSpan k χ).comap (modFormCharSpace k χ).subtype ≃ₗ[ℂ] eisensteinFormCharSpace k χ :=
  (Submodule.quotientEquivOfIsCompl _ _ (isCompl_comap_eisensteinSpan χ hk).symm).symm.trans
    (Submodule.quotientEquivOfIsCompl _ _
      (isCompl_eisensteinFormCharSpace_range_cuspToModFormCharSpace χ).symm)

/-- **An Eisenstein form and its Petersson projection differ by a cusp form**: for `f` in the span
of the Eisenstein series, `f - eisensteinSpanEquivPetersson f ∈ S_k(N, χ)`. -/
lemma sub_eisensteinSpanEquivPetersson_mem (hk : k ≠ 0)
    (f : (eisensteinSpan k χ).comap (modFormCharSpace k χ).subtype) : (f : modFormCharSpace k χ) -
      eisensteinSpanEquivPetersson χ hk f ∈ LinearMap.range (cuspToModFormCharSpace k χ) := by
  rw [← Submodule.ker_mkQ (LinearMap.range (cuspToModFormCharSpace k χ)), LinearMap.mem_ker,
    map_sub, sub_eq_zero, Submodule.mkQ_apply, Submodule.mkQ_apply, eisensteinSpanEquivPetersson,
    LinearEquiv.trans_apply, Submodule.mk_quotientEquivOfIsCompl_apply,
    Submodule.quotientEquivOfIsCompl_symm_apply]

end ModularForm
