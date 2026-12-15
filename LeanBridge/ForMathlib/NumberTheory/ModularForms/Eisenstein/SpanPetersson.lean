import LeanBridge.ForMathlib.NumberTheory.ModularForms.Eisenstein.HeckeOrthogonal
import LeanBridge.ForMathlib.NumberTheory.ModularForms.Eisenstein.PeterssonOrthogonal

/-!
# The span of the Eisenstein series is the Petersson complement of the cusp forms

The LMFDB describes the Eisenstein subspace `E_k(N, χ)` of the space `M_k(N, χ)` of modular forms of
weight `k`, level `N` and character `χ` in two ways: as the span of the Eisenstein series (LMFDB
`cmf.subspaces`, LeanBridge's `ModularForm.eisensteinSpan`), and as the orthogonal complement of
the cusp forms under the Petersson scalar product (LMFDB `cmf.eisenstein_form`, LeanBridge's
`ModularForm.eisensteinFormCharSpace`). This file proves that in weight `k ≥ 3` the two are equal,
at every level `N` and for every character `χ`; `Eisenstein/HeckeOrthogonal.lean` proves it in every
weight `k ≥ 1` with the Hecke operators.

Each Eisenstein series `E_k^{ψ, φ}(t z)` of level `N` (Tau Ceti's
`TauCeti.EisensteinSeries.CharIndex.form`) is, as a function, also an Eisenstein series of level
`3 N`, and restricted to the principal congruence subgroup `Γ(3 N)` it is a linear combination of
Mathlib's Eisenstein series of level `Γ(3 N)` (Tau Ceti's
`TauCeti.EisensteinSeries.CharIndex.form_mem_congruenceEisensteinSubspace`). These are
Petersson-orthogonal to the cusp forms, by the unfolding of `Eisenstein/PeterssonOrthogonal.lean`
(the level `3 N ≥ 3` makes `Γ(3 N)` act on the upper half-plane without kernel), and the Petersson
products for `Γ₁(N)` and for its subgroup `Γ(3 N)` vanish together. So every Eisenstein series is
Petersson-orthogonal to the cusp forms on `Γ₁(N)`, which identifies the two subspaces
(`ModularForm.comap_eisensteinSpan_eq_eisensteinFormCharSpace_iff`), and also the whole Eisenstein
subspace of `M_k(Γ₁(N))` spanned by the series with the Petersson complement of the cusp forms.

In every weight `k ≥ 1` and at every level, the old Eisenstein subspace built from the Petersson
complements is then the one built from the spans, and the new Eisenstein subspace lies in the
Petersson complement: the statements of LMFDB `cmf.subspaces`, `cmf.eisenstein_newspace` and
`cmf.new_subspaces` proved for the span hold for the Petersson complement.

## Main results

* `ModularForm.congruenceEisensteinSubspace_Gamma1_eq_eisensteinFormSubmodule`: in weight `k ≥ 3`,
  the Eisenstein subspace of `M_k(Γ₁(N))` spanned by the Eisenstein series is the Petersson
  complement of the cusp forms.
* `ModularForm.charIndexSeries_mem_eisensteinFormSubmodule`: in weight `k ≥ 3`, every Eisenstein
  series `E_k^{ψ, φ}(t z)` is Petersson-orthogonal to the cusp forms on `Γ₁(N)`.
* `ModularForm.comap_eisensteinSpan_eq_eisensteinFormCharSpace` (LMFDB `cmf.subspaces`,
  `cmf.eisenstein_form`): in weight `k ≥ 3`, the span `E_k(N, χ)` of the Eisenstein series is the
  Petersson complement of the cusp forms in `M_k(N, χ)`.
* `ModularForm.eisensteinSpan_eq_eisensteinFormSubmodule_inf`: the same, inside `M_k(Γ₁(N))`.
* `ModularForm.eisensteinSpanNew_le_eisensteinFormSubmodule` (LMFDB `cmf.eisenstein_newspace`): in
  every weight `k ≥ 1`, the new Eisenstein forms are Petersson-orthogonal to the cusp forms.
* `ModularForm.eisensteinFormsOld_eq_eisensteinSpanOld` (LMFDB `cmf.eisenstein_newspace`,
  `cmf.new_subspaces`): in every weight `k ≥ 1`, the old Eisenstein subspace built from the
  Petersson complements is the one built from the spans.

## References

* [F. Diamond and J. Shurman, *A first course in modular forms*][diamondshurman2005],
  Sections 4.5 and 5.4.
-/

open CongruenceSubgroup TauCeti EisensteinSeries

namespace ModularForm

variable {N k : ℕ} [NeZero N]

section Gamma1

variable (hk : 3 ≤ (k : ℤ))

lemma charIndex_form_mem_eisensteinFormSubmodule (a : CharIndex N k) :
    a.form hk ∈ eisensteinFormSubmodule (Gamma1 N) k := by
  have hle : Gamma (3 * N) ≤ Gamma1 N :=
    (Gamma_le_Gamma_of_dvd (dvd_mul_left N 3)).trans (Gamma_le_Gamma1 N)
  have h : ((charIndexRaise a a.t (a.level_dvd.trans (dvd_mul_left N 3)) :
      CharIndex (3 * N) k).form hk).restrict (Subgroup.map_mono (Gamma_le_Gamma1 (3 * N))) ∈
        primitiveEisensteinSubspace (3 * N) hk :=
    (mem_congruenceEisensteinSubspace_iff _ hk _).mp
      (CharIndex.form_mem_congruenceEisensteinSubspace _ hk)
  rw [← congruenceEisensteinSubspace_eq_eisensteinFormSubmodule hk
    (Nat.le_mul_of_pos_right 3 (NeZero.pos N)) hle, mem_congruenceEisensteinSubspace_iff]
  refine (congrArg (· ∈ primitiveEisensteinSubspace (3 * N) hk) ?_).mpr h
  ext z
  rfl

/-- **The Eisenstein subspace of `M_k(Γ₁(N))` is the Petersson complement of the cusp forms**: in
weight `k ≥ 3` and at every level `N`, the span of the Eisenstein series `E_k^{ψ, φ}(t z)` (Tau
Ceti's `TauCeti.EisensteinSeries.congruenceEisensteinSubspace`, spanned by the series by
`TauCeti.EisensteinSeries.span_range_form_eq_congruenceEisensteinSubspace`) is the orthogonal
complement of the cusp forms under the Petersson scalar product (LMFDB `cmf.eisenstein_form`,
LeanBridge's `ModularForm.eisensteinFormSubmodule`). -/
lemma congruenceEisensteinSubspace_Gamma1_eq_eisensteinFormSubmodule :
    congruenceEisensteinSubspace (Gamma_le_Gamma1 N) hk = eisensteinFormSubmodule (Gamma1 N) k := by
  refine (isCompl_congruenceEisensteinSubspace_cuspFormSubmodule _ hk).left_unique_of_le
    (isCompl_eisensteinFormSubmodule_cuspFormSubmodule (Gamma1 N) k) ?_
  rw [← span_range_form_eq_congruenceEisensteinSubspace hk, Submodule.span_le, Set.range_subset_iff]
  exact charIndex_form_mem_eisensteinFormSubmodule hk

end Gamma1

/-- **Every Eisenstein series is Petersson-orthogonal to the cusp forms**: in weight `k ≥ 3`, at
every level `N`, the Eisenstein series `E_k^{ψ, φ}(t z)` of an index `(ψ, φ, t)`
(`ModularForm.charIndexSeries`, LMFDB `cmf.eisenstein_series`) has Petersson scalar product `0`
(LMFDB `cmf.petersson_scalar_product`) with every cusp form of weight `k` on `Γ₁(N)`. -/
lemma charIndexSeries_mem_eisensteinFormSubmodule (hk : 3 ≤ k) (a : CharIndex N k) :
    charIndexSeries a ∈ eisensteinFormSubmodule (Gamma1 N) k := by
  rcases (⟨k - 3, by omega⟩ : ∃ k', k = k' + 3) with ⟨k', rfl⟩
  rw [charIndexSeries_add_three]
  exact charIndex_form_mem_eisensteinFormSubmodule _ a

variable (χ : (ZMod N)ˣ →* ℂˣ)

/-- **The span of the Eisenstein series is the Petersson complement of the cusp forms** (LMFDB
`cmf.subspaces`, `cmf.eisenstein_form`): in weight `k ≥ 3`, at every level `N` and for every
character `χ`, the Eisenstein subspace `E_k(N, χ)` spanned by the Eisenstein series
(`ModularForm.eisensteinSpan`) is the orthogonal complement of the cusp forms in `M_k(N, χ)` under
the Petersson scalar product (`ModularForm.eisensteinFormCharSpace`): every Eisenstein series is
Petersson-orthogonal to the cusp forms. -/
lemma comap_eisensteinSpan_eq_eisensteinFormCharSpace (hk : 3 ≤ k) :
    (eisensteinSpan k χ).comap (modFormCharSpace k χ).subtype = eisensteinFormCharSpace k χ :=
  (comap_eisensteinSpan_eq_eisensteinFormCharSpace_iff χ (by omega)).mpr fun a _ ↦
    mem_eisensteinFormSubmodule_iff.mp (charIndexSeries_mem_eisensteinFormSubmodule hk a)

/-- **The span of the Eisenstein series inside `M_k(Γ₁(N))`**: in weight `k ≥ 3`, the Eisenstein
subspace `E_k(N, χ)` spanned by the Eisenstein series (`ModularForm.eisensteinSpan`) consists of the
forms of character `χ` that are Petersson-orthogonal to the cusp forms on `Γ₁(N)`. -/
lemma eisensteinSpan_eq_eisensteinFormSubmodule_inf (hk : 3 ≤ k) :
    eisensteinSpan k χ = eisensteinFormSubmodule (Gamma1 N) k ⊓ modFormCharSpace k χ := by
  rw [← inf_eq_right.mpr (eisensteinSpan_le_modFormCharSpace χ), ← Submodule.map_comap_subtype,
    comap_eisensteinSpan_eq_eisensteinFormCharSpace χ hk, eisensteinFormCharSpace,
    Submodule.map_comap_subtype, inf_comm]

/-- **The new Eisenstein forms are Petersson-orthogonal to the cusp forms** (LMFDB
`cmf.eisenstein_newspace`): in every weight `k ≥ 1`, the new Eisenstein subspace `E_k^new(N, χ)`
(`ModularForm.eisensteinSpanNew`) lies in the Petersson complement of the cusp forms. -/
lemma eisensteinSpanNew_le_eisensteinFormSubmodule (hk : k ≠ 0) :
    eisensteinSpanNew k χ ≤ eisensteinFormSubmodule (Gamma1 N) k :=
  (eisensteinSpanNew_le_eisensteinSpan χ).trans
    ((eisensteinSpan_eq_eisensteinFormSubmodule_inf_of_ne_zero χ hk).trans_le inf_le_left)

/-- **The two old Eisenstein subspaces agree** (LMFDB `cmf.eisenstein_newspace`,
`cmf.new_subspaces`): in every weight `k ≥ 1`, the span of the images of the Petersson complements
`E_k(M, ψ)` under the maps `f(z) ↦ f(d z)` (`ModularForm.eisensteinFormsOld`) is the span of the
images of the spans of the Eisenstein series (`ModularForm.eisensteinSpanOld`). -/
lemma eisensteinFormsOld_eq_eisensteinSpanOld (hk : k ≠ 0) :
    eisensteinFormsOld k χ = eisensteinSpanOld k χ := by
  refine iSup_congr fun M ↦ iSup_congr fun d ↦ iSup_congr fun h ↦ iSup_congr fun ψ ↦
    iSup_congr fun _ ↦ ?_
  have : NeZero M := NeZero.of_dvd (dvd_of_mul_left_dvd h.1)
  rw [eisensteinSpan_eq_eisensteinFormSubmodule_inf_of_ne_zero ψ hk]

end ModularForm
