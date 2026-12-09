import LeanBridge.ForMathlib.NumberTheory.ModularForms.Eisenstein.NewOld
import LeanBridge.ForMathlib.NumberTheory.ModularForms.Eisenstein.SeriesWeightOneTwo
import TauCeti.NumberTheory.ModularForms.EisensteinSeries.Dimension
import TauCeti.NumberTheory.ModularForms.EisensteinSeries.Independence
import TauCeti.NumberTheory.ModularForms.EisensteinSeries.WeightOne.Dimension
import TauCeti.NumberTheory.ModularForms.EisensteinSeries.WeightTwo.Dimension

/-!
# The Eisenstein subspace spanned by the Eisenstein series, and its old and new parts

The Eisenstein subspace `E_k(N, χ)` of the space `M_k(N, χ)` of modular forms of weight `k ≥ 1`,
level `N` and character `χ` is, in the LMFDB's words, the span of the Eisenstein series
(LMFDB `cmf.subspaces`): the series `E_k^{ψ, φ}(t z)` attached to primitive characters `ψ` modulo
`u` and `φ` modulo `v` of the parity of `k`, with `ψ φ` inducing `χ` and `t u v ∣ N`, where in
weight `2` the series of the trivial pair, which is not holomorphic, is replaced by
`E₂(z) - t E₂(t z)`. Tau Ceti indexes these series by `TauCeti.EisensteinSeries.CharIndex N k` and
proves in each weight that they span a complement of the cusp forms. This file puts the three
weight ranges together (`charIndexSeries`, `eisensteinSpan`), so that
`M_k(N, χ) = E_k(N, χ) ⊕ S_k(N, χ)` in every weight `k ≥ 1`, and splits `E_k(N, χ)` into its old
and new parts. The series of an index is the LMFDB's `E_k^{ψ, φ}` (LMFDB `cmf.eisenstein_series`,
LeanBridge's `EisensteinSeries.charEisensteinSeries`) at `t z`
(`charIndexSeries_apply_eq_charEisensteinSeries`), and for the trivial pair in weight `2` it is
`-24 (E_2^{1, 1}(z) - t E_2^{1, 1}(t z))` (`charIndexSeries_apply_eq_charEisensteinSeries_one`).

The new subspace `E_k^new(N, χ)` is spanned by the series of the new indices: those with `t = 1`
and `u v = N`, the LMFDB's `E_k^{χ₁, χ₂}` with `N₁ N₂ = N`, and in weight `2` also the corrected
series `E₂(z) - N E₂(N z)` when `N` is prime. The old subspace `E_k^old(N, χ)` is the span of the
images of the maps `E_k(M, χ_M) → M_k(N, χ)`, `f(z) ↦ f(d z)`, over the proper divisors `M` of `N`,
the characters `χ_M` modulo `M` inducing `χ` and the divisors `d` of `N / M`. These maps take
values in `E_k(N, χ)`: a raised series is a series of level `N`, and in weight `2` the image of
`E₂(z) - t E₂(t z)` is `d⁻¹` times the difference of `E₂(z) - d t E₂(d t z)` and
`E₂(z) - d E₂(d z)`. Conversely the series of every index that is not new is old: it is raised
from its natural level `u v`, or, for `E₂(z) - t E₂(t z)`, it lies at level `t`, or it is
`E₂(z) - p E₂(p z) + p (E₂(p z) - s E₂(p s z))` for `t = p s` with `p` prime and `s > 1`. So
`E_k^old(N, χ)` is spanned by the series of the old indices, and the linear independence of the
series (Tau Ceti's; in weight `1` up to the exchange `E₁^{ψ, φ} = E₁^{φ, ψ}`) gives
`E_k(N, χ) = E_k^new(N, χ) ⊕ E_k^old(N, χ)`.

In weight `2` and trivial character the LMFDB's description of `E_2^new(N)`, spanned by
`E₂(z) - p E₂(p z)` when `N = p` is prime and `0` otherwise, omits the series `E_2^{ψ, ψ⁻¹}` of
the nontrivial primitive characters `ψ` with `cond(ψ)² = N`; `eisensteinSpanNew_two_one` proves the
corrected description. In weight `k ≥ 3` the new subspace is the deprecated
`ModularForm.eisensteinFormsNew`.

The LMFDB's knowl `cmf.eisenstein_form` defines `E_k(N, χ)` instead as the Petersson-orthogonal
complement of the cusp forms, LeanBridge's `ModularForm.eisensteinFormCharSpace`; the two agree
exactly when the Eisenstein series are Petersson-orthogonal to the cusp forms
(`Eisenstein/SpanModularNewOld.lean`), as they are in every weight `k ≥ 1`
(`ModularForm.comap_eisensteinSpan_eq_eisensteinFormCharSpace_of_ne_zero`,
`Eisenstein/HeckeOrthogonal.lean`; in weight at least `3` also
`ModularForm.comap_eisensteinSpan_eq_eisensteinFormCharSpace`, `Eisenstein/SpanPetersson.lean`).

## Main definitions

* `ModularForm.charIndexSeries`: the Eisenstein series of an index, in every weight.
* `ModularForm.IsNewCharIndex`: the new indices.
* `ModularForm.eisensteinSpan` (LMFDB `cmf.subspaces`): the Eisenstein subspace `E_k(N, χ)`, the
  span of the Eisenstein series.
* `ModularForm.eisensteinSpanNew` (LMFDB `cmf.eisenstein_newspace`, `cmf.subspaces`): the new
  Eisenstein subspace `E_k^new(N, χ)`.
* `ModularForm.eisensteinSpanOld` (LMFDB `cmf.eisenstein_newspace`): the old Eisenstein subspace
  `E_k^old(N, χ)`.

## Main results

* `ModularForm.charIndexSeries_apply_eq_charEisensteinSeries` (LMFDB `cmf.eisenstein_series`): the
  series of an index `(ψ, φ, t)` is the LMFDB's `E_k^{ψ, φ}(t z)`, except for the trivial pair in
  weight `2`.
* `ModularForm.charIndexSeries_apply_eq_charEisensteinSeries_one`: for the trivial pair in weight
  `2` it is `E₂(z) - t E₂(t z) = -24 (E_2^{1, 1}(z) - t E_2^{1, 1}(t z))`.
* `ModularForm.isCompl_comap_eisensteinSpan` (LMFDB `cmf.subspaces`):
  `M_k(N, χ) = E_k(N, χ) ⊕ S_k(N, χ)` for `k ≥ 1`.
* `ModularForm.eisensteinSpan_sup_map_cuspFormCharSpace` and
  `ModularForm.disjoint_eisensteinSpan_map_cuspFormCharSpace`: the same, inside `M_k(Γ₁(N))`.
* `ModularForm.levelRaise_mem_eisensteinSpan` (LMFDB `cmf.eisenstein_newspace`): the maps
  `f(z) ↦ f(d z)` take `E_k(M, χ_M)` into `E_k(N, χ)`.
* `ModularForm.eisensteinSpanOld_le_eisensteinSpan`: `E_k^old(N, χ) ⊆ E_k(N, χ)`.
* `ModularForm.eisensteinSpanOld_eq_span`: `E_k^old(N, χ)` is spanned by the series of the indices
  that are not new.
* `ModularForm.eisensteinSpanNew_sup_eisensteinSpanOld` and
  `ModularForm.disjoint_eisensteinSpanNew_eisensteinSpanOld` (LMFDB `cmf.eisenstein_newspace`,
  `cmf.subspaces`): `E_k(N, χ) = E_k^new(N, χ) ⊕ E_k^old(N, χ)`.
* `ModularForm.eisensteinSpanNew_two_one` (LMFDB `cmf.eisenstein_newspace`): `E_2^new(N, 1)` is
  spanned by the `E_2^{ψ, ψ⁻¹}` with `ψ ≠ 1` and `cond(ψ)² = N`, together with `E₂(z) - p E₂(p z)`
  when `N = p` is prime.

## References

* [F. Diamond and J. Shurman, *A first course in modular forms*][diamondshurman2005],
  Sections 4.5–4.8 and 5.6.
-/

open Matrix SpecialLinearGroup UpperHalfPlane CongruenceSubgroup TauCeti EisensteinSeries

open scoped MatrixGroups ModularForm

namespace ModularForm

variable {N M L d k : ℕ} (χ : (ZMod N)ˣ →* ℂˣ)

lemma map_subtype_range_cuspToModFormCharSpace : (LinearMap.range (cuspToModFormCharSpace k χ)).map
    (modFormCharSpace k χ).subtype = (cuspFormCharSpace k χ).map CuspForm.toModularFormₗ := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨_, ⟨f, rfl⟩, rfl⟩
    exact ⟨f, f.2, (coe_cuspToModFormCharSpace k χ f).symm⟩
  · rintro _ ⟨f, hf, rfl⟩
    exact ⟨_, ⟨⟨f, hf⟩, rfl⟩, coe_cuspToModFormCharSpace k χ ⟨f, hf⟩⟩

variable [NeZero N] (a : CharIndex N k)

/-- The **Eisenstein series** `E_k^{ψ, φ, t}` of an index `(ψ, φ, t)` of level `N` and weight
`k ≥ 1`, a modular form on `Γ₁(N)`: in weight `k ≥ 3` Tau Ceti's normalised raised series
`E_k^{ψ, φ}(t z)` (`TauCeti.EisensteinSeries.CharIndex.form`), in weight `2` its series
`TauCeti.EisensteinSeries.CharIndex.weightTwoForm`, which is `E₂^{ψ, φ}(t z)` for a nontrivial pair
and `E₂(z) - t E₂(t z)` for the trivial one, and in weight `1` its series `E₁^{ψ, φ}(t z)`
(`TauCeti.EisensteinSeries.CharIndex.weightOneForm`). It is the LMFDB's series `E_k^{ψ, φ}`
(LMFDB `cmf.eisenstein_series`) at `t z` (`charIndexSeries_apply_eq_charEisensteinSeries`), and
`-24 (E_2^{1, 1}(z) - t E_2^{1, 1}(t z))` for the trivial pair in weight `2`
(`charIndexSeries_apply_eq_charEisensteinSeries_one`). The LMFDB's weights are positive; in
weight `0` this is `0`. -/
noncomputable def charIndexSeries : ModularForm ((Gamma1 N).map (mapGL ℝ)) k :=
  match k, a with
  | 0, _ => 0
  | 1, a₁ => a₁.weightOneForm
  | 2, a₂ => a₂.weightTwoForm
  | _ + 3, a₃ => a₃.form (by omega)

lemma charIndexSeries_one (a₁ : CharIndex N 1) : charIndexSeries a₁ = a₁.weightOneForm :=
  rfl

lemma charIndexSeries_add_three (a₃ : CharIndex N (k + 3)) :
    charIndexSeries a₃ = a₃.form (by omega) :=
  rfl

lemma charIndexSeries_mem_modFormCharSpace :
    charIndexSeries a ∈ modFormCharSpace k a.nebentypus := by
  rcases k with _ | _ | _ | k
  · exact zero_mem _
  · exact a.weightOneForm_mem_modFormCharSpace
  · exact a.weightTwoForm_mem_modFormCharSpace
  · exact a.form_mem_modFormCharSpace _

variable (e : CharIndex L k)

/-- An index `(ψ, φ, t)` of level `L` and weight `k` is **new** (LMFDB `cmf.eisenstein_newspace`)
when its series is an Eisenstein series `E_k^{ψ, φ}` of the level `u v = L` of its characters, not
raised (`t = 1`), or, in weight `2`, when it is the corrected series `E₂(z) - L E₂(L z)` of the
trivial pair at a prime level `L`. -/
def IsNewCharIndex : Prop :=
  e.t = 1 ∧ e.u * e.v = L ∨ k = 2 ∧ e.psi = 1 ∧ e.phi = 1 ∧ e.t = L ∧ L.Prime

lemma isNewCharIndex_swap : IsNewCharIndex e.swap ↔ IsNewCharIndex e := by
  simp only [IsNewCharIndex, CharIndex.swap_u, mul_comm e.v]
  tauto

variable (b : CharIndex M k) (t : ℕ) (htL : t * (b.u * b.v) ∣ L)

/-- The index of level `L` with the characters `ψ` modulo `u` and `φ` modulo `v` of an index `b`
of level `M`, and raising parameter `t`, for `t u v ∣ L`. -/
@[simps]
def charIndexRaise : CharIndex L k where
  u := b.u
  v := b.v
  t := t
  psi := b.psi
  phi := b.phi
  psi_primitive := b.psi_primitive
  phi_primitive := b.phi_primitive
  parity := b.parity
  level_dvd := htL

lemma nebentypus_charIndexRaise (hML : M ∣ L) :
    (charIndexRaise b t htL).nebentypus = b.nebentypus.comp (ZMod.unitsMap hML) := by
  rw [CharIndex.nebentypus_def, CharIndex.nebentypus_def,
    ← DirichletCharacter.changeLevel_toUnitHom, map_mul, ← DirichletCharacter.changeLevel_trans,
    ← DirichletCharacter.changeLevel_trans]
  rfl

lemma mul_mul_dvd_of_mul_dvd (h : d * M ∣ L) : b.t * d * (b.u * b.v) ∣ L := by
  rw [mul_right_comm, mul_comm]
  exact (mul_dvd_mul_left d b.level_dvd).trans h

lemma mul_dvd_of_mul_dvd (h : d * M ∣ L) : d * (b.u * b.v) ∣ L :=
  (mul_dvd_mul_left d (dvd_of_mul_left_dvd b.level_dvd)).trans h

variable (c : CharIndex N 2) (z : ℍ)

lemma charIndexSeries_two : charIndexSeries c = c.weightTwoForm :=
  rfl

lemma charIndexSeries_apply (ha : k = 2 → a.psi ≠ 1 ∨ a.phi ≠ 1) :
    haveI : NeZero (a.u * a.v) := NeZero.of_dvd (dvd_of_mul_left_dvd a.level_dvd)
    haveI : NeZero a.t := NeZero.of_dvd a.t_dvd
    charIndexSeries a z = charIndexSeries
      (charIndexRaise a 1 (by rw [one_mul]) : CharIndex (a.u * a.v) k) (scaleGL a.t • z) := by
  have : NeZero (a.u * a.v) := NeZero.of_dvd (dvd_of_mul_left_dvd a.level_dvd)
  have : NeZero a.t := NeZero.of_dvd a.t_dvd
  rcases k with _ | _ | _ | k
  · rfl
  · rw [charIndexSeries_one, charIndexSeries_one, CharIndex.weightOneForm_def,
      CharIndex.weightOneForm_def, normalizedCharE1MFRaise_apply, normalizedCharE1MFRaise_apply]
    simp only [charIndexRaise_t, scaleGL_one, one_smul]
    rfl
  · rw [charIndexSeries_two, charIndexSeries_two, CharIndex.weightTwoForm_of_ne_one a (ha rfl),
      CharIndex.weightTwoForm_of_ne_one (charIndexRaise a 1 (by rw [one_mul]) :
        CharIndex (a.u * a.v) 2) (ha rfl), normalizedCharG2MFRaise_apply,
      normalizedCharG2MFRaise_apply]
    simp only [charIndexRaise_t, scaleGL_one, one_smul]
    rfl
  · rw [charIndexSeries_add_three, charIndexSeries_add_three, CharIndex.form_def,
      CharIndex.form_def, normalizedCharEisensteinSeriesMFRaise_apply,
      normalizedCharEisensteinSeriesMFRaise_apply]
    simp only [charIndexRaise_t, scaleGL_one, one_smul]
    rfl

lemma charIndexSeries_apply_of_eq_one (hc : c.psi = 1 ∧ c.phi = 1) :
    haveI : NeZero c.t := NeZero.of_dvd c.t_dvd
    charIndexSeries c z = correctedE2 c.t z := by
  have : NeZero c.t := NeZero.of_dvd c.t_dvd
  rw [charIndexSeries_two, CharIndex.weightTwoForm_of_eq_one c hc]
  rfl

/-- **The series of an index is the LMFDB's Eisenstein series** (LMFDB `cmf.eisenstein_series`):
in every weight `k ≥ 1`, the series of an index `(ψ, φ, t)` other than the trivial pair in weight
`2` is `E_k^{ψ, φ}(t z)`, for the LMFDB's Eisenstein series `E_k^{ψ, φ}`
(`EisensteinSeries.charEisensteinSeries`). -/
lemma charIndexSeries_apply_eq_charEisensteinSeries (hk : k ≠ 0)
    (ha : k = 2 → a.psi ≠ 1 ∨ a.phi ≠ 1) : haveI : NeZero a.u := NeZero.of_dvd a.u_dvd
    haveI : NeZero a.v := NeZero.of_dvd a.v_dvd
    haveI : NeZero a.t := NeZero.of_dvd a.t_dvd
    charIndexSeries a z = charEisensteinSeries k a.psi a.phi (scaleGL a.t • z) := by
  have : NeZero a.u := NeZero.of_dvd a.u_dvd
  have : NeZero a.v := NeZero.of_dvd a.v_dvd
  have : NeZero a.t := NeZero.of_dvd a.t_dvd
  rcases k with _ | _ | _ | k
  · exact absurd rfl hk
  · rw [charIndexSeries_one, CharIndex.weightOneForm_def, normalizedCharE1MFRaise_apply]
    exact (congrFun (charEisensteinSeries_one_eq_normalizedCharE1MF dvd_rfl a.psi_primitive
      a.phi_primitive (by simpa using a.parity)) _).symm
  · rw [charIndexSeries_two, CharIndex.weightTwoForm_of_ne_one a (ha rfl),
      normalizedCharG2MFRaise_apply]
    exact (congrFun (charEisensteinSeries_two_eq_normalizedCharG2MF dvd_rfl a.psi_primitive
      a.phi_primitive (by simpa using a.parity) (ha rfl)) _).symm
  · rw [charIndexSeries_add_three, CharIndex.form_def, normalizedCharEisensteinSeriesMFRaise_apply]
    exact (congrFun (charEisensteinSeries_eq_normalizedCharEisensteinSeriesMF _ a.psi a.phi _
      dvd_rfl a.parity a.psi_primitive a.phi_primitive) _).symm

/-- **The weight-two series of the trivial pair in the LMFDB's normalisation**: the series of an
index `(1, 1, t)` of weight `2` is `E₂(z) - t E₂(t z) = -24 (E_2^{1, 1}(z) - t E_2^{1, 1}(t z))`,
for the LMFDB's series `E_2^{1, 1} = -E₂ / 24` of the characters `ψ` and `φ` modulo `1`
(`EisensteinSeries.charEisensteinSeries`), whose combination `E_2^{1, 1}(z) - t E_2^{1, 1}(t z)`
replaces `E_2^{1, 1}(t z)` in the LMFDB's `E_2(N, 1)` (LMFDB `cmf.eisenstein_form`). -/
lemma charIndexSeries_apply_eq_charEisensteinSeries_one (hc : c.psi = 1 ∧ c.phi = 1)
    (ψ φ : DirichletCharacter ℂ 1) : haveI : NeZero c.t := NeZero.of_dvd c.t_dvd
    charIndexSeries c z = -24 *
        (charEisensteinSeries 2 ψ φ z - c.t * charEisensteinSeries 2 ψ φ (scaleGL c.t • z)) := by
  have : NeZero c.t := NeZero.of_dvd c.t_dvd
  rw [charIndexSeries_apply_of_eq_one c z hc, correctedE2_apply, charEisensteinSeries_two_one_one,
    charEisensteinSeries_two_one_one]
  ring1

variable (k) in
/-- The **Eisenstein subspace** `E_k(N, χ)` (LMFDB `cmf.subspaces`) of the space `M_k(N, χ)` of
modular forms of weight `k ≥ 1`, level `N` and character `χ`, in the LMFDB's words the span of the
Eisenstein series: the span of the series `E_k^{ψ, φ}(t z)` (`charIndexSeries`) of the indices
`(ψ, φ, t)` whose characters induce `χ`, in weight `2` with `E₂(z) - t E₂(t z)` for the trivial
pair; these are the LMFDB's `E_k^{ψ, φ}(t z)` (`charIndexSeries_apply_eq_charEisensteinSeries`)
and, up to the factor `-24`, `E_2^{1, 1}(z) - t E_2^{1, 1}(t z)`
(`charIndexSeries_apply_eq_charEisensteinSeries_one`). It is a complement of the cusp forms in
`M_k(N, χ)` (`isCompl_comap_eisensteinSpan`). The LMFDB's knowl `cmf.eisenstein_form` calls the
Petersson-orthogonal complement of the cusp forms `E_k(N, χ)`
(`ModularForm.eisensteinFormCharSpace`); the two agree exactly when the series are orthogonal to
the cusp forms (`ModularForm.comap_eisensteinSpan_eq_eisensteinFormCharSpace_iff`), as they are in
every weight `k ≥ 1` (`ModularForm.comap_eisensteinSpan_eq_eisensteinFormCharSpace_of_ne_zero`). -/
noncomputable def eisensteinSpan : Submodule ℂ (ModularForm ((Gamma1 N).map (mapGL ℝ)) k) :=
  Submodule.span ℂ (charIndexSeries '' {a | a.nebentypus = χ})

variable (k) in
/-- The **new Eisenstein subspace** `E_k^new(N, χ)` (LMFDB `cmf.eisenstein_newspace`,
`cmf.subspaces`) of weight `k ≥ 1`, level `N` and character `χ`: the span of the series of the new
indices (`IsNewCharIndex`) whose characters induce `χ`, that is of the Eisenstein series
`E_k^{χ₁, χ₂}` of primitive characters `χ₁` modulo `N₁` and `χ₂` modulo `N₂` with `χ₁ χ₂ = χ` and
`N₁ N₂ = N`, and in weight `2` and trivial character, when `N = p` is prime, of
`E₂(z) - p E₂(p z)` (`eisensteinSpanNew_two_one`). -/
noncomputable def eisensteinSpanNew : Submodule ℂ (ModularForm ((Gamma1 N).map (mapGL ℝ)) k) :=
  Submodule.span ℂ (charIndexSeries '' {a | a.nebentypus = χ ∧ IsNewCharIndex a})

variable (k) in
/-- The **old Eisenstein subspace** `E_k^old(N, χ)` (LMFDB `cmf.eisenstein_newspace`) of weight
`k ≥ 1`, level `N` and character `χ`: the span of the images of the Eisenstein subspaces
`E_k(M, ψ)` (`eisensteinSpan`) under the level-raising maps `V_d : f(z) ↦ f(d z)` (Tau Ceti's
`TauCeti.ModularForm.levelRaise`), over the proper divisors `M` of `N`, the divisors `d` of `N / M`
and the characters `ψ` modulo `M` that induce `χ`. It lies in `E_k(N, χ)`
(`eisensteinSpanOld_le_eisensteinSpan`). -/
noncomputable def eisensteinSpanOld : Submodule ℂ (ModularForm ((Gamma1 N).map (mapGL ℝ)) k) :=
  ⨆ (M : ℕ) (d : ℕ) (h : d * M ∣ N ∧ M ≠ N) (ψ : (ZMod M)ˣ →* ℂˣ)
    (_ : χ = ψ.comp (ZMod.unitsMap ((Dvd.intro_left d rfl).trans h.1))),
    haveI : NeZero d := NeZero.of_dvd (dvd_of_mul_right_dvd h.1)
    haveI : NeZero M := NeZero.of_dvd (dvd_of_mul_left_dvd h.1)
    (eisensteinSpan k ψ).map (ModularForm.levelRaiseₗ d (Gamma1_map_le_conjAct_scaleGL_of_dvd h.1))

lemma eisensteinSpan_le_modFormCharSpace : eisensteinSpan k χ ≤ modFormCharSpace k χ := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨a, rfl, rfl⟩
  exact charIndexSeries_mem_modFormCharSpace a

lemma map_subtype_eisensteinSubspace : (eisensteinSubspace χ (by simp : 3 ≤ ((k + 3 : ℕ) : ℤ))).map
    (modFormCharSpace (k + 3 : ℕ) χ).subtype = eisensteinSpan (k + 3) χ := by
  rw [eisensteinSubspace_def, Submodule.map_span, ← Set.range_comp, eisensteinSpan]
  congr 1
  ext f
  simp [charIndexSeries_add_three]

lemma map_subtype_weightTwoEisensteinSubspace :
    (weightTwoEisensteinSubspace χ).map (modFormCharSpace 2 χ).subtype = eisensteinSpan 2 χ := by
  rw [weightTwoEisensteinSubspace_def, Submodule.map_span, ← Set.range_comp, eisensteinSpan]
  congr 1
  ext f
  simp [charIndexSeries_two]

lemma isCompl_comap_eisensteinSpan_of_map_eq {F : Submodule ℂ (modFormCharSpace k χ)}
    (hF : IsCompl F (LinearMap.range (cuspToModFormCharSpace k χ)))
    (h : F.map (modFormCharSpace k χ).subtype = eisensteinSpan k χ) : IsCompl
    ((eisensteinSpan k χ).comap (modFormCharSpace k χ).subtype)
    (LinearMap.range (cuspToModFormCharSpace k χ)) := by
  rwa [← h, Submodule.comap_map_eq_of_injective (modFormCharSpace k χ).injective_subtype]

/-- **Every modular form with character is uniquely the sum of an Eisenstein form and a cusp form
with that character** (LMFDB `cmf.subspaces`): in every weight `k ≥ 1`,
`M_k(N, χ) = E_k(N, χ) ⊕ S_k(N, χ)`, with `E_k(N, χ)` the span of the Eisenstein series and
`S_k(N, χ)` embedded in `M_k(N, χ)` by Tau Ceti's `cuspToModFormCharSpace`. These are Tau Ceti's
`TauCeti.isCompl_eisensteinSubspace_range_cuspToModFormCharSpace` (`k ≥ 3`),
`TauCeti.isCompl_weightTwoEisensteinSubspace_range_cuspToModFormCharSpace` and
`TauCeti.isCompl_weightOneEisensteinSubspace_range_cuspToModFormCharSpace`. -/
lemma isCompl_comap_eisensteinSpan (hk : k ≠ 0) : IsCompl
    ((eisensteinSpan k χ).comap (modFormCharSpace k χ).subtype)
    (LinearMap.range (cuspToModFormCharSpace k χ)) := by
  rcases k with _ | _ | _ | k
  · exact absurd rfl hk
  · exact isCompl_comap_eisensteinSpan_of_map_eq χ
      (isCompl_weightOneEisensteinSubspace_range_cuspToModFormCharSpace χ)
      (map_subtype_weightOneEisensteinSubspace χ)
  · exact isCompl_comap_eisensteinSpan_of_map_eq χ
      (isCompl_weightTwoEisensteinSubspace_range_cuspToModFormCharSpace χ)
      (map_subtype_weightTwoEisensteinSubspace χ)
  · exact isCompl_comap_eisensteinSpan_of_map_eq χ
      (isCompl_eisensteinSubspace_range_cuspToModFormCharSpace χ _)
      (map_subtype_eisensteinSubspace χ)

/-- **The cusp–Eisenstein decomposition inside `M_k(Γ₁(N))`**: in every weight `k ≥ 1`, the
Eisenstein subspace `E_k(N, χ)` and the cusp forms of character `χ` span `M_k(N, χ)`. -/
lemma eisensteinSpan_sup_map_cuspFormCharSpace (hk : k ≠ 0) : eisensteinSpan k χ ⊔
    (cuspFormCharSpace k χ).map CuspForm.toModularFormₗ = modFormCharSpace k χ := by
  rw [← map_subtype_range_cuspToModFormCharSpace,
    ← inf_eq_right.mpr (eisensteinSpan_le_modFormCharSpace χ), ← Submodule.map_comap_subtype,
    ← Submodule.map_sup, (isCompl_comap_eisensteinSpan χ hk).sup_eq_top,
    Submodule.map_subtype_top]

/-- **The Eisenstein subspace meets the cusp forms only in `0`**, in every weight `k ≥ 1`. -/
lemma disjoint_eisensteinSpan_map_cuspFormCharSpace (hk : k ≠ 0) :
    Disjoint (eisensteinSpan k χ) ((cuspFormCharSpace k χ).map CuspForm.toModularFormₗ) := by
  rw [← map_subtype_range_cuspToModFormCharSpace,
    ← inf_eq_right.mpr (eisensteinSpan_le_modFormCharSpace χ), ← Submodule.map_comap_subtype]
  exact Submodule.disjoint_map (modFormCharSpace k χ).injective_subtype
    (isCompl_comap_eisensteinSpan χ hk).disjoint

/-- **The new Eisenstein subspace of weight `2` and trivial character** (LMFDB
`cmf.eisenstein_newspace`, corrected): `E_2^new(N, 1)` is spanned by the series `E_2^{ψ, ψ⁻¹}` of
the primitive characters `ψ ≠ 1` with `cond(ψ)² = N` (the indices `(ψ, φ, 1)` with `u v = N` whose
characters induce the trivial character, which forces `φ = ψ⁻¹` and `u = v`), together with
`E₂(z) - p E₂(p z)` when `N = p` is prime (LeanBridge's `ModularForm.eisensteinFormsNewWeightTwo`).
The LMFDB's text omits the series `E_2^{ψ, ψ⁻¹}`, so that for example `E_2^new(9, 1)` is spanned
by `E_2^{ψ, ψ}` for the quadratic character `ψ` modulo `3`, and not `0`. -/
lemma eisensteinSpanNew_two_one : eisensteinSpanNew 2 (1 : (ZMod N)ˣ →* ℂˣ) = Submodule.span ℂ
    (charIndexSeries '' {a : CharIndex N 2 | a.nebentypus = 1 ∧ a.t = 1 ∧ a.u * a.v = N ∧
      (a.psi ≠ 1 ∨ a.phi ≠ 1)}) ⊔ eisensteinFormsNewWeightTwo N := by
  refine le_antisymm (Submodule.span_le.mpr ?_) (sup_le (Submodule.span_mono
    (Set.image_mono fun a ha ↦ ⟨ha.1, .inl ⟨ha.2.1, ha.2.2.1⟩⟩)) (iSup_le fun hp ↦ ?_))
  · rintro _ ⟨a, ⟨ha, ⟨ht, huv⟩ | ⟨-, hpsi, hphi, ht, hp⟩⟩, rfl⟩
    · by_cases hpair : a.psi = 1 ∧ a.phi = 1
      · rw [SetLike.mem_coe, charIndexSeries_two,
          (CharIndex.weightTwoForm_eq_zero_iff a).mpr ⟨hpair.1, hpair.2, ht⟩]
        exact zero_mem _
      · exact Submodule.mem_sup_left (Submodule.subset_span ⟨a, ⟨ha, ht, huv,
          not_and_or.mp hpair⟩, rfl⟩)
    · have : NeZero a.t := NeZero.of_dvd a.t_dvd
      have hser : charIndexSeries a = (correctedE2 N).restrict (Gamma1_map_le_Gamma0_map N) := by
        ext z
        rw [charIndexSeries_apply_of_eq_one a z ⟨hpsi, hphi⟩, ModularForm.coe_restrict]
        simp only [correctedE2_apply, ht]
      rw [SetLike.mem_coe, hser]
      exact Submodule.mem_sup_right (Submodule.mem_iSup_of_mem hp
        (Submodule.mem_span_singleton_self _))
  · let aₚ : CharIndex N 2 := charIndexRaise (CharIndex.one even_two : CharIndex 1 2) N (by simp)
    have hser : charIndexSeries aₚ = (correctedE2 N).restrict (Gamma1_map_le_Gamma0_map N) := by
      ext z
      rw [charIndexSeries_apply_of_eq_one aₚ z ⟨rfl, rfl⟩, ModularForm.coe_restrict]
      rfl
    rw [Submodule.span_singleton_le_iff_mem, ← hser]
    exact Submodule.subset_span
      ⟨aₚ, ⟨CharIndex.nebentypus_eq_one aₚ ⟨rfl, rfl⟩, .inr ⟨rfl, rfl, rfl, rfl, hp⟩⟩, rfl⟩

set_option linter.deprecated false in
/-- **The new Eisenstein subspace in weight `k ≥ 3`** is LeanBridge's
`ModularForm.eisensteinFormsNew`, the span of the Eisenstein series `E_k^{χ₁, χ₂}` with
`χ₁ χ₂ = χ` and `N₁ N₂ = N`. -/
@[deprecated "`ModularForm.eisensteinFormsNew` is deprecated" (since := "2026-12-02")]
lemma eisensteinSpanNew_eq_eisensteinFormsNew :
    eisensteinSpanNew (k + 3) χ = eisensteinFormsNew (k + 3) χ (by simp) := by
  rw [eisensteinSpanNew, eisensteinFormsNew]
  congr 1
  ext f
  simp [IsNewCharIndex, charIndexSeries_add_three, and_assoc]

variable (h : d * M ∣ N) [NeZero M] [NeZero d]

lemma levelRaise_charIndexSeries (hb : k = 2 → b.psi ≠ 1 ∨ b.phi ≠ 1) : ModularForm.levelRaise d
    (Gamma1_map_le_conjAct_scaleGL_of_dvd h) (charIndexSeries b) = charIndexSeries
      (charIndexRaise b (b.t * d) (mul_mul_dvd_of_mul_dvd b h)) := by
  have : NeZero b.t := NeZero.of_dvd b.t_dvd
  ext z
  rw [ModularForm.levelRaise_apply, charIndexSeries_apply b _ hb,
    charIndexSeries_apply (charIndexRaise b (b.t * d) (mul_mul_dvd_of_mul_dvd b h)) z hb]
  simp only [charIndexRaise_t, scaleGL_mul, mul_smul]
  rfl

lemma levelRaise_charIndexSeries_of_eq_one (b₂ : CharIndex M 2) (hb : b₂.psi = 1 ∧ b₂.phi = 1) :
    ModularForm.levelRaise d (Gamma1_map_le_conjAct_scaleGL_of_dvd h) (charIndexSeries b₂) =
      (d : ℂ)⁻¹ • (charIndexSeries (charIndexRaise b₂ (b₂.t * d) (mul_mul_dvd_of_mul_dvd b₂ h)) -
        charIndexSeries (charIndexRaise b₂ d (mul_dvd_of_mul_dvd b₂ h))) := by
  have : NeZero b₂.t := NeZero.of_dvd b₂.t_dvd
  ext z
  rw [ModularForm.levelRaise_apply, charIndexSeries_apply_of_eq_one b₂ _ hb]
  simp only [FunLike.coe_smul, Pi.smul_apply, FunLike.coe_sub, Pi.sub_apply, smul_eq_mul,
    charIndexSeries_apply_of_eq_one (charIndexRaise b₂ (b₂.t * d) (mul_mul_dvd_of_mul_dvd b₂ h)) z
      hb, charIndexSeries_apply_of_eq_one (charIndexRaise b₂ d (mul_dvd_of_mul_dvd b₂ h)) z hb,
    correctedE2_apply, charIndexRaise_t, scaleGL_mul, mul_smul]
  have hd : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  field_simp
  push_cast
  ring1

variable {ψ : (ZMod M)ˣ →* ℂˣ} {f : ModularForm ((Gamma1 M).map (mapGL ℝ)) k}

lemma levelRaise_mem_eisensteinSpanOld (hM : M ≠ N) (hf : f ∈ eisensteinSpan k ψ) :
    ModularForm.levelRaise d (Gamma1_map_le_conjAct_scaleGL_of_dvd h) f ∈ eisensteinSpanOld k
      (ψ.comp (ZMod.unitsMap ((Dvd.intro_left d rfl).trans h))) := by
  rw [← ModularForm.levelRaiseₗ_apply]
  exact Submodule.mem_iSup_of_mem M <| Submodule.mem_iSup_of_mem d <|
    Submodule.mem_iSup_of_mem ⟨h, hM⟩ <| Submodule.mem_iSup_of_mem ψ <|
      Submodule.mem_iSup_of_mem rfl <| Submodule.mem_map_of_mem hf

lemma levelRaise_charIndexSeries_mem_span (hM : M ≠ N) : ModularForm.levelRaise d
    (Gamma1_map_le_conjAct_scaleGL_of_dvd h) (charIndexSeries b) ∈ Submodule.span ℂ
      (charIndexSeries '' {a : CharIndex N k | a.nebentypus = b.nebentypus.comp
        (ZMod.unitsMap ((Dvd.intro_left d rfl).trans h)) ∧ ¬IsNewCharIndex a}) := by
  have hMN : M ∣ N := (Dvd.intro_left d rfl).trans h
  have hlt : M < N := (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne N)) hMN).lt_of_ne hM
  have huv : b.u * b.v < N := (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne M))
    (dvd_of_mul_left_dvd b.level_dvd)).trans_lt hlt
  by_cases hpair : k = 2 ∧ b.psi = 1 ∧ b.phi = 1
  · rcases hpair with ⟨rfl, hb⟩
    by_cases ht : b.t = 1
    · rw [charIndexSeries_two, (CharIndex.weightTwoForm_eq_zero_iff b).mpr ⟨hb.1, hb.2, ht⟩,
        ← ModularForm.levelRaiseₗ_apply, map_zero]
      exact zero_mem _
    have hN : ¬N.Prime := fun hp ↦ ht <| Nat.dvd_one.mp <|
      (hp.eq_one_or_self_of_dvd M hMN).resolve_right hM ▸ b.t_dvd
    rw [levelRaise_charIndexSeries_of_eq_one h b hb]
    refine Submodule.smul_mem _ _ (Submodule.sub_mem _
      (Submodule.subset_span ⟨_, ⟨nebentypus_charIndexRaise b _ _ hMN, ?_⟩, rfl⟩)
      (Submodule.subset_span ⟨_, ⟨nebentypus_charIndexRaise b _ _ hMN, ?_⟩, rfl⟩)) <;>
    rintro (⟨-, huv'⟩ | ⟨-, -, -, -, hp⟩)
    exacts [huv.ne huv', hN hp, huv.ne huv', hN hp]
  rw [levelRaise_charIndexSeries b h fun hk ↦ not_and_or.mp fun h' ↦ hpair ⟨hk, h'⟩]
  refine Submodule.subset_span ⟨_, ⟨nebentypus_charIndexRaise b _ _ hMN, ?_⟩, rfl⟩
  rintro (⟨-, huv'⟩ | ⟨hk, hpsi, hphi, -⟩)
  exacts [huv.ne huv', hpair ⟨hk, hpsi, hphi⟩]

lemma eisensteinSpanOld_le_span : eisensteinSpanOld k χ ≤ Submodule.span ℂ
    (charIndexSeries '' {a | a.nebentypus = χ ∧ ¬IsNewCharIndex a}) := by
  refine iSup_le fun M ↦ iSup_le fun d ↦ iSup_le fun h ↦ iSup_le fun ψ ↦ iSup_le fun hχ ↦ ?_
  have : NeZero d := NeZero.of_dvd (dvd_of_mul_right_dvd h.1)
  have : NeZero M := NeZero.of_dvd (dvd_of_mul_left_dvd h.1)
  rw [Submodule.map_le_iff_le_comap, eisensteinSpan, Submodule.span_le]
  rintro _ ⟨b, rfl, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_comap, ModularForm.levelRaiseₗ_apply, hχ]
  exact levelRaise_charIndexSeries_mem_span b h.1 h.2

lemma charIndexSeries_mem_eisensteinSpanOld_of_t_ne (hc : c.psi = 1 ∧ c.phi = 1) (ht : c.t ≠ N) :
    charIndexSeries c ∈ eisensteinSpanOld 2 1 := by
  by_cases ht1 : c.t = 1
  · rw [charIndexSeries_two, (CharIndex.weightTwoForm_eq_zero_iff c).mpr ⟨hc.1, hc.2, ht1⟩]
    exact zero_mem _
  have : NeZero c.t := NeZero.of_dvd c.t_dvd
  have hu : c.u = 1 := CharIndex.u_eq_one_of_psi_eq_one hc.1
  have hv : c.v = 1 := CharIndex.v_eq_one_of_phi_eq_one hc.2
  have h1 : 1 * c.t ∣ N := by rw [one_mul]; exact c.t_dvd
  let cₜ : CharIndex c.t 2 := charIndexRaise c c.t (by rw [hu, hv, mul_one, mul_one])
  have hser : ModularForm.levelRaise 1 (Gamma1_map_le_conjAct_scaleGL_of_dvd h1)
      (charIndexSeries cₜ) = charIndexSeries c := by
    ext z
    rw [ModularForm.levelRaise_apply, charIndexSeries_apply_of_eq_one cₜ _ hc,
      charIndexSeries_apply_of_eq_one c z hc, scaleGL_one, one_smul]
    rfl
  simpa only [hser, CharIndex.nebentypus_eq_one cₜ hc, MonoidHom.one_comp] using
    levelRaise_mem_eisensteinSpanOld h1 ht
      (Submodule.subset_span ⟨cₜ, rfl, rfl⟩ : charIndexSeries cₜ ∈ eisensteinSpan 2 cₜ.nebentypus)

lemma charIndexSeries_mem_eisensteinSpanOld (ha : ¬IsNewCharIndex a) :
    charIndexSeries a ∈ eisensteinSpanOld k a.nebentypus := by
  by_cases hpair : k = 2 ∧ a.psi = 1 ∧ a.phi = 1
  · rcases hpair with ⟨rfl, hpair⟩
    rw [CharIndex.nebentypus_eq_one a hpair]
    by_cases ht : a.t = N
    swap
    · exact charIndexSeries_mem_eisensteinSpanOld_of_t_ne a hpair ht
    have hu : a.u = 1 := CharIndex.u_eq_one_of_psi_eq_one hpair.1
    have hv : a.v = 1 := CharIndex.v_eq_one_of_phi_eq_one hpair.2
    -- `N = a.t` is neither `1` nor prime, so `N = p s` with `p` prime and `s ≠ 1`
    have hN1 : N ≠ 1 := fun hN ↦ ha (.inl ⟨ht.trans hN, by rw [hu, hv, hN, mul_one]⟩)
    have hNp : ¬N.Prime := fun hp ↦ ha (.inr ⟨rfl, hpair.1, hpair.2, ht, hp⟩)
    have hp : N.minFac.Prime := Nat.minFac_prime hN1
    have hps : N.minFac * (N / N.minFac) = N := Nat.mul_div_cancel' (Nat.minFac_dvd N)
    have hsN : N / N.minFac ≠ N := fun hs ↦ hp.ne_one <| by
      rwa [hs, Nat.mul_eq_right (NeZero.ne N)] at hps
    have : NeZero N.minFac := ⟨hp.ne_zero⟩
    have : NeZero (N / N.minFac) := NeZero.of_dvd (Dvd.intro_left _ hps)
    have : NeZero a.t := NeZero.of_dvd a.t_dvd
    let aₚ : CharIndex N 2 := charIndexRaise a N.minFac
      (by rw [hu, hv, mul_one, mul_one]; exact Nat.minFac_dvd N)
    let aₛ : CharIndex (N / N.minFac) 2 := charIndexRaise a (N / N.minFac)
      (by rw [hu, hv, mul_one, mul_one])
    have hcast : (N : ℂ) = N.minFac * (N / N.minFac : ℕ) := by exact_mod_cast hps.symm
    -- `E₂(z) - p s E₂(p s z) = (E₂(z) - p E₂(p z)) + p (E₂(p z) - s E₂(s p z))`
    have hser : charIndexSeries a = charIndexSeries aₚ + (N.minFac : ℂ) •
        ModularForm.levelRaise N.minFac (Gamma1_map_le_conjAct_scaleGL_of_dvd hps.dvd)
          (charIndexSeries aₛ) := by
      ext z
      have hz : scaleGL a.t • z = scaleGL (N / N.minFac) • scaleGL N.minFac • z :=
        UpperHalfPlane.ext <| by
          rw [coe_scaleGL_smul, coe_scaleGL_smul, coe_scaleGL_smul, ht, hcast]
          ring1
      have hpt : aₚ.t = N.minFac := rfl
      have hst : aₛ.t = N / N.minFac := rfl
      simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
        ModularForm.levelRaise_apply, charIndexSeries_apply_of_eq_one a _ hpair,
        charIndexSeries_apply_of_eq_one aₚ _ hpair, charIndexSeries_apply_of_eq_one aₛ _ hpair,
        correctedE2_apply, hz, hpt, hst]
      rw [ht, hcast]
      ring1
    rw [hser]
    refine add_mem (charIndexSeries_mem_eisensteinSpanOld_of_t_ne aₚ hpair fun h ↦ hNp (h ▸ hp))
      (Submodule.smul_mem _ _ ?_)
    simpa only [CharIndex.nebentypus_eq_one aₛ hpair, MonoidHom.one_comp] using
      levelRaise_mem_eisensteinSpanOld hps.dvd hsN
        (Submodule.subset_span ⟨aₛ, rfl, rfl⟩ : charIndexSeries aₛ ∈ eisensteinSpan 2 aₛ.nebentypus)
  have ha' : k = 2 → a.psi ≠ 1 ∨ a.phi ≠ 1 := fun hk ↦ not_and_or.mp fun h ↦ hpair ⟨hk, h⟩
  have huv : a.u * a.v ≠ N := fun huv ↦ ha <| .inl ⟨Nat.dvd_one.mp <|
    (Nat.mul_dvd_mul_iff_right (Nat.pos_of_ne_zero (NeZero.ne N))).mp <| by
      rw [one_mul]
      simpa only [huv] using a.level_dvd, huv⟩
  have : NeZero (a.u * a.v) := NeZero.of_dvd (dvd_of_mul_left_dvd a.level_dvd)
  have : NeZero a.t := NeZero.of_dvd a.t_dvd
  let a₀ : CharIndex (a.u * a.v) k := charIndexRaise a 1 (by rw [one_mul])
  have hser : ModularForm.levelRaise a.t (Gamma1_map_le_conjAct_scaleGL_of_dvd a.level_dvd)
      (charIndexSeries a₀) = charIndexSeries a := by
    ext z
    rw [ModularForm.levelRaise_apply, charIndexSeries_apply a z ha']
  have hχ : a.nebentypus = a₀.nebentypus.comp (ZMod.unitsMap (dvd_of_mul_left_dvd a.level_dvd)) :=
    nebentypus_charIndexRaise a₀ a.t a.level_dvd _
  rw [← hser, hχ]
  exact levelRaise_mem_eisensteinSpanOld a.level_dvd huv
    (Submodule.subset_span ⟨a₀, rfl, rfl⟩ : charIndexSeries a₀ ∈ eisensteinSpan k a₀.nebentypus)

/-- **The old Eisenstein subspace is spanned by the old series**: `E_k^old(N, χ)` is the span of the
Eisenstein series of the indices of character `χ` that are not new. -/
lemma eisensteinSpanOld_eq_span : eisensteinSpanOld k χ = Submodule.span ℂ
    (charIndexSeries '' {a | a.nebentypus = χ ∧ ¬IsNewCharIndex a}) := by
  refine (eisensteinSpanOld_le_span χ).antisymm <| Submodule.span_le.mpr ?_
  rintro _ ⟨a, ⟨rfl, ha⟩, rfl⟩
  exact charIndexSeries_mem_eisensteinSpanOld a ha

/-- **The old Eisenstein forms are Eisenstein forms**: `E_k^old(N, χ) ⊆ E_k(N, χ)`. -/
lemma eisensteinSpanOld_le_eisensteinSpan : eisensteinSpanOld k χ ≤ eisensteinSpan k χ := by
  rw [eisensteinSpanOld_eq_span]
  exact Submodule.span_mono (Set.image_mono fun _ ha ↦ ha.1)

/-- **The degeneracy maps preserve the Eisenstein subspace** (LMFDB `cmf.eisenstein_newspace`):
for a proper divisor `M` of `N`, a character `ψ` modulo `M` and `d * M ∣ N`, the map
`f(z) ↦ f(d z)` takes `E_k(M, ψ)` into `E_k(N, χ)`, where `χ` is the character modulo `N` induced
by `ψ`. -/
lemma levelRaise_mem_eisensteinSpan (hM : M ≠ N) (hf : f ∈ eisensteinSpan k ψ) :
    ModularForm.levelRaise d (Gamma1_map_le_conjAct_scaleGL_of_dvd h) f ∈ eisensteinSpan k
      (ψ.comp (ZMod.unitsMap ((Dvd.intro_left d rfl).trans h))) :=
  eisensteinSpanOld_le_eisensteinSpan _ (levelRaise_mem_eisensteinSpanOld h hM hf)

/-- **The Eisenstein subspace is spanned by its new and old parts**:
`E_k(N, χ) = E_k^new(N, χ) + E_k^old(N, χ)`. -/
lemma eisensteinSpanNew_sup_eisensteinSpanOld :
    eisensteinSpanNew k χ ⊔ eisensteinSpanOld k χ = eisensteinSpan k χ := by
  rw [eisensteinSpanOld_eq_span, eisensteinSpanNew, eisensteinSpan, ← Submodule.span_union,
    ← Set.image_union]
  congr 2
  ext a
  simp only [Set.mem_union, Set.mem_ofPred_eq]
  tauto

lemma eisensteinSpanNew_le_eisensteinSpan : eisensteinSpanNew k χ ≤ eisensteinSpan k χ :=
  le_sup_left.trans (eisensteinSpanNew_sup_eisensteinSpanOld χ).le

lemma linearIndepOn_id_range_charIndexSeries (hk : k ≠ 0) :
    LinearIndepOn ℂ id (Set.range (charIndexSeries : CharIndex N k → _) \ {0}) := by
  rcases k with _ | _ | _ | k
  · exact absurd rfl hk
  · rcases Finite.exists_equiv_fin (CharIndex N 1) with ⟨n, ⟨ι⟩⟩
    let R : Set (CharIndex N 1) := {b | ι b < ι b.swap}
    have hR : ∀ b ∈ R, b.swap ∉ R := fun b hb hbs ↦
      lt_asymm (hb : ι b < ι b.swap) (by simpa [R] using hbs)
    refine (CharIndex.linearIndepOn_weightOneForm hR).id_image.mono ?_
    rintro _ ⟨⟨b, rfl⟩, -⟩
    rcases lt_or_gt_of_ne (ι.injective.ne (b.swap_ne_self odd_one).symm) with h | h
    · exact ⟨b, h, rfl⟩
    · exact ⟨b.swap, by simpa [R] using h, b.weightOneForm_swap⟩
  · refine CharIndex.linearIndepOn_weightTwoForm.id_image.mono ?_
    rintro _ ⟨⟨b, rfl⟩, h0⟩
    exact ⟨b, h0, rfl⟩
  · exact (CharIndex.linearIndependent_form (by omega)).linearIndepOn_id.mono Set.sdiff_subset

lemma disjoint_span_charIndexSeries {S T : Set (CharIndex N k)} (hST : Disjoint S T)
    (hS : ∀ a ∈ S, a.swap ∈ S) (hT : ∀ a ∈ T, a.swap ∈ T) : Disjoint
    (Submodule.span ℂ (charIndexSeries '' S)) (Submodule.span ℂ (charIndexSeries '' T)) := by
  have hST' (R : Set (CharIndex N k)) : Disjoint (S ∩ R) (T ∩ R) :=
    hST.mono Set.inter_subset_left Set.inter_subset_left
  rcases k with _ | _ | _ | k
  · -- in weight `0` every series is `0`
    rw [Submodule.span_eq_bot.mpr (by rintro _ ⟨a, -, rfl⟩; rfl)]
    exact disjoint_bot_left
  · -- in weight `1`, a set `R` of representatives of the indices up to exchange
    rcases Finite.exists_equiv_fin (CharIndex N 1) with ⟨n, ⟨ι⟩⟩
    let R : Set (CharIndex N 1) := {a | ι a < ι a.swap}
    have hR : ∀ a ∈ R, a.swap ∉ R := fun a ha has ↦
      lt_asymm (ha : ι a < ι a.swap) (by simpa [R] using has)
    have hspan (U : Set (CharIndex N 1)) (hU : ∀ a ∈ U, a.swap ∈ U) : Submodule.span ℂ
        (charIndexSeries '' U) ≤ Submodule.span ℂ (charIndexSeries '' (U ∩ R)) := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨a, ha, rfl⟩
      rcases lt_or_gt_of_ne (ι.injective.ne (a.swap_ne_self odd_one).symm) with h | h
      · exact Submodule.subset_span ⟨a, ⟨ha, h⟩, rfl⟩
      · exact Submodule.subset_span ⟨a.swap, ⟨hU a ha, by simpa [R] using h⟩, a.weightOneForm_swap⟩
    exact ((linearIndepOn_union_iff (hST' R)).mp ((CharIndex.linearIndepOn_weightOneForm hR).mono
      (Set.union_subset Set.inter_subset_right Set.inter_subset_right))).2.2.mono (hspan S hS)
        (hspan T hT)
  · -- in weight `2`, the indices with a nonzero series
    let R : Set (CharIndex N 2) := {a | a.weightTwoForm ≠ 0}
    have hspan (U : Set (CharIndex N 2)) : Submodule.span ℂ (charIndexSeries '' U) ≤
        Submodule.span ℂ (charIndexSeries '' (U ∩ R)) := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨a, ha, rfl⟩
      by_cases h0 : a.weightTwoForm = 0
      · rw [SetLike.mem_coe, charIndexSeries_two, h0]
        exact zero_mem _
      · exact Submodule.subset_span ⟨a, ⟨ha, h0⟩, rfl⟩
    exact ((linearIndepOn_union_iff (hST' R)).mp (CharIndex.linearIndepOn_weightTwoForm.mono
      (Set.union_subset Set.inter_subset_right Set.inter_subset_right))).2.2.mono (hspan S)
        (hspan T)
  · exact (CharIndex.linearIndependent_form (N := N) (k := k + 3) (by omega)).disjoint_span_image
      hST

/-- **The new and old Eisenstein subspaces are independent**: `E_k^new(N, χ) ∩ E_k^old(N, χ) = 0`,
by the linear independence of the Eisenstein series (in weight `1`, of those of a set of indices
containing no index together with its exchange). -/
lemma disjoint_eisensteinSpanNew_eisensteinSpanOld :
    Disjoint (eisensteinSpanNew k χ) (eisensteinSpanOld k χ) := by
  rw [eisensteinSpanOld_eq_span]
  refine disjoint_span_charIndexSeries (Set.disjoint_left.mpr fun _ ha ha' ↦ ha'.2 ha.2) ?_ ?_ <;>
  rintro a ⟨ha, ha'⟩ <;>
  exact ⟨(CharIndex.nebentypus_swap a).trans ha, by rwa [isNewCharIndex_swap]⟩

end ModularForm
