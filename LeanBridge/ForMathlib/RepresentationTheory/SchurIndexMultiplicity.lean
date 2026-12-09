import LeanBridge.ForMathlib.RepresentationTheory.EndomorphismSubfield
import LeanBridge.ForMathlib.RepresentationTheory.FaithfulRealCharacter
import LeanBridge.ForMathlib.RepresentationTheory.SchurIndexMultiple
import TauCeti.RepresentationTheory.CharacterTable.CoefficientAction
import TauCeti.RepresentationTheory.CharacterTable.Realization
import TauCeti.RepresentationTheory.Dual

/-!
# The Schur index divides the multiplicities of a character afforded over a subfield of `ℂ`

Let `V` be an irreducible complex representation of a finite group `G` with character `χ`, let
`F ⊆ ℂ` be a subfield and `F(χ)` the field generated over `F` by the values of `χ`. The Schur index
`m` of `χ` over `F` (`FDRep.schurIndex`, LMFDB `group.representation.schur_index`) is the least
degree `[E : F(χ)]` of a field `F(χ) ⊆ E ⊆ ℂ` over which `V` is realized. This file proves the
classical theorem that `m` divides the multiplicity of `χ` in every character afforded over `F`
(Isaacs, Corollary 10.2): an irreducible representation over `F` containing `χ` has character
`m ψ`, where `ψ = ∑ σ ∘ χ` is the sum of the Galois conjugates of `χ` over `F`, over the
embeddings `σ` of `F(χ)` into `ℂ` (`FDRep.galoisOrbitSum`). The Schur index is positive, since `V`
is realized over `F(ζ)` for a root of unity `ζ` by Brauer's theorem, and restricting the scalars of
a realization of degree `m` affords `m ψ` over `F`. So the characters afforded over `F` are the sums
of the `m ψ`, and `c ψ` is afforded over `F` exactly when `m` divides `c`: exactly `m` copies of
the `F`-valued character `ψ` are needed to produce a representation with matrix entries in `F`
(LMFDB `group.min_faithful_linear`). Over `ℚ`, `ψ` is the irreducible rational character
`FDRep.rationalCharacter`, and over `ℝ` the real orbit sum `FDRep.realCharacter`.

The proof follows Isaacs (Chapter 10) and Serre (§12.2) and avoids the Wedderburn decomposition of
the group algebra. Let `U` be an irreducible representation over `F`. A maximal subfield `L` of its
equivariant endomorphisms makes it an absolutely irreducible representation `X` over `L`, with
character `Tr_{L/F} ∘ χ_X` (`EndomorphismSubfield.lean`), so `ℂ ⊗_F U` is the sum of the
irreducible representations with characters `τ ∘ χ_X` over the embeddings `τ : L → ℂ`. If `V` is
one of them, `X` realizes `V` over `E = τ(L)`, and the character of `U` is `[E : F(χ)] ψ`, since
`Tr_{E/F}(x) = [E : F(χ)] Tr_{F(χ)/F}(x)` for `x ∈ F(χ)`. The conjugates `σ ∘ χ` being distinct
irreducible characters, `ℂ ⊗_F U` contains `V` exactly `[E : F(χ)] ≥ m` times. Two irreducible
representations over `F` containing `V` are isomorphic, by Schur's lemma applied to a nonzero
intertwiner through `V`, so they contain `V` the same number `c ≥ m` of times, and by Maschke's
theorem every multiplicity of `V` over `F` is a multiple of `c`. One of them is `m`, so `c = m`.

## Main definitions

* `FDRep.galoisOrbitSum`: the sum `ψ` of the Galois conjugates over `F` of the character `χ` of a
  complex representation.

## Main results

* `FDRep.algebraMap_trace_eq_galoisOrbitSum` (LMFDB `group.min_faithful_linear`): `ψ` has values
  in `F`, its value at `g` being the trace from `F(χ)` to `F` of `χ(g)`.
* `FDRep.schurIndex_ne_zero`: the Schur index over `F` is positive.
* `FDRep.algebraMap_character_eq_schurIndex_mul_galoisOrbitSum`: an irreducible representation
  over `F` containing `V` has character `m ψ`.
* `FDRep.schurIndex_dvd_finrank_hom_baseChange` (Isaacs, Corollary 10.2; LMFDB
  `group.min_faithful_linear`): the Schur index divides the multiplicity of `V` in `ℂ ⊗_F U` for
  every representation `U` over `F`.
* `FDRep.exists_character_eq_mul_galoisOrbitSum_iff`: `c ψ` is afforded over `F` exactly when
  `m ∣ c`.
* `FDRep.exists_character_eq_iff_mem_closure`: the characters afforded over `F` are the sums of
  the `m ψ`.
* `FDRep.galoisOrbitSum_rat`, `FDRep.galoisOrbitSum_real`: over `ℚ` and `ℝ`, `ψ` is the
  irreducible rational character and the real orbit sum.
* `FDRep.schurIndex_real_pos`: the Schur index over `ℝ` of every complex representation is
  positive.
* `FDRep.exists_character_eq_schurIndex_mul_realCharacter` (LMFDB `group.min_faithful_linear`):
  `m` copies of the real orbit sum are afforded over `ℝ`, for `m` the Schur index over `ℝ`.
* `FDRep.exists_character_eq_mul_rationalCharacter_iff`,
  `FDRep.exists_character_eq_mul_realCharacter_iff`: the multiples of the irreducible rational
  character afforded over `ℚ`, and of the real orbit sum afforded over `ℝ`, are those by multiples
  of the Schur index.
* `FDRep.exists_character_eq_iff_mem_closure_rationalCharacter`,
  `FDRep.exists_character_eq_iff_mem_closure_realCharacter` (LMFDB `group.min_faithful_linear`):
  the characters afforded over `ℚ` are the sums of Schur index multiples of irreducible rational
  characters, and those afforded over `ℝ` the sums of Schur index multiples of real orbit sums.
* `FDRep.isLeast_schurIndex_rationalCharacter`, `FDRep.isLeast_schurIndex_realCharacter` (LMFDB
  `group.min_faithful_linear`): exactly Schur index many copies are needed, over `ℚ` and over `ℝ`.

## References

* I. M. Isaacs, *Character Theory of Finite Groups* (1976), Chapter 10.
* J.-P. Serre, *Linear Representations of Finite Groups* (1977), §12.2.
-/

open CategoryTheory Finset IntermediateField Module MonoidalCategory TauCeti

variable {F G : Type} [Field F] [Algebra F ℂ] [Group G] [Finite G] (V : FDRep ℂ G)

namespace IntermediateField

/-- **Embeddings into `ℂ` extend along a finite extension inside `ℂ`.** -/
lemma exists_algHom_apply_inclusion_eq {K E : IntermediateField F ℂ} [FiniteDimensional F E]
    (h : K ≤ E) (τ : K →ₐ[F] ℂ) : ∃ τ' : E →ₐ[F] ℂ, ∀ x, τ' (inclusion h x) = τ x := by
  rcases exists_algHom_of_splits (fun s ↦ ⟨.of_finite F s, IsAlgClosed.splits _⟩)
    (τ.comp (restrictAlgEquiv h).symm.toAlgHom) with ⟨τ', hτ'⟩
  exact ⟨τ', fun x ↦ (congr($hτ' (restrictAlgEquiv h x)) : τ' (inclusion h x) = _).trans
    (congrArg τ ((restrictAlgEquiv h).symm_apply_apply x))⟩

end IntermediateField

namespace FDRep

instance : FiniteDimensional F (V.characterField F) := by
  have : Finite (Set.range V.character) := (Set.finite_range V.character).to_subtype
  rw [characterField_def]
  exact finiteDimensional_adjoin fun _ ⟨g, hg⟩ ↦ hg ▸ (V.isIntegral_character g).tower_top

variable (F) in
/-- **The sum of the Galois conjugates of a character over `F`** (LMFDB
`group.min_faithful_linear`): for a complex representation `V` with character `χ`, the function
`ψ = ∑ σ ∘ χ` over the embeddings `σ` over `F` into `ℂ` of the field `F(χ)` generated over `F` by
the values of `χ`. The `σ ∘ χ` are the Galois conjugates of `χ` over `F`, each counted once, since
`F(χ)` is generated by the values of `χ`. -/
noncomputable def galoisOrbitSum (g : G) : ℂ :=
  ∑ σ : V.characterField F →ₐ[F] ℂ, σ ⟨V.character g, V.character_mem_characterField F g⟩

/-- **The sum of the Galois conjugates over `F` has values in `F`** (LMFDB
`group.min_faithful_linear`): its value at `g` is the trace from `F(χ)` to `F` of `χ(g)`. -/
lemma algebraMap_trace_eq_galoisOrbitSum (g : G) : algebraMap F ℂ (Algebra.trace F
    (V.characterField F) ⟨V.character g, V.character_mem_characterField F g⟩) =
      V.galoisOrbitSum F g := by
  have : CharZero F := (algebraMap F ℂ).charZero
  exact trace_eq_sum_embeddings ℂ

/-- **Extending scalars to `ℂ` keeps the dimension of the intertwiners.** -/
lemma finrank_hom_baseChange (X Y : FDRep F G) :
    finrank ℂ (FDRep.of (Representation.baseChange ℂ X.ρ) ⟶
      FDRep.of (Representation.baseChange ℂ Y.ρ)) = finrank F (X ⟶ Y) := by
  let _ : Fintype G := Fintype.ofFinite G
  have : CharZero F := (algebraMap F ℂ).charZero
  let _ : Invertible (Nat.card G : F) := invertibleOfNonzero (by simp)
  let _ : Invertible (Nat.card G : ℂ) := invertibleOfNonzero (by simp)
  apply Nat.cast_injective (R := ℂ)
  rw [← scalar_product_char_eq_finrank_equivariant, character_baseChange, character_baseChange,
    ← map_natCast (algebraMap F ℂ) (finrank F (X ⟶ Y)),
    ← scalar_product_char_eq_finrank_equivariant]
  simp

/-- **A representation over a subfield realizing an irreducible complex representation is
absolutely irreducible**: its equivariant endomorphisms are the scalars. -/
lemma finrank_hom_self_eq_one_of_iso [Simple V] {W : FDRep F G}
    (e : FDRep.of (Representation.baseChange ℂ W.ρ) ≅ V) : finrank F (W ⟶ W) = 1 := by
  rw [← finrank_hom_baseChange, (Linear.homCongr ℂ e e).finrank_eq,
    finrank_endomorphism_simple_eq_one]

/-- **The conjugates of an absolutely irreducible character are irreducible**: for a
representation `X` over a field `L` whose equivariant endomorphisms are the scalars, and a field
embedding `τ : L → ℂ`, the function `τ ∘ χ_X` is the character of an irreducible complex
representation, being a virtual character of norm `1` and positive degree. -/
lemma exists_simple_character_eq_comp {L : Type} [Field L] {X : FDRep L G}
    (hX : finrank L (X ⟶ X) = 1) (τ : L →+* ℂ) :
    ∃ Y : FDRep ℂ G, Simple Y ∧ Y.character = τ ∘ X.character := by
  let _ : Fintype G := Fintype.ofFinite G
  have : CharZero L := τ.charZero
  let _ : Invertible (Nat.card G : L) := invertibleOfNonzero (by simp)
  have hf : τ ∘ X.character ∈ virtualCharacters ℂ G :=
    τ.comp_mem_virtualCharacters (character_mem_virtualCharacters X)
  have hnorm : ClassFunction.characterPairing (ClassFunction.map τ (ClassFunction.ofFDRep X))
      (ClassFunction.map τ (ClassFunction.ofFDRep X)) = 1 := by
    rw [ClassFunction.characterPairing_map, ClassFunction.characterPairing_ofFDRep_eq_finrank, hX,
      Nat.cast_one, map_one]
  rcases exists_simple_character_eq_of_characterPairing_self_eq_one hf hnorm (n := finrank L X)
    (by simp) with ⟨Y, hY, -, hYχ⟩
  exact ⟨Y, hY, hYχ⟩

/-- **The multiplicity in a multiple of a sum of irreducible characters**: if the character of `W`
is `d` times the sum of the characters of irreducible representations `Y i`, then `V` occurs in `W`
with multiplicity `d` times the number of `i` with `χ_{Y i} = χ_V`. -/
lemma finrank_hom_eq_mul_card [Simple V] {W : FDRep ℂ G} {ι : Type} [Fintype ι] (Y : ι → FDRep ℂ G)
    [∀ i, Simple (Y i)] {d : ℕ} (h : ∀ g, W.character g = d * ∑ i, (Y i).character g) :
    finrank ℂ (V ⟶ W) = d * Nat.card {i // (Y i).character = V.character} := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  let _ : Invertible (Nat.card G : ℂ) := invertibleOfNonzero (by simp)
  have hY (i : ι) : (Nat.card G : ℂ)⁻¹ * ∑ g, (Y i).character g * V.character g⁻¹ =
      if (Y i).character = V.character then 1 else 0 := by
    rw [scalar_product_char_eq_finrank_equivariant, finrank_hom_simple_simple, Nat.cast_ite]
    exact if_congr
      ⟨fun ⟨e⟩ ↦ (char_iso e).symm, fun h ↦ nonempty_iso_of_character_eq V (Y i) h.symm⟩ rfl rfl
  apply Nat.cast_injective (R := ℂ)
  rw [← scalar_product_char_eq_finrank_equivariant,
    Nat.card_eq_fintype_card (α := {i // (Y i).character = V.character}), Fintype.card_subtype,
    Nat.cast_mul, natCast_card_filter, ← sum_congr rfl fun i _ ↦ hY i]
  simp only [h, mul_sum, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun i _ ↦ sum_congr rfl fun g _ ↦ by ring1

/-- **Every character afforded over `F` is a sum of irreducible ones**: by Maschke's theorem a
representation of `G` over `F` is a direct sum of irreducible ones. -/
lemma character_mem_closure_simple (U : FDRep F G) :
    U.character ∈ AddSubmonoid.closure {χ | ∃ U₀ : FDRep F G, Simple U₀ ∧ U₀.character = χ} := by
  have : CharZero F := (algebraMap F ℂ).charZero
  have : NeZero (Nat.card G : F) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
  induction hn : finrank F U using Nat.strong_induction_on generalizing U with
  | _ n ih =>
    by_cases hs : Simple U
    · exact AddSubmonoid.subset_closure ⟨U, hs, rfl⟩
    rcases (finrank F U).eq_zero_or_pos with h0 | hpos
    · have : Subsingleton U := finrank_zero_iff.mp h0
      have hχ : U.character = 0 := funext fun g ↦
        (congrArg (LinearMap.trace F U) (Subsingleton.elim (U.ρ g) 0)).trans (map_zero _)
      exact hχ ▸ zero_mem _
    have : Nontrivial U := nontrivial_of_finrank_pos hpos
    have hS : ∃ S : Subrepresentation U.ρ, S ≠ ⊥ ∧ S ≠ ⊤ := by
      by_contra! h
      have : Nontrivial (Subrepresentation U.ρ) :=
        ⟨⊥, ⊤, fun h' ↦ bot_ne_top (congrArg Subrepresentation.toSubmodule h')⟩
      exact hs ((simple_iff_isIrreducible U).mpr ⟨fun S ↦ or_iff_not_imp_left.mpr (h S)⟩)
    rcases hS with ⟨S, hSbot, hStop⟩
    rcases exists_isCompl S with ⟨T, hST⟩
    have hlt (R : Subrepresentation U.ρ) (hR : R ≠ ⊤) : finrank F R.toSubmodule < n :=
      hn ▸ Submodule.finrank_lt fun h ↦ hR (Subrepresentation.toSubmodule_injective h)
    have hχ : U.character =
        (FDRep.of S.toRepresentation).character + (FDRep.of T.toRepresentation).character := by
      rw [character_of, character_of]
      exact (Subrepresentation.char_add_eq_of_isCompl hST).symm
    rw [hχ]
    exact add_mem (ih _ (hlt S hStop) _ rfl)
      (ih _ (hlt T fun hT ↦ hSbot (by simpa [hT] using hST.inf_eq_bot)) _ rfl)

/-- **A common multiplicity in the irreducible representations divides every multiplicity**: if `V`
occurs `0` or `c` times in `ℂ ⊗_F U₀` for every irreducible representation `U₀` over `F`, then `c`
divides the multiplicity of `V` in `ℂ ⊗_F U` for every representation `U` over `F`, its character
being a sum of irreducible ones and the multiplicity of `V` being additive in the character. -/
lemma dvd_finrank_hom_baseChange {c : ℕ} (h : ∀ U₀ : FDRep F G, Simple U₀ →
    0 < finrank ℂ (V ⟶ FDRep.of (Representation.baseChange ℂ U₀.ρ)) →
      finrank ℂ (V ⟶ FDRep.of (Representation.baseChange ℂ U₀.ρ)) = c) (U : FDRep F G) :
    c ∣ finrank ℂ (V ⟶ FDRep.of (Representation.baseChange ℂ U.ρ)) := by
  let _ : Fintype G := Fintype.ofFinite G
  let _ : Invertible (Nat.card G : ℂ) := invertibleOfNonzero (by simp)
  let ℓ (χ : G → F) : ℂ := (Nat.card G : ℂ)⁻¹ * ∑ g, algebraMap F ℂ (χ g) * V.character g⁻¹
  have hmul (X : FDRep F G) :
      (finrank ℂ (V ⟶ FDRep.of (Representation.baseChange ℂ X.ρ)) : ℂ) = ℓ X.character := by
    rw [← scalar_product_char_eq_finrank_equivariant, character_baseChange]
    rfl
  have hgen (U₀ : FDRep F G) (hU₀ : Simple U₀) : ∃ k : ℕ, ((c * k : ℕ) : ℂ) = ℓ U₀.character := by
    rcases (finrank ℂ (V ⟶ FDRep.of (Representation.baseChange ℂ U₀.ρ))).eq_zero_or_pos with h0 | h0
    · exact ⟨0, by rw [← hmul, h0, mul_zero]⟩
    · exact ⟨1, by rw [← hmul, h U₀ hU₀ h0, mul_one]⟩
  have hU : ∃ k : ℕ, ((c * k : ℕ) : ℂ) = ℓ U.character := by
    refine AddSubmonoid.closure_induction ?_ ⟨0, by simp [ℓ]⟩ ?_ (character_mem_closure_simple U)
    · rintro _ ⟨U₀, hU₀, rfl⟩
      exact hgen U₀ hU₀
    · rintro χ₁ χ₂ - - ⟨k₁, h₁⟩ ⟨k₂, h₂⟩
      refine ⟨k₁ + k₂, ?_⟩
      simp only [mul_add, Nat.cast_add, h₁, h₂, ℓ, Pi.add_apply, map_add, add_mul, sum_add_distrib]
  rcases hU with ⟨k, hk⟩
  exact ⟨k, (Nat.cast_injective (hk.trans (hmul U).symm)).symm⟩

/-- **Two irreducible representations over `F` containing `V` contain it equally often**: a nonzero
map `ℂ ⊗_F U₁ → V → ℂ ⊗_F U₂` gives a nonzero intertwiner `U₁ → U₂`, an isomorphism by Schur's
lemma. -/
lemma finrank_hom_baseChange_eq_of_simple [Simple V] {U₁ U₂ : FDRep F G} [Simple U₁] [Simple U₂]
    (h₁ : 0 < finrank ℂ (V ⟶ FDRep.of (Representation.baseChange ℂ U₁.ρ)))
    (h₂ : 0 < finrank ℂ (V ⟶ FDRep.of (Representation.baseChange ℂ U₂.ρ))) :
    finrank ℂ (V ⟶ FDRep.of (Representation.baseChange ℂ U₁.ρ)) =
      finrank ℂ (V ⟶ FDRep.of (Representation.baseChange ℂ U₂.ρ)) := by
  let _ : Fintype G := Fintype.ofFinite G
  let _ : Invertible (Nat.card G : ℂ) := invertibleOfNonzero (by simp)
  rcases finrank_pos_iff_exists_ne_zero.mp (h₁.trans_eq (finrank_hom_comm V _)) with ⟨f, hf⟩
  rcases finrank_pos_iff_exists_ne_zero.mp h₂ with ⟨g, hg⟩
  have : Mono g := mono_of_ne_zero_from_simple hg
  rcases finrank_pos_iff_exists_ne_zero.mp ((finrank_pos_iff_exists_ne_zero.mpr
    ⟨f ≫ g, fun h ↦ hf ((cancel_mono g).mp (h.trans Limits.zero_comp.symm))⟩).trans_eq
      (finrank_hom_baseChange U₁ U₂)) with ⟨φ, hφ⟩
  have : IsIso φ := isIso_of_hom_simple hφ
  exact (Linear.homCongr ℂ (Iso.refl V) ((baseChangeFDRep ℂ).mapIso (asIso φ))).finrank_eq

/-- **The trace of a realization of `V`**: for a representation `W` over a field `F(χ) ⊆ E ⊆ ℂ` of
finite degree over `F` with `ℂ ⊗_E W ≅ V`, the trace `Tr_{E/F} ∘ χ_W` is `[E : F(χ)]` times the sum
of the embeddings of `F(χ)` into `ℂ` applied to `χ`. -/
lemma algebraMap_trace_character_eq {E : IntermediateField F ℂ} [FiniteDimensional F E]
    (hE : V.characterField F ≤ E) {W : FDRep E G}
    (e : FDRep.of (Representation.baseChange ℂ W.ρ) ≅ V) (g : G) :
    algebraMap F ℂ (Algebra.trace F E (W.character g)) =
      (V.characterField F).relfinrank E * V.galoisOrbitSum F g := by
  have hx : W.character g = inclusion hE ⟨V.character g, V.character_mem_characterField F g⟩ :=
    Subtype.ext (congrFun ((character_baseChange W).symm.trans (char_iso e)) g)
  rw [hx, trace_inclusion, nsmul_eq_mul, map_mul, map_natCast, algebraMap_trace_eq_galoisOrbitSum]

/-- **A multiple of the orbit sum of `χ` afforded over `F` contains `χ` that many times**: if the
character of `U` is `d` times the sum of the embeddings of `F(χ)` into `ℂ` applied to `χ`, then
`V` occurs `d` times in `ℂ ⊗_F U`. The conjugates `σ ∘ χ` are irreducible characters, distinct for
distinct embeddings `σ` since `F(χ)` is generated by the values of `χ`, so only `σ = id`
contributes. -/
lemma finrank_hom_baseChange_eq_of_isRealizedOver [Simple V] {E : IntermediateField F ℂ}
    [FiniteDimensional F E] (hE : V.characterField F ≤ E) (hV : V.IsRealizedOver F E)
    {U : FDRep F G} {d : ℕ} (hU : ∀ g, algebraMap F ℂ (U.character g) = d * V.galoisOrbitSum F g) :
    finrank ℂ (V ⟶ FDRep.of (Representation.baseChange ℂ U.ρ)) = d := by
  rcases hV with ⟨W, ⟨e⟩⟩
  have hx (g : G) :
      W.character g = inclusion hE ⟨V.character g, V.character_mem_characterField F g⟩ :=
    Subtype.ext (congrFun ((character_baseChange W).symm.trans (char_iso e)) g)
  choose σ' hσ' using fun σ : V.characterField F →ₐ[F] ℂ ↦ exists_algHom_apply_inclusion_eq hE σ
  choose Y hY hYχ using fun σ ↦
    exists_simple_character_eq_comp (finrank_hom_self_eq_one_of_iso V e) (σ' σ).toRingHom
  have hYσ (σ : V.characterField F →ₐ[F] ℂ) (g : G) :
      (Y σ).character g = σ ⟨V.character g, V.character_mem_characterField F g⟩ := by
    rw [hYχ σ, Function.comp_apply, hx g]
    exact hσ' σ _
  have key (σ : V.characterField F →ₐ[F] ℂ) :
      (Y σ).character = V.character ↔ σ = (V.characterField F).val := by
    refine ⟨fun h ↦ adjoin_algHom_ext F ?_, fun h ↦ funext fun g ↦ (hYσ σ g).trans ?_⟩
    · rintro _ ⟨g, rfl⟩
      exact (hYσ σ g).symm.trans (congrFun h g)
    · rw [h]
      rfl
  have hcard : Nat.card {σ // (Y σ).character = V.character} = 1 :=
    Nat.card_eq_one_iff_unique.mpr ⟨⟨fun a b ↦ Subtype.ext (((key a).mp a.2).trans
      ((key b).mp b.2).symm)⟩, ⟨⟨_, (key _).mpr rfl⟩⟩⟩
  rw [finrank_hom_eq_mul_card V Y (d := d) fun g ↦ by
    simp only [character_baseChange, Function.comp_apply, hU g, galoisOrbitSum, hYσ], hcard,
    mul_one]

/-- **An irreducible representation over `F` containing `V` contains it `[E : F(χ)]` times, with
character `[E : F(χ)] ψ`, for a field `E` over which `V` is realized** (Isaacs, Chapter 10; Serre,
§12.2), where `ψ` is the sum of the embeddings of `F(χ)` into `ℂ` applied to `χ`. A maximal
subfield `L` of its equivariant endomorphisms makes it an absolutely irreducible representation `X`
over `L` with character `Tr_{L/F} ∘ χ_X`, so its scalar extension to `ℂ` is the sum of the
irreducible representations with characters `τ ∘ χ_X` over the embeddings `τ : L → ℂ`. One of them
is `V`, and `X` realizes `V` over the image `E = τ(L)`. -/
lemma exists_relfinrank_eq_finrank_hom_baseChange [Simple V] {U : FDRep F G} [Simple U]
    (hU : 0 < finrank ℂ (V ⟶ FDRep.of (Representation.baseChange ℂ U.ρ))) :
    ∃ E : IntermediateField F ℂ, V.characterField F ≤ E ∧ V.IsRealizedOver F E ∧
      (∀ g, algebraMap F ℂ (U.character g) =
        (V.characterField F).relfinrank E * V.galoisOrbitSum F g) ∧
      (V.characterField F).relfinrank E =
        finrank ℂ (V ⟶ FDRep.of (Representation.baseChange ℂ U.ρ)) := by
  have : CharZero F := (algebraMap F ℂ).charZero
  rcases U.exists_finrank_hom_self_eq_one_character_eq_trace with ⟨L, _, _, _, X, hX, hUX⟩
  choose Y hY hYχ using fun τ : L →ₐ[F] ℂ ↦ exists_simple_character_eq_comp hX τ.toRingHom
  have hcard : finrank ℂ (V ⟶ FDRep.of (Representation.baseChange ℂ U.ρ)) =
      1 * Nat.card {τ // (Y τ).character = V.character} :=
    finrank_hom_eq_mul_card V Y fun g ↦ by
      rw [character_baseChange, Function.comp_apply, hUX g, trace_eq_sum_embeddings, Nat.cast_one,
        one_mul]
      exact sum_congr rfl fun τ _ ↦ (congrFun (hYχ τ) g).symm
  rcases Nat.card_pos_iff.mp ((hcard.trans (one_mul _)) ▸ hU) with ⟨⟨τ, hτ⟩, -⟩
  let e : L ≃ₐ[F] τ.fieldRange := τ.equivFieldRange
  have : FiniteDimensional F τ.fieldRange := e.toLinearEquiv.finiteDimensional
  let _ : Algebra L τ.fieldRange := e.toRingEquiv.toRingHom.toAlgebra
  let X' : FDRep τ.fieldRange G := FDRep.of (Representation.baseChange τ.fieldRange X.ρ)
  have hX' (g : G) : X'.character g = e (X.character g) := congrFun (character_baseChange X) g
  have hτχ (g : G) : τ (X.character g) = V.character g := by
    rw [← hτ, hYχ τ]
    rfl
  have hE : V.characterField F ≤ τ.fieldRange :=
    (characterField_le_iff V F _).mpr fun g ↦ ⟨X.character g, hτχ g⟩
  rcases nonempty_iso_of_character_eq (FDRep.of (Representation.baseChange ℂ X'.ρ)) V
    (funext fun g ↦ (congrFun (character_baseChange X') g).trans <|
      (congrArg (algebraMap τ.fieldRange ℂ) (hX' g)).trans (hτχ g)) with ⟨i⟩
  refine ⟨τ.fieldRange, hE, ⟨X', ⟨i⟩⟩, ?hχ,
    (finrank_hom_baseChange_eq_of_isRealizedOver V hE ⟨X', ⟨i⟩⟩ ?hχ).symm⟩
  intro g
  rw [hUX g, ← Algebra.trace_eq_of_algEquiv e, ← hX' g, algebraMap_trace_character_eq V hE i g]

/-- **An irreducible representation over `F` contains an irreducible complex representation**: a
maximal subfield `L` of its equivariant endomorphisms makes it an absolutely irreducible
representation `X` over `L`, so its scalar extension to `ℂ` contains the irreducible representation
with character `τ ∘ χ_X`, for an embedding `τ : L → ℂ`. -/
lemma exists_simple_finrank_hom_baseChange_pos (U : FDRep F G) [Simple U] :
    ∃ W : FDRep ℂ G, Simple W ∧ 0 < finrank ℂ (W ⟶ FDRep.of (Representation.baseChange ℂ U.ρ)) := by
  have : CharZero F := (algebraMap F ℂ).charZero
  rcases U.exists_finrank_hom_self_eq_one_character_eq_trace with ⟨L, _, _, _, X, hX, hUX⟩
  choose Y hY hYχ using fun τ : L →ₐ[F] ℂ ↦ exists_simple_character_eq_comp hX τ.toRingHom
  let τ₀ : L →ₐ[F] ℂ := IsAlgClosed.lift
  have hcard : finrank ℂ (Y τ₀ ⟶ FDRep.of (Representation.baseChange ℂ U.ρ)) =
      1 * Nat.card {τ // (Y τ).character = (Y τ₀).character} :=
    finrank_hom_eq_mul_card (Y τ₀) Y fun g ↦ by
      rw [character_baseChange, Function.comp_apply, hUX g, trace_eq_sum_embeddings, Nat.cast_one,
        one_mul]
      exact sum_congr rfl fun τ _ ↦ (congrFun (hYχ τ) g).symm
  refine ⟨Y τ₀, hY τ₀, ?_⟩
  rw [hcard, one_mul, Nat.card_pos_iff]
  exact ⟨⟨⟨τ₀, rfl⟩⟩, inferInstance⟩

/-- **The Schur index over a subfield of `ℂ` is positive**: by Brauer's theorem, `V` is realized
over `F(ζ)`, for `ζ` a primitive root of unity of order the exponent of `G`, a field of finite
degree over `F(χ)`. -/
lemma schurIndex_ne_zero [Simple V] : V.schurIndex F ≠ 0 := by
  have hn : Monoid.exponent G ≠ 0 := Monoid.exponent_ne_zero_of_finite
  have : NeZero (Monoid.exponent G) := ⟨hn⟩
  rcases HasEnoughRootsOfUnity.exists_isPrimitiveRoot ℂ (Monoid.exponent G) with ⟨ζ, hζ⟩
  have : FiniteDimensional F F⟮ζ⟯ :=
    adjoin.finiteDimensional (hζ.isIntegral (Nat.pos_of_ne_zero hn)).tower_top
  have hadj : Algebra.adjoin ℤ {ζ} ≤ F⟮ζ⟯.toSubalgebra.restrictScalars ℤ :=
    Algebra.adjoin_le fun _ hz ↦ subset_adjoin F _ hz
  have hle : V.characterField F ≤ F⟮ζ⟯ :=
    (V.characterField_le_iff F _).mpr fun g ↦ hadj (V.char_mem_adjoin_of_isPrimitiveRoot hζ g)
  have hrank :
      finrank F (V.characterField F) * (V.characterField F).relfinrank F⟮ζ⟯ = finrank F F⟮ζ⟯ := by
    rw [← relfinrank_bot_left, ← relfinrank_bot_left, relfinrank_mul_relfinrank bot_le hle]
  have hζ' : IsPrimitiveRoot (⟨ζ, mem_adjoin_simple_self F ζ⟩ : F⟮ζ⟯) (Monoid.exponent G) :=
    IsPrimitiveRoot.coe_submonoidClass_iff.mp hζ
  rcases V.exists_simple_nonempty_iso_baseChange_of_isPrimitiveRoot hζ' dvd_rfl with ⟨W, -, -, hW⟩
  exact (Nat.sInf_mem ⟨_, Nat.pos_of_ne_zero (right_ne_zero_of_mul
    (hrank.trans_ne finrank_pos.ne')), _, hle, rfl, W, hW⟩ : V.schurIndex F ∈ _).1.ne'

/-- **A positive Schur index is attained by a field of finite degree**: the degree `m` of a field
`F(χ) ⊆ E ⊆ ℂ` over which `V` is realized, `E` being of degree `[F(χ) : F] m` over `F`. -/
lemma exists_finiteDimensional_relfinrank_eq_schurIndex (hm : 0 < V.schurIndex F) :
    ∃ E : IntermediateField F ℂ, FiniteDimensional F E ∧ V.characterField F ≤ E ∧
      (V.characterField F).relfinrank E = V.schurIndex F ∧ V.IsRealizedOver F E := by
  rcases exists_relfinrank_eq_schurIndex hm with ⟨E, hE, hd, hV⟩
  have hrank : finrank F (V.characterField F) * V.schurIndex F = finrank F E := by
    rw [← hd, ← relfinrank_bot_left, ← relfinrank_bot_left, relfinrank_mul_relfinrank bot_le hE]
  exact ⟨E, Module.finite_of_finrank_pos <| hrank ▸ Nat.mul_pos finrank_pos hm, hE, hd, hV⟩

/-- **Schur index many copies of the orbit sum of `χ` are afforded over `F`**: for a positive
Schur index `m` of `χ` over `F`, `m` times the sum of the embeddings of `F(χ)` into `ℂ` applied to
`χ` is the character of a representation over `F`, obtained by restricting the scalars of a
realization of `V` over a field of degree `m` over `F(χ)`. -/
lemma exists_character_eq_schurIndex_mul_galoisOrbitSum (hm : 0 < V.schurIndex F) : ∃ U : FDRep F G,
    ∀ g, algebraMap F ℂ (U.character g) = V.schurIndex F * V.galoisOrbitSum F g := by
  rcases exists_finiteDimensional_relfinrank_eq_schurIndex V hm with ⟨E, _, hE, hd, W, ⟨e⟩⟩
  exact W.exists_character_eq_trace.imp fun U hU g ↦ by
    rw [hU g, algebraMap_trace_character_eq V hE e g, hd]

/-- **An irreducible representation over `F` containing `V` contains it Schur index many times**
(Isaacs, Chapter 10): it contains `V` exactly `[E : F(χ)] ≥ m` times for a field `E` realizing
`V`, so that the Schur index `m` is positive. Restricting the scalars of a realization of `V` over
a field of degree `m` over `F(χ)` gives a representation over `F` containing `V` exactly `m` times,
and the irreducible representations over `F` containing `V` all contain it equally often, so that
this number divides `m`. -/
lemma finrank_hom_baseChange_eq_schurIndex [Simple V] {U : FDRep F G} [Simple U]
    (hU : 0 < finrank ℂ (V ⟶ FDRep.of (Representation.baseChange ℂ U.ρ))) :
    finrank ℂ (V ⟶ FDRep.of (Representation.baseChange ℂ U.ρ)) = V.schurIndex F := by
  rcases exists_relfinrank_eq_finrank_hom_baseChange V hU with ⟨E', hE', hV', -, hc⟩
  have hm : 0 < V.schurIndex F := Nat.pos_of_ne_zero V.schurIndex_ne_zero
  rcases exists_finiteDimensional_relfinrank_eq_schurIndex V hm with ⟨E, _, hE, -, hV⟩
  rcases exists_character_eq_schurIndex_mul_galoisOrbitSum V hm with ⟨U₀, hU₀⟩
  have hdvd : finrank ℂ (V ⟶ FDRep.of (Representation.baseChange ℂ U.ρ)) ∣ V.schurIndex F :=
    finrank_hom_baseChange_eq_of_isRealizedOver V hE hV hU₀ ▸
      dvd_finrank_hom_baseChange V (fun _ _ h ↦ finrank_hom_baseChange_eq_of_simple V h hU) U₀
  exact le_antisymm (Nat.le_of_dvd hm hdvd) (hc ▸ Nat.sInf_le ⟨hc ▸ hU, E', hE', rfl, hV'⟩)

/-- **The character of an irreducible representation over `F` containing `χ` is `m ψ`** (Isaacs,
Chapter 10): for `m` the Schur index of `χ` over `F` and `ψ` the sum of the embeddings of `F(χ)`
into `ℂ` applied to `χ`. -/
lemma algebraMap_character_eq_schurIndex_mul_galoisOrbitSum [Simple V] {U : FDRep F G} [Simple U]
    (hU : 0 < finrank ℂ (V ⟶ FDRep.of (Representation.baseChange ℂ U.ρ))) (g : G) :
    algebraMap F ℂ (U.character g) = V.schurIndex F * V.galoisOrbitSum F g := by
  rcases exists_relfinrank_eq_finrank_hom_baseChange V hU with ⟨E, -, -, hχ, hc⟩
  rw [hχ g, hc, finrank_hom_baseChange_eq_schurIndex V hU]

/-- **The Schur index divides the multiplicity of `χ` in every character afforded over `F`**
(Isaacs, Corollary 10.2; LMFDB `group.min_faithful_linear`): for an irreducible complex
representation `V` with character `χ` and Schur index `m` over a subfield `F` of `ℂ`, and every
representation `U` of `G` over `F`, `m` divides the multiplicity of `V` in `ℂ ⊗_F U`, since the
irreducible representations over `F` containing `V` contain it exactly `m` times. -/
lemma schurIndex_dvd_finrank_hom_baseChange [Simple V] (U : FDRep F G) :
    V.schurIndex F ∣ finrank ℂ (V ⟶ FDRep.of (Representation.baseChange ℂ U.ρ)) :=
  dvd_finrank_hom_baseChange V (fun _ _ h ↦ finrank_hom_baseChange_eq_schurIndex V h) U

/-- **Exactly the multiples of the Schur index of the orbit sum of `χ` are afforded over `F`**: for
the Schur index `m` of `χ` over `F`, `c` times the sum `ψ` of the Galois conjugates of `χ` over `F`
is the character of a representation over `F` exactly when `m` divides `c`. -/
lemma exists_character_eq_mul_galoisOrbitSum_iff [Simple V] (c : ℕ) :
    (∃ U : FDRep F G, ∀ g, algebraMap F ℂ (U.character g) = c * V.galoisOrbitSum F g) ↔
      V.schurIndex F ∣ c := by
  have hm : 0 < V.schurIndex F := Nat.pos_of_ne_zero V.schurIndex_ne_zero
  refine ⟨fun ⟨U, hU⟩ ↦ ?_, fun ⟨j, hj⟩ ↦ ?_⟩
  · rcases exists_finiteDimensional_relfinrank_eq_schurIndex V hm with ⟨E, _, hE, -, hV⟩
    exact finrank_hom_baseChange_eq_of_isRealizedOver V hE hV hU ▸
      schurIndex_dvd_finrank_hom_baseChange V U
  rcases exists_character_eq_schurIndex_mul_galoisOrbitSum V hm with ⟨U, hU⟩
  refine ⟨U ⊗ FDRep.of (Representation.trivial F G (Fin j → F)), fun g ↦ ?_⟩
  rw [char_tensor, Pi.mul_apply, character_of, Representation.char_trivial, finrank_fin_fun,
    map_mul, hU g, map_natCast, hj, Nat.cast_mul]
  ring1

/-- **The characters afforded over `F` are the sums of Schur index multiples of orbit sums**
(Isaacs, Chapter 10; LMFDB `group.min_faithful_linear`): a function `θ : G → ℂ` is the character
of a representation over `F` exactly when it is a sum of functions `m ψ`, for `χ` an irreducible
complex character, `m` its Schur index over `F` and `ψ` the sum of its Galois conjugates over `F`.
The character of an irreducible representation over `F` is one of them, and `m ψ` is afforded over
`F` by restriction of scalars. -/
lemma exists_character_eq_iff_mem_closure (θ : G → ℂ) :
    (∃ U : FDRep F G, ∀ g, algebraMap F ℂ (U.character g) = θ g) ↔ θ ∈ AddSubmonoid.closure
      {ψ | ∃ W : FDRep ℂ G, Simple W ∧ ∀ g, ψ g = W.schurIndex F * W.galoisOrbitSum F g} := by
  refine ⟨fun ⟨U, hU⟩ ↦ ?_, fun h ↦ ?_⟩
  · have hθ : (algebraMap F ℂ).compLeft G U.character = θ := funext hU
    rw [← hθ]
    refine AddSubmonoid.closure_induction ?_ ?_ ?_ (character_mem_closure_simple U)
    · rintro _ ⟨U₀, hU₀, rfl⟩
      rcases exists_simple_finrank_hom_baseChange_pos U₀ with ⟨W, hW, hpos⟩
      exact AddSubmonoid.subset_closure
        ⟨W, hW, algebraMap_character_eq_schurIndex_mul_galoisOrbitSum W hpos⟩
    · rw [map_zero]
      exact zero_mem _
    · rintro χ₁ χ₂ - - h₁ h₂
      rw [map_add]
      exact add_mem h₁ h₂
  have h0 : ∃ U : FDRep F G, ∀ g, algebraMap F ℂ (U.character g) = (0 : G → ℂ) g :=
    ⟨FDRep.of (Representation.trivial F G (Fin 0 → F)), fun g ↦ by
      rw [character_of, Representation.char_trivial, finrank_fin_fun, Nat.cast_zero, map_zero,
        Pi.zero_apply]⟩
  refine AddSubmonoid.closure_induction ?_ h0 ?_ h
  · rintro ψ ⟨W, hW, hψ⟩
    exact (exists_character_eq_schurIndex_mul_galoisOrbitSum W
      (Nat.pos_of_ne_zero W.schurIndex_ne_zero)).imp fun U hU g ↦ (hU g).trans (hψ g).symm
  · rintro θ₁ θ₂ - - ⟨U₁, h₁⟩ ⟨U₂, h₂⟩
    exact ⟨U₁ ⊞ U₂, fun g ↦ by rw [char_biprod, Pi.add_apply, map_add, h₁ g, h₂ g, Pi.add_apply]⟩

/-- **The Schur index over `ℝ` is positive**: every complex representation is realized over `ℂ`,
which has finite degree over `ℝ(χ)`. -/
lemma schurIndex_real_pos : 0 < V.schurIndex ℝ := by
  let _ : Algebra ℂ (⊤ : IntermediateField ℝ ℂ) := topEquiv.symm.toRingEquiv.toRingHom.toAlgebra
  have hV : V.IsRealizedOver ℝ ⊤ := ⟨FDRep.of (Representation.baseChange _ V.ρ),
    nonempty_iso_of_character_eq _ _ (funext fun g ↦ by
      rw [character_baseChange, character_baseChange]
      rfl)⟩
  have h : (V.characterField ℝ).relfinrank ⊤ ≠ 0 := by
    rw [relfinrank_top_right]
    exact finrank_pos.ne'
  exact (Nat.sInf_mem ⟨_, Nat.pos_of_ne_zero h, ⊤, le_top, rfl, hV⟩ : V.schurIndex ℝ ∈ _).1

/-- **Over `ℚ`, the sum of the Galois conjugates is the irreducible rational character.** -/
lemma galoisOrbitSum_rat : V.galoisOrbitSum ℚ = V.rationalCharacter :=
  funext V.sum_algHom_characterField_eq_rationalCharacter

/-- **Over `ℝ`, the sum of the Galois conjugates is the real orbit sum**: the embeddings `τ` of
`ℝ(χ)` into `ℂ` are the restrictions of the identity and of complex conjugation, two of them
agreeing on the values of `χ` only if they are equal, so the functions `τ ∘ χ` are the distinct
conjugates of `χ` over `ℝ`. -/
lemma galoisOrbitSum_real : V.galoisOrbitSum ℝ = V.realCharacter := by
  classical
  let Φ : (V.characterField ℝ →ₐ[ℝ] ℂ) → G → ℂ :=
    fun τ g ↦ τ ⟨V.character g, V.character_mem_characterField ℝ g⟩
  have hΦ : Function.Injective Φ := fun τ₁ τ₂ h ↦ adjoin_algHom_ext ℝ <| by
    rintro _ ⟨g, rfl⟩
    exact congrFun h g
  have himage : univ.image Φ = V.finite_realGaloisConjugates.toFinset := by
    ext ψ
    rw [mem_image, V.finite_realGaloisConjugates.mem_toFinset]
    refine ⟨?_, ?_⟩
    · rintro ⟨τ, -, rfl⟩
      rcases exists_algHom_of_splits (fun s ↦ ⟨.of_finite ℝ s, IsAlgClosed.splits _⟩) τ with ⟨σ, hσ⟩
      exact ⟨.ofBijective σ ((inferInstance : Algebra.IsAlgebraic ℝ ℂ).algHom_bijective σ),
        funext fun g ↦ congr($hσ ⟨V.character g, V.character_mem_characterField ℝ g⟩)⟩
    · rintro ⟨σ, rfl⟩
      exact ⟨σ.toAlgHom.comp (V.characterField ℝ).val, mem_univ _, rfl⟩
  ext g
  rw [galoisOrbitSum, realCharacter,
    finsum_mem_eq_finite_toFinset_sum _ V.finite_realGaloisConjugates, ← himage,
    sum_image fun τ₁ _ τ₂ _ h ↦ hΦ h, Finset.sum_apply]

/-- **Schur index many copies of the real orbit sum are afforded over `ℝ`** (LMFDB
`group.min_faithful_linear`, `group.representation.schur_index`): for a complex representation `V`
with character `χ` and Schur index `m` over `ℝ`, the multiple `m ψ` of the real orbit sum `ψ` of
`χ` (`χ`, or `χ + χ̄` when `χ` is not real valued) is the character of a representation over `ℝ`,
obtained by restricting the scalars of a realization of `V` over a field of degree `m` over
`ℝ(χ)`. -/
lemma exists_character_eq_schurIndex_mul_realCharacter :
    ∃ U : FDRep ℝ G, ∀ g, (U.character g : ℂ) = V.schurIndex ℝ * V.realCharacter g := by
  simpa only [galoisOrbitSum_real, Complex.coe_algebraMap] using
    exists_character_eq_schurIndex_mul_galoisOrbitSum V V.schurIndex_real_pos

/-- **Exactly the multiples of the irreducible rational character by multiples of the Schur index
are afforded over `ℚ`** (Isaacs, Corollary 10.2; LMFDB `group.min_faithful_linear`): for an
irreducible complex representation `V` with character `χ` and Schur index `m` over `ℚ`, `c` times
the sum `ψ` of the Galois conjugates of `χ` is the character of a representation over `ℚ` exactly
when `m` divides `c`. -/
lemma exists_character_eq_mul_rationalCharacter_iff [Simple V] (c : ℕ) :
    (∃ U : FDRep ℚ G, ∀ g, (U.character g : ℂ) = c * V.rationalCharacter g) ↔
      V.schurIndex ℚ ∣ c := by
  simpa only [galoisOrbitSum_rat, eq_ratCast] using
    exists_character_eq_mul_galoisOrbitSum_iff (F := ℚ) V c

/-- **Exactly the multiples of the real orbit sum by multiples of the Schur index are afforded over
`ℝ`** (Isaacs, Corollary 10.2; LMFDB `group.min_faithful_linear`): for an irreducible complex
representation `V` with character `χ` and Schur index `m` over `ℝ`, `c` times the real orbit sum
`ψ` of `χ` is the character of a representation over `ℝ` exactly when `m` divides `c`. -/
lemma exists_character_eq_mul_realCharacter_iff [Simple V] (c : ℕ) :
    (∃ U : FDRep ℝ G, ∀ g, (U.character g : ℂ) = c * V.realCharacter g) ↔ V.schurIndex ℝ ∣ c := by
  simpa only [galoisOrbitSum_real, Complex.coe_algebraMap] using
    exists_character_eq_mul_galoisOrbitSum_iff (F := ℝ) V c

/-- **The characters afforded over `ℚ` are the sums of Schur index multiples of irreducible
rational characters** (Isaacs, Chapter 10; LMFDB `group.min_faithful_linear`): a function
`θ : G → ℂ` is the character of a representation with matrix entries in `ℚ` exactly when it is a
sum of functions `m ψ`, for `ψ` the sum of the Galois conjugates of an irreducible complex character
`χ` and `m` the Schur index of `χ` over `ℚ`. So the characters afforded over `ℚ` are determined by
the character table and the Schur indices over `ℚ`. -/
lemma exists_character_eq_iff_mem_closure_rationalCharacter (θ : G → ℂ) :
    (∃ U : FDRep ℚ G, ∀ g, (U.character g : ℂ) = θ g) ↔ θ ∈ AddSubmonoid.closure
      {ψ | ∃ W : FDRep ℂ G, Simple W ∧ ∀ g, ψ g = W.schurIndex ℚ * W.rationalCharacter g} := by
  simpa only [galoisOrbitSum_rat, eq_ratCast] using exists_character_eq_iff_mem_closure (F := ℚ) θ

/-- **The characters afforded over `ℝ` are the sums of Schur index multiples of real orbit sums**
(Isaacs, Chapter 10; LMFDB `group.min_faithful_linear`): a function `θ : G → ℂ` is the character
of a representation with matrix entries in `ℝ` exactly when it is a sum of functions `m ψ`, for `ψ`
the real orbit sum of an irreducible complex character `χ` and `m` the Schur index of `χ` over `ℝ`.
So the characters afforded over `ℝ` are determined by the character table and the Schur indices
over `ℝ`. -/
lemma exists_character_eq_iff_mem_closure_realCharacter (θ : G → ℂ) :
    (∃ U : FDRep ℝ G, ∀ g, (U.character g : ℂ) = θ g) ↔ θ ∈ AddSubmonoid.closure
      {ψ | ∃ W : FDRep ℂ G, Simple W ∧ ∀ g, ψ g = W.schurIndex ℝ * W.realCharacter g} := by
  simpa only [galoisOrbitSum_real, Complex.coe_algebraMap] using
    exists_character_eq_iff_mem_closure (F := ℝ) θ

/-- **Exactly Schur index many copies of the irreducible rational character are needed over `ℚ`**
(LMFDB `group.min_faithful_linear`): the least positive `c` such that `c` times the sum `ψ` of the
Galois conjugates of an irreducible complex character `χ` is the character of a representation
with matrix entries in `ℚ` is the Schur index of `χ` over `ℚ`. -/
lemma isLeast_schurIndex_rationalCharacter [Simple V] : IsLeast
    {c : ℕ | 0 < c ∧ ∃ U : FDRep ℚ G, ∀ g, (U.character g : ℂ) = c * V.rationalCharacter g}
    (V.schurIndex ℚ) :=
  ⟨⟨V.schurIndex_pos, (exists_character_eq_mul_rationalCharacter_iff V _).mpr dvd_rfl⟩,
    fun _ ⟨hc, h⟩ ↦ Nat.le_of_dvd hc ((exists_character_eq_mul_rationalCharacter_iff V _).mp h)⟩

/-- **Exactly Schur index many copies of the real orbit sum are needed over `ℝ`** (LMFDB
`group.min_faithful_linear`): the least positive `c` such that `c` times the real orbit sum `ψ` of
an irreducible complex character `χ` is the character of a representation with matrix entries in
`ℝ` is the Schur index of `χ` over `ℝ`. -/
lemma isLeast_schurIndex_realCharacter [Simple V] : IsLeast
    {c : ℕ | 0 < c ∧ ∃ U : FDRep ℝ G, ∀ g, (U.character g : ℂ) = c * V.realCharacter g}
    (V.schurIndex ℝ) :=
  ⟨⟨V.schurIndex_real_pos, (exists_character_eq_mul_realCharacter_iff V _).mpr dvd_rfl⟩,
    fun _ ⟨hc, h⟩ ↦ Nat.le_of_dvd hc ((exists_character_eq_mul_realCharacter_iff V _).mp h)⟩

end FDRep
