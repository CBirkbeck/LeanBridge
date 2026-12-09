import LeanBridge.ForMathlib.RepresentationTheory.FaithfulDegreeCombination
import LeanBridge.ForMathlib.RepresentationTheory.SchurIndexMultiplicity

/-!
# The degrees `lin_F(G)` and `irr_F(G)` over a subfield of `ℂ`

Let `G` be a finite group and `F` a field with an embedding into `ℂ`. The linear degree `lin_F(G)`
and the irreducible degree `irr_F(G)` (LMFDB `group.min_faithful_linear`, LeanBridge's
`linearDegree` and `irreducibleDegree`) are the least `n` with a faithful, respectively faithful
irreducible, matrix representation `G ↪ GL_n(F)`, with `irr_F(G) = -1` if there is none. This file
reads them off the character table of `G` and the Schur indices over `F`, as the knowl's last two
paragraphs describe. For an irreducible complex character `χ`, let `F(χ)` be the field generated
over `F` by its values, `m` its Schur index over `F` and `ψ = ∑ σ ∘ χ` the sum of its Galois
conjugates over `F`, over the embeddings `σ : F(χ) → ℂ` over `F` (`FDRep.galoisOrbitSum`). Then:

* `ψ` is a character with values in `F`, faithful exactly when each conjugate `σ ∘ χ` is, that is
  when `χ` is, since each `σ ∘ χ` is the conjugate of `χ` under an automorphism of `ℂ`;
* exactly `m` copies of `ψ` are needed to produce a representation with matrix entries in `F`, `m`
  being positive by Brauer's theorem;
* some irreducible representation over `F` contains `χ`, exactly `m` times, with character `m ψ`;
* the characters afforded over `F` are the `ℕ`-combinations of the `m ψ` over the rows `χ` of the
  character table, so that `lin_F(G)` is the least degree `θ(1)` of a faithful such combination
  `θ`, and `irr_F(G)` is the least `m ψ(1)` over the faithful rows `χ`, or `-1` if no row is
  faithful.

Over `ℚ`, `ψ` is the irreducible rational character `FDRep.rationalCharacter`, and over `ℝ` the
real orbit sum `FDRep.realCharacter`.

## Main results

* `FDRep.exists_character_eq_galoisOrbitSum` (LMFDB `group.min_faithful_linear`): the sum of the
  Galois conjugates over `F` of an irreducible character is a character with values in `F`.
* `FDRep.galoisOrbitSum_faithful_iff_forall`, `FDRep.galoisOrbitSum_faithful_iff` (LMFDB
  `group.min_faithful_linear`): it is faithful exactly when each summand is, that is when `χ` is.
* `FDRep.isLeast_schurIndex_galoisOrbitSum` (LMFDB `group.min_faithful_linear`): exactly Schur
  index many copies of `ψ` are needed over `F`.
* `FDRep.exists_simple_finrank_hom_baseChange_eq_schurIndex`: some irreducible representation over
  `F` contains `χ`, exactly Schur index many times.
* `FDRep.exists_character_eq_iff_mem_closure_range` (LMFDB `group.min_faithful_linear`): the
  characters afforded over `F` are the `ℕ`-combinations of the `m ψ` over the rows of the
  character table.
* `linearDegree_eq`, `irreducibleDegree_eq` (LMFDB `group.min_faithful_linear`): `lin_F(G)` and
  `irr_F(G)` from the character table and the Schur indices over `F`.
* `linearDegree_rat_eq`, `linearDegree_real_eq`, `irreducibleDegree_rat_eq`,
  `irreducibleDegree_real_eq` (LMFDB `group.min_faithful_linear`): the formulas over `ℚ` and `ℝ`,
  the fields other than `ℂ` whose degrees the LMFDB tabulates.

## References

* I. M. Isaacs, *Character Theory of Finite Groups* (1976), Chapter 10.
* J.-P. Serre, *Linear Representations of Finite Groups* (1977), §12.2.
-/

open CategoryTheory Finset IntermediateField Matrix Module TauCeti

variable {F G : Type} [Field F] [Algebra F ℂ] [Group G] [Finite G] (V : FDRep ℂ G)

namespace FDRep

/-- **The Galois conjugates of `χ` over `F` are conjugates under automorphisms of `ℂ`**: for an
embedding `σ` over `F` of `F(χ)` into `ℂ`, some automorphism `τ` of `ℂ` has `τ ∘ χ = σ ∘ χ`, since
the restriction of `σ` to the number field `ℚ(χ) ⊆ F(χ)` extends to `ℂ`. -/
lemma exists_algEquiv_apply_character_eq (σ : V.characterField F →ₐ[F] ℂ) : ∃ τ : ℂ ≃ₐ[ℚ] ℂ,
    ∀ g, τ (V.character g) = σ ⟨V.character g, V.character_mem_characterField F g⟩ := by
  let T : IntermediateField ℚ ℂ := (V.characterField F).toSubfield.toIntermediateField
    fun q ↦ (eq_ratCast (algebraMap ℚ ℂ) q).symm ▸ SubfieldClass.ratCast_mem _ q
  have hle : V.characterField ℚ ≤ T :=
    (V.characterField_le_iff ℚ T).mpr (V.character_mem_characterField F)
  let ι : V.characterField ℚ →+* V.characterField F := Subfield.inclusion fun _ hx ↦ hle hx
  rcases exists_algEquiv_apply_eq_of_countable (σ.toRingHom.comp ι).toRatAlgHom with ⟨τ, hτ⟩
  exact ⟨τ, fun g ↦ hτ ⟨V.character g, V.character_mem_characterField ℚ g⟩⟩

variable (F) in
/-- **The sum of the Galois conjugates over `F` of an irreducible character is a character with
values in `F`** (LMFDB `group.min_faithful_linear`): each conjugate `σ ∘ χ` is the conjugate of `χ`
under an automorphism of `ℂ`, an irreducible character, and its values are traces from `F(χ)`. -/
lemma exists_character_eq_galoisOrbitSum [Simple V] : ∃ Y : FDRep ℂ G,
    Y.character = V.galoisOrbitSum F ∧ ∀ g, ∃ a : F, Y.character g = algebraMap F ℂ a := by
  have hY (σ : V.characterField F →ₐ[F] ℂ) : ∃ Y : FDRep ℂ G,
      Y.character = fun g ↦ σ ⟨V.character g, V.character_mem_characterField F g⟩ := by
    rcases V.exists_algEquiv_apply_character_eq σ with ⟨τ, hτ⟩
    rcases mem_irreducibleCharacters_iff.mp
      (algEquiv_comp_mem_irreducibleCharacters τ V.character_mem_irreducibleCharacters) with
      ⟨n, ρ, -, hρ⟩
    exact ⟨FDRep.of ρ, (character_of ρ).trans (hρ.trans (funext hτ))⟩
  choose Y hY using hY
  rcases exists_character_eq_sum_nsmul univ (fun _ ↦ 1) Y with ⟨Z, hZ⟩
  have hψ : Z.character = V.galoisOrbitSum F := hZ.trans <| funext fun g ↦
    (univ.sum_apply g _).trans <| sum_congr rfl fun σ _ ↦ (one_smul ℕ _).trans (congrFun (hY σ) g)
  exact ⟨Z, hψ, fun g ↦ ⟨_, (congrFun hψ g).trans (V.algebraMap_trace_eq_galoisOrbitSum g).symm⟩⟩

/-- **The sum of the Galois conjugates over `F` of an irreducible character `χ` is faithful exactly
when `χ` is** (LMFDB `group.min_faithful_linear`): the summands `σ ∘ χ` are distinct conjugates of
`χ` under automorphisms of `ℂ`, among them `χ`, and such a sum is faithful exactly when `χ` is. -/
lemma galoisOrbitSum_faithful_iff [Simple V] :
    (∀ g, V.galoisOrbitSum F g = V.galoisOrbitSum F 1 → g = 1) ↔
      ∀ g, V.character g = V.character 1 → g = 1 := by
  let Φ : (V.characterField F →ₐ[F] ℂ) → G → ℂ :=
    fun σ g ↦ σ ⟨V.character g, V.character_mem_characterField F g⟩
  have hΦ : Function.Injective Φ := fun σ₁ σ₂ h ↦ adjoin_algHom_ext F <| by
    rintro _ ⟨g, rfl⟩
    exact congrFun h g
  have hs : Set.range Φ ⊆ V.galoisConjugates := by
    rintro _ ⟨σ, rfl⟩
    rcases V.exists_algEquiv_apply_character_eq σ with ⟨τ, hτ⟩
    exact ⟨τ, funext hτ⟩
  have hsum : ∑ᶠ ψ ∈ Set.range Φ, ψ = V.galoisOrbitSum F := by
    rw [finsum_mem_range hΦ, finsum_eq_sum_of_fintype]
    exact funext fun g ↦ univ.sum_apply g Φ
  exact hsum ▸ V.sum_faithful_iff hs ⟨(V.characterField F).val, rfl⟩

/-- **The sum of the Galois conjugates over `F` of an irreducible character is faithful exactly
when each of the summands is** (LMFDB `group.min_faithful_linear`): each summand `σ ∘ χ` is faithful
exactly when `χ` is, the embedding `σ` being injective. -/
lemma galoisOrbitSum_faithful_iff_forall [Simple V] :
    (∀ g, V.galoisOrbitSum F g = V.galoisOrbitSum F 1 → g = 1) ↔ ∀ σ : V.characterField F →ₐ[F] ℂ,
      ∀ g, σ ⟨V.character g, V.character_mem_characterField F g⟩ =
        σ ⟨V.character 1, V.character_mem_characterField F 1⟩ → g = 1 :=
  V.galoisOrbitSum_faithful_iff.trans ⟨fun h σ g hg ↦
    h g (congrArg Subtype.val (σ.toRingHom.injective hg)), fun h ↦ h (V.characterField F).val⟩

/-- **Exactly Schur index many copies of the sum of the Galois conjugates are needed over `F`**
(LMFDB `group.min_faithful_linear`): for an irreducible complex character `χ` with Schur index `m`
over `F` and the sum `ψ` of its Galois conjugates over `F`, the least positive `c` such that `c ψ`
is the character of a representation with matrix entries in `F` is `m`. -/
lemma isLeast_schurIndex_galoisOrbitSum [Simple V] : IsLeast {c : ℕ | 0 < c ∧ ∃ U : FDRep F G,
    ∀ g, algebraMap F ℂ (U.character g) = c * V.galoisOrbitSum F g} (V.schurIndex F) :=
  ⟨⟨Nat.pos_of_ne_zero V.schurIndex_ne_zero,
    (V.exists_character_eq_mul_galoisOrbitSum_iff _).mpr dvd_rfl⟩, fun _ ⟨hc, h⟩ ↦ Nat.le_of_dvd hc
      ((V.exists_character_eq_mul_galoisOrbitSum_iff _).mp h)⟩

variable (F) in
/-- **Some irreducible representation over `F` contains `χ`, exactly Schur index many times**
(Isaacs, Chapter 10): restricting the scalars of a realization of `V` over a field of degree `m`
over `F(χ)` gives a representation over `F` containing `V`, so that one of its irreducible summands
contains `V`, and then exactly `m` times. -/
lemma exists_simple_finrank_hom_baseChange_eq_schurIndex [Simple V] : ∃ U : FDRep F G, Simple U ∧
    finrank ℂ (V ⟶ FDRep.of (Representation.baseChange ℂ U.ρ)) = V.schurIndex F := by
  have hm : 0 < V.schurIndex F := Nat.pos_of_ne_zero V.schurIndex_ne_zero
  rcases V.exists_finiteDimensional_relfinrank_eq_schurIndex hm with ⟨E, _, hE, -, hV⟩
  rcases V.exists_character_eq_schurIndex_mul_galoisOrbitSum hm with ⟨U, hU⟩
  by_contra! h
  have h0 : 0 ∣ finrank ℂ (V ⟶ FDRep.of (Representation.baseChange ℂ U.ρ)) :=
    V.dvd_finrank_hom_baseChange (fun U₀ hU₀ hpos ↦
      (h U₀ hU₀ (V.finrank_hom_baseChange_eq_schurIndex hpos)).elim) U
  rw [V.finrank_hom_baseChange_eq_of_isRealizedOver hE hV hU, zero_dvd_iff] at h0
  exact hm.ne' h0

/-- **An irreducible representation over `F` containing `χ` is faithful exactly when `χ` is**: its
character is `m ψ`, faithful exactly when `ψ` is. -/
lemma faithful_iff_of_finrank_hom_baseChange_pos [Simple V] {U : FDRep F G} [Simple U]
    (hU : 0 < finrank ℂ (V ⟶ FDRep.of (Representation.baseChange ℂ U.ρ))) :
    (∀ g, U.character g = U.character 1 → g = 1) ↔ ∀ g, V.character g = V.character 1 → g = 1 := by
  have hm : (V.schurIndex F : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr V.schurIndex_ne_zero
  refine (forall_congr' fun g ↦ imp_congr_left ?_).trans (V.galoisOrbitSum_faithful_iff (F := F))
  rw [← (algebraMap F ℂ).injective.eq_iff,
    V.algebraMap_character_eq_schurIndex_mul_galoisOrbitSum hU,
    V.algebraMap_character_eq_schurIndex_mul_galoisOrbitSum hU, mul_right_inj' hm]

instance (i : Fin (Nat.card (ConjClasses G))) : Simple (FDRep.of (irreducibleRepresentation ℂ i)) :=
  (simple_iff_isIrreducible _).mpr (inferInstanceAs (irreducibleRepresentation ℂ i).IsIrreducible)

/-- **An irreducible representation over `F` contains a row of the character table**: its scalar
extension to `ℂ` contains an irreducible complex representation, isomorphic to the representation
of a row of Tau Ceti's character table. -/
lemma exists_finrank_hom_baseChange_pos_irreducibleRepresentation (U : FDRep F G) [Simple U] : ∃ i,
    0 < finrank ℂ (FDRep.of (irreducibleRepresentation ℂ i) ⟶
      FDRep.of (Representation.baseChange ℂ U.ρ)) := by
  rcases exists_simple_finrank_hom_baseChange_pos U with ⟨W, hW, hpos⟩
  rcases exists_irreducibleCharacter_eq ℂ W.character_mem_irreducibleCharacters with ⟨i, hi⟩
  rcases nonempty_iso_of_character_eq (FDRep.of (irreducibleRepresentation ℂ i)) W
    (by rw [character_of, character_irreducibleRepresentation, hi]) with ⟨e⟩
  exact ⟨i, hpos.trans_eq (Linear.homCongr ℂ e.symm (Iso.refl _)).finrank_eq⟩

/-- **The characters afforded over `F` are the `ℕ`-combinations of the `m ψ` over the rows of the
character table** (Isaacs, Chapter 10; LMFDB `group.min_faithful_linear`): a function `θ : G → ℂ`
is the character of a representation over `F` exactly when it is a sum of functions `m ψ`, for `χ`
a row of the character table, `m` its Schur index over `F` and `ψ` the sum of its Galois conjugates
over `F`. An irreducible representation over `F` has character `m ψ` for a row `χ` it contains, and
each `m ψ` is afforded over `F`. -/
lemma exists_character_eq_iff_mem_closure_range (θ : G → ℂ) :
    (∃ U : FDRep F G, ∀ g, algebraMap F ℂ (U.character g) = θ g) ↔ θ ∈ AddSubmonoid.closure
      (Set.range fun i ↦ (FDRep.of (irreducibleRepresentation ℂ i)).schurIndex F •
        (FDRep.of (irreducibleRepresentation ℂ i)).galoisOrbitSum F) := by
  refine ⟨fun ⟨U, hU⟩ ↦ ?_, fun h ↦ (exists_character_eq_iff_mem_closure θ).mpr <|
    AddSubmonoid.closure_mono (Set.range_subset_iff.mpr fun i ↦ ?_) h⟩
  · have hθ : (algebraMap F ℂ).compLeft G U.character = θ := funext hU
    rw [← hθ]
    refine AddSubmonoid.closure_induction ?_ ?_ ?_ (character_mem_closure_simple U)
    · rintro _ ⟨U₀, hU₀, rfl⟩
      rcases exists_finrank_hom_baseChange_pos_irreducibleRepresentation U₀ with ⟨i, hpos⟩
      exact AddSubmonoid.subset_closure ⟨i, funext fun g ↦ (nsmul_eq_mul _ _).trans
        (algebraMap_character_eq_schurIndex_mul_galoisOrbitSum _ hpos g).symm⟩
    · rw [map_zero]
      exact zero_mem _
    · rintro χ₁ χ₂ - - h₁ h₂
      rw [map_add]
      exact add_mem h₁ h₂
  exact ⟨FDRep.of (irreducibleRepresentation ℂ i), inferInstance, fun g ↦ nsmul_eq_mul _ _⟩

end FDRep

/-- **The linear degree `lin_F(G)` is the least degree `θ(1)` of a faithful `ℕ`-combination `θ` of
the `m ψ` over the rows of the character table** (LMFDB `group.min_faithful_linear`): for a field
`F` with an embedding into `ℂ`, `m` the Schur index over `F` of a row `χ` and `ψ` the sum of its
Galois conjugates over `F`. These combinations are the characters afforded over `F`, and a
representation in characteristic `0` is faithful exactly when its character `θ` has `θ(g) = θ(1)`
only for `g = 1`. -/
lemma linearDegree_eq : linearDegree F G = sInf {n : ℕ | ∃ θ ∈ AddSubmonoid.closure
    (Set.range fun i ↦ (FDRep.of (irreducibleRepresentation ℂ i)).schurIndex F •
      (FDRep.of (irreducibleRepresentation ℂ i)).galoisOrbitSum F), θ 1 = n ∧
        ∀ g : G, θ g = n → g = 1} := by
  have : CharZero F := (algebraMap F ℂ).charZero
  refine congrArg sInf <| Set.ext fun n ↦ ⟨fun ⟨ρ, hρ⟩ ↦ ?_, fun ⟨θ, hθ, h1, hθ'⟩ ↦ ?_⟩
  · have hχ : ∀ g, (GeneralLinearGroup.representation ρ).character g =
        (GeneralLinearGroup.representation ρ).character 1 → g = 1 :=
      (GeneralLinearGroup.representation ρ).injective_iff_character_eq_character_one.mp
        ((GeneralLinearGroup.injective_representation_iff ρ).mpr hρ)
    have h1 : algebraMap F ℂ ((GeneralLinearGroup.representation ρ).character 1) = n := by
      rw [Representation.char_one, finrank_fin_fun, map_natCast]
    exact ⟨_, (FDRep.exists_character_eq_iff_mem_closure_range _).mp
      ⟨FDRep.of (GeneralLinearGroup.representation ρ), fun g ↦ rfl⟩, h1,
        fun g hg ↦ hχ g ((algebraMap F ℂ).injective (hg.trans h1.symm))⟩
  rcases (FDRep.exists_character_eq_iff_mem_closure_range θ).mpr hθ with ⟨U, hU⟩
  have hn : finrank F U = n := Nat.cast_injective <| by
    rw [← map_natCast (algebraMap F ℂ), ← FDRep.char_one, hU, h1]
  subst hn
  let e : U ≃ₗ[F] (Fin (finrank F U) → F) := (finBasis F U).equivFun
  let τ : Representation F G (Fin (finrank F U) → F) := (e.conjAlgEquiv F).toMonoidHom.comp U.ρ
  refine ⟨GeneralLinearGroup.toLin.symm.toMonoidHom.comp τ.asGroupHom,
    (GeneralLinearGroup.injective_representation_iff _).mp ?_⟩
  rw [GeneralLinearGroup.representation_toLin_symm_comp_asGroupHom]
  exact (e.conjAlgEquiv F).injective.comp <|
    (Representation.injective_iff_character_eq_character_one U.ρ).mpr fun g hg ↦
      hθ' g ((hU g).symm.trans ((congrArg (algebraMap F ℂ) hg).trans ((hU 1).trans h1)))

open scoped Classical in
/-- **The irreducible degree `irr_F(G)` is the least `m ψ(1)` over the faithful rows `χ` of the
character table**, and `-1` if no row is faithful (LMFDB `group.min_faithful_linear`): for a field
`F` with an embedding into `ℂ`, `m` the Schur index of `χ` over `F` and `ψ` the sum of its Galois
conjugates over `F`. An irreducible representation over `F` has character `m ψ` for a row `χ` it
contains, and is faithful exactly when `χ` is, and every row is contained in one. -/
lemma irreducibleDegree_eq : irreducibleDegree F G = if h : ∃ n : ℕ, ∃ i,
    (FDRep.of (irreducibleRepresentation ℂ i)).schurIndex F *
      (FDRep.of (irreducibleRepresentation ℂ i)).galoisOrbitSum F 1 = n ∧
        ∀ g : G, irreducibleCharacter ℂ i g = characterDegree ℂ i → g = 1 then
    (Nat.find h : ℤ) else -1 := by
  have : CharZero F := (algebraMap F ℂ).charZero
  have key (n : ℕ) : (∃ ρ : G →* GL (Fin n) F, Function.Injective ρ ∧
      (GeneralLinearGroup.representation ρ).IsIrreducible) ↔ ∃ i,
        (FDRep.of (irreducibleRepresentation ℂ i)).schurIndex F *
          (FDRep.of (irreducibleRepresentation ℂ i)).galoisOrbitSum F 1 = n ∧
            ∀ g : G, irreducibleCharacter ℂ i g = characterDegree ℂ i → g = 1 := by
    refine ⟨fun ⟨ρ, hρ, hirr⟩ ↦ ?_, fun ⟨i, hn, hi⟩ ↦ ?_⟩
    · have : Simple (FDRep.of (GeneralLinearGroup.representation ρ)) :=
        (FDRep.simple_iff_isIrreducible _).mpr hirr
      rcases FDRep.exists_finrank_hom_baseChange_pos_irreducibleRepresentation
        (FDRep.of (GeneralLinearGroup.representation ρ)) with ⟨i, hpos⟩
      refine ⟨i,
        (FDRep.algebraMap_character_eq_schurIndex_mul_galoisOrbitSum _ hpos 1).symm.trans ?_,
        fun g hg ↦ (FDRep.faithful_iff_of_finrank_hom_baseChange_pos _ hpos).mp ?_ g ?_⟩
      · rw [FDRep.character_of, Representation.char_one, finrank_fin_fun, map_natCast]
      · exact (GeneralLinearGroup.representation ρ).injective_iff_character_eq_character_one.mp
          ((GeneralLinearGroup.injective_representation_iff ρ).mpr hρ)
      · rw [FDRep.character_of, character_irreducibleRepresentation, hg, irreducibleCharacter_one]
    rcases FDRep.exists_simple_finrank_hom_baseChange_eq_schurIndex F
      (FDRep.of (irreducibleRepresentation ℂ i)) with ⟨U, hU, hmult⟩
    have hpos : 0 < finrank ℂ (FDRep.of (irreducibleRepresentation ℂ i) ⟶
        FDRep.of (Representation.baseChange ℂ U.ρ)) :=
      (Nat.pos_of_ne_zero (FDRep.schurIndex_ne_zero _)).trans_eq hmult.symm
    have hdim : finrank F U = n := Nat.cast_injective <| by
      rw [← map_natCast (algebraMap F ℂ), ← FDRep.char_one,
        FDRep.algebraMap_character_eq_schurIndex_mul_galoisOrbitSum _ hpos]
      exact hn
    have hinj : Function.Injective U.ρ :=
      (Representation.injective_iff_character_eq_character_one U.ρ).mpr <|
        (FDRep.faithful_iff_of_finrank_hom_baseChange_pos _ hpos).mpr fun g hg ↦ hi g <| by
          rwa [FDRep.character_of, character_irreducibleRepresentation, irreducibleCharacter_one]
            at hg
    subst hdim
    let e : U ≃ₗ[F] (Fin (finrank F U) → F) := (finBasis F U).equivFun
    let τ : Representation F G (Fin (finrank F U) → F) := (e.conjAlgEquiv F).toMonoidHom.comp U.ρ
    refine ⟨GeneralLinearGroup.toLin.symm.toMonoidHom.comp τ.asGroupHom,
      (GeneralLinearGroup.injective_representation_iff _).mp ?_, ?_⟩ <;>
      rw [GeneralLinearGroup.representation_toLin_symm_comp_asGroupHom]
    · exact (e.conjAlgEquiv F).injective.comp hinj
    · exact Representation.isIrreducible_of_linearEquiv e
        (fun g v ↦ congrArg (fun w ↦ e (U.ρ g w)) (e.symm_apply_apply v).symm)
        U.isIrreducible_of_simple
  rw [irreducibleDegree]
  split_ifs with h h' h'
  · exact Nat.cast_inj.mpr (le_antisymm (Nat.find_mono fun n ↦ (key n).mpr)
      (Nat.find_mono fun n ↦ (key n).mp))
  · exact (h' (h.imp fun n ↦ (key n).mp)).elim
  · exact (h (h'.imp fun n ↦ (key n).mpr)).elim
  · rfl

/-- **The linear degree `lin_ℚ(G)` is the least degree `θ(1)` of a faithful `ℕ`-combination `θ` of
the `m ψ` over the rows of the character table** (LMFDB `group.min_faithful_linear`): for `m` the
Schur index over `ℚ` of a row `χ` and `ψ` its irreducible rational character. -/
lemma linearDegree_rat_eq : linearDegree ℚ G = sInf {n : ℕ | ∃ θ ∈ AddSubmonoid.closure
    (Set.range fun i ↦ (FDRep.of (irreducibleRepresentation ℂ i)).schurIndex ℚ •
      (FDRep.of (irreducibleRepresentation ℂ i)).rationalCharacter), θ 1 = n ∧
        ∀ g : G, θ g = n → g = 1} := by
  simpa only [FDRep.galoisOrbitSum_rat] using linearDegree_eq (F := ℚ) (G := G)

/-- **The linear degree `lin_ℝ(G)` is the least degree `θ(1)` of a faithful `ℕ`-combination `θ` of
the `m ψ` over the rows of the character table** (LMFDB `group.min_faithful_linear`): for `m` the
Schur index over `ℝ` of a row `χ` and `ψ` its real orbit sum, `χ` or `χ + χ̄`. -/
lemma linearDegree_real_eq : linearDegree ℝ G = sInf {n : ℕ | ∃ θ ∈ AddSubmonoid.closure
    (Set.range fun i ↦ (FDRep.of (irreducibleRepresentation ℂ i)).schurIndex ℝ •
      (FDRep.of (irreducibleRepresentation ℂ i)).realCharacter), θ 1 = n ∧
        ∀ g : G, θ g = n → g = 1} := by
  simpa only [FDRep.galoisOrbitSum_real] using linearDegree_eq (F := ℝ) (G := G)

open scoped Classical in
/-- **The irreducible degree `irr_ℚ(G)` is the least `m ψ(1)` over the faithful rows `χ` of the
character table**, and `-1` if no row is faithful (LMFDB `group.min_faithful_linear`): for `m` the
Schur index of `χ` over `ℚ` and `ψ` its irreducible rational character. -/
lemma irreducibleDegree_rat_eq : irreducibleDegree ℚ G = if h : ∃ n : ℕ, ∃ i,
    (FDRep.of (irreducibleRepresentation ℂ i)).schurIndex ℚ *
      (FDRep.of (irreducibleRepresentation ℂ i)).rationalCharacter 1 = n ∧
        ∀ g : G, irreducibleCharacter ℂ i g = characterDegree ℂ i → g = 1 then
    (Nat.find h : ℤ) else -1 := by
  simpa only [FDRep.galoisOrbitSum_rat] using irreducibleDegree_eq (F := ℚ) (G := G)

open scoped Classical in
/-- **The irreducible degree `irr_ℝ(G)` is the least `m ψ(1)` over the faithful rows `χ` of the
character table**, and `-1` if no row is faithful (LMFDB `group.min_faithful_linear`): for `m` the
Schur index of `χ` over `ℝ` and `ψ` its real orbit sum, `χ` or `χ + χ̄`. -/
lemma irreducibleDegree_real_eq : irreducibleDegree ℝ G = if h : ∃ n : ℕ, ∃ i,
    (FDRep.of (irreducibleRepresentation ℂ i)).schurIndex ℝ *
      (FDRep.of (irreducibleRepresentation ℂ i)).realCharacter 1 = n ∧
        ∀ g : G, irreducibleCharacter ℂ i g = characterDegree ℂ i → g = 1 then
    (Nat.find h : ℤ) else -1 := by
  simpa only [FDRep.galoisOrbitSum_real] using irreducibleDegree_eq (F := ℝ) (G := G)
