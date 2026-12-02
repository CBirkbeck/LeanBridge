import LeanBridge.ForMathlib.NumberTheory.DirichletCharacter.GaloisOrbitIndexSucc
import LeanBridge.ForMathlib.NumberTheory.DirichletCharacter.LmfdbConreyIndex
import LeanBridge.ForMathlib.NumberTheory.ModularForms.Newform.Dimension
import LeanBridge.ForMathlib.NumberTheory.ModularForms.Newform.GaloisActionOnNewforms
import LeanBridge.ForMathlib.NumberTheory.ModularForms.Newform.SortOrder
import TauCeti.NumberTheory.ModularForms.Newforms.Label

/-!
# The labels of newform orbits and of complex newforms

The LMFDB labels a newform orbit `[f]` (LMFDB `cmf.galois_orbit`, LeanBridge's
`HeckeRing.GL2.NewformOrbit`) of level `N`, weight `k` and nebentypus `χ` by `N.k.a.x` (LMFDB
`cmf.label`): `N.a` is the label of the Galois orbit of `χ` (LMFDB
`character.dirichlet.galois_orbit_label`) and `x` is the letter label of `[f]` in its space of
newforms `S_k^new(N, [χ])` (LMFDB `cmf.hecke_galois_orbit`,
`HeckeRing.GL2.NewformOrbit.letterLabel`). The prefix `N.k.a` is Tau Ceti's
`HeckeRing.GL2.Newform.labelPrefix`. Its character index, counted from `0`, is the orbit index of
`χ` minus one (`DirichletCharacter.orbitIndex_eq_galoisOrbitIndex_add_one`), so it is written with
the letter of the LMFDB label `N.a` of the Galois orbit of `χ`.

Each embedding `ι` of the coefficient field of `f` into `ℂ` gives a complex newform `ι(f)` in the
orbit (LMFDB `cmf.embedding`, `HeckeRing.GL2.Newform.IsEmbedding`), and every newform of the orbit
is one of them, as Galois conjugates of newforms are newforms (LeanBridge issue #38). The LMFDB
labels `ι(f)` by `N.k.a.x.n.i`: `N.n` is the Conrey label of its nebentypus `ι ∘ χ`
(`DirichletCharacter.lmfdbConreyIndex`), and `i` numbers the newforms of the orbit with that
nebentypus from `1` to the relative dimension of `f` (LMFDB `cmf.relative_dimension`). The knowl
leaves the numbering open. The LMFDB numbers them in the order of LMFDB `cmf.embedding_label`: by
the sequences `(ι(a₁), ι(a₂), …)`, compared lexicographically, complex numbers being compared by
their real parts and then by their imaginary parts. So do we, through
`HeckeRing.GL2.Newform.lmfdbEmbeddingKey`.

The labels determine what they label: `N.k.a.x` determines the newform orbit among the newform
orbits of all levels and weights, and `N.k.a.x.n.i` determines the complex newform. The letters `a`
and `x` are the letter codes of the indices recorded here, and the letter code is injective
(`DirichletCharacter.letterCode_injective`).

## Main definitions

* `HeckeRing.GL2.NewformOrbit.Label`, `HeckeRing.GL2.NewformOrbit.lmfdbLabel` (LMFDB `cmf.label`):
  the label `N.k.a.x` of a newform orbit, and `HeckeRing.GL2.NewformOrbit.Label.toLmfdbString`, the
  label written with letters and dots.
* `HeckeRing.GL2.Newform.lmfdbEmbeddingKey`: the sequence `(ι(a₁), ι(a₂), …)` of a newform
  `ι(f)`, by real and imaginary parts, in the lexicographic order.
* `HeckeRing.GL2.Newform.lmfdbEmbeddingIndex` (LMFDB `cmf.label`, `cmf.embedding_label`): the
  index `i` of a newform among the newforms of its orbit with its nebentypus.
* `HeckeRing.GL2.NewformOrbit.EmbeddedLabel`, `HeckeRing.GL2.Newform.lmfdbLabel` (LMFDB
  `cmf.label`): the label `N.k.a.x.n.i` of a complex newform, and
  `HeckeRing.GL2.NewformOrbit.EmbeddedLabel.toLmfdbString`, the label written with dots.

## Main results

* `HeckeRing.GL2.Newform.galoisOrbitLabel_dirichletLift`: the letter `a` of the label is that of
  the label of the Galois orbit of the nebentypus.
* `HeckeRing.GL2.NewformOrbit.characterOrbitIndex_eq_charOrbit_lmfdbLabel_add_one`: the character
  key of the LMFDB's sort order is one more than the index `a` of the label.
* `HeckeRing.GL2.NewformOrbit.lmfdbLabel_injective`,
  `HeckeRing.GL2.AllNewformOrbits.injective_lmfdbLabel`: the label `N.k.a.x` determines the
  newform orbit, in a given level and weight and among all of them.
* `HeckeRing.GL2.Newform.IsGaloisConjugate.relativeDimension_eq`: Galois conjugate newforms have
  the same relative dimension.
* `HeckeRing.GL2.Newform.image_lmfdbEmbeddingIndex`: the indices `i` of the newforms of an orbit
  with a given nebentypus are `1, …, d`, where `d` is the relative dimension.
* `HeckeRing.GL2.Newform.lmfdbEmbeddingIndex_eq_iff`: the index `i` distinguishes the newforms of an
  orbit with the same nebentypus.
* `HeckeRing.GL2.Newform.lmfdbLabel_injective`, `HeckeRing.GL2.Newform.injective_lmfdbLabel_sigma`:
  the label `N.k.a.x.n.i` determines the complex newform, in a given level and weight and among all
  of them.

## References

* A. J. Best, J. Bober, A. R. Booker, E. Costa, J. E. Cremona, M. Derickx, M. Lee, D. Lowry-Duda,
  D. Roe, A. V. Sutherland, J. Voight, *Computing classical modular forms*, §9.
-/

open UpperHalfPlane TauCeti DirichletCharacter

namespace HeckeRing.GL2

variable {N : ℕ} [NeZero N] {k : ℤ}

namespace NewformOrbit

/-- The **label** `N.k.a.x` of a newform orbit (LMFDB `cmf.label`): the prefix `N.k.a` of Tau Ceti's
`TauCeti.NewformLabelPrefix` (level, weight and index of the Galois orbit of the nebentypus,
counted from `0`), followed by the position of the orbit in its space of newforms, counted from
`0`. The LMFDB writes the two positions with their letter codes `a` and `x`. -/
@[ext]
structure Label extends NewformLabelPrefix where
  /-- The position of the newform orbit in its space of newforms, written `x` by the LMFDB. -/
  orbitPosition : ℕ

/-- The **label** `N.k.a.x.n.i` of a complex newform (LMFDB `cmf.label`, `cmf.embedding_label`):
the label `N.k.a.x` of its orbit, followed by the Conrey index `n` of its nebentypus and its index
`i` among the newforms of its orbit with its nebentypus. -/
@[ext]
structure EmbeddedLabel extends Label where
  /-- The Conrey index `n` of the nebentypus, with Conrey label `N.n`. -/
  conreyIndex : ℕ
  /-- The index `i` among the newforms of the orbit with the same nebentypus. -/
  embeddingIndex : ℕ

/-- The label `N.k.a.x` written as the LMFDB writes it (LMFDB `cmf.label`): the level, the weight,
and the letter codes of the two positions, separated by dots. -/
def Label.toLmfdbString (L : Label) : String :=
  toString L.level ++ "." ++ toString L.weight ++ "." ++ letterCode L.charOrbit ++ "." ++
    letterCode L.orbitPosition

/-- The label `N.k.a.x.n.i` written as the LMFDB writes it (LMFDB `cmf.label`,
`cmf.embedding_label`): the label `N.k.a.x`, the Conrey index `n` and the index `i`, separated by
dots. -/
def EmbeddedLabel.toLmfdbString (L : EmbeddedLabel) : String :=
  L.toLabel.toLmfdbString ++ "." ++ toString L.conreyIndex ++ "." ++ toString L.embeddingIndex

example : Label.toLmfdbString ⟨⟨11, 2, 0⟩, 0⟩ = "11.2.a.a" := by
  decide

example : EmbeddedLabel.toLmfdbString ⟨⟨⟨11, 2, 0⟩, 0⟩, 1, 1⟩ = "11.2.a.a.1.1" := by
  decide

variable (O : NewformOrbit N k)

/-- The **label** `N.k.a.x` of a newform orbit `O` (LMFDB `cmf.label`): Tau Ceti's label prefix
`N.k.a` of any newform of `O`, which does not depend on the newform, and the position of `O` in its
space of newforms, whose letter code `x` is `O.letterLabel`. -/
noncomputable def lmfdbLabel : Label where
  toNewformLabelPrefix := Quotient.lift Newform.labelPrefix
    (fun (f g : Newform N k) (h : f.IsGaloisConjugate g) ↦
      (Newform.labelPrefix_eq_labelPrefix_iff.mpr
        ⟨rfl, h.elim fun _ hσ ↦ hσ.dirichletLift_mem_galoisOrbit⟩).symm) O
  orbitPosition := O.labelIndex

lemma level_lmfdbLabel : O.lmfdbLabel.level = N :=
  Quotient.inductionOn O fun _ ↦ rfl

lemma weight_lmfdbLabel : O.lmfdbLabel.weight = k :=
  Quotient.inductionOn O fun _ ↦ rfl

/-- **The character key of the sort order is one more than the character index of the label** (LMFDB
`cmf.sort_order`, `cmf.label`): `O.characterOrbitIndex`, the index of the Galois orbit of the
nebentypus of `O` counted from `1` (LeanBridge's `DirichletCharacter.orbitIndex`), is one more than
the index `a` of the label `N.k.a.x`, the field `charOrbit` of Tau Ceti's label prefix, counted from
`0` (Tau Ceti's `DirichletCharacter.galoisOrbitIndex`). -/
lemma characterOrbitIndex_eq_charOrbit_lmfdbLabel_add_one :
    O.characterOrbitIndex = O.lmfdbLabel.charOrbit + 1 :=
  Quotient.inductionOn O fun _ ↦ orbitIndex_eq_galoisOrbitIndex_add_one

lemma letterCode_orbitPosition : letterCode O.lmfdbLabel.orbitPosition = O.letterLabel :=
  rfl

/-- **The label `N.k.a.x` determines the newform orbit** of a given level and weight (LMFDB
`cmf.label`). -/
lemma lmfdbLabel_injective : Function.Injective (lmfdbLabel : NewformOrbit N k → Label) := by
  intro O O' h
  induction O using Quotient.inductionOn with | h f =>
  induction O' using Quotient.inductionOn with | h g =>
  have hχ : g.newformOrbit.characterOrbit = f.newformOrbit.characterOrbit :=
    MulChar.galoisOrbit_eq_galoisOrbit_iff.mpr
      (Newform.labelPrefix_eq_labelPrefix_iff.mp (congrArg Label.toNewformLabelPrefix h).symm).2
  exact ((labelIndex_eq_iff _ hχ).mp (congrArg Label.orbitPosition h).symm).symm

end NewformOrbit

/-- **The label `N.k.a.x` determines the newform orbit** among the newform orbits of all levels and
weights (LMFDB `cmf.label`). -/
lemma AllNewformOrbits.injective_lmfdbLabel :
    Function.Injective fun O : AllNewformOrbits ↦ O.2.2.lmfdbLabel := by
  rintro ⟨M, l, O⟩ ⟨M', l', O'⟩ h
  have h' : O.lmfdbLabel = O'.lmfdbLabel := h
  have hM : (M : ℕ) = M' := by
    rw [← O.level_lmfdbLabel, h', O'.level_lmfdbLabel]
  have hl : l = l' := by
    rw [← O.weight_lmfdbLabel, h', O'.weight_lmfdbLabel]
  rcases PNat.coe_injective hM with rfl
  subst hl
  rw [NewformOrbit.lmfdbLabel_injective h']

namespace Newform

variable {f g g' : Newform N k}

variable (g) in
/-- **The letter `a` of the label is that of the Galois orbit of the nebentypus** (LMFDB
`cmf.label`, `character.dirichlet.galois_orbit_label`): the label `N.a` of the Galois orbit of the
nebentypus of `g` is written with the letter code of the character index of the label of the orbit
of `g`. -/
lemma galoisOrbitLabel_dirichletLift : g.dirichletLift.galoisOrbitLabel = toString N ++ "." ++
    letterCode g.newformOrbit.lmfdbLabel.charOrbit :=
  galoisOrbitLabel_eq_letterCode_galoisOrbitIndex g.dirichletLift

/-- **Galois conjugate newforms have the same relative dimension** (LMFDB
`cmf.relative_dimension`): an automorphism `σ` of `ℂ` with `g = σ(f)` maps the Galois conjugates of
`f` with the nebentypus of `f` onto those of `g` with the nebentypus of `g`. -/
lemma IsGaloisConjugate.relativeDimension_eq (hfg : f.IsGaloisConjugate g) :
    f.relativeDimension = g.relativeDimension := by
  rcases hfg with ⟨σ, hσ⟩
  have himage : (σ • ·) '' {e ∈ f.galoisOrbit | e.χ = f.χ} = {e ∈ g.galoisOrbit | e.χ = g.χ} := by
    ext e'
    constructor
    · rintro ⟨e, ⟨hfe, he⟩, rfl⟩
      refine ⟨hσ.isGaloisConjugate.symm.trans
        (hfe.trans (e.isGaloisConjugateBy_smul σ).isGaloisConjugate), ?_⟩
      rw [(e.isGaloisConjugateBy_smul σ).χ_eq, he, ← hσ.χ_eq]
    · rintro ⟨hge, he⟩
      refine ⟨σ⁻¹ • e', ⟨(hσ.isGaloisConjugate.trans hge).trans
        (e'.isGaloisConjugateBy_smul σ⁻¹).isGaloisConjugate, ?_⟩, smul_inv_smul σ e'⟩
      rw [(e'.isGaloisConjugateBy_smul σ⁻¹).χ_eq, he, hσ.χ_eq]
      ext u
      simp
  rw [relativeDimension_eq_ncard, relativeDimension_eq_ncard, ← himage,
    Set.ncard_image_of_injective _ (MulAction.injective σ)]

variable (g) in
/-- The **sequence `(ι(a₁), ι(a₂), …)`** of the coefficients of a complex newform `g = ι(f)`, each
recorded by its real and imaginary parts (LMFDB `cmf.embedding_label`): the term of index `n` is
`(Re aₙ₊₁(g), Im aₙ₊₁(g))`. In the lexicographic order of sequences, with the pairs compared
lexicographically, it orders the newforms of an orbit with a given nebentypus. -/
noncomputable def lmfdbEmbeddingKey : Lex (ℕ → ℝ ×ₗ ℝ) :=
  toLex fun n ↦ toLex (((qExpansion 1 g.toCuspForm).coeff (n + 1)).re,
    ((qExpansion 1 g.toCuspForm).coeff (n + 1)).im)

lemma lmfdbEmbeddingKey_injective : Function.Injective (lmfdbEmbeddingKey : Newform N k → _) := by
  intro g g' h
  refine Newform.ext <| CuspForm.qExpansion_injective one_pos
    (one_mem_strictPeriods_Gamma1_map N) <| PowerSeries.ext fun n ↦ ?_
  rcases n with _ | n
  · rw [CuspFormClass.qExpansion_coeff_zero _ one_pos (one_mem_strictPeriods_Gamma1_map N),
      CuspFormClass.qExpansion_coeff_zero _ one_pos (one_mem_strictPeriods_Gamma1_map N)]
  · exact (Prod.ext_iff.mp (toLex.injective (congrFun (toLex.injective h) n))).elim Complex.ext

variable (g) in
/-- The **index `i`** of a complex newform `g` among the newforms of its orbit with its nebentypus
(LMFDB `cmf.label`, `cmf.embedding_label`): one more than the number of those whose sequence
`(ι(a₁), ι(a₂), …)` (`lmfdbEmbeddingKey`) is lexicographically smaller, complex numbers being
compared by their real parts and then by their imaginary parts. -/
noncomputable def lmfdbEmbeddingIndex : ℕ :=
  {e ∈ g.galoisOrbit | e.χ = g.χ ∧ e.lmfdbEmbeddingKey < g.lmfdbEmbeddingKey}.ncard + 1

lemma lmfdbEmbeddingIndex_lt_lmfdbEmbeddingIndex (hg' : g' ∈ g.galoisOrbit) (hχ : g'.χ = g.χ)
    (hlt : g'.lmfdbEmbeddingKey < g.lmfdbEmbeddingKey) :
    g'.lmfdbEmbeddingIndex < g.lmfdbEmbeddingIndex := by
  rw [lmfdbEmbeddingIndex, lmfdbEmbeddingIndex, add_lt_add_iff_right,
    galoisOrbit_eq_iff.mpr hg'.symm]
  exact Set.ncard_lt_ncard ⟨fun e he ↦ ⟨he.1, he.2.1.trans hχ, he.2.2.trans hlt⟩,
    fun hsub ↦ (hsub ⟨hg', hχ, hlt⟩).2.2.false⟩ (Set.toFinite _)

/-- **The index `i` distinguishes the newforms of an orbit with the same nebentypus** (LMFDB
`cmf.label`), the sequences `(ι(a₁), ι(a₂), …)` of distinct newforms being distinct. -/
lemma lmfdbEmbeddingIndex_eq_iff (hg' : g' ∈ g.galoisOrbit) (hχ : g'.χ = g.χ) :
    g'.lmfdbEmbeddingIndex = g.lmfdbEmbeddingIndex ↔ g' = g := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  rcases lt_trichotomy g'.lmfdbEmbeddingKey g.lmfdbEmbeddingKey with hlt | heq | hgt
  · exact absurd h (lmfdbEmbeddingIndex_lt_lmfdbEmbeddingIndex hg' hχ hlt).ne
  · exact lmfdbEmbeddingKey_injective heq
  · exact absurd h (lmfdbEmbeddingIndex_lt_lmfdbEmbeddingIndex hg'.symm hχ.symm hgt).ne'

variable (g) in
lemma lmfdbEmbeddingIndex_le_relativeDimension : g.lmfdbEmbeddingIndex ≤ g.relativeDimension := by
  rw [relativeDimension_eq_ncard, lmfdbEmbeddingIndex, Nat.add_one_le_iff]
  exact Set.ncard_lt_ncard ⟨fun _ he ↦ ⟨he.1, he.2.1⟩,
    fun hsub ↦ (hsub ⟨g.self_mem_galoisOrbit, rfl⟩).2.2.false⟩ (Set.toFinite _)

variable (g) in
/-- **The indices `i` of the newforms of an orbit with a given nebentypus are `1, …, d`**, where `d`
is the relative dimension (LMFDB `cmf.label`, `cmf.relative_dimension`): the index of a newform
ranges from `1` to the relative dimension, every value being taken once. -/
lemma image_lmfdbEmbeddingIndex :
    lmfdbEmbeddingIndex '' {e ∈ g.galoisOrbit | e.χ = g.χ} = Set.Icc 1 g.relativeDimension := by
  have hmaps : Set.MapsTo lmfdbEmbeddingIndex {e ∈ g.galoisOrbit | e.χ = g.χ}
      (Set.Icc 1 g.relativeDimension) := fun e he ↦
    ⟨Nat.le_add_left 1 _, e.lmfdbEmbeddingIndex_le_relativeDimension.trans_eq
      (IsGaloisConjugate.relativeDimension_eq he.1).symm⟩
  have hinj : Set.InjOn lmfdbEmbeddingIndex {e ∈ g.galoisOrbit | e.χ = g.χ} :=
    fun _ h₁ _ h₂ h ↦
      (lmfdbEmbeddingIndex_eq_iff (h₂.1.symm.trans h₁.1) (h₁.2.trans h₂.2.symm)).mp h
  refine Set.eq_of_subset_of_ncard_le (Set.image_subset_iff.mpr hmaps) ?_ (Set.toFinite _)
  rw [hinj.ncard_image, ← relativeDimension_eq_ncard, Set.ncard_Icc_nat]
  simp

variable (g) in
/-- The **label** `N.k.a.x.n.i` of a complex newform `g` (LMFDB `cmf.label`): the label `N.k.a.x` of
its newform orbit, the Conrey index `n` of its nebentypus, and its index `i` among the newforms of
its orbit with its nebentypus. For an embedding `ι` of the coefficient field of a newform `f` into
`ℂ`, the newform `ι(f)` has the nebentypus `ι ∘ χ` (`HeckeRing.GL2.Newform.IsEmbedding.χ_apply`). -/
noncomputable def lmfdbLabel : NewformOrbit.EmbeddedLabel where
  toLabel := g.newformOrbit.lmfdbLabel
  conreyIndex := g.dirichletLift.lmfdbConreyIndex
  embeddingIndex := g.lmfdbEmbeddingIndex

lemma χ_eq_of_lmfdbConreyIndex_eq
    (h : g.dirichletLift.lmfdbConreyIndex = g'.dirichletLift.lmfdbConreyIndex) : g.χ = g'.χ := by
  rw [← dirichletLift_equivToUnitHom g, ← dirichletLift_equivToUnitHom g',
    lmfdbConreyIndex_injective h]

/-- **The label `N.k.a.x.n.i` determines the complex newform** of a given level and weight (LMFDB
`cmf.label`). -/
lemma lmfdbLabel_injective : Function.Injective (lmfdbLabel : Newform N k → _) :=
  fun _ _ h ↦ ((lmfdbEmbeddingIndex_eq_iff (newformOrbit_eq_iff.mp
    (NewformOrbit.lmfdbLabel_injective (congrArg (·.toLabel) h)))
    (χ_eq_of_lmfdbConreyIndex_eq (congrArg (·.conreyIndex) h)).symm).mp
    (congrArg (·.embeddingIndex) h).symm).symm

/-- **The label `N.k.a.x.n.i` determines the complex newform** among the newforms of all levels and
weights (LMFDB `cmf.label`). -/
lemma injective_lmfdbLabel_sigma :
    Function.Injective fun g : Σ M : ℕ+, Σ l : ℤ, Newform M l ↦ g.2.2.lmfdbLabel := by
  rintro ⟨M, l, g⟩ ⟨M', l', g'⟩ h
  have h' : g.lmfdbLabel = g'.lmfdbLabel := h
  have hM : (M : ℕ) = M' := by
    rw [← g.newformOrbit.level_lmfdbLabel, ← g'.newformOrbit.level_lmfdbLabel]
    exact congrArg (·.level) h'
  have hl : l = l' := by
    rw [← g.newformOrbit.weight_lmfdbLabel, ← g'.newformOrbit.weight_lmfdbLabel]
    exact congrArg (·.weight) h'
  rcases PNat.coe_injective hM with rfl
  subst hl
  rw [lmfdbLabel_injective h']

end Newform

end HeckeRing.GL2
