import LeanBridge.ForMathlib.NumberTheory.ModularForms.Newform.GaloisOrbitInvariants
import LeanBridge.ForMathlib.NumberTheory.ModularForms.Newform.LmfdbLabel

/-!
# The labels of the complex embeddings of a newform

An embedding `ι` of the coefficient field of a newform `f` into `ℂ` gives a complex newform `ι(f)`
with `q`-expansion `∑ ι(aₙ) qⁿ` (LMFDB `cmf.embedding`, `HeckeRing.GL2.Newform.IsEmbedding`). Its
LMFDB label is `N.k.a.x.c.j` (LMFDB `cmf.embedding_label`):

* `N.k.a.x` is the label of the newform orbit of `f` (LMFDB `cmf.label`);
* `N.c` is the Conrey label of the character `ι ∘ χ` of `ι(f)`
  (`HeckeRing.GL2.Newform.IsEmbedding.χ_apply`);
* `j` is the index of `ι` among the embeddings with the same character, these being ordered by
  the sequences `(ι(a₁), ι(a₂), …)`, compared lexicographically, complex numbers being compared by
  their real parts and then by their imaginary parts.

This is the label `HeckeRing.GL2.Newform.lmfdbLabel` of the newform `ι(f)`. Its last component is
defined there through the newforms of the orbit with the nebentypus of `ι(f)`. It is the knowl's
index of `ι` among the embeddings of the coefficient field inducing the same embedding of the field
of values of `χ` (`HeckeRing.GL2.Newform.IsEmbedding.lmfdbEmbeddingIndex_eq`), as the newforms of
the orbit are the `ι(f)`, without repetition (`HeckeRing.GL2.Newform.galoisOrbitEmbedding`). The
label determines the complex newform (`HeckeRing.GL2.Newform.lmfdbLabel_injective`), so distinct
embeddings of `f` have distinct labels, and within the orbit of `f` the last two components `c.j`
determine the embedding.

## Main definitions

* `HeckeRing.GL2.Newform.embeddingSortKey` (LMFDB `cmf.embedding_label`): the sequence
  `(ι(a₁), ι(a₂), …)` of an embedding `ι`, by real and imaginary parts, in the lexicographic order.

## Main results

* `HeckeRing.GL2.Newform.IsEmbedding.lmfdbLabel_toLabel`: the label of `ι(f)` begins with the
  label `N.k.a.x` of the orbit of `f`.
* `HeckeRing.GL2.Newform.IsEmbedding.lmfdbEmbeddingKey_eq`: the newforms of the orbit are ordered
  by the sequences `(ι(a₁), ι(a₂), …)`.
* `HeckeRing.GL2.Newform.IsEmbedding.lmfdbEmbeddingIndex_eq`: the index `j` of `ι(f)` is the
  position of `ι` among the embeddings with the same character.
* `HeckeRing.GL2.Newform.IsEmbedding.lmfdbLabel_eq_iff`: two embeddings of a newform have the same
  label exactly when they are equal.
* `HeckeRing.GL2.Newform.IsEmbedding.algHom_eq_of_lmfdbConreyIndex_eq`: within the orbit, the
  components `c.j` determine the embedding.
-/

open TauCeti

namespace HeckeRing.GL2.Newform

variable {N : ℕ} [NeZero N] {k : ℤ} {f g g' : Newform N k} {ι ι' : CoefficientField f →ₐ[ℚ] ℂ}

variable (f ι) in
/-- The **sequence `(ι(a₁), ι(a₂), …)`** of an embedding `ι` of the coefficient field of the newform
`f` into `ℂ`, each complex number recorded by its real and imaginary parts (LMFDB
`cmf.embedding_label`): the term of index `n` is `(Re ι(aₙ₊₁), Im ι(aₙ₊₁))`. The embeddings with a
given character are ordered by these sequences, lexicographically. -/
noncomputable def embeddingSortKey : Lex (ℕ → ℝ ×ₗ ℝ) :=
  toLex fun n ↦ toLex ((ι (f.orbitQExpansion.coeff (n + 1))).re,
    (ι (f.orbitQExpansion.coeff (n + 1))).im)

/-- **The label of `ι(f)` begins with the label `N.k.a.x` of the orbit of `f`** (LMFDB
`cmf.embedding_label`). -/
lemma IsEmbedding.lmfdbLabel_toLabel (hι : f.IsEmbedding g ι) :
    g.lmfdbLabel.toLabel = f.newformOrbit.lmfdbLabel :=
  congrArg NewformOrbit.lmfdbLabel (newformOrbit_eq_iff.mpr hι.isGaloisConjugate).symm

/-- **The newforms of an orbit are ordered by the sequences `(ι(a₁), ι(a₂), …)`** (LMFDB
`cmf.embedding_label`): the sort key of `ι(f)` is that of `ι`. -/
lemma IsEmbedding.lmfdbEmbeddingKey_eq (hι : f.IsEmbedding g ι) :
    g.lmfdbEmbeddingKey = f.embeddingSortKey ι := by
  simp only [lmfdbEmbeddingKey, embeddingSortKey, hι.coeff]

/-- **The index `j` of `ι(f)` is the position of `ι` among the embeddings with its character**
(LMFDB `cmf.embedding_label`): one more than the number of embeddings `ι'` of the coefficient field
of `f` that induce the same embedding of the field of values of the nebentypus as `ι`, that is
with `ι' ∘ χ = ι ∘ χ`, and whose sequence `(ι'(a₁), ι'(a₂), …)` is lexicographically smaller. -/
lemma IsEmbedding.lmfdbEmbeddingIndex_eq (hι : f.IsEmbedding g ι) : g.lmfdbEmbeddingIndex =
    {ι' | ι'.comp (IntermediateField.inclusion (CharacterField_le_CoefficientField f)) =
      ι.comp (IntermediateField.inclusion (CharacterField_le_CoefficientField f)) ∧
        f.embeddingSortKey ι' < f.embeddingSortKey ι}.ncard + 1 := by
  rw [lmfdbEmbeddingIndex]
  congr 1
  refine Set.ncard_congr
    (fun e he ↦ f.galoisOrbitEmbedding ⟨e, hι.isGaloisConjugate.trans he.1⟩) ?_ ?_ ?_
  · intro e he
    have hemb : f.IsEmbedding e (f.galoisOrbitEmbedding ⟨e, hι.isGaloisConjugate.trans he.1⟩) :=
      isEmbedding_galoisOrbitEmbedding ⟨e, hι.isGaloisConjugate.trans he.1⟩
    refine ⟨(hemb.χ_eq_iff hι).mp he.2.1, ?_⟩
    rw [← hemb.lmfdbEmbeddingKey_eq, ← hι.lmfdbEmbeddingKey_eq]
    exact he.2.2
  · rintro e e' _ _ h
    exact congrArg Subtype.val (f.galoisOrbitEmbedding_injective h)
  · intro ι' hι'
    rcases f.galoisOrbitEmbedding_surjective ι' with ⟨x, rfl⟩
    have hemb : f.IsEmbedding x.1 (f.galoisOrbitEmbedding x) := isEmbedding_galoisOrbitEmbedding x
    refine ⟨x.1, ⟨hι.isGaloisConjugate.symm.trans x.2, (hemb.χ_eq_iff hι).mpr hι'.1, ?_⟩, rfl⟩
    rw [hemb.lmfdbEmbeddingKey_eq, hι.lmfdbEmbeddingKey_eq]
    exact hι'.2

/-- **Two embeddings of a newform have the same label exactly when they are equal** (LMFDB
`cmf.embedding_label`). -/
lemma IsEmbedding.lmfdbLabel_eq_iff (hι : f.IsEmbedding g ι) (hι' : f.IsEmbedding g' ι') :
    g.lmfdbLabel = g'.lmfdbLabel ↔ ι = ι' := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [lmfdbLabel_injective h] at hι
    exact hι.algHom_eq hι'
  · rw [h] at hι
    rw [hι.unique hι']

/-- **Within the orbit of `f`, the components `c.j` of the label determine the embedding** (LMFDB
`cmf.embedding_label`, where the label is shortened to `c.j`): two embeddings of `f` whose newforms
have the same Conrey index `c` and the same index `j` are equal. -/
lemma IsEmbedding.algHom_eq_of_lmfdbConreyIndex_eq (hι : f.IsEmbedding g ι)
    (hι' : f.IsEmbedding g' ι')
    (hc : g.dirichletLift.lmfdbConreyIndex = g'.dirichletLift.lmfdbConreyIndex)
    (hj : g.lmfdbEmbeddingIndex = g'.lmfdbEmbeddingIndex) : ι = ι' := by
  rw [(lmfdbEmbeddingIndex_eq_iff (hι.isGaloisConjugate.symm.trans hι'.isGaloisConjugate)
    (χ_eq_of_lmfdbConreyIndex_eq hc).symm).mp hj.symm] at hι'
  exact hι.algHom_eq hι'

end HeckeRing.GL2.Newform
