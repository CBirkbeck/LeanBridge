import LeanBridge.ForMathlib.NumberTheory.ModularForms.Eisenstein.NewformLabel

/-!
# The labels of classical newforms, Eisenstein and cuspidal

The LMFDB defines two kinds of newforms in `M_k^new(N, χ) = E_k^new(N, χ) ⊕ S_k^new(N, χ)` (LMFDB
`cmf.new_subspaces`): the Eisenstein newforms of `E_k^new(N, χ)` (LMFDB `cmf.eisenstein_newform`)
and the cuspidal newforms of `S_k^new(N, χ)` (LMFDB `cmf.newform`). It labels their Galois orbits
by `N.k.A.a.x` and the newforms over `ℂ` by `N.k.A.a.x.n.i` (LMFDB `cmf.labels`), where the letter
`A` is the automorphic type, `E` for Eisenstein and `C` for cuspidal, and the other fields are those
of the labels of the two kinds: LMFDB `cmf.eisenstein_label`
(`ModularForm.EisensteinNewformOrbit.lmfdbLabel`, `ModularForm.EisensteinNewform.lmfdbLabel`) and
LMFDB `cmf.label` (`HeckeRing.GL2.NewformOrbit.lmfdbLabel`, `HeckeRing.GL2.Newform.lmfdbLabel`);
in particular the letters `x` of the Eisenstein orbits and of the cuspidal orbits of a space are
assigned separately. The type separates the two kinds, and the labels of each kind determine what
they label, so the joint labels do too.
For a cuspidal newform the LMFDB may omit the type from both labels, which gives the labels of
LMFDB `cmf.label` (`ModularForm.TypedLabel.toShortString`,
`ModularForm.TypedEmbeddedLabel.toShortString`).

## Main definitions

* `ModularForm.AutomorphicType`, `ModularForm.AutomorphicType.letter` (LMFDB `cmf.labels`): the
  automorphic type of a classical newform and its letter `E` or `C`.
* `ModularForm.TypedLabel`, `ModularForm.TypedEmbeddedLabel` (LMFDB `cmf.labels`): the labels
  `N.k.A.a.x` and `N.k.A.a.x.n.i`, with their strings `ModularForm.TypedLabel.toLmfdbString` and
  `ModularForm.TypedEmbeddedLabel.toLmfdbString`.
* `ModularForm.ClassicalNewformOrbit`, `ModularForm.ClassicalNewform`: the Galois orbits of
  classical newforms of level `N` and weight `k`, and the classical newforms, of both types.
* `ModularForm.ClassicalNewformOrbit.lmfdbLabel`, `ModularForm.ClassicalNewform.lmfdbLabel` (LMFDB
  `cmf.labels`): their labels.

## Main results

* `ModularForm.ClassicalNewformOrbit.lmfdbLabel_injective`,
  `ModularForm.ClassicalNewformOrbit.injective_lmfdbLabel_sigma`: the label `N.k.A.a.x` determines
  the Galois orbit of classical newforms, in a given level and weight and among all of them.
* `ModularForm.ClassicalNewform.lmfdbLabel_injective`,
  `ModularForm.ClassicalNewform.injective_lmfdbLabel_sigma`: the label `N.k.A.a.x.n.i` determines
  the classical newform, in a given level and weight and among all of them.
-/

open HeckeRing GL2

namespace ModularForm

/-- The **automorphic type** of a classical newform (LMFDB `cmf.labels`): Eisenstein or cuspidal. -/
inductive AutomorphicType
  /-- An Eisenstein newform, of `E_k^new(N, χ)`. -/
  | eisenstein
  /-- A cuspidal newform, of `S_k^new(N, χ)`. -/
  | cuspidal
  deriving DecidableEq

/-- The letter `A` of an automorphic type in the labels (LMFDB `cmf.labels`): `E` for Eisenstein
and `C` for cuspidal. -/
def AutomorphicType.letter : AutomorphicType → String
  | .eisenstein => "E"
  | .cuspidal => "C"

/-- The **label** `N.k.A.a.x` of a Galois orbit of classical newforms (LMFDB `cmf.labels`): the
label `N.k.a.x` (`HeckeRing.GL2.NewformOrbit.Label`) and the automorphic type `A`. -/
@[ext]
structure TypedLabel extends NewformOrbit.Label where
  /-- The automorphic type `A`, written `E` or `C`. -/
  type : AutomorphicType

/-- The **label** `N.k.A.a.x.n.i` of a classical newform (LMFDB `cmf.labels`): the label
`N.k.a.x.n.i` (`HeckeRing.GL2.NewformOrbit.EmbeddedLabel`) and the automorphic type `A`. -/
@[ext]
structure TypedEmbeddedLabel extends NewformOrbit.EmbeddedLabel where
  /-- The automorphic type `A`, written `E` or `C`. -/
  type : AutomorphicType

/-- The label `N.k.A.a.x` written as the LMFDB writes it (LMFDB `cmf.labels`): the level, the
weight, the letter of the type and the letter codes of the two positions, separated by dots. -/
def TypedLabel.toLmfdbString (L : TypedLabel) : String :=
  toString L.level ++ "." ++ toString L.weight ++ "." ++ L.type.letter ++ "." ++
    DirichletCharacter.letterCode L.charOrbit ++ "." ++
      DirichletCharacter.letterCode L.orbitPosition

/-- The label `N.k.A.a.x.n.i` written as the LMFDB writes it (LMFDB `cmf.labels`). -/
def TypedEmbeddedLabel.toLmfdbString (L : TypedEmbeddedLabel) : String :=
  (TypedLabel.mk L.toLabel L.type).toLmfdbString ++ "." ++ toString L.conreyIndex ++ "." ++
    toString L.embeddingIndex

/-- The label `N.k.A.a.x` with the type omitted for a cuspidal newform (LMFDB `cmf.labels`), which
is then the label `N.k.a.x` of LMFDB `cmf.label` (`HeckeRing.GL2.NewformOrbit.Label.toLmfdbString`).
-/
def TypedLabel.toShortString (L : TypedLabel) : String :=
  match L.type with
  | .eisenstein => L.toLmfdbString
  | .cuspidal => L.toLabel.toLmfdbString

/-- The label `N.k.A.a.x.n.i` with the type omitted for a cuspidal newform (LMFDB `cmf.labels`),
which is then the label `N.k.a.x.n.i` of LMFDB `cmf.label`. -/
def TypedEmbeddedLabel.toShortString (L : TypedEmbeddedLabel) : String :=
  match L.type with
  | .eisenstein => L.toLmfdbString
  | .cuspidal => L.toEmbeddedLabel.toLmfdbString

example : TypedLabel.toLmfdbString ⟨⟨⟨11, 2, 0⟩, 0⟩, .cuspidal⟩ = "11.2.C.a.a" := by
  decide

example : TypedLabel.toShortString ⟨⟨⟨11, 2, 0⟩, 0⟩, .cuspidal⟩ = "11.2.a.a" := by
  decide

example : TypedEmbeddedLabel.toLmfdbString ⟨⟨⟨⟨1, 4, 0⟩, 0⟩, 1, 1⟩, .eisenstein⟩ =
    "1.4.E.a.a.1.1" := by
  decide

variable (N : ℕ) [NeZero N] (k : ℕ)

/-- The type of **Galois orbits of classical newforms** of level `N` and weight `k`, those of
`M_k^new(N, χ) = E_k^new(N, χ) ⊕ S_k^new(N, χ)` for the characters `χ` (LMFDB `cmf.labels`,
`cmf.new_subspaces`): the Galois orbits of Eisenstein newforms and of cuspidal newforms. -/
abbrev ClassicalNewformOrbit : Type :=
  EisensteinNewformOrbit N k ⊕ NewformOrbit N k

/-- The type of **classical newforms** of level `N` and weight `k` (LMFDB `cmf.labels`): the
Eisenstein newforms and the cuspidal newforms. -/
abbrev ClassicalNewform : Type :=
  EisensteinNewform N k ⊕ Newform N k

variable {N k} (O : ClassicalNewformOrbit N k) (g : ClassicalNewform N k)

/-- The **label** `N.k.A.a.x` of a Galois orbit of classical newforms (LMFDB `cmf.labels`): the
label `N.k.E.a.x` of an orbit of Eisenstein newforms (LMFDB `cmf.eisenstein_label`), and the label
`N.k.C.a.x` of an orbit of cuspidal newforms, `N.k.a.x` (LMFDB `cmf.label`) with the type `C`. -/
noncomputable def ClassicalNewformOrbit.lmfdbLabel : ClassicalNewformOrbit N k → TypedLabel :=
  Sum.elim (fun O ↦ ⟨O.lmfdbLabel, .eisenstein⟩) fun O ↦ ⟨O.lmfdbLabel, .cuspidal⟩

lemma ClassicalNewformOrbit.level_lmfdbLabel : O.lmfdbLabel.level = N := by
  rcases O with O | O
  · exact O.level_lmfdbLabel
  · exact O.level_lmfdbLabel

lemma ClassicalNewformOrbit.weight_lmfdbLabel : O.lmfdbLabel.weight = k := by
  rcases O with O | O
  · exact O.weight_lmfdbLabel
  · exact O.weight_lmfdbLabel

/-- **The label `N.k.A.a.x` determines the Galois orbit of classical newforms** of a given level and
weight (LMFDB `cmf.labels`): the type `A` separates the Eisenstein orbits from the cuspidal ones,
and the labels of each type are injective. -/
lemma ClassicalNewformOrbit.lmfdbLabel_injective :
    Function.Injective (ClassicalNewformOrbit.lmfdbLabel : ClassicalNewformOrbit N k → _) := by
  rintro (O | O) (O' | O') h
  · exact congrArg Sum.inl (EisensteinNewformOrbit.lmfdbLabel_injective
      (congrArg TypedLabel.toLabel h))
  · exact AutomorphicType.noConfusion
      (congrArg TypedLabel.type h : AutomorphicType.eisenstein = .cuspidal)
  · exact AutomorphicType.noConfusion
      (congrArg TypedLabel.type h : AutomorphicType.cuspidal = .eisenstein)
  · exact congrArg Sum.inr (NewformOrbit.lmfdbLabel_injective (congrArg TypedLabel.toLabel h))

/-- **The label `N.k.A.a.x` determines the Galois orbit of classical newforms** among those of all
levels and weights (LMFDB `cmf.labels`). -/
lemma ClassicalNewformOrbit.injective_lmfdbLabel_sigma :
    Function.Injective fun O : Σ M : ℕ+, Σ l : ℕ, ClassicalNewformOrbit M l ↦ O.2.2.lmfdbLabel := by
  rintro ⟨M, l, O⟩ ⟨M', l', O'⟩ h
  have h' : O.lmfdbLabel = O'.lmfdbLabel := h
  have hM : (M : ℕ) = M' := by
    rw [← O.level_lmfdbLabel, h', O'.level_lmfdbLabel]
  have hl : (l : ℤ) = l' := by
    rw [← O.weight_lmfdbLabel, h', O'.weight_lmfdbLabel]
  rcases PNat.coe_injective hM with rfl
  rcases Nat.cast_injective hl with rfl
  rw [ClassicalNewformOrbit.lmfdbLabel_injective h']

/-- The **label** `N.k.A.a.x.n.i` of a classical newform (LMFDB `cmf.labels`): the label
`N.k.E.a.x.n.i` of an Eisenstein newform, and `N.k.C.a.x.n.i` of a cuspidal newform. -/
noncomputable def ClassicalNewform.lmfdbLabel : ClassicalNewform N k → TypedEmbeddedLabel :=
  Sum.elim (fun g ↦ ⟨g.lmfdbLabel, .eisenstein⟩) fun g ↦ ⟨g.lmfdbLabel, .cuspidal⟩

/-- **The label `N.k.A.a.x.n.i` determines the classical newform** of a given level and weight
(LMFDB `cmf.labels`). -/
lemma ClassicalNewform.lmfdbLabel_injective :
    Function.Injective (ClassicalNewform.lmfdbLabel : ClassicalNewform N k → _) := by
  rintro (g | g) (g' | g') h
  · exact congrArg Sum.inl (EisensteinNewform.lmfdbLabel_injective
      (congrArg TypedEmbeddedLabel.toEmbeddedLabel h))
  · exact AutomorphicType.noConfusion
      (congrArg TypedEmbeddedLabel.type h : AutomorphicType.eisenstein = .cuspidal)
  · exact AutomorphicType.noConfusion
      (congrArg TypedEmbeddedLabel.type h : AutomorphicType.cuspidal = .eisenstein)
  · exact congrArg Sum.inr (Newform.lmfdbLabel_injective
      (congrArg TypedEmbeddedLabel.toEmbeddedLabel h))

lemma ClassicalNewform.level_lmfdbLabel : g.lmfdbLabel.level = N := by
  rcases g with g | g
  · exact g.newformOrbit.level_lmfdbLabel
  · exact g.newformOrbit.level_lmfdbLabel

lemma ClassicalNewform.weight_lmfdbLabel : g.lmfdbLabel.weight = k := by
  rcases g with g | g
  · exact g.newformOrbit.weight_lmfdbLabel
  · exact g.newformOrbit.weight_lmfdbLabel

/-- **The label `N.k.A.a.x.n.i` determines the classical newform** among those of all levels and
weights (LMFDB `cmf.labels`). -/
lemma ClassicalNewform.injective_lmfdbLabel_sigma :
    Function.Injective fun g : Σ M : ℕ+, Σ l : ℕ, ClassicalNewform M l ↦ g.2.2.lmfdbLabel := by
  rintro ⟨M, l, g⟩ ⟨M', l', g'⟩ h
  have h' : g.lmfdbLabel = g'.lmfdbLabel := h
  have hM : (M : ℕ) = M' := by
    rw [← g.level_lmfdbLabel, h', g'.level_lmfdbLabel]
  have hl : (l : ℤ) = l' := by
    rw [← g.weight_lmfdbLabel, h', g'.weight_lmfdbLabel]
  rcases PNat.coe_injective hM with rfl
  rcases Nat.cast_injective hl with rfl
  rw [ClassicalNewform.lmfdbLabel_injective h']

end ModularForm
