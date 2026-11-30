import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Siegel.Label
import LeanBridge.ForMathlib.NumberTheory.DirichletCharacter.LmfdbConreyIndex

/-!
# Labels of embedded Siegel newforms

For each embedding of the coefficient field of a Siegel newform `f ∈ S_k^new(Γ_F(N), χ)` into `ℂ`,
the LMFDB labels the corresponding modular form over `ℂ` by `g.F.N.k₁…k_d.a.x.n.i` (LMFDB
`mf.siegel.label`): `g.F.N.k₁…k_d.a.x` is the label of `f` (see
`LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Siegel.Label`), `N.n` is the Conrey label of
the character `χ` of the embedded form, and `i` distinguishes the embeddings with the same
character.

The Conrey index `n` of `χ` is `DirichletCharacter.lmfdbConreyIndex`, built on Tau Ceti's Conrey
labelling `TauCeti.conreyCharacter`. It determines `χ`, and with it the part `N.a` of the label:
the Galois orbit labelled `N.a` is that of the character `χ_N(n, ·)` of Conrey label `N.n`. The
label `x` of the Galois orbit of `f` and the index `i` remain database numberings: the knowl
specifies neither the ordering of the Galois orbits of Siegel newforms (the knowl
`mf.siegel.hecke_galois_orbit` that it links does not exist) nor that of the embeddings.

## Main definitions

* `SiegelUpperHalfSpace.EmbeddedNewformLabel` (LMFDB `mf.siegel.label`): the mathematically
  defined part `g.F.N.k₁…k_d.a.n` of the label of an embedded Siegel newform.
* `SiegelUpperHalfSpace.embeddedNewformLabel` (LMFDB `mf.siegel.label`): that of an embedded
  newform in `S_k^new(Γ_F(N), χ)`.

## Main results

* `SiegelUpperHalfSpace.embeddedNewformLabel_eq_embeddedNewformLabel_iff`: for the same degree,
  family, level and weight, two characters give the same label exactly when they are equal.
* `SiegelUpperHalfSpace.newformLabel_conreyCharacter`: the character `χ_N(n, ·)` of Conrey label
  `N.n` gives the part `g.F.N.k₁…k_d.a` of the label, so that it lies in the Galois orbit `N.a`.
-/

namespace SiegelUpperHalfSpace

/-- The mathematically defined part `g.F.N.k₁…k_d.a.n` of the **label** `g.F.N.k₁…k_d.a.x.n.i`
(LMFDB `mf.siegel.label`) of the modular form over `ℂ` given by an embedding of the coefficient
field of a Siegel newform into `ℂ`: the part `g.F.N.k₁…k_d.a` of the label of the newform and the
Conrey index `n` of the character of the embedded form. The label `x` of the Galois orbit of the
newform and the index `i` of the embedding are database numberings. -/
structure EmbeddedNewformLabel where
  /-- The part `g.F.N.k₁…k_d.a` of the label of the newform. -/
  newformLabel : NewformLabel
  /-- The Conrey index `n` of the character, whose Conrey label is `N.n`. -/
  conreyIndex : ℕ

variable (g : ℕ) (F : Family) (N : ℕ) (k : List ℕ) (χ ψ : DirichletCharacter ℂ N)

/-- The mathematically defined part `g.F.N.k₁…k_d.a.n` of the **label** `g.F.N.k₁…k_d.a.x.n.i`
(LMFDB `mf.siegel.label`) of a modular form over `ℂ` of degree `g` in `S_k^new(Γ_F(N), χ)`, given
by an embedding of the coefficient field of a Siegel newform into `ℂ`: the part `g.F.N.k₁…k_d.a` of
the label of the newform (`newformLabel`) and the Conrey index `n` of `χ`
(`DirichletCharacter.lmfdbConreyIndex`), so that `N.n` is the Conrey label of `χ`. -/
noncomputable def embeddedNewformLabel : EmbeddedNewformLabel where
  newformLabel := newformLabel g F N k χ
  conreyIndex := χ.lmfdbConreyIndex

variable [NeZero N]

/-- **The label determines the character**: for the same degree, family, level and weight, the
characters `ψ` and `χ` give the same label `g.F.N.k₁…k_d.a.n` exactly when they are equal, as the
Conrey label `N.n` determines the character. -/
lemma embeddedNewformLabel_eq_embeddedNewformLabel_iff :
    embeddedNewformLabel g F N k ψ = embeddedNewformLabel g F N k χ ↔ ψ = χ :=
  ⟨fun h ↦ DirichletCharacter.lmfdbConreyIndex_injective
    (congrArg EmbeddedNewformLabel.conreyIndex h), fun h ↦ h ▸ rfl⟩

/-- **The character of Conrey label `N.n` lies in the Galois orbit `N.a`**: the character
`χ_N(n, ·)`, for the Conrey index `n` of `χ` (represented by a unit `u` of `ℤ/N`), gives the part
`g.F.N.k₁…k_d.a` of the label, whose entry `a` encodes the orbit index of its Galois orbit. -/
lemma newformLabel_conreyCharacter {u : (ZMod N)ˣ} (hu : (u : ZMod N) = χ.lmfdbConreyIndex) :
    newformLabel g F N k (TauCeti.conreyCharacter N u) =
      (embeddedNewformLabel g F N k χ).newformLabel :=
  congrArg (newformLabel g F N k) (χ.conreyCharacter_eq_of_coe_eq hu)

end SiegelUpperHalfSpace
