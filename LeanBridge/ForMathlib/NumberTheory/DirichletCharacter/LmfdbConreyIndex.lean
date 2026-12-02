import TauCeti.NumberTheory.DirichletCharacter.Conrey

/-!
# The Conrey index of a Dirichlet character, as the LMFDB writes it

The LMFDB writes the Dirichlet character `χ_N(n, ·)` of Conrey's labelling (Tau Ceti's
`TauCeti.conreyCharacter`) as `N.n`, where the Conrey index `n` of `χ` is the unique positive
integer `n < max(N, 2)` with `χ = χ_N(n, ·)` (LMFDB `character.dirichlet.conrey.index`): for
`N > 1` it is the representative in `[1, N)` of the unit `(TauCeti.conreyCharacter N).symm χ` of
`ℤ/N`, and for `N = 1` it is `1`. The labels of Siegel modular forms, of L-functions, of open
subgroups of `GL₂(ℤ̂)` and of embedded classical newforms, cuspidal and Eisenstein (LMFDB
`mf.siegel.label`, `lfunction.label`, `gl2.label`, `cmf.label`, `cmf.embedding_label`,
`cmf.eisenstein_label`, `cmf.labels`), are written with these indices.

## Main definitions

* `DirichletCharacter.lmfdbConreyIndex` (LMFDB `character.dirichlet.conrey.index`): the Conrey
  index of a Dirichlet character.

## Main results

* `DirichletCharacter.lmfdbConreyIndex_pos`, `DirichletCharacter.lmfdbConreyIndex_lt_max`: the
  Conrey index `n` of a character of modulus `N` satisfies `1 ≤ n < max(N, 2)`.
* `DirichletCharacter.lmfdbConreyIndex_one`: the trivial character has Conrey index `1`.
* `DirichletCharacter.natCast_lmfdbConreyIndex`: the Conrey index reduces modulo `N` to the Conrey
  label of the character.
* `DirichletCharacter.conreyCharacter_eq_of_coe_eq`: `χ = χ_N(n, ·)` for the Conrey index `n` of
  `χ`.
* `DirichletCharacter.lmfdbConreyIndex_conreyCharacter_unitOfCoprime`,
  `DirichletCharacter.lmfdbConreyIndex_eq_of_conreyCharacter_eq`: the Conrey index of `χ_N(n, ·)`
  is `n` for `n` coprime to `N` with `1 ≤ n < max(N, 2)`, so the Conrey index is the unique such
  `n` with `χ = χ_N(n, ·)`.
* `DirichletCharacter.lmfdbConreyIndex_injective`: the Conrey index determines the character.

## References

* B. Conrey, as described by the LMFDB Collaboration, *Conrey labels for Dirichlet characters*,
  <https://www.lmfdb.org/knowledge/show/character.dirichlet.conrey>.
-/

open TauCeti

namespace DirichletCharacter

variable {N : ℕ} (χ : DirichletCharacter ℂ N)

/-- The **Conrey index** (LMFDB `character.dirichlet.conrey.index`) of a Dirichlet character `χ`
of modulus `N`, as the LMFDB writes it in the Conrey label `N.n` of `χ`: the unique positive
integer `n < max(N, 2)` with `χ = χ_N(n, ·)`, that is, the representative in `[1, N)` of the
Conrey label `(TauCeti.conreyCharacter N).symm χ` of `χ` when `N > 1`, and `1` when `N = 1`. The
value for `N = 0` carries no meaning. -/
noncomputable def lmfdbConreyIndex : ℕ :=
  if h : 1 < N then
    haveI : NeZero N := ⟨by omega⟩
    ((conreyCharacter N).symm χ : ZMod N).val
  else 1

lemma lmfdbConreyIndex_of_le_one (hN : N ≤ 1) : χ.lmfdbConreyIndex = 1 := by
  rw [lmfdbConreyIndex, dite_eq_right (not_lt.mpr hN)]

variable [NeZero N] in
lemma lmfdbConreyIndex_of_one_lt (hN : 1 < N) :
    χ.lmfdbConreyIndex = ((conreyCharacter N).symm χ : ZMod N).val := by
  rw [lmfdbConreyIndex, dite_eq_left hN]

/-- **The Conrey index is positive.** -/
lemma lmfdbConreyIndex_pos : 0 < χ.lmfdbConreyIndex := by
  rcases le_or_gt N 1 with hN | hN
  · rw [χ.lmfdbConreyIndex_of_le_one hN]
    exact one_pos
  · have : NeZero N := ⟨by omega⟩
    have : Nontrivial (ZMod N) := ZMod.nontrivial_iff.mpr hN.ne'
    rw [χ.lmfdbConreyIndex_of_one_lt hN]
    exact ZMod.val_pos.mpr ((conreyCharacter N).symm χ).ne_zero

/-- **The Conrey index of a character of modulus `N` is less than `max(N, 2)`.** -/
lemma lmfdbConreyIndex_lt_max : χ.lmfdbConreyIndex < max N 2 := by
  rcases le_or_gt N 1 with hN | hN
  · rw [χ.lmfdbConreyIndex_of_le_one hN]
    exact lt_max_of_lt_right one_lt_two
  · have : NeZero N := ⟨by omega⟩
    rw [χ.lmfdbConreyIndex_of_one_lt hN]
    exact (ZMod.val_lt _).trans_le (le_max_left N 2)

/-- **The trivial character has Conrey index `1`**: `χ_N(1, ·)` is the trivial character. -/
lemma lmfdbConreyIndex_one : (1 : DirichletCharacter ℂ N).lmfdbConreyIndex = 1 := by
  rcases le_or_gt N 1 with hN | hN
  · exact lmfdbConreyIndex_of_le_one 1 hN
  · have : NeZero N := ⟨by omega⟩
    have : Fact (1 < N) := ⟨hN⟩
    rw [lmfdbConreyIndex_of_one_lt 1 hN, map_one, Units.val_one, ZMod.val_one]

variable [NeZero N]

/-- **The Conrey index reduces modulo `N` to the Conrey label** `(TauCeti.conreyCharacter N).symm χ`
of the character. -/
lemma natCast_lmfdbConreyIndex : (χ.lmfdbConreyIndex : ZMod N) = (conreyCharacter N).symm χ := by
  rcases le_or_gt N 1 with hN | hN
  · have : Subsingleton (ZMod N) := ZMod.subsingleton_iff.mpr (hN.antisymm NeZero.one_le)
    exact Subsingleton.elim _ _
  · rw [χ.lmfdbConreyIndex_of_one_lt hN, ZMod.natCast_zmod_val]

/-- **`χ = χ_N(n, ·)` for the Conrey index `n` of `χ`**: the Conrey character of the unit of `ℤ/N`
represented by `n` is `χ`. -/
lemma conreyCharacter_eq_of_coe_eq {u : (ZMod N)ˣ} (hu : (u : ZMod N) = χ.lmfdbConreyIndex) :
    conreyCharacter N u = χ :=
  Units.ext (hu.trans χ.natCast_lmfdbConreyIndex) ▸ (conreyCharacter N).apply_symm_apply χ

/-- **The Conrey index of `χ_N(n, ·)` is `n`** for `n` coprime to `N` with `1 ≤ n < max(N, 2)`: the
Conrey index `DirichletCharacter.lmfdbConreyIndex` inverts the labelling `n ↦ χ_N(n, ·)`, Tau Ceti's
`TauCeti.conreyCharacter`. -/
lemma lmfdbConreyIndex_conreyCharacter_unitOfCoprime {n : ℕ} (hn : n.Coprime N) (h1 : 1 ≤ n)
    (hnN : n < max N 2) : (conreyCharacter N (ZMod.unitOfCoprime n hn)).lmfdbConreyIndex = n := by
  rcases le_or_gt N 1 with hN | hN
  · rw [lmfdbConreyIndex_of_le_one _ hN]
    omega
  · rw [lmfdbConreyIndex_of_one_lt _ hN, MulEquiv.symm_apply_apply, ZMod.coe_unitOfCoprime,
      ZMod.val_natCast_of_lt (by omega)]

variable {χ} in
/-- **The Conrey index is the unique `n` with `χ = χ_N(n, ·)`** among the `n` coprime to `N` with
`1 ≤ n < max(N, 2)`, where the Conrey index is `DirichletCharacter.lmfdbConreyIndex` and `χ_N(n, ·)`
is Tau Ceti's `TauCeti.conreyCharacter`. -/
lemma lmfdbConreyIndex_eq_of_conreyCharacter_eq {n : ℕ} (hn : n.Coprime N) (h1 : 1 ≤ n)
    (hnN : n < max N 2) (h : conreyCharacter N (ZMod.unitOfCoprime n hn) = χ) :
    χ.lmfdbConreyIndex = n :=
  h ▸ lmfdbConreyIndex_conreyCharacter_unitOfCoprime hn h1 hnN

/-- **The Conrey index determines the character**, so that the Conrey label `N.n` identifies a
Dirichlet character of modulus `N`. -/
lemma lmfdbConreyIndex_injective :
    Function.Injective (lmfdbConreyIndex : DirichletCharacter ℂ N → ℕ) :=
  fun ψ ψ' h ↦ (conreyCharacter N).symm.injective <| Units.ext <| by
    rw [← natCast_lmfdbConreyIndex, ← natCast_lmfdbConreyIndex, h]

end DirichletCharacter
