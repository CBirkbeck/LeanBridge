import LeanBridge.ForMathlib.NumberTheory.DirichletCharacter.LmfdbConreyIndex
import LeanBridge.ForMathlib.NumberTheory.LFunction.Label
import LeanBridge.ForMathlib.NumberTheory.LFunction.SpectralLabel

/-!
# The Conrey index in the label of an L-function

The LMFDB label of an L-function `L` has the form `d-N-q.k-x-y-i` (LMFDB `lfunction.label`), where
`q.k` is the Conrey label of the primitive Dirichlet character from which the central character of
`L` is induced. `LeanBridge.ForMathlib.NumberTheory.LFunction.Label` formalises the prefix `d-N-q`
of an analytic L-function (`AnalyticLFunction.labelPrefix`). Here we add the Conrey index `k`
(`DirichletCharacter.lmfdbConreyIndex`, on Tau Ceti's Conrey labelling `TauCeti.conreyCharacter`)
of the primitive character `χ.primitiveCharacter` inducing the central character `χ`, and assemble
the label `d-N-q.k-x-y-i` with the spectral label `x-y` (`AnalyticLFunction.spectralLabel`) and a
given index `i`. The index `i` tells apart L-functions that would otherwise have the same label: it
is a numbering of the database, which the knowl does not specify. The conductor is written in
decimal; the knowl's abbreviation `men` of some perfect powers `N = m ^ n`, a display convention,
is not reproduced.

## Main definitions

* `AnalyticLFunction.centralCharacterConreyIndex` (LMFDB `lfunction.label`): the Conrey index `k`
  of the primitive character inducing the central character.
* `AnalyticLFunction.conreyLabelPrefix` (LMFDB `lfunction.label`): the prefix `d-N-q.k` of the
  label.
* `AnalyticLFunction.label` (LMFDB `lfunction.label`): the label `d-N-q.k-x-y-i`, given the index
  `i`.

## Main results

* `AnalyticLFunction.IsCentralCharacter.centralCharacterConreyIndex_eq`: `k` is the Conrey index of
  the primitive character inducing the central character.
* `AnalyticLFunction.centralCharacterConreyIndex_zeta`: for the Riemann zeta function, `k = 1`.
* `AnalyticLFunction.conreyLabelPrefix_zeta`: the prefix of the Riemann zeta function is `1-1-1.1`.
* `AnalyticLFunction.label_zeta`: with index `0`, the label of the Riemann zeta function is
  `1-1-1.1-r0-0-0`, its LMFDB label.
-/

namespace AnalyticLFunction

variable (L : AnalyticLFunction) {χ : DirichletCharacter ℂ L.conductor}

open scoped Classical in
/-- The **Conrey index `k` of the primitive character inducing the central character** (LMFDB
`lfunction.label`) of an analytic L-function `L`: the Conrey index
(`DirichletCharacter.lmfdbConreyIndex`) of the primitive character `χ.primitiveCharacter`, of
modulus the conductor `q` of the central character `χ` of `L`, from which `χ` is induced
(`DirichletCharacter.changeLevel_primitiveCharacter`), so that `q.k` is the Conrey label of that
primitive character (`IsCentralCharacter.centralCharacterConreyIndex_eq`). Like `q`
(`centralCharacterConductor`), it takes the junk value `0` when `L` has no central character. -/
noncomputable def centralCharacterConreyIndex : ℕ :=
  if h : ∃ χ, L.IsCentralCharacter χ then h.choose.primitiveCharacter.lmfdbConreyIndex else 0

/-- The **prefix `d-N-q.k`** of the label of an analytic L-function `L` (LMFDB `lfunction.label`):
the prefix `d-N-q` (`labelPrefix`) followed by the Conrey index `k` of the primitive character
inducing the central character (`centralCharacterConreyIndex`), so that `q.k` is the Conrey label of
that character. -/
noncomputable def conreyLabelPrefix : String :=
  L.labelPrefix ++ "." ++ toString L.centralCharacterConreyIndex

/-- The **label** `d-N-q.k-x-y-i` of an analytic L-function `L` with index `i` (LMFDB
`lfunction.label`): the prefix `d-N-q.k` (`conreyLabelPrefix`), the spectral label `x-y`
(`spectralLabel`) and `i`, separated by hyphens. The index `i` tells apart L-functions that would
otherwise have the same label; it is a numbering of the database, which the knowl does not specify,
hence an argument. -/
noncomputable def label (i : ℕ) : String :=
  L.conreyLabelPrefix ++ "-" ++ L.spectralLabel ++ "-" ++ toString i

variable {L} in
/-- **`k` is the Conrey index of the primitive character inducing the central character.** -/
lemma IsCentralCharacter.centralCharacterConreyIndex_eq (hχ : L.IsCentralCharacter χ) :
    L.centralCharacterConreyIndex = χ.primitiveCharacter.lmfdbConreyIndex := by
  have h : ∃ χ, L.IsCentralCharacter χ := ⟨χ, hχ⟩
  rw [centralCharacterConreyIndex, dite_eq_left h, h.choose_spec.eq hχ]

/-- **For the Riemann zeta function, `k = 1`**: its central character is trivial, and so is the
primitive character inducing it, of Conrey label `1.1`. -/
lemma centralCharacterConreyIndex_zeta : zeta.centralCharacterConreyIndex = 1 := by
  have : NeZero zeta.conductor := ⟨zeta.selbergData.conductor_pos.ne'⟩
  rw [isCentralCharacter_zeta.centralCharacterConreyIndex_eq,
    DirichletCharacter.primitiveCharacter_one, DirichletCharacter.lmfdbConreyIndex_one]

/-- **The prefix `d-N-q.k` of the Riemann zeta function is `1-1-1.1`**, as in its LMFDB label
`1-1-1.1-r0-0-0`. -/
lemma conreyLabelPrefix_zeta : zeta.conreyLabelPrefix = "1-1-1.1" := by
  rw [conreyLabelPrefix, labelPrefix_zeta, centralCharacterConreyIndex_zeta]
  rfl

/-- **The label of the Riemann zeta function with index `0` is `1-1-1.1-r0-0-0`**, its LMFDB
label. -/
lemma label_zeta : zeta.label 0 = "1-1-1.1-r0-0-0" := by
  rw [label, conreyLabelPrefix_zeta, spectralLabel_zeta]
  rfl

end AnalyticLFunction
