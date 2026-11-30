import LeanBridge.ForMathlib.LinearAlgebra.Lattice.Label
import TauCeti.NumberTheory.IntegralLattice.ClassNumber

/-!
# The class number in the label of a lattice is Tau Ceti's

The LMFDB labels an integral lattice by `n.d.N.h.c` (LMFDB `lattice.label`): its dimension, its
determinant, its level, its class number `h` and a counter `c`. LeanBridge's
`TauCeti.IntegralLattice.label` takes `h` to be `TauCeti.IntegralLattice.genusClassNumber`, a
stopgap defined, before Tau Ceti had it at the pin, as Tau Ceti's main branch defined
`TauCeti.IntegralLattice.classNumber`: the number of isometry classes of the lattices in the genus
of `L`, counted among the lattices in the ambient space of `L`. This file proves that the two agree,
the setoid `TauCeti.IntegralLattice.isometricSetoid` of the stopgap being Tau Ceti's
`TauCeti.IntegralLattice.isometrySetoid`, so that the class number in the label is Tau Ceti's
`TauCeti.IntegralLattice.classNumber`, the cardinality of `TauCeti.IntegralLattice.genusClasses`
(LMFDB `lattice.class_number`).

For the positive definite lattices of the LMFDB the class number in the label is positive
(Tau Ceti's `TauCeti.IntegralLattice.IsPosDef.classNumber_pos`), so the LMFDB's convention of
writing `h = 0` when the class number is not available never collides with a class number. That
convention and the counter `c` are database numbering.

## Main results

* `TauCeti.IntegralLattice.genusClassNumber_eq_classNumber` (LMFDB `lattice.label`): the stopgap
  class number is Tau Ceti's `classNumber`.
* `TauCeti.IntegralLattice.label_classNumber` (LMFDB `lattice.label`): the class number in the
  label of `L` is Tau Ceti's `classNumber`.
* `TauCeti.IntegralLattice.IsPosDef.label_classNumber_pos` (LMFDB `lattice.label`): for a positive
  definite lattice the class number in the label is positive.
-/

namespace TauCeti.IntegralLattice

variable {V : Type*} [AddCommGroup V] [Module ℚ V] {L : IntegralLattice V}

variable (L) in
/-- **The stopgap class number is Tau Ceti's** (LMFDB `lattice.label`): LeanBridge's
`genusClassNumber`, the number of isometry classes of the lattices in the genus of `L`, is
Tau Ceti's `classNumber`, the cardinality of `genusClasses`. -/
lemma genusClassNumber_eq_classNumber : L.genusClassNumber = L.classNumber :=
  rfl

variable (L) in
/-- **The class number in the label is Tau Ceti's class number** (LMFDB `lattice.label`): the
field `h` of the label `n.d.N.h.c` of `L` is `TauCeti.IntegralLattice.classNumber`. -/
lemma label_classNumber : L.label.classNumber = L.classNumber :=
  L.genusClassNumber_eq_classNumber

/-- **The class number in the label of a positive definite lattice is positive** (LMFDB
`lattice.label`): the genus of a positive definite lattice has finitely many classes, and at least
one, so the convention `h = 0` for an unavailable class number never collides with a class
number. -/
lemma IsPosDef.label_classNumber_pos (hL : L.IsPosDef) : 0 < L.label.classNumber :=
  L.label_classNumber ▸ hL.classNumber_pos

end TauCeti.IntegralLattice
