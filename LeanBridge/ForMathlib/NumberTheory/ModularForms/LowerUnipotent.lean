import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

/-!
# The lower unipotent matrices of `SL(2, ℤ)`

The matrices `!![1, 0; c, 1]` of `SL(2, ℤ)`, which occur in the traces between levels of modular
forms, and which multiply by adding the entries `c`.

## Main definitions

* `Matrix.SpecialLinearGroup.lowerUnipotent`: the matrix `!![1, 0; c, 1]`.
-/

open Matrix

open scoped MatrixGroups

namespace Matrix.SpecialLinearGroup

variable (c d : ℤ)

/-- The **lower unipotent matrix** `!![1, 0; c, 1]` of `SL(2, ℤ)`. -/
def lowerUnipotent : SL(2, ℤ) :=
  ⟨!![1, 0; c, 1], by simp⟩

lemma coe_lowerUnipotent : (lowerUnipotent c : Matrix (Fin 2) (Fin 2) ℤ) = !![1, 0; c, 1] :=
  rfl

lemma lowerUnipotent_add : lowerUnipotent (c + d) = lowerUnipotent c * lowerUnipotent d := by
  ext i j
  rw [coe_mul, coe_lowerUnipotent, coe_lowerUnipotent, coe_lowerUnipotent]
  fin_cases i <;> fin_cases j <;> simp

lemma lowerUnipotent_zero : lowerUnipotent 0 = 1 :=
  Subtype.ext <| (coe_lowerUnipotent 0).trans one_fin_two.symm

lemma lowerUnipotent_zpow (m : ℤ) : lowerUnipotent c ^ m = lowerUnipotent (m * c) := by
  simpa using (map_zpow (MonoidHom.mk' (fun x : Multiplicative ℤ ↦ lowerUnipotent x.toAdd)
    fun x y ↦ lowerUnipotent_add x.toAdd y.toAdd) (.ofAdd c) m).symm

lemma lowerUnipotent_pow (m : ℕ) : lowerUnipotent c ^ m = lowerUnipotent (m * c) :=
  (zpow_natCast _ m).symm.trans (lowerUnipotent_zpow c m)

end Matrix.SpecialLinearGroup

@[deprecated (since := "2026-12-30")]
protected alias SymplecticGroup.lowerUnipotent_zero := SpecialLinearGroup.lowerUnipotent_zero
