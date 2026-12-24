import TauCeti.NumberTheory.QuadraticForm.Global.AnisotropicPlaces
import TauCeti.NumberTheory.QuadraticForm.Global.HigherRank
import TauCeti.NumberTheory.QuadraticForm.Global.Isotropy
import TauCeti.NumberTheory.QuadraticForm.Global.LowRank
import TauCeti.NumberTheory.QuadraticForm.Global.Quaternary
import TauCeti.NumberTheory.QuadraticForm.Global.Signature
import TauCeti.NumberTheory.QuadraticForm.Global.Ternary.Basic

/-!
# Meyer's theorem

A quadratic form over a number field `K` is isotropic exactly when it is isotropic at every finite
and every real place of `K` (the **Hasse–Minkowski theorem**, Tau Ceti's
`QuadraticForm.not_anisotropic_iff_isLocallyIsotropic`).

A form of rank at least five is isotropic at every finite place, so the theorem leaves only the real
places: a quadratic form over `K` in at least five variables that is indefinite at every real place
is isotropic. Over `ℚ` this is **Meyer's theorem**: an indefinite quadratic form over `ℚ` in at
least five variables is isotropic. Indefinite means that both indices of inertia are positive; at
the real place of `ℚ` they are the indices of the real form.

## Main results

* `QuadraticForm.realSignature_eq_sigPos_sigNeg`: the signature of a rational form at the real
  place of `ℚ` is its pair of indices of inertia.
* `QuadraticForm.not_anisotropic_of_forall_realIndex_pos`: a quadratic form over a number field in
  at least five variables that is indefinite at every real place is isotropic.
* `QuadraticForm.not_anisotropic_of_sigPos_pos_of_sigNeg_pos`: Meyer's theorem.

## References

* J.-P. Serre, *A Course in Arithmetic*, Chapter IV, §3.2, Theorem 8 and Corollary 2.
* O. T. O'Meara, *Introduction to Quadratic Forms*, 66:1.
-/

open Module NumberField QuadraticMap TauCeti

namespace QuadraticForm

variable {V : Type*} [AddCommGroup V]

/-- **The real signature of a rational form.** At the real place of `ℚ` the positive and negative
indices of a quadratic form over `ℚ` are its indices of inertia over `ℚ`. -/
lemma realSignature_eq_sigPos_sigNeg [Module ℚ V] [FiniteDimensional ℚ V] (Q : QuadraticForm ℚ V)
    (w : {w : InfinitePlace ℚ // w.IsReal}) : Q.realSignature w = (sigPos Q, sigNeg Q) := by
  rcases Q.equivalent_weightedSumSquares with ⟨a, ha⟩
  rw [ha.realSignature_eq w, Prod.ext_iff, realSignature_fst, realSignature_snd,
    realPositiveIndex_weightedSumSquares, realNegativeIndex_weightedSumSquares,
    sigPos_of_equiv_weightedSumSquares ha, sigNeg_of_equiv_weightedSumSquares ha]
  simp

/-- **Meyer's theorem over a number field**: a quadratic form in at least five variables that is
indefinite at every real place is isotropic. -/
lemma not_anisotropic_of_forall_realIndex_pos {K : Type*} [Field K] [NumberField K] [Module K V]
    {Q : QuadraticForm K V} (hV : 5 ≤ finrank K V)
    (hQ : ∀ w, 0 < Q.realPositiveIndex w ∧ 0 < Q.realNegativeIndex w) : ¬Q.Anisotropic := by
  have : FiniteDimensional K V := finite_of_finrank_pos (by omega)
  let : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
  intro hA
  refine not_anisotropic_of_isLocallyIsotropic ((isLocallyIsotropic_iff Q).mpr
    ⟨Q.not_anisotropic_atFinitePlace_of_five_le_finrank hV, fun w hw ↦ ?_⟩) hA
  rw [anisotropic_atRealPlace_iff_realNegativeIndex_eq_zero_or_realPositiveIndex_eq_zero
    hA.nondegenerate] at hw
  exact hw.elim (hQ w).2.ne' (hQ w).1.ne'

/-- **Meyer's theorem.** An indefinite quadratic form over `ℚ` in at least five variables, that is
one with positive and negative indices of inertia both nonzero, is isotropic. -/
lemma not_anisotropic_of_sigPos_pos_of_sigNeg_pos [Module ℚ V] (Q : QuadraticForm ℚ V)
    (hV : 5 ≤ finrank ℚ V) (hpos : 0 < sigPos Q) (hneg : 0 < sigNeg Q) : ¬Q.Anisotropic := by
  have : FiniteDimensional ℚ V := Module.finite_of_finrank_pos (by omega)
  refine not_anisotropic_of_forall_realIndex_pos hV fun w ↦ ?_
  rw [← realSignature_fst, ← realSignature_snd, realSignature_eq_sigPos_sigNeg]
  exact ⟨hpos, hneg⟩

end QuadraticForm
