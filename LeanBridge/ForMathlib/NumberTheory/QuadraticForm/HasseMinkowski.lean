import TauCeti.NumberTheory.QuadraticForm.Global.AnisotropicPlaces
import TauCeti.NumberTheory.QuadraticForm.Global.HigherRank
import TauCeti.NumberTheory.QuadraticForm.Global.LowRank
import TauCeti.NumberTheory.QuadraticForm.Global.Quaternary
import TauCeti.NumberTheory.QuadraticForm.Global.Signature
import TauCeti.NumberTheory.QuadraticForm.Global.Ternary.Basic

/-!
# The Hasse–Minkowski theorem and Meyer's theorem

A quadratic form over a number field `K` is isotropic exactly when it is isotropic at every finite
and every real place of `K` (the **Hasse–Minkowski theorem**). Tau Ceti proves the cases of rank at
most two, three and four, and the induction step from rank `n - 1` to rank `n ≥ 5` for diagonal
forms; this file assembles them by strong induction on the rank of a diagonal presentation.

Over `ℚ` a form of rank at least five is isotropic at every prime, so the theorem leaves only the
real place: an indefinite quadratic form over `ℚ` in at least five variables is isotropic
(**Meyer's theorem**). Indefinite means that both indices of inertia are positive; at the real
place of `ℚ` they are the indices of the real form.

## Main results

* `QuadraticForm.not_anisotropic_iff_isLocallyIsotropic`: the Hasse–Minkowski theorem for isotropy
  over a number field, in every rank.
* `QuadraticForm.realSignature_eq_sigPos_sigNeg`: the signature of a rational form at the real
  place of `ℚ` is its pair of indices of inertia.
* `QuadraticForm.not_anisotropic_of_sigPos_pos_of_sigNeg_pos`: Meyer's theorem.

## References

* J.-P. Serre, *A Course in Arithmetic*, Chapter IV, §3.2, Theorem 8 and Corollary 2.
* O. T. O'Meara, *Introduction to Quadratic Forms*, 66:1.
-/

open Module NumberField QuadraticMap TauCeti

namespace QuadraticForm

variable {K V : Type*} [Field K] [NumberField K] [AddCommGroup V]

private lemma not_anisotropic_presentedForm_of_isLocallyIsotropic (n : ℕ)
    (p : RegularFormPresentation K) (hp : p.1 = n) (hloc : (presentedForm p).IsLocallyIsotropic) :
    ¬(presentedForm p).Anisotropic := by
  induction n using Nat.strong_induction_on generalizing p with
  | _ n ih =>
    have hrank : finrank K (Fin p.1 → K) = n := by rw [finrank_fin_fun, hp]
    rcases le_or_gt n 2 with h2 | h2
    · exact (not_anisotropic_iff_isLocallyIsotropic_of_finrank_le_two _ (by omega)).mpr hloc
    rcases (by omega : n = 3 ∨ n = 4 ∨ 5 ≤ n) with rfl | rfl | h5
    · exact not_anisotropic_of_isLocallyIsotropic_ternary hrank hloc
    · exact not_anisotropic_of_isLocallyIsotropic_quaternary hrank hloc
    · let : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
      exact not_anisotropic_of_isLocallyIsotropic_of_five_le_finrank (nondegenerate_presentedForm p)
        (by omega) hloc fun p' hp' hloc' ↦ ih p'.1 (by omega) p' rfl hloc'

open QuadraticMap in
/-- **The Hasse–Minkowski theorem.** A quadratic form on a finite-dimensional space over a number
field `K` is isotropic over `K` exactly when it is isotropic at every finite and every real place
of `K`. -/
lemma not_anisotropic_iff_isLocallyIsotropic [Module K V] [FiniteDimensional K V]
    (Q : QuadraticForm K V) : ¬Q.Anisotropic ↔ Q.IsLocallyIsotropic := by
  refine ⟨Q.isLocallyIsotropic_of_not_anisotropic, fun hloc hA ↦ ?_⟩
  let : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
  rcases exists_presentedForm_equivalent Q hA.nondegenerate with ⟨p, hp⟩
  exact not_anisotropic_presentedForm_of_isLocallyIsotropic p.1 p rfl
    ((Equivalent.isLocallyIsotropic_iff hp).mp hloc) (hp.anisotropic_iff.mp hA)

/-- **The real signature of a rational form.** At the real place of `ℚ` the positive and negative
indices of a quadratic form over `ℚ` are its indices of inertia over `ℚ`. -/
lemma realSignature_eq_sigPos_sigNeg [Module ℚ V] [FiniteDimensional ℚ V] (Q : QuadraticForm ℚ V)
    (w : {w : InfinitePlace ℚ // w.IsReal}) : Q.realSignature w = (sigPos Q, sigNeg Q) := by
  rcases Q.equivalent_weightedSumSquares with ⟨a, ha⟩
  rw [ha.realSignature_eq w, Prod.ext_iff, realSignature_fst, realSignature_snd,
    realPositiveIndex_weightedSumSquares, realNegativeIndex_weightedSumSquares,
    sigPos_of_equiv_weightedSumSquares ha, sigNeg_of_equiv_weightedSumSquares ha]
  simp

/-- **Meyer's theorem.** An indefinite quadratic form over `ℚ` in at least five variables, that is
one with positive and negative indices of inertia both nonzero, is isotropic. -/
lemma not_anisotropic_of_sigPos_pos_of_sigNeg_pos [Module ℚ V] (Q : QuadraticForm ℚ V)
    (hV : 5 ≤ finrank ℚ V) (hpos : 0 < sigPos Q) (hneg : 0 < sigNeg Q) : ¬Q.Anisotropic := by
  have : FiniteDimensional ℚ V := Module.finite_of_finrank_pos (by omega)
  intro hA
  refine (not_anisotropic_iff_isLocallyIsotropic Q).mpr ((isLocallyIsotropic_iff Q).mpr
    ⟨Q.not_anisotropic_atFinitePlace_of_five_le_finrank hV, fun w hw ↦ ?_⟩) hA
  rw [anisotropic_atRealPlace_iff_realNegativeIndex_eq_zero_or_realPositiveIndex_eq_zero
    hA.nondegenerate, ← realSignature_snd, ← realSignature_fst,
    realSignature_eq_sigPos_sigNeg] at hw
  omega

end QuadraticForm
