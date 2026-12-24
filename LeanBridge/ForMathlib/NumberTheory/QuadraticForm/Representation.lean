import LeanBridge.ForMathlib.NumberTheory.QuadraticForm.HasseMinkowski

/-!
# Representation of quadratic forms in codimension at least three

A nondegenerate quadratic form `Q` over a number field `K` is represented by a nondegenerate form
`R` in at least three more variables, that is, embeds in it isometrically, exactly when at every
real place of `K` the indices of inertia of `Q` are at most those of `R`. The finite places impose
no condition. Over `ℚ` this says that the positive and the negative index of inertia of `Q` are at
most those of `R`. In particular every positive definite form over `ℚ` is represented by every
positive definite form in at least three more variables, such as a sum of squares.

The proof is by induction on the number of variables of `Q`. Let `a` be a nonzero value of `Q`, so
that `Q = ⟨a⟩ ⊥ P`. At every real place the indices of inertia of `⟨a⟩` are at most those of `R`, so
`R ⊥ ⟨-a⟩` is indefinite there. As it has at least five variables, it is isotropic by the
Hasse–Minkowski theorem, so `a` is a value of `R` as well and `R = ⟨a⟩ ⊥ S`. The indices of inertia
of `⟨a⟩` cancel, and `P` is represented by `S` by induction.

## Main results

* `QuadraticMap.IsRepresentedBy.realSignature_le`: if a quadratic form over a number field is
  represented by another, then its indices of inertia are at most those of the other form at every
  real place.
* `QuadraticForm.isRepresentedBy_iff_forall_realSignature_le`: representation in codimension at
  least three over a number field.
* `QuadraticForm.isRepresentedBy_iff_sigPos_le_and_sigNeg_le`: the same over `ℚ`.
* `QuadraticForm.isRepresentedBy_of_posDef`: a positive definite form over `ℚ` is represented by
  every positive definite form in at least three more variables.

## References

* O. T. O'Meara, *Introduction to Quadratic Forms*, §66.
* J. H. Conway and N. J. A. Sloane, *Low-dimensional lattices. V. Integral coordinates for integral
  lattices*, Proc. Roy. Soc. London Ser. A 426 (1989), 211--232.
-/

open Module NumberField QuadraticForm QuadraticMap

variable {K V W : Type*} [Field K] [NumberField K] [AddCommGroup V] [Module K V] [AddCommGroup W]
  [Module K W] {Q : QuadraticForm K V} {R : QuadraticForm K W}

namespace QuadraticMap

/-- **If a form is represented by another, then its indices of inertia are at most those of the
other form at every real place**: there it is equivalent to the restriction of the other form to a
subspace. -/
lemma IsRepresentedBy.realSignature_le [FiniteDimensional K W] (h : Q.IsRepresentedBy R)
    (w : {w : InfinitePlace K // w.IsReal}) : Q.realSignature w ≤ R.realSignature w := by
  rcases (LocallyRepresents.of_isRepresentedBy h).2 w with ⟨f, hf⟩
  exact ⟨(f.equivalent_restrict_range hf).sigPos_eq.trans_le <| sigPos_restrict_le _ _,
    (f.equivalent_restrict_range hf).sigNeg_eq.trans_le <| sigNeg_restrict_le _ _⟩

end QuadraticMap

namespace QuadraticForm

/-- **A nondegenerate form over a number field is represented by a nondegenerate form in at least
three more variables that has at least its indices of inertia at every real place.** -/
lemma isRepresentedBy_of_forall_realSignature_le [FiniteDimensional K V] (hQ : Q.Nondegenerate)
    (hR : R.Nondegenerate) (hVW : finrank K V + 3 ≤ finrank K W)
    (h : ∀ w, Q.realSignature w ≤ R.realSignature w) : Q.IsRepresentedBy R := by
  let : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
  induction hn : finrank K V generalizing V W with
  | zero =>
    have : Subsingleton V := finrank_zero_iff.mp hn
    exact (isRepresentedBy_iff Q R).mpr
      ⟨0, Function.injective_of_subsingleton _, fun x ↦ by simp [Subsingleton.elim x 0]⟩
  | succ n ih =>
    have : FiniteDimensional K W := finite_of_finrank_pos (by omega)
    have : Nontrivial V := nontrivial_of_finrank_eq_succ hn
    rcases hQ.exists_isUnit with ⟨x, hx⟩
    let L : QuadraticForm K K := Q x • QuadraticMap.sq
    have hL : L.Nondegenerate := nondegenerate_smul_sq hx.ne_zero
    have hLQ : L.IsRepresentedBy Q := (isRepresentedBy_smul_sq_iff Q hx.ne_zero).mpr ⟨x, rfl⟩
    have hLR : L.IsRepresentedBy R := by
      refine (isRepresentedBy_smul_sq_iff R hx.ne_zero).mpr <|
        (mem_unitValueSet_iff_not_anisotropic_prod R hR hx.unit).mpr <|
        not_anisotropic_of_forall_realIndex_pos ?_ fun w ↦ ?_
      · rw [finrank_prod, finrank_self]
        omega
      · have hneg : (-(hx.unit : K)) • (QuadraticMap.sq : QuadraticForm K K) = -L := by
          ext
          simp [L]
        have h1 : L.realPositiveIndex w + L.realNegativeIndex w = 1 :=
          (realPositiveIndex_add_realNegativeIndex_eq_finrank hL w).trans <| finrank_self K
        have hle : L.realSignature w ≤ R.realSignature w := (hLQ.realSignature_le w).trans <| h w
        rw [hneg, realPositiveIndex_prod, realPositiveIndex_neg, realNegativeIndex_prod,
          realNegativeIndex_neg]
        simp [Prod.le_def] at hle
        omega
    rcases hLQ.exists_equivalent_prod hL hQ with ⟨P, hP, hQP⟩
    rcases hLR.exists_equivalent_prod hL hR with ⟨S, hS, hRS⟩
    have hPV : finrank K V = 1 + finrank K P := by
      rw [hQP.some.toLinearEquiv.finrank_eq, finrank_prod, finrank_self]
    have hSW : finrank K W = 1 + finrank K S := by
      rw [hRS.some.toLinearEquiv.finrank_eq, finrank_prod, finrank_self]
    refine (hQP.isRepresentedBy_congr hRS).mpr <| (IsRepresentedBy.refl L).prod <| ih hP hS
      (by omega) (fun w ↦ ?_) (by omega)
    simpa [hQP.realSignature_eq, hRS.realSignature_eq, Prod.le_def] using h w

/-- **A nondegenerate form over a number field is represented by a nondegenerate form in at least
three more variables exactly when its indices of inertia are at most those of the other form at
every real place.** -/
lemma isRepresentedBy_iff_forall_realSignature_le [FiniteDimensional K V] (hQ : Q.Nondegenerate)
    (hR : R.Nondegenerate) (hVW : finrank K V + 3 ≤ finrank K W) :
    Q.IsRepresentedBy R ↔ ∀ w, Q.realSignature w ≤ R.realSignature w := by
  have : FiniteDimensional K W := finite_of_finrank_pos (by omega)
  exact ⟨IsRepresentedBy.realSignature_le, isRepresentedBy_of_forall_realSignature_le hQ hR hVW⟩

/-- **A nondegenerate form over `ℚ` is represented by a nondegenerate form in at least three more
variables exactly when its indices of inertia are at most those of the other form.** -/
lemma isRepresentedBy_iff_sigPos_le_and_sigNeg_le [Module ℚ V] [Module ℚ W] [FiniteDimensional ℚ V]
    {q : QuadraticForm ℚ V} {r : QuadraticForm ℚ W} (hq : q.Nondegenerate) (hr : r.Nondegenerate)
    (hVW : finrank ℚ V + 3 ≤ finrank ℚ W) :
    q.IsRepresentedBy r ↔ sigPos q ≤ sigPos r ∧ sigNeg q ≤ sigNeg r := by
  have : FiniteDimensional ℚ W := finite_of_finrank_pos (by omega)
  have : Nonempty {w : InfinitePlace ℚ // w.IsReal} := ⟨_, Rat.isReal_infinitePlace⟩
  simp [isRepresentedBy_iff_forall_realSignature_le hq hr hVW, realSignature_eq_sigPos_sigNeg]

/-- **A positive definite form over `ℚ` is represented by every positive definite form in at least
three more variables**, such as a sum of `n + 3` squares if it has `n` variables. -/
lemma isRepresentedBy_of_posDef [Module ℚ V] [Module ℚ W] [FiniteDimensional ℚ V]
    {q : QuadraticForm ℚ V} {r : QuadraticForm ℚ W} (hq : q.PosDef) (hr : r.PosDef)
    (hVW : finrank ℚ V + 3 ≤ finrank ℚ W) : q.IsRepresentedBy r := by
  have : FiniteDimensional ℚ W := finite_of_finrank_pos (by omega)
  rw [isRepresentedBy_iff_sigPos_le_and_sigNeg_le hq.anisotropic.nondegenerate
    hr.anisotropic.nondegenerate hVW, sigPos_eq_finrank_of_posDef hq,
    sigPos_eq_finrank_of_posDef hr, sigNeg_eq_zero_of_posDef hq]
  omega

end QuadraticForm
