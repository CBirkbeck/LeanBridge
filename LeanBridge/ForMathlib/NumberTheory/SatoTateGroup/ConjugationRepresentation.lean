import LeanBridge.ForMathlib.NumberTheory.SatoTateGroup.IntegerMoments
import TauCeti.LinearAlgebra.Trace.Idempotent
import TauCeti.RepresentationTheory.Compact.Intertwiner.Dimension
import TauCeti.RepresentationTheory.Compact.Semisimple
import TauCeti.RepresentationTheory.Intertwining

/-!
# The conjugation representation and the fourth moment of a compact matrix group

A matrix representation `ρ : K → GL_ι(ℂ)` of a group `K` makes `K` act on the matrices `M_ι(ℂ)` by
conjugation, `Y ↦ ρ(g) Y ρ(g)⁻¹` (`ContRepresentation.conjMatrix`). For a compact group `K` and a
continuous `ρ` the character of this action is `tr ρ(g⁻¹) tr ρ(g) = |tr ρ(g)|²`. So, by the
orthogonality of characters, the absolute fourth moment `∫ |tr ρ(g)|⁴` for the Haar probability
measure is the dimension of the algebra of equivariant endomorphisms of `M_ι(ℂ)`.

This file proves the two lower bounds for this dimension that give Larsen's alternative (LMFDB
`st_group.fourth_trace_moment`, proved in `FourthTraceMoment.lean`):

* A semisimple representation that has a chain of `n + 1` subrepresentations has an algebra of
  equivariant endomorphisms of dimension at least `n`: the endomorphisms with values in the members
  of the chain form a strictly increasing chain of subspaces.
* If `ρ` is reducible, with an equivariant idempotent matrix `p ≠ 0, 1` and `q = 1 - p`, then the
  six endomorphisms `Y ↦ pYq`, `qYp`, `tr(pY)p`, `tr(pY)q`, `tr(qY)p`, `tr(qY)q` are linearly
  independent, so that the dimension is at least `6`.

## Main definitions

* `ContRepresentation.conjMatrix`: the representation of a group on matrices by conjugation through
  a matrix representation.
* `ContRepresentation.conjMatrixEquiv`: the same as the representation on the endomorphisms of
  `EuclideanSpace ℂ ι`.

## Main results

* `Representation.length_le_finrank_intertwiningMap`: the length of a chain of subrepresentations of
  a semisimple representation is at most the dimension of its equivariant endomorphisms.
* `ContRepresentation.six_le_finrank_intertwiningMap_conjMatrix`: the bound `6` for a matrix
  representation with a nontrivial equivariant idempotent.
* `ContRepresentation.isIrreducible_ofMatrix_of_finrank_le_five`: a semisimple matrix representation
  of positive degree for which the dimension is at most `5` is irreducible.
* `ContRepresentation.integral_trace_mul_trace_sq`: the absolute fourth moment of a matrix
  representation of a compact group is the dimension of the equivariant endomorphisms of the
  conjugation representation.

## References

* N. M. Katz, *Larsen's alternative, moments, and the monodromy of Lefschetz pencils*, in:
  Contributions to automorphic forms, geometry, and number theory, Johns Hopkins Univ. Press, 2004,
  521–560, Theorem 1.1.6.
-/

open Matrix MeasureTheory Module Representation TauCeti

/-- **The length of a chain of subrepresentations of a semisimple representation is at most the
dimension of its algebra of equivariant endomorphisms.** -/
lemma Representation.length_le_finrank_intertwiningMap {k G W : Type*} [Field k] [Monoid G]
    [AddCommGroup W] [Module k W] [FiniteDimensional k W] {ρ : Representation k G W}
    [ρ.IsSemisimpleRepresentation] (p : LTSeries (Subrepresentation ρ)) :
    p.length ≤ finrank k (IntertwiningMap ρ ρ) := by
  let f : Subrepresentation ρ → Submodule k (IntertwiningMap ρ ρ) := fun S ↦
    { carrier := {φ | ∀ x, φ x ∈ S.toSubmodule}
      add_mem' := fun h₁ h₂ x ↦ S.toSubmodule.add_mem (h₁ x) (h₂ x)
      zero_mem' := fun _ ↦ S.toSubmodule.zero_mem
      smul_mem' := fun c _ h x ↦ S.toSubmodule.smul_mem c (h x) }
  have hf : StrictMono f := fun S T hST ↦ by
    refine lt_of_le_of_ne (fun _ h x ↦ hST.le (h x)) fun h ↦ hST.not_ge fun x hx ↦ ?_
    rcases T.exists_equivariant_projection with ⟨P, hP, hP'⟩
    let φ : IntertwiningMap ρ ρ := ⟨T.toSubmodule.subtype ∘ₗ P, fun g ↦ LinearMap.ext (hP' g)⟩
    have h₁ : φ ∈ f S := h ▸ fun y ↦ (P y).2
    have h₂ : φ x = x := congrArg Subtype.val (hP ⟨x, hx⟩)
    exact h₂ ▸ h₁ x
  let q : LTSeries ℕ := p.map _ (Submodule.finrank_strictMono.comp hf)
  exact (Nat.le_add_left _ _).trans <| q.head_add_length_le_nat.trans (Submodule.finrank_le _)

lemma Matrix.exists_mul_mul_ne_zero {ι R : Type*} [Fintype ι] [Semiring R] [NoZeroDivisors R]
    {p q : Matrix ι ι R} (hp : p ≠ 0) (hq : q ≠ 0) : ∃ Y, p * Y * q ≠ 0 := by
  classical
  contrapose! hq
  rcases Function.ne_iff.mp hp with ⟨i, hi⟩
  rcases Function.ne_iff.mp hi with ⟨j, hij⟩
  refine Matrix.ext fun k l ↦ (mul_eq_zero.mp ?_).resolve_left hij
  simpa [mul_vecMulVec, vecMulVec_mul, vecMulVec_apply] using
    congrFun₂ (hq (vecMulVec (Pi.single j 1) (Pi.single k 1))) i l

namespace ContRepresentation

variable {K ι : Type*} [Group K] [Fintype ι] [DecidableEq ι] (ρ : K →* Matrix ι ι ℂ)

/-- The representation of a group `K` on the matrices `M_ι(ℂ)` by **conjugation** through a matrix
representation `ρ`: `g` acts by `Y ↦ ρ(g) Y ρ(g)⁻¹`. -/
noncomputable def conjMatrix : Representation ℂ K (Matrix ι ι ℂ) where
  toFun g := LinearMap.mulLeftRight ℂ (ρ g, ρ g⁻¹)
  map_one' := by
    ext
    simp
  map_mul' g h := by
    ext
    simp [Matrix.mul_assoc]

lemma conjMatrix_apply (g : K) (Y : Matrix ι ι ℂ) : conjMatrix ρ g Y = ρ g * Y * ρ g⁻¹ :=
  rfl

/-- The representation on the matrices `M_ι(ℂ)` by conjugation is equivalent to the representation
on the endomorphisms of `EuclideanSpace ℂ ι`. -/
noncomputable def conjMatrixEquiv :
    (conjMatrix ρ).Equiv (linHom (ofMatrix ρ) (ofMatrix ρ)).toRepresentation :=
  .mk toEuclideanCLM.toLinearEquiv fun g ↦ LinearMap.ext fun Y ↦ by
    let e : Matrix ι ι ℂ ≃⋆ₐ[ℂ] (EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) := toEuclideanCLM
    have h : e (ρ g * Y * ρ g⁻¹) = e (ρ g) * (e Y * e (ρ g⁻¹)) := by
      rw [map_mul, map_mul, mul_assoc]
    exact h

variable {ρ}

/-- **The conjugation representation of a reducible matrix representation has at least six linearly
independent equivariant endomorphisms**: for an equivariant idempotent matrix `p ≠ 0, 1` and
`q = 1 - p`, the maps `Y ↦ pYq`, `qYp`, `tr(pY)p`, `tr(pY)q`, `tr(qY)p` and `tr(qY)q`. -/
lemma six_le_finrank_intertwiningMap_conjMatrix {p : Matrix ι ι ℂ} (hp : IsIdempotentElem p)
    (h₀ : p ≠ 0) (h₁ : p ≠ 1) (h : ∀ g, Commute (ρ g) p) :
    6 ≤ finrank ℂ (IntertwiningMap (conjMatrix ρ) (conjMatrix ρ)) := by
  let q : Matrix ι ι ℂ := 1 - p
  have hq (g : K) : Commute (ρ g) q := (Commute.one_right _).sub_right (h g)
  have h₂ : q * q = q := hp.one_sub
  have h₃ : p * q = 0 := hp.mul_one_sub_self
  have h₄ : q * p = 0 := hp.one_sub_mul_self
  have h₅ : q ≠ 0 := sub_ne_zero.mpr h₁.symm
  let S {a b : Matrix ι ι ℂ} (ha : ∀ g, Commute (ρ g) a) (hb : ∀ g, Commute (ρ g) b) :
      IntertwiningMap (conjMatrix ρ) (conjMatrix ρ) :=
    ⟨LinearMap.mulLeftRight ℂ (a, b), fun g ↦ LinearMap.ext fun Y ↦ by
      have h₆ : a * (ρ g * Y * ρ g⁻¹) * b = ρ g * (a * Y * b) * ρ g⁻¹ := by
        simp only [← Matrix.mul_assoc, (ha g).eq]
        simp [Matrix.mul_assoc, (hb g⁻¹).eq]
      exact h₆⟩
  let T {a b : Matrix ι ι ℂ} (ha : ∀ g, Commute (ρ g) a) (hb : ∀ g, Commute (ρ g) b) :
      IntertwiningMap (conjMatrix ρ) (conjMatrix ρ) :=
    ⟨((traceLinearMap ι ℂ ℂ).comp (LinearMap.mulLeft ℂ a)).smulRight b, fun g ↦
      LinearMap.ext fun Y ↦ by
        have h₆ : ρ g * ρ g⁻¹ = 1 := by
          rw [← map_mul, mul_inv_cancel, map_one]
        have h₇ : a * (ρ g * Y * ρ g⁻¹) = ρ g * (a * Y) * ρ g⁻¹ := by
          simp [← Matrix.mul_assoc, (ha g).eq]
        have h₈ : (a * (ρ g * Y * ρ g⁻¹)).trace • b = ρ g * ((a * Y).trace • b) * ρ g⁻¹ := by
          rw [h₇, trace_mul_comm, ← Matrix.mul_assoc, mul_eq_one_comm.mp h₆, Matrix.one_mul,
            Matrix.mul_smul, (hb g).eq, Matrix.smul_mul, Matrix.mul_assoc, h₆, Matrix.mul_one]
        exact h₈⟩
  let F : Fin 6 → IntertwiningMap (conjMatrix ρ) (conjMatrix ρ) :=
    ![S h hq, S hq h, T h h, T h hq, T hq h, T hq hq]
  have hF : LinearIndependent ℂ F := by
    refine Fintype.linearIndependent_iff.mpr fun c hc ↦ ?_
    have h₆ (Y : Matrix ι ι ℂ) : c 0 • (p * Y * q) + c 1 • (q * Y * p) + c 2 • (p * Y).trace • p +
        c 3 • (p * Y).trace • q + c 4 • (q * Y).trace • p + c 5 • (q * Y).trace • q = 0 := by
      have h₇ : (∑ i, c i • F i) Y = 0 := by
        rw [hc]
        rfl
      rw [Fin.sum_univ_six] at h₇
      exact h₇
    have h₇ {x y : ℂ} (hxy : x • p + y • q = 0) : x = 0 ∧ y = 0 := by
      have h₈ : x • p = 0 := by
        simpa [Matrix.mul_add, hp.eq, h₃] using congrArg (p * ·) hxy
      have h₉ : y • q = 0 := by
        simpa [Matrix.mul_add, h₂, h₄] using congrArg (q * ·) hxy
      exact ⟨(smul_eq_zero.mp h₈).resolve_right h₀, (smul_eq_zero.mp h₉).resolve_right h₅⟩
    have h₈ : p.trace ≠ 0 := hp.trace_eq_zero_iff.not.mpr h₀
    have h₉ : q.trace ≠ 0 := hp.one_sub.trace_eq_zero_iff.not.mpr h₅
    have h₁₀ : (c 2 * p.trace) • p + (c 3 * p.trace) • q = 0 := by
      simpa [hp.eq, h₃, h₄, smul_smul] using h₆ p
    have h₁₁ : (c 4 * q.trace) • p + (c 5 * q.trace) • q = 0 := by
      simpa [h₂, h₃, h₄, smul_smul] using h₆ q
    have h₁₂ : c 2 = 0 ∧ c 3 = 0 := by
      simpa [h₈] using h₇ h₁₀
    have h₁₃ : c 4 = 0 ∧ c 5 = 0 := by
      simpa [h₉] using h₇ h₁₁
    have h₁₄ : c 0 = 0 := by
      rcases exists_mul_mul_ne_zero h₀ h₅ with ⟨Y, hY⟩
      have h₁₅ : c 0 • (p * Y * q) = 0 := by
        simpa [h₁₂, h₁₃, Matrix.mul_add, ← Matrix.mul_assoc, hp.eq, h₃] using
          congrArg (p * ·) (h₆ Y)
      exact (smul_eq_zero.mp h₁₅).resolve_right hY
    have h₁₅ : c 1 = 0 := by
      rcases exists_mul_mul_ne_zero h₅ h₀ with ⟨Y, hY⟩
      have h₁₆ : c 1 • (q * Y * p) = 0 := by
        simpa [h₁₂, h₁₃, h₁₄] using h₆ Y
      exact (smul_eq_zero.mp h₁₆).resolve_right hY
    simp [Fin.forall_fin_succ, h₁₂, h₁₃, h₁₄, h₁₅]
  simpa using hF.fintype_card_le_finrank

/-- **Larsen's bound**: a semisimple matrix representation of positive degree is irreducible if the
space of equivariant endomorphisms of its conjugation representation has dimension at most `5`. -/
lemma isIrreducible_ofMatrix_of_finrank_le_five [Nonempty ι]
    [(ofMatrix ρ).toRepresentation.IsSemisimpleRepresentation]
    (h : finrank ℂ (IntertwiningMap (conjMatrix ρ) (conjMatrix ρ)) ≤ 5) :
    (ofMatrix ρ).toRepresentation.IsIrreducible := by
  refine ⟨fun S ↦ ?_⟩
  by_contra! hS
  rcases S.exists_equivariant_projection with ⟨P, hP, hP'⟩
  let e : Matrix ι ι ℂ ≃⋆ₐ[ℂ] (EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) := toEuclideanCLM
  let φ : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι :=
    LinearMap.toContinuousLinearMap (S.toSubmodule.subtype ∘ₗ P)
  have h₁ (x : EuclideanSpace ℂ ι) : φ x ∈ S.toSubmodule := (P x).2
  have h₂ {x : EuclideanSpace ℂ ι} (hx : x ∈ S.toSubmodule) : φ x = x :=
    congrArg Subtype.val (hP ⟨x, hx⟩)
  have h₃ : IsIdempotentElem φ := ContinuousLinearMap.ext fun x ↦ h₂ (h₁ x)
  refine (six_le_finrank_intertwiningMap_conjMatrix (h₃.map e.symm) (fun h₄ ↦ hS.1 ?_)
    (fun h₄ ↦ hS.2 ?_) fun g ↦ ?_).not_gt (Nat.lt_succ_of_le h)
  · refine eq_bot_iff.mpr fun x hx ↦ (Submodule.mem_bot ℂ).mpr ?_
    rw [← h₂ hx, (map_eq_zero_iff e.symm e.symm.injective).mp h₄]
    rfl
  · refine eq_top_iff.mpr fun x _ ↦ ?_
    have h₅ : φ x = x := by
      rw [(map_eq_one_iff e.symm e.symm.injective).mp h₄]
      rfl
    exact h₅ ▸ h₁ x
  · have h₄ : Commute (e (ρ g)) φ := ContinuousLinearMap.ext fun w ↦ (hP' g w).symm
    simpa using h₄.map e.symm

variable [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]

lemma isSemisimpleRepresentation_conjMatrix (hρ : Continuous ρ) :
    (conjMatrix ρ).IsSemisimpleRepresentation :=
  Representation.isSemisimpleRepresentation_of_continuous _ fun f _ ↦
    f.continuous_of_finiteDimensional.comp <|
      (hρ.matrix_mul continuous_const).matrix_mul (hρ.comp continuous_inv)

variable [MeasurableSpace K] [BorelSpace K] in
/-- **The absolute fourth moment of a continuous matrix representation of a compact group is the
dimension of the algebra of equivariant endomorphisms of its conjugation representation.** -/
lemma integral_trace_mul_trace_sq (hρ : Continuous ρ) : ∫ g, ((ρ g⁻¹).trace * (ρ g).trace) ^ 2
    ∂haarProb K = finrank ℂ (IntertwiningMap (conjMatrix ρ) (conjMatrix ρ)) := by
  have h₁ : Continuous (linHom (ofMatrix ρ) (ofMatrix ρ)) :=
    continuous_linHom _ _ (continuous_ofMatrix hρ) (continuous_ofMatrix hρ)
  have h₂ (g : K) : character _ h₁ g = (ρ g⁻¹).trace * (ρ g).trace := by
    rw [character_linHom _ _ (continuous_ofMatrix hρ) (continuous_ofMatrix hρ),
      character_ofMatrix hρ, character_ofMatrix hρ]
  have h₃ : ∫ g, ((ρ g⁻¹).trace * (ρ g).trace) ^ 2 ∂haarProb K =
      ∫ g, character _ h₁ g⁻¹ * character _ h₁ g ∂haarProb K := by
    refine integral_congr_ae (.of_forall fun g ↦ ?_)
    simp [h₂]
    ring1
  rw [h₃, integral_character_mul_eq_finrank_contIntertwiningMap, intertwiningMapEquiv.finrank_eq,
    ((conjMatrixEquiv ρ).intertwiningMapCongr (conjMatrixEquiv ρ)).finrank_eq]

end ContRepresentation
