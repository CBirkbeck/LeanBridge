import TauCeti.Analysis.Complex.RealIdentity
import TauCeti.Analysis.Matrix.SingularValues

/-!
# The identity theorem for the unitary group

Two holomorphic functions on the set of invertible complex matrices that agree on the unitary group
`U(l)` agree everywhere, although the real dimension of `U(l)` is only half of that of `GL(l, ℂ)`.
This is the analytic half of Weyl's unitary trick.

For the proof, write an invertible matrix as `A = U D V` with `U` and `V` unitary and `D` diagonal
with entries `exp(aᵢ + bᵢ I)`, where `aᵢ` and `bᵢ` are real. Let `D_t` be the diagonal matrix with
entries `exp((aᵢ t + bᵢ) I)`. If `F` is holomorphic on the invertible matrices, then
`t ↦ F(U D_t V)` is an entire function. For real `t` the matrix `D_t` is unitary. So if two such
functions `F` agree on `U(l)`, the two entire functions agree on the real line, and hence at
`t = -I`, where `U D_t V = A`.

## Main results

* `DifferentiableOn.eqOn_of_forall_unitary`: two holomorphic functions on the invertible matrices
  that agree on the unitary group agree.

## References

* H. Weyl, *The Classical Groups*, Princeton University Press, 1939, Chapter VIII, §11.
-/

open Complex Matrix Set

variable {l E : Type*} [Fintype l] [DecidableEq l] [NormedAddCommGroup E] [NormedSpace ℂ E]
  {F G : (l → l → ℂ) → E}

/-- **The identity theorem for the unitary group**: two holomorphic functions on the invertible
complex matrices that agree on the unitary matrices agree. -/
lemma DifferentiableOn.eqOn_of_forall_unitary (hF : DifferentiableOn ℂ F {A | (of A).det ≠ 0})
    (hG : DifferentiableOn ℂ G {A | (of A).det ≠ 0})
    (h : ∀ u : unitaryGroup l ℂ, F u.val = G u.val) : EqOn F G {A | (of A).det ≠ 0} := by
  intro A hA
  rcases exists_unitary_mul_diagonal_mul_unitary_of_fintype (of A) with ⟨d, U, V, hUV⟩
  have hd (i : l) : d i ≠ 0 := fun hi ↦ hA <| by
    simp [hUV, Finset.prod_eq_zero (Finset.mem_univ i) hi]
  let z (t : ℂ) (i : l) : ℂ := cexp (((d i).log.re * t + (d i).log.im) * I)
  let B (t : ℂ) : Matrix l l ℂ := U * diagonal (z t) * V
  have hB (t : ℂ) : (B t).det ≠ 0 := by
    simp [B, z, (UnitaryGroup.det_isUnit U).ne_zero, (UnitaryGroup.det_isUnit V).ne_zero,
      Finset.prod_ne_zero_iff]
  have hB' : Differentiable ℂ fun t ↦ (fun i j ↦ B t i j : l → l → ℂ) := by
    simp only [B, Matrix.mul_apply, ↓mul_diagonal]
    fun_prop
  have hz (t : ℝ) (i : l) : z t i ∈ unitary ℂ := by
    simp [z, Unitary.mem_iff_star_mul_self, conj_mul', norm_exp]
  have hU (t : ℝ) : B t ∈ unitaryGroup l ℂ :=
    mul_mem (mul_mem U.2 <| diagonal_mem_unitary.mpr <| Pi.mem_unitary_iff.mpr <| hz t) V.2
  have hFG : (fun t ↦ F (B t)) = fun t ↦ G (B t) :=
    (differentiableOn_univ.mp <| hF.comp hB'.differentiableOn fun t _ ↦ hB t).eq_of_ofReal_eq
      (differentiableOn_univ.mp <| hG.comp hB'.differentiableOn fun t _ ↦ hB t) fun t ↦ h ⟨_, hU t⟩
  have hA' : B (-I) = of A := by
    simp [B, z, add_mul, mul_assoc, hd, exp_log, hUV]
  exact (congrArg F hA').symm.trans <| (congrFun hFG (-I)).trans <| congrArg G hA'
