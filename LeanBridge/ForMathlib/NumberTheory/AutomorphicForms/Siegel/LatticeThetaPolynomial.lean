import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Siegel.DegreeTwoTaylor
import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Siegel.LatticeThetaModular

/-!
# The Taylor coefficients of theta series of degree 2 along the diagonal

Let `Q` be a positive definite rational matrix of size `ι` and `P` any polynomial in the entries of
`X ∈ ℤ^{ι × 2}`. The theta series `θ_{Q,P}(Ω) = ∑_X P(X) e^{πi tr(XᵀQXΩ)}` of degree 2
(`SiegelUpperHalfSpace.latticeTheta`) converges absolutely
(`SiegelUpperHalfSpace.summable_latticeTheta`), and with `XᵀQX = (a, b; b, c)` the Gram matrix of
the columns of `X` (`SiegelUpperHalfSpace.columnGram`), its Taylor coefficients along the diagonal,
`θ_{Q,P}(τ, z; z, ω) = ∑ f_i(τ, ω) z^i`, are `f_i(τ, ω) = ∑_X P(X) (2πib)^i / i! e^{πi(aτ + cω)}`.
So `f_i = 0` for odd `i` when `P(x, -y) = P(x, y)`, as `X = (x, y) ↦ (x, -y)` changes the sign of
`b` only.

## Main results

* `SiegelUpperHalfSpace.hasSum_taylorCoeff_latticeTheta`: the series of the Taylor coefficients.
* `SiegelUpperHalfSpace.taylorCoeff_latticeTheta_eq_zero_of_odd`: `f_i = 0` for odd `i` when
  `P(x, -y) = P(x, y)`.

## References

* E. Freitag, *Siegelsche Modulfunktionen*, Grundlehren der mathematischen Wissenschaften 254,
  Springer, 1983.
-/

open Complex Filter Matrix Metric MvPolynomial Real Topology

open scoped Nat UpperHalfPlane

namespace SiegelUpperHalfSpace

variable {ι : Type*} [Fintype ι] {Q : Matrix ι ι ℚ} {N : Matrix ι (Fin 2) ℤ}
    (P : MvPolynomial (ι × Fin 2) ℂ) {i : ℕ} {τ ω : ℍ}

private lemma norm_term_le (hQ : Q.PosDef) {δ : ℝ} {z : ℂ} (hz : ‖z‖ < δ) :
    ‖eval (fun p ↦ (N p.1 p.2 : ℂ)) P * cexp (2 * π * I * columnGram Q N 0 1 * z) *
        cexp (π * I * (columnGram Q N 0 0 * τ + columnGram Q N 1 1 * ω))‖ ≤
      ‖eval (fun p ↦ (N p.1 p.2 : ℂ)) P‖ *
          rexp (-(π * (min τ.im ω.im - δ)) * (columnGram Q N 0 0 + columnGram Q N 1 1)) := by
  have h₀ : 0 ≤ columnGram Q N 0 0 := columnGram_self_nonneg N 0 hQ
  have h₁ : 0 ≤ columnGram Q N 1 1 := columnGram_self_nonneg N 1 hQ
  have h₂ : |2 * columnGram Q N 0 1| ≤ columnGram Q N 0 0 + columnGram Q N 1 1 := by
    refine abs_le_of_sq_le_sq ?_ (by linarith)
    nlinarith [sq_columnGram_le N 0 1 hQ, sq_nonneg (columnGram Q N 0 0 - columnGram Q N 1 1)]
  have h₃ : -(2 * columnGram Q N 0 1 * z.im) ≤ (columnGram Q N 0 0 + columnGram Q N 1 1) * δ := by
    refine (neg_le_abs _).trans ?_
    rw [abs_mul]
    exact mul_le_mul h₂ ((abs_im_le_norm z).trans hz.le) (abs_nonneg _) (by linarith)
  have h₄ : (min τ.im ω.im - δ) * (columnGram Q N 0 0 + columnGram Q N 1 1) ≤
      2 * columnGram Q N 0 1 * z.im + (columnGram Q N 0 0 * τ.im + columnGram Q N 1 1 * ω.im) := by
    nlinarith [mul_le_mul_of_nonneg_left (min_le_left τ.im ω.im) h₀,
      mul_le_mul_of_nonneg_left (min_le_right τ.im ω.im) h₁]
  have he₁ : ‖cexp (2 * π * I * columnGram Q N 0 1 * z)‖ =
      rexp (-(π * (2 * columnGram Q N 0 1 * z.im))) := by
    rw [norm_exp]
    congr 1
    simp
    ring1
  have he₂ : ‖cexp (π * I * (columnGram Q N 0 0 * τ + columnGram Q N 1 1 * ω))‖ =
      rexp (-(π * (columnGram Q N 0 0 * τ.im + columnGram Q N 1 1 * ω.im))) := by
    rw [norm_exp]
    congr 1
    simp
  rw [norm_mul, norm_mul, he₁, he₂, mul_assoc, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
  nlinarith [mul_le_mul_of_nonneg_left h₄ pi_pos.le]

/-- **The Taylor coefficients of `θ_{Q,P}` along the diagonal**: for `XᵀQX = (a, b; b, c)`,
`f_i(τ, ω) = ∑_X P(X) (2πib)^i / i! e^{πi(aτ + cω)}`, the series of the `i`-th derivatives in `z` of
the terms `P(X) e^{2πibz} e^{πi(aτ + cω)}` at `z = 0`. -/
lemma hasSum_taylorCoeff_latticeTheta (hQ : Q.PosDef) : HasSum (fun X : Matrix ι (Fin 2) ℤ ↦
    eval (fun p ↦ (X p.1 p.2 : ℂ)) P * (2 * π * I * columnGram Q X 0 1) ^ i / i ! *
        cexp (π * I * (columnGram Q X 0 0 * τ + columnGram Q X 1 1 * ω)))
          (taylorCoeff (latticeTheta Q P) i τ ω) := by
  rcases exists_between (lt_min τ.im_pos ω.im_pos) with ⟨δ, hδ, h⟩
  have e : (fun z ↦ extend (latticeTheta Q P) !![(τ : ℂ), z; z, ω]) =ᶠ[𝓝 0] fun z ↦
      ∑' X : Matrix ι (Fin 2) ℤ, eval (fun p ↦ (X p.1 p.2 : ℂ)) P *
          cexp (2 * π * I * columnGram Q X 0 1 * z) *
          cexp (π * I * (columnGram Q X 0 0 * τ + columnGram Q X 1 1 * ω)) := by
    filter_upwards [(isOpen_lt (by fun_prop) continuous_const).mem_nhds
      (by simpa using mul_pos τ.im_pos ω.im_pos : (0 : ℂ) ∈ {z : ℂ | z.im ^ 2 < τ.im * ω.im})]
      with z hz
    rw [← ofEntries_val τ z ω τ.im_pos hz, extend_val,
      latticeTheta_eq_tsum P _ hQ.isHermitian.isSymm]
    refine tsum_congr fun _ ↦ ?_
    rw [mul_assoc _ (cexp _), ← Complex.exp_add]
    congr 2
    simp [ofEntries]
    ring1
  rw [taylorCoeff, e.iteratedDeriv_eq]
  refine ((hasSum_iteratedDeriv_of_summable_norm (summable_norm_eval_mul_rexp P hQ
    (mul_pos pi_pos (sub_pos.mpr h))) (fun _ ↦ by fun_prop) isOpen_ball
      (fun _ _ hz ↦ norm_term_le P hQ (mem_ball_zero_iff.mp hz)) i
        (mem_ball_self hδ)).div_const _).congr_fun fun _ ↦ ?_
  simp
  ring1

/-- **The odd Taylor coefficients of `θ_{Q,P}` along the diagonal vanish** when
`P(x, -y) = P(x, y)`: `X = (x, y) ↦ (x, -y)` leaves `P(X)` and the diagonal of `XᵀQX` unchanged
and changes the sign of the off-diagonal entry. -/
lemma taylorCoeff_latticeTheta_eq_zero_of_odd (hQ : Q.PosDef)
    (hP : ∀ t : ι × Fin 2 → ℂ, eval (fun p ↦ (-1) ^ (p.2 : ℕ) * t p) P = eval t P) (hi : Odd i) :
    taylorCoeff (latticeTheta Q P) i τ ω = 0 := by
  let f : Matrix ι (Fin 2) ℤ → Matrix ι (Fin 2) ℤ := fun X ↦ of fun j a ↦ (-1) ^ (a : ℕ) * X j a
  have hf : Function.Involutive f := fun X ↦ by
    ext j a
    simp [f]
  have hG (X : Matrix ι (Fin 2) ℤ) (a b : Fin 2) :
      columnGram Q (f X) a b = (-1) ^ (a : ℕ) * (-1) ^ (b : ℕ) * columnGram Q X a b := by
    simp only [columnGram, Matrix.mul_apply, transpose_apply, map_apply, f, of_apply, Int.cast_mul,
      Int.cast_pow, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
    ring1
  refine self_eq_neg.mp (((hf.toPerm f).hasSum_iff.mpr
    (hasSum_taylorCoeff_latticeTheta P hQ)).unique
      ((hasSum_taylorCoeff_latticeTheta P hQ).neg.congr_fun fun X ↦ ?_))
  have he : eval (fun p ↦ ((f X) p.1 p.2 : ℂ)) P = eval (fun p ↦ (X p.1 p.2 : ℂ)) P := by
    simpa [f] using hP fun p ↦ (X p.1 p.2 : ℂ)
  simp only [Function.comp_apply, hf.coe_toPerm, he, hG]
  simp [hi.neg_pow]
  ring1

end SiegelUpperHalfSpace
