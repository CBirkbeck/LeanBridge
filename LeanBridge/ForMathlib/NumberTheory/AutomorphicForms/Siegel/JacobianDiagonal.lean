import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Siegel.DegreeTwoTaylor
import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Siegel.JacobianDeterminant
import Mathlib.NumberTheory.ModularForms.Derivative

/-!
# The Jacobian of Siegel modular forms of degree 2 along the diagonal

For a function `F` on the Siegel upper half-space of degree `2` let `f_i(τ, ω)` be the coefficient
of `z^i` in `F(τ, z; z, ω)` (`SiegelUpperHalfSpace.taylorCoeff`). At the point `diag(τ, ω)` the
partial derivatives of `F` in the diagonal entries are those of `f_0`, and the `i`-th coefficient of
`∂F/∂z` is `(i + 1) f_{i + 1}`.

Take four holomorphic functions with `f_1 = 0`, for instance Siegel modular forms of even weights on
`Sp(4, ℤ)` (`SiegelUpperHalfSpace.taylorCoeff_eq_zero_of_odd`). Then the column of the `∂F/∂z` in
their Jacobian (`SiegelUpperHalfSpace.jacobianDet`) vanishes on the diagonal, so the Jacobian does,
and its coefficient of `z` is the determinant in which this column is replaced by its derivative
`2 f_2`. It is `2 (2πi)²` times the determinant with the rows `(k f_0, D_τ f_0, f_2, D_ω f_0)` for
the four functions, where `D = (2πi)⁻¹ d/dτ`. For Igusa's cusp form `χ₃₅` this gives the leading
term along the diagonal (`SiegelUpperHalfSpace.Igusa.taylorCoeff_one_chi35`).

## Main results

* `Matrix.hasDerivAt_det_of_column_eq_zero`: the derivative of a determinant at a point where one of
  the columns vanishes.
* `SiegelUpperHalfSpace.taylorCoeff_directionalDeriv`: the Taylor coefficients of `∂F/∂z`.
* `SiegelUpperHalfSpace.directionalDeriv_diagonalPoint_fst`,
  `SiegelUpperHalfSpace.directionalDeriv_diagonalPoint_snd`: the derivatives of `F` in the diagonal
  entries, at the points of the diagonal.
* `SiegelUpperHalfSpace.taylorCoeff_one_det`: the first Taylor coefficient of a determinant one of
  whose columns vanishes on the diagonal.
* `SiegelUpperHalfSpace.taylorCoeff_one_jacobianDet`: the first Taylor coefficient of the Jacobian.
-/

open Complex Derivative Filter Matrix Real Topology UpperHalfPlane

namespace Matrix

/-- **The derivative of a determinant at a point where a column vanishes** is the determinant of the
matrix in which only this column is differentiated. The other columns need only be continuous. -/
lemma hasDerivAt_det_of_column_eq_zero {𝕜 n : Type*} [NontriviallyNormedField 𝕜] [Fintype n]
    [DecidableEq n] {A : 𝕜 → Matrix n n 𝕜} {a : n → 𝕜} {x : 𝕜} (j : n)
    (hA : ∀ i j', j' ≠ j → ContinuousAt (fun z ↦ A z i j') x) (h₀ : ∀ i, A x i j = 0)
    (h : ∀ i, HasDerivAt (fun z ↦ A z i j) (a i) x) :
    HasDerivAt (fun z ↦ (A z).det) ((A x).updateCol j a).det x := by
  have h₁ : slope (fun z ↦ (A z).det) x =
      fun z ↦ ((A z).updateCol j fun i ↦ slope (fun z ↦ A z i j) x z).det := by
    funext z
    have h₂ : (fun i ↦ slope (fun z ↦ A z i j) x z) = (z - x)⁻¹ • fun i ↦ A z i j := by
      funext i
      simp [slope, h₀]
    rw [h₂, det_updateCol_smul, slope, det_eq_zero_of_column_eq_zero j h₀]
    simp
  rw [hasDerivAt_iff_tendsto_slope, h₁]
  refine ((Continuous.matrix_det continuous_id).tendsto _).comp <|
    tendsto_pi_nhds.2 fun i ↦ tendsto_pi_nhds.2 fun j' ↦ ?_
  rcases eq_or_ne j' j with rfl | hj
  · simpa using (h i).tendsto_slope
  · simpa [hj] using (hA i j' hj).tendsto.mono_left nhdsWithin_le_nhds

end Matrix

namespace SiegelUpperHalfSpace

variable {F : SiegelUpperHalfSpace (Fin 2) → ℂ} {τ ω : ℍ} {i : ℕ}
    {f : Fin 4 → SiegelUpperHalfSpace (Fin 2) → ℂ} {k : Fin 4 → ℕ}

/-! ### Derivatives along the diagonal -/

/-- The Taylor coefficients of a multiple. -/
lemma taylorCoeff_const_smul (c : ℂ) : taylorCoeff (c • F) i τ ω = c * taylorCoeff F i τ ω := by
  have h : (fun z : ℂ ↦ extend (c • F) !![(τ : ℂ), z; z, ω]) =
      fun z ↦ c * extend F !![(τ : ℂ), z; z, ω] := by
    funext z
    simp only [extend]
    split_ifs <;> simp
  rw [taylorCoeff, h, iteratedDeriv_const_mul_field, mul_div_assoc, taylorCoeff]

/-- The Taylor coefficients along the diagonal of the zero function vanish. -/
lemma taylorCoeff_zero_left : taylorCoeff (0 : SiegelUpperHalfSpace (Fin 2) → ℂ) i τ ω = 0 := by
  simpa using taylorCoeff_const_smul (F := 0) 0

/-- The coefficient `f_1(τ, ω)` is the derivative of `z ↦ F(τ, z; z, ω)` at `z = 0`. -/
lemma hasDerivAt_extend (hF : IsHolomorphic F) :
    HasDerivAt (fun z ↦ extend F !![(τ : ℂ), z; z, ω]) (taylorCoeff F 1 τ ω) 0 := by
  have h₁ : (fun z ↦ extend F !![(τ : ℂ), z; z, ω]) =
      extendCoords F ∘ fun z ↦ symCoords !![(τ : ℂ), z; z, ω] :=
    funext fun z ↦ extend_eq_extendCoords _
  have h₂ : DifferentiableAt ℂ (fun z ↦ symCoords !![(τ : ℂ), z; z, ω]) 0 := by
    refine differentiableAt_pi.2 fun s ↦ ?_
    induction s using Sym2.ind with | _ i j
    fin_cases i <;> fin_cases j <;> simp [symCoords_mk]
  have h₃ : DifferentiableAt ℂ (fun z ↦ extend F !![(τ : ℂ), z; z, ω]) 0 :=
    h₁ ▸ (hF.differentiableAt_extendCoords (diagonalPoint τ ω)).comp 0 h₂
  simpa [taylorCoeff] using h₃.hasDerivAt

private lemma directionalDeriv_eq_deriv {E : Matrix (Fin 2) (Fin 2) ℂ}
    {Z : SiegelUpperHalfSpace (Fin 2)} {g : ℂ → ℂ}
    (h : ∀ᶠ t in 𝓝 0, ∃ W, W.val = Z.val + t • E ∧ F W = g t) :
    directionalDeriv E F Z = deriv g 0 :=
  EventuallyEq.deriv_eq <| h.mono fun _ ⟨W, h₁, h₂⟩ ↦
    (congrArg (extend F) h₁.symm).trans <| (extend_val F W).trans h₂

/-- **The Taylor coefficients of `∂F/∂z`**: the `i`-th one is `(i + 1) f_{i + 1}`. -/
lemma taylorCoeff_directionalDeriv : taylorCoeff (directionalDeriv !![0, 1; 1, 0] F) i τ ω =
    (i + 1) * taylorCoeff F (i + 1) τ ω := by
  have h₀ : IsOpen {z : ℂ | z.im ^ 2 < τ.im * ω.im} :=
    isOpen_lt (by fun_prop) continuous_const
  have h : (fun z ↦ extend (directionalDeriv !![0, 1; 1, 0] F) !![(τ : ℂ), z; z, ω]) =ᶠ[𝓝 0]
      deriv fun z ↦ extend F !![(τ : ℂ), z; z, ω] := by
    filter_upwards [h₀.mem_nhds (by simpa using mul_pos τ.im_pos ω.im_pos)] with z hz
    have hz' : ∀ᶠ t in 𝓝 0, z + t ∈ {z : ℂ | z.im ^ 2 < τ.im * ω.im} :=
      (continuous_const_add z).continuousAt.preimage_mem_nhds <|
        h₀.mem_nhds <| by rwa [add_zero]
    refine (extend_val _ (ofEntries τ z ω τ.im_pos hz)).trans <| (directionalDeriv_eq_deriv
      (g := fun t ↦ extend F !![(τ : ℂ), z + t; z + t, ω]) <| hz'.mono fun t ht ↦
        ⟨ofEntries τ (z + t) ω τ.im_pos ht, ?_, (extend_val _ _).symm⟩).trans ?_
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [ofEntries]
    · simpa using deriv_comp_const_add (fun z ↦ extend F !![(τ : ℂ), z; z, ω]) z 0
  rw [taylorCoeff, h.iteratedDeriv_eq, ← iteratedDeriv_succ', taylorCoeff, Nat.factorial_succ]
  push_cast
  field_simp

variable (τ) in
private lemma eventually_im_add_pos : ∀ᶠ t : ℂ in 𝓝 0, 0 < (τ + t).im :=
  (isOpen_lt continuous_const (by fun_prop)).mem_nhds <| by simpa using τ.im_pos

/-- The derivative of `F` in the first diagonal entry, at the points of the diagonal. -/
lemma directionalDeriv_diagonalPoint_fst : directionalDeriv !![1, 0; 0, 0] F (diagonalPoint τ ω) =
    2 * π * I * D (fun τ ↦ taylorCoeff F 0 τ ω) τ := by
  refine (directionalDeriv_eq_deriv (g := fun t ↦ ((fun τ ↦ taylorCoeff F 0 τ ω) ∘ ofComplex)
    (τ + t)) <| (eventually_im_add_pos τ).mono fun t ht ↦
      ⟨diagonalPoint (ofComplex (τ + t)) ω, ?_, taylorCoeff_zero.symm⟩).trans ?_
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [diagonalPoint_val, ofComplex_apply_of_im_pos ht]
  · rw [deriv_comp_const_add, add_zero, normalizedDerivOfComplex,
      mul_inv_cancel_left₀ two_pi_I_ne_zero]

/-- The derivative of `F` in the second diagonal entry, at the points of the diagonal. -/
lemma directionalDeriv_diagonalPoint_snd : directionalDeriv !![0, 0; 0, 1] F (diagonalPoint τ ω) =
    2 * π * I * D (fun ω ↦ taylorCoeff F 0 τ ω) ω := by
  refine (directionalDeriv_eq_deriv (g := fun t ↦ ((fun ω ↦ taylorCoeff F 0 τ ω) ∘ ofComplex)
    (ω + t)) <| (eventually_im_add_pos ω).mono fun t ht ↦
      ⟨diagonalPoint τ (ofComplex (ω + t)), ?_, taylorCoeff_zero.symm⟩).trans ?_
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [diagonalPoint_val, ofComplex_apply_of_im_pos ht]
  · rw [deriv_comp_const_add, add_zero, normalizedDerivOfComplex,
      mul_inv_cancel_left₀ two_pi_I_ne_zero]

/-! ### Determinants with a column that vanishes on the diagonal -/

/-- **The first Taylor coefficient of a determinant with a column that vanishes on the diagonal** is
the determinant of the matrix on the diagonal in which the entries of this column are replaced by
their first Taylor coefficients. -/
lemma taylorCoeff_one_det {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {M : SiegelUpperHalfSpace (Fin 2) → Matrix n n ℂ} (hM : ∀ i j, IsHolomorphic fun Z ↦ M Z i j)
    (j : n) (h : ∀ i, M (diagonalPoint τ ω) i j = 0) : taylorCoeff (fun Z ↦ (M Z).det) 1 τ ω =
    ((M (diagonalPoint τ ω)).updateCol j fun i ↦ taylorCoeff (fun Z ↦ M Z i j) 1 τ ω).det := by
  have h₁ : (fun z : ℂ ↦ extend (fun Z ↦ (M Z).det) !![(τ : ℂ), z; z, ω]) =
      fun z ↦ (of fun i j ↦ extend (fun Z ↦ M Z i j) !![(τ : ℂ), z; z, ω]).det := by
    funext z
    simp only [extend]
    split_ifs
    exacts [rfl, det_zero.symm]
  have h₂ (i j : n) : extend (fun Z ↦ M Z i j) !![(τ : ℂ), 0; 0, ω] = M (diagonalPoint τ ω) i j :=
    extend_val (fun Z ↦ M Z i j) (diagonalPoint τ ω)
  have h₃ :
      HasDerivAt (fun z ↦ (of fun i j ↦ extend (fun Z ↦ M Z i j) !![(τ : ℂ), z; z, ω]).det) _ 0 :=
    hasDerivAt_det_of_column_eq_zero j (fun i j _ ↦ (hasDerivAt_extend (hM i j)).continuousAt)
      (fun i ↦ (h₂ i j).trans (h i)) fun i ↦ hasDerivAt_extend (hM i j)
  rw [taylorCoeff, iteratedDeriv_one, h₁, h₃.deriv, Nat.factorial_one, Nat.cast_one, div_one]
  exact congrArg (fun N : Matrix n n ℂ ↦ (N.updateCol j _).det) <| Matrix.ext h₂

/-- **The Jacobian along the diagonal**: for four holomorphic functions with `f_1(τ, ω) = 0`, the
coefficient of `z` in the Jacobian at `(τ, z; z, ω)` is `2 (2πi)²` times the determinant with the
rows `(k f_0, D_τ f_0, f_2, D_ω f_0)`. -/
lemma taylorCoeff_one_jacobianDet (hf : ∀ i, IsHolomorphic (f i))
    (h : ∀ i, taylorCoeff (f i) 1 τ ω = 0) : taylorCoeff (jacobianDet f k) 1 τ ω =
    2 * (2 * π * I) ^ 2 * (of fun i ↦ ![k i * taylorCoeff (f i) 0 τ ω,
      D (fun τ ↦ taylorCoeff (f i) 0 τ ω) τ, taylorCoeff (f i) 2 τ ω,
        D (fun ω ↦ taylorCoeff (f i) 0 τ ω) ω]).det := by
  let M (Z : SiegelUpperHalfSpace (Fin 2)) : Matrix (Fin 4) (Fin 4) ℂ :=
    of fun i ↦ ![k i * f i Z, directionalDeriv !![1, 0; 0, 0] (f i) Z,
      directionalDeriv !![0, 1; 1, 0] (f i) Z, directionalDeriv !![0, 0; 0, 1] (f i) Z]
  have hM (i j : Fin 4) : IsHolomorphic fun Z ↦ M Z i j := by
    fin_cases j
    exacts [(hf i).const_smul (k i : ℂ), (hf i).directionalDeriv _, (hf i).directionalDeriv _,
      (hf i).directionalDeriv _]
  have h₁ (i : Fin 4) (m : ℕ) :
      taylorCoeff (fun Z ↦ M Z i 2) m τ ω = (m + 1) * taylorCoeff (f i) (m + 1) τ ω :=
    taylorCoeff_directionalDeriv
  have h₂ : (M (diagonalPoint τ ω)).updateCol 2 (fun i ↦ taylorCoeff (fun Z ↦ M Z i 2) 1 τ ω) =
      (of fun i ↦ ![k i * taylorCoeff (f i) 0 τ ω, D (fun τ ↦ taylorCoeff (f i) 0 τ ω) τ,
        taylorCoeff (f i) 2 τ ω, D (fun ω ↦ taylorCoeff (f i) 0 τ ω) ω]) *
          diagonal ![1, 2 * π * I, 2, 2 * π * I] := by
    ext i j
    rw [mul_diagonal, updateCol_apply, h₁]
    fin_cases j
    · simp [M, taylorCoeff_zero]
    · simp [M, directionalDeriv_diagonalPoint_fst, mul_comm]
    · simp [mul_comm, one_add_one_eq_two]
    · simp [M, directionalDeriv_diagonalPoint_snd, mul_comm]
  refine (taylorCoeff_one_det hM 2 fun i ↦ ?_).trans ?_
  · rw [← taylorCoeff_zero (F := fun Z ↦ M Z i 2), h₁, zero_add, h, mul_zero]
  · rw [h₂, det_mul, det_diagonal]
    simp [Fin.prod_univ_four]
    ring1

end SiegelUpperHalfSpace
