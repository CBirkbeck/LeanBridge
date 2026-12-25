import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Siegel.FiniteDimensional
import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Siegel.HolomorphicRational
import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Siegel.JacobianDeterminant
import Mathlib.Analysis.Complex.Liouville
import TauCeti.Analysis.Matrix.DeterminantBound
import TauCeti.Analysis.Matrix.PosSemidef.FinTwo

/-!
# The Jacobian of Siegel modular forms of degree 2 is a cusp form

Let `f₁, f₂, f₃, f₄` be Siegel modular forms of degree `2` and weights `k₁, …, k₄` on an arithmetic
subgroup `Γ` of `Sp(4, ℚ)`. Their Jacobian `det(kᵢfᵢ, ∂fᵢ/∂τ, ∂fᵢ/∂z, ∂fᵢ/∂ω)`, a Siegel modular
form of weight `k₁ + k₂ + k₃ + k₄ + 3` on `Γ` (`SiegelUpperHalfSpace.jacobianDet_mem_modularForms`),
is a cusp form. For `γ ∈ Sp(4, ℚ)`, the slash of the Jacobian is the Jacobian of the slashes
`fᵢ ∣ γ`, which are Siegel modular forms on the arithmetic group `γ⁻¹Γγ`, hence bounded on
`{Im Ω ≥ c · 1}` for every `c > 0`. At `Ω = diag(τ', it)`, Cauchy's estimate on discs of radius
`t/2` in the variable `ω` bounds the derivatives `∂fᵢ/∂ω` by `O(1/t)`, while the other entries stay
bounded, by Cauchy's estimate on discs of a fixed radius in `τ` and in `z`. So the Jacobian tends to
`0` as `t → ∞`: its Siegel operator vanishes.

Ibukiyama's form `χ₁₉` on `Γ₀(2)` is such a Jacobian, and so is, up to a constant, his form `χ₁₄` on
the kernel of the character `ψ₃` of `Γ₀(3)` (LMFDB `mf.siegel.family.gamma0_2`,
`mf.siegel.family.gamma0_3`).

## Main results

* `SiegelUpperHalfSpace.norm_directionalDeriv_le`: Cauchy's estimate for directional derivatives.
* `SiegelUpperHalfSpace.mem_symmetrizePreimage_of_posSemidef`: a square matrix whose symmetrisation
  has imaginary part at least `c · 1`, for some `c > 0`, has its symmetrisation in `ℋ_g`.
* `SiegelUpperHalfSpace.norm_extend_le_of_posSemidef`: a bound on `{Im Ω ≥ c · 1}` holds for the
  extension of a function to such square matrices.
* `SiegelUpperHalfSpace.norm_directionalDeriv_le_of_posSemidef`: Cauchy's estimate for the
  directional derivatives of a function bounded on `{Im Ω ≥ c · 1}`.
* `SiegelUpperHalfSpace.tendsto_jacobianDet_diagPoint`: the Jacobian of four holomorphic functions
  bounded on `{Im Ω ≥ c · 1}` for every `c > 0` tends to `0` at the points `diag(τ', it)` as
  `t → ∞`.
* `SiegelUpperHalfSpace.siegelOperatorVanishes_jacobianDet`: the Siegel operator vanishes on such a
  Jacobian.
* `SiegelUpperHalfSpace.isCuspForm_jacobianDet`: the Jacobian of four Siegel modular forms on
  arithmetic groups satisfies the cusp condition.
* `SiegelUpperHalfSpace.jacobianDet_mem_cuspForms`: the Jacobian of four Siegel modular forms on an
  arithmetic group is a cusp form.

## References

* H. Aoki and T. Ibukiyama, *Simple graded rings of Siegel modular forms, differential operators and
  Borcherds products*, Internat. J. Math. 16 (2005), 249–279.
-/

open Complex Filter Finset Matrix Metric SymplecticGroup Topology UpperHalfPlane

namespace SiegelUpperHalfSpace

variable {l : Type*} {F : SiegelUpperHalfSpace l → ℂ} {Ω : SiegelUpperHalfSpace l} {a b d : ℂ}
    {E : Matrix l l ℂ} {Z : l → l → ℂ} {G : SiegelUpperHalfSpace (Fin 2) → ℂ} {c M R : ℝ}
    {f : Fin 4 → SiegelUpperHalfSpace (Fin 2) → ℂ} {k : Fin 4 → ℕ} {τ' : ℍ} {t : Set.Ioi (0 : ℝ)}
    {Γ : Subgroup (symplecticGroup (Fin 2) ℚ)} {Δ : Fin 4 → Subgroup (symplecticGroup (Fin 2) ℚ)}

variable [Fintype l] in
/-- **Cauchy's estimate for directional derivatives**: if `R > 0`, `F` is holomorphic on `ℋ_g`, the
symmetrisations of `Ω + sE` lie in `ℋ_g` for `|s| ≤ R`, and `|F| ≤ M` at those with `|s| = R`, then
`|∂F/∂E (Ω)| ≤ M / R`. -/
lemma norm_directionalDeriv_le (hF : IsHolomorphic F) (hR : 0 < R)
    (h : ∀ s ∈ closedBall (0 : ℂ) R, Ω.val + s • E ∈ symmetrizePreimage l)
    (hM : ∀ s ∈ sphere (0 : ℂ) R, ‖extend F (Ω.val + s • E)‖ ≤ M) :
    ‖directionalDeriv E F Ω‖ ≤ M / R :=
  norm_deriv_le_of_forall_mem_sphere_norm_le hR (DifferentiableOn.diffContOnCl <| by
    rw [closure_ball 0 hR.ne']
    exact (isHolomorphic_iff_differentiableOn.mp hF).comp (by fun_prop) h) hM

variable [DecidableEq l] in
/-- A square matrix whose symmetrisation has imaginary part at least `c · 1`, for some `c > 0`, has
its symmetrisation in `ℋ_g`. -/
lemma mem_symmetrizePreimage_of_posSemidef (hc : 0 < c)
    (h : ((symmetrize Z).map im - c • 1).PosSemidef) : Z ∈ symmetrizePreimage l := by
  simpa [symmetrizePreimage] using (PosDef.one.smul hc).add_posSemidef h

variable [DecidableEq l] in
/-- A function bounded by `M` on `{Im Ω ≥ c · 1}`, for some `c > 0`, has its extension bounded by
`M` at the square matrices whose symmetrisation has imaginary part at least `c · 1`. -/
lemma norm_extend_le_of_posSemidef
    (hF : ∀ τ : SiegelUpperHalfSpace l, (τ.val.map im - c • 1).PosSemidef → ‖F τ‖ ≤ M) (hc : 0 < c)
    (h : ((symmetrize Z).map im - c • 1).PosSemidef) : ‖extend F Z‖ ≤ M :=
  (congrArg norm (extend_of_mem F (mem_symmetrizePreimage_of_posSemidef hc h))).trans_le (hF _ h)

variable [Fintype l] [DecidableEq l] in
/-- **Cauchy's estimate for the directional derivatives of a function bounded on `{Im Ω ≥ c · 1}`**:
if `F` is holomorphic, `|F| ≤ M` there, and the symmetrisations of `Ω + sE` have imaginary part at
least `c · 1` for `|s| ≤ R`, where `c, R > 0`, then `|∂F/∂E (Ω)| ≤ M / R`. -/
lemma norm_directionalDeriv_le_of_posSemidef (hF : IsHolomorphic F)
    (hM : ∀ τ : SiegelUpperHalfSpace l, (τ.val.map im - c • 1).PosSemidef → ‖F τ‖ ≤ M) (hc : 0 < c)
    (hR : 0 < R) (h : ∀ s : ℂ, ‖s‖ ≤ R → ((symmetrize (Ω.val + s • E)).map im - c • 1).PosSemidef) :
    ‖directionalDeriv E F Ω‖ ≤ M / R :=
  norm_directionalDeriv_le hF hR
    (fun s hs ↦ mem_symmetrizePreimage_of_posSemidef hc (h s (mem_closedBall_zero_iff.mp hs)))
    fun s hs ↦ norm_extend_le_of_posSemidef hM hc (h s (mem_sphere_zero_iff_norm.mp hs).le)

private lemma symmetrize_fin_two : symmetrize !![a, b; b, d] = !![a, b; b, d] :=
  symmetrize_of_transpose_eq <| by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl

private lemma posSemidef_map_im_sub (ha : c ≤ a.im) (hd : c ≤ d.im)
    (hb : b.im ^ 2 ≤ (a.im - c) * (d.im - c)) :
    ((!![a, b; b, d] : Matrix (Fin 2) (Fin 2) ℂ).map im - c • 1).PosSemidef := by
  have e : (!![a, b; b, d] : Matrix (Fin 2) (Fin 2) ℂ).map im - c • 1 =
      !![a.im - c, b.im; b.im, d.im - c] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  rw [e]
  exact (posSemidef_fin_two_ofReal_iff _ _ _).mpr ⟨sub_nonneg.mpr ha, sub_nonneg.mpr hd, hb⟩

private lemma norm_directionalDeriv_tau_le (hG : IsHolomorphic G)
    (hM : ∀ τ : SiegelUpperHalfSpace (Fin 2), (τ.val.map im - c • 1).PosSemidef → ‖G τ‖ ≤ M)
    (hc : 0 < c) (hτ : 2 * c ≤ τ'.im) (ht : τ'.im ≤ t) :
    ‖directionalDeriv !![1, 0; 0, 0] G (diagPoint τ' t)‖ ≤ M / c := by
  refine norm_directionalDeriv_le_of_posSemidef hG hM hc hc fun s hs ↦ ?_
  have e : (diagPoint τ' t).val + s • !![1, 0; 0, 0] = !![(τ' : ℂ) + s, 0; 0, (t : ℝ) * I] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [diagPoint]
  have h : -c ≤ s.im ∧ s.im ≤ c := abs_le.mp ((abs_im_le_norm s).trans hs)
  rw [e, symmetrize_fin_two]
  exact posSemidef_map_im_sub (by simp; linarith) (by simp; linarith) (by simp; nlinarith)

private lemma norm_directionalDeriv_z_le (hG : IsHolomorphic G)
    (hM : ∀ τ : SiegelUpperHalfSpace (Fin 2), (τ.val.map im - c • 1).PosSemidef → ‖G τ‖ ≤ M)
    (hc : 0 < c) (hτ : 2 * c ≤ τ'.im) (ht : τ'.im ≤ t) :
    ‖directionalDeriv !![0, 1; 1, 0] G (diagPoint τ' t)‖ ≤ M / c := by
  refine norm_directionalDeriv_le_of_posSemidef hG hM hc hc fun s hs ↦ ?_
  have e : (diagPoint τ' t).val + s • !![0, 1; 1, 0] = !![(τ' : ℂ), s; s, (t : ℝ) * I] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [diagPoint]
  have h : -c ≤ s.im ∧ s.im ≤ c := abs_le.mp ((abs_im_le_norm s).trans hs)
  rw [e, symmetrize_fin_two]
  exact posSemidef_map_im_sub (by simp; linarith) (by simp; linarith) (by simp; nlinarith)

private lemma norm_directionalDeriv_omega_le (hG : IsHolomorphic G)
    (hM : ∀ τ : SiegelUpperHalfSpace (Fin 2), (τ.val.map im - c • 1).PosSemidef → ‖G τ‖ ≤ M)
    (hc : 0 < c) (hτ : 2 * c ≤ τ'.im) (ht : τ'.im ≤ t) :
    ‖directionalDeriv !![0, 0; 0, 1] G (diagPoint τ' t)‖ ≤ M / (t / 2) := by
  refine norm_directionalDeriv_le_of_posSemidef hG hM hc (half_pos t.2) fun s hs ↦ ?_
  have e : (diagPoint τ' t).val + s • !![0, 0; 0, 1] = !![(τ' : ℂ), 0; 0, (t : ℝ) * I + s] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [diagPoint]
  have h : -(t / 2) ≤ s.im ∧ s.im ≤ t / 2 := abs_le.mp ((abs_im_le_norm s).trans hs)
  rw [e, symmetrize_fin_two]
  exact posSemidef_map_im_sub (by simp; linarith) (by simp; linarith) (by simp; nlinarith)

private lemma norm_jacobianDet_diagPoint_le (hf : ∀ i, IsHolomorphic (f i))
    (hM : ∀ i, ∀ τ : SiegelUpperHalfSpace (Fin 2), (τ.val.map im - c • 1).PosSemidef →
      ‖f i τ‖ ≤ M) (hc : 0 < c) (hτ : 2 * c ≤ τ'.im) (ht : τ'.im ≤ t) :
    ‖jacobianDet f k (diagPoint τ' t)‖ ≤
      24 * ((∑ i, k i) * M * (M / c) * (M / c)) * (M / (t / 2)) := by
  rw [jacobianDet, ← det_transpose]
  refine (norm_det_le_factorial_prod _ (b := ![(∑ i, k i) * M, M / c, M / c, M / (t / 2)])
    fun j i ↦ ?_).trans_eq ?_
  · fin_cases j
    · simpa using mul_le_mul (single_le_sum (fun j _ ↦ (k j).cast_nonneg) (mem_univ i))
        (hM i (diagPoint τ' t) (posSemidef_map_im_sub (by simp; linarith) (by simp; linarith)
          (by simp; nlinarith))) (norm_nonneg _) (by positivity)
    · exact norm_directionalDeriv_tau_le (hf i) (hM i) hc hτ ht
    · exact norm_directionalDeriv_z_le (hf i) (hM i) hc hτ ht
    · exact norm_directionalDeriv_omega_le (hf i) (hM i) hc hτ ht
  · simp [Fin.prod_univ_four]
    ring1

/-- **The Jacobian of four functions bounded near the cusp tends to `0` there**: if `f₁, …, f₄` are
holomorphic on `ℋ₂` and bounded on `{Im Ω ≥ c · 1}` for every `c > 0`, then their Jacobian tends to
`0` at the points `diag(τ', it)` as `t → ∞`. -/
lemma tendsto_jacobianDet_diagPoint (hf : ∀ i, IsHolomorphic (f i))
    (hb : ∀ i, ∀ c : ℝ, 0 < c → ∃ M : ℝ, ∀ τ : SiegelUpperHalfSpace (Fin 2),
      (τ.val.map im - c • 1).PosSemidef → ‖f i τ‖ ≤ M) :
    Tendsto (fun t ↦ jacobianDet f k (diagPoint τ' t)) atTop (𝓝 0) := by
  have hc : 0 < τ'.im / 2 := half_pos τ'.im_pos
  have h : ∀ᶠ M in atTop, ∀ i, ∀ τ : SiegelUpperHalfSpace (Fin 2),
      (τ.val.map im - (τ'.im / 2) • 1).PosSemidef → ‖f i τ‖ ≤ M :=
    eventually_all.mpr fun i ↦ (hb i _ hc).elim fun M hM ↦ (eventually_ge_atTop M).mono
      fun _ hN τ hτ ↦ (hM τ hτ).trans hN
  rcases h.exists with ⟨_, hM⟩
  refine squeeze_zero_norm' ((eventually_ge_atTop ⟨τ'.im, τ'.im_pos⟩).mono fun _ ht ↦
    norm_jacobianDet_diagPoint_le hf hM hc (by linarith) ht) ?_
  simpa using (tendsto_const_nhds.div_atTop
    ((tendsto_Ioi_atTop.mp tendsto_id).atTop_div_const (two_pos : (0 : ℝ) < 2))).const_mul _

/-- **The Siegel operator vanishes on the Jacobian of four functions bounded near the cusp**: if
`f₁, …, f₄` are holomorphic on `ℋ₂` and bounded on `{Im Ω ≥ c · 1}` for every `c > 0`, then
`Φ(det(kᵢfᵢ, ∂fᵢ/∂τ, ∂fᵢ/∂z, ∂fᵢ/∂ω)) = 0`. -/
lemma siegelOperatorVanishes_jacobianDet (hf : ∀ i, IsHolomorphic (f i))
    (hb : ∀ i, ∀ c : ℝ, 0 < c → ∃ M : ℝ, ∀ τ : SiegelUpperHalfSpace (Fin 2),
      (τ.val.map im - c • 1).PosSemidef → ‖f i τ‖ ≤ M) : SiegelOperatorVanishes (jacobianDet f k) :=
  fun _ L ↦ (L.continuous_of_finiteDimensional.tendsto' 0 0 L.map_zero).comp
    (tendsto_jacobianDet_diagPoint hf hb)

/-- **The Jacobian of four Siegel modular forms of degree `2` satisfies the cusp condition**: for
scalar-valued Siegel modular forms `fᵢ` of weights `kᵢ` on arithmetic subgroups `Δᵢ` of `Sp(4, ℚ)`,
the Siegel operator vanishes on every slash of `det(kᵢfᵢ, ∂fᵢ/∂τ, ∂fᵢ/∂z, ∂fᵢ/∂ω)` in weight
`k₁ + k₂ + k₃ + k₄ + 3`. -/
lemma isCuspForm_jacobianDet (hΔ : ∀ i, IsArithmetic (Δ i))
    (h : ∀ i, f i ∈ scalarModularForms (k i) (Δ i)) :
    IsCuspForm (TauCeti.detPowerRep ℂ 2 (∑ i, k i + 3)) (jacobianDet f k) := by
  intro γ
  have hρ (m : ℤ) : IsHolomorphicRep (TauCeti.detPowerRep ℂ 2 m) :=
    isHolomorphicRep_of_isRationalRep (TauCeti.isRationalRep_detPowerRep m)
  rw [slash_jacobianDet fun i ↦ (h i).1]
  exact siegelOperatorVanishes_jacobianDet (fun i ↦ (slash_mem_modularForms_conj (hρ _) (h i) γ).1)
    fun i _ hc ↦ exists_forall_norm_le (Fintype.card_fin 2).ge ((hΔ i).conj_smul γ⁻¹)
      (slash_mem_modularForms_conj (hρ _) (h i) γ) hc

/-- **The Jacobian of four Siegel modular forms of degree `2` is a cusp form**: for scalar-valued
Siegel modular forms `fᵢ` of weights `kᵢ` on an arithmetic subgroup `Γ` of `Sp(4, ℚ)`, the Jacobian
`det(kᵢfᵢ, ∂fᵢ/∂τ, ∂fᵢ/∂z, ∂fᵢ/∂ω)` is a cusp form of weight `k₁ + k₂ + k₃ + k₄ + 3` on `Γ`. -/
lemma jacobianDet_mem_cuspForms (hΓ : IsArithmetic Γ) (h : ∀ i, f i ∈ scalarModularForms (k i) Γ) :
    jacobianDet f k ∈ cuspForms (TauCeti.detPowerRep ℂ 2 (∑ i, k i + 3)) Γ 1 :=
  ⟨jacobianDet_mem_scalarModularForms h, isCuspForm_jacobianDet (fun _ ↦ hΓ) h⟩

end SiegelUpperHalfSpace
