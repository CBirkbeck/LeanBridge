import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Siegel.CuspCriterion
import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Siegel.LatticeThetaHarmonic

/-!
# Theta series of degree 2 with a pluriharmonic coefficient satisfy the cusp condition

Let `L` be an even lattice of rank `2k` and `H(x, y) = ∑ᵢ cᵢ ⟪x, Aᵢ y⟫²` with skew `Aᵢ` and
`∑ᵢ cᵢ ‖Aᵢ y‖² = 0`, a pluriharmonic quadratic form in the `2 × 2` minors of `(x, y)`. The theta
series `Θ_{μ,ν}` of degree 2 of the pairs of cosets `(μ + L) × (ν + L)`, `μ, ν ∈ L^∨`, with the
coefficient `H` span a space `V` of functions on `ℋ₂` that is stable under the slash operators of
weight `k + 2` by `Sp(4, ℤ)`:

* for `γ = (M, B; 0, D)` in the Siegel parabolic subgroup, `γΩ = MΩMᵀ + BMᵀ`, the map `X ↦ XM` sends
  `(μ, ν) + L²` to `(μ, ν)M + L²`, `H(XM) = det(M)² H(X) = H(X)`, and `e^{πi tr(XᵀX BMᵀ)}` is
  constant on `(μ, ν) + L²`, so `Θ_{μ,ν}(γΩ)` is a multiple of `Θ_{(μ, ν)M}(Ω)`;
* by the law under the partial inversion `J₁`
  (`SiegelUpperHalfSpace.cosetPairTheta_eq_partialInversion`), `Θ_{μ,ν}` is a multiple of `Θ' ∣ J₁`,
  where `Θ'` is the theta series of `L^∨ × L` with the coefficient `e^{2πi⟪μ, m⟫} H(m, y)`, which is
  the sum over the classes `δ ∈ L^∨/L` of `e^{2πi⟪μ, δ⟫} Θ_{δ,ν}`; so `Θ_{μ,ν} ∣ J₁⁻¹ ∈ V`.

As `P(ℤ)` and `J₁` generate `Sp(4, ℤ)`, `V` is stable under `Sp(4, ℤ)`. When `L` has a level, every
`Θ_{μ,ν}` has the Fourier expansion `∑ H(X) e^{πi tr(XᵀXΩ)}`, supported on the positive definite
`XᵀX/2`, since `H` vanishes on the pairs `X = (x, y)` of dependent vectors. Writing `γ ∈ Sp(4, ℚ)`
as `gp` with `g ∈ Sp(4, ℤ)` and `p` in the Siegel parabolic subgroup, `Φ(Θ_{μ,ν} ∣ γ) = 0`.

## Main definitions

* `SiegelUpperHalfSpace.cosetPairThetaSpan`: the span `V` of the `Θ_{μ,ν}`.

## Main results

* `SiegelUpperHalfSpace.wedgeQuadForm_smul_add_smul`: `H(px + qy, rx + sy) = (ps - qr)² H(x, y)`.
* `SiegelUpperHalfSpace.wedgeQuadForm_eq_zero_of_smul_add_smul_eq_zero`: `H` vanishes on dependent
  pairs.
* `SiegelUpperHalfSpace.cosetPairTheta_smul_of_mem_siegelParabolic`: the law under `P(ℤ)`.
* `SiegelUpperHalfSpace.cosetPairTheta_dual_eq_tsum`: the coset decomposition of `Θ'`.
* `SiegelUpperHalfSpace.slash_partialInversion_cosetPairTheta_dual`: `Θ' ∣ J₁` is a multiple of
  `Θ_{μ,ν}`.
* `SiegelUpperHalfSpace.exists_hasSiegelFourierExpansion_cosetPairTheta`: the positive definite
  Fourier expansion of `Θ_{μ,ν}`.
* `SiegelUpperHalfSpace.exists_hasSiegelFourierExpansion_of_mem_cosetPairThetaSpan`: the positive
  definite Fourier expansion of the functions of `V`.
* `SiegelUpperHalfSpace.slash_mem_cosetPairThetaSpan`: the stability of `V` under `Sp(4, ℤ)`.
* `SiegelUpperHalfSpace.isCuspForm_of_mem_cosetPairThetaSpan`: the cusp condition.

## References

* E. Freitag, *Siegelsche Modulfunktionen*, Grundlehren der mathematischen Wissenschaften 254,
  Springer, 1983.
* A. N. Andrianov, *Quadratic Forms and Hecke Operators*, Grundlehren der mathematischen
  Wissenschaften 286, Springer, 1987.
-/

open Complex Module Real SymplecticGroup ZLattice

open scoped Matrix RealInnerProductSpace

namespace SiegelUpperHalfSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K : Type*} [Fintype K]
    (L : Submodule ℤ E) (μ ν : E) (Ω : SiegelUpperHalfSpace (Fin 2)) {c : K → ℝ} {A : K → E →L[ℝ] E}
    {k : ℕ} (p q r s : ℝ) (x y : E) {u v : E} {w : ℕ} {γ : Matrix.symplecticGroup (Fin 2) ℤ}
    {g : Matrix.symplecticGroup (Fin 2) ℝ} {F G : SiegelUpperHalfSpace (Fin 2) → ℂ}

private lemma inner_smul_add_smul : ⟪p • x + q • y, r • x + s • y⟫ = p * r * ‖x‖ ^ 2 +
    (p * s + q * r) * ⟪x, y⟫ + q * s * ‖y‖ ^ 2 := by
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq, real_inner_comm x y]
  ring1

private lemma norm_smul_add_smul_sq :
    ‖p • x + q • y‖ ^ 2 = p ^ 2 * ‖x‖ ^ 2 + 2 * p * q * ⟪x, y⟫ + q ^ 2 * ‖y‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_smul_add_smul]
  ring1

variable {p q r s x y} in
/-- **The coefficient `H(x, y) = ∑ᵢ cᵢ ⟪x, Aᵢ y⟫²` under a change of basis of the pair**: for skew
`Aᵢ`, `H(px + qy, rx + sy) = (ps - qr)² H(x, y)`, as `⟪x, Aᵢ y⟫` is alternating. -/
lemma wedgeQuadForm_smul_add_smul (hA : ∀ i y, ⟪y, A i y⟫ = 0) :
    wedgeQuadForm c A (p • x + q • y) (r • x + s • y) =
      (p * s - q * r) ^ 2 * wedgeQuadForm c A x y := by
  have h (i : K) : ⟪p • x + q • y, A i (r • x + s • y)⟫ = (p * s - q * r) * ⟪x, A i y⟫ := by
    have hs : ⟪y, A i x⟫ = -⟪x, A i y⟫ := by
      have h : ⟪x + y, A i (x + y)⟫ = 0 := hA i (x + y)
      rw [map_add, inner_add_left, inner_add_right, inner_add_right, hA, hA] at h
      linarith
    simp only [map_add, map_smul, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, hA, hs]
    ring1
  simp only [wedgeQuadForm, h, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring1

variable {p q x y} in
/-- **The coefficient vanishes on dependent pairs**: if `px + qy = 0` with `(p, q) ≠ 0`, then
`H(x, y) = 0`. -/
lemma wedgeQuadForm_eq_zero_of_smul_add_smul_eq_zero (hA : ∀ i y, ⟪y, A i y⟫ = 0)
    (hpq : p ≠ 0 ∨ q ≠ 0) (h : p • x + q • y = 0) : wedgeQuadForm c A x y = 0 := by
  have hne : (p * p - q * -q) ^ 2 ≠ 0 := by
    refine pow_ne_zero 2 (ne_of_gt ?_)
    rcases hpq with hp | hq
    · nlinarith [sq_pos_of_ne_zero hp, sq_nonneg q]
    · nlinarith [sq_pos_of_ne_zero hq, sq_nonneg p]
  have e : wedgeQuadForm c A (p • x + q • y) (-q • x + p • y) =
      (p * p - q * -q) ^ 2 * wedgeQuadForm c A x y :=
    wedgeQuadForm_smul_add_smul hA
  have e₀ : wedgeQuadForm c A 0 (-q • x + p • y) = 0 := by
    simp [wedgeQuadForm]
  rw [h, e₀] at e
  exact (mul_eq_zero.mp e.symm).resolve_left hne

private lemma exists_int_norm_add_sq (hL : IsEven L) (hμ : μ ∈ dual L) (hu : u ∈ L) :
    ∃ n : ℤ, ‖μ + u‖ ^ 2 = ‖μ‖ ^ 2 + 2 * n := by
  rcases mem_dual.mp hμ u hu with ⟨a, ha⟩
  rcases isEven_iff.mp hL u hu with ⟨b, hb⟩
  refine ⟨a + b, ?_⟩
  rw [norm_add_sq_real, ha, hb]
  push_cast
  ring1

private lemma exists_int_inner_add (hL : IsIntegral L) (hμ : μ ∈ dual L) (hν : ν ∈ dual L)
    (hu : u ∈ L) (hv : v ∈ L) : ∃ n : ℤ, ⟪μ + u, ν + v⟫ = ⟪μ, ν⟫ + n := by
  rcases mem_dual.mp hμ v hv with ⟨a, ha⟩
  rcases mem_dual.mp hν u hu with ⟨b, hb⟩
  rcases isIntegral_iff.mp hL u hu v hv with ⟨d, hd⟩
  refine ⟨a + b + d, ?_⟩
  rw [inner_add_left, inner_add_right, inner_add_right, ha, real_inner_comm ν u, hb, hd]
  push_cast
  ring1

private lemma cosetPairTheta_eq_of_val_eq (hL : IsEven L) (hA : ∀ i y, ⟪y, A i y⟫ = 0)
    (hμ : μ ∈ dual L) (hν : ν ∈ dual L) {M D T : Matrix (Fin 2) (Fin 2) ℤ} (hMD : M * Dᵀ = 1)
    (hDM : Dᵀ * M = 1) {Ω' : SiegelUpperHalfSpace (Fin 2)}
    (hΩ : Ω'.val = M.map (Int.castRingHom ℂ) * Ω.val * Mᵀ.map (Int.castRingHom ℂ) +
      T.map (Int.castRingHom ℂ)) :
    cosetPairTheta L L (fun x y ↦ wedgeQuadForm c A x y) μ ν Ω' =
      cexp (π * I * (T 0 0 * ‖μ‖ ^ 2 + 2 * T 0 1 * ⟪μ, ν⟫ + T 1 1 * ‖ν‖ ^ 2 : ℝ)) *
        cosetPairTheta L L (fun x y ↦ wedgeQuadForm c A x y) (M 0 0 • μ + M 1 0 • ν)
          (M 0 1 • μ + M 1 1 • ν) Ω := by
  have h₁ : M 0 0 * D 0 0 + M 0 1 * D 0 1 = 1 := by
    simpa [Matrix.mul_apply] using congrFun (congrFun hMD 0) 0
  have h₂ : M 1 0 * D 0 0 + M 1 1 * D 0 1 = 0 := by
    simpa [Matrix.mul_apply] using congrFun (congrFun hMD 1) 0
  have h₃ : M 0 0 * D 1 0 + M 0 1 * D 1 1 = 0 := by
    simpa [Matrix.mul_apply] using congrFun (congrFun hMD 0) 1
  have h₄ : M 1 0 * D 1 0 + M 1 1 * D 1 1 = 1 := by
    simpa [Matrix.mul_apply] using congrFun (congrFun hMD 1) 1
  have h₅ : D 0 0 * M 0 0 + D 1 0 * M 1 0 = 1 := by
    simpa [Matrix.mul_apply] using congrFun (congrFun hDM 0) 0
  have h₆ : D 0 1 * M 0 0 + D 1 1 * M 1 0 = 0 := by
    simpa [Matrix.mul_apply] using congrFun (congrFun hDM 1) 0
  have h₇ : D 0 0 * M 0 1 + D 1 0 * M 1 1 = 0 := by
    simpa [Matrix.mul_apply] using congrFun (congrFun hDM 0) 1
  have h₈ : D 0 1 * M 0 1 + D 1 1 * M 1 1 = 1 := by
    simpa [Matrix.mul_apply] using congrFun (congrFun hDM 1) 1
  have hdet : ((M 0 0 : ℝ) * M 1 1 - M 1 0 * M 0 1) ^ 2 = 1 := by
    have h : M.det * M.det = 1 := Int.isUnit_mul_self (Matrix.isUnit_det_of_left_inverse hDM)
    rw [Matrix.det_fin_two] at h
    have h' : (M 0 0 * M 1 1 - M 1 0 * M 0 1) ^ 2 = 1 := by
      linear_combination h
    exact_mod_cast h'
  let e : L × L ≃ L × L :=
    { toFun q := (M 0 0 • q.1 + M 1 0 • q.2, M 0 1 • q.1 + M 1 1 • q.2)
      invFun q := (D 0 0 • q.1 + D 0 1 • q.2, D 1 0 • q.1 + D 1 1 • q.2)
      left_inv q := Prod.ext (by linear_combination (norm := module) h₁ • q.1 + h₂ • q.2)
        (by linear_combination (norm := module) h₃ • q.1 + h₄ • q.2)
      right_inv q := Prod.ext (by linear_combination (norm := module) h₅ • q.1 + h₆ • q.2)
        (by linear_combination (norm := module) h₇ • q.1 + h₈ • q.2) }
  rw [cosetPairTheta, cosetPairTheta, hΩ, ← tsum_mul_left]
  refine (tsum_congr fun q ↦ ?_).trans (e.tsum_eq _)
  have hx :
      M 0 0 • μ + M 1 0 • ν + (e q).1 = (M 0 0 : ℝ) • (μ + q.1) + (M 1 0 : ℝ) • (ν + q.2) := by
    simp only [e, Equiv.coe_fn_mk, Submodule.coe_add, Submodule.coe_smul]
    module
  have hy :
      M 0 1 • μ + M 1 1 • ν + (e q).2 = (M 0 1 : ℝ) • (μ + q.1) + (M 1 1 : ℝ) • (ν + q.2) := by
    simp only [e, Equiv.coe_fn_mk, Submodule.coe_add, Submodule.coe_smul]
    module
  rcases exists_int_norm_add_sq L μ hL hμ q.1.2 with ⟨n₁, e₁⟩
  rcases exists_int_inner_add L μ ν hL.isIntegral hμ hν q.1.2 q.2.2 with ⟨n₂, e₂⟩
  rcases exists_int_norm_add_sq L ν hL hν q.2.2 with ⟨n₃, e₃⟩
  rw [hx, hy, wedgeQuadForm_smul_add_smul hA, hdet, one_mul, norm_smul_add_smul_sq,
    norm_smul_add_smul_sq, inner_smul_add_smul, mul_left_comm (cexp _), ← Complex.exp_add]
  refine congrArg _ ?_
  refine Complex.exp_eq_exp_iff_exists_int.mpr ⟨T 0 0 * n₁ + T 0 1 * n₂ + T 1 1 * n₃, ?_⟩
  simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.map_apply,
    Matrix.transpose_apply, eq_intCast, val_one_zero]
  rw [e₁, e₂, e₃]
  push_cast
  ring1

/-- **The law of the theta series of a pair of cosets under the Siegel parabolic subgroup**: for an
even lattice `L`, `μ, ν ∈ L^∨` and `γ = (M, B; 0, D) ∈ P(ℤ)`, `γΩ = MΩMᵀ + T` with `T = BMᵀ`, and
`Θ_{μ,ν}(γΩ) = e^{πi(T₀₀‖μ‖² + 2T₀₁⟪μ, ν⟫ + T₁₁‖ν‖²)} Θ_{(μ, ν)M}(Ω)`, by the bijection `X ↦ XM` of
`L²`, as `H(XM) = det(M)² H(X) = H(X)` and `e^{πi tr(XᵀXT)}` is constant on `(μ, ν) + L²`. -/
lemma cosetPairTheta_smul_of_mem_siegelParabolic (hL : IsEven L) (hA : ∀ i y, ⟪y, A i y⟫ = 0)
    (hμ : μ ∈ dual L) (hν : ν ∈ dual L) (hγ : γ ∈ siegelParabolic (Fin 2) ℤ) :
    cosetPairTheta L L (fun x y ↦ wedgeQuadForm c A x y) μ ν (map (Int.castRingHom ℝ) γ • Ω) =
      cexp (π * I * ((γ.1.toBlocks₁₂ * γ.1.toBlocks₁₁ᵀ) 0 0 * ‖μ‖ ^ 2 +
        2 * (γ.1.toBlocks₁₂ * γ.1.toBlocks₁₁ᵀ) 0 1 * ⟪μ, ν⟫ +
          (γ.1.toBlocks₁₂ * γ.1.toBlocks₁₁ᵀ) 1 1 * ‖ν‖ ^ 2 : ℝ)) *
        cosetPairTheta L L (fun x y ↦ wedgeQuadForm c A x y)
          (γ.1.toBlocks₁₁ 0 0 • μ + γ.1.toBlocks₁₁ 1 0 • ν)
          (γ.1.toBlocks₁₁ 0 1 • μ + γ.1.toBlocks₁₁ 1 1 • ν) Ω :=
  cosetPairTheta_eq_of_val_eq L μ ν Ω hL hA hμ hν (toBlocks₁₁_mul_transpose_toBlocks₂₂ hγ)
    (transpose_toBlocks₂₂_mul_toBlocks₁₁ hγ) (val_smul_of_mem_siegelParabolic Ω hγ)

variable [FiniteDimensional ℝ E] [DiscreteTopology L] [IsZLattice ℝ L] in
/-- **The theta series of `L^∨ × L` with the coefficient `e^{2πi⟪μ, m⟫} H(m, y)` is a sum over the
discriminant group**: for an integral lattice `L`, `μ ∈ L^∨` and a coefficient `H` of quartic
growth, it is `∑_{δ ∈ L^∨/L} e^{2πi⟪μ, δ⟫} Θ_{L,L;H}(δ, ν)`, each class `δ` represented by
`Quotient.out δ`. -/
lemma cosetPairTheta_dual_eq_tsum (hL : IsIntegral L) (hμ : μ ∈ dual L) {H : E → E → ℂ} {C : ℝ}
    (hH : ∀ x y, ‖H x y‖ ≤ C * (‖x‖ ^ 2 * ‖y‖ ^ 2)) :
    cosetPairTheta (dual L) L (fun m y ↦ cexp (2 * π * I * ⟪μ, m⟫) * H m y) 0 ν Ω =
      ∑' δ : DiscriminantGroup L, cexp (2 * π * I * ⟪μ, (Quotient.out δ : dual L)⟫) *
        cosetPairTheta L L H (Quotient.out δ : dual L) ν Ω := by
  have hle : L ≤ dual L := isIntegral_iff_le_dual.mp hL
  have hD (m y : E) : ‖cexp (2 * π * I * ⟪μ, m⟫) * H m y‖ ≤ C * (‖m‖ ^ 2 * ‖y‖ ^ 2) := by
    rw [norm_mul, norm_exp_two_pi_mul_I_mul_ofReal, one_mul]
    exact hH m y
  let e : DiscriminantGroup L × L ≃ dual L :=
    { toFun n := Quotient.out n.1 + ⟨n.2, hle n.2.2⟩
      invFun m := ((L.submoduleOf (dual L)).mkQ m,
        ⟨(m : E) - Quotient.out ((L.submoduleOf (dual L)).mkQ m),
          (discriminantGroup_mk_eq_mk_iff _ _).mp (by simp)⟩)
      left_inv n := by
        have hn : (L.submoduleOf (dual L)).mkQ (Quotient.out n.1 + ⟨n.2, hle n.2.2⟩) = n.1 := by
          simp
        exact Prod.ext hn (Subtype.ext (by simp [hn]))
      right_inv m := Subtype.ext (by simp) }
  let e' : DiscriminantGroup L × (L × L) ≃ dual L × L :=
    (Equiv.prodAssoc _ _ _).symm.trans (e.prodCongr (Equiv.refl L))
  rw [cosetPairTheta, ← e'.tsum_eq]
  refine (Summable.tsum_prod ?_).trans (tsum_congr fun δ ↦ ?_)
  · exact e'.summable_iff.mpr (summable_cosetPairTheta (dual L) L _ 0 ν Ω hD)
  rw [cosetPairTheta, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  rcases mem_dual.mp hμ n.1 n.1.2 with ⟨m, hm⟩
  have h : cexp (2 * π * I * ⟪μ, ((Quotient.out δ : dual L) : E) + n.1⟫) =
      cexp (2 * π * I * ⟪μ, (Quotient.out δ : dual L)⟫) := by
    rw [inner_add_right, hm, ofReal_add, mul_add, Complex.exp_add, ofReal_intCast,
      mul_comm _ (m : ℂ), Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have he₁ : ((e' (δ, n)).1 : E) = (Quotient.out δ : dual L) + n.1 := rfl
  have he₂ : ((e' (δ, n)).2 : E) = n.2 := rfl
  rw [he₁, he₂, zero_add, h, mul_assoc]

private lemma slash_eq_smul_of_forall (a : ℂ)
    (h : ∀ τ, F (g • τ) = (denom g τ.val).det ^ w * (a * G τ)) :
    slash (TauCeti.detPowerRep ℂ 2 w) g F = a • G := by
  ext τ
  rw [slash_apply, h, ← zpow_natCast, ← detPowerRep_denomGL, ← mul_apply_eq_comp, ← map_mul,
    inv_mul_cancel, map_one, one_apply_eq_self, Pi.smul_apply, smul_eq_mul]

private lemma slash_eq_div_smul {b d : ℂ} (hd : d ≠ 0)
    (hg : ∀ τ : SiegelUpperHalfSpace (Fin 2), (denom g τ.val).det = d)
    (h : ∀ τ, F (g • τ) = b * G τ) : slash (TauCeti.detPowerRep ℂ 2 w) g F = (b / d ^ w) • G :=
  slash_eq_smul_of_forall _ fun _ ↦ by
    rw [h, hg]
    field_simp

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [DiscreteTopology L]
  [IsZLattice ℝ L] in
/-- **The slash by `J₁` of the theta series of `L^∨ × L`** with the coefficient
`e^{2πi⟪μ, m⟫} H(m, y)`, of weight `k + 2` for a lattice `L` of rank `2k`, is
`-(covol L) i^{-(k+2)} Θ_{μ,ν}`, by the law of `Θ_{μ,ν}` under `J₁`. -/
lemma slash_partialInversion_cosetPairTheta_dual (hk : finrank ℝ E = 2 * k)
    (hA : ∀ i y, ⟪y, A i y⟫ = 0) (hH : ∀ y, ∑ i, c i * ‖A i y‖ ^ 2 = 0) :
    slash (TauCeti.detPowerRep ℂ 2 (k + 2 : ℕ)) (map (Int.castRingHom ℝ) partialInversion)
      (cosetPairTheta (dual L) L (fun m y ↦ cexp (2 * π * I * ⟪μ, m⟫) * wedgeQuadForm c A m y) 0
        ν) = (-(covolume L : ℂ) / I ^ (k + 2)) •
          cosetPairTheta L L (fun x y ↦ wedgeQuadForm c A x y) μ ν := by
  have hc : (covolume L : ℂ) ≠ 0 := ofReal_ne_zero.mpr (covolume_pos L).ne'
  refine slash_eq_smul_of_forall _ fun τ ↦ ?_
  have hτ : τ.val 0 0 ≠ 0 := val_zero_zero_ne_zero τ
  rw [det_denom_partialInversion, cosetPairTheta_eq_partialInversion L μ ν τ hk hA hH, div_pow]
  field_simp

variable [FiniteDimensional ℝ E] [DiscreteTopology L] [IsZLattice ℝ L] {x y} in
private lemma exists_rat_inner (hL : IsIntegral L) (hx : x ∈ dual L) (hy : y ∈ dual L) :
    ∃ q : ℚ, (q : ℝ) = ⟪x, y⟫ / 2 := by
  have hN : (0 : ℝ) < level L := Nat.cast_pos.mpr hL.level_pos
  rcases exists_level_mul_norm_sq_eq hx with ⟨a, ha⟩
  rcases exists_level_mul_norm_sq_eq hy with ⟨b, hb⟩
  rcases exists_level_mul_norm_sq_eq (add_mem hx hy) with ⟨d, hd⟩
  refine ⟨(d - a - b) / (2 * level L), ?_⟩
  rw [norm_add_sq_real] at hd
  push_cast
  rw [div_eq_div_iff (by positivity) two_ne_zero]
  linear_combination ha + hb - hd

private lemma mem_dualLattice_bot {n : Matrix (Fin 2) (Fin 2) ℚ} (hn : nᵀ = n) :
    n ∈ dualLattice (⊥ : Subgroup (Matrix.symplecticGroup (Fin 2) ℚ)) := by
  refine ⟨hn, fun s hs ↦ ⟨0, ?_⟩⟩
  rcases hs with ⟨-, γ, hγ, hγs⟩
  rw [Subgroup.mem_bot.mp hγ, OneMemClass.coe_one, ← Matrix.fromBlocks_one,
    Matrix.fromBlocks_inj] at hγs
  rw [← hγs.2.1, Matrix.zero_mul, Matrix.trace_zero, Int.cast_zero]

variable [FiniteDimensional ℝ E] [DiscreteTopology L] [IsZLattice ℝ L] in
/-- **The positive definite Fourier expansion of the theta series of a pair of cosets**: for an
integral lattice `L` and `μ, ν ∈ L^∨`, `Θ_{μ,ν}(Ω) = ∑ₙ a(n) e^{2πi tr(nΩ)}`, the sum over the
rational symmetric `n = XᵀX/2` for `X = (x, y) ∈ (μ, ν) + L²`, where `a(n)` is the sum of `H(X)`
over these `X`. As `H` vanishes on the pairs of dependent vectors, `a(n) = 0` unless `n` is positive
definite. -/
lemma exists_hasSiegelFourierExpansion_cosetPairTheta (hL : IsIntegral L)
    (hA : ∀ i y, ⟪y, A i y⟫ = 0) (hμ : μ ∈ dual L) (hν : ν ∈ dual L) :
    ∃ a : dualLattice (⊥ : Subgroup (Matrix.symplecticGroup (Fin 2) ℚ)) → ℂ,
      HasSiegelFourierExpansion ⊥ (cosetPairTheta L L (fun x y ↦ wedgeQuadForm c A x y) μ ν) a ∧
        ∀ n, a n ≠ 0 → (n : Matrix (Fin 2) (Fin 2) ℚ).PosDef := by
  have hle : L ≤ dual L := isIntegral_iff_le_dual.mp hL
  choose a ha using fun p : L × L ↦
    exists_rat_inner L hL (add_mem hμ (hle p.1.2)) (add_mem hμ (hle p.1.2))
  choose b hb using fun p : L × L ↦
    exists_rat_inner L hL (add_mem hμ (hle p.1.2)) (add_mem hν (hle p.2.2))
  choose d hd using fun p : L × L ↦
    exists_rat_inner L hL (add_mem hν (hle p.2.2)) (add_mem hν (hle p.2.2))
  let g (p : L × L) : dualLattice (⊥ : Subgroup (Matrix.symplecticGroup (Fin 2) ℚ)) :=
    ⟨!![a p, b p; b p, d p], mem_dualLattice_bot (by ext i j; fin_cases i <;> fin_cases j <;> rfl)⟩
  have hg (p : L × L) (τ : SiegelUpperHalfSpace (Fin 2)) : cexp (π * I *
      (τ.val 0 0 * (‖μ + p.1‖ ^ 2 : ℝ) + 2 * τ.val 0 1 * ⟪μ + p.1, ν + p.2⟫ +
        τ.val 1 1 * (‖ν + p.2‖ ^ 2 : ℝ))) = fourierExp (g p) τ := by
    rw [fourierExp]
    congr 1
    simp only [g, Matrix.trace_fin_two, Matrix.mul_apply, Matrix.map_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Fin.sum_univ_two, Matrix.cons_val_one, val_one_zero]
    rw [← ofReal_ratCast, ← ofReal_ratCast, ← ofReal_ratCast, ha, hb, hd,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    push_cast
    ring1
  have hpd (p : L × L) (hp : wedgeQuadForm c A (μ + p.1) (ν + p.2) ≠ 0) :
      (g p : Matrix (Fin 2) (Fin 2) ℚ).PosDef := by
    refine Matrix.posDef_iff_dotProduct_mulVec.mpr
      ⟨Matrix.isHermitian_iff_isSymm.mpr (g p).2.1, fun v hv ↦ ?_⟩
    have hv' : (v 0 : ℝ) ≠ 0 ∨ (v 1 : ℝ) ≠ 0 := by
      rcases Function.ne_iff.mp hv with ⟨i, hi⟩
      fin_cases i
      exacts [Or.inl (Rat.cast_ne_zero.mpr hi), Or.inr (Rat.cast_ne_zero.mpr hi)]
    have e : ((star v ⬝ᵥ (g p : Matrix (Fin 2) (Fin 2) ℚ) *ᵥ v : ℚ) : ℝ) =
        ‖(v 0 : ℝ) • (μ + p.1) + (v 1 : ℝ) • (ν + p.2)‖ ^ 2 / 2 := by
      simp only [g, dotProduct, star_trivial, Matrix.mulVec, Matrix.of_apply, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, Rat.cast_add, Rat.cast_mul]
      rw [ha, hb, hd, norm_smul_add_smul_sq, real_inner_self_eq_norm_sq,
        real_inner_self_eq_norm_sq]
      ring1
    have h₀ : (v 0 : ℝ) • (μ + p.1) + (v 1 : ℝ) • (ν + p.2) ≠ 0 :=
      fun h ↦ hp (wedgeQuadForm_eq_zero_of_smul_add_smul_eq_zero hA hv' h)
    have h₁ : (0 : ℝ) < ‖(v 0 : ℝ) • (μ + p.1) + (v 1 : ℝ) • (ν + p.2)‖ ^ 2 / 2 := by
      positivity
    exact_mod_cast e ▸ h₁
  refine ⟨fun n ↦ ∑' p : g ⁻¹' {n}, (wedgeQuadForm c A (μ + p.1.1) (ν + p.1.2) : ℂ),
    fun τ φ ↦ ?_, fun n hn ↦ ?_⟩
  · have hφ (z : ℂ) : φ z = z * φ 1 := by
      rw [← smul_eq_mul, ← φ.map_smul, smul_eq_mul, mul_one]
    rw [hφ]
    refine (((summable_cosetPairTheta L L _ μ ν τ norm_wedgeQuadForm_le).hasSum.tsum_fiberwise
      g).mul_right (φ 1)).congr_fun fun n ↦ ?_
    rw [hφ, ← mul_assoc, ← tsum_mul_left]
    refine congrArg (· * φ 1) (tsum_congr fun p ↦ ?_)
    rw [hg, (p.2 : g p.1 = n), mul_comm]
  · by_contra h
    refine hn ((tsum_congr fun p ↦ ?_).trans tsum_zero)
    by_contra hp
    exact h ((p.2 : g p.1 = n) ▸ hpd p.1 (by exact_mod_cast hp))

variable (c A) in
/-- The space `V` spanned by the theta series `Θ_{μ,ν}` of degree 2 of the pairs of cosets of `L` in
its dual `L^∨` with the coefficient `H(x, y) = ∑ᵢ cᵢ ⟪x, Aᵢ y⟫²`. -/
noncomputable def cosetPairThetaSpan : Submodule ℂ (SiegelUpperHalfSpace (Fin 2) → ℂ) :=
  Submodule.span ℂ (Set.range fun n : dual L × dual L ↦
    cosetPairTheta L L (fun x y ↦ wedgeQuadForm c A x y) n.1 n.2)

lemma cosetPairTheta_mem_cosetPairThetaSpan (hμ : μ ∈ dual L) (hν : ν ∈ dual L) :
    cosetPairTheta L L (fun x y ↦ wedgeQuadForm c A x y) μ ν ∈ cosetPairThetaSpan L c A :=
  Submodule.subset_span ⟨(⟨μ, hμ⟩, ⟨ν, hν⟩), rfl⟩

variable [FiniteDimensional ℝ E] [DiscreteTopology L] [IsZLattice ℝ L] in
/-- **The functions of `V` have positive definite Fourier expansions**, for an integral lattice. -/
lemma exists_hasSiegelFourierExpansion_of_mem_cosetPairThetaSpan (hL : IsIntegral L)
    (hA : ∀ i y, ⟪y, A i y⟫ = 0) (hF : F ∈ cosetPairThetaSpan L c A) :
    ∃ a : dualLattice (⊥ : Subgroup (Matrix.symplecticGroup (Fin 2) ℚ)) → ℂ,
      HasSiegelFourierExpansion ⊥ F a ∧ ∀ n, a n ≠ 0 → (n : Matrix (Fin 2) (Fin 2) ℚ).PosDef := by
  induction hF using Submodule.span_induction with
  | mem F hF =>
    rcases hF with ⟨n, rfl⟩
    exact exists_hasSiegelFourierExpansion_cosetPairTheta L n.1 n.2 hL hA n.1.2 n.2.2
  | zero => exact ⟨0, fun _ _ ↦ by simp, fun _ h ↦ (h rfl).elim⟩
  | add F G _ _ hF hG =>
    rcases hF with ⟨a, ha, ha'⟩
    rcases hG with ⟨b, hb, hb'⟩
    refine ⟨a + b, ha.add hb, fun n h ↦ ?_⟩
    by_cases h' : a n = 0
    · exact hb' n (by simpa [h'] using h)
    · exact ha' n h'
  | smul r F _ hF =>
    rcases hF with ⟨a, ha, ha'⟩
    exact ⟨r • a, ha.const_smul r, fun n h ↦ ha' n (right_ne_zero_of_mul h)⟩

private lemma slash_mem_cosetPairThetaSpan_of_forall
    (h : ∀ n : dual L × dual L, slash (TauCeti.detPowerRep ℂ 2 w) g
      (cosetPairTheta L L (fun x y ↦ wedgeQuadForm c A x y) n.1 n.2) ∈ cosetPairThetaSpan L c A)
    (hF : F ∈ cosetPairThetaSpan L c A) :
    slash (TauCeti.detPowerRep ℂ 2 w) g F ∈ cosetPairThetaSpan L c A := by
  induction hF using Submodule.span_induction with
  | mem F hF =>
    rcases hF with ⟨n, rfl⟩
    exact h n
  | zero =>
    rw [slash_zero]
    exact zero_mem _
  | add F G _ _ hF hG =>
    rw [slash_add]
    exact add_mem hF hG
  | smul r F _ hF =>
    rw [slash_smul]
    exact Submodule.smul_mem _ r hF

private lemma slash_siegelParabolic_mem (hL : IsEven L) (hA : ∀ i y, ⟪y, A i y⟫ = 0)
    (hγ : γ ∈ siegelParabolic (Fin 2) ℤ) (hF : F ∈ cosetPairThetaSpan L c A) :
    slash (TauCeti.detPowerRep ℂ 2 w) (map (Int.castRingHom ℝ) γ) F ∈ cosetPairThetaSpan L c A := by
  refine slash_mem_cosetPairThetaSpan_of_forall L (fun n ↦ ?_) hF
  have hD : (γ.1.toBlocks₂₂.map (Int.castRingHom ℂ)).det ≠ 0 := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, eq_intCast, Int.cast_ne_zero,
      ← Matrix.det_transpose]
    exact (Matrix.isUnit_det_of_left_inverse (toBlocks₁₁_mul_transpose_toBlocks₂₂ hγ)).ne_zero
  rw [slash_eq_div_smul hD (fun τ ↦ by rw [denom_of_mem_siegelParabolic τ hγ])
    fun τ ↦ cosetPairTheta_smul_of_mem_siegelParabolic L _ _ τ hL hA n.1.2 n.2.2 hγ]
  exact Submodule.smul_mem _ _ (cosetPairTheta_mem_cosetPairThetaSpan L _ _
    (add_mem (zsmul_mem n.1.2 _) (zsmul_mem n.2.2 _))
      (add_mem (zsmul_mem n.1.2 _) (zsmul_mem n.2.2 _)))

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [DiscreteTopology L]
  [IsZLattice ℝ L] in
private lemma slash_partialInversion_inv_mem (hk : finrank ℝ E = 2 * k) (hL : IsIntegral L)
    (hA : ∀ i y, ⟪y, A i y⟫ = 0) (hH : ∀ y, ∑ i, c i * ‖A i y‖ ^ 2 = 0) (n : dual L × dual L) :
    slash (TauCeti.detPowerRep ℂ 2 (k + 2 : ℕ)) (map (Int.castRingHom ℝ) partialInversion⁻¹)
      (cosetPairTheta L L (fun x y ↦ wedgeQuadForm c A x y) n.1 n.2) ∈
        cosetPairThetaSpan L c A := by
  have : Finite (DiscriminantGroup L) := hL.finite_discriminantGroup
  have : Fintype (DiscriminantGroup L) := Fintype.ofFinite _
  have ha : -(covolume L : ℂ) / I ^ (k + 2) ≠ 0 :=
    div_ne_zero (neg_ne_zero.mpr (ofReal_ne_zero.mpr (covolume_pos L).ne'))
      (pow_ne_zero _ I_ne_zero)
  have e : cosetPairTheta (dual L) L
      (fun m y ↦ cexp (2 * π * I * ⟪(n.1 : E), m⟫) * wedgeQuadForm c A m y) 0 n.2 =
        ∑ δ : DiscriminantGroup L, cexp (2 * π * I * ⟪(n.1 : E), (Quotient.out δ : dual L)⟫) •
          cosetPairTheta L L (fun x y ↦ wedgeQuadForm c A x y) (Quotient.out δ : dual L) n.2 := by
    ext Z
    rw [cosetPairTheta_dual_eq_tsum L _ _ Z hL n.1.2 norm_wedgeQuadForm_le, tsum_fintype,
      Finset.sum_apply]
    simp
  rw [← inv_smul_smul₀ ha (cosetPairTheta L L _ _ _),
    ← slash_partialInversion_cosetPairTheta_dual L _ _ hk hA hH, slash_smul, ← slash_mul, map_inv,
    mul_inv_cancel, slash_one, e]
  exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun δ _ ↦ Submodule.smul_mem _ _
    (cosetPairTheta_mem_cosetPairThetaSpan L _ _ (Quotient.out δ).2 n.2.2))

private lemma partialInversion_mul_self_mem :
    partialInversion * partialInversion ∈ siegelParabolic (Fin 2) ℤ := by
  rw [← embedFirst_S, ← map_mul, ModularGroup.S_mul_S_eq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [embedFirst]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [DiscreteTopology L]
  [IsZLattice ℝ L] (γ) in
/-- **The span `V` of the theta series of the pairs of cosets is stable under `Sp(4, ℤ)`**, for the
slash operators of weight `k + 2`, for an even lattice `L` of rank `2k`: `V` is stable under the
Siegel parabolic subgroup `P(ℤ)` (`cosetPairTheta_smul_of_mem_siegelParabolic`) and under `J₁` and
`J₁⁻¹` (`slash_partialInversion_cosetPairTheta_dual` and `cosetPairTheta_dual_eq_tsum`), which
generate `Sp(4, ℤ)`. -/
lemma slash_mem_cosetPairThetaSpan (hk : finrank ℝ E = 2 * k) (hL : IsEven L)
    (hA : ∀ i y, ⟪y, A i y⟫ = 0) (hH : ∀ y, ∑ i, c i * ‖A i y‖ ^ 2 = 0)
    (hF : F ∈ cosetPairThetaSpan L c A) :
    slash (TauCeti.detPowerRep ℂ 2 (k + 2 : ℕ)) (map (Int.castRingHom ℝ) γ) F ∈
      cosetPairThetaSpan L c A := by
  have hJ (F : SiegelUpperHalfSpace (Fin 2) → ℂ) (hF : F ∈ cosetPairThetaSpan L c A) :
      slash (TauCeti.detPowerRep ℂ 2 (k + 2 : ℕ)) (map (Int.castRingHom ℝ) partialInversion⁻¹) F ∈
        cosetPairThetaSpan L c A :=
    slash_mem_cosetPairThetaSpan_of_forall L
      (slash_partialInversion_inv_mem L hk hL.isIntegral hA hH) hF
  let S : Subgroup (Matrix.symplecticGroup (Fin 2) ℤ) :=
    { carrier := {γ | ∀ F ∈ cosetPairThetaSpan L c A,
        slash (TauCeti.detPowerRep ℂ 2 (k + 2 : ℕ)) (map (Int.castRingHom ℝ) γ) F ∈
          cosetPairThetaSpan L c A ∧
        slash (TauCeti.detPowerRep ℂ 2 (k + 2 : ℕ)) (map (Int.castRingHom ℝ) γ⁻¹) F ∈
          cosetPairThetaSpan L c A}
      mul_mem' := fun {g h} hg hh F hF ↦ ⟨by
          rw [map_mul, slash_mul]
          exact (hh _ (hg F hF).1).1, by
          rw [mul_inv_rev, map_mul, slash_mul]
          exact (hg _ (hh F hF).2).2⟩
      one_mem' := fun F hF ↦ ⟨by rwa [map_one, slash_one], by rwa [inv_one, map_one, slash_one]⟩
      inv_mem' := fun {g} hg F hF ↦ ⟨(hg F hF).2, by
          rw [inv_inv]
          exact (hg F hF).1⟩ }
  have hS : S = ⊤ := by
    refine eq_top_iff.mpr (closure_insert_partialInversion_eq_top ▸
      (Subgroup.closure_le S).mpr (Set.insert_subset (fun F hF ↦ ⟨?_, hJ F hF⟩)
        fun _ hp _ hF ↦ ⟨slash_siegelParabolic_mem L hL hA hp hF,
          slash_siegelParabolic_mem L hL hA (inv_mem hp) hF⟩))
    rw [← inv_mul_cancel_left partialInversion partialInversion, map_mul, slash_mul]
    exact slash_siegelParabolic_mem L hL hA partialInversion_mul_self_mem (hJ F hF)
  exact ((hS ▸ Subgroup.mem_top γ : γ ∈ S) F hF).1

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [DiscreteTopology L]
  [IsZLattice ℝ L] in
/-- **The theta series of degree 2 of the pairs of cosets with a pluriharmonic coefficient satisfy
the cusp condition**: for an even lattice `L` of rank `2k`, every `F ∈ V` has `Φ(F ∣_{k+2} γ) = 0`
for every `γ ∈ Sp(4, ℚ)`. Write `γ = gp` with `g ∈ Sp(4, ℤ)` and `p` in the Siegel parabolic
subgroup: `F ∣ g ∈ V` has a positive definite Fourier expansion. -/
lemma isCuspForm_of_mem_cosetPairThetaSpan (hk : finrank ℝ E = 2 * k) (hL : IsEven L)
    (hA : ∀ i y, ⟪y, A i y⟫ = 0) (hH : ∀ y, ∑ i, c i * ‖A i y‖ ^ 2 = 0)
    (hF : F ∈ cosetPairThetaSpan L c A) : IsCuspForm (TauCeti.detPowerRep ℂ 2 (k + 2 : ℕ)) F := by
  intro γ
  rcases exists_mem_integral_inv_mul_mem_siegelParabolic γ with ⟨g, hg, hp⟩
  rcases Subgroup.mem_map.mp hg with ⟨g, -, rfl⟩
  rw [← mul_inv_cancel_left (map (Int.castRingHom ℚ) g) γ, map_mul, slash_mul,
    map_algebraMap_map_intCast]
  rcases exists_hasSiegelFourierExpansion_of_mem_cosetPairThetaSpan L hL.isIntegral hA
    (slash_mem_cosetPairThetaSpan L g hk hL hA hH hF) with ⟨_, ha, hpd⟩
  exact siegelOperatorVanishes_slash_of_posDef _ (map_mem_siegelParabolic hp) ha hpd

end SiegelUpperHalfSpace
