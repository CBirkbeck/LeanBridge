import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Siegel.LatticeThetaHarmonicCusp
import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Siegel.LatticeThetaModular

/-!
# Theta series of degree 2 with a pluriharmonic coefficient as Siegel cusp forms on `Γ₀(N)`

Let `L` be an even lattice of rank `2k` and level dividing `N`, and `H(x, y) = ∑ᵢ cᵢ ⟪x, Aᵢ y⟫²`
with skew `Aᵢ` and `∑ᵢ cᵢ ‖Aᵢ y‖² = 0`. The theta series
`Θ(Ω) = ∑_{x, y ∈ L} H(x, y) e^{πi(‖x‖²τ + 2⟪x, y⟫z + ‖y‖²ω)}` of degree 2 is a Siegel cusp form of
weight `k + 2` on `Γ₀(N)` for `N ≤ 4`, with every character `ψ` with `ψ(γ) = det(D)^{k+2}` on `P(ℤ)`
and `ψ(ι₁(1, 0; N, 1)) = 1`:

* `Θ` is invariant under `P(ℤ)` (`SiegelUpperHalfSpace.cosetPairTheta_smul_of_mem_siegelParabolic`);
* `Θ(ι₁(1, 0; N, 1)Ω) = det(CΩ + D)^{k+2} Θ(Ω)`, from the law under `J₁` at `Ω` and at
  `ι₁(1, 0; N, 1)Ω`, since `J₁ ι₁(1, 0; N, 1) = ι₁(1, -N; 0, 1) J₁` and the theta series of
  `L^∨ × L` is invariant under `τ ↦ τ - N`;
* `Θ` is holomorphic, grouping its terms by `(‖x‖²/2, ⟪x, y⟫, ‖y‖²/2)`;
* `Θ` satisfies the cusp condition (`SiegelUpperHalfSpace.isCuspForm_of_mem_cosetPairThetaSpan`).

For a positive definite even Gram matrix `Q = U + Uᵀ` with `NQ⁻¹ = V + Vᵀ` even, and a polynomial
`P(X) = ∑ᵢ tᵢ (xᵀMᵢy)²` in the columns `x, y` of `X` with antisymmetric `Mᵢ` that is pluriharmonic
with respect to `Q`, which holds exactly when `∑ᵢ tᵢ Mᵢᵀ Q⁻¹ Mᵢ = 0`, `θ_{Q,P}` is such a theta
series, of a lattice with Gram matrix `Q` and `Aᵢ` the operator with matrix `Q⁻¹Mᵢ` in a basis of
the lattice.

## Main results

* `SiegelUpperHalfSpace.cosetPairTheta_embedFirst_lowerUnipotent_smul`: the law under
  `ι₁(1, 0; N, 1)`.
* `SiegelUpperHalfSpace.isHolomorphic_cosetPairTheta`: `Θ` is holomorphic.
* `SiegelUpperHalfSpace.cosetPairTheta_mem_cuspForms`: `Θ ∈ S_{k+2}(Γ₀(N), ψ)` for `N ≤ 4`.
* `SiegelUpperHalfSpace.latticeTheta_eq_cosetPairTheta`: `θ_{Q,P} = Θ` for a lattice with Gram
  matrix `Q`.
* `SiegelUpperHalfSpace.isPluriharmonic_iff_sum_smul_eq_zero`: `P(X) = ∑ᵢ tᵢ (xᵀMᵢy)²` is
  pluriharmonic with respect to `Q` exactly when `∑ᵢ tᵢ Mᵢᵀ Q⁻¹ Mᵢ = 0`.
* `SiegelUpperHalfSpace.latticeTheta_mem_cuspForms`: `θ_{Q,P} ∈ S_{k+2}(Γ₀(N), ψ)` for `N ≤ 4`.

## References

* E. Freitag, *Siegelsche Modulfunktionen*, Grundlehren der mathematischen Wissenschaften 254,
  Springer, 1983.
* A. N. Andrianov, *Quadratic Forms and Hecke Operators*, Grundlehren der mathematischen
  Wissenschaften 286, Springer, 1987.
-/

open Complex Matrix Module MvPolynomial Real SymplecticGroup SpecialLinearGroup TauCeti ZLattice

open scoped RealInnerProductSpace

namespace SiegelUpperHalfSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K : Type*} [Fintype K]
    (L₁ L₂ L : Submodule ℤ E) (H : E → E → ℂ) (μ ν : E) (Ω : SiegelUpperHalfSpace (Fin 2))
    {c : K → ℝ} {A : K → E →L[ℝ] E} {ι : Type*} [Fintype ι] {b : Basis ι ℝ E} {Q R : Matrix ι ι ℚ}
    {U V : Matrix ι ι ℤ} {P : MvPolynomial (ι × Fin 2) ℂ} {t : K → ℚ} {M : K → Matrix ι ι ℚ}
    {k N : ℕ} (ψ : Gamma0 (Fin 2) N →* ℂˣ)

lemma cosetPairTheta_embedFirst_upperUnipotent_smul (n : ℤ)
    (hn : ∀ u ∈ L₁, ∃ m : ℤ, n * ‖μ + u‖ ^ 2 = 2 * m) :
    cosetPairTheta L₁ L₂ H μ ν (map (Int.castRingHom ℝ) (embedFirst (upperUnipotent n)) • Ω) =
      cosetPairTheta L₁ L₂ H μ ν Ω := by
  rw [cosetPairTheta, cosetPairTheta, val_embedFirst_upperUnipotent_smul]
  refine tsum_congr fun p ↦ congrArg _ (Complex.exp_eq_exp_iff_exists_int.mpr ?_)
  rcases hn p.1 p.1.2 with ⟨m, hm⟩
  have hm' : (n : ℂ) * (‖μ + p.1‖ : ℂ) ^ 2 = 2 * m := mod_cast hm
  refine ⟨m, ?_⟩
  simp only [Matrix.add_apply, of_apply, cons_val_zero, ofReal_pow, cons_val_one]
  linear_combination π * I * hm'

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [DiscreteTopology L]
  [IsZLattice ℝ L] in
/-- **The law of the theta series with a pluriharmonic coefficient under `ι₁(1, 0; n, 1)`**: for a
lattice `L` of rank `2k` with `n‖μ‖² ∈ 2ℤ` for every `μ ∈ L^∨`,
`Θ(ι₁(1, 0; n, 1)Ω) = (nτ + 1)^{k+2} Θ(Ω)`, from the law under `J₁` at `Ω` and at `ι₁(1, 0; n, 1)Ω`,
since `J₁ ι₁(1, 0; n, 1) = ι₁(1, -n; 0, 1) J₁` and the theta series of `L^∨ × L` is invariant under
`τ ↦ τ - n`. -/
lemma cosetPairTheta_embedFirst_lowerUnipotent_smul (hk : finrank ℝ E = 2 * k)
    (hA : ∀ i y, ⟪y, A i y⟫ = 0) (hH : ∀ y, ∑ i, c i * ‖A i y‖ ^ 2 = 0) (n : ℤ)
    (hn : ∀ μ ∈ dual L, ∃ m : ℤ, n * ‖μ‖ ^ 2 = 2 * m) :
    cosetPairTheta L L (fun x y ↦ wedgeQuadForm c A x y) 0 0
      (map (Int.castRingHom ℝ) (embedFirst (lowerUnipotent n)) • Ω) =
        (denom (map (Int.castRingHom ℝ) (embedFirst (lowerUnipotent n))) Ω.val).det ^ (k + 2) *
          cosetPairTheta L L (fun x y ↦ wedgeQuadForm c A x y) 0 0 Ω := by
  rw [cosetPairTheta_eq_partialInversion L 0 0 _ hk hA hH,
    cosetPairTheta_eq_partialInversion L 0 0 Ω hk hA hH, ← mul_smul,
    map_partialInversion_mul_embedFirst_lowerUnipotent, mul_smul,
    cosetPairTheta_embedFirst_upperUnipotent_smul, div_eq_mul_inv, div_eq_mul_inv,
    inv_val_zero_zero_embedFirst_lowerUnipotent_smul]
  · ring1
  · intro u hu
    rcases hn u hu with ⟨m, hm⟩
    exact ⟨-m, by simp [hm]⟩

variable [FiniteDimensional ℝ E] [DiscreteTopology L] in
/-- **The theta series of degree 2 of an even lattice with the coefficient
`H(x, y) = ∑ᵢ cᵢ ⟪x, Aᵢ y⟫²` is holomorphic** on `ℋ₂`: grouping the pairs `(x, y) ∈ L × L` by
`(‖x‖²/2, ⟪x, y⟫, ‖y‖²/2) = (n, r, m)` writes it as `∑ c(n, r, m) e^{2πi(nτ + rz + mω)}`, with
`c(n, r, m)` the sum of `H(x, y)` over these pairs, supported on the positive semidefinite
`(n, r/2; r/2, m)`. -/
lemma isHolomorphic_cosetPairTheta (hL : IsEven L) :
    IsHolomorphic (cosetPairTheta L L (fun x y ↦ wedgeQuadForm c A x y) 0 0) := by
  let g : L × L → ℤ × ℤ × ℤ := fun p ↦
    (round (‖(p.1 : E)‖ ^ 2 / 2), round ⟪(p.1 : E), p.2⟫, round (‖(p.2 : E)‖ ^ 2 / 2))
  have hn (u : L) : ((round (‖(u : E)‖ ^ 2 / 2) : ℤ) : ℝ) = ‖(u : E)‖ ^ 2 / 2 := by
    rcases isEven_iff.mp hL u u.2 with ⟨_, hm⟩
    rw [hm, mul_div_cancel_left₀ _ two_ne_zero, round_intCast]
  have hr (u v : L) : ((round ⟪(u : E), v⟫ : ℤ) : ℝ) = ⟪(u : E), v⟫ := by
    rcases isIntegral_iff.mp hL.isIntegral u u.2 v v.2 with ⟨_, hm⟩
    rw [hm, round_intCast]
  have hg (Z : SiegelUpperHalfSpace (Fin 2)) (q : L × L) : cexp (π * I *
      (Z.val 0 0 * (‖(q.1 : E)‖ ^ 2 : ℝ) + 2 * Z.val 0 1 * ⟪(q.1 : E), q.2⟫ +
        Z.val 1 1 * (‖(q.2 : E)‖ ^ 2 : ℝ))) = liftExp 1 (g q).1 (g q).2.1 (g q).2.2 Z := by
    simp only [liftExp, g, ← ofReal_intCast, hn, hr]
    push_cast
    congr 1
    ring1
  have hs (Z : SiegelUpperHalfSpace (Fin 2)) : HasSum (fun n : ℤ × ℤ × ℤ ↦
      (∑' p : g ⁻¹' {n}, (wedgeQuadForm c A p.1.1 p.1.2 : ℂ)) * liftExp 1 n.1 n.2.1 n.2.2 Z)
        (cosetPairTheta L L (fun x y ↦ wedgeQuadForm c A x y) 0 0 Z) := by
    refine ((summable_cosetPairTheta L L _ 0 0 Z norm_wedgeQuadForm_le).hasSum.tsum_fiberwise
      g).congr_fun fun _ ↦ ?_
    rw [← tsum_mul_right]
    refine tsum_congr fun p ↦ ?_
    rw [zero_add, zero_add, hg, Set.mem_singleton_iff.mp p.2]
  have he : cosetPairTheta L L (fun x y ↦ wedgeQuadForm c A x y) 0 0 = fun Z ↦ ∑' n : ℤ × ℤ × ℤ,
      (∑' p : g ⁻¹' {n}, (wedgeQuadForm c A p.1.1 p.1.2 : ℂ)) * liftExp 1 n.1 n.2.1 n.2.2 Z :=
    funext fun Z ↦ (hs Z).tsum_eq.symm
  rw [he]
  refine isHolomorphic_tsum_mul_liftExp (fun n hn₀ ↦ ?_) fun Z ↦ (hs Z).summable
  suffices IsEmpty (g ⁻¹' {n}) from tsum_empty
  refine ⟨fun p ↦ hn₀ ?_⟩
  rw [← Set.mem_singleton_iff.mp p.2]
  have hcs : ⟪((p : L × L).1 : E), (p : L × L).2⟫ * ⟪((p : L × L).1 : E), (p : L × L).2⟫ ≤
      ‖((p : L × L).1 : E)‖ ^ 2 * ‖((p : L × L).2 : E)‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    exact real_inner_mul_inner_self_le _ _
  refine ⟨?_, ?_, ?_⟩
  · exact_mod_cast (div_nonneg (sq_nonneg _) zero_le_two).trans_eq (hn _).symm
  · exact_mod_cast (div_nonneg (sq_nonneg _) zero_le_two).trans_eq (hn _).symm
  · have h : ((g p).2.1 : ℝ) ^ 2 ≤ 4 * (g p).1 * ((1 : ℕ) * (g p).2.2) := by
      simp only [g, hn, hr]
      push_cast
      nlinarith
    exact_mod_cast h

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [DiscreteTopology L]
  [IsZLattice ℝ L] in
/-- **Theta series of degree 2 of even lattices with a pluriharmonic coefficient are Siegel cusp
forms on `Γ₀(N)`** for `1 ≤ N ≤ 4` (Freitag, Andrianov): for an even lattice `L` of rank `2k` and
level dividing `N`, and `H(x, y) = ∑ᵢ cᵢ ⟪x, Aᵢ y⟫²` with skew `Aᵢ` and `∑ᵢ cᵢ ‖Aᵢ y‖² = 0`,
`Θ ∈ S_{k+2}(Γ₀(N), ψ)` for every character `ψ` of `Γ₀(N)` with `ψ(γ) = det(D)^{k+2}` on `P(ℤ)` and
`ψ(ι₁(1, 0; N, 1)) = 1`. -/
lemma cosetPairTheta_mem_cuspForms (hN : 0 < N) (hN₄ : N ≤ 4) (hk : finrank ℝ E = 2 * k)
    (hL : IsEven L) (hlev : level L ∣ N) (hA : ∀ i y, ⟪y, A i y⟫ = 0)
    (hH : ∀ y, ∑ i, c i * ‖A i y‖ ^ 2 = 0) (hψ : ∀ p (hp : p ∈ siegelParabolic (Fin 2) ℤ),
      (ψ ⟨p, siegelParabolic_le_Gamma0 hp⟩ : ℂ) = (p.1.toBlocks₂₂.det : ℂ) ^ (k + 2))
    (hψ₁ : ψ ⟨embedFirst (lowerUnipotent N), embedFirst_lowerUnipotent_natCast_mem_Gamma0⟩ = 1) :
    cosetPairTheta L L (fun x y ↦ wedgeQuadForm c A x y) 0 0 ∈
      cuspForms (detPowerRep ℂ 2 (k + 2 : ℕ)) (Ibukiyama.gamma0 N) (ψ.comp
        ((Gamma0 (Fin 2) N).equivMapOfInjective _ map_intCast_injective).symm.toMonoidHom) := by
  refine ⟨?_, isCuspForm_of_mem_cosetPairThetaSpan L hk hL hA hH
    (cosetPairTheta_mem_cosetPairThetaSpan L 0 0 (zero_mem _) (zero_mem _))⟩
  have hle : Gamma0 (Fin 2) N ≤ slashCharStabilizer (detPowerRep ℂ 2 (k + 2 : ℕ))
      (cosetPairTheta L L (fun x y ↦ wedgeQuadForm c A x y) 0 0) (Gamma0 (Fin 2) N) ψ := by
    refine (closure_insert_siegelParabolic_eq_Gamma0 hN hN₄).ge.trans
      ((Subgroup.closure_le _).mpr (Set.insert_subset ?_ fun p hp ↦ ?_))
    · refine ⟨embedFirst_lowerUnipotent_natCast_mem_Gamma0,
        (slash_eq_smul_iff _ _ _ _).mpr fun τ ↦ ?_⟩
      rw [hψ₁, Units.val_one, one_smul, detPowerRep_denomGL, zpow_natCast,
        cosetPairTheta_embedFirst_lowerUnipotent_smul L τ hk hA hH N fun μ hμ ↦ ?_]
      rcases level_dvd_iff.mp hlev μ hμ with ⟨m, hm⟩
      exact ⟨m, mod_cast hm⟩
    · refine ⟨siegelParabolic_le_Gamma0 hp, (slash_eq_smul_iff _ _ _ _).mpr fun τ ↦ ?_⟩
      have hd : ((p.1.toBlocks₂₂.det * p.1.toBlocks₂₂.det : ℤ) : ℂ) = 1 :=
        mod_cast Int.isUnit_mul_self (isUnit_det_toBlocks₂₂ ⟨p, hp⟩)
      have hdet : (denom (map (Int.castRingHom ℝ) p) τ.val).det = (p.1.toBlocks₂₂.det : ℂ) := by
        rw [denom_of_mem_siegelParabolic τ hp, Int.cast_det]
        rfl
      rw [cosetPairTheta_smul_of_mem_siegelParabolic L 0 0 τ hL hA (zero_mem _) (zero_mem _) hp,
        hψ p hp, detPowerRep_denomGL, hdet, zpow_natCast, smul_eq_mul, ← mul_assoc, ← mul_pow,
        ← Int.cast_mul, hd, one_pow, one_mul]
      simp
  exact mem_modularForms_map_of_le_slashCharStabilizer _ _ _ ψ (isHolomorphic_cosetPairTheta L hL)
    hle

/-- **The theta series of a Gram matrix with a coefficient is the theta series of degree 2 of the
lattice with that coefficient** (LMFDB `mf.siegel.theta_series`): if `b` is a basis of `E` with Gram
matrix `Q` and `P(X) = H(x, y)` for the vectors `x = ∑ Xᵢ₀ bᵢ` and `y = ∑ Xᵢ₁ bᵢ` of every
`X ∈ ℤ^{ι × 2}`, then `θ_{Q,P} = Θ_{L,L;H}(0, 0)` for the lattice `L` spanned by `b`. -/
lemma latticeTheta_eq_cosetPairTheta (hb : ∀ i j, ⟪b i, b j⟫ = (Q i j : ℝ))
    (hP : ∀ X : Matrix ι (Fin 2) ℤ, eval (fun p ↦ (X p.1 p.2 : ℂ)) P =
      H (b.equivFun.symm fun i ↦ (X i 0 : ℝ)) (b.equivFun.symm fun i ↦ (X i 1 : ℝ))) :
    latticeTheta Q P =
      cosetPairTheta (Submodule.span ℤ (Set.range b)) (Submodule.span ℤ (Set.range b)) H 0 0 := by
  let b' : Basis ι ℤ (Submodule.span ℤ (Set.range b)) := b.restrictScalars ℤ
  let e : Matrix ι (Fin 2) ℤ ≃ Submodule.span ℤ (Set.range b) × Submodule.span ℤ (Set.range b) :=
    (Matrix.of.symm.trans (Equiv.piComm _)).trans ((piFinTwoEquiv _).trans
      (b'.equivFun.symm.toEquiv.prodCongr b'.equivFun.symm.toEquiv))
  have he (X : Matrix ι (Fin 2) ℤ) :
      e X = (b'.equivFun.symm fun i ↦ X i 0, b'.equivFun.symm fun i ↦ X i 1) := rfl
  have hc (x : ι → ℤ) : (b'.equivFun.symm x : E) = b.equivFun.symm fun i ↦ (x i : ℝ) := by
    simp only [b', Basis.equivFun_symm_apply, Submodule.coe_sum, Submodule.coe_smul,
      Basis.restrictScalars_apply, ← Int.cast_smul_eq_zsmul ℝ]
  have hM (X : Matrix ι (Fin 2) ℤ) (s t : Fin 2) :
      ((X.map ((↑) : ℤ → ℂ))ᵀ * Q.map ((↑) : ℚ → ℂ) * X.map ((↑) : ℤ → ℂ)) s t =
        (⟪(b'.equivFun.symm fun i ↦ X i s : E), b'.equivFun.symm fun i ↦ X i t⟫ : ℂ) := by
    rw [inner_equivFun_symm_eq_dotProduct _ _ hb, ← columnGram_apply]
    simp [columnGram, Matrix.mul_apply]
  ext Z
  rw [latticeTheta, cosetPairTheta, ← e.tsum_eq]
  refine tsum_congr fun X ↦ ?_
  simp only [he, zero_add]
  rw [hP]
  refine congrArg₂ (· * ·) (by rw [hc, hc]) (congrArg cexp ?_)
  simp only [trace, Fin.sum_univ_two, diag_apply, Matrix.mul_apply, hM, val_one_zero]
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, real_inner_comm
    (b'.equivFun.symm fun i ↦ X i 0 : E) (b'.equivFun.symm fun i ↦ X i 1 : E)]
  ring1

private lemma inner_eq_dotProduct (hb : ∀ i j, ⟪b i, b j⟫ = (Q i j : ℝ)) (x y : E) :
    ⟪x, y⟫ = b.equivFun x ⬝ᵥ (Q.map (Rat.castHom ℝ) *ᵥ b.equivFun y) := by
  have h : gram ℝ b = Q.map (Rat.castHom ℝ) := ext fun _ _ ↦ by simp [hb]
  rw [← h, ← star_trivial (b.equivFun x), star_dotProduct_gram_mulVec, b.sum_equivFun,
    b.sum_equivFun]

variable [FiniteDimensional ℝ E] [DecidableEq ι] (b Q R) in
/-- The operator with matrix `Q⁻¹R` in the basis `b`: if `b` has Gram matrix `Q`, then
`⟪x, A y⟫ = x̂ᵀ R ŷ` for the coordinates `x̂, ŷ` of `x, y` in `b`. -/
private noncomputable def gramOp : E →L[ℝ] E :=
  LinearMap.toContinuousLinearMap (toLin b b ((Q⁻¹ * R).map (Rat.castHom ℝ)))

variable [FiniteDimensional ℝ E] [DecidableEq ι] in
private lemma equivFun_gramOp (y : E) :
    b.equivFun (gramOp b Q R y) = (Q⁻¹ * R).map (Rat.castHom ℝ) *ᵥ b.equivFun y := by
  rw [gramOp, LinearMap.coe_toContinuousLinearMap', Basis.equivFun_apply, Matrix.repr_toLin]
  rfl

variable [FiniteDimensional ℝ E] [DecidableEq ι] in
private lemma inner_gramOp (hb : ∀ i j, ⟪b i, b j⟫ = (Q i j : ℝ)) (hQ : IsUnit Q.det) (x y : E) :
    ⟪x, gramOp b Q R y⟫ = b.equivFun x ⬝ᵥ (R.map (Rat.castHom ℝ) *ᵥ b.equivFun y) := by
  have h : Q * (Q⁻¹ * R) = R := Matrix.mul_nonsing_inv_cancel_left Q R hQ
  rw [inner_eq_dotProduct hb, equivFun_gramOp, mulVec_mulVec, ← Matrix.map_mul, h]

variable [FiniteDimensional ℝ E] [DecidableEq ι] in
private lemma sum_mul_norm_gramOp_sq (hb : ∀ i j, ⟪b i, b j⟫ = (Q i j : ℝ)) (hQ : IsUnit Q.det)
    (hQt : Qᵀ = Q) (htM : ∑ i, t i • ((M i)ᵀ * Q⁻¹ * M i) = 0) (y : E) :
    ∑ i, (t i : ℝ) * ‖gramOp b Q (M i) y‖ ^ 2 = 0 := by
  have hS : (Q⁻¹.map (Rat.castHom ℝ))ᵀ = Q⁻¹.map (Rat.castHom ℝ) := by
    rw [← transpose_map, transpose_nonsing_inv, hQt]
  have hT (T : Matrix ι ι ℝ) (v w : ι → ℝ) : (T *ᵥ v) ⬝ᵥ w = v ⬝ᵥ (Tᵀ *ᵥ w) := by
    rw [dotProduct_mulVec, vecMul_transpose]
  have hW (i : K) : ((M i)ᵀ * Q⁻¹ * M i).map (Rat.castHom ℝ) =
      ((M i).map (Rat.castHom ℝ))ᵀ * Q⁻¹.map (Rat.castHom ℝ) * (M i).map (Rat.castHom ℝ) := by
    rw [Matrix.map_mul, Matrix.map_mul, transpose_map]
  have h (i : K) : ‖gramOp b Q (M i) y‖ ^ 2 =
      b.equivFun y ⬝ᵥ (((M i)ᵀ * Q⁻¹ * M i).map (Rat.castHom ℝ) *ᵥ b.equivFun y) := by
    rw [hW, ← real_inner_self_eq_norm_sq, inner_gramOp hb hQ, equivFun_gramOp, Matrix.map_mul,
      ← mulVec_mulVec, hT, hS, hT, mulVec_mulVec, mulVec_mulVec]
  have h₀ : ∑ i, (t i : ℝ) • ((M i)ᵀ * Q⁻¹ * M i).map (Rat.castHom ℝ) = 0 := by
    ext a a'
    simpa using congrArg (Rat.cast : ℚ → ℝ) (congrFun (congrFun htM a) a')
  have e : ∑ i, (t i : ℝ) * ‖gramOp b Q (M i) y‖ ^ 2 = b.equivFun y ⬝ᵥ
      ((∑ i, (t i : ℝ) • ((M i)ᵀ * Q⁻¹ * M i).map (Rat.castHom ℝ)) *ᵥ b.equivFun y) := by
    simp [h, sum_mulVec, dotProduct_sum, smul_mulVec]
  rw [e, h₀, zero_mulVec, dotProduct_zero]

variable [DecidableEq ι] in
/-- **The pluriharmonic polynomials `∑ᵢ tᵢ (xᵀMᵢy)²`**: for a symmetric `Q` and antisymmetric `Mᵢ`,
`P(X) = ∑ᵢ tᵢ (xᵀMᵢy)²` in the columns `x, y` of `X` is pluriharmonic with respect to `Q` exactly
when `∑ᵢ tᵢ Mᵢᵀ Q⁻¹ Mᵢ = 0`: with `σ₀ = y` and `σ₁ = -x`, `∑_{a,b} (Q⁻¹)_{ab} ∂²P/∂X_{ai}∂X_{bj}` is
`2σᵢᵀ(∑ₖ tₖ Mₖᵀ Q⁻¹ Mₖ)σⱼ`, as `tr(Q⁻¹Mₖ) = 0`. -/
lemma isPluriharmonic_iff_sum_smul_eq_zero (hQ : Q.IsSymm) (hM : ∀ i, (M i)ᵀ = -M i)
    (hP : ∀ X : Matrix ι (Fin 2) ℤ, eval (fun p ↦ (X p.1 p.2 : ℂ)) P =
      ∑ i, (t i : ℂ) * (∑ a, ∑ a', (X a 0 : ℂ) * M i a a' * X a' 1) ^ 2) :
    IsPluriharmonic Q P ↔ ∑ i, t i • ((M i)ᵀ * Q⁻¹ * M i) = 0 := by
  let L (k : K) : MvPolynomial (ι × Fin 2) ℂ :=
    ∑ a, ∑ a', X (a, 0) * C (M k a a' : ℂ) * X (a', 1)
  let s (v : ι × Fin 2 → ℂ) : Fin 2 → ι → ℂ := ![fun c ↦ v (c, 1), fun c ↦ -v (c, 0)]
  let g : ℚ →+* ℂ := Rat.castHom ℂ
  have hP₀ : P = ∑ k, C (t k : ℂ) * L k ^ 2 := by
    refine funext_set (fun _ ↦ Set.range ((↑) : ℤ → ℂ))
      (fun _ ↦ Set.infinite_range_of_injective Int.cast_injective) fun x hx ↦ ?_
    choose z hz using Set.mem_univ_pi.mp hx
    rw [← funext hz]
    simpa [L] using hP (of fun a c ↦ z (a, c))
  have hM' (k : K) (a b : ι) : (M k a b : ℂ) = -M k b a := by
    exact_mod_cast (by simpa using congrFun (congrFun (hM k) b) a : M k a b = -M k b a)
  have h₁ (v : ι × Fin 2 → ℂ) (k : K) (b : ι) (j : Fin 2) :
      eval v (pderiv (b, j) (L k)) = ((M k).map g *ᵥ s v j) b := by
    fin_cases j <;> simp [L, s, Pi.single_apply, mulVec, dotProduct, hM' k _ b, mul_comm]
  have h₂ (v : ι × Fin 2 → ℂ) (k : K) (a b : ι) (i j : Fin 2) :
      eval v (pderiv (a, i) (pderiv (b, j) (L k))) = !![0, -1; 1, 0] i j * M k b a := by
    fin_cases i <;> fin_cases j <;> simp [L, Pi.single_apply, hM' k a b]
  have htr (k : K) (c : ℂ) : ∑ a, ∑ b, (Q⁻¹ a b : ℂ) * (c * M k b a) = 0 := by
    have h : (Q⁻¹ * M k)ᵀ.trace = (Q⁻¹ * M k).trace := trace_transpose _
    rw [transpose_mul, hM, transpose_nonsing_inv, hQ.eq, neg_mul, trace_neg, trace_mul_comm] at h
    have h' : (Q⁻¹ * M k).trace = 0 := by linarith
    have h'' : ∑ a, ∑ b, (Q⁻¹ a b : ℂ) * M k b a = 0 := by
      simpa [trace, Matrix.mul_apply] using congrArg ((↑) : ℚ → ℂ) h'
    simp [mul_left_comm _ c, ← Finset.mul_sum, h'']
  have hk (v : ι × Fin 2 → ℂ) (k : K) (i j : Fin 2) :
      ∑ a, ∑ b, (Q⁻¹ a b : ℂ) * eval v (pderiv (a, i) (pderiv (b, j) (C (t k : ℂ) * L k ^ 2))) =
        2 * t k * (((M k).map g *ᵥ s v i) ⬝ᵥ (Q⁻¹.map g *ᵥ ((M k).map g *ᵥ s v j))) := by
    have h (a b : ι) : eval v (pderiv (a, i) (pderiv (b, j) (C (t k : ℂ) * L k ^ 2))) =
        2 * t k * (((M k).map g *ᵥ s v i) a * ((M k).map g *ᵥ s v j) b) +
          2 * t k * eval v (L k) * !![0, -1; 1, 0] i j * M k b a := by
      simp [sq, h₁, h₂]
      ring1
    simp only [h, mul_add, Finset.sum_add_distrib, htr]
    simp [dotProduct, mulVec, Finset.mul_sum, mul_left_comm]
  have key (v : ι × Fin 2 → ℂ) (i j : Fin 2) :
      eval v (∑ a, ∑ b, (Q⁻¹ a b : ℂ) • pderiv (a, i) (pderiv (b, j) P)) =
        2 * (s v i ⬝ᵥ ((∑ k, t k • ((M k)ᵀ * Q⁻¹ * M k)).map g *ᵥ s v j)) := by
    have hT (k : K) : ((M k).map g *ᵥ s v i) ⬝ᵥ (Q⁻¹.map g *ᵥ ((M k).map g *ᵥ s v j)) =
        s v i ⬝ᵥ (((M k)ᵀ * Q⁻¹ * M k).map g *ᵥ s v j) := by
      rw [Matrix.map_mul, Matrix.map_mul, transpose_map, ← mulVec_mulVec, ← mulVec_mulVec,
        dotProduct_mulVec (s v i), vecMul_transpose]
    have hW : (∑ k, t k • ((M k)ᵀ * Q⁻¹ * M k)).map g =
        ∑ k, (t k : ℂ) • ((M k)ᵀ * Q⁻¹ * M k).map g := by
      ext a b
      simp [g]
    rw [hP₀, hW]
    simp only [map_sum, smul_eval, Finset.mul_sum, Finset.sum_comm (t := (Finset.univ : Finset K)),
      hk, hT, sum_mulVec, dotProduct_sum, smul_mulVec, dotProduct_smul, smul_eq_mul,
      mul_assoc (2 : ℂ)]
  refine ⟨fun h ↦ ?_, fun h i j ↦ MvPolynomial.funext fun v ↦ ?_⟩
  · ext a b
    refine Rat.cast_injective (α := ℂ) ?_
    have h' : eval (Pi.single (a, 1) 1 + Pi.single (b, 0) 1)
        (∑ a', ∑ b', (Q⁻¹ a' b' : ℂ) • pderiv (a', 0) (pderiv (b', 1) P)) = 0 := by
      rw [h 0 1, map_zero]
    have hs₀ : s (Pi.single (a, 1) 1 + Pi.single (b, 0) 1) 0 = Pi.single a 1 := by
      ext c
      simp [s, Pi.single_apply]
    have hs₁ : s (Pi.single (a, 1) 1 + Pi.single (b, 0) 1) 1 = -Pi.single b 1 := by
      ext c
      simp [s, Pi.single_apply]
    rw [key, hs₀, hs₁] at h'
    simpa [mulVec_neg] using h'
  · simp [key, h]

variable [DecidableEq ι] (t M) in
/-- **Theta series of even Gram matrices with a pluriharmonic coefficient of degree 2 in the minors
are Siegel cusp forms of degree 2 on `Γ₀(N)`** for `1 ≤ N ≤ 4` (LMFDB `mf.siegel.theta_series`,
`mf.siegel.family.gamma0_3`, `mf.siegel.family.gamma0_3_psi_3`; Freitag, Andrianov): if `Q = U + Uᵀ`
is positive definite of size `2k`, `NQ⁻¹ = V + Vᵀ` is even, and `P(X) = ∑ᵢ tᵢ (xᵀMᵢy)²` for the
columns `x, y` of `X`, with antisymmetric `Mᵢ`, is pluriharmonic with respect to `Q`, then
`θ_{Q,P} ∈ S_{k+2}(Γ₀(N), ψ)` for every character `ψ` of `Γ₀(N)` with `ψ(γ) = det(D)^{k+2}` on
`P(ℤ)` and `ψ(ι₁(1, 0; N, 1)) = 1`. -/
lemma latticeTheta_mem_cuspForms (hN : 0 < N) (hN₄ : N ≤ 4) (hk : Fintype.card ι = 2 * k)
    (hQ : Q.PosDef) (hU : Q = (U + Uᵀ).map (↑)) (hV : (N : ℚ) • Q⁻¹ = (V + Vᵀ).map (↑))
    (hM : ∀ i, (M i)ᵀ = -M i) (hPh : IsPluriharmonic Q P)
    (hP : ∀ X : Matrix ι (Fin 2) ℤ, eval (fun p ↦ (X p.1 p.2 : ℂ)) P =
      ∑ i, (t i : ℂ) * (∑ a, ∑ a', (X a 0 : ℂ) * M i a a' * X a' 1) ^ 2)
    (hψ : ∀ p (hp : p ∈ siegelParabolic (Fin 2) ℤ), (ψ ⟨p, siegelParabolic_le_Gamma0 hp⟩ : ℂ) =
      (p.1.toBlocks₂₂.det : ℂ) ^ (k + 2))
    (hψ₁ : ψ ⟨embedFirst (lowerUnipotent N), embedFirst_lowerUnipotent_natCast_mem_Gamma0⟩ = 1) :
    latticeTheta Q P ∈ cuspForms (detPowerRep ℂ 2 (k + 2 : ℕ)) (Ibukiyama.gamma0 N) (ψ.comp
      ((Gamma0 (Fin 2) N).equivMapOfInjective _ map_intCast_injective).symm.toMonoidHom) := by
  rcases hQ.exists_basis_inner_eq with ⟨b, hb⟩
  have hQu : IsUnit Q.det := isUnit_iff_ne_zero.mpr hQ.det_pos.ne'
  have hQt : Qᵀ = Q := (conjTranspose_eq_transpose_of_trivial Q).symm.trans hQ.isHermitian
  have htM : ∑ i, t i • ((M i)ᵀ * Q⁻¹ * M i) = 0 :=
    (isPluriharmonic_iff_sum_smul_eq_zero hQt hM hP).mp hPh
  have hA (i : K) (y : EuclideanSpace ℝ (Fin (Fintype.card ι))) : ⟪y, gramOp b Q (M i) y⟫ = 0 := by
    rw [inner_gramOp hb hQu]
    refine dotProduct_mulVec_self_eq_zero_of_transpose_eq_neg ?_ _
    rw [← transpose_map, hM, Matrix.map_neg _ (map_neg _)]
  have hP' (X : Matrix ι (Fin 2) ℤ) : eval (fun p ↦ (X p.1 p.2 : ℂ)) P =
      wedgeQuadForm (fun i ↦ (t i : ℝ)) (fun i ↦ gramOp b Q (M i))
        (b.equivFun.symm fun i ↦ (X i 0 : ℝ)) (b.equivFun.symm fun i ↦ (X i 1 : ℝ)) := by
    rw [hP, wedgeQuadForm]
    simp only [inner_gramOp hb hQu, LinearEquiv.apply_symm_apply, dotProduct, mulVec,
      Finset.mul_sum]
    simp [mul_assoc]
  rw [latticeTheta_eq_cosetPairTheta
    (fun x y ↦ wedgeQuadForm (fun i ↦ (t i : ℝ)) (fun i ↦ gramOp b Q (M i)) x y) hb hP']
  exact cosetPairTheta_mem_cuspForms _ ψ hN hN₄ (by rw [finrank_euclideanSpace_fin, hk])
    (isEven_span hb hU) (level_span_dvd hb hU hV) hA (sum_mul_norm_gramOp_sq hb hQu hQt htM) hψ hψ₁

end SiegelUpperHalfSpace
