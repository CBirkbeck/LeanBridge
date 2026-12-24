import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Siegel.GritsenkoLiftSummable
import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Siegel.LatticeThetaInversion
import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Siegel.LatticeThetaSeries
import TauCeti.Analysis.Matrix.LDL
import TauCeti.LinearAlgebra.Matrix.PosDef.Basic

/-!
# Theta series of even lattices as Siegel modular forms of degree 2 on `Γ₀(N)`

Let `Q` be the Gram matrix of a positive definite even lattice of rank `2k`, that is `Q = U + Uᵀ`
for an integral matrix `U`, and let `N ≥ 1` be such that `NQ⁻¹` is even. The theta series
`θ_Q(Ω) = ∑_{X ∈ ℤ^{2k × 2}} e^{πi tr(XᵀQXΩ)}` of degree 2 is a Siegel modular form of weight `k` on
`Γ₀(N)` with a character `ψ` (Freitag, Andrianov), and this file proves it for `N ≤ 4`, given the
values of `ψ` on generators of `Γ₀(N)`:

* `θ_Q` is invariant under the Siegel parabolic subgroup `P(ℤ)`: for `γ = (A, B; 0, D)`,
  `γΩ = AΩAᵀ + BAᵀ`, the map `X ↦ XA` is a bijection of `ℤ^{2k × 2}`, and `tr(XᵀQXBAᵀ) ∈ 2ℤ`;
* `θ_Q(ι₁(1, 0; N, 1)Ω) = det(CΩ + D)^k θ_Q(Ω)`, by the law of the theta series of degree 2 of a
  lattice of level dividing `N`
  (`SiegelUpperHalfSpace.latticePairTheta_embedFirst_lowerUnipotent_smul`), as `θ_Q` is the theta
  series of degree 2 of a lattice with Gram matrix `Q`, built from a Cholesky factorisation of `Q`;
* `θ_Q` is holomorphic: grouping the terms by `(‖u‖²/2, ⟪u, v⟫, ‖v‖²/2) = (n, r, m)` writes it as
  `∑ c(n, r, m) e^{2πi(nτ + rz + mω)}` with coefficients supported on the positive semidefinite
  `(n, r/2; r/2, m)`.

As `P(ℤ)` and `ι₁(1, 0; N, 1)` generate `Γ₀(N)` for `N ≤ 4`, `θ_Q ∈ M_k(Γ₀(N), ψ)` as soon as
`ψ(γ) = det(D)^k` on `P(ℤ)` and `ψ(ι₁(1, 0; N, 1)) = 1`.

## Main results

* `SiegelUpperHalfSpace.isHolomorphic_latticePairTheta`: the theta series of degree 2 of an even
  lattice is holomorphic.
* `SiegelUpperHalfSpace.latticeTheta_one_eq_latticePairTheta`: `θ_Q` is the theta series of degree 2
  of a lattice with Gram matrix `Q`.
* `SiegelUpperHalfSpace.latticeTheta_smul_of_mem_siegelParabolic`: the invariance of `θ_Q` under
  `P(ℤ)`.
* `SiegelUpperHalfSpace.latticeTheta_embedFirst_lowerUnipotent_smul`: the law of `θ_Q` under
  `ι₁(1, 0; N, 1)`.
* `SiegelUpperHalfSpace.isHolomorphic_latticeTheta`: `θ_Q` is holomorphic.
* `SiegelUpperHalfSpace.latticeTheta_mem_modularForms`: `θ_Q ∈ M_k(Γ₀(N), ψ)` for `N ≤ 4`.

## References

* E. Freitag, *Siegelsche Modulfunktionen*, Grundlehren der mathematischen Wissenschaften 254,
  Springer, 1983.
* A. N. Andrianov, *Quadratic Forms and Hecke Operators*, Grundlehren der mathematischen
  Wissenschaften 286, Springer, 1987.
-/

open Complex Matrix Module Real SymplecticGroup SpecialLinearGroup TauCeti ZLattice

open scoped RealInnerProductSpace

namespace SiegelUpperHalfSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (L : Submodule ℤ E)
    (Ω : SiegelUpperHalfSpace (Fin 2)) {ι : Type*} [Fintype ι] {Q : Matrix ι ι ℚ}
    {U V : Matrix ι ι ℤ} {k N : ℕ} {b : Basis ι ℝ E}

variable [FiniteDimensional ℝ E] [DiscreteTopology L] in
/-- **The theta series of degree 2 of an even lattice is holomorphic** on `ℋ₂`: grouping the pairs
`(u,v) ∈ L × L` by `(‖u‖²/2, ⟪u, v⟫, ‖v‖²/2) = (n, r, m)` writes it as
`∑ c(n, r, m) e^{2πi(nτ + rz + mω)}`, with `c(n, r, m)` the number of such pairs, supported on the
positive semidefinite `(n, r/2; r/2, m)` by the Cauchy–Schwarz inequality. -/
lemma isHolomorphic_latticePairTheta (hL : IsEven L) : IsHolomorphic (latticePairTheta L L) := by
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
  have hs (Z : SiegelUpperHalfSpace (Fin 2)) : HasSum (fun c : ℤ × ℤ × ℤ ↦
      (Nat.card (g ⁻¹' {c}) : ℂ) * liftExp 1 c.1 c.2.1 c.2.2 Z) (latticePairTheta L L Z) := by
    refine ((summable_latticePairTheta L L Z).hasSum.tsum_fiberwise g).congr_fun fun c ↦ ?_
    rw [← nsmul_eq_mul, ← tsum_const]
    exact tsum_congr fun p ↦ by rw [hg, Set.mem_singleton_iff.mp p.2]
  have he : latticePairTheta L L = fun Z ↦ ∑' c : ℤ × ℤ × ℤ,
      (Nat.card (g ⁻¹' {c}) : ℂ) * liftExp 1 c.1 c.2.1 c.2.2 Z :=
    funext fun Z ↦ (hs Z).tsum_eq.symm
  rw [he]
  refine isHolomorphic_tsum_mul_liftExp (fun _ hc ↦ ?_) fun Z ↦ (hs Z).summable
  rw [Nat.cast_eq_zero, Nat.card_eq_zero]
  refine Or.inl ⟨fun p ↦ hc ?_⟩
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

private lemma exists_basis_inner_eq (hQ : Q.PosDef) :
    ∃ b : Basis ι ℝ (EuclideanSpace ℝ (Fin (Fintype.card ι))), ∀ i j, ⟪b i, b j⟫ = (Q i j : ℝ) := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  have hQ' : ((Q.map (Rat.cast : ℚ → ℝ)).submatrix e.symm e.symm).PosDef :=
    (Matrix.posDef_map_ratCast_iff.mpr hQ).submatrix e.symm.injective
  rcases hQ'.exists_isUpperTriangular_conjTranspose_mul_self_eq with ⟨B, -, -, hB⟩
  have hv (i j : ι) : ⟪(WithLp.toLp 2 fun m ↦ B m (e i) : EuclideanSpace ℝ (Fin (Fintype.card ι))),
      WithLp.toLp 2 fun m ↦ B m (e j)⟫ = (Q i j : ℝ) := by
    have h : ∑ m, B m (e i) * B m (e j) = (Q i j : ℝ) := by
      simpa [Matrix.mul_apply] using congrFun (congrFun hB (e i)) (e j)
    rw [EuclideanSpace.inner_toLp_toLp, star_trivial, ← h, dotProduct]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hli : LinearIndependent ℝ fun i ↦
      (WithLp.toLp 2 fun m ↦ B m (e i) : EuclideanSpace ℝ (Fin (Fintype.card ι))) := by
    refine linearIndependent_of_posDef_gram ?_
    convert Matrix.posDef_map_ratCast_iff (K := ℝ) |>.mpr hQ
    ext i j
    exact hv i j
  exact ⟨basisOfLinearIndependentOfCardEqFinrank' _ hli (by simp), fun i j ↦ by simpa using hv i j⟩

private lemma inner_equivFun_symm (hb : ∀ i j, ⟪b i, b j⟫ = (Q i j : ℝ)) (x y : ι → ℤ) :
    ⟪((b.restrictScalars ℤ).equivFun.symm x : E), (b.restrictScalars ℤ).equivFun.symm y⟫ =
      ∑ i, ∑ j, (x i : ℝ) * y j * Q i j := by
  simp only [Basis.equivFun_symm_apply, Submodule.coe_sum, Submodule.coe_smul,
    Basis.restrictScalars_apply, ← Int.cast_smul_eq_zsmul ℝ]
  rw [sum_inner]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [inner_sum]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [real_inner_smul_left, real_inner_smul_right, hb]
  ring1

/-- **The theta series of a Gram matrix is the theta series of degree 2 of the lattice** (LMFDB
`mf.siegel.theta_series`): if `b` is a basis of `E` with Gram matrix `Q`, then `θ_Q = Θ_{L,L}` for
the lattice `L` spanned by `b`, the columns `x, y` of `X ∈ ℤ^{ι × 2}` giving the vectors
`∑ xᵢ bᵢ, ∑ yᵢ bᵢ ∈ L`. -/
lemma latticeTheta_one_eq_latticePairTheta (hb : ∀ i j, ⟪b i, b j⟫ = (Q i j : ℝ)) :
    latticeTheta Q 1 Ω =
      latticePairTheta (Submodule.span ℤ (Set.range b)) (Submodule.span ℤ (Set.range b)) Ω := by
  let b' : Basis ι ℤ (Submodule.span ℤ (Set.range b)) := b.restrictScalars ℤ
  let e : Matrix ι (Fin 2) ℤ ≃ Submodule.span ℤ (Set.range b) × Submodule.span ℤ (Set.range b) :=
    (Matrix.of.symm.trans (Equiv.piComm _)).trans ((piFinTwoEquiv _).trans
      (b'.equivFun.symm.toEquiv.prodCongr b'.equivFun.symm.toEquiv))
  have he (X : Matrix ι (Fin 2) ℤ) :
      e X = (b'.equivFun.symm fun i ↦ X i 0, b'.equivFun.symm fun i ↦ X i 1) := rfl
  have hM (X : Matrix ι (Fin 2) ℤ) (a c : Fin 2) :
      ((X.map ((↑) : ℤ → ℂ))ᵀ * Q.map ((↑) : ℚ → ℂ) * X.map ((↑) : ℤ → ℂ)) a c =
        (⟪(b'.equivFun.symm fun i ↦ X i a : E), b'.equivFun.symm fun i ↦ X i c⟫ : ℂ) := by
    rw [inner_equivFun_symm hb]
    simp only [Matrix.mul_apply, transpose_apply, map_apply, Finset.sum_mul]
    push_cast
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring1
  rw [latticeTheta, latticePairTheta, ← e.tsum_eq]
  refine tsum_congr fun X ↦ ?_
  rw [map_one, one_mul, he]
  congr 1
  simp only [trace, Fin.sum_univ_two, diag_apply, Matrix.mul_apply, hM, val_one_zero]
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, real_inner_comm
    (b'.equivFun.symm fun i ↦ X i 0 : E) (b'.equivFun.symm fun i ↦ X i 1 : E)]
  ring1

private lemma isEven_span (hb : ∀ i j, ⟪b i, b j⟫ = (Q i j : ℝ)) (hU : Q = (U + Uᵀ).map (↑)) :
    IsEven (Submodule.span ℤ (Set.range b)) := by
  refine isEven_iff.mpr fun x hx ↦ ?_
  let c : ι → ℤ := (b.restrictScalars ℤ).equivFun ⟨x, hx⟩
  have hx' : x = ((b.restrictScalars ℤ).equivFun.symm c : E) := by
    rw [LinearEquiv.symm_apply_apply]
  have h : ∑ i, ∑ j, c i * c j * (U i j + U j i) = 2 * ∑ i, ∑ j, c i * c j * U i j := by
    simp only [mul_add, Finset.sum_add_distrib, two_mul]
    congr 1
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring1
  refine ⟨∑ i, ∑ j, c i * c j * U i j, ?_⟩
  rw [hx', ← real_inner_self_eq_norm_sq, inner_equivFun_symm hb]
  simpa [hU] using congrArg (Int.cast : ℤ → ℝ) h

variable [DecidableEq ι] in
private lemma level_dvd (hb : ∀ i j, ⟪b i, b j⟫ = (Q i j : ℝ)) (hU : Q = (U + Uᵀ).map (↑))
    (hV : (N : ℚ) • Q⁻¹ = (V + Vᵀ).map (↑)) : level (Submodule.span ℤ (Set.range b)) ∣ N := by
  refine (level_dvd_iff_gram (isEven_span hb hU).isIntegral (b.restrictScalars ℤ) N).mpr
    ⟨V + Vᵀ, fun i ↦ ⟨V i i, by simp⟩, ?_⟩
  have hg : (gram ℝ fun i ↦ (b.restrictScalars ℤ i : E)) = Q.map (Rat.castHom ℝ) := by
    ext i j
    simp [hb]
  rw [hg, ← Matrix.map_nonsing_inv]
  ext i j
  simpa using (congrArg (Rat.cast : ℚ → ℝ) (congrFun (congrFun hV i) j)).symm

private lemma map_transpose_mul_mul (hU : Q = (U + Uᵀ).map (↑)) (X : Matrix ι (Fin 2) ℤ) :
    (X.map ((↑) : ℤ → ℂ))ᵀ * Q.map ((↑) : ℚ → ℂ) * X.map ((↑) : ℤ → ℂ) =
      (Xᵀ * (U + Uᵀ) * X).map (Int.castRingHom ℂ) := by
  ext i j
  simp [hU, Matrix.mul_apply]

/-- **The theta series of an even lattice is invariant under the Siegel parabolic subgroup**: for
`γ = (A, B; 0, D) ∈ P(ℤ)`, `θ_Q(γΩ) = θ_Q(AΩAᵀ + BAᵀ) = θ_Q(Ω)`, since `X ↦ XA` is a bijection of
`ℤ^{ι × 2}` and `tr(XᵀQXBAᵀ) ∈ 2ℤ` for the even matrix `XᵀQX` and the symmetric integral matrix
`BAᵀ`. -/
lemma latticeTheta_smul_of_mem_siegelParabolic (hU : Q = (U + Uᵀ).map (↑))
    {γ : symplecticGroup (Fin 2) ℤ} (hγ : γ ∈ siegelParabolic (Fin 2) ℤ) :
    latticeTheta Q 1 (map (Int.castRingHom ℝ) γ • Ω) = latticeTheta Q 1 Ω := by
  have hS : (γ.1.toBlocks₁₂ * γ.1.toBlocks₁₁ᵀ)ᵀ = γ.1.toBlocks₁₂ * γ.1.toBlocks₁₁ᵀ := by
    rw [transpose_mul, transpose_transpose, toBlocks₁₂_mul_transpose_toBlocks₁₁ hγ]
  let e : Matrix ι (Fin 2) ℤ ≃ Matrix ι (Fin 2) ℤ :=
    { toFun X := X * γ.1.toBlocks₁₁
      invFun X := X * γ.1.toBlocks₂₂ᵀ
      left_inv X := by
        simp [Matrix.mul_assoc, toBlocks₁₁_mul_transpose_toBlocks₂₂ hγ]
      right_inv X := by
        simp [Matrix.mul_assoc, transpose_toBlocks₂₂_mul_toBlocks₁₁ hγ] }
  rw [latticeTheta, latticeTheta]
  refine (tsum_congr fun X ↦ ?_).trans (e.tsum_eq _)
  have h₁ : ((X * γ.1.toBlocks₁₁)ᵀ * (U + Uᵀ) * (X * γ.1.toBlocks₁₁)).map (Int.castRingHom ℂ) =
      (γ.1.toBlocks₁₁.map (Int.castRingHom ℂ))ᵀ * (Xᵀ * (U + Uᵀ) * X).map (Int.castRingHom ℂ) *
        γ.1.toBlocks₁₁.map (Int.castRingHom ℂ) := by
    rw [← transpose_map, ← Matrix.map_mul, ← Matrix.map_mul, transpose_mul]
    simp [Matrix.mul_assoc]
  have h₂ : (Xᵀ * (U + Uᵀ) * X * (γ.1.toBlocks₁₂ * γ.1.toBlocks₁₁ᵀ)).trace =
      2 * (Xᵀ * U * X * (γ.1.toBlocks₁₂ * γ.1.toBlocks₁₁ᵀ)).trace := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.add_mul, trace_add, two_mul, ← trace_transpose
      (Xᵀ * Uᵀ * X * _), transpose_mul, hS, trace_mul_comm]
    simp [Matrix.mul_assoc]
  rw [map_one, map_one, one_mul, one_mul, val_smul_of_mem_siegelParabolic Ω hγ,
    map_transpose_mul_mul hU, map_transpose_mul_mul hU]
  refine Complex.exp_eq_exp_iff_exists_int.mpr
    ⟨(Xᵀ * U * X * (γ.1.toBlocks₁₂ * γ.1.toBlocks₁₁ᵀ)).trace, ?_⟩
  rw [show e X = X * γ.1.toBlocks₁₁ from rfl, h₁, Matrix.mul_add, trace_add, ← Matrix.map_mul,
    ← AddMonoidHom.map_trace, h₂, ← Matrix.mul_assoc ((Xᵀ * (U + Uᵀ) * X).map (Int.castRingHom ℂ))
      (γ.1.toBlocks₁₁.map (Int.castRingHom ℂ) * Ω.val), trace_mul_comm, transpose_map]
  simp only [Matrix.mul_assoc, eq_intCast]
  push_cast
  ring1

variable [DecidableEq ι] in
/-- **The law of the theta series of an even lattice of level dividing `N` under `ι₁(1, 0; N, 1)`**:
if `Q = U + Uᵀ` is positive definite of size `2k` and `NQ⁻¹ = V + Vᵀ` is even, then
`θ_Q(ι₁(1, 0; N, 1)Ω) = det(CΩ + D)^k θ_Q(Ω) = (Nτ + 1)^k θ_Q(Ω)`. -/
lemma latticeTheta_embedFirst_lowerUnipotent_smul (hk : Fintype.card ι = 2 * k) (hQ : Q.PosDef)
    (hU : Q = (U + Uᵀ).map (↑)) (hV : (N : ℚ) • Q⁻¹ = (V + Vᵀ).map (↑)) :
    latticeTheta Q 1 (map (Int.castRingHom ℝ) (embedFirst (lowerUnipotent N)) • Ω) =
      (denom (map (Int.castRingHom ℝ) (embedFirst (lowerUnipotent N))) Ω.val).det ^ k *
        latticeTheta Q 1 Ω := by
  rcases exists_basis_inner_eq hQ with ⟨_, hb⟩
  rw [latticeTheta_one_eq_latticePairTheta _ hb, latticeTheta_one_eq_latticePairTheta _ hb]
  refine latticePairTheta_embedFirst_lowerUnipotent_smul _ Ω
    (by rw [finrank_euclideanSpace_fin, hk]) N fun μ hμ ↦ ?_
  rcases level_dvd_iff.mp (level_dvd hb hU hV) μ hμ with ⟨m, hm⟩
  exact ⟨m, mod_cast hm⟩

/-- **The theta series of degree 2 of an even Gram matrix is holomorphic** (LMFDB
`mf.siegel.theta_series`): for every positive definite `Q = U + Uᵀ`, `θ_Q` is holomorphic on `ℋ₂`,
as the theta series of degree 2 of a lattice with Gram matrix `Q`. -/
lemma isHolomorphic_latticeTheta (hQ : Q.PosDef) (hU : Q = (U + Uᵀ).map (↑)) :
    IsHolomorphic (latticeTheta Q 1 : SiegelUpperHalfSpace (Fin 2) → ℂ) := by
  rcases exists_basis_inner_eq hQ with ⟨_, hb⟩
  rw [show latticeTheta Q 1 = _ from funext fun Ω ↦ latticeTheta_one_eq_latticePairTheta Ω hb]
  exact isHolomorphic_latticePairTheta _ (isEven_span hb hU)

variable [DecidableEq ι] in
/-- **Theta series of even lattices are Siegel modular forms of degree 2 on `Γ₀(N)`** for
`1 ≤ N ≤ 4` (LMFDB `mf.siegel.theta_series`, `mf.siegel.family.gamma0_3`,
`mf.siegel.family.gamma0_3_psi_3`; Freitag, Andrianov): if `Q = U + Uᵀ` is positive definite of size
`2k` and `NQ⁻¹ = V + Vᵀ` is even, then `θ_Q ∈ M_k(Γ₀(N), ψ)` for every character `ψ` of `Γ₀(N)` with
`ψ(γ) = det(D)^k` on `P(ℤ)` and `ψ(ι₁(1, 0; N, 1)) = 1`, as these elements generate `Γ₀(N)`. -/
lemma latticeTheta_mem_modularForms (hN : 0 < N) (hN₄ : N ≤ 4) (hk : Fintype.card ι = 2 * k)
    (hQ : Q.PosDef) (hU : Q = (U + Uᵀ).map (↑)) (hV : (N : ℚ) • Q⁻¹ = (V + Vᵀ).map (↑))
    (ψ : Gamma0 (Fin 2) N →* ℂˣ) (hψ : ∀ p (hp : p ∈ siegelParabolic (Fin 2) ℤ),
      (ψ ⟨p, siegelParabolic_le_Gamma0 hp⟩ : ℂ) = (p.1.toBlocks₂₂.det : ℂ) ^ k)
    (hψ₁ : ψ ⟨embedFirst (lowerUnipotent N), embedFirst_lowerUnipotent_natCast_mem_Gamma0⟩ = 1) :
    latticeTheta Q 1 ∈ modularForms (detPowerRep ℂ 2 k) (Ibukiyama.gamma0 N) (ψ.comp
      ((Gamma0 (Fin 2) N).equivMapOfInjective _ map_intCast_injective).symm.toMonoidHom) := by
  have hle : Gamma0 (Fin 2) N ≤ slashCharStabilizer (detPowerRep ℂ 2 k) (latticeTheta Q 1)
      (Gamma0 (Fin 2) N) ψ := by
    refine (closure_insert_siegelParabolic_eq_Gamma0 hN hN₄).ge.trans
      ((Subgroup.closure_le _).mpr (Set.insert_subset ?_ fun p hp ↦ ?_))
    · refine ⟨embedFirst_lowerUnipotent_natCast_mem_Gamma0,
        (slash_eq_smul_iff _ _ _ _).mpr fun τ ↦ ?_⟩
      rw [hψ₁, Units.val_one, one_smul, detPowerRep_denomGL, zpow_natCast,
        latticeTheta_embedFirst_lowerUnipotent_smul τ hk hQ hU hV]
    · refine ⟨siegelParabolic_le_Gamma0 hp, (slash_eq_smul_iff _ _ _ _).mpr fun τ ↦ ?_⟩
      have hd : ((p.1.toBlocks₂₂.det * p.1.toBlocks₂₂.det : ℤ) : ℂ) = 1 :=
        mod_cast Int.isUnit_mul_self (isUnit_det_toBlocks₂₂ ⟨p, hp⟩)
      have hdet : (denom (map (Int.castRingHom ℝ) p) τ.val).det = (p.1.toBlocks₂₂.det : ℂ) := by
        rw [denom_of_mem_siegelParabolic τ hp, Int.cast_det]
        rfl
      rw [latticeTheta_smul_of_mem_siegelParabolic τ hU hp, hψ p hp, detPowerRep_denomGL, hdet,
        zpow_natCast, smul_eq_mul, ← mul_assoc, ← mul_pow, ← Int.cast_mul, hd, one_pow, one_mul]
  exact mem_modularForms_map_of_le_slashCharStabilizer _ _ _ ψ (isHolomorphic_latticeTheta hQ hU)
    hle

end SiegelUpperHalfSpace
