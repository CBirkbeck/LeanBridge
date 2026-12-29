import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Siegel.GritsenkoLiftSummable
import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Siegel.LatticeThetaInversion
import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Siegel.LatticeThetaSeries
import TauCeti.Analysis.Matrix.LDL
import TauCeti.LinearAlgebra.Matrix.PosDef.CoordinateBound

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
* `θ_Q` is holomorphic, and so is `θ_{Q,P}(Ω) = ∑_X P(X) e^{πi tr(XᵀQXΩ)}` for every polynomial `P`
  and every positive definite rational `Q`: with `XᵀQX = (a, b; b, c)` the Gram matrix of the
  columns of `X`, the series converges absolutely, since `|P(X)| ≤ C(1 + |X|)^d` and
  `|X|² ≤ tr(XᵀQX) tr(Q⁻¹)`, for even `Q` grouping its terms by `(a/2, b, c/2) = (n, r, m)` writes
  it as `∑ c(n, r, m) e^{2πi(nτ + rz + mω)}` with coefficients supported on the positive
  semidefinite `(n, r/2; r/2, m)`, and in general `θ_{Q,P}(Ω) = θ_{sQ,P}(Ω/s)` for an integer
  `s > 0` with `sQ` even.

As `P(ℤ)` and `ι₁(1, 0; N, 1)` generate `Γ₀(N)` for `N ≤ 4`, `θ_Q ∈ M_k(Γ₀(N), ψ)` as soon as
`ψ(γ) = det(D)^k` on `P(ℤ)` and `ψ(ι₁(1, 0; N, 1)) = 1`.

## Main definitions

* `SiegelUpperHalfSpace.columnGram`: the Gram matrix `XᵀQX` of the columns of `X`.

## Main results

* `Matrix.PosDef.exists_basis_inner_eq`: a positive definite rational matrix is the Gram matrix of a
  basis of a Euclidean space.
* `SiegelUpperHalfSpace.isHolomorphic_latticePairTheta`: the theta series of degree 2 of an even
  lattice is holomorphic.
* `SiegelUpperHalfSpace.columnGram_apply`: the entry `xᵀQy` of `XᵀQX` for the columns `x, y` of `X`.
* `SiegelUpperHalfSpace.columnGram_self_nonneg`, `SiegelUpperHalfSpace.columnGram_comm`,
  `SiegelUpperHalfSpace.sq_columnGram_le`: `a, c ≥ 0`, symmetry, and `b² ≤ ac`.
* `SiegelUpperHalfSpace.map_transpose_mul_mul`, `SiegelUpperHalfSpace.columnGram_eq_dotProduct`,
  `SiegelUpperHalfSpace.two_le_columnGram`: for even `Q = U + Uᵀ`, `XᵀQX = Xᵀ(U + Uᵀ)X` is integral,
  and the norm of a nonzero column is `xᵀQx ≥ 2`.
* `SiegelUpperHalfSpace.summable_norm_eval_mul_rexp`: `∑_X |P(X)| e^{-ε tr(XᵀQX)} < ∞` for `ε > 0`.
* `SiegelUpperHalfSpace.summable_latticeTheta`: the series `θ_{Q,P}` converges absolutely.
* `SiegelUpperHalfSpace.latticeTheta_eq_tsum`: `θ_{Q,P}(Ω) = ∑_X P(X) e^{πi(aτ + 2bz + cω)}`.
* `SiegelUpperHalfSpace.isHolomorphic_latticeTheta`: `θ_{Q,P}` is holomorphic.
* `SiegelUpperHalfSpace.inner_equivFun_symm_eq_dotProduct`: a basis with Gram matrix `Q` has
  `⟪∑ xᵢ bᵢ, ∑ yᵢ bᵢ⟫ = xᵀQy`.
* `SiegelUpperHalfSpace.latticeTheta_one_eq_latticePairTheta`: `θ_Q` is the theta series of degree 2
  of a lattice with Gram matrix `Q`.
* `SiegelUpperHalfSpace.isEven_span`, `SiegelUpperHalfSpace.level_span_dvd`: that lattice is even,
  of level dividing `N` when `NQ⁻¹` is even.
* `SiegelUpperHalfSpace.latticeTheta_smul_of_mem_siegelParabolic`: the invariance of `θ_Q` under
  `P(ℤ)`.
* `SiegelUpperHalfSpace.latticeTheta_embedFirst_lowerUnipotent_smul`: the law of `θ_Q` under
  `ι₁(1, 0; N, 1)`.
* `SiegelUpperHalfSpace.latticeTheta_mem_modularForms`: `θ_Q ∈ M_k(Γ₀(N), ψ)` for `N ≤ 4`.

## References

* E. Freitag, *Siegelsche Modulfunktionen*, Grundlehren der mathematischen Wissenschaften 254,
  Springer, 1983.
* A. N. Andrianov, *Quadratic Forms and Hecke Operators*, Grundlehren der mathematischen
  Wissenschaften 286, Springer, 1987.
-/

open Complex Matrix Module MvPolynomial Real SymplecticGroup SpecialLinearGroup TauCeti ZLattice

open scoped Nat RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (L : Submodule ℤ E)
    {ι l : Type*} [Fintype ι] {Q : Matrix ι ι ℚ} {U V : Matrix ι ι ℤ} (X : Matrix ι l ℤ)
    {Y : Matrix ι (Fin 2) ℤ} (a a' : l) (x y : ι → ℤ) (P : MvPolynomial (ι × Fin 2) ℂ)
    (Ω : SiegelUpperHalfSpace (Fin 2)) {k N : ℕ} {b : Basis ι ℝ E} {ε : ℝ}

namespace Matrix.PosDef

/-- **A positive definite rational matrix is a Gram matrix**: a Cholesky factorisation `Q = BᵀB`
gives a basis `bᵢ` of `ℝⁿ`, `n = |ι|`, the columns of `B`, with `⟪bᵢ, bⱼ⟫ = Qᵢⱼ`. -/
lemma exists_basis_inner_eq (hQ : Q.PosDef) :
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

end Matrix.PosDef

namespace SiegelUpperHalfSpace

variable [FiniteDimensional ℝ E] [DiscreteTopology L] in
/-- **The theta series of degree 2 of an even lattice is holomorphic** on `ℋ₂`: grouping the pairs
`(u, v) ∈ L × L` by `(‖u‖²/2, ⟪u, v⟫, ‖v‖²/2) = (n, r, m)` writes it as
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

variable (Q) in
/-- The **Gram matrix** `XᵀQX` of the columns of `X ∈ ℤ^{ι × l}` for the rational form `Q`, with
real entries: the term of `X` in the theta series `θ_{Q,P}(Ω)` is `P(X) e^{πi tr(XᵀQXΩ)}`. -/
def columnGram : Matrix l l ℝ :=
  (X.map ((↑) : ℤ → ℝ))ᵀ * Q.map (↑) * X.map (↑)

/-- The entries `xᵀQy` of the Gram matrix of the columns. -/
lemma columnGram_apply :
    columnGram Q X a a' = (fun j ↦ (X j a : ℝ)) ⬝ᵥ Q.map (↑) *ᵥ fun j ↦ (X j a' : ℝ) :=
  mul_mul_apply _ _ _ a a'

/-- The diagonal entries `xᵀQx` of the Gram matrix are nonnegative. -/
lemma columnGram_self_nonneg (hQ : Q.PosDef) : 0 ≤ columnGram Q X a a := by
  simpa [columnGram_apply] using
    (Matrix.posDef_map_ratCast_iff.mpr hQ).posSemidef.dotProduct_mulVec_nonneg fun j ↦ (X j a : ℝ)

/-- The Gram matrix is symmetric. -/
lemma columnGram_comm (hQ : Q.IsSymm) : columnGram Q X a' a = columnGram Q X a a' := by
  have h : (Q.map ((↑) : ℚ → ℝ))ᵀ = Q.map (↑) := by
    rw [← transpose_map, hQ.eq]
  have h' : (columnGram Q X)ᵀ = columnGram Q X := by
    rw [columnGram, transpose_mul, transpose_mul, transpose_transpose, h, Matrix.mul_assoc]
  exact congrFun (congrFun h' a) a'

/-- **The Cauchy–Schwarz inequality** `(xᵀQy)² ≤ (xᵀQx)(yᵀQy)` for the Gram matrix. -/
lemma sq_columnGram_le (hQ : Q.PosDef) :
    columnGram Q X a a' ^ 2 ≤ columnGram Q X a a * columnGram Q X a' a' := by
  simpa [columnGram_apply, sq] using
    (Matrix.posDef_map_ratCast_iff.mpr hQ).star_dotProduct_mulVec_mul_le (fun j ↦ (X j a : ℝ))
      fun j ↦ (X j a' : ℝ)

variable {K : Type*} [DivisionRing K] [CharZero K] in
/-- For even `Q = U + Uᵀ`, the Gram matrix `XᵀQX` of the columns, with entries in a division ring of
characteristic zero, is the integral matrix `Xᵀ(U + Uᵀ)X`. -/
lemma map_transpose_mul_mul (hU : Q = (U + Uᵀ).map (↑)) :
    (X.map ((↑) : ℤ → K))ᵀ * Q.map ((↑) : ℚ → K) * X.map ((↑) : ℤ → K) =
      (Xᵀ * (U + Uᵀ) * X).map (Int.castRingHom K) := by
  ext i j
  simp [hU, Matrix.mul_apply]

private lemma mul_add_transpose_mul_self : (Xᵀ * (U + Uᵀ) * X) a a = 2 * (Xᵀ * U * X) a a := by
  have h : Xᵀ * Uᵀ * X = (Xᵀ * U * X)ᵀ := by
    simp [Matrix.mul_assoc]
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.add_apply, h, transpose_apply, two_mul]

/-- For even `Q = U + Uᵀ`, the entries `xᵀQy` of the Gram matrix are the integers `xᵀ(U + Uᵀ)y`. -/
lemma columnGram_eq_dotProduct (hU : Q = (U + Uᵀ).map (↑)) :
    columnGram Q X a a' = ((fun j ↦ X j a) ⬝ᵥ (U + Uᵀ) *ᵥ fun j ↦ X j a' : ℤ) := by
  rw [columnGram, map_transpose_mul_mul X hU, map_apply, mul_mul_apply]
  rfl

private lemma columnGram_self_eq_two_mul (hU : Q = (U + Uᵀ).map (↑)) :
    columnGram Q X a a = 2 * ((Xᵀ * U * X) a a : ℤ) := by
  rw [columnGram, map_transpose_mul_mul X hU, map_apply, mul_add_transpose_mul_self, eq_intCast,
    Int.cast_mul, Int.cast_two]

variable {X a} in
/-- **The nonzero columns of `X` have norms `xᵀQx ≥ 2`** for even positive definite `Q = U + Uᵀ`:
`xᵀQx = 2xᵀUx` is a positive even integer. -/
lemma two_le_columnGram (hQ : Q.PosDef) (hU : Q = (U + Uᵀ).map (↑)) (hX : (fun j ↦ X j a) ≠ 0) :
    2 ≤ columnGram Q X a a := by
  have hp : 0 < columnGram Q X a a := by
    rw [columnGram_apply]
    simpa using (Matrix.posDef_map_ratCast_iff.mpr hQ).dotProduct_mulVec_pos
      (x := fun j ↦ (X j a : ℝ)) fun h ↦ hX (funext fun j ↦ by simpa using congrFun h j)
  rw [columnGram_self_eq_two_mul X a hU] at hp ⊢
  have hm : 1 ≤ (Xᵀ * U * X) a a := mod_cast (by linarith : (0 : ℝ) < ((Xᵀ * U * X) a a : ℤ))
  exact_mod_cast (by omega : (2 : ℤ) ≤ 2 * (Xᵀ * U * X) a a)

private lemma trace_mul (hQ : Q.IsSymm) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    ((Y.map ((↑) : ℤ → ℂ))ᵀ * Q.map ((↑) : ℚ → ℂ) * Y.map ((↑) : ℤ → ℂ) * M).trace =
      columnGram Q Y 0 0 * M 0 0 + columnGram Q Y 0 1 * (M 0 1 + M 1 0) +
        columnGram Q Y 1 1 * M 1 1 := by
  have h (c d : Fin 2) : ((Y.map ((↑) : ℤ → ℂ))ᵀ * Q.map ((↑) : ℚ → ℂ) * Y.map ((↑) : ℤ → ℂ)) c d =
      columnGram Q Y c d := by
    simp [columnGram, Matrix.mul_apply]
  rw [trace_fin_two, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two, h, h,
    h, h, columnGram_comm Y 0 1 hQ]
  ring1

variable {σ : Type*} in
private lemma norm_eval_le (F : MvPolynomial σ ℂ) {R : ℝ} {t : σ → ℂ} (hR : 1 ≤ R)
    (ht : ∀ p, ‖t p‖ ≤ R) : ‖eval t F‖ ≤ (∑ m ∈ F.support, ‖F.coeff m‖) * R ^ F.totalDegree := by
  rw [eval_eq, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ hm ↦ ?_)
  rw [norm_mul, norm_prod]
  refine mul_le_mul_of_nonneg_left (((Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun p _ ↦
    (norm_pow _ _).trans_le (pow_le_pow_left₀ (norm_nonneg _) (ht p) _)).trans_eq
      (Finset.prod_pow_eq_pow_sum _ _ _)).trans (pow_le_pow_right₀ hR (le_totalDegree hm)))
        (norm_nonneg _)

private lemma one_add_pow_mul_rexp_le {c s : ℝ} (hc : 0 < c) (hs : 0 ≤ s) (K : ℕ) :
    (1 + s) ^ K * rexp (-c * s) ≤ K ! * rexp c / c ^ K := by
  have h : (c * (1 + s)) ^ K / K ! ≤ rexp (c * (1 + s)) :=
    Real.pow_div_factorial_le_exp _ (by positivity) K
  rw [div_le_iff₀ (by positivity), mul_pow] at h
  have h' : rexp (c * (1 + s)) * K ! * rexp (-c * s) = K ! * rexp c := by
    rw [mul_right_comm, ← Real.exp_add, mul_comm]
    congr 2
    ring1
  rw [le_div_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right h (Real.exp_pos (-c * s)).le]

private lemma abs_le_sq (m : ℤ) : |(m : ℝ)| ≤ (m : ℝ) ^ 2 := by
  exact_mod_cast (Int.natCast_natAbs m).symm.trans_le (Int.natAbs_le_self_sq m)

/-- **The theta series with polynomial coefficients converges absolutely**: for `ε > 0`,
`∑_X |P(X)| e^{-ε tr(XᵀQX)} < ∞`, since `|P(X)| ≤ C(1 + |X|)^d` and `|X|² ≤ tr(XᵀQX) tr(Q⁻¹)`. -/
lemma summable_norm_eval_mul_rexp (hQ : Q.PosDef) (hε : 0 < ε) : Summable
    fun X : Matrix ι (Fin 2) ℤ ↦ ‖eval (fun p ↦ (X p.1 p.2 : ℂ)) P‖ *
        rexp (-ε * (columnGram Q X 0 0 + columnGram Q X 1 1)) := by
  classical
  have hQr : (Q.map ((↑) : ℚ → ℝ)).PosDef := Matrix.posDef_map_ratCast_iff.mpr hQ
  let t : ℝ := |(Q.map ((↑) : ℚ → ℝ))⁻¹.trace| + 1
  have ht : 0 < t := by positivity
  let e : Matrix ι (Fin 2) ℤ ≃ (ι × Fin 2 → ℤ) := Matrix.of.symm.trans (Equiv.curry _ _ _).symm
  let r : ℕ := Fintype.card (ι × Fin 2) + 1
  let K : ℕ := P.totalDegree + r
  let C : ℝ := (∑ m ∈ P.support, ‖P.coeff m‖) * (K ! * rexp (ε / t) / (ε / t) ^ K)
  have key (X : Matrix ι (Fin 2) ℤ) :
      ‖eval (fun p ↦ (X p.1 p.2 : ℂ)) P‖ * rexp (-ε * (columnGram Q X 0 0 + columnGram Q X 1 1)) ≤
        C * ((1 + ‖e X‖) ^ r)⁻¹ := by
    have hx (a : Fin 2) : ∑ j, (X j a : ℝ) ^ 2 ≤ t * columnGram Q X a a := by
      have h : ∑ j, (X j a : ℝ) ^ 2 ≤ columnGram Q X a a * (Q.map ((↑) : ℚ → ℝ))⁻¹.trace := by
        rw [columnGram_apply]
        simpa only [dotProduct, ← sq] using
          hQr.dotProduct_self_le_dotProduct_mulVec_mul_trace_inv fun j ↦ (X j a : ℝ)
      nlinarith [mul_le_mul_of_nonneg_left ((le_abs_self ((Q.map ((↑) : ℚ → ℝ))⁻¹.trace)).trans
        (le_add_of_nonneg_right zero_le_one)) (columnGram_self_nonneg X a hQ)]
    have he (j : ι) (a : Fin 2) : e X (j, a) = X j a := rfl
    have hS : ∑ p, (e X p : ℝ) ^ 2 ≤ t * (columnGram Q X 0 0 + columnGram Q X 1 1) := by
      simp only [Fintype.sum_prod_type, he, Fin.sum_univ_two, Finset.sum_add_distrib]
      linarith [hx 0, hx 1]
    have hn : ‖e X‖ ≤ ∑ p, (e X p : ℝ) ^ 2 :=
      (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun p ↦ (Int.norm_eq_abs _).trans_le <|
        (abs_le_sq _).trans (Finset.single_le_sum (fun q _ ↦ sq_nonneg (e X q : ℝ))
          (Finset.mem_univ p))
    have hP : ‖eval (fun p ↦ (X p.1 p.2 : ℂ)) P‖ ≤
        (∑ m ∈ P.support, ‖P.coeff m‖) * (1 + ‖e X‖) ^ P.totalDegree :=
      norm_eval_le P (le_add_of_nonneg_right (norm_nonneg _)) fun p ↦ by
        rw [norm_intCast, ← Int.norm_eq_abs]
        exact (norm_le_pi_norm (e X) p).trans (le_add_of_nonneg_left zero_le_one)
    have hK : (1 + ∑ p, (e X p : ℝ) ^ 2) ^ K * rexp (-(ε / t) * ∑ p, (e X p : ℝ) ^ 2) ≤
        K ! * rexp (ε / t) / (ε / t) ^ K :=
      one_add_pow_mul_rexp_le (div_pos hε ht) (by positivity) K
    have h₁ : rexp (-ε * (columnGram Q X 0 0 + columnGram Q X 1 1)) ≤
        rexp (-(ε / t) * ∑ p, (e X p : ℝ) ^ 2) := by
      refine Real.exp_le_exp.mpr ?_
      have h :
          ε / t * ∑ p, (e X p : ℝ) ^ 2 ≤ ε / t * (t * (columnGram Q X 0 0 + columnGram Q X 1 1)) :=
        mul_le_mul_of_nonneg_left hS (div_pos hε ht).le
      rw [← mul_assoc, div_mul_cancel₀ _ ht.ne'] at h
      linarith
    have h₂ : (1 + ‖e X‖) ^ P.totalDegree * (1 + ‖e X‖) ^ r ≤ (1 + ∑ p, (e X p : ℝ) ^ 2) ^ K := by
      rw [← pow_add]
      exact pow_le_pow_left₀ (by positivity) (by linarith) K
    have h₃ : (∑ m ∈ P.support, ‖P.coeff m‖) * ((1 + ‖e X‖) ^ P.totalDegree * (1 + ‖e X‖) ^ r *
        rexp (-(ε / t) * ∑ p, (e X p : ℝ) ^ 2)) ≤ C :=
      mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right h₂ (Real.exp_pos _).le).trans hK)
        (Finset.sum_nonneg fun m (_ : m ∈ P.support) ↦ norm_nonneg (P.coeff m))
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right (mul_le_mul hP h₁ (Real.exp_pos _).le (by positivity))
      (by positivity : (0 : ℝ) ≤ (1 + ‖e X‖) ^ r)]
  refine e.symm.summable_iff.mp ((((summable_pi_int_one_add_norm_pow_inv (r := r)
    (by omega)).mul_left C).of_nonneg_of_le (fun _ ↦ mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)
      fun n ↦ ?_))
  simpa only [Function.comp_apply, Equiv.apply_symm_apply] using key (e.symm n)

private lemma norm_cexp_le (hQ : Q.PosDef) : ‖cexp (π * I *
    ((Y.map ((↑) : ℤ → ℂ))ᵀ * Q.map ((↑) : ℚ → ℂ) * Y.map ((↑) : ℤ → ℂ) * Ω.val).trace)‖ ≤
      rexp (-(π * decay Ω) * (columnGram Q Y 0 0 + columnGram Q Y 1 1)) := by
  have h : decay Ω * (columnGram Q Y 0 0 + columnGram Q Y 1 1) ≤
      columnGram Q Y 0 0 * (Ω.val 0 0).im + 2 * columnGram Q Y 0 1 * (Ω.val 0 1).im +
        columnGram Q Y 1 1 * (Ω.val 1 1).im :=
    decay_mul_add_le Ω (columnGram_self_nonneg Y 0 hQ) (columnGram_self_nonneg Y 1 hQ)
      (by nlinarith [sq_columnGram_le Y 0 1 hQ])
  rw [trace_mul hQ.isHermitian.isSymm, Ω.val_one_zero, norm_exp]
  refine Real.exp_le_exp.mpr ?_
  simp
  nlinarith [mul_le_mul_of_nonneg_left h pi_pos.le]

/-- **The theta series `θ_{Q,P}` converges absolutely** on `ℋ₂` (LMFDB `mf.siegel.theta_series`),
for every polynomial `P`. -/
lemma summable_latticeTheta (hQ : Q.PosDef) : Summable fun X : Matrix ι (Fin 2) ℤ ↦
    eval (fun p ↦ (X p.1 p.2 : ℂ)) P *
        cexp (π * I * ((X.map ((↑) : ℤ → ℂ))ᵀ * Q.map ((↑) : ℚ → ℂ) * X.map ((↑) : ℤ → ℂ) *
            Ω.val).trace) :=
  (summable_norm_eval_mul_rexp P hQ (mul_pos pi_pos (decay_pos Ω))).of_norm_bounded fun _ ↦ by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (norm_cexp_le Ω hQ) (norm_nonneg _)

/-- **The terms of `θ_{Q,P}` in terms of the Gram matrix** `XᵀQX = (a, b; b, c)` of the columns:
`θ_{Q,P}(Ω) = ∑_X P(X) e^{πi(aτ + 2bz + cω)}` at `Ω = (τ, z; z, ω)`. -/
lemma latticeTheta_eq_tsum (hQ : Q.IsSymm) : latticeTheta Q P Ω = ∑' X : Matrix ι (Fin 2) ℤ,
    eval (fun p ↦ (X p.1 p.2 : ℂ)) P *
        cexp (π * I * (columnGram Q X 0 0 * Ω.val 0 0 + 2 * columnGram Q X 0 1 * Ω.val 0 1 +
          columnGram Q X 1 1 * Ω.val 1 1)) :=
  tsum_congr fun _ ↦ by
    rw [trace_mul hQ, Ω.val_one_zero]
    congr 3
    ring1

private lemma isHolomorphic_latticeTheta_of_eq (hQ : Q.PosDef) (hU : Q = (U + Uᵀ).map (↑)) :
    IsHolomorphic (latticeTheta Q P : SiegelUpperHalfSpace (Fin 2) → ℂ) := by
  let g : Matrix ι (Fin 2) ℤ → ℤ × ℤ × ℤ := fun X ↦
    ((Xᵀ * U * X) 0 0, (Xᵀ * (U + Uᵀ) * X) 0 1, (Xᵀ * U * X) 1 1)
  have hG (X : Matrix ι (Fin 2) ℤ) (c d : Fin 2) :
      columnGram Q X c d = ((Xᵀ * (U + Uᵀ) * X) c d : ℝ) := by
    rw [columnGram, map_transpose_mul_mul X hU]
    rfl
  have hg (Z : SiegelUpperHalfSpace (Fin 2)) (X : Matrix ι (Fin 2) ℤ) : cexp (π * I *
      ((X.map ((↑) : ℤ → ℂ))ᵀ * Q.map ((↑) : ℚ → ℂ) * X.map ((↑) : ℤ → ℂ) * Z.val).trace) =
        liftExp 1 (g X).1 (g X).2.1 (g X).2.2 Z := by
    rw [trace_mul hQ.isHermitian.isSymm, Z.val_one_zero, liftExp, hG, hG, hG,
      mul_add_transpose_mul_self, mul_add_transpose_mul_self]
    push_cast
    congr 1
    ring1
  have hs (Z : SiegelUpperHalfSpace (Fin 2)) : HasSum (fun c : ℤ × ℤ × ℤ ↦
      (∑' X : g ⁻¹' {c}, eval (fun p ↦ ((X : Matrix ι (Fin 2) ℤ) p.1 p.2 : ℂ)) P) *
          liftExp 1 c.1 c.2.1 c.2.2 Z) (latticeTheta Q P Z) := by
    refine ((summable_latticeTheta P Z hQ).hasSum.tsum_fiberwise g).congr_fun fun c ↦ ?_
    rw [← tsum_mul_right]
    exact tsum_congr fun X ↦ by rw [hg, Set.mem_singleton_iff.mp X.2]
  rw [show latticeTheta Q P = _ from funext fun Z ↦ (hs Z).tsum_eq.symm]
  refine isHolomorphic_tsum_mul_liftExp (fun c hc ↦ ?_) fun Z ↦ (hs Z).summable
  have : IsEmpty (g ⁻¹' {c}) := by
    refine ⟨fun ⟨X, hX⟩ ↦ hc ?_⟩
    rw [← Set.mem_singleton_iff.mp hX]
    have h₀ : 0 ≤ columnGram Q X 0 0 := columnGram_self_nonneg X 0 hQ
    have h₁ : 0 ≤ columnGram Q X 1 1 := columnGram_self_nonneg X 1 hQ
    have h₂ : columnGram Q X 0 1 ^ 2 ≤ columnGram Q X 0 0 * columnGram Q X 1 1 :=
      sq_columnGram_le X 0 1 hQ
    rw [hG, mul_add_transpose_mul_self, Int.cast_nonneg_iff] at h₀ h₁
    rw [hG, hG, hG, mul_add_transpose_mul_self, mul_add_transpose_mul_self] at h₂
    have h₃ : ((Xᵀ * (U + Uᵀ) * X) 0 1) ^ 2 ≤ 2 * (Xᵀ * U * X) 0 0 * (2 * (Xᵀ * U * X) 1 1) := by
      exact_mod_cast h₂
    refine ⟨?_, ?_, ?_⟩
    · exact (by omega : (0 : ℤ) ≤ (Xᵀ * U * X) 0 0)
    · exact (by omega : (0 : ℤ) ≤ (Xᵀ * U * X) 1 1)
    · exact (by push_cast; linarith : ((Xᵀ * (U + Uᵀ) * X) 0 1) ^ 2 ≤
        4 * (Xᵀ * U * X) 0 0 * (((1 : ℕ) : ℤ) * (Xᵀ * U * X) 1 1))
  exact tsum_empty

/-- **The theta series of degree 2 with a polynomial coefficient is holomorphic** (LMFDB
`mf.siegel.theta_series`): for positive definite `Q` and any polynomial `P`,
`θ_{Q,P}(Ω) = θ_{sQ,P}(Ω/s)` for an integer `s > 0` with `sQ = U + Uᵀ` even, and grouping the terms
of `θ_{sQ,P}` by `(a/2, b, c/2)` for `XᵀsQX = (a, b; b, c)` writes it as a series
`∑ c(n, r, m) e^{2πi(nτ + rz + mω)}` with coefficients supported on the positive semidefinite
`(n, r/2; r/2, m)`. -/
lemma isHolomorphic_latticeTheta (hQ : Q.PosDef) :
    IsHolomorphic (latticeTheta Q P : SiegelUpperHalfSpace (Fin 2) → ℂ) := by
  rcases IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ)
    (fun p : ι × ι ↦ Q p.1 p.2) with ⟨m, hm⟩
  choose B hB using hm
  let s : ℚ := 2 * (m : ℤ) ^ 2
  let U : Matrix ι ι ℤ := of fun a b ↦ m * B (a, b)
  have hm₀ : ((m : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (nonZeroDivisors.coe_ne_zero m)
  have hs : 0 < s := by positivity
  have hU : s • Q = (U + Uᵀ).map (↑) := by
    ext a b
    have hB' (a b : ι) : (B (a, b) : ℚ) = (m : ℤ) * Q a b := by simpa using hB (a, b)
    simp [U, hB', hQ.isHermitian.isSymm.apply a b]
    ring1
  have h : IsHolomorphic (latticeTheta (s • Q) P : SiegelUpperHalfSpace (Fin 2) → ℂ) :=
    isHolomorphic_latticeTheta_of_eq P (hQ.smul hs) hU
  rw [isHolomorphic_iff_differentiableOn] at h ⊢
  let t : ℝ := (s : ℝ)⁻¹
  have hS (W : Fin 2 → Fin 2 → ℂ) : symmetrize ((t : ℂ) • W) = (t : ℂ) • symmetrize W := by
    ext a b
    simp [symmetrize, Function.swap]
    ring1
  have hmaps : Set.MapsTo (fun W : Fin 2 → Fin 2 → ℂ ↦ (t : ℂ) • W) (symmetrizePreimage (Fin 2))
      (symmetrizePreimage (Fin 2)) := fun W hW ↦ by
    have hW' : ((symmetrize W).map im).PosDef := hW
    have h' : ((t : ℂ) • symmetrize W).map im = t • (symmetrize W).map im := by
      ext a b
      exact im_ofReal_mul _ _
    rw [symmetrizePreimage, Set.mem_ofPred_eq, hS, h']
    exact hW'.smul (inv_pos.mpr (Rat.cast_pos.mpr hs))
  have hQs : (s • Q).map ((↑) : ℚ → ℂ) = (s : ℂ) • Q.map (↑) := by
    ext a b
    simp
  have hts : (t : ℂ) * s = 1 := by
    simp [t, hs.ne']
  refine (h.comp (differentiable_id.const_smul (t : ℂ)).differentiableOn hmaps).congr fun W hW ↦ ?_
  rw [extend_of_mem _ hW, Function.comp_apply, Pi.smul_apply, id, extend_of_mem _ (hmaps hW)]
  refine tsum_congr fun X ↦ ?_
  simp only [hQs, hS, Matrix.mul_smul, Matrix.smul_mul, smul_smul, hts, one_smul]

/-- **The inner products in the lattice spanned by a basis with Gram matrix `Q`**: for `x, y ∈ ℤ^ι`,
`⟪∑ xᵢ bᵢ, ∑ yᵢ bᵢ⟫ = xᵀQy`. -/
lemma inner_equivFun_symm_eq_dotProduct (hb : ∀ i j, ⟪b i, b j⟫ = (Q i j : ℝ)) :
    ⟪((b.restrictScalars ℤ).equivFun.symm x : E), (b.restrictScalars ℤ).equivFun.symm y⟫ =
      (fun j ↦ (x j : ℝ)) ⬝ᵥ Q.map (↑) *ᵥ fun j ↦ (y j : ℝ) := by
  have h : gram ℝ b = Q.map (↑) := by
    ext i j
    simp [hb]
  simp only [Basis.equivFun_symm_apply, Submodule.coe_sum, Submodule.coe_smul,
    Basis.restrictScalars_apply, ← Int.cast_smul_eq_zsmul ℝ]
  rw [← star_dotProduct_gram_mulVec, h, star_trivial]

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
    rw [inner_equivFun_symm_eq_dotProduct _ _ hb, ← columnGram_apply]
    simp [columnGram, Matrix.mul_apply]
  rw [latticeTheta, latticePairTheta, ← e.tsum_eq]
  refine tsum_congr fun X ↦ ?_
  rw [map_one, one_mul, he]
  congr 1
  simp only [trace, Fin.sum_univ_two, diag_apply, Matrix.mul_apply, hM, val_one_zero]
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, real_inner_comm
    (b'.equivFun.symm fun i ↦ X i 0 : E) (b'.equivFun.symm fun i ↦ X i 1 : E)]
  ring1

/-- **The lattice spanned by a basis with an even Gram matrix `Q = U + Uᵀ` is even**: the norm of
`∑ cᵢ bᵢ` is `cᵀQc = 2cᵀUc`. -/
lemma isEven_span (hb : ∀ i j, ⟪b i, b j⟫ = (Q i j : ℝ)) (hU : Q = (U + Uᵀ).map (↑)) :
    IsEven (Submodule.span ℤ (Set.range b)) := by
  refine isEven_iff.mpr fun x hx ↦ ?_
  let c : ι → ℤ := (b.restrictScalars ℤ).equivFun ⟨x, hx⟩
  have hx' : x = ((b.restrictScalars ℤ).equivFun.symm c : E) := by
    rw [LinearEquiv.symm_apply_apply]
  refine ⟨((replicateCol (Fin 1) c)ᵀ * U * replicateCol (Fin 1) c) 0 0, ?_⟩
  rw [hx', ← real_inner_self_eq_norm_sq, inner_equivFun_symm_eq_dotProduct _ _ hb]
  exact (columnGram_apply (replicateCol (Fin 1) c) 0 0).symm.trans
    (columnGram_self_eq_two_mul _ 0 hU)

variable [DecidableEq ι] in
/-- **The level of the lattice spanned by a basis with an even Gram matrix `Q = U + Uᵀ` divides
`N`** when `NQ⁻¹ = V + Vᵀ` is even. -/
lemma level_span_dvd (hb : ∀ i j, ⟪b i, b j⟫ = (Q i j : ℝ)) (hU : Q = (U + Uᵀ).map (↑))
    (hV : (N : ℚ) • Q⁻¹ = (V + Vᵀ).map (↑)) : level (Submodule.span ℤ (Set.range b)) ∣ N := by
  refine (level_dvd_iff_gram (isEven_span hb hU).isIntegral (b.restrictScalars ℤ) N).mpr
    ⟨V + Vᵀ, fun i ↦ ⟨V i i, by simp⟩, ?_⟩
  have hg : (gram ℝ fun i ↦ (b.restrictScalars ℤ i : E)) = Q.map (Rat.castHom ℝ) := by
    ext i j
    simp [hb]
  rw [hg, ← Matrix.map_nonsing_inv]
  ext i j
  simpa using (congrArg (Rat.cast : ℚ → ℝ) (congrFun (congrFun hV i) j)).symm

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
    map_transpose_mul_mul _ hU, map_transpose_mul_mul _ hU]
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
  rcases hQ.exists_basis_inner_eq with ⟨_, hb⟩
  rw [latticeTheta_one_eq_latticePairTheta _ hb, latticeTheta_one_eq_latticePairTheta _ hb]
  refine latticePairTheta_embedFirst_lowerUnipotent_smul _ Ω
    (by rw [finrank_euclideanSpace_fin, hk]) N fun μ hμ ↦ ?_
  rcases level_dvd_iff.mp (level_span_dvd hb hU hV) μ hμ with ⟨m, hm⟩
  exact ⟨m, mod_cast hm⟩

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
  exact mem_modularForms_map_of_le_slashCharStabilizer _ _ _ ψ (isHolomorphic_latticeTheta 1 hQ) hle

end SiegelUpperHalfSpace
